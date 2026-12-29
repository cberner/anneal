-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RelocBuffers
import RelocSpec
import RelocTrim

namespace Reloc
open Spec

-- Live locals at the loop head and when leaving the loop. The reader
-- keeps the original page while the writer refers to the new buffer.
def pack : List (Nat × Data) → Regs
  | [] => fun _ => none
  | (i,x) :: xs => set (pack xs) i (some x)

def tailRegs (c : Config) (root : Data) (p : Page) (src : Bytes) :=
  pack [(1, tree c root), (2, .page p), (4, .input p src), (15, .owner)]

def loopRegs (c : Config) (root : Data) (p : Page) (src : Bytes) (n i : Nat) :=
  pack [(1, tree c root), (2, .page p), (3, .map), (4, .input p src),
    (15, .owner), (46, reader p src n c.keyWidth), (50, writer),
    (58, range i (n + 1))]

def finish (r : Plan) (m : Memory) (p q : Page) (buf : Bytes) :=
  install (if member r m p then release m p else enqueue m p) q buf

def Loop (k : Kind) (r : Plan) (c : Config) (root : Data) (p q : Page)
    (src : Bytes) (n i : Nat) (m : Memory) (buf : Bytes) (out : Memory) : Prop :=
  Run k r Input.helper (answer (some q)) (tree c root) (closed out)
    28 (loopRegs c root p src n i) (opened m q buf)

def Helper (k : Kind) (r : Plan) (c : Config) (root : Data) (p : Page)
    (m : Memory) (dest : Option Page) (out : Memory) : Prop :=
  Executes k r Input.helper [tree c root, .page p, .map] m
    (answer dest) (tree c root) out

variable {k : Kind} {r : Plan} {c : Config} {root : Data} {p q a : Page}
    {m mid out : Memory} {src buf next : Bytes} {n i : Nat}

theorem getPage (read : store m p = some src) (len : src.length < 2^63) :
    Run k r Input.getPage (ok (.input p src)) .allocator (closed (fetch m p)) 0
      (init [.allocator, .page p, absent]) (closed m) :=
  .call rfl .derefMemory (.call rfl (.getPage read len) (.done rfl))

theorem getMut (reserved : r.uncommitted q = true) (grant : store m q = some buf)
    (size : buf.length < 2^63) :
    Run k r Input.getMut (ok .owner) .allocator (opened m q buf) 0
      (init [.allocator, .page q]) (closed m) :=
  .call rfl .derefMemory (.call rfl (.getMut reserved grant size) (.done rfl))

theorem freePage {yes : Bool} (safe : CanRemove r p) (h : member r m p = yes) :
    Run k r Input.freePage (flag yes) .allocator
      (opened (if yes then release m p else m) q buf) 0
      (init [.allocator, .page p, .ignoreTracker]) (opened m q buf) := by
  refine .call rfl .derefSet (.call rfl (.remove safe h) ?_)
  cases yes
  · exact .jump rfl (.jump rfl (.done rfl))
  · refine .jump rfl (.call rfl .derefMemory ?_)
    exact .call rfl .txFree (.jump rfl (.done rfl))

theorem finishRun (safe : CanRemove r p) :
    Run k r Input.helper (answer (some q)) (tree c root)
      (closed (finish r m p q buf)) 42 (tailRegs c root p src)
      (opened m q buf) := by
  refine .call rfl .lockRef (.call rfl .lock (.call rfl .unlockResult ?_))
  refine .call rfl .ignoreTracker ?_
  unfold finish
  cases h : member r m p
  · refine .enter rfl rfl rfl rfl (freePage safe h) (.jump rfl ?_)
    refine .call rfl .listRef (.call rfl .push (.jump rfl ?_))
    refine .call rfl .number (.drop rfl .tracker (.drop rfl .guard ?_))
    exact .drop rfl .owner (.drop rfl .page (.jump rfl (.done rfl)))
  · refine .enter rfl rfl rfl rfl (freePage safe h) (.jump rfl (.jump rfl ?_))
    refine .call rfl .number (.drop rfl .tracker (.drop rfl .guard ?_))
    exact .drop rfl .owner (.drop rfl .page (.jump rfl (.done rfl)))

theorem stopLoop (safe : CanRemove r p) :
    Loop k r c root p q src n (n + 1) m buf (finish r m p q buf) := by
  unfold Loop
  refine .stop rfl (Nat.le_refl _) (.jump rfl (.jump rfl ?_))
  exact .trim [1, 2, 4, 15] (finishRun safe)

-- The child can only change the parent's buffer through its *return*
-- value and the caller's write_child_page call.
theorem nextLoop {dest : Option Page} (bound : n < 65536) (pos : i < n + 1)
    (valid : a.valid)
    (bytes : Slice src (numberAt (n + 1) i) (numberAt (n + 1) i + 8) a.encode)
    (child : Helper k r c root a m dest mid)
    (update : match (generalizing := false) dest with
      | none => next = buf
      | some d => Run k r Input.writeChild unitVal writer (opened mid q next) 0
          (init [writer, .num i, .page d, .num 999]) (opened mid q buf))
    (rest : Loop k r c root p q src n (i + 1) mid next out) :
    Loop k r c root p q src n i m buf out := by
  unfold Loop
  refine .more rfl pos (fits bound pos).count (.jump rfl ?_)
  refine .enter rfl rfl rfl rfl (childPage bound pos valid bytes) ?_
  refine .call rfl .unwrapPage (.descend rfl rfl rfl (by exact child.2) ?_)
  cases dest
  · change next = buf at update
    subst next
    refine .call rfl .branch (.jump rfl (.jump rfl ?_))
    refine .jump rfl (.jump rfl (.jump rfl ?_))
    exact .trim [1, 2, 3, 4, 15, 46, 50, 58] rest
  · refine .call rfl .branch (.jump rfl (.jump rfl ?_))
    refine .enter rfl rfl rfl rfl (by exact update) ?_
    refine .jump rfl (.jump rfl (.jump rfl ?_))
    exact .trim [1, 2, 3, 4, 15, 46, 50, 58] rest

-- The helper fetches the old page before looking up its number, even
-- when it does not descend or acquire a writable grant.
theorem noMove (read : store m p = some src) (len : src.length < 2^63)
    (safe : CanLookup r p) (miss : r.request p = none) :
    Helper k r c root p m none (fetch m p) := by
  refine ⟨rfl, .enter rfl rfl rfl rfl (getPage read len) (.call rfl .branch ?_)⟩
  refine .jump rfl (.jump rfl (.call rfl (.lookup safe miss) ?_))
  exact .jump rfl (.jump rfl (.drop rfl .page (.jump rfl (.done rfl))))

structure CopyArgs (r : Plan) (m : Memory) (p q : Page) (src : Bytes) : Prop where
  read : store m p = some src
  len : src.length < 2^63
  safe : CanLookup r p
  remove : CanRemove r p
  found : r.request p = some q
  reserved : r.uncommitted q = true
  grant : ∃ old, store (fetch m p) q = some old ∧ old.length = src.length

theorem copyPage {tag : BitVec 8} {xs : Bytes}
    (h : CopyArgs r m p q (tag :: xs))
    (rest : Run k r Input.helper (answer (some q)) (tree c root) (closed out)
      19 (pack [(1, tree c root), (2, .page p), (3, .map),
        (4, .input p (tag :: xs)), (15, .owner), (40, .bytes (tag :: xs)),
        (43, .num 0)]) (opened (fetch m p) q (tag :: xs))) :
    Helper k r c root p m (some q) out := by
  obtain ⟨old, granted, size⟩ := h.grant
  refine ⟨rfl, .enter rfl rfl rfl rfl (getPage h.read h.len) (.call rfl .branch ?_)⟩
  refine .jump rfl (.jump rfl (.call rfl (.lookup h.safe h.found) (.jump rfl ?_)))
  refine .enter rfl rfl rfl rfl (getMut h.reserved granted (size.symm ▸ h.len)) ?_
  refine .call rfl .branch (.jump rfl (.jump rfl ?_))
  refine .call rfl .memoryMut (.call rfl .memory (.call rfl (.copy size) ?_))
  refine .call rfl .memory (.check rfl (Nat.succ_pos _) ?_)
  exact .trim [1, 2, 3, 4, 15, 40, 43] rest

theorem leafRun {xs : Bytes} (h : CopyArgs r m p q (1 :: xs)) :
    Helper k r c root p m (some q) (finish r (fetch m p) p q (1 :: xs)) := by
  refine copyPage h (.jump rfl (.jump rfl ?_))
  exact .trim [1, 2, 4, 15] (finishRun h.remove)

theorem branchRun {xs : Bytes} (h : CopyArgs r m p q (2 :: xs))
    (keys : Slice (2 :: xs) 2 4 (little 2 n)) (bound : n < 65536)
    (body : Loop k r c root p q (2 :: xs) n 0 (fetch m p) (2 :: xs) out) :
    Helper k r c root p m (some q) out := by
  refine copyPage h (.jump rfl ?_)
  refine .enter rfl rfl rfl rfl (openReader keys bound) ?_
  refine .call rfl .memoryMut (.enter rfl rfl rfl rfl openWriter ?_)
  refine .enter rfl rfl rfl rfl (childCount bound) ?_
  refine .call rfl .iter (.jump rfl ?_)
  exact .trim [1, 2, 3, 4, 15, 46, 50, 58] body

end Reloc
