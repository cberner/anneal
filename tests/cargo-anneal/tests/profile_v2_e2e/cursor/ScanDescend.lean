-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ScanAccess

namespace Scan
open Spec

variable {w : World} {g : Gap Bytes} {p : Page} {x : Focus} {past : List Page}

def pack : List (Nat × Data) → Regs
  | [] => blank
  | (i, v) :: vs => put (pack vs) i v

theorem Down.stored (down : Down w g p x) : ∃ page, w.store p = some page := by
  cases down with
  | tip load => exact ⟨_, load⟩
  | step load => exact ⟨_, load⟩

theorem nonempty {page : Bytes} {kind : BitVec 8} {n : Nat}
    (header : Fields.Header page kind n) : 0 < page.length :=
  Nat.lt_of_lt_of_le (by decide : 0 < 2 + 2) header.count.bound

theorem fetch_page {page : Bytes} (permit : w.allow past p = true)
    (stored : w.store p = some page) :
    Trace w .fetch [.shared fetcher, .number p] (.live past) (.live (p :: past))
      (ok (.page p)) [] :=
  .fetch permit stored (.done rfl)

theorem fetch_error (fail : w.allow past p = false) :
    Trace w .fetch [.shared fetcher, .number p] (.live past) (.failed past p)
      (err (.failure p)) [] :=
  .fail fail (.done rfl)

-- A failed page read is a separate observation. The path may already
-- have changed when a read fails. It is never reused as a valid path.
def PathResult (w : World) (k : History → Data → List Frame → Prop)
    (value : Data) (path : List Frame) :=
  (∃ done, k (.live done) (ok value) path) ∨
    ∃ done q partialPath, w.allow done q = false ∧
      k (.failed done q) (err (.failure q)) partialPath

private def registers (p : Page) (g : Gap Bytes) (pre : List Frame) :=
  pack [(2, gap g), (3, .alias ⟨1003, []⟩), (4, .alias ⟨1004, []⟩), (5, .page p),
    (75, .bits 1), (1003, .frames pre), (1004, fetcher)]

private def loop (w : World) (p : Page) (g : Gap Bytes)
    (pre : List Frame) (past : List Page) (after : History)
    (out : Data) (path : List Frame) :=
  Run w ⟨.descend, [1003, 1004], out, [.frames path, fetcher], after⟩
    1 (registers p g pre) (.live past)

private def ready (p : Page) (g : Gap Bytes) (pre : List Frame) (i : Nat) (q : Page) :=
  pack [(2, gap g), (3, .alias ⟨1003, []⟩), (4, .alias ⟨1004, []⟩), (5, .page p),
    (8, .bits i), (9, .number q), (75, .bits 1), (1003, .frames pre), (1004, fetcher)]

private theorem descend_branch {page used : Bytes} {ps ks i q} {pre path : List Frame}
    {after : History} {out : Data}
    (stored : w.store p = some page)
    (fields : Fields.BranchFields w.cfg page used ps ks)
    (slot : ChildSlot w p page ks q g i)
    (child : ps[i]? = some q) (bytes : Fields.ChildAt page ks.length i q)
    (room : pre.length < 128)
    (rest : Run w ⟨.descend, [1003, 1004], out, [.frames path, fetcher], after⟩
      21 (ready p g pre i q) (.live past)) :
    loop w p g pre past after out path :=
  .memory stored fields.header.kind (.check (nonempty fields.header)
    (.branch rfl stored fields (.call (child_to_visit fields slot bytes) rfl
      (.child child bytes (.no (Nat.not_le_of_gt room)
        rest)))))

private theorem descend_loop (width : w.cfg.keyWidth = w.cfg.valueWidth)
    (down : Down w g p x) (pre : List Frame) (past : List Page)
    (depth : pre.length + x.path.length ≤ 128) :
    PathResult w (loop w p g pre past) (leafValue x.tip) (pre ++ x.path) := by
  induction down generalizing pre past with
  | @tip p page xs i stored fields slot =>
    left
    refine ⟨past, ?_⟩
    rw [show (⟨[], ⟨p, i, xs.length⟩⟩ : Focus).path = [] from rfl, List.append_nil]
    exact .memory stored fields.header.kind (.check (nonempty fields.header)
      (.memory stored fields.header.kind (.leaf rfl width fields
        (.call (lower_entry p fields slot) rfl (.done rfl)))))
  | @step p page used ps ks i q x stored fields slot child bytes rest ih =>
    let f : Frame := ⟨p, i⟩
    change pre.length + (x.path.length + 1) ≤ 128 at depth
    have room : pre.length < 128 :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos _)) depth
    have fits : pre.length < 2 ^ 63 := Nat.lt_trans room (by decide)
    have next : (pre ++ [f]).length + x.path.length ≤ 128 := by
      rw [List.length_append, List.length_singleton, Nat.add_assoc, Nat.add_comm 1]
      exact depth
    cases allow : w.allow past q with
    | false =>
      right
      refine ⟨past, q, pre ++ [f], allow, ?_⟩
      refine descend_branch stored fields slot child bytes room ?_
      exact .call (branch f) rfl (.check fits
        (.call (fetch_error allow) rfl (.done rfl)))
    | true =>
      let ⟨raw, load⟩ := rest.stored
      have fetch := fetch_page allow load
      cases ih (pre ++ [f]) (q :: past) next with
      | inl ok =>
        let ⟨done, proof⟩ := ok
        left
        refine ⟨done, ?_⟩
        rw [List.append_assoc] at proof
        refine descend_branch stored fields slot child bytes room ?_
        exact .call (branch f) rfl (.check fits (.call fetch rfl
          (.jump proof)))
      | inr fail =>
        let ⟨done, bad, path, no, proof⟩ := fail
        right
        refine ⟨done, bad, path, no, ?_⟩
        refine descend_branch stored fields slot child bytes room ?_
        exact .call (branch f) rfl (.check fits (.call fetch rfl
          (.jump proof)))

def descendTrace (w : World) (p : Page) (g : Gap Bytes)
    (pre : List Frame) (past : List Page) (after : History)
    (out : Data) (path : List Frame) :=
  Trace w .descend [.page p, gap g, .mutable (.frames pre), .mutable fetcher]
    (.live past) after out [.frames path, fetcher]

theorem descend (width : w.cfg.keyWidth = w.cfg.valueWidth)
    (down : Down w g p x) (pre : List Frame) (past : List Page)
    (depth : pre.length + x.path.length ≤ 128) :
    PathResult w (descendTrace w p g pre past) (leafValue x.tip) (pre ++ x.path) := by
  cases descend_loop width down pre past depth with
  | inl ok =>
    let ⟨done, proof⟩ := ok
    exact .inl ⟨done, .jump proof⟩
  | inr fail =>
    let ⟨done, bad, path, no, proof⟩ := fail
    exact .inr ⟨done, bad, path, no, .jump proof⟩

end Scan
