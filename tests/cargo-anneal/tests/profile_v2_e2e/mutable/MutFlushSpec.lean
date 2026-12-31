-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutBatchSpec

namespace MutCursor
open Spec TreeFlow SpliceRun
open Scan (Data ok absent present unit flag query)

def loanPair (e : Entry) := Data.fields [query e.1, query e.2]

def loaned : Option Entry → Data
  | none => absent
  | some e => present (loanPair e)

def buffered (s : InsertRun.State) (d : Side) : Option Entry :=
  match d with
  | .right => if s.descending then s.buffer.head? else none
  | .left => if s.descending then none else s.buffer.getLast?

def readEnd (s : InsertRun.State) (d : Side) : Event :=
  let site := match d with
    | .right => Site.bufferedNext
    | .left => Site.bufferedPrev
  ⟨site, [.shared (payload s)], loaned (buffered s d), []⟩

-- Bind the same receiver and data to both independently captured
-- profiles of the buffer helpers. End pairs borrow the two slices.
def Ends (s : InsertRun.State) :=
  ∀ tb, InsertRun.Peeks (InsertRun.program tb) s ∧
    InsertRun.call (InsertRun.program tb) InsertRun.ends 1 [s.repr] =
      some (InsertRun.optional ((buffered s .right).map InsertRun.pair)) ∧
    InsertRun.call (InsertRun.program tb) InsertRun.ends 0 [s.repr] =
      some (InsertRun.optional ((buffered s .left).map InsertRun.pair))

-- A descending run resumes before its first new entry. An ascending
-- run resumes after its last. The opening successor can be different
-- from either of these keys.
inductive ResumeKey (s : InsertRun.State) : Gap Bytes → Prop where
  | front {e} (desc : s.descending = true) (first : buffered s .right = some e) :
    ResumeKey s (.before e.1)
  | back {e} (asc : s.descending = false) (last : s.before.getLast? = some e) :
    ResumeKey s (.afterKey e.1)

def replaced : Option Scan.Focus → Data
  | none => absent
  | some x => present (.fields [.frames x.path, .number x.tip.page])

def copies (c : Config) (h : Home) (desc : Bool) (xs : List Entry) : List Event :=
  match h.focus with
  | none => []
  | some x =>
    let p := x.tip.page
    let n := x.tip.pos
    let before := h.left ++ xs
    accessor c p h.page h.localRows ++
      (if desc then [extend p h.page h.localRows 0 n false xs before] else []) ++
      [extend p h.page h.localRows n x.tip.len true before (before ++ h.right)]

def splice (i : Image) (h : Home) (xs : List Entry) (reply newRoot : Data) : Event :=
  ⟨.splice, [.mutable (.shared i.root), replaced h.focus,
    .shared (buffer (h.gap xs).buffer), .bits xs.length], reply, [.shared newRoot]⟩

def flushLog (a : Profile) (i : Image) (h : Home) (desc : Bool)
    (xs : List Entry) (reply newRoot : Data) :=
  readEnd (h.live desc xs) .right ::
    (copies a.cfg h desc xs ++ [splice i h xs reply newRoot])

def ResumeAt (a : Profile) (j : Image) (s : InsertRun.State) (q : Gap Bytes) :=
  ResumeKey s q ∧
  (∀ tb, InsertRun.Resume.target (InsertRun.program tb) s.repr = some q) ∧
  Scan.Cut a.cmp q s.before s.after ∧ j.rows = s.rows

def Flushed (a : Profile) (i j : Image) (h : Home) (desc : Bool)
    (xs : List Entry) (q : Gap Bytes) :=
  let s := h.live desc xs
  let start := h.cursor i desc xs
  let log := flushLog a i h desc xs accepted j.root
  ResumeAt a j s q ∧
  (∀ failed, Finished start failed accepted (clean j.root absent) log) ∧
  ∀ allow (e : Error),
    (∃ pos tail, Arrived a allow q j pos tail ∧ At a j pos s.before s.after ∧
      Returns .applyRun [.mutable start.inner] accepted [(clean j.root pos).inner]
        (log ++ tail)) ∨
    (∃ tail, Denied a allow q e j tail ∧
      Returns .applyRun [.mutable start.inner] e.result [(clean j.root absent).inner]
        (log ++ tail))

def LostRun (a : Profile) (i : Image) (h : Home) (desc : Bool) (xs : List Entry) :=
  ∀ (e : Error) root,
    let s := h.cursor i desc xs
    let log := flushLog a i h desc xs e.result root
    Returns .applyRun [.mutable s.inner] e.result [(lost root).inner] log ∧
    (∀ failed, Finished s failed e.result (lost root) (log ++ [poisonTx])) ∧
    Finished (lost root) true prior.result (lost root) [poisonTx]

def Flushing : Prop :=
  ∀ a i h desc xs, Pending a i h desc xs →
    Ends (h.live desc xs) ∧ LostRun a i h desc xs ∧
    ∀ b d, Supply a i h xs b d → ∃ j q,
      Spliced a i j h desc xs b d ∧ Flushed a i j h desc xs q

end MutCursor
