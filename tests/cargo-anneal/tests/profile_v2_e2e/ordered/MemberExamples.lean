-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import OrderedSpec
import TableApiExamples
import ScanDriver
import ScanCalls
import Init.RCases

namespace Ordered.MemberExamples
open Spec Point TableApi TableProgress TableProgress.Multi
open Dispatch (Data unit)
open Tree.Sample (cfg page zeros valid)

private theorem groupsOf {p : Trusted.MirAst.Program} (checked : specs.property p) : Multi.Law :=
  checked.2.2.2.2.1.progress.groups

-- The value starts after the key; the embedded leaf starts after the
-- type byte. Keep the two windows from the projected calls, not merely
-- the count. In particular, the owned second call sees the first write.
def outerPage (f : Bool) (raw : Bytes) : Bytes :=
  if f then [1, 0, 1, 0] ++ little 4 (16 + raw.length) ++ little 8 42 ++ raw
  else [1, 0, 1, 0, 13, 0, 0, 0] ++ little 4 (13 + raw.length) ++ [42] ++ raw

def span (f : Bool) (raw : Bytes) : Scan.Guard :=
  if f then ⟨page 1, 8, 16, 16, 16 + raw.length⟩ else ⟨page 1, 12, 13, 13, 13 + raw.length⟩

def shared (f : Bool) (raw : Bytes) (i : Nat) : Data :=
  let start := (span f raw).valueLo + 1
  let lo := if f then 4 + i * 8 else 12 + i
  let size := if f then 8 else if i = 0 then 1 else 2
  Update.oldGuard (.tagged 3 [.page (outerPage f raw)]) (start + lo) size absent

def Two (f : Bool) (raw : Bytes) (key : Nat → Data) :=
  let g := span f raw
  let bs := outerPage f raw
  let l := embedded f g bs
  let w := window l 0 2
  let mid := window l 1 2
  let last := window l 1 1
  Multi.Constructed g bs raw (.leaf (f := f) key 2 (by decide)) ∧
    AtIndex pool .front w mid 0 1 (key 0) ∧ AtIndex pool .back mid last 1 0 (key 1) ∧
    Finished pool (inlineState last) 0 ∧ w ≠ mid

private theorem two (h : Multi.Law) (f raw key) : Two f raw key := by
  let l := embedded f (span f raw) (outerPage f raw)
  have run := h.inlineSteps pool l key 0 2 (by decide) (by decide) [.front, .back]
  cases run with
  | front _ first rest =>
    cases rest with
    | back _ second stop =>
      cases stop with
      | stop finish =>
        refine ⟨h.opens.builds .., first, second, finish, ?_⟩
        intro same
        have bad := congrArg (fun v : Data => match v with
          | .fields [_, _, _, _, _, .word n, _] => n
          | _ => 0) same
        exact Nat.ne_of_lt (Nat.lt_succ_self bias) bad

theorem alternating {p} (checked : specs.property p) :
    let words := [1, 1, 0, 2, 0] ++ little 8 7 ++ little 8 11
    let slices : Bytes := [1, 1, 0, 2, 0, 13, 0, 0, 0, 15, 0, 0, 0, 2, 5, 0]
    Two true words (shared true words) ∧
      Two false slices (shared false slices) :=
  ⟨two (groupsOf checked) .., two (groupsOf checked) ..⟩

-- A fallible from_bounds site does not perform a page read in this
-- revision. The opening itself succeeds. Its first seek can then fail.
private theorem failed {w : Scan.World} {n : Nat} {v z d rs root}
    (denial : Scan.Driver w d v (.live []) (.failed [] root) (Scan.returnedError root) z)
    (run : Steps w (members pool) n v (.live []) [d] rs) : rs = [.error root] := by
  cases run with
  | done call _ _ | item call _ _ _ _ => cases (Scan.deterministic w denial.1 call.1).2.2
  | fail _ call _ rest =>
    have same := (Scan.deterministic w denial.1 call.1).2.2
    cases same
    cases rest
    rfl

def Refused {f} (i : Image f (some 0)) (t : View) (eq : i.source = some t)
    (size : (i.rows .unbounded .unbounded).length < 2 ^ 64) :=
  let raw := [3] ++ t.root.encode ++ zeros 16 ++ little 8 t.rows.length
  let group := Group.branch i t 0 eq size
  let v := Scan.opened t.root .unbounded .unbounded .pending .pending
  Multi.Constructed (span f raw) (outerPage f raw) raw group ∧
    ∀ d, Steps i.world (members pool) (i.rows .unbounded .unbounded).length
      v (.live []) [d] [.error t.root]

private theorem refused (h : Multi.Law) {f} (i : Image f (some 0)) (t eq size)
    (deny : i.allow [] t.root = false) : Refused i t eq size := by
  let raw := [3] ++ t.root.encode ++ zeros 16 ++ little 8 t.rows.length
  have built := h.opens.builds f (span f raw) (outerPage f raw) raw (.branch i t 0 eq size)
  refine ⟨built, ?_⟩
  intro d
  obtain ⟨v, rs, started, calls, _⟩ := h.trees f i pool [d] size
  have initial := built.1.2.2 v started
  subst v
  have first := (Scan.first_failure i.world t.root .unbounded .unbounded trivial trivial
    rfl d [] deny).2.2
  rw [failed first calls] at calls
  exact calls

private def sample (k : Bytes) : View := ⟨page 2, [], [(k, [])]⟩

private def wordPage : Bytes := [1, 0, 1, 0] ++ little 8 7 ++ zeros 52
private def bytePage : Bytes := [1, 0, 1, 0, 10, 0, 0, 0, 5, 0] ++ zeros 54
private def store (bs : Bytes) : Store := fun p => if p.index = 2 then some bs else none

noncomputable def words : Image true (some 0) :=
  ⟨wordKeys {cfg with valueWidth := some 0}, store wordPage, compareWords, fun _ _ => false,
    0, some (sample (little 8 7)), rfl, rfl, WordOrder.total _, by
      refine ⟨by decide, rfl, List.cons_ne_nil _ _, by decide, Fork.singleton _, ?_, ?_,
        0, valid 2 (by decide), by decide, zeros 52, rfl, rfl, by decide⟩ <;>
        intro x hx <;> cases List.eq_of_mem_singleton hx <;> rfl⟩

noncomputable def slices : Image false (some 0) :=
  ⟨byteKeys {cfg with valueWidth := some 0}, store bytePage, compareBytes, fun _ _ => false,
    0, some (sample [5, 0]), rfl, rfl, ByteKeys.total _, by
      refine ⟨by decide, rfl, List.cons_ne_nil _ _, by decide, Fork.singleton _,
        (by change 10 < 4294967296; decide), ?_,
        0, valid 2 (by decide), by decide, zeros 54, rfl, rfl, by decide⟩
      intro x hx; cases List.eq_of_mem_singleton hx; rfl⟩

theorem lazyRead {p} (checked : specs.property p) :
    Refused words (sample (little 8 7)) rfl (by decide) ∧
    Refused slices (sample [5, 0]) rfl (by decide) :=
  ⟨refused (groupsOf checked) _ _ _ _ rfl, refused (groupsOf checked) _ _ _ _ rfl⟩

end Ordered.MemberExamples
