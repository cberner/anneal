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

namespace Repeated

-- Two different keys hold byte-for-byte identical singleton leaves.
-- In each value skip the type byte and the four-byte leaf header.
-- A variable-width key has one more four-byte offset before it.
def skip (f : Bool) : Nat := if f then 5 else 9

def member (f : Bool) (bs : Bytes) (off : Nat) :=
  Update.oldGuard (.tagged 3 [.page bs]) off (if f then 8 else 1) absent

def decode (f : Bool) (g : Point.Guard) (_ : Bytes) : Group f :=
  .leaf (fun _ => member f g.source.image (g.offset + skip f)) 1 (by decide)

def plan (_ : Nat) (_ : Entry) := [Scan.Side.front]

def Yield (f : Bool) (g : Scan.Guard) (bs : Bytes) (off : Nat) :=
  let l := embedded f g bs
  AtIndex pool .front (window l 0 1) (window l 1 1) 0 0 (member f bs off)

private theorem yielded {f g bs n e}
    (call : (groups (decode f) plan).item n .front e g bs) :
    Yield f g bs (g.valueLo + skip f) := by
  have run : Inline pool (embedded f g bs)
      (fun _ => member f bs (g.valueLo + skip f)) 0 1 [.front] := call.2.2.1
  cases run with
  | front _ read _ => exact read

-- Recover the slot from the outer key. The value alone cannot select it.
private theorem location {w g e bs x y} (stored : w.store g.page = some bs)
    (fields : Fields.LeafFields w.cfg bs [x, y]) (different : x ≠ y)
    (backed : Scan.Backed w g e) :
    g.valueLo = (Scan.locate w.cfg (page 0) bs 2 (if e = x then 0 else 1)).valueLo := by
  obtain ⟨b, xs, i, load, data, atRow, pos, _⟩ := backed
  cases Option.some.inj (stored.symm.trans load)
  cases Scan.sameLeaf fields data
  match i with
  | 0 =>
    cases atRow
    rw [ite_eq_left rfl, pos]
    rfl
  | 1 =>
    cases atRow
    rw [ite_eq_right (Ne.symm different), pos]
    rfl
  | _ + 2 => cases atRow

def Both {f} (i : Image f none) (x y : Entry) (bs : Bytes) (left right : Nat) :=
  ∃ v u z log last a b, Scan.Starts i.world i.source .unbounded .unbounded v ∧
    Scan.Driver i.world .front v (.live []) (.live log) (Scan.returnedItem a) u ∧
    Scan.Driver i.world .front u (.live log) (.live last) (Scan.returnedItem b) z ∧
    Scan.Backed i.world a x ∧ Scan.Backed i.world b y ∧
    Yield f a bs left ∧ Yield f b bs right

private theorem both {f} (law : Multi.Law) (i : Image f none) (x y : Entry) (bs : Bytes)
    (different : x ≠ y) (height : i.height = 0)
    (source : i.source = some ⟨page 0, [], [x, y]⟩)
    (stored : ∀ p, i.store p = some bs) (reliable : Scan.Reliable i.world) :
    let pos := fun j => (Scan.locate i.cfg (page 0) bs 2 j).valueLo + skip f
    Both i x y bs (pos 0) (pos 1) := by
  have valid := i.valid
  rw [height, source] at valid
  obtain ⟨bytes, load, fields⟩ := Fields.leaf_fields valid.2.2
  cases Option.some.inj ((stored _).symm.trans load)
  obtain ⟨v, rs, start, calls, _, _, normal⟩ :=
    law.traversal f i .unbounded .unbounded trivial trivial (decode f) plan [.front, .front]
  have rows : i.rows .unbounded .unbounded = [x, y] := by
    unfold Image.rows
    rw [source]
    rfl
  rw [normal reliable, rows] at calls
  change Steps _ _ 2 _ _ [.front, .front] [.item x, .item y] at calls
  cases calls with
  | item first a loadA callA rest =>
    cases rest with
    | item second b loadB callB _ =>
      cases Option.some.inj (loadA.symm.trans (stored _))
      cases Option.some.inj (loadB.symm.trans (stored _))
      have one := yielded callA
      have two := yielded callB
      rw [location (stored _) fields different a, ite_eq_left rfl] at one
      rw [location (stored _) fields different b, ite_eq_right (Ne.symm different)] at two
      exact ⟨v, _, _, _, _, _, _, start, first, second, a, b, one, two⟩

def raw (f : Bool) : Bytes :=
  [1, 1, 0, 1, 0] ++ if f then little 8 7 else [9, 0, 0, 0, 7]

def row (f : Bool) (n : Nat) : Entry :=
  (if f then little 8 n else [BitVec.ofNat 8 n], raw f)

def pair (f : Bool) : View := ⟨page 0, [], [row f 1, row f 2]⟩

def data (f : Bool) : Bytes :=
  if f then [1, 0, 2, 0] ++ little 4 41 ++ little 4 54 ++
    little 8 1 ++ little 8 2 ++ raw true ++ raw true ++ zeros 10
  else [1, 0, 2, 0] ++ little 4 21 ++ little 4 22 ++ little 4 32 ++
    little 4 42 ++ [1, 2] ++ raw false ++ raw false ++ zeros 22

noncomputable def wordImage : Image true none :=
  ⟨wordKeys {cfg with valueWidth := none}, fun _ => some (data true), compareWords,
    fun _ _ => true, 0, some (pair true), rfl, rfl, WordOrder.total _, by
      refine ⟨by decide, rfl, List.cons_ne_nil _ _, by decide,
        .cons ?_ (Fork.singleton _), ?_, (by change 54 < 4294967296; decide),
        0, valid 0 (by decide), by decide, zeros 10, rfl, rfl, by decide⟩
      · intro e he; cases List.eq_of_mem_singleton he
        change rank (little 8 1) < rank (little 8 2); decide
      · intro k hk
        rcases List.mem_cons.mp hk with rfl | h
        · rfl
        · cases List.eq_of_mem_singleton h; rfl⟩

noncomputable def sliceImage : Image false none :=
  ⟨byteKeys {cfg with valueWidth := none}, fun _ => some (data false), compareBytes,
    fun _ _ => true, 0, some (pair false), rfl, rfl, ByteKeys.total _, by
      refine ⟨by decide, rfl, List.cons_ne_nil _ _, by decide,
        .cons ?_ (Fork.singleton _), (by change 22 < 4294967296; decide),
        (by change 42 < 4294967296; decide),
        0, valid 0 (by decide), by decide, zeros 22, rfl, rfl, by decide⟩
      intro e he; cases List.eq_of_mem_singleton he; rfl⟩

theorem distinctOffsets {p} (checked : specs.property p) :
    Both wordImage (row true 1) (row true 2) (data true) 33 46 ∧
    Both sliceImage (row false 1) (row false 2) (data false) 31 41 :=
  ⟨both (groupsOf checked) wordImage (row true 1) (row true 2) (data true)
      (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl),
    both (groupsOf checked) sliceImage (row false 1) (row false 2) (data false)
      (by decide) rfl rfl (fun _ => rfl) (fun _ _ => rfl)⟩

end Repeated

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
