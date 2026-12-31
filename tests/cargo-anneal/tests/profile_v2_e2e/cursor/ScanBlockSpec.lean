-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ScanCallSpec
import ScanGuardSpec

namespace Scan
open Spec Trusted.MirSemantics

private def mapRef : Data → Option Data
  | .tag 0 [v] => some (.tag 0 [.shared v])
  | .tag 1 [v] => some (.tag 1 [.shared v])
  | .tag 2 [] => some (.tag 2 [])
  | _ => none

private def asSlices : Data → Option Data
  | .tag 0 [.shared (.vector bs)] => some (.tag 0 [query bs])
  | .tag 1 [.shared (.vector bs)] => some (.tag 1 [query bs])
  | .tag 2 [] => some (.tag 2 [])
  | _ => none

private def orderEq : OrderingVal → OrderingVal → Bool
  | .less, .less | .equal, .equal | .greater, .greater => true
  | _, _ => false

-- Core and alloc operations in the projection. Check the shape of
-- arguments, including the functions passed to the higher-order calls.
private def core (s : Regs) (dst pc : Nat) : Site → List Data → Transition
  | .mapRoot, [.tag 0 [], .closure .pickRoot []] => result s dst pc absent
  | .mapRoot, [.tag 1 [h], .closure .pickRoot []] =>
    invoke s dst pc .pickRoot [.closure .pickRoot [], h]
  | .noneOr, [.tag 0 [], .closure .inLeaf []] => result s dst pc (.bits 1)
  | .noneOr, [.tag 1 [v], .closure .inLeaf []] =>
    invoke s dst pc .inLeaf [.closure .inLeaf [], v]
  | .mapSome, [.tag 0 [v], .someFn] => result s dst pc (ok (present v))
  | .mapSome, [.tag 1 [e], .someFn] => result s dst pc (err e)
  | .errTest, [.shared (.tag 1 [_])]
  | .someTest, [.shared (.tag 1 [_])]
  | .noneTest, [.shared (.tag 0 [])] => result s dst pc (.bits 1)
  | .errTest, [.shared (.tag 0 [_])]
  | .someTest, [.shared (.tag 0 [])]
  | .noneTest, [.shared (.tag 1 [_])] => result s dst pc (.bits 0)
  | .expect, [.tag 1 [v], .shared .text]
  | .unwrap, [.tag 1 [v]] => result s dst pc v
  | .asRef, [.shared (.tag 0 [])] => result s dst pc absent
  | .asRef, [.shared (.tag 1 [v])] => result s dst pc (present (.shared v))
  | .asMut, [.alias a] => do
    match ← load s a with
    | .tag 0 [] => result s dst pc absent
    | .tag 1 [_] => result s dst pc (present (.alias ⟨a.slot, a.fields ++ [0]⟩))
    | _ => none
  | .optBranch, [.tag 1 [v]]
  | .resBranch, [.tag 0 [v]] => result s dst pc (.tag 0 [v])
  | .optBranch, [.tag 0 []] => result s dst pc (.tag 1 [absent])
  | .optResidual, [.tag 0 []] => result s dst pc absent
  | .resBranch, [.tag 1 [e]] => result s dst pc (.tag 1 [err e])
  | .resResidual, [.tag 1 [e]] => result s dst pc (err e)
  | .boundRef, [.shared b] => do result s dst pc (← mapRef b)
  | .boundMap, [b, .asSlice] => do result s dst pc (← asSlices b)
  | .lt, [.ordering x] => result s dst pc (flag (isLt x))
  | .le, [.ordering x] => result s dst pc (flag (isLe x))
  | .gt, [.ordering x] => result s dst pc (flag (isGt x))
  | .ge, [.ordering x] => result s dst pc (flag (isGe x))
  | .orderEq, [.shared (.ordering x), .shared (.ordering y)] =>
    result s dst pc (flag (orderEq x y))
  | .indexCmp, [.shared (.bits a), .shared (.bits b)] =>
    some (s, .compare a b dst pc)
  | .checkedSub, [.bits i, .bits n] =>
    some (s, .select (n ≤ i) (present (.bits (i - n))) absent dst pc)
  | .thenSome, [.test p, v] => some (s, .select p (present v) absent dst pc)
  | _, _ => none

private def vector (s : Regs) (dst pc : Nat) : Site → List Data → Transition
  | .newPath, [] => result s dst pc (.frames [])
  | .clear, [.alias a] => do
    let .frames _ ← load s a | none
    result (← save s a (.frames [])) dst pc unit
  | .len, [.shared (.frames xs)] => result s dst pc (.bits xs.length)
  | .push, [.alias a, .fields [.page p, .bits i]] => do
    let .frames xs ← load s a | none
    let t ← save s a (.frames (xs ++ [⟨p, i⟩]))
    some (put t dst unit, .check (xs.length < 2 ^ 63) pc)
  | .truncate, [.alias a, .bits n] => do
    let .frames xs ← load s a | none
    some (s, .truncate a xs n dst pc)
  | .index, [.shared (.frames xs), .bits i] => some (s, .index xs i dst pc)
  | .indexMut, [.alias a, .bits i] => do
    let .frames xs ← load s a | none
    some (s, .indexMut a xs i dst pc)
  | .rev, [.fields [.bits 0, .bits n]] => result s dst pc (.rev n)
  | .rangeIntoIter, [.rev n] => result s dst pc (.rev n)
  | .zipIntoIter, [.zip xs ys] => result s dst pc (.zip xs ys)
  | .revNext, [.alias ⟨i, []⟩] => do
    let .rev n ← s i | none
    some (s, .rev i n dst pc)
  | .cloneSpan, [.shared (.fields [.bits i, .bits j])] =>
    result s dst pc (.fields [.bits i, .bits j])
  | .slice, [.shared (.raw _ page _), .fields [.bits i, .bits j]] =>
    some (put s dst (query ((page.drop i).take (j - i))), .check (i ≤ j ∧ j ≤ page.length) pc)
  | .deref, [.shared (.vector bs)] => result s dst pc (query bs)
  | .deref, [.shared (.frames xs)] => result s dst pc (.shared (.frames xs))
  | .iter, [.shared (.frames xs)] => result s dst pc (.iter xs)
  | .zip, [.iter xs, .shared (.frames ys)] => result s dst pc (.zip xs ys)
  | .zipNext, [.alias ⟨i, []⟩] => do
    match ← s i with
    | .zip (x :: xs) (y :: ys) =>
      result (put s i (.zip xs ys)) dst pc
        (present (.fields [.shared (frame x), .shared (frame y)]))
    | .zip [] _ | .zip _ [] => result s dst pc absent
    | _ => none
  | _, _ => none

-- A primitive column accessor reads one field boundary. The enclosing
-- entry_ranges code must pass the correct index to each accessor and
-- assemble the four returned offsets in the right order.
private def boundary (w : World) (s : Regs) (dst pc : Nat)
    (get : Guard → Nat) : List Data → Transition
  | [.shared (.leaf p page xs), .bits i] =>
    let n := get (locate w.cfg p page xs.length i)
    some (put s dst (present (.bits n)),
      .check (Fields.LeafFields w.cfg page xs ∧ i < xs.length) pc)
  | _ => none

-- The block dispatcher handles V::fixed_width at the sites identified
-- by the mixed layouts. All other width queries here are for K.
private def access (w : World) (s : Regs) (dst pc : Nat) :
    Site → List Data → Transition
  | .width, [] => result s dst pc (.width w.cfg.keyWidth)
  | .keyCmp, [.shared (.bytes x), .shared (.bytes y)] =>
    result s dst pc (.ordering (w.cmp x y))
  | .getPage, [.shared .resolver, .number p, .hint] => some (s, .fetch p dst pc)
  | .cloneResolver, [.shared .resolver] => result s dst pc .resolver
  | .clonePage, [.shared (.page p)] => result s dst pc (.page p)
  | .memory, [.shared (.page p)] => some (s, .memory p dst pc)
  | .pageNo, [.shared (.page p)] => result s dst pc (.number p)
  | .pageEq, [.shared (.number x), .shared (.number y)] =>
    result s dst pc (.test (x = y))
  | .leafNew, [.shared (.raw p page _), .width k, .width v] =>
    some (s, .leaf p page k v dst pc)
  | .pairs, [.shared (.leaf _ _ xs)] => result s dst pc (.bits xs.length)
  | .find, [.shared (.leaf _ page xs), .shared (.bytes k)] =>
    some (s, .find page xs k dst pc)
  | .branchNew, [.shared (.page p), .width k] => some (s, .branch p k dst pc)
  | .children, [.shared (.branch _ _ ps _)] => result s dst pc (.bits ps.length)
  | .childForKey, [.shared (.branch p page _ ks), .shared (.bytes k)] =>
    some (s, .route p page ks k dst pc)
  | .childPage, [.shared (.branch _ page ps ks), .bits i] =>
    some (s, .child page ps ks.length i dst pc)
  | _, _ => none

def applySite (w : World) (s : Regs) (dst pc : Nat) (site : Site)
    (args : List Data) : Transition :=
  match site with
  | .invoke m => call s dst pc m args
  | .width | .keyCmp | .getPage | .cloneResolver | .clonePage | .memory
  | .pageNo | .pageEq | .leafNew | .pairs | .find
  | .branchNew | .children | .childForKey | .childPage =>
    access w s dst pc site args
  | .keyStart => boundary w s dst pc Guard.keyLo args
  | .keyEnd => boundary w s dst pc Guard.keyHi args
  | .valueStart => boundary w s dst pc Guard.valueLo args
  | .valueEnd => boundary w s dst pc Guard.valueHi args
  | .newPath | .clear | .len | .push | .truncate | .index | .indexMut
  | .cloneSpan | .slice | .rev | .rangeIntoIter | .zipIntoIter | .revNext
  | .deref | .iter | .zip | .zipNext =>
    vector s dst pc site args
  | _ => core s dst pc site args

def destination (n fallback : Nat) : List (Nat × Nat) → Nat
  | [] => fallback
  | (i, pc) :: rest => if i = n then pc else destination n fallback rest

def terminate (w : World) (s : Regs) : Term → Transition
  | .jump pc | .drop _ _ pc => some (s, .jump pc)
  | .switch x cases fallback => do
    match ← operand s x with
    | .bits n => some (s, .jump (destination n fallback cases))
    | .test p => some (s, .choice p (destination 1 fallback cases)
        (destination 0 fallback cases))
    | _ => none
  | .call site args dst pc => do applySite w s dst pc site (← operands s args)
  | .check cond expected pc => do
    let .test p ← operand s cond | none
    some (s, .check (if expected then p else ¬p) pc)
  | .done => do some (s, .done (← s 0))
  | .dead | .abort _ => none

def block (w : World) (m : Method) (pc : Nat) (s : Regs) : Transition := do
  if pc = 0 then
    let .fields [] ← s 1000 | none
  let bb ← (Mir.code m)[pc]?
  let r ← statements s bb.statements
  if Mir.valueWidth m pc then
    let .call .width [] dst next := bb.exit | none
    result r dst next (.width w.cfg.valueWidth)
  else
    terminate w r bb.exit

end Scan
