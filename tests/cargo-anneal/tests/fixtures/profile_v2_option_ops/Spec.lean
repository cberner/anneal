-- Copyright 2027 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Trusted.MirAst
import Trusted.MirSemantics

namespace Spec
open Trusted.MirAst Trusted.MirSemantics

/-- The value of an unsigned integer type. -/
def uint (w : IntWidth) (x : BitVec 128) : Val := .scalar ⟨w, false, x⟩

/-- The `Option<Vec<u8>>` that the argument refers to. -/
noncomputable def option (q : Query) : Option (Option Val) :=
  match q.args with
  | [.ptr p] =>
    match loadOptionRefV2 (entryMemoryWithCaller q.callerMem) .shared
        (.vec (.int .i8 false)) p with
    | .ok o => some o
    | .error _ => none
  | _ => none

/-- `o.is_none()` -/
noncomputable def isNone (q : Query) : Option TerminalOut :=
  (option q).map fun o => .returned ⟨.bool o.isNone, q.callerMem⟩

/-- `o.as_ref().is_some()` -/
noncomputable def isSome (q : Query) : Option TerminalOut :=
  (option q).map fun o => .returned ⟨.bool o.isSome, q.callerMem⟩

/-- `o.map(u64::from)` -/
def map (q : Query) : Option TerminalOut :=
  match q.args with
  | [.optionVal none] => some (.returned ⟨.optionVal none, q.callerMem⟩)
  | [.optionVal (some (.scalar x))] =>
    some (.returned ⟨.optionVal (some (uint .i64 x.bits)), q.callerMem⟩)
  | _ => none

/-- `r.expect("a value")` and `r.unwrap()` -/
def value (q : Query) : Option TerminalOut :=
  match q.args with
  | [.adtVal 0 (.tuple [x])] => some (.returned ⟨x, q.callerMem⟩)
  | [.adtVal 1 _] => some (.aborted q.callerMem)
  | _ => none

/-- `u8::from(b)` -/
def fromBool (q : Query) : Option TerminalOut :=
  match q.args with
  | [.bool b] =>
    some (.returned ⟨uint .i8 (if b then 1 else 0), q.callerMem⟩)
  | _ => none

/-- `x.into()` for the type of `x` -/
def same (q : Query) : Option TerminalOut :=
  match q.args with
  | [x] => some (.returned ⟨x, q.callerMem⟩)
  | _ => none

/-- Every valid input has exactly the behavior of `model`. -/
def exactResult (p : Program) (id : DefId) (name : String)
    (model : Query → Option TerminalOut) : Prop :=
  ∃ body, Trusted.MirSemantics.getElem? p.bodies id = some body ∧
    body.identity = name ∧
    ∀ q, ValidEntryArgsV2 body q →
      ∃ out, model q = some out ∧
        BehaviorV2 (entryProgForBody p id) q out ∧
        ¬ DivergesV2 (entryProgForBody p id) q ∧
        SatisfiesPostV2 (entryProgForBody p id) q (fun o => o = out)

def specs : SpecsV2 :=
  { property := fun p =>
    exactResult p 0 "rust-path-v1::is_none" isNone ∧
    exactResult p 1 "rust-path-v1::as_ref" isSome ∧
    exactResult p 2 "rust-path-v1::map" map ∧
    exactResult p 3 "rust-path-v1::expect" value ∧
    exactResult p 4 "rust-path-v1::unwrap" value ∧
    exactResult p 5 "rust-path-v1::from_bool" fromBool ∧
    exactResult p 6 "rust-path-v1::into_same" same ∧
    exactResult p 7 "rust-path-v1::convert::<u32>" same }

end Spec
