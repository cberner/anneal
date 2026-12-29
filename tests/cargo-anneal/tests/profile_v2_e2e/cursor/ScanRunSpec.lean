-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ScanBlockSpec

namespace Scan
open Spec Trusted.MirSemantics

def keep (s : Regs) : List Nat → Regs
  | [] => blank
  | i :: rest => set (keep s rest) i (s i)

-- At these joins execution retains only the listed locals. Discarding
-- an extra local could block a later read, never synthesize its value.
-- The list depends only on the body and basic block, on every visit.
private def joinLocals : Method → Nat → Option (List Nat)
  | .descend, 1 => some [2, 3, 4, 5, 75, 1003, 1004]
  | .descend, 21 => some [2, 3, 4, 5, 8, 9, 75, 1003, 1004]
  | .prepareLeaf, 1 | .prepareLeaf, 16 => some [1, 2, 3, 4, 1001, 1002, 1004]
  | .moveLeaf, 4 => some [1, 2, 3, 10, 1001, 1003]
  | .moveLeaf, 15 => some [1, 2, 3, 28, 1001, 1003]
  | .compare, 17 => some [49]
  | _, _ => none

-- Fuel bounds only the number of consecutive unconditional transitions
-- combined in one proof step. At zero the current block is still pending.
def follow (w : World) (m : Method) (pc : Nat) (s : Regs) : Nat → Transition
  | 0 => some (s, .jump pc)
  | fuel + 1 => do
    let (t, exit) ← block w m pc s
    match exit with
    | .jump next =>
      if (joinLocals m next).isSome then some (t, .jump next) else follow w m next t fuel
    | other => some (t, other)

def step (w : World) (m : Method) (pc : Nat) (s : Regs) :=
  let entry := match joinLocals m pc with
    | none => s
    | some locals => keep s locals
  follow w m pc entry 12

inductive History where
  | live (past : List Page)
  | failed (past : List Page) (p : Page)

structure Target where
  method : Method
  watch : List Nat
  out : Data
  changes : List Data
  after : History

def target (m : Method) (args : List Data) (out : Data) (changes : List Data)
    (after : History) : Target := ⟨m, observe 1 args, out, changes, after⟩

inductive Compared : Nat → Nat → OrderingVal → Prop where
  | lt {i j} (small : i < j) : Compared i j .less
  | eq {i j} (same : i = j) : Compared i j .equal
  | gt {i j} (big : j < i) : Compared i j .greater

-- The only recursive invocation rule starts the selected callee from
-- its actual argument values. It also requires return to the original
-- destination, including mutations through caller addresses. Missing
-- registers, failed assertions and unreachable exits have no success rule.
inductive Reached (w : World) : Target → Transition → History → Prop where
  | jump {g log t next} :
    Reached w g (step w g.method next t) log →
    Reached w g (some (t, .jump next)) log
  | yes {g log t p a b} :
    p →
    Reached w g (step w g.method a t) log →
    Reached w g (some (t, .choice p a b)) log
  | no {g log t p a b} :
    ¬p →
    Reached w g (step w g.method b t) log →
    Reached w g (some (t, .choice p a b)) log
  | take {g log t p a b dst next} :
    p →
    Reached w g (step w g.method next (put t dst a)) log →
    Reached w g (some (t, .select p a b dst next)) log
  | skip {g log t p a b dst next} :
    ¬p →
    Reached w g (step w g.method next (put t dst b)) log →
    Reached w g (some (t, .select p a b dst next)) log
  | check {g log t p next} :
    p →
    Reached w g (step w g.method next t) log →
    Reached w g (some (t, .check p next)) log
  | call {g log t f out changes mid u} :
    Reached w (target f.method f.args out changes mid)
      (step w f.method 0 (start f.method f.args)) log →
    resume t f out changes = some u →
    Reached w g (step w g.method f.pc u) mid →
    Reached w g (some (t, .invoke f)) log
  | fetch {g past t p dst next page} :
    w.allow past p = true → w.store p = some page →
    Reached w g (step w g.method next (put t dst (ok (.page p)))) (.live (p :: past)) →
    Reached w g (some (t, .fetch p dst next)) (.live past)
  | fail {g past t p dst next} :
    w.allow past p = false →
    Reached w g (step w g.method next (put t dst (err (.failure p)))) (.failed past p) →
    Reached w g (some (t, .fetch p dst next)) (.live past)
  | memory {g log t p dst next page kind} :
    w.store p = some page → page.head? = some kind →
    Reached w g (step w g.method next (put t dst (.shared (.raw p page kind)))) log →
    Reached w g (some (t, .memory p dst next)) log
  | leaf {g log t p page k v dst next xs} :
    k = w.cfg.keyWidth → v = w.cfg.valueWidth →
    Fields.LeafFields w.cfg page xs →
    Reached w g (step w g.method next (put t dst (.leaf p page xs))) log →
    Reached w g (some (t, .leaf p page k v dst next)) log
  | branch {g log t p k dst next page used ps ks} :
    k = w.cfg.keyWidth → w.store p = some page →
    Fields.BranchFields w.cfg page used ps ks →
    Reached w g (step w g.method next (put t dst (.branch p page ps ks))) log →
    Reached w g (some (t, .branch p k dst next)) log
  | find {g log t page xs k dst next i hit} :
    position w.cmp k (xs.map Prod.fst) = some (i, hit) →
    w.search.leaf page xs k i hit →
    Reached w g (step w g.method next (put t dst (.fields [.bits i, flag hit]))) log →
    Reached w g (some (t, .find page xs k dst next)) log
  | route {g log t p page ks k dst next i hit child} :
    position w.cmp k ks = some (i, hit) →
    Fields.ChildAt page ks.length i child →
    w.search.branch p page ks k i hit child →
    Reached w g (step w g.method next (put t dst (.fields [.bits i, .number child]))) log →
    Reached w g (some (t, .route p page ks k dst next)) log
  | child {g log t page ps n i dst next p} :
    ps[i]? = some p → Fields.ChildAt page n i p →
    Reached w g (step w g.method next (put t dst (present (.number p)))) log →
    Reached w g (some (t, .child page ps n i dst next)) log
  | compare {g log t i j dst next ord} :
    Compared i j ord →
    Reached w g (step w g.method next (put t dst (.ordering ord))) log →
    Reached w g (some (t, .compare i j dst next)) log
  | more {g log t it n dst next i} :
    n = i + 1 →
    Reached w g (step w g.method next (put (put t it (.rev i)) dst (present (.bits i)))) log →
    Reached w g (some (t, .rev it n dst next)) log
  | endRev {g log t it dst next} :
    Reached w g (step w g.method next (put t dst absent)) log →
    Reached w g (some (t, .rev it 0 dst next)) log
  | index {g log t xs i dst next f} :
    xs[i]? = some f →
    Reached w g (step w g.method next (put t dst (.shared (frame f)))) log →
    Reached w g (some (t, .index xs i dst next)) log
  | indexMut {g log t a xs i dst next} :
    i < xs.length →
    Reached w g (step w g.method next (put t dst (.element a i))) log →
    Reached w g (some (t, .indexMut a xs i dst next)) log
  | truncate {g log t a xs n dst next ys u} :
    xs.take n = ys → save t a (.frames ys) = some u →
    Reached w g (step w g.method next (put u dst unit)) log →
    Reached w g (some (t, .truncate a xs n dst next)) log
  | done {g t} :
    outputs t g.watch = some g.changes →
    Reached w g (some (t, .done g.out)) g.after

abbrev Run (w : World) (g : Target) (pc : Nat) (s : Regs) (log : History) :=
  Reached w g (step w g.method pc s) log

abbrev Trace (w : World) (m : Method) (args : List Data) (before after : History)
    (out : Data) (changes : List Data) :=
  Run w (target m args out changes after) 0 (start m args) before

end Scan
