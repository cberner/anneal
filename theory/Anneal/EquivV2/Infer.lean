-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import Init.Core
public import Init.NotationExtra
public import Init.SimpLemmas
public import Trusted.MirAst
public import Trusted.MirSemantics
public import Anneal.InitLemmas
public import Anneal.EquivV2.Check

public section

/-!
# Finding a certificate (`Anneal.EquivV2.Infer`)

`certifyPair` runs two bodies side by side and collects the block pairs that
they reach. It joins what is known at a pair over all paths, until nothing
changes. `certifyAll` does this for all pairs of bodies that they call.
Soundness depends on little of this module. `reportOk` tests that all paths end
where the certificate allows it, and `autoSame_valid` proves that the reports
have the ends of all paths.
-/

namespace Anneal.EquivV2

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas

/-- The position of the pair `(i, j)`, which is added if it is new. -/
@[expose] def pairAt (i j : Nat) : List (Nat × Nat) → Nat →
    Nat × List (Nat × Nat)
  | [], n => (n, [(i, j)])
  | (i', j') :: ps, n =>
    match Nat.beq i i' && Nat.beq j j' with
    | true => (n, (i', j') :: ps)
    | false =>
      match pairAt i j ps (n + 1) with
      | (k, ps') => (k, (i', j') :: ps')

/-- What two descriptions of a local have in common. -/
@[expose] noncomputable def joinLoc (es es' : List Entry) (l l' : Loc)
    (ps : List (Nat × Nat)) : Loc × List (Nat × Nat) :=
  let weak : Loc :=
    match isOpen es l && isOpen es' l' with
    | true => .live
    | false =>
      match notMem es l && notMem es' l' with
      | true => .plain
      | false => .any
  match l, l' with
  | .at i, .at j =>
    match nth es i,
        nth es' j with
    | some e, some e' =>
      match boolEq e.mem e'.mem with
      | true =>
        match pairAt i j ps 0 with
        | (k, ps') => (.at k, ps')
      | false => (.any, ps)
    | _, _ => (.any, ps)
  | .dead, .dead => (.dead, ps)
  | .uninit, .uninit => (.uninit, ps)
  | _, _ => (weak, ps)

/-- `joinLoc` for all locals. -/
@[expose] noncomputable def joinLocs (es es' : List Entry) :
    List Loc → List Loc → List (Nat × Nat) → List Loc × List (Nat × Nat)
  | l :: σ, l' :: σ', ps =>
    match joinLoc es es' l l' ps with
    | (m, ps') =>
      match joinLocs es es' σ σ' ps' with
      | (ms, ps'') => (m :: ms, ps'')
  | _, _, ps => ([], ps)

/-- What two facts have in common. -/
@[expose] def joinFact (f f' : Fact) : Fact :=
  match factLe f f', factLe f' f with
  | true, _ => f'
  | _, true => f
  | _, _ => .none

/-- What two entries have in common. -/
@[expose] noncomputable def joinEntry (r r' : Ren) (e e' : Entry) : Entry where
  ty := e.ty
  mem := e.mem
  fact := joinFact e.fact e'.fact
  key :=
    match e.key, e'.key with
    | some (rv, st), some (rv', st') =>
      match rnRvalue r e.ty rv, rnRvalue r' e'.ty rv' with
      | some (k, []), some (k', []) =>
        match rvalueEq k k' with
        | true => some (k, (st && stableRvalue r rv) &&
            (st' && stableRvalue r' rv'))
        | false => none
      | _, _ => none
    | _, _ => none
  call :=
    match e.call, e'.call with
    | some (op, as), some (op', as') =>
      match rnArgs r as, rnArgs r' as' with
      | some (bs, []), some (bs', []) =>
        match coreEq op op' && listEq operandEq bs bs' with
        | true => some (op, bs)
        | false => none
      | _, _ => none
    | _, _ => none

/-- `joinEntry` for the pairs of entries in `ps`. -/
@[expose] noncomputable def joinEntries (es es' : List Entry) (r r' : Ren) :
    List (Nat × Nat) → List Entry
  | [] => []
  | (i, j) :: ps =>
    match nth es i,
        nth es' j with
    | some e, some e' => joinEntry r r' e e' :: joinEntries es es' r r' ps
    | _, _ => joinEntries es es' r r' ps

/-- Add the pairs of `js` and `js'` to `ps` if they have the same types. -/
@[expose] noncomputable def pairAll (es es' : List Entry) :
    List Nat → List Nat → List (Nat × Nat) → List (Nat × Nat)
  | j :: js, j' :: js', ps =>
    match nth es j, nth es' j' with
    | some e, some e' =>
      match MirTy.beq e.ty e'.ty && boolEq e.mem e'.mem with
      | true => pairAll es es' js js' (pairAt j j' ps 0).2
      | false => pairAll es es' js js' ps
    | _, _ => pairAll es es' js js' ps
  | _, _, ps => ps

/-- Whether two entries are computed in the same way from the pairs `ps`. -/
@[expose] noncomputable def sameKey (es es' : List Entry) (e e' : Entry)
    (ps : List (Nat × Nat)) : Bool :=
  match joinEntry (backRen es (ps.map (fun q => q.1)))
      (backRen es' (ps.map (fun q => q.2))) e e' with
  | ⟨_, _, some _, _, _⟩ | ⟨_, _, none, _, some _⟩ => true
  | _ => false

/-- Add the entries that the pairs in `ps`, from pair `k` on, are computed from
in the same way. -/
@[expose] noncomputable def joinKeys (es es' : List Entry) :
    Nat → Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, _, ps => ps
  | fuel + 1, k, ps =>
    match nth ps k with
    | none => ps
    | some (i, j) =>
      match nth es i, nth es' j with
      | some e, some e' =>
        match pairAll es es' (keyRefs e) (keyRefs e') ps with
        | ps' =>
          match sameKey es es' e e' ps' with
          | true => joinKeys es es' fuel (k + 1) ps'
          | false => joinKeys es es' fuel (k + 1) ps
      | _, _ => joinKeys es es' fuel (k + 1) ps

/-- The first entry from entry `j` on that says the same as `e`. -/
@[expose] noncomputable def matchFact (r r' : Ren) (e : Entry) :
    List Entry → Nat → Option Nat
  | [], _ => none
  | e' :: es', j =>
    match isKnown e' && MirTy.beq e.ty e'.ty with
    | false => matchFact r r' e es' (j + 1)
    | true =>
      match joinEntry r r' e e' with
      | ⟨_, _, _, .none, _⟩ | ⟨_, _, none, _, none⟩ =>
        matchFact r r' e es' (j + 1)
      | _ => some j

/-- The pairs of entries, from entry `i` of the first table on, that say the
same about a value that `r` does not name. -/
@[expose] noncomputable def joinFacts (es' : List Entry) (r r' : Ren) :
    List Entry → Nat → List (Nat × Nat)
  | [], _ => []
  | e :: es, i =>
    match isKnown e && !(r.name i).isSome with
    | false => joinFacts es' r r' es (i + 1)
    | true =>
      match matchFact r r' e es' 0 with
      | some j => (i, j) :: joinFacts es' r r' es (i + 1)
      | none => joinFacts es' r r' es (i + 1)

/-- What two descriptions of the same blocks have in common. -/
@[expose] noncomputable def joinSync (s s' : Sync) : Sync :=
  match joinLocs s.es s'.es s.σ₁ s'.σ₁ [] with
  | (σ₁, ps₁) =>
    match joinLocs s.es s'.es s.σ₂ s'.σ₂ ps₁ with
    | (σ₂, ps₂) =>
      match joinKeys s.es s'.es 100 0 ps₂ with
      | ps =>
        match backRen s.es (ps.map (fun q => q.1)),
            backRen s'.es (ps.map (fun q => q.2)) with
        | r, r' => ⟨s.left, s.right,
            joinEntries s.es s'.es r r'
              (ps ++ joinFacts s'.es r r' s.es 0), σ₁, σ₂⟩

/-- Whether a local is in memory. -/
@[expose] noncomputable def atMem (es : List Entry) : Loc → Bool
  | .at n =>
    match nth es n with
    | some e => e.mem
    | none => false
  | _ => false

/-- Whether the same locals are in memory. A loop first reaches its head with a
local that only moves into memory in the loop, so a head may need two
descriptions. -/
@[expose] noncomputable def sameShape (es es' : List Entry) :
    List Loc → List Loc → Bool
  | l :: σ, l' :: σ' =>
    boolEq (atMem es l) (atMem es' l') && sameShape es es' σ σ'
  | _, _ => true

/-- A description of two blocks, and the ends of all paths from it. The ends are
missing if the description changed since `explore` ran from it. -/
structure Found where
  sync : Sync
  ends : Option (List Arrival)

/-- Add a description of a state that was reached. -/
@[expose] noncomputable def addSync (s : Sync) : List Found → List Found
  | [] => [⟨joinSync s s, none⟩]
  | f :: fs =>
    match (Nat.beq f.sync.left s.left && Nat.beq f.sync.right s.right) &&
        (sameShape f.sync.es s.es f.sync.σ₁ s.σ₁ &&
          sameShape f.sync.es s.es f.sync.σ₂ s.σ₂) with
    | true =>
      match covers f.sync s.es s.σ₁ s.σ₂ with
      | true => f :: fs
      | false => ⟨joinSync f.sync s, none⟩ :: fs
    | false => f :: addSync s fs

/-- `addSync` for all arrivals, and the pairs of bodies that are called. -/
@[expose] noncomputable def addAll : List Arrival → List Found →
    List (DefId × DefId) → List Found × List (DefId × DefId)
  | [], fs, cs => (fs, cs)
  | .sync s :: as, fs, cs => addAll as (addSync s fs) cs
  | .callee l r :: as, fs, cs => addAll as fs ((l, r) :: cs)

/-- The first description whose ends are missing. -/
@[expose] def nextSync : List Found → Option Sync
  | [] => none
  | f :: fs =>
    match f.ends with
    | none => some f.sync
    | some _ => nextSync fs

/-- Give this description its ends. -/
@[expose] def setEnds (as : List Arrival) : List Found → List Found
  | [] => []
  | f :: fs =>
    match f.ends with
    | none => ⟨f.sync, some as⟩ :: fs
    | some _ => f :: setEnds as fs

/-- The ends of all paths from a description. -/
@[expose] noncomputable def endsFrom (B : Both) (fuel : Nat) (s : Sync) :
    Option (List Arrival) :=
  explore B fuel false false s.es ⟨[], .enter s.left s.σ₁⟩
    ⟨[], .enter s.right s.σ₂⟩

/-- Explore from the descriptions until no ends are missing. -/
@[expose] noncomputable def settle (B : Both) (depth : Nat) : Nat →
    List Found → List (DefId × DefId) →
      Option (List Found × List (DefId × DefId))
  | 0, _, _ => none
  | fuel + 1, fs, cs =>
    match nextSync fs with
    | none => some (fs, cs)
    | some s =>
      match endsFrom B depth s with
      | none => none
      | some as =>
        match addAll as (setEnds as fs) cs with
        | (fs', cs') => settle B depth fuel fs' cs'

/-- The blocks to which control goes after a terminator that does not panic. -/
@[expose] def successors : TerminatorKind → List BasicBlockId
  | .goto t => [t]
  | .switchInt _ targets =>
    targets.otherwise :: targets.branches.map (fun q => q.2)
  | .assert _ _ _ t _ => [t]
  | .drop _ t _ => [t]
  | .coreCall _ _ _ (some t) _ | .sysrootCall _ _ _ (some t) _
  | .call _ _ _ (some t) _ => [t]
  | _ => []

/-- The elements that occur again later in the list. -/
@[expose] def repeated : List Nat → List Nat
  | [] => []
  | t :: ts =>
    match isIn t ts with
    | true => t :: repeated ts
    | false => repeated ts

/-- Blocks that two edges enter. -/
@[expose] def joins (body : Body) : List BasicBlockId :=
  repeated (body.basicBlocks.foldr
    (fun bb ts => successors bb.terminator ++ ts) [])

/-- Follow the edges to `ts` from a block that was reached through the blocks
`path`. The result lists the blocks that were found, and those that are the head
of a loop, since an edge leads back to them. -/
@[expose] noncomputable def headsFrom (bbs : List BasicBlock) : Nat →
    List BasicBlockId → List BasicBlockId →
      List BasicBlockId × List BasicBlockId →
        List BasicBlockId × List BasicBlockId
  | 0, _, _, r => r
  | _, _, [], r => r
  | fuel + 1, path, t :: ts, (seen, heads) =>
    match isIn t path, isIn t seen, nth bbs t with
    | true, _, _ => headsFrom bbs fuel path ts (seen, t :: heads)
    | false, false, some bb =>
      headsFrom bbs fuel path ts (headsFrom bbs fuel (t :: path)
        (successors bb.terminator) (t :: seen, heads))
    | _, _, _ => headsFrom bbs fuel path ts (seen, heads)

/-- The heads of the loops of a body. -/
@[expose] noncomputable def loopHeads (body : Body) : List BasicBlockId :=
  (headsFrom body.basicBlocks 1000 [] [0] ([], [])).2

/-- The certificate of two bodies, the ends of all paths from their start, and
those from each of its descriptions. -/
structure Report where
  cert : PairCert
  start : List Arrival
  found : List Found

/-- The report on two bodies, and the pairs that they call. -/
@[expose] noncomputable def certifyPair (top : Bool) (p₁ p₂ : Program)
    (alone : Bool) (depth : Nat) (l r : DefId) :
    Option (Report × List (DefId × DefId)) :=
  match Trusted.MirSemantics.getElem? p₁.bodies l,
      Trusted.MirSemantics.getElem? p₂.bodies r with
  | some a, some b =>
    let B : Both := ⟨p₁.panicStrategy, p₂.panicStrategy, p₁.bodies, p₂.bodies,
      a, b, joins a, joins b, loopHeads a, loopHeads b, alone⟩
    match a.vtables.isEmpty && b.vtables.isEmpty, entrySync top a b with
    | true, some (es, σ₁, σ₂) =>
      match explore B depth true false es ⟨[], .enter 0 σ₁⟩
          ⟨[], .enter 0 σ₂⟩ with
      | none => none
      | some as =>
        match addAll as [] [] with
        | (fs, cs) =>
          match settle B depth 200 fs cs with
          | none => none
          | some (fs', cs') =>
            some (⟨⟨top, l, r, B.stops₁, B.stops₂, B.heads₁, B.heads₂, alone,
              fs'.map (fun f => f.sync)⟩, as, fs'⟩, cs')
    | _, _ => none
  | _, _ => none

/-- The certificates of the reports. -/
@[expose] def certs (Rs : List Report) : List PairCert :=
  Rs.map (fun R => R.cert)

/-- Reports on the pairs in the list and all that they call. -/
@[expose] noncomputable def certifyAll (p₁ p₂ : Program) (alone : Bool)
    (depth : Nat) : Nat → List (DefId × DefId) → List Report →
      Option (List Report)
  | 0, _, _ => none
  | _, [], Rs => some Rs
  | fuel + 1, (l, r) :: todo, Rs =>
    match hasPair false l r (certs Rs) with
    | true => certifyAll p₁ p₂ alone depth fuel todo Rs
    | false =>
      match certifyPair false p₁ p₂ alone depth l r with
      | none => none
      | some (R, cs) =>
        certifyAll p₁ p₂ alone depth fuel (cs ++ todo) (R :: Rs)

/-- Whether all paths end where the certificates allow it. -/
@[expose] noncomputable def reportOk (C : List PairCert) (R : Report) : Bool :=
  R.start.all (arrivalOk C R.cert) && R.found.all (fun f =>
    match f.ends with
    | some as => as.all (arrivalOk C R.cert)
    | none => false)

/-- `autoSame` for one value of `Both.alone`. -/
@[expose] noncomputable def sameIn (p₁ p₂ : Program) (l r : DefId)
    (alone : Bool) : Bool :=
  match certifyPair true p₁ p₂ alone 2000 l r with
  | none => false
  | some (R, cs) =>
    match certifyAll p₁ p₂ alone 2000 1000 cs [R] with
    | none => false
    | some Rs => hasPair true l r (certs Rs) && Rs.all (reportOk (certs Rs))

/-- Whether body `l` of `p₁` and body `r` of `p₂` are found to be equivalent. -/
@[expose] noncomputable def autoSame (p₁ p₂ : Program) (l r : DefId) : Bool :=
  match sameIn p₁ p₂ l r false with
  | true => true
  | false => sameIn p₁ p₂ l r true

end Anneal.EquivV2
