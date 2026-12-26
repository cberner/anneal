-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import InsertTailSpec
import EditRecord
import EditSigned
import EditState
import EditTypes
import WriterSupported

namespace EditStart
open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Spec TbTrace
open EditMir EditShape EditState EditInput PageInput WriterHeap WriterRoots
open EditContext (api loans)
open SharedHeap (Found)
open SharedEntry (seed)
open LeafInput (builder arg)
open WriterEntry (slice)

def post (out : CallerMemory) (o : TerminalOut) :=
  o = .returned ⟨.unit, out⟩

variable {kw vw : Option Nat} {page : Bytes} {bs : List AllocByte}
  {out : CallerMemory} {e : Sources} {i : Nat} {b : Body}

-- Every entry starts with the same receiver and index. The remaining
-- arguments determine which shared allocations need protectors.
private inductive Tail : Sources → Type where
  | remove : Tail .none
  | shift (d : Int) : Tail .none
  | replace (v : Bytes) (small : v.length < 2 ^ 63) : Tail (.one v)
  | insert (k v : Bytes) (ks : k.length < 2 ^ 63) (vs : v.length < 2 ^ 63) :
      Tail (.two k v)

private abbrev params (a : Tail e) : List MirTy :=
  .ref .mut ty_3 :: .int .isize false :: match a with
    | .remove => []
    | .shift _ => [.int .isize true]
    | .replace .. => [slice .shared]
    | .insert .. => [slice .shared, slice .shared]

private noncomputable abbrev values (i : Nat) (a : Tail e) : List Val :=
  .ptr builder :: word i :: match a with
    | .remove => []
    | .shift d => [delta d]
    | .replace v _ => [arg 3 v]
    | .insert k v _ _ => [arg 3 k, arg 4 v]

private abbrev tags (a : Tail e) (receiver input : Nat) : TbTrace.Tags :=
  tag receiver :: .none :: match a with
    | .remove => []
    | .shift _ => [.none]
    | .replace .. => [tag input]
    | .insert .. => [tag input, tag (input + 1)]

private theorem fitsStorage {xs : Bytes} (small : xs.length < 2 ^ 63) :
    Nat.blt (storage xs).length isizeMaxBytes = true := by
  rw [show (storage xs).length = xs.length from List.length_map _]
  exact blt_true_of_lt small

private theorem validMemory (stored : Stored kw vw page bs) (a : Tail e) :
    validCallerMemory (caller page bs e) = true := by
  change (true && Nat.blt bs.length isizeMaxBytes && true &&
    (true && Nat.blt (storage page).length isizeMaxBytes && true &&
      allocIdsValid [1, 2] (extra e))) = true
  rw [stored.length, fitsStorage stored.small]
  cases a with
  | remove | shift _ => rfl
  | replace v small =>
    simp only [extra, allocIdsValid, fitsStorage small]
    rfl
  | insert k v ks vs =>
    simp only [extra, LeafInput.inputs, allocIdsValid, fitsStorage ks,
      fitsStorage vs]
    rfl

private theorem inputRef {m : MemoryState} {xs : Bytes} (id : Nat)
    (small : xs.length < 2 ^ 63)
    (found : findAllocation id m.allocations =
      some ⟨id, 0, .shared, storage xs, true⟩) :
    refsValidInMemTb m (slice .shared) (arg id xs) (lookupLocalFacts id [])
      (lookupPointeeSize id []) [] [] = .ok () :=
  LeafTypes.sliceRef found small

private theorem refs (stored : Stored kw vw page bs) (i : Nat) (a : Tail e) :
    entryRefsValidTb {} (entryMemoryWithCaller (caller page bs e)) 1
      (params a) (values i a) [] = true := by
  let m := entryMemoryWithCaller (caller page bs e)
  let ⟨checked, load⟩ := EditRecord.receiverRef (m := m) .mut stored rfl
  have outer : refsValidInMemTb m (.ref .mut ty_3) (.ptr builder)
      (lookupLocalFacts 1 []) (lookupPointeeSize 1 []) [] [] = .ok () := checked
  have inner := EditRecord.nested (mode := .mut) load
    (LeafTypes.sliceRef (m := m) (mode := .mut) (id := 1) rfl stored.small)
  dsimp only [entryRefsValidTb, params, values, tbRefsValidList]
  rw [outer, inner]
  cases a with
  | remove | shift _ => rfl
  | replace v small =>
    dsimp only [tbRefsValidList]
    rw [inputRef (m := m) 3 small rfl]
    rfl
  | insert k v ks vs =>
    dsimp only [tbRefsValidList]
    rw [inputRef (m := m) 3 ks rfl, inputRef (m := m) 4 vs rfl]
    rfl

-- The receiver uses allocation 2. Inputs use allocations 3 and 4
-- regardless of their lengths.
private theorem spans (m : MemoryState) (i : Nat) (a : Tail e) :
    spansPairwiseDisjoint (tbEntryValueSpans {} m 1
      (params a) (values i a) []) = true := by
  cases a with
  | remove | shift _ => rfl
  | replace v _ =>
    change spansPairwiseDisjoint [(true, 2, 0, 48),
      (false, 3, 0, (UInt64.ofNat v.length).toNat * 1)] = true
    simp only [spansPairwiseDisjoint, spanDisjointWith, spanDisjoint,
      show (!Nat.beq 2 3) = true from rfl, Bool.or_true]
    rfl
  | insert k v _ _ =>
    change spansPairwiseDisjoint [(true, 2, 0, 48),
      (false, 3, 0, (UInt64.ofNat k.length).toNat * 1),
      (false, 4, 0, (UInt64.ofNat v.length).toNat * 1)] = true
    simp only [spansPairwiseDisjoint, spanDisjointWith, spanDisjoint,
      show (!Nat.beq 2 3) = true from rfl, show (!Nat.beq 2 4) = true from rfl,
      Bool.or_true]
    rfl

private theorem validArgs (stored : Stored kw vw page bs) (fit : i < 2 ^ 64)
    (a : Tail e) (args : (b.locals.drop 1).take b.argumentCount = params a)
    (tm : b.tbMeta = {}) (vt : b.vtables = []) :
    ValidEntryArgsTb b ⟨values i a, caller page bs e⟩ := by
  dsimp only [ValidEntryArgsTb, ValidEntryArgsTbWith]
  rw [args, tm, vt, show entryMemoryForArgsV2 (caller page bs e)
    (params a) (values i a) = entryMemoryWithCaller (caller page bs e) by
      cases a <;> rfl]
  refine ⟨validMemory stored a, ?_, refs stored i a, fun _ => spans _ i a, ?_⟩
  · change checkArgsMatchV2 (word i :: _) (.int .isize false :: _) = true
    rw [checkArgsMatchV2, SharedArith.word_ok fit, Bool.true_and]
    cases a with
    | shift d => exact Bool.and_eq_true_iff.mpr ⟨EditSigned.signed_ok d, rfl⟩
    | remove | replace _ _ | insert _ _ _ _ => rfl
  · cases a <;> rfl

-- The receiver is registered before the page, whose root tag is stored
-- at byte 32. Neither optional width contains a pointer.
private theorem seedReceiver (stored : Stored kw vw page bs) (e : Sources)
    (roots : List (AllocId × Nat)) (root : tbLookupRootTag 1 roots = some 2) :
    let m := entryMemoryWithCaller (caller page bs e)
    tbSeedEntryMemTags roots m [.ref .mut ty_3] [.ptr builder] [] [] =
      [⟨2, 32, 2⟩] := by
  intro m
  change (match decodeValV2 profileV2TargetEndian ty_3 (bs.take 48) with
    | .ok (some v) => tbSeedPointeePtrTags roots
        (tbSeedDecodedPointeeAt roots m (m.allocations.length + 1) [(2, 0)])
        2 0 v ty_3 []
    | _ => []) = _
  rw [List.take_of_length_le (Nat.le_of_eq stored.length), stored.decoded]
  have tag : (match tbLookupRootTag 1 roots with
      | some t => [MemPtrTag.mk 2 32 t]
      | none => []) = [⟨2, 32, 2⟩] := by rw [root]
  cases kw <;> cases vw <;> exact tag

private theorem running (stored : Stored kw vw page bs) (i : Nat) (a : Tail e)
    {x : Heap}
    (ok : Valid (seed (caller page bs e) (params a) (values i a)).mem x)
    (saved : Saved e x)
    (fresh : ∀ j, Fresh (initial (caller page bs e)) j → Fresh x j) :
    Running ⟨kw, vw, page, bs⟩ e page
      (seed (caller page bs e) (params a) (values i a)) x := by
  let m := caller page bs e
  let s := seed m (params a) (values i a)
  have mem : s.mem = entryMemoryWithCaller m :=
    (CountRoots.regs_preserves m).2.1
  have next : lastId e < s.mem.nextAllocId := by
    rw [mem, show lastId e = maxAllocId m.allocations by cases e <;> rfl]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_max_left _ _))
      (Nat.le_max_right _ _)
  have free (j : Nat) (le : s.mem.nextAllocId ≤ j) :
      findAllocation j m.allocations = none := by
    rw [mem] at le
    cases hit : findAllocation j m.allocations with
    | none => rfl
    | some _ => exact False.elim (Nat.not_lt_of_ge le
        (entryMemoryWithCaller_nextAllocId_ge_succ (cm := m) hit))
  have seeded : s.memTags = [⟨2, 32, 2⟩] := by
    have receiver := seedReceiver stored e (CountRoots.regs m).allocRootTags
      (by cases e <;> rfl)
    cases a <;> exact receiver
  have tagged : Tagged s := by
    refine ⟨by rw [seeded]; rfl, ?_⟩
    intro p hp
    rw [seeded] at hp
    rw [List.mem_singleton.mp hp, mem]
    exact ⟨by decide, entryMemoryWithCaller_nextAllocId_ge_succ (cm := m)
      (a := ⟨2, 3, .mut, bs, true⟩) rfl⟩
  refine ⟨⟨(CountRoots.regs_preserves m).2.2, [], (fun _ h => nomatch h), ?_⟩,
    saved, stored, rfl, tagged, next, ?_, fun j le =>
      fresh j (WriterRoots.fresh (free j le)), ok⟩
  · rw [mem, List.append_nil, List.append_nil]
    rfl
  · intro j le
    rw [mem]
    exact free j le

-- Entry protects the receiver first and then each shared input in order.
-- None of these reborrows moves the tip of the page's path.
private theorem retag {s : StateTb} (stored : Stored kw vw page bs)
    (mem : s.mem = entryMemoryWithCaller (caller page bs e))
    (i : Nat) (a : Tail e) :
    let x := initial (caller page bs e)
    ∃ y, Valid s.mem y ∧ Saved e y ∧ (y.path 1).tip = 2 ∧
      (∀ j, Fresh x j → Fresh y j) ∧
      tbRetagParamsLoop {} ((beginHeap x).apply s) (some 1) 1
        (params a) (values i a) (tags a 1 3) [] =
        .ok (y.apply s, tags a (receiverTag e) (receiverTag e + 1)) := by
  have hit : findAllocation 2 s.mem.allocations =
      some ⟨2, 3, .mut, bs, true⟩ := by rw [mem]; rfl
  have found : Found s.mem 2 48 :=
    ⟨_, (CountRoots.miriFindAllocation_eq _ _).trans hit, rfl, stored.length⟩
  let ⟨y, step, ok, forked, stack⟩ := WriterEntry.receiver (t := 1) ty_3 mem
    rfl (by cases e <;> rfl) found (WriterEntry.writable hit rfl)
  have index : tbReborrowVal (y.apply s) (some 1) .fnEntry true
      (.int .isize false) (word i) .none {} none [] [] =
      .ok (y.apply s, .none) := rfl
  have receiver : (y.path 2).tip = receiverTag e := by
    rw [forked.here]
    cases e <;> rfl
  have backing : (y.path 1).writer 2 ∧ (y.path 1).tip = 2 := by
    rw [forked.away (show 2 ≠ 1 by decide)]
    cases e <;> exact ⟨rfl, rfl⟩
  cases a with
  | remove | shift _ =>
    refine ⟨y, ok, ⟨stack, receiver, backing.1, fun _ lo hi =>
      False.elim (Nat.not_lt_of_ge hi lo)⟩, backing.2, forked.fresh, ?_⟩
    dsimp only [params, values, tags, tbRetagParamsLoop,
      lookupLocalFacts, lookupPointeeSize]
    rw [step]
    rfl
  | replace v small =>
    have active : (y.path 3).active 3 := by
      rw [forked.away (show 2 ≠ 3 by decide)]
      exact .inl rfl
    let ⟨z, valueStep, vz, value, frames⟩ := WriterEntry.input (s := s)
      ok stack active (by rw [mem]; rfl) small
    have next : y.next = 5 := forked.next
    rw [next] at frames
    rw [← value.away (show 3 ≠ 2 by decide)] at receiver
    rw [← value.away (show 3 ≠ 1 by decide)] at backing
    refine ⟨z, vz, ⟨frames, receiver, backing.1, ?_⟩, backing.2,
      fun j h => value.fresh j (forked.fresh j h), ?_⟩
    · intro j lo hi
      have eq : j = 3 := Nat.le_antisymm hi lo
      subst j
      rw [value.here, next]
      exact .inr rfl
    · simp only [tags, arg, tbRetagParamsLoop,
        lookupLocalFacts, lookupPointeeSize, step, index, valueStep, next]
      rfl
  | insert k v ks vs =>
    have active : (y.path 3).active 3 := by
      rw [forked.away (show 2 ≠ 3 by decide)]
      exact .inl rfl
    let ⟨z, keyStep, vz, key, keys⟩ := WriterEntry.input (s := s)
      ok stack active (by rw [mem]; rfl) ks
    have active4 : (z.path 4).active 4 := by
      rw [key.away (show 3 ≠ 4 by decide), forked.away (show 2 ≠ 4 by decide)]
      exact .inl rfl
    let ⟨w, valueStep, valid, value, frames⟩ := WriterEntry.input (s := s)
      vz keys active4 (by rw [mem]; rfl) vs
    have yNext : y.next = 6 := forked.next
    have zNext : z.next = 7 := by rw [key.next, yNext]
    rw [yNext, zNext] at frames
    rw [← key.away (show 3 ≠ 2 by decide),
      ← value.away (show 4 ≠ 2 by decide)] at receiver
    rw [← key.away (show 3 ≠ 1 by decide),
      ← value.away (show 4 ≠ 1 by decide)] at backing
    refine ⟨w, valid, ⟨frames, receiver, backing.1, ?_⟩, backing.2,
      fun j h => value.fresh j (key.fresh j (forked.fresh j h)), ?_⟩
    · intro j lo hi
      change j ≤ 4 at hi
      cases Nat.lt_or_eq_of_le hi with
      | inl lt =>
        have eq : j = 3 := Nat.le_antisymm (Nat.le_of_lt_succ lt) lo
        subst j
        rw [value.away (show 4 ≠ 3 by decide), key.here, yNext]
        exact .inr rfl
      | inr eq =>
        subst j
        rw [value.here, zNext]
        exact .inr rfl
    · simp only [tags, arg, tbRetagParamsLoop,
        lookupLocalFacts, lookupPointeeSize, step, index, keyStep, valueStep,
        yNext, zNext]
      rfl

private theorem start {fn : Nat} {name : String}
    (stored : Stored kw vw page bs) (fit : i < 2 ^ 64) (a : Tail e)
    (static : BodyStaticAdmittedTb program b = true)
    (body : Trusted.MirSemantics.getElem? program.bodies fn = some b)
    (identity : b.identity = name) (tm : b.tbMeta = {}) (vt : b.vtables = [])
    (args : (b.locals.drop 1).take b.argumentCount = params a)
    (next : StateTb → Prop)
    (useState : ∀ s x, Running ⟨kw, vw, page, bs⟩ e page s x →
      (x.path 1).tip = 2 → next
        (EditContext.first s {id := 1} x fn b (values i a)
          (tags a (receiverTag e) (receiverTag e + 1)))) :
    let q : Query := ⟨values i a, caller page bs e⟩
    EditExec.Started fn name q ∧
      ∃ st, initStateTbWith (api fn) tbProgramMeta q = .ok st ∧ next st := by
  let m := caller page bs e
  let s := seed m (params a) (values i a)
  have valid := validArgs stored fit a args tm vt
  let ⟨y, ok, saved, tip, fresh, step⟩ := retag (s := s) stored
    (CountRoots.regs_preserves m).2.1 i a
  have init := SharedEntry.enter (y := loans y) (mi := tbProgramMeta)
    (cm := m) (tys := params a) (vals := values i a) (ts := tags a 1 3)
    valid body rfl rfl args tm vt (LeafTypes.supported static) rfl rfl
    (by cases a <;> rfl) (by cases a <;> rfl) (spans _ i a)
    (by cases a <;> rfl) (beginFrame (WriterRoots.valid m)).1 step
  exact ⟨⟨⟨b, body, identity, static, valid⟩, _, init⟩,
    _, init, useState s y (running stored i a ok saved fresh) tip⟩

private theorem enter {fn : Nat} {name : String}
    (stored : Stored kw vw page bs) (fit : i < 2 ^ 64) (a : Tail e)
    (static : BodyStaticAdmittedTb program b = true)
    (body : Trusted.MirSemantics.getElem? program.bodies fn = some b)
    (identity : b.identity = name) (tm : b.tbMeta = {}) (vt : b.vtables = [])
    (args : (b.locals.drop 1).take b.argumentCount = params a)
    (exec : ∀ s x, Running ⟨kw, vw, page, bs⟩ e page s x →
      (x.path 1).tip = 2 → Runs (api fn) tbProgramMeta (post out)
        (EditContext.first s {id := 1} x fn b (values i a)
          (tags a (receiverTag e) (receiverTag e + 1)))) :
    EditExec.Returns fn name ⟨values i a, caller page bs e⟩ out := by
  let ⟨entry, _, init, run⟩ := start (name := name) stored fit a static
    body identity tm vt args (Runs (api fn) tbProgramMeta (post out)) exec
  exact ⟨entry, TbTrace.outcome init run⟩

theorem key (stored : Stored kw vw page bs) (i : Nat) (fit : i < 2 ^ 64)
    (delta : Int)
    (exec : ∀ s x, Running ⟨kw, vw, page, bs⟩ .none page s x →
      (x.path 1).tip = 2 → Runs (api 12) tbProgramMeta (post out)
        (EditContext.first s {id := 1} x 12 body_12
          (EditInput.shift page bs i delta).args [tag 3, .none, .none])) :
    EditExec.Returns 12 EditExec.keyName (EditInput.shift page bs i delta)
      out :=
  enter stored fit (.shift delta) EditTypes.key rfl rfl rfl rfl rfl exec

theorem value (stored : Stored kw vw page bs) (i : Nat) (fit : i < 2 ^ 64)
    (delta : Int)
    (exec : ∀ s x, Running ⟨kw, vw, page, bs⟩ .none page s x →
      (x.path 1).tip = 2 → Runs (api 9) tbProgramMeta (post out)
        (EditContext.first s {id := 1} x 9 body_9
          (EditInput.shift page bs i delta).args [tag 3, .none, .none])) :
    EditExec.Returns 9 EditExec.valueName (EditInput.shift page bs i delta)
      out :=
  enter stored fit (.shift delta) EditTypes.value rfl rfl rfl rfl rfl exec

theorem replace (stored : Stored kw vw page bs) (i : Nat) (fit : i < 2 ^ 64)
    (v : Bytes) (small : v.length < 2 ^ 63)
    : EditExec.Started 0 EditExec.replaceName (EditInput.replace page bs i v) :=
  (start stored fit (.replace v small) EditTypes.replace rfl rfl rfl rfl rfl
    (fun _ => True) (fun _ _ _ _ => trivial)).1

-- Supply the loop's output in a fresh frame at the first StorageLive
-- for the suffix. Retagging and allocation setup still come from entry.
theorem replaceFrom (stored : Stored kw vw page bs) (a : EditTail.Plan)
    (fit : a.index < 2 ^ 64) (small : a.data.length < 2 ^ 63)
    {dst : Bytes}
    (exec : ∀ s x, Running ⟨kw, vw, page, bs⟩ (.one a.data) page s x →
      (x.path 1).tip = 2 →
      Runs (api 0) tbProgramMeta (post (caller dst bs (.one a.data)))
        (EditContext.atFrame s {id := 1} x 0 38 7
          (EditTail.slots a) EditTail.tags)) :
    EditTail.Replaced a bs page dst := by
  let next := fun s => Runs (api 0) tbProgramMeta
    (post (caller dst bs (.one a.data))) (EditTail.resume a s)
  let ⟨_, initial, init, run⟩ :=
    start (fn := 0) (name := EditExec.replaceName) stored fit (.replace a.data small)
      EditTypes.replace rfl rfl rfl rfl rfl next exec
  let ⟨last, o, reached, step, ok⟩ := Runs.result run
  exact ⟨initial, last, init, reached, ok ▸ step⟩

theorem insert (stored : Stored kw vw page bs) (i : Nat) (fit : i < 2 ^ 64)
    (k v : Bytes) (ks : k.length < 2 ^ 63) (vs : v.length < 2 ^ 63)
    : EditExec.Started 1 EditExec.insertName (EditInput.insert page bs i k v) :=
  (start stored fit (.insert k v ks vs) EditTypes.insert rfl rfl rfl rfl rfl
    (fun _ => True) (fun _ _ _ _ => trivial)).1

theorem insertFrom (stored : Stored kw vw page bs) (a : InsertTail.Plan)
    (fit : a.i < 2 ^ 64) (ks : a.key.length < 2 ^ 63)
    (vs : a.val.length < 2 ^ 63) {dst : Bytes}
    (exec : ∀ s x, Running ⟨kw, vw, page, bs⟩ (.two a.key a.val) page s x →
      (x.path 1).tip = 2 →
      Runs (api 1) tbProgramMeta (post (caller dst bs (.two a.key a.val)))
        (EditContext.atFrame s {id := 1} x 1 81 7
          (InsertTail.slots a) InsertTail.tags)) :
    InsertTail.Inserted a bs page dst := by
  let next := fun s => Runs (api 1) tbProgramMeta
    (post (caller dst bs (.two a.key a.val))) (InsertTail.resume a s)
  let ⟨_, initial, init, run⟩ :=
    start (fn := 1) (name := EditExec.insertName) stored fit
      (.insert a.key a.val ks vs) EditTypes.insert rfl rfl rfl rfl rfl next exec
  let ⟨last, o, reached, step, ok⟩ := Runs.result run
  exact ⟨initial, last, init, reached, ok ▸ step⟩

-- remove has no argument after the index. Its separate capture has the
-- same receiver layout and entry retagging as the two update helpers.
theorem remove {p : Program} {mi : TbProgramMeta} {fn : Nat}
    (stored : Stored kw vw page bs) (fit : i < 2 ^ 64)
    (static : BodyStaticAdmittedTb p b = true)
    (body : Trusted.MirSemantics.getElem? p.bodies fn = some b)
    (width : p.pointerWidthBits = 64) (version : p.mirProfileVersion = 3)
    (tm : b.tbMeta = {}) (vt : b.vtables = []) (empty : p.vtables = [])
    (ctl : lookupBodyTbMeta fn {} mi.bodyMeta = {})
    (args : (b.locals.drop 1).take b.argumentCount =
      [.ref .mut ty_3, .int .isize false])
    (next : StateTb → Prop)
    (useState : ∀ s x, Running ⟨kw, vw, page, bs⟩ .none page s x →
      (x.path 1).tip = 2 → next
        (EditContext.first s {id := 1} x fn b
          [.ptr builder, word i] [tag 3, .none])) :
    let q : Query := ⟨[.ptr builder, word i], caller page bs .none⟩
    ValidEntryArgsTb b q ∧
      ∃ st, initStateTbWith (entryProgForBody p fn) mi q = .ok st ∧ next st := by
  let m := caller page bs .none
  let s := seed m (params .remove) (values i .remove)
  have valid := validArgs (b := b) stored fit .remove args tm vt
  let ⟨y, ok, saved, tip, fresh, step⟩ := retag (s := s) stored
    (CountRoots.regs_preserves m).2.1 i .remove
  have init := SharedEntry.enter (y := loans y) (mi := mi)
    (cm := m) (tys := params .remove) (vals := values i .remove)
    (ts := tags .remove 1 3) valid body width version args tm vt
    (LeafTypes.supported static) empty ctl rfl rfl (spans _ i .remove) rfl
    (beginFrame (WriterRoots.valid m)).1 step
  exact ⟨valid, _, init, useState s y (running stored i .remove ok saved fresh) tip⟩

end EditStart
