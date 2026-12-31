-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableApiLaws
import UpdateVerify
import PointExamples
import Lex
import WordOrder

namespace TableApi.Examples
open Spec Point
open Dispatch (Data unit)

open Tree.Sample (cfg page valid zeros)
open Point.Fork (pages first second)

-- A fixed-width leaf: the two columns start at offsets 4 and 12.
def one : View := ⟨page 0, [], [(little 8 7, little 8 42)]⟩
def raw : Bytes := [1, 0, 1, 0] ++ little 8 7 ++ little 8 42 ++ zeros 44
def single : Store := fun p => if p.index = 0 then some raw else none

private theorem words : KeyOrder (Direct.words cfg) compareWords :=
  WordOrder.total { cfg with valueWidth := some 8 }

private theorem slices : KeyOrder (Direct.slices cfg) compareBytes :=
  ByteKeys.total { cfg with keyWidth := none, valueWidth := none }

theorem leaf : WellFormedTree (Direct.words cfg) single 0 one := by
  refine ⟨rfl, List.cons_ne_nil _ _, by decide, Fork.singleton _, ?_, ?_,
    0, valid 0 (by decide), by decide, zeros 44, rfl, rfl, by decide⟩
  · intro x hx; cases List.eq_of_mem_singleton hx; rfl
  · intro x hx; cases List.eq_of_mem_singleton hx; rfl

-- Expose the actual writer and owned calls, not just a map equation.
-- Only a hit retains another transaction. After dropping the other page
-- reference the sole remaining owner still reads the client's value.
def Queries (tb f : Bool) (h : Handles) (root tree reader key missing result : Data) :=
  let table := TableRead.table h.name reader
  let get := fun k v => Run .writeGet [writer h root, k]
    (opening h root (ok tree) ++ [⟨.get, [tree, k], v⟩]) v
  get missing (ok absent) ∧
  Run .readGetOwned [table, missing] [⟨.get, [reader, missing], ok absent⟩] (ok absent) ∧
  ∃ g : Guard,
    let hit := ok (present g.repr)
    let guard := TableRead.Owned.wrap g transaction
    get key hit ∧ Run .readGetOwned [table, key] [⟨.get, [reader, key], hit⟩, retain]
      (ok (present guard)) ∧
    TableRead.Owned.Read (TableRead.program tb) f g ⟨1, g.source.image⟩ guard result

-- Instantiate the law here so a client does not have to supply the
-- successful execution (or even the law) as a hypothesis.
private theorem api : Law := by
  obtain ⟨_, _, _, _, _, _, _, updates⟩ := Update.verify
  exact TableApi.law updates.2.2.1 updates.2.2.2.1

private theorem queries {tb f c cmp s h sum d t k q v}
    (types : Types f c) (order : KeyOrder c cmp) (wf : WellFormedTree c s d t)
    (size : (Update.rows (some t)).length < 2 ^ 64) (tk : typed f k) (tq : typed f q)
    (hit : lookup k t.rows = some v) (miss : lookup q t.rows = none) :
    ∃ bs, s t.root = some bs ∧ Queries tb f h
      (present (header (request sum) t.root t.rows.length))
      (cached (request sum) ⟨t.root, bs⟩ t.rows.length)
      (cached ⟨1, sum⟩ ⟨t.root, bs⟩ t.rows.length)
      (asValue f k) (asValue f q) (asValue f v) := by
  obtain ⟨bs, stored, _, _, _, query, _⟩ :=
    api.reads tb f c cmp types order s d (some t) wf size h sum
  obtain ⟨m, _, cm, wm, om, _⟩ := query q tq (fun _ => none)
  rw [miss] at cm
  cases m with
  | failed => cases cm
  | hit => obtain ⟨_, bad, _⟩ := cm; cases bad
  | miss =>
    obtain ⟨r, _, cr, wr, ownedRun, read⟩ := query k tk (fun _ => none)
    rw [hit] at cr
    cases r with
    | failed => cases cr
    | miss => cases cr
    | hit g =>
      obtain ⟨b, eq, _, later⟩ := read g rfl
      rw [hit] at eq
      cases eq
      have held : Held g.source ⟨1, g.source.image⟩ :=
        .later (.cloned (.clone 0)) .drop (Nat.succ_pos _)
      refine ⟨bs, stored, ?_, ?_, g, ?_, ?_, (later _ held _).mpr rfl⟩
      · exact wm
      · exact om 1
      · exact wr
      · exact ownedRun 1

theorem singletonOwned (tb : Bool) (h : Handles) :
    Queries tb true h (present (header (request 0) one.root 1))
      (cached (request 0) ⟨one.root, raw⟩ 1) (cached ⟨1, 0⟩ ⟨one.root, raw⟩ 1)
      (.word 7) (.word 8) (.word 42) := by
  obtain ⟨bs, stored, runs⟩ := queries (tb := tb) (h := h) (sum := 0)
    (k := little 8 7) (q := little 8 8) (v := little 8 42)
    (f := true) ⟨rfl, rfl⟩ words leaf (by decide) (fun _ => rfl) (fun _ => rfl)
    (by decide) (by decide)
  change some raw = some bs at stored
  cases stored
  exact runs

-- A two-leaf tree makes reversing the direction observable. The hit is
-- in the right child, the miss lies between the two stored keys.
theorem sliceOwned (tb : Bool) (h : Handles) :
    ∃ bs, pages Fork.root.root = some bs ∧ Queries tb false h
      (present (header (request 0) Fork.root.root 2))
      (cached (request 0) ⟨Fork.root.root, bs⟩ 2)
      (cached ⟨1, 0⟩ ⟨Fork.root.root, bs⟩ 2)
      (.bytes [5, 0]) (.bytes [3]) (.bytes [91, 87]) :=
  queries (sum := 0) (k := [5, 0]) (q := [3]) (v := [91, 87])
    (f := false) ⟨rfl, rfl⟩ slices Fork.tree (by decide)
    (fun h => nomatch h) (fun h => nomatch h) (by decide) (by decide)

def allow : List Page → Page → Bool := fun _ _ => true

noncomputable def branchWorld : Scan.World :=
  ⟨Direct.slices cfg, pages, compareBytes,
    Scan.probes false (Direct.slices cfg) compareBytes, allow⟩

-- [2, 6) contains both keys. Switching sides cannot return a row twice.
theorem backThenFront (h : Handles) :
    ∃ root tree v, Source false pages 0 (some Fork.root) root tree ∧
      HalfOpen h root tree false [2] [6] ∧
      Scan.Starts branchWorld (some Fork.root) (.included [2]) (.excluded [6]) v ∧
      PublicSteps false branchWorld v (.live []) [.back, .front, .back, .front]
        [.item second, .item first, .done, .done] := by
  obtain ⟨root, tree, source, _, half, _, walk⟩ := api.opens false _ _
    ⟨rfl, rfl⟩ slices pages 1 (some Fork.root) Fork.tree (by decide) h 0
  obtain ⟨v, rs, start, steps, _, normal⟩ := walk allow (.included [2]) (.excluded [6])
    ⟨by decide, fun _ h => nomatch h⟩ ⟨by decide, fun _ h => nomatch h⟩
    [.back, .front, .back, .front]
  rw [normal (fun _ _ => rfl)] at steps
  exact ⟨root, tree, v, source, half [2] [6], start, steps⟩

-- A resolver failure on the mutable table must not turn into Ok(None).
theorem openFailure (h : Handles) (e : Data) :
    let root := present (header (request 0) one.root 1)
    Run .writeGet [writer h root, .word 7] (opening h root (err e)) (err e) := by
  obtain ⟨_, _, _, failed, _⟩ := api.reads false true _ _ ⟨rfl, rfl⟩ words
    single 0 (some one) leaf (by decide) h 0
  exact (failed (.word 7) e).1

-- Empty first/last, both pop directions, and all four cursor actions.
theorem emptyEndpoints (h : Handles) (last : Bool) (a : Action) :
    Edge false false last (Direct.slices cfg) pages h absent
      (receiver (request 0).hint absent absent) (fun _ => none) (ok absent) ∧
    Pop.Empty (Direct.slices cfg) last ∧
    Pop.Delivers (Direct.slices cfg) absent last (ok absent) ∧
    Run a.outer [publicCursor absent] [] (ok absent) := by
  have reads := api.reads false false _ _ ⟨rfl, rfl⟩ slices pages 0 none rfl (by decide) h 0
  have pop := api.pops.2.1 (Direct.slices cfg) last
  exact ⟨reads.2.2.2 last _, pop.1, pop.2, (api.cursors false _ _ ⟨rfl, rfl⟩ slices a).1⟩

-- Neither field is too long on its own. One byte over the combined
-- limit is rejected by the real checkLengths path, without allocating it.
theorem rejectPair :
    Returns .checkLengths [.word 3221225472, .word 805306369]
      [⟨.width, [.word 3221225472], Dispatch.unit⟩, ⟨.width, [.word 805306369], Dispatch.unit⟩]
      (tooLarge 4026531841) :=
  api.sizes.1 3221225472 805306369

noncomputable def wordWorld : Scan.World :=
  ⟨Direct.words cfg, single, compareWords, Scan.probes true (Direct.words cfg) compareWords,
    allow⟩

private theorem peekRow {l e u v}
    (move : Across ⟨.front, true⟩ l one.rows e u v) : e = (little 8 7, little 8 42) := by
  cases move with
  | next => rfl
  | prev dir => cases dir

-- Included(7) as a lower bound leaves 7 on the right. Peek from the
-- exact cursor and read history produced by seek, not a fresh cursor.
theorem seekThenPeek (h : Handles) :
    LiveBound false true h 0 (.included (7 : BitVec 64)) ⟨one.root, raw⟩ 1 ∧
    ∃ x past finish,
      Scan.Trace wordWorld .seek
        [.mutable (Scan.fresh one.root), Scan.gap (.before (little 8 7))]
        (.live []) (.live past) (Scan.ok Scan.unit) [Scan.cursor one.root x] ∧
      CursorStep true wordWorld one ⟨.front, true⟩ (.ready x [] one.rows past)
        finish (.item (little 8 7, little 8 42)) := by
  obtain ⟨bs, stored, _, bound, _, x, l, r, split, cut, gap, _, seek⟩ :=
    api.seeks true _ _ ⟨rfl, rfl⟩ words single allow 0 (some one) leaf (by decide)
      h 0 false (.included (7 : BitVec 64)) ⟨by decide, by intro w hw; cases hw; rfl⟩
  change some raw = some bs at stored
  cases stored
  refine ⟨bound, ?_⟩
  cases l with
  | cons e es =>
    have left := cut.1 e List.mem_cons_self
    have eq := (List.cons.inj split).1
    cases eq
    cases left
  | nil =>
    change one.rows = r at split
    subst r
    rcases seek with ⟨past, trace⟩ | ⟨_, _, _, denied, _⟩
    · obtain ⟨finish, reply, validEnd, out, run, replyRun⟩ :=
        (api.cursors true _ _ ⟨rfl, rfl⟩ words ⟨.front, true⟩).2
          single allow 0 one (by decide) (.ready x [] one.rows past) gap
      have step : CursorStep true wordWorld one ⟨.front, true⟩
          (.ready x [] one.rows past) finish reply := ⟨out, run, replyRun⟩
      refine ⟨x, past, finish, trace, ?_⟩
      cases replyRun with
      | done empty => cases empty
      | error => cases validEnd
      | row move =>
        rw [← peekRow move]
        exact step
    · cases denied

-- The same gap uses Clean for a read transaction and None for a writer.
-- Keeping the receiver, result and every other event fixed rules out
-- forwarding the writer's hint from the read-only table.
theorem cursorHints (h : Handles) :
    let root := present (header (request 0) one.root 1)
    let reader := TableRead.table h.name (cached ⟨1, 0⟩ ⟨one.root, raw⟩ 1)
    let tree := cached ⟨0, 0⟩ ⟨one.root, raw⟩ 1
    let arg := input true (.included (7 : BitVec 64))
    let events := positioning one.root (.before (little 8 7)) (ok unit)
    let out := ok (publicCursor (present inner))
    Run .readLowerBound [reader, arg] (events 1 ++ [retain]) out ∧
    Run .writeLowerBound [writer h root, arg]
      (opening h root (ok tree) ++ events 0 ++ [borrowTx]) out ∧
    ¬Run .readLowerBound [reader, arg] (events 0 ++ [retain]) out := by
  have bound := (seekThenPeek h).1.1
  have clean := bound.1 1
  refine ⟨clean, bound.2.1, ?_⟩
  intro wrong
  unfold Run at clean wrong
  cases clean.symm.trans wrong

-- Both constructors keep the transaction even without an inner cursor.
-- An empty public cursor never asks the page service for a step.
theorem emptyBounds (h : Handles) (hi : Bool) (a : Action) :
    EmptyBound hi true h .unbounded ∧ EmptyBound hi false h .unbounded ∧
    Run a.outer [publicCursor absent] [] (ok absent) := by
  have w := api.seeks true _ _ ⟨rfl, rfl⟩ words single allow 0 none rfl (by decide)
    h 0 hi .unbounded trivial
  have s := api.seeks false _ _ ⟨rfl, rfl⟩ slices pages allow 0 none rfl (by decide)
    h 0 hi .unbounded trivial
  exact ⟨w.2.1, s.2.1, (api.cursors true _ _ ⟨rfl, rfl⟩ words a).1⟩

private theorem advance {x l r past} (a : Action) (e : Spec.Entry) (u v : List Spec.Entry)
    (gap : Position.valid branchWorld 1 Fork.root (.ready x l r past))
    (has : (match a.side with | .front => r | .back => l) ≠ [])
    (atRow : ∀ e' u' v', Across a l r e' u' v' → e' = e ∧ u' = u ∧ v' = v) :
    ∃ y now, Position.valid branchWorld 1 Fork.root (.ready y u v now) ∧
      CursorStep false branchWorld Fork.root a (.ready x l r past) (.ready y u v now)
        (.item e) := by
  obtain ⟨finish, reply, valid, out, run, sent⟩ :=
    (api.cursors false _ _ ⟨rfl, rfl⟩ slices a).2 pages allow 1 Fork.root (by decide)
      (.ready x l r past) gap
  have step : CursorStep false branchWorld Fork.root a (.ready x l r past) finish reply :=
    ⟨out, run, sent⟩
  cases sent with
  | done empty => exact False.elim (has empty)
  | error => cases valid
  | row move =>
    obtain ⟨rfl, rfl, rfl⟩ := atRow _ _ _ move
    exact ⟨_, _, valid, step⟩

private theorem forward {l r k peek e u v}
    (move : Across ⟨.front, peek⟩ l (k :: r) e u v) :
    e = k ∧ u = (if peek then l else l ++ [k]) ∧ v = (if peek then k :: r else r) := by
  cases move with
  | next => exact ⟨rfl, rfl, rfl⟩
  | prev dir => cases dir

private theorem reverseOne {l : List Spec.Entry} (eq : l = [first]) {e u v}
    (move : Across ⟨.back, false⟩ l [second] e u v) :
    e = first ∧ u = [] ∧ v = [first, second] := by
  cases move with
  | next dir => cases dir
  | @prev l e _ dir =>
    cases l with
    | nil => cases eq; exact ⟨rfl, rfl, rfl⟩
    | cons x xs =>
      have bad := (List.cons.inj eq).2
      have mem : e ∈ xs ++ [e] := List.mem_append_right _ (List.mem_cons_self ..)
      change xs ++ [e] = [] at bad
      rw [bad] at mem
      cases mem

-- Upper Included(2) ends the left leaf. Peek across the boundary,
-- reverse, then advance from the very same gap returned by prev.
theorem crossLeaf (h : Handles) :
    ∃ bs x past y mid z now finish,
      pages Fork.root.root = some bs ∧
      LiveBound true false h 0 (.included [2]) ⟨Fork.root.root, bs⟩ 2 ∧
      Scan.Trace branchWorld .seek
        [.mutable (Scan.fresh Fork.root.root), Scan.gap (.afterKey [2])]
        (.live []) (.live past) (Scan.ok Scan.unit) [Scan.cursor Fork.root.root x] ∧
      CursorStep false branchWorld Fork.root ⟨.front, true⟩ (.ready x [first] [second] past)
        (.ready y [first] [second] mid) (.item second) ∧
      CursorStep false branchWorld Fork.root ⟨.back, false⟩ (.ready y [first] [second] mid)
        (.ready z [] [first, second] now) (.item first) ∧
      CursorStep false branchWorld Fork.root ⟨.front, false⟩ (.ready z [] [first, second] now)
        finish (.item first) := by
  obtain ⟨bs, stored, _, bound, _, x, l, r, split, cut, gap, _, seek⟩ :=
    api.seeks false _ _ ⟨rfl, rfl⟩ slices pages allow 1 (some Fork.root) Fork.tree (by decide)
      h 0 true (.included [2]) ⟨by decide, fun _ h => nomatch h⟩
  change [first, second] = l ++ r at split
  have parts : l = [first] ∧ r = [second] := by
    cases l with
    | nil =>
      change [first, second] = r at split
      subst r
      cases cut.2 first List.mem_cons_self
    | cons k ks =>
      obtain ⟨rfl, tail⟩ := List.cons.inj split
      cases ks with
      | nil => exact ⟨rfl, tail.symm⟩
      | cons j js =>
        obtain ⟨rfl, _⟩ := List.cons.inj tail
        cases cut.1 second (.tail _ List.mem_cons_self)
  obtain ⟨rfl, rfl⟩ := parts
  rcases seek with ⟨past, trace⟩ | ⟨_, _, _, denied, _⟩
  · obtain ⟨y, mid, next, peek⟩ := advance (x := x) (l := [first]) (r := [second])
      (past := past) ⟨.front, true⟩ second [first] [second] gap (by decide) (fun _ _ _ => forward)
    obtain ⟨z, now, back, prev⟩ := advance ⟨.back, false⟩ first [] [first, second]
      next (by decide) (fun _ _ _ => reverseOne rfl)
    obtain ⟨_, _, _, step⟩ := advance ⟨.front, false⟩ first [first] [second]
      back (by decide) (fun _ _ _ => forward)
    exact ⟨bs, x, past, y, mid, z, now, _, stored, bound, trace, peek, prev, step⟩
  · cases denied

-- Denial of the first read takes the error exit on both receivers;
-- no cursor is returned and no transaction is retained.
noncomputable def deniedWorld : Scan.World := {wordWorld with allow := fun _ _ => false}

theorem deniedBound (h : Handles) (e : Data) :
    let root := present (header (request 0) one.root 1)
    let tree := treeAt 0 ⟨one.root, raw⟩ 1
    Scan.Trace deniedWorld .seek [.mutable (Scan.fresh one.root), Scan.gap .start]
      (.live []) (.failed [] one.root) (Scan.err (.failure one.root))
      [Scan.cursorValue one.root [] Scan.absent true] ∧
    refused false h root tree (input true .unbounded)
      (positioning one.root .start (err e)) e := by
  obtain ⟨bs, stored, _, bound, _⟩ := api.seeks true _ _ ⟨rfl, rfl⟩ words
    single deniedWorld.allow 0 (some one) leaf (by decide) h 0 false .unbounded trivial
  change some raw = some bs at stored
  cases stored
  have body : Scan.Trace deniedWorld .seekBody (Scan.seekArgs one.root Scan.absent .start)
      (.live []) (.failed [] one.root) (Scan.err (.failure one.root))
      [.frames [], Scan.absent, .resolver, .hint] := .fail rfl (.done rfl)
  exact ⟨.call body rfl (.call (Scan.latch_failure one.root one.root [] Scan.absent) rfl
    (.done rfl)), bound.2 e⟩

-- The singleton is both endpoints. Neither read needs a backend grant.
theorem singletonEdge (tb last : Bool) (h : Handles) :
    ∃ k v, Edge tb true last (Direct.words cfg) single h
      (present (header (request 0) one.root 1)) (cached (request 0) ⟨one.root, raw⟩ 1)
      (fun _ => none) (TableRead.Edge.Reply.pair k v).result ∧
      Delivers true k (little 8 7) ∧ Delivers true v (little 8 42) := by
  obtain ⟨bs, stored, _, _, _, _, edge⟩ := api.reads tb true _ _ ⟨rfl, rfl⟩ words
    single 0 (some one) leaf (by decide) h 0
  change some raw = some bs at stored
  cases stored
  obtain ⟨reply, _, correct, run⟩ := edge last (fun _ => none)
  cases reply with
  | failed => cases correct.2
  | pair k v =>
    obtain ⟨_, _, _, a, b, eq, key, val, _⟩ := correct
    have expected : TableRead.Edge.endpoint last one.rows = some (little 8 7, little 8 42) :=
      by cases last <;> rfl
    rw [expected] at eq
    cases eq
    exact ⟨k, v, run, key, val⟩

-- Mutation additionally requires the law's backend contract and grants.
-- They constrain storage, not the result of any public MIR call.
theorem singletonPop {σ : Type} (a : Direct.Backend σ) (start : σ)
    (d : PageLog.Directory) (contract : a.Contract (Direct.words cfg))
    (tracks : a.Tracks start d)
    (ready : TreeEdit.Starts (Direct.words cfg) d (a.read start) 0 one) (last : Bool) :
    ∃ x, Pop.Located true (Direct.words cfg) compareWords (a.read start) last 0 one x
        (little 8 7, little 8 42) [] ∧
      ∀ j w g sum, Pop.Grants (Direct.words cfg) (fun a _ => a) d (a.read start)
        one last x j w g → Pop.Popped a true (Direct.words cfg) compareWords start 0 one
          last x (little 8 7, little 8 42) [] j w g sum := by
  obtain ⟨x, e, kept, loc, pop⟩ := api.pops.2.2.1 cfg σ a start d contract tracks 0 one ready last
  have eq := loc.split
  cases last with
  | false =>
    change [(little 8 7, little 8 42)] = e :: kept at eq
    cases eq
    exact ⟨x, loc, pop⟩
  | true =>
    change [(little 8 7, little 8 42)] = kept ++ [e] at eq
    have len := congrArg List.length eq
    rw [List.length_append] at len
    have nil : kept = [] := List.eq_nil_of_length_eq_zero (Nat.succ.inj len.symm)
    subst kept
    cases eq
    exact ⟨x, loc, pop⟩

end TableApi.Examples
