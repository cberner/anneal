-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LeafCastStep

namespace LeafCast
open Trusted.MirSemantics Spec LeafBuild BuilderBudget
open LeafExec (Encoded)
open LeafInput (inputs memory)
open LeafMir (tbProgramMeta)
open LeafCall (api)

-- Pass the returned builder and page to the next call. Each call gets
-- two fresh shared inputs. The success premise constrains neither the
-- return value nor any returned bytes, counter or offsets.
def query (m : CallerMemory) (a : Entry) : Query :=
  ⟨LeafStart.values (some a), ⟨m.allocations ++ inputs a⟩⟩

def keep (out : Out) : CallerMemory := ⟨out.callerMem.allocations.take 2⟩

inductive Series : CallerMemory → List Entry → CallerMemory → Prop where
  | nil (m) : Series m [] m
  | cons {m a out xs last}
      (call : BehaviorTbWith (api 1) tbProgramMeta (query m a) (.returned out))
      (tail : Series (keep out) xs last) : Series m (a :: xs) last

def Success (c : Config) (old : Bytes) (xs : List Entry) :=
  let l := layout c xs
  let first := l.new old
  ∃ bs last, Encoded l first bs ∧ Series (memory first.page bs []) xs last

noncomputable def checks (l : Layout) (done : List Entry) :=
  (Narrow.leafCount, l.count) ::
    Narrow.entries l.config l.keys.base l.values.base done

-- A successful prefix of real calls reaches the failing call. Its
-- checks include the original count and use the full key reservation.
def FirstFailure (c : Config) (old : Bytes) (xs : List Entry) :=
  let l := layout c xs
  let first := l.new old
  ∃ done a rest s init bs, xs = done ++ a :: rest ∧
    Encoded l first init ∧
    Series (memory first.page init []) done (memory s.page bs []) ∧
    Prefix l old done s ∧ Encoded l s bs ∧
    Narrow.Clean (checks l done) ∧ Failed l done s bs a

variable {c : Config} {l : Layout} {old : Bytes} {xs done rest : List Entry}
  {a : Entry} {s : LeafBuild.State} {bs init : List AllocByte}
  {m start last : CallerMemory} {out : Out}

theorem Series.snoc (path : Series start done m)
    (call : BehaviorTbWith (api 1) tbProgramMeta (query m a) (.returned out)) :
    Series start (done ++ [a]) (keep out) := by
  induction path with
  | nil => exact .cons call (.nil _)
  | cons step _ ih => exact .cons step (ih call)

private theorem Series.pop {page next : Bytes} {saved : List AllocByte}
    {name : String}
    (path : Series (memory page bs []) (a :: rest) last)
    (run : LeafExec.Returns 1 name (LeafInput.append page bs a)
      (memory next saved (inputs a))) :
    Series (memory next saved []) rest last := by
  cases path with
  | cons step tail =>
    have eq := TerminalOut.returned.inj (run.exactResult.2.2.2 _ step)
    cases eq
    exact tail

private theorem Aborts.noReturn {q : Query} (bad : Aborts q m)
    (step : BehaviorTbWith (api 1) tbProgramMeta q (.returned out)) : False := by
  let ⟨_, _, _, _, _, only⟩ := bad
  cases only _ step

private theorem Failed.excludes (bad : Failed l done s bs a)
    (path : Series (memory s.page bs []) (a :: rest) last) : False := by
  cases path with
  | cons step _ =>
    cases bad with
    | key _ _ _ abort | value _ _ _ _ abort => exact abort.noReturn step

private theorem entries_append (c : Config) (k v : Nat)
    (done rest : List Entry) :
    Narrow.entries c k v (done ++ rest) =
      Narrow.entries c k v done ++
      Narrow.entries c (k + (done.map Prod.fst).flatten.length)
        (v + (done.map Prod.snd).flatten.length) rest := by
  induction done generalizing k v with
  | nil => rfl
  | cons e done ih =>
    simp only [List.cons_append, Narrow.entries, ih, List.map_cons,
      List.flatten_cons, List.length_append, Nat.add_assoc, List.append_assoc]

private theorem checks_append (l : Layout) (done rest : List Entry) :
    checks l (done ++ rest) = checks l done ++
      Narrow.entries l.config (keyPos l done) (valuePos l done) rest := by
  unfold checks
  rw [entries_append, List.cons_append]
  rfl

private theorem cleanAppend {xs ys : List Narrow.Check}
    (x : Narrow.Clean xs) (y : Narrow.Clean ys) : Narrow.Clean (xs ++ ys) :=
  fun z hit => (List.mem_append.mp hit).elim (x z) (y z)

private theorem cleanField {w : Option Nat} {site : Narrow.Site} {n : Nat}
    (ok : w = none → site.Exact n) : Narrow.Clean (Narrow.field w site n) := by
  cases w with
  | some _ => exact fun _ h => nomatch h
  | none =>
    intro x hit
    cases List.eq_of_mem_singleton hit
    exact ok rfl

private theorem Succeeded.clean (ok : Succeeded l old done s bs a)
    (previous : Narrow.Clean (checks l done)) :
    Narrow.Clean (checks l (done ++ [a])) := by
  rw [checks_append, Narrow.entries, Narrow.entries, List.append_nil]
  exact cleanAppend previous
    (cleanAppend (cleanField ok.key) (cleanField ok.value))

private theorem Failed.denied (bad : Failed l done s bs a) :
    ¬Narrow.Pass (checks l (done ++ a :: rest)) := by
  rw [checks_append, Narrow.entries]
  intro passed
  cases bad with
  | key var _ panic _ =>
    apply Narrow.denied panic
    apply passed (Narrow.keyEnd, keyPos l done + a.1.length)
    rw [var]
    exact List.mem_append.mpr (.inr (.head _))
  | value _ var _ panic _ =>
    apply Narrow.denied panic
    apply passed (Narrow.valueEnd, valuePos l done + a.2.length)
    rw [var]
    exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inr (.head _))))

def Result (c : Config) (old : Bytes) (xs : List Entry) :=
  (Success c old xs ∧ Narrow.Clean (Narrow.leafChecks c xs)) ∨
  (FirstFailure c old xs ∧ ¬Success c old xs ∧
    ¬Narrow.Pass (Narrow.leafChecks c xs))

-- Keep a concrete path to the current prefix and show that *any*
-- successful series must resume from the very same memory.
private theorem scan (h : Inputs c old xs)
    (first : Encoded (layout c xs) ((layout c xs).new old) init)
    (split : xs = done ++ rest)
    (before : Prefix (layout c xs) old done s)
    (saved : Encoded (layout c xs) s bs)
    (clean : Narrow.Clean (checks (layout c xs) done))
    (path : Series (memory ((layout c xs).new old).page init []) done
      (memory s.page bs []))
    (resume : Success c old xs →
      ∃ last, Series (memory s.page bs []) rest last) :
    Result c old xs := by
  induction rest generalizing done s bs with
  | nil =>
    rw [List.append_nil] at split
    subst done
    exact .inl ⟨⟨init, _, first, path⟩, clean⟩
  | cons a rest ih =>
    let ⟨current, record, step⟩ := append h split before
    have same : current = bs := Except.ok.inj (record.symm.trans saved)
    subst current
    cases step with
    | inl ok =>
      let ⟨out, encoded, result⟩ := ok.call
      have cut : xs = (done ++ [a]) ++ rest := by
        rw [List.append_assoc]; exact split
      refine ih cut ok.next encoded (ok.clean clean)
        (path.snoc result.exactResult.2.2.1) ?_
      intro all
      let ⟨last, remaining⟩ := resume all
      exact ⟨last, remaining.pop result⟩
    | inr bad =>
      right
      refine ⟨⟨done, a, rest, s, init, bs, split, first, path, before, saved,
        clean, bad⟩, ?_, ?_⟩
      · intro all
        let ⟨_, remaining⟩ := resume all
        exact bad.excludes remaining
      · have denied := bad.denied (rest := rest)
        rw [← split] at denied
        exact denied

theorem series (h : Inputs c old xs) : Result c old xs := by
  have before := initial h
  let ⟨init, stored⟩ := materialize h before (Nat.zero_le _)
  refine scan (init := init) (done := []) (rest := xs) h stored.encoded rfl
    before stored.encoded ?_ (.nil _) ?_
  · change Narrow.Clean [(Narrow.leafCount, xs.length)]
    intro x hit
    cases List.eq_of_mem_singleton hit
    exact (Narrow.leafCountChecks.2 _
      (Nat.lt_trans h.count (by decide))).2.1 h.count
  · intro ok
    let ⟨bs, last, encoded, path⟩ := ok
    have same : bs = init := Except.ok.inj (encoded.symm.trans stored.encoded)
    subst bs
    exact ⟨last, path⟩

theorem pass (h : Inputs c old xs) :
    Success c old xs ↔ Narrow.Pass (Narrow.leafChecks c xs) := by
  cases series h with
  | inl ok =>
    refine ⟨?_, fun _ => ok.1⟩
    intro _ x hit
    exact ⟨.empty, _, _, _, _, ok.2 x hit .empty⟩
  | inr bad =>
    exact ⟨fun yes => False.elim (bad.2.1 yes),
      fun yes => False.elim (bad.2.2 yes)⟩

-- A caller with an allocation grant can discharge the narrowing premise
-- from a successful execution, including on oversized batches.
theorem grant {p : Page} (buf : Buffer c p old (leafSize c xs))
    (nonempty : xs ≠ []) (count : xs.length < 65536)
    (keys : Width c.keyWidth (xs.map Prod.fst))
    (values : Width c.valueWidth (xs.map Prod.snd))
    (ok : Success c old xs) : Narrow.Pass (Narrow.leafChecks c xs) :=
  (pass ⟨nonempty, count, keys, values, buf.room, buf.slice⟩).mp ok

end LeafCast
