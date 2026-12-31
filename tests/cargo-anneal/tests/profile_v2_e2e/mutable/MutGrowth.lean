-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import OrderedSpec
import SpliceGrowth
import WordOrder
import Map
import MutRunClient
import MutUnique

namespace MutCursor.Growth
open Spec TreeEdit.Flush.Sample
open FillBounds.Sample (item)
open RunClient (origin)
open Scan (ok absent)

def profile : Profile := ⟨true, words, ⟨rfl, rfl⟩, WordOrder.total base⟩

-- The first four public insertions must succeed even if every attempt
-- to allocate a page would fail. Only close needs a real page supply.
def reads : Storage profile :=
  ⟨fun _ _ _ => .failed prior absent, fun _ _ _ _ => .failed prior absent,
    ⟨reliable, prior⟩, ⟨reliable, prior⟩, ⟨reliable, prior⟩, ⟨reliable, prior⟩⟩

def stage (xs : List Entry) := RunClient.stage .left xs

private theorem push (laws : Law) {xs} (ready : Ready profile origin (stage xs) xs [])
    (e : Entry) (typed : Typed profile e) (fits : limits e = none)
    (order : FitsAt words xs [] e.1) (small : size (xs ++ [e]) < threshold) :
    ∃ y, Call reads origin (stage xs) xs [] (.insert .left e)
      origin (stage (xs ++ [e])) (xs ++ [e]) [] y ∧ y.out = accepted := by
  rcases RunClient.push (d := .left) (xs := xs) laws reads rfl ready typed fits order with
    ⟨_, y, call, out, _⟩ | ⟨full, _⟩
  · exact ⟨y, call, out⟩
  · exact False.elim ((Nat.not_le_of_lt small) full)

private theorem preserves {s l r out t log}
    (saw : Peeked reads origin s l r .left out t log) (pending : s.run ≠ absent) :
    t = s := by
  cases saw with
  | buffered => rfl
  | idle ready _ => cases ready <;> exact False.elim (pending rfl)

private theorem copied (laws : Law) (ready : Ready profile origin (stage four) four []) :
    ∃ y, Call reads origin (stage four) four [] (.peek .left)
      origin (stage four) four [] y ∧ y.out = ok (Scan.present (copiedPair (item 9))) ∧
      ReturnedGuards profile origin y.out (item 9) (Update.Guard.Quiet true) := by
  rcases laws.peeking _ _ _ _ _ ready .left reads with done | fail
  · obtain ⟨out, t, log, saw, gives, _, ran⟩ := done
    have same := preserves saw (by intro h; cases h)
    subst t
    have data : Gives profile origin (some (item 9)) out := gives
    cases data with
    | page back _ =>
      obtain ⟨_, _, _, stored, _⟩ := back
      cases stored
    | copy =>
      exact ⟨⟨_, log, .skip⟩,
        ⟨⟨rfl, rfl, rfl, rfl, _, rfl, saw, gives⟩, ran, ready⟩, rfl,
        laws.guards.read _ _ (item 9) _ gives⟩
  · obtain ⟨_, _, _, _, bad, _⟩ := fail
    generalize eq : stage four = s at bad
    generalize left : four = l at bad
    generalize right : ([] : List Entry) = r at bad
    cases bad with
    | settle no =>
      obtain ⟨_, _, denied⟩ := no
      cases denied
    | visit _ fail => exact False.elim fail.unreliable

def add (n : Nat) : Request × Storage profile := (.insert .left (item n), reads)
def requests := [add 1, add 3, add 7, add 9, (.peek .left, reads)]

private theorem typed (n : Nat) : Typed profile (item n) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

private theorem orderedBefore {xs : List Entry} {k}
    (smaller : ∀ x, x ∈ xs → rank x.1 < rank k) : FitsAt words xs [] k :=
  ⟨smaller, fun _ h => by cases h⟩

-- Fund only this exact replacement. Changing the saved page, even
-- while leaving its cursor representation unchanged, loses the grant.
private def allocate (i : Image) (h : Home) (xs : List Entry) :
    Allocation profile i h xs :=
  match h with
  | ⟨none, [], [], [], [], []⟩ =>
    if eq : xs = four then
      .grant seed empty ⟨rfl, MapProof.separator_law.2.1 _,
        by rw [eq]; rfl, by rw [eq]; rfl, trivial,
        { initial with
          base := (fun _ _ bad => nomatch bad)
          openPath := (fun _ m => nomatch m) }, supply.1⟩
    else .failed prior absent
  | _ => .failed prior absent

def funded := { reads with allocate }

private theorem canonical {h desc xs} (p : Pending profile origin h desc xs)
    (before : four = (h.live desc xs).before) :
    h = vacantHome ∧ desc = false ∧ xs = four := by
  have home := RunClient.vacant p.anchored
  subst h
  cases desc with
  | false => exact ⟨rfl, rfl, before.symm⟩
  | true => cases before

private theorem save (laws : Law) (ready : Ready profile origin (stage four) four []) :
    ∃ j, Closed funded origin (stage four) four [] false j ∧
      Spliced profile origin j vacantHome false four seed empty ∧
      Finished (stage four) false accepted (clean j.root absent)
        (flushLog profile origin vacantHome false four accepted j.root) := by
  rcases laws.closing _ _ _ _ _ ready funded false with ok | no
  · obtain ⟨j, closed⟩ := ok
    obtain ⟨t, log, saved, _, _, finished⟩ := closed.finish
    generalize eq : stage four = s at saved
    cases saved with
    | idle clear => rw [← eq] at clear; cases clear
    | @flushed h desc xs _ _ rebuilt before _ =>
      obtain ⟨rfl, rfl, rfl⟩ := canonical rebuilt.pending before
      exact ⟨_, closed, rebuilt.installed, finished⟩
  · obtain ⟨_, _, _, _, _, _, pending, before, _, denied, _⟩ := no
    obtain ⟨rfl, rfl, rfl⟩ := canonical pending before
    cases denied

-- The 16-byte base pages in SpliceGrowth force a split with four word
-- pairs. Check that consuming close cannot leave the old empty header,
-- even with the same successful result and splice transcript.
theorem grow {p} (checked : Ordered.specs.property p) :
    ∃ first replies j, Open false absent .unbounded (ok (stage []).live) first ∧
      History profile origin (stage []) [] [] requests origin (stage four) four [] replies ∧
      replies.map Reply.out =
        [accepted, accepted, accepted, accepted, ok (Scan.present (copiedPair (item 9)))] ∧
      ReturnedGuards profile origin (ok (Scan.present (copiedPair (item 9)))) (item 9)
        (Update.Guard.Quiet true) ∧
      Closed funded origin (stage four) four [] false j ∧
      j.height = 2 ∧ j.rows = four ∧ Exact [] j.rows replies ∧
      Spliced profile origin j vacantHome false four seed empty ∧
      ¬Consumed (stage four) false accepted (clean absent absent)
        (flushLog profile origin vacantHome false four accepted j.root) ∧
      Finished (stage four) false accepted (clean j.root absent)
        (flushLog profile origin vacantHome false four accepted j.root) := by
  have laws : Law := checked.2.2.2.2.1.edits
  obtain ⟨_, _, _, first, _, path, _, opened⟩ :=
    laws.opening.success profile origin trivial false .unbounded trivial
  cases path
  have ready : Ready profile origin (stage []) [] [] := .resting trivial .empty
  obtain ⟨u, one, out1⟩ := push laws ready (item 1) (typed _) rfl
    (orderedBefore (fun _ h => by cases h)) (by decide)
  obtain ⟨v, two, out2⟩ := push laws one.next (item 3) (typed _) rfl
    (orderedBefore (by
      intro x m
      simp only [List.nil_append, List.mem_singleton] at m
      subst x
      decide)) (by decide)
  obtain ⟨w, three, out3⟩ := push laws two.next (item 7) (typed _) rfl
    (orderedBefore (by
      intro x m
      simp only [List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil,
        or_false] at m
      rcases m with rfl | rfl <;> decide)) (by decide)
  obtain ⟨x, fourth, out4⟩ := push laws three.next (item 9) (typed _) rfl
    (orderedBefore (by
      intro x m
      simp only [List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil,
        or_false] at m
      rcases m with rfl | rfl | rfl <;> decide)) (by decide)
  obtain ⟨y, peek, out5, read⟩ := copied laws fourth.next
  rw [out5] at read
  have history : History profile origin (stage []) [] [] requests origin
      (stage four) four [] [u, v, w, x, y] :=
    .step one (.step two (.step three (.step fourth (.step peek .done))))
  obtain ⟨j, closed, install, finished⟩ := save laws peek.next
  have rows := closed.rows.trans (List.append_nil four)
  have replay := (laws.exactlyOnce _ _ _ _ _ _ _ _ _ _ _ history).2.2 _ _ _ closed
  refine ⟨first, _, j, opened, history, ?_, read, closed,
    install.2.2.2.2.2.1.trans shape.2.2.2.1, rows, replay, install, ?_, finished⟩
  · simp only [List.map_cons, List.map_nil, out1, out2, out3, out4, out5]
  · intro stale
    have same := ((stale []).unique (finished.2.1 [])).2.1
    cases j with
    | mk db height view =>
      cases view with
      | none => cases rows
      | some t => cases same

end MutCursor.Growth
