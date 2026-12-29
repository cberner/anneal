-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ScanProgress
import ScanCalls

namespace Scan
open Spec

variable {w : World} {h : Nat} {source : Option View}
variable {a b : Endpoint Bytes} {xs : List Entry} {v : Data}

private theorem latched_tail (w : World) (s : Slots) (done : List Page)
    (q : Page) (ds : List Side) :
    Executes w (s.value true) (.failed done q) ds (List.replicate ds.length .previousIo) := by
  induction ds with
  | nil => exact .stop
  | cons d ds ih =>
    rw [List.length_cons, List.replicate_succ]
    exact .previousIo (previous_io w s _ d) ih

private theorem pop_normal {d : Side} {e : Entry} {rest : List Entry}
    (pop : Consume d xs e rest) (ds : List Side) :
    normal xs (d :: ds) = .item e :: normal rest ds := by
  cases pop with
  | front => rfl
  | back => simp [normal, List.reverse_append]

private theorem execute (ord : KeyOrder w.cfg w.cmp)
    (route : Routing w.cfg w.cmp w.search)
    (width : w.cfg.keyWidth = w.cfg.valueWidth)
    (domain : Snapshot w h source) (inv : Remaining w h a b source xs v)
    (past : List Page) (ds : List Side) :
    ∃ rs, Executes w v (.live past) ds rs ∧ Answers xs ds rs ∧
      (Reliable w → rs = normal xs ds) := by
  induction ds generalizing v past xs with
  | nil => exact ⟨[], .stop, .stop, fun _ => rfl⟩
  | cons d ds ih =>
    cases progress ord route width domain inv d past with
    | @done done lo hi empty _ proof =>
      subst xs
      let ⟨rs, run, answers, normals⟩ := ih (Remaining.closed lo hi) done
      refine ⟨.done :: rs, .done proof run, .empty d answers, ?_⟩
      intro reliable
      rw [normals reliable]
      cases d <;> rfl
    | @item done e rest output g pop backed rem _ proof =>
      let ⟨rs, run, answers, normals⟩ := ih rem done
      refine ⟨.item e :: rs, .item backed proof run, ?_, ?_⟩
      · cases pop with
        | front => exact .front _ answers
        | back => exact .back _ answers
      · intro reliable
        rw [normals reliable, pop_normal pop]
    | @failed done p s denied _ proof =>
      refine ⟨_, .failed denied proof (latched_tail w s done p ds), .error d p, ?_⟩
      intro reliable
      rw [reliable done p] at denied
      cases denied

theorem seek_law (ord : KeyOrder w.cfg w.cmp)
    (route : Routing w.cfg w.cmp w.search)
    (width : w.cfg.keyWidth = w.cfg.valueWidth) : SeekLaw w := by
  intro h t small tree g _ pre old failed past
  let ⟨l, r, x, cut, path, down⟩ := seek ord route tree g
  exact ⟨x, l, r, path.rows, cut, path, down, seek_to width down (path.depth small)
    past pre (priorLeaf old) failed⟩

theorem iterate (ord : KeyOrder w.cfg w.cmp)
    (route : Routing w.cfg w.cmp w.search)
    (width : w.cfg.keyWidth = w.cfg.valueWidth)
    (domain : Snapshot w h source) (a b : Endpoint Bytes) : Iteration w source a b := by
  intro ds
  let ⟨v, start, inv⟩ := start_range ord route domain a b
  let ⟨rs, run, answers, normals⟩ := execute ord route width domain inv [] ds
  exact ⟨v, rs, start, run, answers, normals, run.observed start⟩

theorem laws (ord : KeyOrder w.cfg w.cmp)
    (route : Routing w.cfg w.cmp w.search)
    (width : w.cfg.keyWidth = w.cfg.valueWidth) : Laws w :=
  ⟨deterministic w, seek_law ord route width,
    fun h t tree => ((MapProof.map_laws w.cfg w.cmp ord).2 w.store h t tree).2.1,
    fun _ _ domain a b _ _ => start_range ord route domain a b,
    fun _ _ domain _ _ _ _ inv => progress ord route width domain inv,
    fun _ _ domain a b _ _ => iterate ord route width domain a b,
    exhausted_driver w, first_failure w, previous_io w⟩

end Scan
