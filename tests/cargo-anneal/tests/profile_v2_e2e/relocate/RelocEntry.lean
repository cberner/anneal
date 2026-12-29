-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import RelocUnique

namespace Reloc
open Spec

theorem untyped {k : Kind} {r : Plan} {c : Config} {p : Page} {sum n : Nat}
    {m out : Memory} {dest : Option Page}
    (sub : Executes k r Input.helper
      [tree c (header p sum n), .page p, .map] m (answer dest)
      (tree c (header p sum n)) out) :
    Executes k r Input.untyped [tree c (header p sum n), .map] m
      (changed dest) (tree c (headerAfter p sum n dest)) out := by
  refine ⟨rfl, .enter rfl rfl rfl rfl (.done rfl) ?_⟩
  refine .jump rfl (.descend rfl rfl rfl sub.2 ?_)
  cases dest
  · refine .call rfl .branch (.jump rfl (.jump rfl ?_))
    exact .jump rfl (.jump rfl (.jump rfl (.done rfl)))
  · refine .call rfl .branch (.jump rfl (.jump rfl ?_))
    refine .enter rfl rfl rfl rfl (.done rfl) ?_
    exact .jump rfl (.jump rfl (.jump rfl (.done rfl)))

theorem fixedWidth {k : Kind} {r : Plan} {f : Frame} :
    Run k r k.fixed (width k.width) unitVal f 0 (init []) f := by
  cases k
  · exact .call rfl .wordSize (.done rfl)
  · exact .done rfl

-- The typed method copies the root and clones the allocator and queue
-- for a temporary untyped tree. Only the true arm reads its new header
-- and writes the typed root.
theorem viaUntyped {k : Kind} {r : Plan} {c : Config}
    {v : Nat} {fields : List Data} {after : Data} {m out : Memory} {b : Bool}
    (match_ : Matches k c)
    (unchanged : b = false → after = .tagged v fields)
    (sub : Executes k r Input.untyped [tree c (.tagged v fields), .map] m
      (ok (flag b)) (tree c after) out) :
    Executes k r k.typed [typed (.tagged v fields), .map] m
      (ok (flag b)) (typed after) out := by
  unfold tree at sub
  rw [match_.1, match_.2] at sub
  cases k <;> refine ⟨rfl, .enter rfl rfl rfl rfl (.done rfl) ?_⟩
  all_goals
    refine .call rfl .cloneAllocator (.call rfl .cloneQueue ?_)
    refine .enter rfl rfl rfl rfl fixedWidth (.enter rfl rfl rfl rfl fixedWidth ?_)
    refine .enter rfl rfl rfl rfl (.done rfl) ?_
    refine .enter rfl rfl rfl rfl (by exact sub.2) ?_
    refine .call rfl .branch (.jump rfl ?_)
    cases b
    · have h := unchanged rfl
      subst after
      refine .jump rfl (.jump rfl (.jump rfl ?_))
      exact .drop rfl .tree (.jump rfl (.done rfl))
    · refine .jump rfl (.jump rfl (.enter rfl rfl rfl rfl (.done rfl) ?_))
      exact .jump rfl (.drop rfl .tree (.jump rfl (.done rfl)))

theorem empty : Empty := by
  intro k r c s _
  have run : Executes k r Input.untyped [tree c absent, .map] (initial s)
      (ok (flag false)) (tree c absent) (initial s) :=
    ⟨rfl, .enter rfl rfl rfl rfl (.done rfl) (.jump rfl (.jump rfl (.done rfl)))⟩
  exact ⟨run.exactRun, fun h => (viaUntyped h (fun _ => rfl) run).exactRun⟩

end Reloc
