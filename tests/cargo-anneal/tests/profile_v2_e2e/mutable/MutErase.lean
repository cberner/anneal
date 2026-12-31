-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutPop

namespace MutCursor
open Spec
open Scan (Data ok absent present flag)

def eraseHandler : Side → Nat
  | .right => 111
  | .left => 112

def eraseAction : Side → Method
  | .right => .deleteRight
  | .left => .deleteLeft

def takeSide : Side → Method
  | .right => .takeNext
  | .left => .takePrev

theorem deletes (d : Side) : Handler (eraseHandler d) (eraseAction d) := by
  cases d <;> constructor

-- Only the Some branch installs a pending seek. Both an endpoint and
-- a failed storage call skip the mapper entirely.
inductive Save : Data → Data → Data → Prop where
  | pair (key : Bytes) (k v : Data) :
    Save (ok (present (.fields [.vector key, k, v])))
      (ok (present (.fields [k, v]))) (present (.vector key))
  | empty : Save (ok absent) (ok absent) absent
  | fault (e : Error) : Save e.result e.result absent

variable {s t : State} {d : Side} {root pos next reply out key : Data}
variable {first log : List Event}

theorem erase_body
    (take : Body .takeEntry (clean root pos) [d.value] reply (clean next key) log) :
    Callback (eraseAction d) (.tag (eraseHandler d) []) (clean root pos) reply
      (clean next key) log := by
  have pop : Body (takeSide d) (clean root pos) [] reply (clean next key) log := by
    intro rest
    cases d <;> exact .call (take rest) rfl (.done rfl)
  intro rest
  cases d <;> exact .call (no_run root pos true _) rfl (.call (pop rest) rfl (.done rfl))

theorem erase_entry {whereAt}
    (ready : Inner .settle s [] accepted (clean root pos) first)
    (take : Body .takeEntry (clean root pos) [d.value] reply (clean next whereAt) log)
    (save : Save reply out key) :
    Inner (act true d) s [] out ⟨next, whereAt, absent, key, false⟩ (first ++ log) := by
  have call := restore (deletes d) (erase_body take)
  intro rest
  rw [List.append_assoc]
  cases save with
  | pair k g v =>
    cases d <;> exact .call (ready _) rfl (.call (call _) rfl
      (.call (remember k g v rest) rfl (.done rfl)))
  | empty | fault =>
    cases d <;> exact .call (ready _) rfl (.call (call rest) rfl (.done rfl))

theorem erase_denied (d : Side) {e : Error}
    (failure : Inner .settle s [] e.result t log) :
    Inner (act true d) s [] e.result t log := by
  intro rest
  cases d <;> exact .call (failure rest) rfl (.done rfl)

theorem erase_empty {a i allow}
    (visit : Visit a i allow d pos pos (ok (flag false)) log)
    (ready : Inner .settle s [] accepted (clean i.root pos) first) :
    Inner (act true d) s [] (ok absent) (clean i.root pos) (first ++ log) :=
  erase_entry ready (take_stop .endTree visit.ran) .empty

theorem erase_failed {a i allow} {e : Error}
    (visit : Visit a i allow d pos next e.result log)
    (ready : Inner .settle s [] accepted (clean i.root pos) first) :
    Inner (act true d) s [] e.result (clean i.root next) (first ++ log) :=
  erase_entry ready (take_stop (.fault e) visit.ran) (.fault e)

theorem Selected.erase {a i allow l r t x e u v}
    (pick : Selected a i allow d pos l r t x e u v log)
    (ready : Inner .settle s [] accepted (clean i.root pos) first)
    (next k g : Data) :
    let pair := Data.fields [k, g]
    Inner (act true d) s [] (ok (present pair)) (reseeking next e.1)
      (first ++ (log ++ popLog i x (d.slot x) e (ok pair) next)) :=
  erase_entry ready (take_entry pick.has pick.visit.ran (.pair k g) next) (.pair _ k g)

theorem Selected.fail {a i allow l r t x e u v}
    (pick : Selected a i allow d pos l r t x e u v log)
    (ready : Inner .settle s [] accepted (clean i.root pos) first)
    (next : Data) (why : Error) :
    Inner (act true d) s [] why.result (clean next absent)
      (first ++ (log ++ popLog i x (d.slot x) e why.result next)) :=
  erase_entry ready (take_entry pick.has pick.visit.ran (.fault why) next) (.fault why)

end MutCursor
