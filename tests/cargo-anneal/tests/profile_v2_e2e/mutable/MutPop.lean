-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutPopSpec
import MutLeaf

namespace MutCursor
open Spec
open Scan (Data ok absent present flag)

variable {root pos next : Data} {x : Scan.Focus} {d : Side} {log : List Event}

-- pop_leaf_entry returns a pair, whereas remove_leaf_entry returns an
-- optional pair. The key copy is made before the edit, while the old
-- leaf is still readable. A failing pop discards the copy.
inductive Popped (key : Bytes) : Data → Data → Data → Prop where
  | pair (k v : Data) : Popped key (ok (.fields [k, v]))
      (ok (present (.fields [k, v])))
      (ok (present (.fields [.vector key, k, v])))
  | fault (e : Error) : Popped key e.result e.result e.result

theorem remove_leaf {key reply result out}
    (popResult : Popped key reply result out) (root next : Data)
    (x : Scan.Focus) (n : Nat) :
    Body .removeLeaf (clean root absent) [.page x.tip.page, .frames x.path, .bits n]
      result (clean next absent) [pop root x n reply next] := by
  intro rest
  cases popResult <;> exact .event rfl (.done rfl)

theorem add_key (key : Bytes) (k v : Data) :
    Run .addKey [.tag 116 [.vector key], .fields [k, v]]
      (.fields [.vector key, k, v]) [] [] :=
  fun _ => .done rfl

theorem remember (key : Bytes) (k v : Data) :
    Run .remember [.mutable absent, .fields [.vector key, k, v]]
      (.fields [k, v]) [present (.vector key)] [] :=
  fun _ => .done rfl

theorem take_entry {key reply result out} (has : d.has x)
    (go : Body .ensure (clean root pos) [d.value] (ok (flag true))
      (clean root (position x)) log)
    (popResult : Popped key reply result out) (next : Data) :
    Body .takeEntry (clean root pos) [d.value] out (clean next absent)
      (log ++ [copied x (d.slot x) key, pop root x (d.slot x) reply next]) := by
  have atSlot := index d x has
  have edit := remove_leaf popResult root next x (d.slot x)
  intro rest
  rw [List.append_assoc]
  cases popResult with
  | pair k v =>
    exact .call (go _) rfl (.call (atSlot _) rfl (.event rfl
      (.call (edit rest) rfl (.call (add_key key k v rest) rfl (.done rfl)))))
  | fault e =>
    exact .call (go _) rfl (.call (atSlot _) rfl (.event rfl
      (.call (edit rest) rfl (.done rfl))))

theorem take_stop {reply out} (stop : Stop reply out)
    (go : Body .ensure (clean root pos) [d.value] reply (clean root next) log) :
    Body .takeEntry (clean root pos) [d.value] out (clean root next) log := by
  intro rest
  cases stop <;> exact .call (go rest) rfl (.done rfl)

end MutCursor
