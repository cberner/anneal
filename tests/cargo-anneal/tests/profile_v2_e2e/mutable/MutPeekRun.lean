-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutPeekSpec
import MutSeek

namespace MutCursor
open Spec
open Scan (Data ok absent present)

variable {s : InsertRun.State} {d : Side} {e : Entry}

theorem peek_copy (hit : buffered s d = some e) (root pos : Data) :
    let t := running root pos s
    Inner (inspect d) t [] (ok (present (copiedPair e))) t [readEnd s d] := by
  intro t rest
  rw [readEnd.eq_def, hit]
  cases d <;> exact .call (settled t _) rfl (.event rfl (.done rfl))

-- With no buffered predecessor the descending arm can use the saved
-- leaf directly. The subtraction is reachable only for positive slots.
inductive Previous : Data → Data → List Event → Prop where
  | empty : Previous absent absent []
  | first {x : Scan.Focus} (zero : ¬0 < x.tip.pos) : Previous (position x) absent []
  | row {x : Scan.Focus} (has : 0 < x.tip.pos) (g : Scan.Guard) :
    Previous (position x) (present (guards g))
      [entryRef x (x.tip.pos - 1) g, toGuards g]

theorem peek_saved {pos out log} (prev : Previous pos out log)
    (root : Data) (h : Home) (xs : List Entry) :
    let s := h.live true xs
    let t := running root pos s
    Inner .inspectPrev t [] (ok out) t (readEnd s .left :: log) := by
  intro s t rest
  refine .call (settled t _) rfl (.event rfl ?_)
  cases prev with
  | empty => exact .done rfl
  | first zero => exact .no zero (.done rfl)
  | row has =>
    exact .yes has (.check (Nat.not_lt_of_ge has) (.event rfl (.event rfl (.done rfl))))

inductive Successor : Data → Data → Data → List Event → Prop where
  | empty (root) : Successor root absent (ok absent) []
  | row (p n k x y g) :
    Successor (header p n) (present (.vector k)) (ok (present (guards g)))
      (seekLog p k x ++ [readNext p x (ok (present g.data)) (Scan.cursor p y), readPair g])
  | seek (p n k t) (why : Error) :
    Successor (header p n) (present (.vector k)) why.result
      [newReader p, readSeek p k why.result t]
  | next (p n k x t) (why : Error) :
    Successor (header p n) (present (.vector k)) why.result
      (seekLog p k x ++ [readNext p x why.result t])

-- Consume the detached cursor's actual results. The two expect calls
-- require a real header and a present successor on the non-error path.
private theorem detached_run {root next out log} (reply : Successor root next out log)
    (pos prev buf : Data) (n : Nat) :
    let run := contentsOf false next prev buf n
    let t : State := ⟨root, pos, present (box run), absent, false⟩
    Inner .inspectNext t [] out t (⟨.bufferedNext, [.shared run], absent, []⟩ :: log) := by
  intro run t rest
  refine .call (settled t _) rfl (.event rfl ?_)
  cases reply with
  | empty => exact .done rfl
  | row => exact .event rfl (.event rfl (.event rfl (.event rfl (.done rfl))))
  | seek => exact .event rfl (.event rfl (.done rfl))
  | next => exact .event rfl (.event rfl (.event rfl (.done rfl)))

theorem peek_successor {i : Image} {h : Home} {xs out log}
    (reply : Successor i.root (keyCopy h.back.head?) out log) :
    let t := h.cursor i false xs
    Inner .inspectNext t [] out t (readEnd (h.live false xs) .right :: log) :=
  detached_run reply h.pos (keyCopy (h.live false xs).before.getLast?)
    (buffer (h.live false xs).buffer) xs.length

end MutCursor
