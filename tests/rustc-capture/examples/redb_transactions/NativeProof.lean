-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import NativeRun
import NativeClient
import Init.Data.List.Lemmas

namespace MirView

theorem walk_eq (e : Flow.Env) (v : Flow.Value) (fs : List Field) :
    walk e v fs = (fields fs).foldl (fun x step => match step with
      | .field i => Flow.Value.field x i
      | .index i => .index x (e i)
      | .first => .index x (.lit 0)) v := by
  induction fs generalizing v with
  | nil => rfl
  | cons f rest ih => cases f <;> exact ih _

theorem load_eq (e : Flow.Env) (p : Place) :
    load e p = Flow.get e (place p) :=
  walk_eq e _ _

theorem operand_eq (e : Flow.Env) (a : Input) :
    operand e a = Flow.arg e (input a) := by
  cases a <;> first | exact load_eq e _ | rfl

theorem args_eq (e : Flow.Env) (args : List Input) :
    args.map (operand e) = (args.map input).map (Flow.arg e) := by
  induction args with
  | nil => rfl
  | cons a xs ih => rw [List.map_cons, List.map_cons, List.map_cons, operand_eq, ih]

theorem eval_eq (e : Flow.Env) (v : Expr) :
    eval e v = Flow.eval e (expr v) := by
  cases v with
  | borrow _ mutable p => cases mutable <;> exact load_eq e p
  | aggregate _ _ args => exact congrArg _ (args_eq e args)
  | _ =>
    simp only [eval, expr, Flow.eval, List.map_cons, List.map_nil, operand_eq,
      load_eq, Flow.arg]

theorem execute_eq (pc : Nat) (e : Flow.Env) (log : Trail) (ss : List Statement) :
    Flow.assignments e (observe log) (statements ss) =
      ((execute pc e log ss).1, observe (execute pc e log ss).2) := by
  induction ss generalizing e log with
  | nil => rfl
  | cons s rest ih =>
    rw [execute, ← ih]
    cases s with
    | assign p v =>
      cases p with
      | mk i fs =>
        cases fs with
        | nil =>
          dsimp only [update, statements, Flow.assignments, observe, visible]
          rw [eval_eq]
        | cons f fs =>
          dsimp only [update, statements, Flow.assignments, observe, visible]
          rw [eval_eq, load_eq]
    | _ => rfl

theorem fetch_eq (b : Body) (pc : Nat) :
    Flow.fetch (project b) pc = (fetch b pc).map block := by
  dsimp only [Flow.fetch, project, fetch]
  rw [List.getElem?_map]
  cases b.blocks[pc / 16]? with
  | none => rfl
  | some g => exact List.getElem?_map

theorem step_eq (b : Body) (stop : Option Nat) (pc : Nat) (e : Flow.Env)
    (ds : List Nat) (log : Trail) :
    view (step b stop pc e ds log) =
      Flow.step (project b) stop pc e ds (observe log) := by
  rw [step, Flow.step, fetch_eq]
  cases decEq stop (some pc) with
  | isTrue eq =>
    rw [ite_eq_left eq, ite_eq_left eq]
    cases ds <;> rfl
  | isFalse ne =>
    rw [ite_eq_right ne, ite_eq_right ne]
    cases fetch b pc with
    | none => rfl
    | some blk =>
      cases blk with
      | mk ss t =>
        dsimp only [Option.map, block]
        rw [execute_eq]
        cases execute pc e log ss with
        | mk env effects =>
          cases t with
          | call f args d target =>
            cases target with
            | none => rfl
            | some target =>
              dsimp only [transfer, edge, view, observe, visible]
              rw [args_eq]
          | drop p t r =>
            dsimp only [transfer, edge, view, observe, visible]
            rw [load_eq]
          | check a ok t kind args =>
            dsimp only [transfer, edge, view, observe, visible]
            rw [operand_eq]
          | switch a arms other =>
            dsimp only [transfer, edge]
            rw [operand_eq]
            cases arms.all (fun kv => kv.2 == other) with
            | true => rfl
            | false =>
              cases ds with
              | nil => rfl
              | cons k rest =>
                dsimp only []
                cases Flow.possible (Flow.arg env (input a)) k with
                | false => rfl
                | true =>
                  rw [← operand_eq]
                  rfl
          | done => cases ds <;> cases stop <;> rfl
          | _ => rfl

def advances (p : Flow.Body) (stop : Option Nat) : Flow.Step → Flow.Step
  | .next pc env ds log => Flow.step p stop pc env ds log
  | other => other

theorem advance_eq (b : Body) (stop : Option Nat) (s : State) :
    view (advance b stop s) = advances (project b) stop (view s) := by
  cases s <;> first | exact step_eq _ _ _ _ _ _ | rfl

theorem twice_eq {f : State → State} {g : Flow.Step → Flow.Step}
    (h : ∀ s, view (f s) = g (view s)) (s : State) :
    view (twice f s) = Flow.twice g (view s) := by
  rw [twice, Flow.twice, ← h]
  cases f s <;> first | exact h _ | rfl

theorem eight_eq {f : State → State} {g : Flow.Step → Flow.Step}
    (h : ∀ s, view (f s) = g (view s)) (s : State) :
    view (twice (twice (twice f)) s) =
      Flow.twice (Flow.twice (Flow.twice g)) (view s) :=
  twice_eq (twice_eq (twice_eq h)) s

theorem run_eq (b : Body) (stop : Option Nat) (s : State) :
    view (run b stop s) = Flow.run (project b) stop (view s) :=
  eight_eq (eight_eq (eight_eq (advance_eq b stop))) s

theorem fold_eq {Mem S} {op : Primitive Mem} {read : Mem → S} {act : Service S}
    (frame : Frame op read act) {initial log final}
    (h : Applies op initial log final) (tail : List Flow.Event) :
    fold act (read initial) (observe log tail) = fold act (read final) tail := by
  induction h generalizing tail with
  | start => rfl
  | @snoc log pc env effect middle final _ hop ih =>
    have f := frame pc env effect middle final hop
    unfold observe
    cases ev : visible pc env effect with
    | none =>
      rw [ev] at f
      exact (ih tail).trans (congrArg (fun x => fold act x tail) f)
    | some event =>
      rw [ev] at f
      refine (ih (event :: tail)).trans ?_
      dsimp only [fold, List.foldl_cons, Option.bind]
      rw [show act (read middle) event = some (read final) from f]

theorem executed (b : Body) : Execution b (project b) := by
  intro Mem S op read act frame ds log e initial final h applies
  refine ⟨?_, fold_eq frame applies []⟩
  have eq := run_eq b none (entry 0 ds)
  rw [h] at eq
  unfold Flow.trace Flow.resume
  rw [← show Flow.Step.done (observe log [.returned (e 0)]) e =
    Flow.run (project b) none (.next 0 .input ds id) from eq]

theorem matchBody {b : Body} {path : String} {p : Flow.Body}
    (identity : b.func.path = path) (eq : project b = p) :
    Matches b path p := by
  subst p
  refine ⟨identity, rfl, step_eq b, run_eq b, ?_, executed b⟩
  intro ds
  unfold trace resume
  rw [run_eq]
  rfl

theorem client : Matches Client.exampleBody "read" (Client.projected "read" 1 1 1) :=
  matchBody rfl Client.aligned

end MirView
