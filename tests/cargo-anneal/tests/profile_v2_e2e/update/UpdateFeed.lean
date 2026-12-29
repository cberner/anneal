-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import UpdateFeedSpec
import EntryPrimitiveRun
import Init.RCases

namespace Update.Feed
open Spec Dispatch TreeFlow TreeFlow.Grow TreeEdit PageLog
open TreeFlow.Rebuild (Grant)
open Direct.Primitive (Action Returns)

variable {fixed : Bool} {c : Config} {cmp : Compare} {pick : Separator}
    {ins del : Direct.Instance} {post : Post}

private theorem checked {α β : Type} {op : Action α} {meaning : α → Prop}
    {run : α → β → Prop} {accept : β → Prop} {z : α}
    (ret : Returns op z) (valid : meaning z)
    (proof : Call.Enabled (run z) accept) :
    (∃ result, Returns op result ∧ meaning result) ∧
      Call.Enabled (fun o => op (fun r => run r o)) accept := by
  obtain ⟨⟨one, progress⟩, all⟩ := proof
  exact ⟨⟨z, ret, valid⟩, ⟨one, (ret _).mpr progress⟩,
    fun x h => all x ((ret _).mp h)⟩

theorem sampled {f : Supply} {k hit} {t : Driver.Search}
    (got : Direct.Primitive.Sought (f.input c cmp) k hit t) :
    Sampled c cmp k hit t := by
  induction t with
  | stop => exact got
  | frame _ _ _ _ _ _ _ ih =>
    rw [Direct.Primitive.Sought] at got
    exact ⟨got.1, ih got.2⟩

private def trace (x : Call.Visit) : Trace :=
  ⟨x.reply, x.controller, x.inner, x.outer⟩

-- Take the stack of the established internal run and supply the
-- actual registers, calls and result of this caller. Only the reply
-- crosses the boundary. The controller accepts its own recorded log.
private theorem enter {m : Call.Method} {b : Direct.Instance} {init : Regs}
    {stack : List Data → Prop} {calls : Data → List Event} {cell next : Option Data}
    {x : Call.Visit} {o : Trace}
    (first : m.run b init (some stack) calls cell x)
    (same : o.reply = x.reply) (outer : o.ran m b init calls next) :
    m.run b init (some stack) calls next (o.visit x.children) := by
  have sent : stack (x.reply :: x.children) := first.1
  rw [← same] at sent
  exact ⟨sent, outer⟩

variable {σ : Type} {a : Direct.Backend σ} {x : σ} {d : Directory}
    {h : Nat} {v : View} {b : Direct.Instance} {g : Grant}

private theorem added {w : Direct.Reads.Path} {k value : Bytes}
    (key : w.up.a.k = k) (val : w.up.a.v = value)
    (got : Call.Inserted a fixed b c post x d h v w g) :
    Call.Enabled (adding a fixed b c x v.rows.length (w, g)) (fun o =>
      let old := lookup k v.rows
      Call.Reads fixed (a.read o.after) o.trace.outer.value old ∧
      ∃ q n, o.trace.outer.cell = some (Call.headerOf q n) ∧
        post (a.read x) h (some v) k (some value) old (a.read o.after) (some q) n) := by
  subst k
  subst value
  obtain ⟨ps, _, _, _, writes, ⟨one, run, issued, backend⟩, all⟩ := got
  have prior := all one ⟨run, issued, backend⟩
  obtain ⟨requests, returns, old, _⟩ := prior
  rw [requests] at backend
  constructor
  · refine ⟨⟨trace one.visit, _, one.after⟩, ?_, run.2, (writes _ run).1, backend⟩
    rw [old]
    exact returns.1
  · intro o active
    obtain ⟨reply, actual, suffix, committed⟩ := active
    rw [old] at reply
    have joined := enter run (reply.trans returns.1.symm) actual
    have shape := writes _ joined
    have same := Option.some.inj (suffix.symm.trans shape.1)
    rw [same] at committed
    obtain ⟨_, result, _, read, done⟩ :=
      all ⟨_, _, o.after⟩ ⟨joined, shape.2, committed⟩
    exact ⟨read, _, _, result.2.2.2.2.2.2.2.1, done⟩

private theorem taken {j : RemovePath.Job} {w : Direct.Cuts.Path}
    {k : Bytes} {sum : BitVec 128}
    (got : Call.Deleted a fixed b c pick post x d h v k sum j w g) :
    Call.Enabled (taking a fixed b c x k sum.toNat v.rows.length (j, w, g)) (fun o =>
      let old := lookup k v.rows
      let n := v.rows.length - 1
      Call.Reads fixed (a.read o.held) o.trace.outer.value old ∧
      ∃ q, o.trace.outer.cell = some (RemovePath.endRoot n q) ∧
        post (a.read x) h (some v) k none old (a.read o.after) q n) := by
  obtain ⟨_, _, i, value, ps, route, ids, slot, _, accounts, _,
    ⟨one, run, closed, paid, release⟩, all⟩ := got
  obtain ⟨changes, _, _, _, _, returns, _⟩ := all one ⟨run, closed, paid, release⟩
  rw [changes] at paid
  have method : Call.deleteMethod fixed c route.search k sum.toNat v.rows.length =
      Call.deleteMethod fixed c (w.up j).t k sum.toNat v.rows.length := by
    unfold Call.deleteMethod
    rw [accounts.page]
  have calls : Call.deleteCalls c route.search k v.rows.length =
      Call.deleteCalls c (w.up j).t k v.rows.length := by
    unfold Call.deleteCalls
    rw [accounts.page, accounts.image]
  unfold Call.deleting at run
  rw [method, calls, changes] at run
  constructor
  · exact ⟨⟨trace one.visit, one.cell, one.events, one.suffix, one.held, one.after⟩,
      ⟨i, value, ids, slot, returns.1⟩, run.2, closed, paid, release⟩
  · intro o active
    obtain ⟨⟨idx, val, positions, saved, reply⟩, actual, finish, committed, released⟩ := active
    rw [ids] at positions
    cases positions
    rw [slot] at saved
    cases saved
    have joined := enter run (reply.trans returns.1.symm) actual
    rw [← method, ← calls] at joined
    obtain ⟨_, _, _, _, _, result, read, _, _, done⟩ := all
      ⟨(w.up j).rs, o.events, o.suffix, o.cell, _, o.held, o.after⟩
      ⟨joined, finish, committed, released⟩
    exact ⟨read, _, result.2.2.2.2.2.2.2.1, done⟩

-- Derive the paths by evaluating primitive service replies. Neither the
-- outcome of the search nor the choice of repair is an input.
theorem verified (seen : Call.Coverage fixed c cmp pick ins del post) :
    Verified fixed c cmp pick ins del post := by
  obtain ⟨puts, cuts, misses⟩ := Direct.Primitive.law
  refine ⟨?_, ?_, ?_, seen.1, fun σ a x d contract live =>
    (seen.2 σ a x d contract live).1⟩
  · intro σ a x d contract live h v f sum k value start success
    obtain ⟨w, g, ret, allowed, space, cfg, root, right, key, val, _, _⟩ :=
      puts _ _ _ _ _ _ _ _ _ _ success
    have got := (seen.2 σ a x d contract live).2.1 h v w g
      start cfg root right allowed space
    exact checked ret got (added key val got)
  · intro σ a x d contract live h v f k sum start typed success
    obtain ⟨j, w, g, ret, allowed, space, cfg, root, single, ok, _, _, seek⟩ :=
      cuts _ _ _ _ _ _ _ _ _ success
    have got := (seen.2 σ a x d contract live).2.2.2 h v j w g sum k
      start typed cfg root single ok (sampled seek) allowed space
    exact checked ret got (taken got)
  · intro σ a x d contract live h v f k sum start typed op success
    obtain ⟨t, ret, opened, root, seek⟩ := misses _ _ _ _ _ _ _ success
    exact ⟨t, ret, (seen.2 σ a x d contract live).2.2.1 h v t k sum
      start typed root opened (sampled seek)⟩

end Update.Feed
