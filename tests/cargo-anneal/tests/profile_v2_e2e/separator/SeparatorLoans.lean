-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import SeparatorProject

namespace Separator

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.ReadState Anneal.MirWp.Borrowed
open Search Search.U64

open Anneal.Redb.KeyOrder.Prefix (one two three ByteArg)
open Anneal.MirSymExec.V2.ProgramExec (Fresh)

namespace Invocation

abbrev held (id : Nat) := LocalSlot.indirect ⟨id, 0⟩

abbrev firstLoan (c : Invocation) (s : StateTb) (l b : Address) (i : Nat) :=
  c.k.atPc s 4 0 6 (c.locals (held i) (live b.val) (live l.val) dead)
    (c.tags .none b.tag l.tag .none)

abbrev pair (c : Invocation) (i j : Nat) : RedbPredicate.Pair :=
  ⟨c.k, c.arg, c.tag, ⟨i, 0⟩, ⟨j, 0⟩, .none, .none⟩

abbrev test (c : Invocation) (s : StateTb) (l r : Address) (i j : Nat) :=
  (c.pair i j).call s l.val r.val l.tag r.tag

-- Each of the final two arguments to PartialEq is a reference to one
-- promoted local, containing a reference to one field of the pair.
structure Loan (v : Address) (s : StateTb) (x : UInt8) : Prop where
  item : ∃ a : Address, v.Holds s two a.val a.tag ∧ Field a s x

variable {c : Invocation} {s u : StateTb} {a b l : Address} {x y : UInt8}

theorem Loan.grow (h : Loan l s x) (g : Grows s u) : Loan l u x := by
  let ⟨p, held, field⟩ := h.item
  exact ⟨p, held.grow g, field.grow g⟩

theorem Loan.arg (h : Loan l s x) : ByteArg s l.val l.tag x := by
  let ⟨_, outer, field⟩ := h.item
  let ⟨_, mid, data⟩ := field.item
  exact .intro outer.live (outer.cell (.refl s)) mid.live (mid.cell (.refl s))
    data.live (data.cell (.refl s))

abbrev Pushed (s u : StateTb) (a : Address) :=
  Saved s u (Local.field a).layout (Local.field a).raw

private theorem hold {st : StateTb} {t : Nat} (h : Field a s x)
    (before : Stable s st) (same : st.nextTag = s.nextTag) (fresh : Fresh s.mem)
    (keep : Stable ((Local.field a).pack st) u)
    (live : Shared u two (Local.pointer s.mem.nextAllocId) (.ptrTag (some t))) :
    Pushed s u a ∧ u.tbState.frames = s.tbState.frames ∧
      Loan ⟨s.mem.nextAllocId, 0, t⟩ u x := by
  have available : Fresh st.mem := by rw [before.mem]; exact fresh
  have saved := ((Local.field a).save available).keep keep.toPreserve
  have grown := (Grows.ofPreserve before.toPreserve).trans saved.grow
  have store := ((Local.field a).placed available).grow (Grows.ofPreserve keep.toPreserve)
  rw [before.mem] at store
  refine ⟨⟨fresh, grown, Nat.le_trans before.next saved.next,
    saved.caller.trans before.caller, ?_, ?_⟩,
    keep.frames.trans before.frames, ⟨a, store.outer live, h.grow grown⟩⟩
  · rw [saved.mem, before.mem]
  · have root := saved.root
    rw [before.mem, same] at root
    exact root

theorem pushLeft (c : Invocation) (b : Address) (h : Field a s x) (fresh : Fresh s.mem) :
    ∃ u l, Steps prog (c.fields s a b) (c.firstLoan u l b s.mem.nextAllocId) ∧
      Pushed s u a ∧ u.tbState.frames = s.tbState.frames ∧ Loan l u x := by
  let ls := c.locals (live a.val) (live b.val) unset dead
  let ts := c.tags a.tag b.tag .none .none
  let st := c.k.atPc s 4 0 5 ls ts
  let ls' := c.locals (held s.mem.nextAllocId) (live b.val) unset dead
  let ts' := c.tags .none b.tag .none .none
  let ⟨u, t, step, keep, live⟩ := (Local.field a).promote (s := st) (dst := 5)
    (src := 3) (tys := ByteMir.body_4.locals) (ls := ls) (ts := ts)
    (ls' := ls') (ts' := ts') fresh rfl rfl rfl rfl rfl
  let ⟨z, eq⟩ := address_tag (size := 7) live rfl
  subst t
  refine ⟨u, ⟨s.mem.nextAllocId, 0, z⟩, ?_, hold (st := st) h (overlay _ _) rfl fresh keep live⟩
  refine Steps.move (t := st) rfl (Steps.one ?_)
  exact statement rfl rfl rfl rfl
    (assign (s' := u) rfl rfl step (write_local rfl rfl rfl rfl) rfl)

theorem pushRight (c : Invocation) (i : Nat) (l : Address)
    (h : Field b s y) (fresh : Fresh s.mem) :
    ∃ u r, Steps prog (c.firstLoan s l b i) (c.test u l r i s.mem.nextAllocId) ∧
      Pushed s u b ∧ u.tbState.frames = s.tbState.frames ∧ Loan r u y := by
  let ls := c.locals (held i) (live b.val) (live l.val) unset
  let ts := c.tags .none b.tag l.tag .none
  let st := c.k.atPc s 4 0 7 ls ts
  let ls' := c.locals (held i) (held s.mem.nextAllocId) (live l.val) unset
  let ts' := c.tags .none .none l.tag .none
  let ⟨u, t, step, keep, live⟩ := (Local.field b).promote (s := st) (dst := 6)
    (src := 4) (tys := ByteMir.body_4.locals) (ls := ls) (ts := ts)
    (ls' := ls') (ts' := ts') fresh rfl rfl rfl rfl rfl
  let ⟨z, eq⟩ := address_tag (size := 7) live rfl
  subst t
  refine ⟨u, ⟨s.mem.nextAllocId, 0, z⟩, ?_, hold (st := st) h (overlay _ _) rfl fresh keep live⟩
  refine Steps.move (t := st) rfl (Steps.one ?_)
  exact statement rfl rfl rfl rfl
    (assign (s' := u) rfl rfl step (write_local rfl rfl rfl rfl) rfl)

end Invocation

end Separator
