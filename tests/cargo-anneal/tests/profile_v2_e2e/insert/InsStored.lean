-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import InsLedger
public import InsInspect
public import InsImage

@[expose] public section

namespace Insert.Inspect

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search


open Anneal.MirSymExec.V2.ProgramExec
open Search.Caller (Image)
open Codec (layout payload Located)

abbrev slot (id : Nat) := Ledger.resident id
abbrev addr (id : Nat) := argument id 0

noncomputable abbrev block (f : Inspect) (p : PtrVal) (len : UInt64) (n : Nat) : Pad :=
  ⟨layout,payload f.d.fmt p len n⟩

noncomputable abbrev save (f : Inspect) (s : StateTb) (p : PtrVal) (len : UInt64)
    (n tag : Nat) :=
  Promotion.packed s layout leaf (f.contents (.slicePtr p len) n)
    (f.resultTag (.ptrTag (some tag))) (f.block p len n).bs

variable {s : StateTb} {f : Inspect} {n tag : Nat} {p : PtrVal} {len : UInt64} {raw : Bytes}

private theorem stored (f : Inspect) (p : PtrVal) (len : UInt64) (n tag id : Nat)
    (ts : List MemPtrTag) :
    tbRecordValTags id 0 leaf (f.contents (.slicePtr p len) n)
      (f.resultTag (.ptrTag (some tag))) ts = ⟨id,32,tag⟩ :: ts := by
  unfold contents resultTag Input.tk Input.tv Input.wk Input.wv
  cases f.d.fmt.keyWidth <;> cases f.d.fmt.valueWidth <;> rfl

theorem spillGrow (f : Inspect) (p : PtrVal) (len : UInt64) (n tag : Nat) (fresh : Fresh s.mem) :
    Grows s (f.save s p len n tag) := by
  refine Grows.pack (unused fresh) ?_
  intro id off ne ts
  rw [stored,tbLookupMemTag]
  change (if Nat.beq s.mem.nextAllocId id && Nat.beq 32 off then _ else _) = _
  rw [no_beq (Ne.symm ne)]
  rfl

theorem spillTag (f : Inspect) (s : StateTb) (p : PtrVal) (len : UInt64) (n tag : Nat) :
    pageTag (f.save s p len n tag) s.mem.nextAllocId 0 = .ptrTag (some tag) := by
  unfold pageTag save Promotion.packed
  dsimp only
  rw [stored,tbLookupMemTag]
  change TbTagVal.ptrTag (if Nat.beq s.mem.nextAllocId s.mem.nextAllocId && Nat.beq 32 32 then _
    else _) = _
  rw [Nat.beq_refl]
  rfl

theorem spillImage (fresh : Fresh s.mem) (ok : WidthsOk f.d.fmt)
    (key : ∀ w, f.d.fmt.keyWidth = some w → Fits w) (cap : n ≤ 65535)
    (page : View s (.slicePtr p len) (.ptrTag (some tag)) raw)
    (loc : Located p) (limit : LimitedAt s.mem p) :
    Image (f.save s p len n tag).mem s.mem.nextAllocId 0 f.d.fmt raw n p len := by
  let g := f.spillGrow p len n tag fresh
  let ⟨q,l,eq,data⟩ := page.data
  cases eq
  exact Codec.image ok key cap (page.grow g) loc (g.sizeBound data limit)
    (find_extend fresh layout (f.block p len n).bs true)

theorem spillRoot (f : Inspect) (p : PtrVal) (len : UInt64) (n tag : Nat)
    (fresh : Fresh s.mem) :
    Rooted (f.save s p len n tag) s.mem.nextAllocId s.nextTag :=
  packed_root (unused fresh) (Codec.size f.d.fmt p len n)

theorem headed {s : StateTb} {p : PtrVal} {t : TbTagVal} {n : Nat}
    (loc : Located p) (h : Range s p t n) : ∃ tag, t = .ptrTag (some tag) := by
  cases h with
  | empty none =>
    let ⟨id,_,eq⟩ := loc
    rw [eq] at none
    cases none
  | @backed _ tag _ _ _ parent _ _ _ =>
    refine ⟨tag,?_⟩
    cases t <;> try cases parent
    rfl

theorem pageLabel {t : TbTagVal} (loc : Located p) (h : View s (.slicePtr p len) t raw) :
    ∃ tag, t = .ptrTag (some tag) := by
  cases h.live with
  | slice _ span => exact headed loc span

end Insert.Inspect
