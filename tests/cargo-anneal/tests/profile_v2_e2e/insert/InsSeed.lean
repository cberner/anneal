-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

module
prelude
public import InsInput

@[expose] public section

namespace Insert.Entry

open Trusted.MirAst Trusted.MirSemantics Anneal.InitLemmas Anneal.MirWp
open Anneal.MirWp.Borrowed Anneal.MirWp.ReadState Captured Anneal.Redb
open Anneal.Redb.LeafField Anneal.Redb.BinarySearch Anneal.Redb.KeyOrder Search


open Branch (pageImplTy Buffer address)
open Search.Caller (start)

noncomputable abbrev seeded (cm : CallerMemory) (d : Input) :=
  tbSeedEntryMemTags (SharedBorrow.rooted cm).allocRootTags (entryMemoryWithCaller cm)
    Input.types d.args [] []

noncomputable abbrev opened (cm : CallerMemory) (d : Input) :=
  start cm (seeded cm d)

variable {cm : CallerMemory} {d : Input} {pg inner t : Nat} {off len : UInt64}
    {raw : Bytes} {m : MemoryState} {roots : List (AllocId × Nat)}

private theorem fields (image : Image m d pg inner off len raw) (fuel : Nat)
    (found : tbLookupRootTag inner roots = some t) :
    tbSeedEntryMemTagsList [] roots m (fuel+1) d.args Input.types [] =
      [⟨d.pid,d.off.toNat,t⟩] := by
  let ⟨a,base,dec,_⟩ := numberImage image.arc image.number
  have reduce : tbSeedEntryMemTagsList [] roots m (fuel+1) d.args Input.types [] =
      tbSeedDecodedPointeeAt roots m (fuel+1) [] d.pid d.off.toNat pageImplTy [] := by
    unfold Input.args Input.wk Input.wv
    cases d.fmt.keyWidth <;> cases d.fmt.valueWidth <;> rfl
  rw [reduce,tbSeedDecodedPointeeAt,base.find]
  let walk := tbSeedDecodedPointeeAt roots m fuel [(d.pid,d.off.toNat)]
  change (match decodeValV2 .little pageImplTy ((a.bytes.drop d.off.toNat).take 32) with
    | .ok (some v) => tbSeedPointeePtrTags roots walk d.pid d.off.toNat v pageImplTy []
    | _ => []) = _
  rw [dec]
  change (match tbLookupRootTag inner roots with
    | some k => [MemPtrTag.mk d.pid d.off.toNat k]
    | none => []) = _
  rw [found]

private theorem positive (a b : Nat) (pos : 0 < a) : 0 < Nat.max a b := by
  dsimp only [Nat.max, max]
  cases Nat.decLe a b with
  | isTrue le => exact Nat.lt_of_lt_of_le pos le
  | isFalse _ => exact pos

theorem buffer (image : Image (entryMemoryWithCaller cm) d pg inner off len raw) :
    Buffer (opened cm d) d.pid d.off (address inner off) len raw := by
  let ⟨a,find,live,fit,inside⟩ := image.backing
  let s := opened cm d
  let ⟨t,found,tag⟩ := Caller.root_tag (cm := cm) find live (seeded cm d)
  have mem : s.mem = entryMemoryWithCaller cm := (SharedBorrow.rooted_preserves cm).1
  refine ⟨by rw [mem]; exact image.arc,by rw [mem]; exact image.valid,
    by rw [mem]; exact image.plain,image.check,inner,t,a,rfl,?_,tag,
    by rw [mem]; exact find,fit,inside⟩
  have seed : ∀ fuel, 0 < fuel → tbSeedEntryMemTagsList []
      (SharedBorrow.rooted cm).allocRootTags (entryMemoryWithCaller cm) fuel d.args
      Input.types [] = [⟨d.pid,d.off.toNat,t⟩] := by
    intro fuel pos
    cases fuel with
    | zero => cases pos
    | succ n => exact fields image n found
  have tags : seeded cm d = [⟨d.pid,d.off.toNat,t⟩] := by
    unfold seeded tbSeedEntryMemTags
    exact seed _ (positive _ _ (Nat.zero_lt_succ _))
  change tbLookupMemTag d.pid d.off.toNat (seeded cm d) = _
  rw [tags,tbLookupMemTag]
  dsimp only
  rw [nat_beq_refl,nat_beq_refl]
  rfl

end Insert.Entry
