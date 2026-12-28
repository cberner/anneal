-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ProbeLeaf

namespace Point
open Spec Dispatch Trusted.MirSemantics

-- Both exits read the selected child. In particular the equality arm
-- reads child mid, while the miss exit can read the last (n-th) child.
theorem branchLoop (fixed : Bool) (a : List Data) (p : Page)
    {page offset ks cmp q lo hi probes i hit}
    (small : ks.length < 65536)
    (ok : Checked page offset ks cmp q lo hi probes i hit) :
    Flow (branchBody fixed) probeMask (child i p) 2 (headRegs a q lo hi)
      (calls fixed true (.fields a) q probes ++
        [.call 44 [.fields a, .word i] (present (number p))]) := by
  induction ok with
  | miss =>
    cases fixed <;>
      exact .tick rfl (.no (Nat.lt_irrefl _)) (.tick rfl .jump (.tick rfl .jump
        (.tick rfl .call (.tick rfl .jump (.tick rfl .jump (.done rfl rfl))))))
  | hit w =>
    rw [w.middle]
    cases fixed <;>
      exact .tick rfl (.yes w.lt) (.tick rfl .jump (.tick rfl .call (.tick rfl .jump (.tick rfl .call
        (.tick rfl .jump (.tick rfl .call (.tick rfl .jump (.tick rfl .jump (.done rfl rfl)))))))))
  | left w _ _ ih =>
    rw [w.middle] at ih ⊢
    cases fixed <;>
      exact .tick rfl (.yes w.lt) (.tick rfl .jump (.tick rfl .call (.tick rfl .jump (.tick rfl .call
        (.tick rfl .jump (.tick rfl .jump (.tick rfl .jump ih)))))))
  | right w _ _ ih =>
    have add := w.increment small
    rw [w.middle] at ih add ⊢
    cases fixed <;>
      exact .tick rfl (.yes w.lt) (.tick rfl .jump (.tick rfl .call (.tick rfl .jump (.tick rfl .call
        (.tick rfl .jump (.tick rfl (.check add) (.tick rfl .jump (.tick rfl .jump
          ih))))))))

theorem branchRun (fixed : Bool) (a : List Data) (p : Page)
    {page offset ks cmp q n probes i hit}
    (small : ks.length < 65536)
    (ok : Checked page offset ks cmp q 0 n probes i hit) :
    Route (branchBody fixed) probeMask [.fields a, .bytes q]
      (.call 42 [.fields a] (.word n) :: (calls fixed true (.fields a) q probes ++
        [.call 44 [.fields a, .word i] (present (number p))])) (child i p) := by
  have loop := branchLoop fixed a p small ok
  cases fixed <;> exact .tick rfl .call (.tick rfl .jump loop)

theorem equality {c cmp q ks i hit} (ord : KeyOrder c cmp)
    (loc : Located c ks q i hit) (j : Nat) (atKey : ks[j]? = some q) :
    i = j := by
  cases Nat.lt_or_ge j i with
  | inl lt => exact False.elim (MapProof.irrefl ord q (loc.2.2.1 j q atKey lt))
  | inr ge =>
    cases loc.2.2.2 j q atKey ge with
    | inl h => exact h.2
    | inr h => exact False.elim (MapProof.irrefl ord q h)

theorem routing (fixed : Bool) {c : Config} {cmp : Compare}
    (ord : KeyOrder c cmp) : Routing fixed c cmp := by
  constructor
  · intro page xs fields sorted q
    let t : View := ⟨⟨0, 0, 0⟩, [], xs⟩
    let ⟨i, hit, found, loc, value⟩ := (MapProof.find ord (t := t) sorted q).2
    have initial : search cmp q (xs.map Prod.fst)
        ((xs.map Prod.fst).length + 1) 0 xs.length = some (i, hit) := by
      rw [← List.length_map (f := Prod.fst) (as := xs)]
      exact found
    have limit := (List.length_map (f := Prod.fst) (as := xs)).symm
    let ⟨path, ok⟩ := probes fields.keys (Nat.zero_le _) (Nat.le_of_eq limit) initial
    have small : (xs.map Prod.fst).length < 65536 := by
      rw [List.length_map]
      exact fields.header.count.fits
    refine ⟨i, hit, ⟨loc, found, ⟨path, ok, ?_⟩, ?_⟩, value⟩
    · exact (positionRun fixed _ small ok).path
    · exact (findRun fixed _ q i hit).path
  · intro p page vs ks used fields part live q
    let ⟨i, hit, v, found, atV, same⟩ := MapProof.route ord vs ks part live q
    let ⟨_, _, eq, loc⟩ := MapProof.position_ok ord q
      (MapProof.sorted_separators ord.trans part live)
    rw [found] at eq
    cases eq
    let ⟨r, atR, slot⟩ := fields.child i loc.1
    rw [List.getElem?_map, atV] at atR
    change some v.root = some r at atR
    cases atR
    let ⟨path, ok⟩ := probes fields.keys (Nat.zero_le _) (Nat.le_refl _) found
    refine ⟨i, hit, v, ⟨atV, ⟨loc, found, slot, equality ord loc, path, ok, ?_⟩, same⟩⟩
    exact (branchRun fixed _ v.root fields.header.count.fits ok).path

end Point
