-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ScanUniqueFields
import Init.RCases

namespace Scan
open Spec Trusted.MirSemantics

private theorem sameOrder {i j : Nat} {a b : OrderingVal}
    (one : Compared i j a) (two : Compared i j b) : a = b := by
  cases one with
  | lt small =>
    cases two with
    | lt => rfl
    | eq same => exact False.elim (Nat.ne_of_lt small same)
    | gt big => exact False.elim (Nat.lt_asymm small big)
  | eq same =>
    subst j
    cases two with
    | eq => rfl
    | lt h | gt h => exact False.elim (Nat.lt_irrefl _ h)
  | gt big =>
    cases two with
    | gt => rfl
    | eq same => exact False.elim (Nat.ne_of_lt big same.symm)
    | lt small => exact False.elim (Nat.lt_asymm small big)

variable {w : World} {g : Target} {u : Transition} {log : History}

-- Invert the competing execution once. Retain the successor facts
-- needed by the induction below. In particular a call has both a
-- complete subtrace and a continuation on its own output registers.
private def Continues (w : World) (g : Target) (t : Regs)
    (log : History) : Exit → Prop
  | .jump pc | .check _ pc => Run w g pc t log
  | .choice p a b => (p → Run w g a t log) ∧ (¬p → Run w g b t log)
  | .select p a b d pc =>
    (p → Run w g pc (put t d a) log) ∧ (¬p → Run w g pc (put t d b) log)
  | .invoke f => ∃ out changes mid next,
    Trace w f.method f.args log mid out changes ∧
    resume t f out changes = some next ∧ Run w g f.pc next mid
  | .fetch p d pc =>
    match log with
    | .live past =>
      (w.allow past p = true →
        Run w g pc (put t d (ok (.page p))) (.live (p :: past))) ∧
      (w.allow past p = false →
        Run w g pc (put t d (err (.failure p))) (.failed past p))
    | .failed _ _ => False
  | .memory p d pc => ∃ page kind, w.store p = some page ∧ page.head? = some kind ∧
    Run w g pc (put t d (.shared (.raw p page kind))) log
  | .leaf p page _ _ d pc => ∃ xs, Fields.LeafFields w.cfg page xs ∧
    Run w g pc (put t d (.leaf p page xs)) log
  | .branch p _ d pc => ∃ page used ps ks, w.store p = some page ∧
    Fields.BranchFields w.cfg page used ps ks ∧
    Run w g pc (put t d (.branch p page ps ks)) log
  | .find _ xs k d pc => ∃ i hit, position w.cmp k (xs.map Prod.fst) = some (i, hit) ∧
    Run w g pc (put t d (.fields [.bits i, flag hit])) log
  | .route _ page ks k d pc => ∃ i hit child, position w.cmp k ks = some (i, hit) ∧
    Fields.ChildAt page ks.length i child ∧
    Run w g pc (put t d (.fields [.bits i, .number child])) log
  | .child _ ps _ i d pc => ∃ p, ps[i]? = some p ∧
    Run w g pc (put t d (present (.number p))) log
  | .compare i j d pc => ∃ ord, Compared i j ord ∧
    Run w g pc (put t d (.ordering ord)) log
  | .rev it n d pc =>
    match n with
    | 0 => Run w g pc (put t d absent) log
    | i + 1 => Run w g pc (put (put t it (.rev i)) d (present (.bits i))) log
  | .index xs i d pc => ∃ f, xs[i]? = some f ∧
    Run w g pc (put t d (.shared (frame f))) log
  | .indexMut a _ i d pc => Run w g pc (put t d (.element a i)) log
  | .truncate a xs n d pc => ∃ u, save t a (.frames (xs.take n)) = some u ∧
    Run w g pc (put u d unit) log
  | .done v => v = g.out ∧ outputs t g.watch = some g.changes ∧ log = g.after

private theorem Reached.next {t e} (h : Reached w g (some (t, e)) log) :
    Continues w g t log e := by
  cases h with
  | jump tail | check _ tail | indexMut _ tail => exact tail
  | yes p tail | take p tail => exact ⟨fun _ => tail, fun h => False.elim (h p)⟩
  | no p tail | skip p tail => exact ⟨fun h => False.elim (p h), fun _ => tail⟩
  | call nested back tail => exact ⟨_, _, _, _, nested, back, tail⟩
  | fetch ok _ tail => exact ⟨fun _ => tail, fun no => by cases ok.symm.trans no⟩
  | fail no tail => exact ⟨(fun ok => by cases ok.symm.trans no), fun _ => tail⟩
  | memory stored tag tail => exact ⟨_, _, stored, tag, tail⟩
  | leaf _ _ fields tail => exact ⟨_, fields, tail⟩
  | branch _ stored fields tail => exact ⟨_, _, _, _, stored, fields, tail⟩
  | find answer _ tail => exact ⟨_, _, answer, tail⟩
  | route answer child _ tail => exact ⟨_, _, _, answer, child, tail⟩
  | child slot _ tail | compare slot tail | index slot tail => exact ⟨_, slot, tail⟩
  | more h tail => cases h; exact tail
  | endRev tail => exact tail
  | truncate take saved tail => cases take; exact ⟨_, saved, tail⟩
  | done values => exact ⟨rfl, values, rfl⟩

-- Induct on one complete execution. Each successor is forced by the
-- operands, including the full writeback after a nested call. No
-- determinism hypothesis is needed of either search predicate.
theorem Reached.unique (first : Reached w g u log) :
    ∀ {out changes after}, Reached w ⟨g.method, g.watch, out, changes, after⟩ u log →
      g.out = out ∧ g.changes = changes ∧ g.after = after := by
  induction first with
  | jump _ ih | check _ _ ih | indexMut _ _ ih | endRev _ ih =>
    exact fun other => ih other.next
  | yes p _ ih | take p _ ih | fetch p _ _ ih => exact fun other => ih (other.next.1 p)
  | no p _ ih | skip p _ ih | fail p _ ih => exact fun other => ih (other.next.2 p)
  | call _ back _ callee ih =>
    intro _ _ _ other
    obtain ⟨_, _, _, _, nested, back', tail⟩ := other.next
    obtain ⟨rfl, rfl, rfl⟩ := callee nested
    cases Option.some.inj (back.symm.trans back')
    exact ih tail
  | memory stored tag _ ih =>
    intro _ _ _ other
    obtain ⟨_, _, stored', tag', tail⟩ := other.next
    cases Option.some.inj (stored.symm.trans stored')
    cases Option.some.inj (tag.symm.trans tag')
    exact ih tail
  | leaf _ _ fields _ ih =>
    intro _ _ _ other
    obtain ⟨_, fields', tail⟩ := other.next
    cases sameLeaf fields fields'
    exact ih tail
  | branch _ stored fields _ ih =>
    intro _ _ _ other
    obtain ⟨_, _, _, _, stored', fields', tail⟩ := other.next
    cases Option.some.inj (stored.symm.trans stored')
    obtain ⟨rfl, rfl⟩ := sameBranch fields fields'
    exact ih tail
  | find result _ _ ih =>
    intro _ _ _ other
    obtain ⟨_, _, result', tail⟩ := other.next
    cases Option.some.inj (result.symm.trans result')
    exact ih tail
  | route result child _ _ ih =>
    intro _ _ _ other
    obtain ⟨_, _, _, result', child', tail⟩ := other.next
    cases Option.some.inj (result.symm.trans result')
    cases child.read.symm.trans child'.read
    exact ih tail
  | child slot _ _ ih | index slot _ ih =>
    intro _ _ _ other
    obtain ⟨_, slot', tail⟩ := other.next
    cases Option.some.inj (slot.symm.trans slot')
    exact ih tail
  | compare order _ ih =>
    intro _ _ _ other
    obtain ⟨_, order', tail⟩ := other.next
    cases sameOrder order order'
    exact ih tail
  | more next _ ih =>
    cases next
    exact fun other => ih other.next
  | truncate take saved _ ih =>
    intro _ _ _ other
    cases take
    obtain ⟨_, saved', tail⟩ := other.next
    cases Option.some.inj (saved.symm.trans saved')
    exact ih tail
  | done values =>
    intro _ _ _ other
    obtain ⟨ret, values', history⟩ := other.next
    exact ⟨ret, Option.some.inj (values.symm.trans values'), history⟩

end Scan
