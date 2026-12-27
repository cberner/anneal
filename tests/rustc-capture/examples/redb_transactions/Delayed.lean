-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import Boundary
import EditCode

namespace MVCC.Isolation.Delayed
open Reclaim
variable {M : Type}

-- AccessGuard::remove_on_drop keeps the old bytes in a private page.
-- Project the deletion when the guard drops. A sibling operation must
-- respect the Rust borrow of the page and leave this table's map alone.
-- Read operations, including acquiring a new snapshot, need no frame
-- premise. The interval cannot contain a writer completion.
def Untouched (p : Nat) (x y : World M) :=
  x.store p = y.store p ∧
  (p ∈ x.work.ledger.members → p ∈ y.work.ledger.members)

inductive Interval (a : Api M) (p : Nat) (x : World M) :
    List (Event M) → World M → Prop where
  | nil : Interval a p x [] x
  | read {es y op z} (path : Interval a p x es y) (r : Reading a y op z) :
      Interval a p x (es ++ [.read op]) z
  | admin {es y z} (path : Interval a p x es y) (job : Admin a y z)
      (other : Untouched p y z) : Interval a p x (es ++ [.admin]) z
  | sibling {es y z c} (path : Interval a p x es y) (edit : Mutation a y c z)
      (other : Untouched p y z)
      (same : ∀ w, y.active w → c.data = w.version.user.data) :
      Interval a p x (es ++ [.change c]) z

-- M3 supplies the new leaf, root and map effect at release. The
-- writer borrows the same page, which must still pass the ownership
-- test after any intervening operations. No further grant is needed.
def Release (a : Api M) (x : World M) (es : List (Event M)) (y : World M)
    (p : Nat) (w : Draft M) :=
  ∀ raw : Blob, Pages.capacity a.config.size p = raw.length →
  let j := y.work.write p raw
  ∀ k old directory table system m,
    a.present j.disk.arena.store directory →
    a.update y.store (a.effective y.store w.version.user.root w.pending)
      w.version.user.data k none (some old) j.disk.arena.store table m →
    let c := change (.update k none (some old)) directory m system j (some table)
    let z := y.edit w c j
    History a x (es ++ [.change c]) z ∧ Stable a y z ∧ Private a y c z ∧
      ∀ s, Protects y s →
        Preserves a.config.links (seed s.root) y.store z.store

def Law :=
  EditCode.Delete ∧
  ∀ M (a : Api M) x es y (w : Draft M) p, Laws a → Valid a x → x.active w →
    Gates.choose (a.config.scope x.db.clock (userView x.current.user))
      x.work.heap p .remove true = some .edit →
    Interval a p x es y →
    History a x es y ∧ y.store p = x.store p ∧
    (∀ s, Protects y s →
      let scope := a.config.scope y.db.clock (userView s)
      Cow.Exclusive scope y.work.heap p ∧
        ∀ key, Gates.remove scope y.work.heap p true key .rebuild = none) ∧
    ∃ v, y.active v ∧ v.version.user.id = w.version.user.id ∧
      v.version.user.data = w.version.user.data ∧ Release a x es y p v

end MVCC.Isolation.Delayed
