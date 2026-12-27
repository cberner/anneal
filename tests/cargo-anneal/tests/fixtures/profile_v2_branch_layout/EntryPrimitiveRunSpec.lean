-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryPrimitiveInsertSpec
import EntryPrimitiveDeleteSpec
import EntryVisibilitySpec
import EntryDrivenSpec

namespace Direct.Primitive
open Spec TreeFlow TreeEdit PageLog TreeFlow.Grow TreeFlow.RemovePath

def Law := InsertLaw ∧ DeleteLaw ∧ MissLaw

-- These claims start at the old root. The only transaction-specific
-- inputs beyond the initial state and arguments are the primitive
-- replies. In particular Success does not receive a path, a recursive
-- reply, an edit, a split decision, a publication log or a new root.
-- InsertRun and DeleteRun check the captured value projection for the
-- computed path. Released applies at the end of the guard lifetime.
def Adds (c : Config) (d : Directory) (h : Nat) (t : View) (k v : Bytes)
    (r : Result) (p : Page) (db : Store) :=
  ∃ ys, Edited k v r t.rows ys ∧ ys.length = r.length t.rows.length ∧
    Stored c d db (if r.sibling.isSome then h + 1 else h) p ys

def Takes (c : Config) (d : Directory) (h : Nat) (t : View) (k : Bytes)
    (j : Job) (root : Option Child) (db : Store) :=
  ∃ ys, Removed j t.rows ys ∧ Dropped k t.rows ys ∧
    ys.length + 1 = t.rows.length ∧ After c d db h ys root

def Inserting (byte : Bool) (b : Instance) (c : Config) (pick : Separator) :=
  ∀ (σ : Type) (a : Backend σ) x d h t f sum k v,
    let s := a.read x
    a.Contract c → a.Tracks x d → Starts c d s h t →
    Success (insert f pick d s c h t.root sum k v) →
    ∃ w g, Returns (insert f pick d s c h t.root sum k v) (w, g) ∧
      let u := w.up
      let root := u.install g
      let writes := u.rs ++ root.2
      let post := Adds c (final d writes) h t k v u.r root.1.1
      Inspected f w ∧ u.a.p = t.root ∧ u.a.sum = sum ∧ u.a.k = k ∧ u.a.v = v ∧
      InsertRun byte b c d s w g t.rows.length ∧
      Written a c x d writes post ∧ Released c s writes post

def Deleting (byte : Bool) (b : Instance) (c : Config) (pick : Separator) :=
  ∀ (σ : Type) (a : Backend σ) x d h t f sum k allow,
    let s := a.read x
    a.Contract c → a.Tracks x d → Starts c d s h t →
    (Success (miss f d s c h t.root k) →
      ∃ path, Returns (miss f d s c h t.root k) path ∧
        Sought f k false path ∧ path.p = t.root ∧
        MissRun byte b c path k allow (present (header t.root sum t.rows.length)) ∧
        Written a c x d [] (fun db => Stored c d db h t.root t.rows)) ∧
    (h < 2 ^ 64 → Success (delete f pick d s c h t.root k allow) →
      ∃ j w g, Returns (delete f pick d s c h t.root k allow) (j, w, g) ∧
        let u := w.up j
        let root := Cuts.install g u.r
        let before := u.rs ++ root.2
        let writes := before ++ j.pending
        let post := Takes c (final d writes) h t k j root.1
        Sought f k true u.t ∧ u.t.p = t.root ∧ j.allow = allow ∧
        DeleteRun byte b c pick d s j w g k t.rows.length sum ∧
        Guarded a c x d before j post ∧ Released c s writes post)

def Preserves : Prop :=
  (∀ c, Inserting false Calls.insertWord (words c) (fun a _ => a) ∧
    Deleting false Calls.deleteWord (words c) (fun a _ => a)) ∧
  ∀ c, Inserting true Calls.insertBytes (slices c) (byteSeparator none) ∧
    Deleting true Calls.deleteBytes (slices c) (byteSeparator none)

end Direct.Primitive
