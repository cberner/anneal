-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EntryReleaseSpec

namespace Direct
open Spec TreeFlow TreeEdit PageLog

-- A private update records its full image *after* computing the
-- operation. In particular, patching a copy reads that copy. A none
-- here records logical retirement, even for a deferred physical free.
abbrev Image := Page × Option Bytes

inductive Buffered (c : Config) : Store → List Request → List Image → Prop where
  | nil (s : Store) : Buffered c s [] []
  | step {s} {r : Request} {rs out xs} :
    effect c s r.target r.op = some out →
    Buffered c (put s r.target out) rs xs →
    Buffered c s (r :: rs) ((r.target, out) :: xs)

-- A cache may release a lease with only its last image. Already
-- computed updates to distinct page numbers can reach the cache in
-- either order. Compose adjacent exchanges to move a release across
-- several independent pages. The computations stay in their original order.
inductive Flush : List Image → List Image → Prop where
  | done : Flush [] []
  | trans {xs ys zs} : Flush xs ys → Flush ys zs → Flush xs zs
  | keep {xs ys} (i : Image) : Flush xs ys → Flush (i :: xs) (i :: ys)
  | combine {p a b xs ys} : Flush ((p, some b) :: xs) ys →
    Flush ((p, some a) :: (p, some b) :: xs) ys
  | swap {p q a b xs ys} : p ≠ q → Flush ((q, b) :: (p, a) :: xs) ys →
    Flush ((p, a) :: (q, b) :: xs) ys

def visible (s : Store) : List Image → Store
  | [] => s
  | (p, a) :: xs => visible (put s p a) xs

-- This postcondition applies after the last writable guard drops.
-- The guard returned by insert must be released unchanged. For a
-- delayed deletion the log includes the erase due on release.
def Released (c : Config) (s : Store) (rs : List Request) (post : Store → Prop) :=
  (∃ xs, Buffered c s rs xs) ∧
  ∀ xs ys, Buffered c s rs xs → Flush xs ys → post (visible s ys)

-- The released view supports the same successful reads, tree and
-- root postconditions. Compare page contents pointwise so the claim
-- needs no extensionality principle for the store.
def Observes (c : Config) (d : Directory) (db cache : Store) :=
  (∀ p, cache p = db p) ∧
  (∀ h p rows, Stored c d db h p rows → Stored c d cache h p rows) ∧
  (∀ h rows root, After c d db h rows root → After c d cache h rows root)

-- In particular the old branch can retire before the new lease
-- publishes the redirected copy. Every backend's private result must
-- agree with the released view, including unused bytes on live pages.
def Visibility : Prop :=
  (∀ (p q : Page) (a b : Bytes), p ≠ q →
    Flush [(q, some a), (q, some b), (p, none)] [(p, none), (q, some b)]) ∧
  ∀ c d s rs ids post, Backed c d s rs ids post →
    Released c s rs fun cache =>
      ∃ db, Settles c d s rs db ∧ post db ∧ Observes c (final d rs) db cache

end Direct
