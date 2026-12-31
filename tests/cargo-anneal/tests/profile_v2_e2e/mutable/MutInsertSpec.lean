-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutOfferSpec

namespace MutCursor
open Spec
open Scan (Data absent)

variable {a : Profile}

def newLeft (desc : Bool) (l : List Entry) (e : Entry) :=
  if desc then l else l ++ [e]

def newRight (desc : Bool) (r : List Entry) (e : Entry) :=
  if desc then e :: r else r

inductive Put (z : Storage a) (i : Image) (s : State) (l r : List Entry)
    (desc : Bool) (e : Entry) :
    Image → State → List Entry → List Entry → Data → List Event → Prop where
  | large {why : Error} (error : limits e = some why) :
    Put z i s l r desc e i s l r why.insert (checked e)
  | refused {j h xs first log} (offer : Offer z i s l r desc e j h xs first log true) :
    Put z i s l r desc e j (afterRefusal j h desc xs) l r rejected
      (tryLog h desc xs e true first log [])
  | added {j h xs first log k t tail} (offer : Offer z i s l r desc e j h xs first log false)
      (edit : Added a j h desc xs e)
      (stored : Stored z j h desc (extendRun desc xs e) k t tail) :
    Put z i s l r desc e k t (newLeft desc l e) (newRight desc r e) accepted
      (tryLog h desc xs e false first log tail)

inductive InsertFault (z : Storage a) (i : Image) (s : State) (l r : List Entry)
    (desc : Bool) (e : Entry) : Error → State → List Event → Recovery → Prop where
  | seek {log} (fits : limits e = none) (fail : Unsettled z i s log) :
    InsertFault z i s l r desc e z.settle.error (clean i.root absent)
      (checked e ++ log ++ poisonLog (clean i.root absent)) (.stored i none)
  | start {u first why t log image} (fits : limits e = none)
      (ready : Settled z i l r s u first) (fail : StartFault z i desc u l r why t log image) :
    InsertFault z i s l r desc e why t (checked e ++ (first ++ log) ++ poisonLog t)
      (afterFlush none image)
  | flush {j h xs first log why t tail image}
      (offer : Offer z i s l r desc e j h xs first log false)
      (added : Added a j h desc xs e)
      (full : threshold ≤ size (h.live desc (extendRun desc xs e)).buffer)
      (fail : Interrupted z z.eager j h desc (extendRun desc xs e) why t tail image) :
    InsertFault z i s l r desc e why t (tryLog h desc xs e false first log tail ++ poisonLog t)
      (afterFlush (some e) image)

-- Precisely the keys strictly between the two sides may be inserted.
-- A size or ordering error preserves the logical gap and does not
-- latch a storage error. The new row is visible before any later flush.
def FitsAt (c : Config) (l r : List Entry) (k : Bytes) :=
  (∀ x, x ∈ l → c.lt x.1 k) ∧ (∀ x, x ∈ r → c.lt k x.1)

def InsertMap (a : Profile) (l r : List Entry) (e : Entry)
    (u v : List Entry) (out : Data) :=
  (out = accepted ↔ limits e = none ∧ FitsAt a.cfg l r e.1) ∧
  (limits e = none → lookup e.1 (l ++ r) ≠ none → out = rejected) ∧
  (out ≠ accepted → u = l ∧ v = r) ∧
  (out = accepted → u ++ v = l ++ e :: r ∧ (u ++ v).length = (l ++ r).length + 1 ∧
    lookup e.1 (l ++ r) = none ∧
    ∀ k, lookup k (u ++ v) = if k = e.1 then some e.2 else lookup k (l ++ r))

def Inserts (z : Storage a) (i : Image) (s : State) (l r : List Entry)
    (d : Side) (e : Entry) :=
  (∃ j t u v out log, Put z i s l r (descending d) e j t u v out log ∧
    Ready a j t u v ∧ InsertMap a l r e u v out ∧
    Public (insert d) s (insertArgs e) out t false log) ∨
  ∃ why t log recovery, InsertFault z i s l r (descending d) e why t log recovery ∧
    Public (insert d) s (insertArgs e) why.insert t true log

def Inserting : Prop :=
  ∀ a i s l r, Ready a i s l r → ∀ d e, Typed a e →
    ∀ z : Storage a, Inserts z i s l r d e

end MutCursor
