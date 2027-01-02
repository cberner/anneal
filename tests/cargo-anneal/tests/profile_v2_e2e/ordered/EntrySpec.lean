-- Copyright 2027 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableApiEditSpec
import OrderedHistorySpec

namespace TableApi.Entry
open Spec Point
open Dispatch (Data Regs init unit)

-- The projected guard must return with the required binding. A pause
-- carries the reborrow so the next segment writes to the same receiver.
inductive GuardWritten (out self : Data) (last : State) :
    Option (Nat × Scan.Place) → Nat → Regs → State → Prop where
  | done {alias pc s t r} (n : Nat)
      (ret : guardPart n alias pc s t = some (.exit out r last))
      (write : r 1 = some self) : GuardWritten out self last alias pc s t
  | more {alias pc s t next r u saved} (n : Nat)
      (step : guardPart n alias pc s t = some (.pause next r u saved))
      (rest : GuardWritten out self last saved next r u) : GuardWritten out self last alias pc s t
  | no {alias pc s t p other next r u} (n : Nat)
      (step : guardPart n alias pc s t = some (.test p other (some next) r u))
      (guard : ¬p) (rest : GuardWritten out self last none next r u) :
    GuardWritten out self last alias pc s t

def GuardWrites (vs : List Data) (es : List Event) (out self : Data) :=
  vs.length = Mir.arity .entryGuardInsert ∧ GuardWritten out self ⟨[], es.reverse⟩
    none 0 (init vs) ⟨es.map Event.result, []⟩

def fields (tree key : Data) := Data.fields [tree, key]

def occupied (tree key : Data) := Data.tagged 0 [fields tree key]
def vacant (tree key : Data) := Data.tagged 1 [fields tree key]

def receiver (tree : Data) := Data.fields [unit, unit, tree]
def lookupAt (tree key reply : Data) : Event := ⟨.entryLookup, [tree, key], reply⟩
def borrowAt (tree key reply : Data) : Event := ⟨.entryBorrowMut, [tree, key], reply⟩
def eraseAt (tree key reply : Data) : Event := ⟨.entryErase, [tree, key], reply⟩
def putAt (tree key value reply : Data) : Event := ⟨.entryPut, [tree, key, value], reply⟩

def Keys := ∀ tree key,
  Run .entryKey [occupied tree key] [] key ∧ Run .entryKey [vacant tree key] [] key ∧
  Run .occupiedKey [fields tree key] [] key ∧ Run .vacantKey [fields tree key] [] key ∧
  Run .vacantIntoKey [fields tree key] [] key

-- The occupancy tag comes from the lookup in the same tree whose loan
-- travels in the returned entry. Size rejection precedes that lookup.
def Opening := ∀ f k, typed f k → ∀ tree guard e,
  let a := asValue f k
  let args := [receiver tree, a]
  (maxValue < k.length → Returns .tableEntry args [] (tooLarge k.length)) ∧
  (k.length ≤ maxValue →
    Returns .tableEntry args [lookupAt tree a (ok absent)] (ok (vacant tree a)) ∧
    Returns .tableEntry args [lookupAt tree a (ok (present guard))] (ok (occupied tree a)) ∧
    Returns .tableEntry args [lookupAt tree a (err e)] (err e)) ∧
  ∀ reply, Run .tableGetMut args [borrowAt tree a reply] reply

def Access := ∀ tree key guard e,
  let entry := fields tree key
  let hit := ok (present guard)
  Run .occupiedGet [entry] [lookupAt tree key hit] (ok guard) ∧
  Run .occupiedGetMut [entry] [borrowAt tree key hit] (ok guard) ∧
  Run .occupiedIntoMut [entry] [borrowAt tree key hit] (ok guard) ∧
  Run .occupiedGet [entry] [lookupAt tree key (err e)] (err e) ∧
  Run .occupiedGetMut [entry] [borrowAt tree key (err e)] (err e) ∧
  Run .occupiedIntoMut [entry] [borrowAt tree key (err e)] (err e) ∧
  Run .occupiedRemove [entry] [eraseAt tree key hit] (ok guard) ∧
  Run .occupiedRemoveEntry [entry] [eraseAt tree key hit] (ok (.fields [key, guard])) ∧
  Run .occupiedRemove [entry] [eraseAt tree key (err e)] (err e) ∧
  Run .occupiedRemoveEntry [entry] [eraseAt tree key (err e)] (err e)

-- Both insert wrappers validate the requested size before trying to
-- change membership. If the new guard cannot be opened after a vacant
-- insert, the error does not undo the completed insert.
def Inserts (a b : Data) (k v : Bytes) (tree old guard e : Data) :=
  let args := [fields tree a, b]
  let good := validate k v (ok unit)
  let empty := putAt tree a b (ok absent)
  let found := borrowAt tree a (ok (present guard))
  let failed := putAt tree a b (err e)
  Run .occupiedInsert args [validate k v (err e)] (err e) ∧
  Run .vacantInsert args [validate k v (err e)] (err e) ∧
  Run .occupiedInsert args [good, putAt tree a b (ok (present old))] (ok old) ∧
  Run .occupiedInsert args [good, failed] (err e) ∧
  Run .vacantInsert args [good, failed] (err e) ∧
  Run .vacantInsert args [good, empty, found] (ok guard) ∧
  Run .vacantInsert args [good, empty, borrowAt tree a (err e)] (err e)

def Inserting := ∀ f k v, typed f k → typed f v → ∀ tree old guard e,
  Inserts (asValue f k) (asValue f v) k v tree old guard e

def CallsDefault (a b : Data) (k v : Bytes) (tree guard default modify e : Data) :=
  let available := occupied tree a
  let missing := vacant tree a
  let held := borrowAt tree a (ok (present guard))
  let written := [validate k v (ok unit), putAt tree a b (ok absent), held]
  Run .entryOrInsert [available, b] [held] (ok guard) ∧
  Run .entryOrInsertWith [available, default] [held] (ok guard) ∧
  Run .entryOrInsertWithKey [available, default] [held] (ok guard) ∧
  Run .entryOrInsert [missing, b] written (ok guard) ∧
  Run .entryOrInsertWith [missing, default] (⟨.entryDefault, [default, unit], b⟩ :: written)
    (ok guard) ∧
  Run .entryOrInsertWithKey [missing, default]
    (⟨.entryDefaultAtKey, [default, .fields [a]], b⟩ :: written) (ok guard) ∧
  Run .entryAndModify [missing, modify] [] (ok missing) ∧
  Run .entryAndModify [available, modify]
    [held, ⟨.entryModify, [modify, .fields [guard]], ok unit⟩] (ok available) ∧
  Run .entryAndModify [available, modify]
    [held, ⟨.entryModify, [modify, .fields [guard]], err e⟩] (err e) ∧
  Run .entryAndModify [available, modify] [borrowAt tree a (err e)] (err e)

-- An occupied entry can fail while borrowing. On the vacant path the
-- default has already been evaluated when validation or storage fails.
def DefaultFailures (method : Method) (tree a b arg e : Data) (k v : Bytes)
    (callback : List Event) :=
  let args := [vacant tree a, arg]
  let checked := validate k v (ok unit)
  Run method [occupied tree a, arg] [borrowAt tree a (err e)] (err e) ∧
  Run method args (callback ++ [validate k v (err e)]) (err e) ∧
  Run method args (callback ++ [checked, putAt tree a b (err e)]) (err e) ∧
  Run method args (callback ++ [checked, putAt tree a b (ok absent), borrowAt tree a (err e)])
    (err e)

def CallbackCalls := ∀ f k v, typed f k → typed f v → ∀ tree guard default modify e,
  let a := asValue f k
  let b := asValue f v
  CallsDefault a b k v tree guard default modify e ∧
  DefaultFailures .entryOrInsert tree a b b e k v [] ∧
  DefaultFailures .entryOrInsertWith tree a b default e k v [⟨.entryDefault, [default, unit], b⟩] ∧
  DefaultFailures .entryOrInsertWithKey tree a b default e k v
    [⟨.entryDefaultAtKey, [default, .fields [a]], b⟩]

def zeroBytes (n : Nat) : Bytes := List.replicate n 0

def checkReserve (k : Bytes) (n : Nat) (out : Data) : Event :=
  ⟨.validate, [.word k.length, .word n], out⟩

def Reservation := ∀ f k, typed f k → ∀ n tree reply e,
  let a := asValue f k
  let args := [receiver tree, a, .word n]
  Run .tableReserve args [checkReserve k n (err e)] (err e) ∧
  Run .tableReserve args [checkReserve k n (ok unit),
    ⟨.entryReserve, [tree, a, .word n], reply⟩] reply

def reservationEvents (c : Config) (root key : Data) (n : Nat) (result : Data) :=
  let buf := Data.bytes (zeroBytes n)
  [⟨.zeros, [.word 0, .word n], buf⟩, setup c root,
    ⟨.decodeEntry, [buf], buf⟩, inserting c root key buf result, merge]

-- A reservation initializes the byte slice before asking the mutator
-- for its value lease. The returned guard is the second element of
-- the mutator's result, even when an old binding is present.
def Initialized := ∀ c root key n old guard e,
  let args := [Update.account c root, key, .word n]
  Run .treeReserve args (reservationEvents c root key n (ok (.fields [old, guard])))
    (ok guard) ∧
  Run .treeReserve args (reservationEvents c root key n (err e)) (err e)

def span (lo hi : Nat) := Data.fields [.word lo, .word hi]

def ReservedSlice := ∀ page (image : Bytes) lo n,
  lo + n ≤ image.length → image.length < 2 ^ 64 →
  let bytes := (image.drop lo).take n
  bytes.length = n ∧
  Returns .reservedBytes [.fields [page, .word lo, .word n, unit]]
    [⟨.pageMut, [page], .bytes image⟩,
     ⟨.sliceMut, [.bytes image, span lo (lo + n)], .bytes bytes⟩] (.bytes bytes)

def attached (tree width lease : Data) (idx : Nat) :=
  Data.fields [.tagged 0 [lease, .word idx], tree, width]

def detached (tree width : Data) (k v : Bytes) :=
  Data.fields [.tagged 1 [.bytes (k ++ v), .word k.length], tree, width]

def DetachedSlices := ∀ (k value : Bytes),
  (k ++ value).take k.length = k ∧ (k ++ value).drop k.length = value

def rebuildCall (tree : Data) (k old v : Bytes) (reply : Data) : List Event :=
  [⟨.rebuildValue, [tree, .bytes ((k ++ old).take k.length), .bytes v], reply⟩]

def guardLimit (v : Bytes) : Event := ⟨.width, [.word v.length], unit⟩

def Admitted (key value : Bytes) :=
  value.length ≤ maxValue ∧ value.length + key.length ≤ maxPair

def Retry := ∀ f k old value, typed f value → Admitted k value →
  ∀ tree width lease idx e,
  let args := [detached tree width k old, asValue f value]
  let fits := guardLimit value
  let made := ok (.fields [lease, .word idx])
  GuardWrites args (fits :: rebuildCall tree k old value made)
    (ok unit) (attached tree width lease idx) ∧
  GuardWrites args (fits :: rebuildCall tree k old value (err e))
    (err e) (detached tree width k old)

def DetachedValue := ∀ f tree width k old, typed f old →
  Run .entryGuardValue [detached tree width k old]
    [⟨.decodeEntry, [.bytes ((k ++ old).drop k.length)], asValue f old⟩] (asValue f old)

def AttachedValue := ∀ f tree width page image lo n idx,
  let payload := (List.drop lo image).take n
  typed f payload → lo + n ≤ image.length → image.length < 2 ^ 64 →
  let lease := Data.fields [page, .word lo, .word n, unit]
  Returns .entryGuardValue [attached tree width lease idx]
    [⟨.pageBytes, [page], .bytes image⟩,
     ⟨.sliceIndex, [.bytes image, span lo (lo + n)], .bytes payload⟩,
     ⟨.decodeEntry, [.bytes payload], asValue f payload⟩] (asValue f payload)

-- Growing a value may require a different leaf. Take a copy of the
-- current key and value before giving up the old page loan.
def growthChecks (page : Data) (image : Bytes) (width valWidth leaf entry : Data)
    (idx : Nat) (k : Bytes) : List Event :=
  [⟨.pageBytes, [page], .bytes image⟩, ⟨.fixed, [], valWidth⟩,
   ⟨.entryLeaf, [.bytes image, width, valWidth], leaf⟩,
   ⟨.readLeafEntry, [leaf, .word idx], present entry⟩,
   ⟨.keyRef, [entry], .bytes k⟩]

def Grow := ∀ f k old value, typed f value → Admitted k value →
  ∀ tree page width valWidth leaf entry (image : Bytes) lo idx lease next e,
    let prior := Data.fields [page, .word lo, .word old.length, unit]
    let args := [attached tree width prior idx, asValue f value]
    let checks := growthChecks page image width valWidth leaf entry idx k
    let flow := [guardLimit value] ++ checks ++
      [⟨.fixed, [], valWidth⟩,
       ⟨.canReplace, [page, .word idx, width, valWidth, .bytes value], .word 0⟩] ++
      checks ++ [⟨.valueRef, [entry], .bytes old⟩]
    let made := ok (.fields [lease, .word next])
    GuardWrites args (flow ++ rebuildCall tree k old value made)
      (ok unit) (attached tree width lease next) ∧
    GuardWrites args (flow ++ rebuildCall tree k old value (err e))
      (err e) (detached tree width k old)

def replacementEvents (page width valWidth editor leaf : Data) (start next : Bytes)
    (idx offset : Nat) (value : Bytes) : List Event :=
  [⟨.fixed, [], valWidth⟩,
   ⟨.canReplace, [page, .word idx, width, valWidth, .bytes value], .word 1⟩,
   ⟨.pageMut, [page], .bytes start⟩, ⟨.fixed, [], valWidth⟩,
   ⟨.entryLeafMut, [.bytes start, width, valWidth], editor⟩,
   ⟨.replaceValue, [editor, .word idx, .bytes value], unit⟩,
   ⟨.pageBytes, [page], .bytes next⟩, ⟨.fixed, [], valWidth⟩,
   ⟨.entryLeaf, [.bytes next, width, valWidth], leaf⟩,
   ⟨.valueOffset, [leaf, .word idx], present (.word offset)⟩]

def InPlace := ∀ f k value, typed f value → Admitted k value →
  ∀ tree page width valWidth leaf entry editor nextLeaf (before after : Bytes) lo n idx offset,
    let lease := Data.fields [page, .word lo, .word n, unit]
    let next := Data.fields [page, .word offset, .word value.length, unit]
    GuardWrites [attached tree width lease idx, asValue f value]
      ([guardLimit value] ++ growthChecks page before width valWidth leaf entry idx k ++
       replacementEvents page width valWidth editor nextLeaf before after idx offset value)
      (ok unit) (attached tree width next idx) ∧
    (offset + value.length ≤ after.length → after.length < 2 ^ 64 →
     (after.drop offset).take value.length = value →
      Returns .entryGuardValue [attached tree width next idx]
        [⟨.pageBytes, [page], .bytes after⟩,
         ⟨.sliceIndex, [.bytes after, span offset (offset + value.length)], .bytes value⟩,
         ⟨.decodeEntry, [.bytes value], asValue f value⟩] (asValue f value))

-- Service replies describe each branch for admitted sizes in the two
-- pinned, typed value layouts.
def GuardInsert := InPlace ∧ Grow ∧ Retry
def GuardValue := AttachedValue ∧ DetachedValue ∧ DetachedSlices

-- Releasing a writable slice publishes its final bytes at the slice's
-- offset in the live page image. The prefix, suffix and size agree with
-- the image that was lent, including for a zero-length reservation.
def Release := ∀ (image value : Bytes) lo n,
  value.length = n → lo + n ≤ image.length →
    let out := image.take lo ++ value ++ image.drop (lo + n)
    out.length = image.length ∧ out.take lo = image.take lo ∧
    (out.drop lo).take n = value ∧ out.drop (lo + n) = image.drop (lo + n)

-- A successful insertion service lends the new binding at the
-- supplied offset. Reuse that same lease in the table return and AsMut.
def ReservationUse := ∀ f (c : Config) root k n old page image lo,
  typed f k → lo + n ≤ image.length → image.length < 2 ^ 64 →
  (image.drop lo).take n = zeroBytes n →
  let lease := Data.fields [page, .word lo, .word n, unit]
  let tree := Update.account c root
  let key := asValue f k
  Run .tableReserve [receiver tree, key, .word n]
    [checkReserve k n (ok unit), ⟨.entryReserve, [tree, key, .word n], ok lease⟩] (ok lease) ∧
  Run .treeReserve [tree, key, .word n]
    (reservationEvents c root key n (ok (.fields [old, lease]))) (ok lease) ∧
  Returns .reservedBytes [lease]
    [⟨.pageMut, [page], .bytes image⟩,
     ⟨.sliceMut, [.bytes image, span lo (lo + n)], .bytes (zeroBytes n)⟩] (.bytes (zeroBytes n))

-- The rebuild service publishes a replacement at the encoded key
-- borrowed by the guard. Its native post-state supplies the next
-- invocation's tree, which may have a different root and height.
inductive Replacements (fixed : Bool) (c : Config) (cmp : Compare) (key : Bytes) :
    Ordered.History.Version → Bytes → List Bytes → Ordered.History.Version → Bytes → Prop where
  | done {s old} : Replacements fixed c cmp key s old [] s old
  | next {s t u old v rest last}
      (edit : Ordered.History.Step fixed c cmp s (.edit key (some v) (some old)) t)
      (more : Replacements fixed c cmp key t v rest u last) :
    Replacements fixed c cmp key s old (v :: rest) u last

def CurrentBinding := ∀ f c cmp key s old values t last,
  Replacements f c cmp key s old values t last → lookup key s.rows = some old →
    lookup key t.rows = some last ∧ t.rows.length = s.rows.length ∧
    ∀ q, q ≠ key → lookup q t.rows = lookup q s.rows

def exampleBytes (fixed : Bool) (n : Nat) :=
  if fixed then little 8 n else [BitVec.ofNat 8 n]

def Examples : Prop := ∀ fixed,
  let k := exampleBytes fixed 10
  let v := exampleBytes fixed 20
  let a := asValue fixed k
  let b := asValue fixed v
  let tree := Data.token 1
  let guard := Data.token 2
  let callback := Data.token 3
  let ready := borrowAt tree a (ok (present guard))
  Run .entryOrInsertWithKey [vacant tree a, callback]
    [⟨.entryDefaultAtKey, [callback, .fields [a]], b⟩,
     validate k v (ok unit), putAt tree a b (ok absent), ready] (ok guard) ∧
  Run .entryOrInsertWithKey [occupied tree a, callback] [ready] (ok guard)

structure Law : Prop where
  keys : Keys
  opening : Opening
  access : Access
  inserting : Inserting
  callbacks : CallbackCalls
  reserve : Reservation
  initialized : Initialized
  slice : ReservedSlice
  reservationUse : ReservationUse
  guardInsert : GuardInsert
  guardValue : GuardValue
  release : Release
  currentBinding : CurrentBinding
  examples : Examples

end TableApi.Entry
