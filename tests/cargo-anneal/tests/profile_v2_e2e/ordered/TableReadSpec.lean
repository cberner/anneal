-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import PublicMir
import PublicSeq
import TypedRangeSpec
import UpdateSpec

namespace TableRead
open Spec Dispatch Trusted.MirAst

def program (tb : Bool) := if tb then PublicMir.program else PublicSeq.program

-- From GetMir to the public capture. Include every reader, even the
-- constructor, the guard decoder and the external page services.
def slots : List Nat :=
  [17, 19, 23, 27, 6, 7, 8, 9, 50, 57, 18, 20, 16, 24, 25, 10, 26, 28,
    11, 12, 13, 14, 15, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43,
    44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63]

-- The remaining ten bodies are the six public entries, Btree::len
-- and its header reader for each key type.
def Named (p : Program) :=
  let owner := stringAppend "rust-path-v1::<table::ReadOnlyTable<"
  let tree := stringAppend "rust-path-v1::tree_store::btree::Btree::<"
  p.pointerWidthBits = 64 ∧ p.bodies.length = 64 ∧
  [0, 1, 2, 3, 4, 5, 21, 22, 29, 30].map
    (fun i : Nat => p.bodies[i]?.map (fun b => (b.isExternal, b.identity))) =
    List.map (fun name => some (false, name)) [
      owner "&[u8], &[u8]> as table::ReadableTable<&[u8], &[u8]>>::get::<'_, &[u8]>",
      owner "u64, u64> as table::ReadableTable<u64, u64>>::get::<'_, u64>",
      owner "&[u8], &[u8]> as table::ReadableTableMetadata>::len",
      owner "u64, u64> as table::ReadableTableMetadata>::len",
      owner "&[u8], &[u8]> as table::ReadableTableMetadata>::is_empty",
      owner "u64, u64> as table::ReadableTableMetadata>::is_empty",
      tree "&[u8], &[u8]>::len", tree "u64, u64>::len",
      tree "&[u8], &[u8]>::len::{closure#0}",
      tree "u64, u64>::len::{closure#0}"]

def Code :=
  PublicMir.program.mirProfileVersion = 3 ∧
  PublicSeq.program.mirProfileVersion = 2 ∧
  (∀ tb, Named (program tb)) ∧
  Embedded slots [] GetMir.program PublicMir.program ∧
  Embedded slots [] GetSeq.program PublicSeq.program ∧
  Agree PublicMir.program.bodies PublicSeq.program.bodies

-- The table and its tree hold owners of the same live transaction.
def table (name tree : Data) := Data.fields [name, tree, Point.transaction]

-- Execute a closed call from the entry block to return. Each nested
-- call must go to the installed body with its actual arguments.
def RunAt (p : Program) (i : Nat) (ask : Point.Answers) (args : List Data)
    (out : Data) :=
  ∃ b, p.bodies[i]? = some b ∧ b.isExternal = false ∧
    b.argumentCount = args.length ∧ Point.Full ask b Point.straight args out

def call (p : Program) (i : Nat) (ask : Point.Answers) : Point.Answers :=
  fun id args out => id = i ∧ RunAt p id ask args out

def closed : Point.Answers := fun _ _ _ => False

def lengthCalls (p : Program) (fixed : Bool) :=
  call p (if fixed then 22 else 21) (call p (if fixed then 30 else 29) closed)

def Length (p : Program) (fixed : Bool) (t : Data) :=
  RunAt p (if fixed then 3 else 2) (lengthCalls p fixed) [t]

def IsEmpty (p : Program) (fixed : Bool) (t : Data) :=
  RunAt p (if fixed then 5 else 4)
    (call p (if fixed then 3 else 2) (lengthCalls p fixed)) [t]

def Metadata (p : Program) (fixed : Bool) (t : Data) (xs : List Entry) :=
  (∀ out, Length p fixed t out ↔ out = Point.ok (.word xs.length)) ∧
  (∀ out, IsEmpty p fixed t out ↔ out = Point.ok (.test (xs = [])))

-- Evaluate the four blocks of get, including the reflexive Borrow.
-- For every response function, even one refusing a call, this has
-- exactly the effect of calling the embedded Btree::get on the same
-- tree and key. No bound on the recursive lookup comes from this fuel.
def Forward (p : Program) (fixed : Bool) (name tree : Data) (k : Bytes) :=
  let key := Point.asValue fixed k
  ∃ b, p.bodies[if fixed then 1 else 0]? = some b ∧
    b.argumentCount = 2 ∧ ∀ (f : Scan.Typed.Invoke) mapper,
      Scan.Typed.body f mapper b 4 0 (init [table name tree, key]) =
        f (if fixed then 19 else 17) [tree, key]

-- Execute the wrapper with the answer from the well-founded lookup.
-- The point contract also establishes the lifetime and decoding of
-- each returned guard and identifies the source of an I/O error.
def Get (p : Program) (fixed : Bool) (c : Config) (cmp : Compare)
    (s : Store) (name tree : Data) (k : Bytes) (fault : Point.Fault)
    (out : Data) :=
  ∃ b reply, p.bodies[if fixed then 1 else 0]? = some b ∧
    Point.Execution fixed c cmp s fault tree k reply ∧
    ∀ (f : Scan.Typed.Invoke) mapper,
      f (if fixed then 19 else 17) [tree, Point.asValue fixed k] = some reply →
      Scan.Typed.body f mapper b 4 0
        (init [table name tree, Point.asValue fixed k]) = some out

def Reads (p : Program) (fixed : Bool) (c : Config) (cmp : Compare)
    (s : Store) (name : Data) (req : Point.ReadArgs) (xs : List Entry) :
    Option View → Prop
  | none =>
    let tree := Point.receiver req.hint Point.absent Point.absent
    Point.Empty req fixed ∧ Metadata p fixed (table name tree) xs ∧
    ∀ k, Point.typed fixed k → lookup k xs = none ∧ ∀ fault out,
      Get p fixed c cmp s name tree k fault out ↔ out = Point.ok Point.absent
  | some t => ∃ image, s t.root = some image ∧
    let r : Point.Snapshot := ⟨t.root, image⟩
    let tree := Point.cached req r xs.length
    Point.Created req fixed r xs.length ∧
    Metadata p fixed (table name tree) xs ∧
    ∀ k, Point.typed fixed k → ∀ fault, ∃ reply,
      Point.Read req fixed c cmp s r xs.length k fault reply ∧
      Point.Correct fixed fault (lookup k xs) reply ∧
      Point.Outcome req fixed c cmp s r xs.length k fault reply ∧
      ∀ out, Get p fixed c cmp s name tree k fault out ↔ out = reply.result

def Law :=
  Code ∧ (∀ tb fixed name tree key, Forward (program tb) fixed name tree key) ∧
  ∀ tb fixed c cmp, Point.Types fixed c → KeyOrder c cmp →
    ∀ s h root, Update.Valid c s h root → (Update.rows root).length < 2 ^ 64 →
    ∀ name req,
      Reads (program tb) fixed c cmp s name req (Update.rows root) root

end TableRead
