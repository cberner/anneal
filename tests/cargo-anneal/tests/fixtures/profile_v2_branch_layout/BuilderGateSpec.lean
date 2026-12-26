-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import GateMir
import DispatchPortSpec

namespace Dispatch.Gate
open Spec GateMir BranchBuild Trusted.MirAst

def named (i : Nat) (b : Trusted.MirAst.Body) (name : String) :=
  program.bodies[i]? = some b ∧ b.identity = stringAppend "rust-path-v1::" name

-- The gate and the builder must use the same sizing programs.
-- Only the call to PageNumber::serialized_size changes number.
def Code : Prop :=
  program.pointerWidthBits = 64 ∧
  named 0 body_0 "tree_store::btree_base::LeafBuilder::<'a, 'b>::should_split" ∧
  named 1 body_1 "tree_store::btree_base::BranchBuilder::<'a, 'b>::to_single_child" ∧
  named 2 body_2 "tree_store::btree_base::BranchBuilder::<'a, 'b>::required_bytes" ∧
  named 3 body_3 "tree_store::btree_base::BranchBuilder::<'a, 'b>::should_split" ∧
  named 4 body_4 "tree_store::page_store::page_manager::PageAllocator::get_page_size" ∧
  named 5 body_5 "tree_store::btree_base::leaf_split_required" ∧
  named 6 body_6 "tree_store::btree_base::RawBranchBuilder::<'b>::required_bytes" ∧
  named 7 body_7 "tree_store::btree_base::leaf_fits_one_page" ∧
  named 8 body_8 "tree_store::page_store::base::PageNumber::serialized_size" ∧
  named 9 body_9 "tree_store::btree_base::RawLeafBuilder::<'a>::required_bytes" ∧
  body_9 = BuildMir.body_17 ∧ body_8 = BuildMir.body_23 ∧
  body_6 = renumber (fun i => if i = 23 then 8 else i) BuildMir.body_9

-- Rust can return the comparison itself or a literal via a short
-- circuit. In each case its truth value must match the caller's test.
def Answer (p : Prop) : Data → Prop
  | .word 0 => ¬p
  | .word 1 => p
  | .test q => q ↔ p
  | _ => False

abbrev Test (b : Trusted.MirAst.Body) (args : List Data) (es : List Event)
    (p : Prop) :=
  Path b (Answer p) (fun _ _ => False) 0 (init args) es

def pageSize (c : Config) := Event.call 4 [allocator] (.word c.pageSize)

def args (c : Config) (n bytes : Nat) :=
  [Data.word n, .word bytes, width c.keyWidth, width c.valueWidth]

def fits (c : Config) (n bytes : Nat) :=
  keyStart c n + bytes ≤ c.pageSize ∧ n ≤ 65535

def split (c : Config) (n bytes : Nat) :=
  1 < n ∧ (c.pageSize < keyStart c n + bytes ∨ 65535 < n)

def LeafTest (c : Config) (n bytes : Nat) :=
  let data := args c n bytes
  let all := data ++ [.word c.pageSize]
  LeafRequest c n bytes ∧
    Test body_7 all [.call 9 data (.word (keyStart c n + bytes))] (fits c n bytes) ∧
    Test body_5 all [.call 7 all (.test (fits c n bytes))] (split c n bytes)

def Leaf (c : Config) (xs : List Entry) :=
  let n := xs.length
  let bytes := payload xs
  let call := Event.call 5 (args c n bytes ++ [.word c.pageSize]) (.test (split c n bytes))
  Trace body_0 [input c xs] [pageSize c, call] (.test (split c n bytes))

noncomputable def size (a : BranchArgs) := branchSize a.ks.length a.ks.flatten.length a.w.isSome

noncomputable def request (a : BranchArgs) :=
  Event.call 6 [.word a.ks.length, .word a.ks.flatten.length, width a.w] (.word (size a))

def Branch (c : Config) (a : BranchArgs) :=
  BranchRequest a.w a.ks.length a.ks.flatten.length ∧
    Trace body_2 [a.input] [request a] (.word (size a)) ∧
    Test body_3 [a.input] [request a, pageSize c]
      (splitBranch c a.ks.length a.ks.flatten.length) ∧
    (∀ p, a.ps = [p] → Trace body_1 [a.input] []
      (.tagged 1 [child p (a.sums 0)])) ∧
    (1 < a.ps.length → Trace body_1 [a.input] [] (.tagged 0 []))

def Law : Prop :=
  Code ∧ (∀ p : Port, Trace body_4 [p.store] [] (.word p.base)) ∧
    (∀ c n bytes, n < 2^64 → keyStart c n + bytes < 2^64 → LeafTest c n bytes) ∧
    (∀ c xs, xs.length < 2^64 → leafSize c xs < 2^64 → Leaf c xs) ∧
    ∀ c a, a.w = c.keyWidth → size a < 2^64 → Branch c a

end Dispatch.Gate
