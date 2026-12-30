-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import LayoutOps

namespace MVCC.LayoutOps
open FileGrowth MirView ControllerPath LayoutMath DeviceCall

-- Keep the individual requests for nested calculations. In the
-- exact-multiple cases the rounding helper returns its input. Its
-- divisibility test is also a precondition for that response.
def primitive (m : Mode) (s : State) (i : Nat) :
    String → List Cell → Option State
  | "core::convert::From::from", [.number n]
  | "core::convert::Into::into", [.number n] => some (s.put i (.number n))
  | "core::convert::TryInto::try_into", [.number n] =>
    some ((s.put i (.narrow n)).check (n < 4294967296))
  | "core::result::Result::<T, E>::unwrap", [.narrow n] => some (s.put i (.number n))
  | "core::num::<impl u64>::is_multiple_of", [.number a, .number b] =>
    some (s.put i (.flag 1 (a % b = 0)))
  | "core::option::Option::<T>::is_some", [.tail r] =>
    match m with
    | .count32 false => some (s.put i (.flag 0 (r.pages = 0)))
    | .count32 true => some (s.put i (.flag 1 (0 < r.pages)))
    | _ => none
  | "core::option::Option::<T>::as_ref", [.tail r] => some (s.put i (.tail r))
  | "core::option::Option::<T>::unwrap", [.tail r] =>
    some ((s.put i (.row r)).check (0 < r.pages))
  | "core::option::Option::<T>::map", [.tail r, .usable] =>
    some (s.put i (.mapped (r.pages * r.size)))
  | "core::option::Option::<T>::unwrap_or_default", [.mapped n] =>
    some (s.put i (.number n))
  | "tree_store::page_store::layout::RegionLayout::new",
      [.number cap, .number h, .number size] =>
    let template := Region.mk cap h size
    some ((s.put i (.row template)).note (.create template))
  | "tree_store::page_store::layout::round_up_to_multiple_of", [.number n, .number size] =>
    some (((s.put i (.number n)).check (n % size = 0)).note (.round n size))
  | "tree_store::page_store::layout::RegionLayout::calculate",
      [.number n, .number cap, .number h, .number size] =>
    some ((s.put i (.row ⟨n / size, h, size⟩)).note (.calculate n ⟨size, cap, h⟩))
  | "tree_store::page_store::layout::RegionLayout::usable_bytes", [.row r] =>
    some (s.put i (.number (r.pages * r.size)))
  | "tree_store::page_store::layout::RegionLayout::page_size", [.row r] =>
    some (s.put i (.number r.size))
  | "tree_store::page_store::layout::RegionLayout::len", [.row r] =>
    let n := r.header * r.size + r.pages * r.size
    some ((s.put i (.number n)).note (.length r))
  | "tree_store::page_store::layout::DatabaseLayout::num_regions", [.layout f x] =>
    some ((s.put i (.number x.count)).note (.count f x))
  | "tree_store::page_store::layout::DatabaseLayout::region_base_address",
      [.layout f x, .number j] =>
    some ((s.put i (.number (base f j))).note (.base f x j))
  | "tree_store::page_store::layout::DatabaseLayout::region_layout",
      [.layout f x, .number j] =>
    -- The only request here is len's last-index call. Check j in
    -- the effect log, then check region_layout itself at that index.
    some ((s.put i (.row (part f (width f x)))).note (.select f x j))
  | _, _ => none

def step (m : Mode) (pc : Nat) (op : Instruction) (s : State) : Option State :=
  match op with
  | .statement (.assign ⟨i, []⟩ e) => some (s.put i (evaluate m pc s e))
  | .statement (.live i) | .statement (.dead i) => some (s.put i .plain)
  | .statement (.mention _) => some s
  | .edge (.call f args i _) => primitive m s i f.path (args.map (read s))
  | .edge (.check a _ _ _ _) | .edge (.switch a _ _) =>
    match read s a with
    | .flag _ test => some (s.check test)
    | .number _ => some s
    | _ => none
  | .edge (.jump _) | .edge .done => some s
  | _ => none

def request (b : MirView.Body) (flow : Flow.Body) (m : Mode) (s : State)
    (path : List Nat) (value : Cell) (calls : List Event := []) : Request State :=
  ⟨b, flow, ⟨scalar, step m⟩, s, path,
    fun t => t.get 0 = value ∧ t.calls = calls ∧ t.due⟩

end MVCC.LayoutOps
