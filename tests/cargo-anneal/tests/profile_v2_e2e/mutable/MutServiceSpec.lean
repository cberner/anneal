-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MutPushSpec

namespace MutCursor
open Spec
open Scan (Data absent)

-- Choose resources for one public call. Reads at different stages
-- can fail independently, even when they visit the same page.
structure Fetch where
  allow : Permit
  error : Error

-- The storage service supplies an input plan or reports an error.
-- In particular it supplies neither the resulting tree nor a bound
-- on the number of cursor steps. The header after failure is opaque.
inductive Allocation (a : Profile) (i : Image) (h : Home) (xs : List Entry) where
  | failed (why : Error) (root : Data)
  | grant (b : TreeFlow.SpliceRun.Batch) (d : PageLog.Directory) (supply : Supply a i h xs b d)

inductive Removal (a : Profile) (i : Image) (t : View) (x : Scan.Focus) (n : Nat) where
  | failed (why : Error) (root : Data)
  | grant (p : Plan) (supply : Granted a i t x n p)

structure Storage (a : Profile) where
  allocate : ∀ i h xs, Allocation a i h xs
  remove : ∀ i t x n, Removal a i t x n
  resume : Fetch
  settle : Fetch
  access : Fetch
  eager : Fetch

variable {a : Profile}

-- The projected cursor stores only part of the original leaf. Require
-- the allocation input to identify that leaf even on the error path.
structure Rebuilt (z : Storage a) (i : Image) (h : Home) (desc : Bool) (xs : List Entry)
    (j : Image) (q : Gap Bytes) : Prop where
  pending : Pending a i h desc xs
  installed : match z.allocate i h xs with
    | .failed _ _ => False
    | .grant b d _ => Spliced a i j h desc xs b d
  target : ResumeAt a j (h.live desc xs) q

-- Even after root growth the new focus recovers exactly the current
-- logical split. An unsuccessful search here follows an installation.
inductive Resumed (z : Storage a) (f : Fetch) (i : Image) (h : Home)
    (desc : Bool) (xs : List Entry) : Image → Data → List Event → Prop where
  | found {j q pos log} (rebuilt : Rebuilt z i h desc xs j q)
      (read : Arrived a f.allow q j pos log)
      (path : At a j pos (h.live desc xs).before (h.live desc xs).after) :
    Resumed z f i h desc xs j pos (flushLog a i h desc xs accepted j.root ++ log)

-- Keep the installed image when only the search failed. A failed
-- mutation supplies no image, even if the header looks unchanged.
inductive Interrupted (z : Storage a) (f : Fetch) (i : Image) (h : Home)
    (desc : Bool) (xs : List Entry) : Error → State → List Event → Option Image → Prop where
  | splice {why root} (pending : Pending a i h desc xs)
      (failure : z.allocate i h xs = .failed why root) :
    Interrupted z f i h desc xs why (lost root) (flushLog a i h desc xs why.result root) none
  | seek {j q log} (rebuilt : Rebuilt z i h desc xs j q)
      (failure : Denied a f.allow q f.error j log) :
    Interrupted z f i h desc xs f.error (clean j.root absent)
      (flushLog a i h desc xs accepted j.root ++ log) (some j)

-- A read error can follow a successful write. Only the eager flush
-- includes a new entry from the very call that returned the error.
inductive Recovery where
  | stored (j : Image) (extra : Option Entry)
  | buffered
  | spliceFailed
  | popFailed

def afterFlush (extra : Option Entry) : Option Image → Recovery
  | none => .spliceFailed
  | some j => .stored j extra

-- A deletion defers its seek to the next method that actually needs
-- the path. A flush may therefore be unnecessary even for a move.
inductive Settled (z : Storage a) (i : Image) (l r : List Entry) :
    State → State → List Event → Prop where
  | stay {s : State} (clear : s.pending = absent) : Settled z i l r s s []
  | seek {k pos log} (read : Arrived a z.settle.allow (.before k) i pos log)
      (path : At a i pos l r) :
    Settled z i l r (reseeking i.root k) (clean i.root pos) log

def Unsettled (z : Storage a) (i : Image) (s : State) (log : List Event) :=
  ∃ k, s = reseeking i.root k ∧ Denied a z.settle.allow (.before k) z.settle.error i log

end MutCursor
