-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import FlushFrameSpec
import WalkProgressSpec

namespace TableProgress.Flush
open Spec Point TableApi
open Dispatch (Data unit)
open TreeFlow (num header)

-- Seek uses the newly installed root in the same mutable loan. Rebuild
-- its tip from the page chosen by Scan, not from the pre-flush position.
def located (x : Scan.Focus) (page : Bytes) :=
  Pop.tip (TreeFlow.immutable x.tip.page page) x.tip.pos x.tip.len

def rootAt (t : View) (sum : Nat) := present (header t.root sum t.rows.length)

def seekFetch (p : Multi.Pool) (q : Page) (v : Data) : Event :=
  ⟨.getPage, [p.allocator, num q, absent], v⟩

def seekDown (p : Multi.Pool) (raw : Data) (g : Gap Bytes) (v : Data) : List Event :=
  [⟨.makePath, [], Pop.pathRef⟩,
   ⟨.descend, [raw, offset g, Pop.pathRef, .fields [p.allocator]], v⟩]

def Seek (p : Multi.Pool) (root : Data) (g : Gap Bytes) (es : List Event) (out pos : Data) :=
  let a : Owner := ⟨p, root⟩
  Writes .seekTo [a.editor (state absent absent false), offset g] es out
    (a.editor (state pos absent false))

def fetched (w : Scan.World) (q : Page) (after : Scan.History) (out : Scan.Data) :=
  Scan.Trace w .fetch [.shared Scan.fetcher, .number q] (.live []) after out []

def followed (w : Scan.World) (q : Page) (g : Gap Bytes) (after : Scan.History)
    (out : Scan.Data) (path : List Scan.Frame) :=
  Scan.Trace w .descend [.page q, Scan.gap g, .mutable (.frames []), .mutable Scan.fetcher]
    (.live [q]) after out [.frames path, Scan.fetcher]

-- Denial at the root prevents the allocation of a path. A denial below
-- it returns the partial path to the descent caller, which drops it.
inductive Reached (w : Scan.World) (p : Multi.Pool) (t : View) (sum : Nat)
    (g : Gap Bytes) (fault : Page → Data) (x : Scan.Focus) : End → Prop where
  | refused (no : w.allow [] t.root = false)
      (call : fetched w t.root (.failed [] t.root) (Scan.err (.failure t.root)))
      (ret : Seek p (rootAt t sum) g [seekFetch p t.root (err (fault t.root))]
        (err (fault t.root)) absent) : Reached w p t sum g fault x (.denied (fault t.root))
  | interrupted {page done q path} (stored : w.store t.root = some page)
      (get : fetched w t.root (.live [t.root]) (Scan.ok (.page t.root)))
      (no : w.allow done q = false)
      (down : followed w t.root g (.failed done q) (Scan.err (.failure q)) path)
      (ret : let raw := TreeFlow.immutable t.root page
             Seek p (rootAt t sum) g
               (seekFetch p t.root (ok raw) :: seekDown p raw g (err (fault q)))
               (err (fault q)) absent) : Reached w p t sum g fault x (.denied (fault q))
  | positioned {page leaf done} (stored : w.store t.root = some page)
      (seen : w.store x.tip.page = some leaf)
      (get : fetched w t.root (.live [t.root]) (Scan.ok (.page t.root)))
      (down : followed w t.root g (.live done) (Scan.ok (Scan.leafValue x.tip)) x.path)
      (ret : let raw := TreeFlow.immutable t.root page
             let found := located x leaf
             Seek p (rootAt t sum) g
               (seekFetch p t.root (ok raw) :: seekDown p raw g (ok found))
               (ok unit) (present (Pop.atLeaf found))) :
        Reached w p t sum g fault x (.moved (Pop.atLeaf (located x leaf)))

def Refocus (w : Scan.World) (p : Multi.Pool) (h : Nat) (t : View) (sum : Nat)
    (g : Gap Bytes) (fault : Page → Data) (z : End) :=
  z.reseek = true ∧ z.install = ok unit ∧
  ∃ x l r, t.rows = l ++ r ∧ Scan.Cut w.cmp g l r ∧ Scan.AtGap w.cfg w.store h t x l r ∧
    Scan.Down w g t.root x ∧ x.path.length ≤ 128 ∧ Reached w p t sum g fault x z

end TableProgress.Flush
