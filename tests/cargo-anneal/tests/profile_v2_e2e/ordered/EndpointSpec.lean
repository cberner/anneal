-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableReadSpec

namespace TableRead.Edge
open Spec Dispatch Trusted.MirAst

-- Select the first or last existing slot. The branch and leaf cases
-- separately establish that the array is nonempty before subtraction.
def index (last : Bool) (n : Nat) := if last then n - 1 else 0
def endpoint {α : Type} (last : Bool) (xs : List α) := xs[index last xs.length]?

def wrapper (fixed last : Bool) :=
  if last then (if fixed then 5 else 4) else (if fixed then 1 else 0)

def start (fixed last : Bool) :=
  if last then (if fixed then 33 else 32) else (if fixed then 27 else 25)

def helper (fixed last : Bool) :=
  if last then (if fixed then 52 else 51) else (if fixed then 47 else 36)

def guard (fixed : Bool) := if fixed then 60 else 55

def key (c : Config) (bs : Bytes) (n : Nat) :=
  Fields.boundary bs c.keyWidth 4 (keyStart c n)

def value (c : Config) (bs : Bytes) (n : Nat) :=
  Fields.boundary bs c.valueWidth (Fields.valueTable c n) (Fields.valueStart c bs n)

-- The field contracts expose counts, offsets and child numbers read
-- from the actual argument. Neither a logical endpoint nor the tree
-- height is available to the services.
def primitive (c : Config) (s : Store) (fault : Point.Fault) :
    Nat → List Data → Option Data
  | 18, [_, .fields [.word r, .word i, .word o], _] =>
      Point.resolvePage s fault ⟨r, i, o⟩
  | 24, [.fields [.page bs, _]] => some (.page bs)
  | 26, [v] => some v
  | 37, [] | 48, [] => some (Point.widthValue c.keyWidth)
  | 38, [.page bs, _, _] => some (Point.leafArgs c bs (readNat 2 (bs.drop 2)))
  | 40, [_] => some unit
  | 41, [.fields [.page bs, _, _, .word n], .word i] =>
      some (Point.present (.word (key c bs n i)))
  | 42, [.fields [.page bs, _, _, .word n], .word i] =>
      some (Point.present (.word (key c bs n (i + 1))))
  | 43, [.fields [.page bs, _, _, .word n], .word i] =>
      some (Point.present (.word (value c bs n i)))
  | 44, [.fields [.page bs, _, _, .word n], .word i] =>
      some (Point.present (.word (value c bs n (i + 1))))
  | 46, [.fields [_, _, _, n]] => some n
  | 56, [h@(.fields [.page bs, _]), w] =>
      some (.fields [h, .word (readNat 2 (bs.drop 2)), w])
  | 57, [.fields [.fields [.page bs, _], .word n, _], .word i] =>
      some (Point.present (Point.number (readNumber (bs.drop (Fields.childPos n i)))))
  | 70, [.fields [_, .word n, _]] => some (.word (n + 1))
  | _, _ => none

def raw (c : Config) (s : Store) (fault : Point.Fault) : Point.Answers :=
  fun id args out => primitive c s fault id args = some out

def install (p : Program) (i : Nat) (inner other : Point.Answers) : Point.Answers :=
  fun id => if id = i then RunAt p i inner else other id

def localCalls (p : Program) (fixed : Bool) (ask : Point.Answers) :=
  install p 39 ask (install p (guard fixed) closed ask)

-- Each descent consumes a layer. At zero even a single recursive
-- call is impossible. The public caller supplies no height or fuel.
def calls (p : Program) (fixed last : Bool) (ask : Point.Answers) :
    Nat → Point.Answers
  | 0 => localCalls p fixed ask
  | n + 1 => install p (helper fixed last) (calls p fixed last ask n)
      (localCalls p fixed ask)

def Read (p : Program) (fixed last : Bool) (c : Config) (s : Store)
    (fault : Point.Fault) (name tree : Data) :=
  RunAt p (wrapper fixed last)
    (call p (start fixed last) (calls p fixed last (raw c s fault) 128))
    [table name tree]

inductive Reply where
  | pair (k v : Point.Guard)
  | failed (page : Page) (error : Data)

def Reply.result : Reply → Data
  | .pair k v => Point.ok (Point.present (.fields [k.repr, v.repr]))
  | .failed _ e => Point.err e

def pair (c : Config) (r : Point.Snapshot) (n i : Nat) :=
  let k := key c r.image n
  let v := value c r.image n
  Reply.pair (Point.guardAt r (k i) (k (i + 1))) (Point.guardAt r (v i) (v (i + 1)))

-- Follow the selected child in the physical page at each level. A
-- fault stops at the first failing fetch on that path. The cached
-- root itself never needs a fetch.
inductive Descent (last : Bool) (c : Config) (s : Store) (fault : Point.Fault) :
    Point.Snapshot → Reply → Prop
  | leaf {r : Point.Snapshot} {xs} (fields : Fields.LeafFields c r.image xs) :
      Descent last c s fault r (pair c r xs.length (index last xs.length))
  | failed {r : Point.Snapshot} {n p e} (header : Fields.Header r.image 2 n)
      (link : Fields.ChildAt r.image n (index last (n + 1)) p)
      (error : fault p = some e) :
      Descent last c s fault r (.failed p e)
  | child {r q : Point.Snapshot} {n reply} (header : Fields.Header r.image 2 n)
      (link : Fields.ChildAt r.image n (index last (n + 1)) q.page)
      (ok : fault q.page = none) (stored : s q.page = some q.image)
      (next : Descent last c s fault q reply) :
      Descent last c s fault r reply

-- The returned pair holds two references to one reachable snapshot.
-- Delivers also covers later reads through either surviving guard
-- after the other guard or the cached root has been released.
def Correct (fixed right : Bool) (s : Store) (fault : Point.Fault)
    (t : View) : Reply → Prop
  | .pair k v => k.source = v.source ∧ k.source.page ∈ t.pages ∧
      s k.source.page = some k.source.image ∧
      ∃ a b, endpoint right t.rows = some (a, b) ∧
      Point.Delivers fixed k a ∧ Point.Delivers fixed v b ∧
      ∀ others, let held : Point.Backing := ⟨others + 2, k.source.image⟩
        Point.Held k.source held ∧ Point.ValueRead fixed k a held ∧
        Point.ValueRead fixed v b held
  | .failed page e => page ∈ t.below ∧ fault page = some e

def Reads (p : Program) (fixed last : Bool) (c : Config) (s : Store)
    (name : Data) (req : Point.ReadArgs) : Option View → Prop
  | none =>
    let tree := Point.receiver req.hint Point.absent Point.absent
    ∀ fault out, Read p fixed last c s fault name tree out ↔ out = Point.ok Point.absent
  | some t => ∃ image, s t.root = some image ∧
    let r : Point.Snapshot := ⟨t.root, image⟩
    Point.Created req fixed r t.rows.length ∧
    ∀ fault, ∃ reply, Descent last c s fault r reply ∧
      Correct fixed last s fault t reply ∧
      ∀ out, Read p fixed last c s fault name (Point.cached req r t.rows.length)
        out ↔ out = reply.result

-- The same embedded readers and profile agreement used by get apply
-- to the endpoint methods, including the four range accessors.
def Side (last : Bool) :=
  ∀ tb fixed c, Point.Types fixed c →
    ∀ s h root, Update.Valid c s h root → (Update.rows root).length < 2 ^ 64 →
    ∀ name req, Reads (program tb) fixed last c s name req root

def First := Side false
def Last := Side true
def Law := First ∧ Last

end TableRead.Edge
