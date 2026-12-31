-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EndpointCalls
import GuardRead

namespace TableRead.Edge
open Spec Dispatch

def spans (c : Config) (bs : Bytes) (n i : Nat) :=
  let k := key c bs n
  let v := value c bs n
  Point.present (.fields [.range (k i) (k (i + 1)), .range (v i) (v (i + 1))])

theorem ranges (tb : Bool) (c : Config) (s : Store) (fault : Point.Fault)
    (bs : Bytes) (n i : Nat) :
    RunAt (program tb) 39 (raw c s fault) [Point.leafArgs c bs n, .word i]
      (spans c bs n i) := by
  let a := [Point.leafArgs c bs n, Data.word i]
  let k := key c bs n
  let v := value c bs n
  cases tb <;>
    exact ⟨_, rfl, rfl, rfl,
      [.call 41 a (Point.present (.word (k i))),
       .call 42 a (Point.present (.word (k (i + 1)))),
       .call 43 a (Point.present (.word (v i))),
       .call 44 a (Point.present (.word (v (i + 1))))],
      .tick rfl .call (.tick rfl .jump (.tick rfl .jump
        (.tick rfl .call (.tick rfl .jump (.tick rfl .jump
          (.tick rfl .call (.tick rfl .jump (.tick rfl .jump
            (.tick rfl .call (.tick rfl .jump (.tick rfl .jump
              (.tick rfl .jump (.done rfl rfl))))))))))))),
      .cons rfl (.cons rfl (.cons rfl (.cons rfl .nil)))⟩

theorem wrapPage (tb fixed : Bool) (r : Point.Snapshot) (lo hi : Nat) :
    RunAt (program tb) (guard fixed) closed [r.handle, .range lo hi]
      (Point.guardAt r lo hi).repr := by
  cases tb <;> cases fixed <;>
    exact ⟨_, rfl, rfl, rfl, [], .tick rfl .jump (.done rfl rfl), .nil⟩

def width (fixed : Bool) := if fixed then 48 else 37

def takePair (fixed : Bool) (c : Config) (r : Point.Snapshot) (n i : Nat) :=
  let span := fun (f : Nat → Nat) =>
    Event.call (guard fixed) [r.handle, .range (f i) (f (i + 1))]
      (Point.guardAt r (f i) (f (i + 1))).repr
  [Event.call 39 [Point.leafArgs c r.image n, .word i] (spans c r.image n i),
   .call 26 [r.handle] r.handle,
   span (key c r.image n), span (value c r.image n)]

def enter (fixed : Bool) (c : Config) (r : Point.Snapshot) (n : Nat) :=
  let mem := Event.call 24 [r.handle] (.page r.image)
  let k := Point.widthValue c.keyWidth
  let v := Point.widthValue c.valueWidth
  [mem, mem, .call (width fixed) [] k, .call (width fixed) [] v,
    .call 38 [.page r.image, k, v] (Point.leafArgs c r.image n)]

private theorem first (tb fixed : Bool) (c : Config) (r : Point.Snapshot)
    (tree : Data) (n d : Nat) (depth : ¬128 < d) (kind : r.image.head? = some 1) :
    let args := [tree, r.handle, Data.word d]
    ∃ b, (program tb).bodies[helper fixed false]? = some b ∧
      b.isExternal = false ∧ b.argumentCount = args.length ∧
      Point.Route b Point.straight args
        (enter fixed c r n ++ takePair fixed c r n 0) (pair c r n 0).result := by
  cases r with
  | mk p bs =>
    cases bs with
    | nil => cases kind
    | cons b rest =>
      cases kind
      cases tb <;> cases fixed <;>
        exact ⟨_, rfl, rfl, rfl,
          .tick rfl (.no depth) (.tick rfl .call (
          .tick rfl (.check (Nat.succ_pos _)) (.tick rfl .jump (
          .tick rfl .call (.tick rfl .call (
          .tick rfl .call (.tick rfl .call (
          .tick rfl .call (.tick rfl .jump (
          .tick rfl .call (.tick rfl .call (
          .tick rfl .call (.tick rfl .jump (
          .tick rfl .jump (.done rfl rfl)))))))))))))))⟩

private theorem last (tb fixed : Bool) (c : Config) (r : Point.Snapshot)
    (tree : Data) (n d : Nat) (depth : ¬128 < d) (kind : r.image.head? = some 1)
    (pos : 1 ≤ n) :
    let args := [tree, r.handle, Data.word d]
    ∃ b, (program tb).bodies[helper fixed true]? = some b ∧
      b.isExternal = false ∧ b.argumentCount = args.length ∧
      Point.Route b Point.straight args
        (enter fixed c r n ++ .call 46 [Point.leafArgs c r.image n] (.word n) ::
          takePair fixed c r n (n - 1)) (pair c r n (n - 1)).result := by
  cases r with
  | mk p bs =>
    cases bs with
    | nil => cases kind
    | cons b rest =>
      cases kind
      cases tb <;> cases fixed <;>
        exact ⟨_, rfl, rfl, rfl,
          .tick rfl (.no depth) (.tick rfl .call (
          .tick rfl (.check (Nat.succ_pos _)) (.tick rfl .jump (
          .tick rfl .call (.tick rfl .call (
          .tick rfl .call (.tick rfl .call (
          .tick rfl .call (.tick rfl (.check (Nat.not_lt.mpr pos)) (
          .tick rfl .call (.tick rfl .jump (
          .tick rfl .call (.tick rfl .call (
          .tick rfl .call (.tick rfl .jump (
          .tick rfl .jump (.done rfl rfl)))))))))))))))))⟩

variable {tb fixed right : Bool} {c : Config} {s : Store} {fault : Point.Fault}
  {r : Point.Snapshot} {n : Nat}

private theorem take (m i : Nat) :
    Point.Allowed (calls (program tb) fixed right (raw c s fault) m)
      (takePair fixed c r n i) := by
  have atI := ranges tb c s fault r.image n i
  have make := wrapPage tb fixed r
  cases m <;> cases fixed <;> cases right <;>
    exact .cons atI (.cons rfl (.cons (make _ _) (.cons (make _ _) .nil)))

theorem atLeaf (m : Nat) (tree : Data) (d : Nat) (depth : ¬128 < d)
    (same : c.keyWidth = c.valueWidth) (header : Fields.Header r.image 1 n) :
    Visit tb fixed right c s fault m tree r d (pair c r n (index right n)).result := by
  have count := header.count.read
  cases right with
  | false =>
    obtain ⟨_, slot, body, size, path⟩ := first tb fixed c r tree n d depth header.kind
    refine ⟨_, slot, body, size, _, path, ?_⟩
    have rest := take (tb := tb) (fixed := fixed) (right := false) (c := c)
      (s := s) (fault := fault) (r := r) (n := n) m 0
    cases m <;> cases fixed <;>
      exact .cons rfl (.cons rfl (.cons rfl
        (.cons (congrArg (fun w => some (Point.widthValue w)) same)
          (.cons (congrArg (fun i => some (Point.leafArgs c r.image i)) count) rest))))
  | true =>
    obtain ⟨_, slot, body, size, path⟩ :=
      last tb fixed c r tree n d depth header.kind header.positive
    refine ⟨_, slot, body, size, _, path, ?_⟩
    have rest := take (tb := tb) (fixed := fixed) (right := true) (c := c)
      (s := s) (fault := fault) (r := r) (n := n) m (n - 1)
    cases m <;> cases fixed <;>
      exact .cons rfl (.cons rfl (.cons rfl
        (.cons (congrArg (fun w => some (Point.widthValue w)) same)
          (.cons (congrArg (fun i => some (Point.leafArgs c r.image i)) count)
            (.cons rfl rest)))))

end TableRead.Edge
