-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EndpointLeaf

namespace TableRead.Edge
open Spec Dispatch

def descend (req : Point.ReadArgs) (fixed right : Bool) (c : Config)
    (r : Point.Snapshot) (n : Nat) (p : Page) (result : Data) :=
  let a := Point.branchArgs c r.page r.image n
  let w := Point.widthValue c.keyWidth
  let id := Point.number p
  [Event.call 24 [r.handle] (.page r.image), .call (width fixed) [] w,
    .call 56 [r.handle, w] a] ++
  (if right then [.call 70 [a] (.word (n + 1))] else []) ++
  [.call 57 [a, .word (index right (n + 1))] (Point.present id),
    .call 18 [Point.resolver, id, req.hint] result]

def drop (r : Point.Snapshot) := Event.call 40 [r.handle] unit

variable {tb fixed right : Bool} {c : Config} {s : Store} {fault : Point.Fault}
  {r : Point.Snapshot} {n : Nat}

private theorem errorPath (tb fixed right : Bool) (c : Config) (r : Point.Snapshot)
    (req : Point.ReadArgs) (slot header : Data) (n d : Nat) (p : Page) (e : Data)
    (depth : ¬128 < d) (kind : r.image.head? = some 2) :
    let args := [Point.receiver req.hint slot header, r.handle, Data.word d]
    ∃ b, (program tb).bodies[helper fixed right]? = some b ∧
      b.isExternal = false ∧ b.argumentCount = args.length ∧
      Point.Route b Point.straight args
        (descend req fixed right c r n p (Point.err e) ++ [drop r])
        (Point.err e) := by
  have pos := Nat.succ_pos n
  cases r with
  | mk parent bs =>
    cases bs with
    | nil => cases kind
    | cons b rest =>
      cases kind
      cases right
      · cases tb <;> cases fixed <;>
          exact ⟨_, rfl, rfl, rfl,
            .tick rfl (.no depth) (.tick rfl .call (.tick rfl (.check (Nat.succ_pos _)) (
            .tick rfl .jump (.tick rfl .call (.tick rfl .call (
            .tick rfl .call (.tick rfl .jump (.tick rfl .call (
            .tick rfl .jump (.tick rfl .jump (.tick rfl .jump (
            .tick rfl .jump (.tick rfl .jump (.tick rfl .call (
            .done rfl rfl)))))))))))))))⟩
      · cases tb <;> cases fixed <;>
          exact ⟨_, rfl, rfl, rfl,
            .tick rfl (.no depth) (.tick rfl .call (.tick rfl (.check (Nat.succ_pos _)) (
            .tick rfl .jump (.tick rfl .call (.tick rfl .call (
            .tick rfl .call (.tick rfl (.check (Nat.not_lt.mpr pos)) (.tick rfl .call (
            .tick rfl .jump (.tick rfl .call (.tick rfl .jump (
            .tick rfl .jump (.tick rfl .jump (.tick rfl .jump (
            .tick rfl .jump (.tick rfl .call (.done rfl rfl)))))))))))))))))⟩

def childCall (fixed right : Bool) (tree : Data)
    (q : Point.Snapshot) (d : Nat) (out : Data) :=
  Event.call (helper fixed right) [tree, q.handle, .word (d + 1)] out

private theorem childPath (tb fixed right : Bool) (c : Config) (r : Point.Snapshot)
    (req : Point.ReadArgs) (slot header : Data) (n d : Nat) (q : Point.Snapshot)
    (out : Data) (depth : ¬128 < d) (kind : r.image.head? = some 2)
    (add : ¬2 ^ 64 ≤ d + 1) :
    let tree := Point.receiver req.hint slot header
    let args := [tree, r.handle, Data.word d]
    ∃ b, (program tb).bodies[helper fixed right]? = some b ∧
      b.isExternal = false ∧ b.argumentCount = args.length ∧
      Point.Route b Point.straight args
        (descend req fixed right c r n q.page (Point.ok q.handle) ++
          [childCall fixed right tree q d out, drop r]) out := by
  have pos := Nat.succ_pos n
  cases r with
  | mk parent bs =>
    cases bs with
    | nil => cases kind
    | cons b rest =>
      cases kind
      cases right
      · cases tb <;> cases fixed <;>
          exact ⟨_, rfl, rfl, rfl,
            .tick rfl (.no depth) (.tick rfl .call (.tick rfl (.check (Nat.succ_pos _)) (
            .tick rfl .jump (.tick rfl .call (.tick rfl .call (
            .tick rfl .call (.tick rfl .jump (.tick rfl .call (
            .tick rfl .jump (.tick rfl .jump (.tick rfl (.check add) (
            .tick rfl .call (.tick rfl .jump (.tick rfl .jump (
            .tick rfl .jump (.tick rfl .call (.done rfl rfl)))))))))))))))))⟩
      · cases tb <;> cases fixed <;>
          exact ⟨_, rfl, rfl, rfl,
            .tick rfl (.no depth) (.tick rfl .call (.tick rfl (.check (Nat.succ_pos _)) (
            .tick rfl .jump (.tick rfl .call (.tick rfl .call (
            .tick rfl .call (.tick rfl (.check (Nat.not_lt.mpr pos)) (.tick rfl .call (
            .tick rfl .jump (.tick rfl .call (.tick rfl .jump (
            .tick rfl .jump (.tick rfl (.check add) (.tick rfl .call (
            .tick rfl .jump (.tick rfl .jump (.tick rfl .jump (
            .tick rfl .call (.done rfl rfl)))))))))))))))))))⟩

private theorem service {req : Point.ReadArgs} {p : Page} {reply : Data}
    (m : Nat) (header : Fields.Header r.image 2 n)
    (child : Fields.ChildAt r.image n (index right (n + 1)) p)
    (load : Point.resolvePage s fault p = some reply) :
    Point.Allowed (calls (program tb) fixed right (raw c s fault) m)
      (descend req fixed right c r n p reply) := by
  have count := congrArg (fun i => some (Point.branchArgs c r.page r.image i))
    header.count.read
  have read := congrArg (fun id => some (Point.present (Point.number id))) child.read
  cases right
  · cases m <;> cases fixed <;>
      exact .cons rfl (.cons rfl (.cons count (.cons read (.cons load .nil))))
  · cases m <;> cases fixed <;>
      exact .cons rfl (.cons rfl (.cons count (.cons rfl (.cons read
        (.cons load .nil)))))

theorem failAt {p : Page} {e : Data} (req : Point.ReadArgs) (slot hdr : Data)
    (d m : Nat) (depth : ¬128 < d) (header : Fields.Header r.image 2 n)
    (child : Fields.ChildAt r.image n (index right (n + 1)) p)
    (failed : fault p = some e) :
    Visit tb fixed right c s fault m (Point.receiver req.hint slot hdr) r d
      (Point.err e) := by
  obtain ⟨_, pos, body, size, path⟩ :=
    errorPath tb fixed right c r req slot hdr n d p e depth header.kind
  have load : Point.resolvePage s fault p = some (Point.err e) := by
    rw [Point.resolvePage, failed]
  refine ⟨_, pos, body, size, _, path, Point.Allowed.append
    (service m header child load) ?_⟩
  cases fixed <;> cases right <;> cases m <;> exact .cons rfl .nil

theorem recurse {q : Point.Snapshot} {d m : Nat} {out : Data}
    (req : Point.ReadArgs) (slot hdr : Data)
    (room : d < 128) (header : Fields.Header r.image 2 n)
    (child : Fields.ChildAt r.image n (index right (n + 1)) q.page)
    (ok : fault q.page = none) (stored : s q.page = some q.image)
    (next : Visit tb fixed right c s fault m (Point.receiver req.hint slot hdr)
      q (d + 1) out) :
    Visit tb fixed right c s fault (m + 1) (Point.receiver req.hint slot hdr)
      r d out := by
  have add := Nat.not_le_of_gt (Nat.lt_of_le_of_lt room
    (by decide : 128 < 2 ^ 64))
  obtain ⟨_, pos, body, size, path⟩ :=
    childPath tb fixed right c r req slot hdr n d q out
      (Nat.not_lt_of_ge (Nat.le_of_lt room)) header.kind add
  have load : Point.resolvePage s fault q.page = some (Point.ok q.handle) := by
    rw [Point.resolvePage, ok, stored]
    rfl
  refine ⟨_, pos, body, size, _, path, Point.Allowed.append
    (service (m + 1) header child load) ?_⟩
  cases fixed <;> cases right <;> exact .cons next (.cons rfl .nil)

end TableRead.Edge
