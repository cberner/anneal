-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableApiCursorSpec
import TableApiRange
import TableApiPeek

namespace TableApi
open Spec Dispatch Point

variable {f : Bool} {w : Scan.World} {d : Nat} {t : View}
variable {x y : Scan.Focus} {l r u v : List Entry} {past : List Page} {a : Action}

private theorem cursorError (a : Action) (e : Data) : cursorCall a (err e) [] (err e) := by
  obtain ⟨side, peek⟩ := a
  cases side <;> cases peek <;> rfl

private theorem pair (a : Action) (g page) : cursorItem a g page := by
  obtain ⟨side, peek⟩ := a
  cases side <;> cases peek <;> rfl

private def Finishes (f : Bool) (w : Scan.World) (d : Nat) (t : View) (a : Action)
    (start : Position) :=
  ∃ finish r, Position.valid w d t finish ∧ CursorStep f w t a start finish r

private theorem finish {value : Scan.Data} {reply : Scan.Reply}
    (live : Scan.AtGap w.cfg w.store d t y u v)
    (run : Scan.CursorResult w a.method t.root x [] past value y)
    (wrap : ∀ now, PublicReply f w a (.ready x l r past) (.ready y u v now)
      (Scan.ok value) reply) : Finishes f w d t a (.ready x l r past) := by
  cases run with
  | inl ok =>
    obtain ⟨done, call⟩ := ok
    exact ⟨.ready y u v done, reply, live, _, call, wrap done⟩
  | inr denied =>
    obtain ⟨done, q, path, bad, call⟩ := denied
    exact ⟨.failed path (Scan.present (Scan.leafValue x.tip)) done q, .error q, bad,
      _, call, .error (cursorError a)⟩

private theorem done (live : Scan.AtGap w.cfg w.store d t x l r)
    (empty : (match a.side with | .front => r | .back => l) = [])
    (call : Scan.CursorResult w a.method t.root x [] past Scan.absent x) :
    Finishes f w d t a (.ready x l r past) := by
  refine finish (reply := .done) live call (fun _ => .done empty ?_)
  obtain ⟨side, peek⟩ := a
  cases side <;> cases peek <;> rfl

private theorem row {e g} (types : Types f w.cfg) (move : Across a l r e u v)
    (live : Scan.AtGap w.cfg w.store d t y u v) (backed : Scan.Backed w g e)
    (run : Scan.CursorResult w a.method t.root x [] past (Scan.present g.data) y) :
    Finishes f w d t a (.ready x l r past) := by
  obtain ⟨page, stored, key, value⟩ := loans types backed
  exact finish (reply := .item e) live run (fun _ => .row move stored (pair _ _ _) key value)

private theorem latched {path leaf q} (bad : w.allow past q = false) :
    Finishes f w d t a (.failed path leaf past q) := by
  let cur := Scan.cursorValue t.root path leaf true
  let log := Scan.History.failed past q
  have check : Scan.Trace w .check [.shared cur] log log (Scan.err Scan.previous) [] :=
    .done rfl
  have blocked (side : Scan.Side) :
      Scan.Trace w .ensure [.mutable cur, Scan.side side] log log
        (Scan.err Scan.previous) [cur] := .call check rfl (.done rfl)
  refine ⟨.failed path leaf past q, .previousIo, bad, _, ?_, .previous (cursorError _ _)⟩
  obtain ⟨side, peek⟩ := a
  have call := blocked side
  cases side <;> cases peek <;> exact .call call rfl (.done rfl)

private theorem ready (types : Types f w.cfg) (order : KeyOrder w.cfg w.cmp)
    (route : Scan.Routing w.cfg w.cmp w.search) (small : d ≤ 128)
    (live : Scan.AtGap w.cfg w.store d t x l r) (a : Action) (past : List Page) :
    Finishes f w d t a (.ready x l r past) := by
  have width := types.1.trans types.2.symm
  match a with
  | ⟨.front, false⟩ =>
    cases Scan.next order route width small live past with
    | inl stop => exact done live stop.1 stop.2
    | inr hit =>
      obtain ⟨e, rest, y, g, eq, focus, backed, run⟩ := hit
      subst r
      exact row types (.next rfl) focus backed run
  | ⟨.front, true⟩ =>
    cases Scan.peekNext order route width small live past with
    | inl stop => exact done live stop.1 stop.2
    | inr hit =>
      obtain ⟨e, rest, y, g, eq, focus, backed, run⟩ := hit
      subst r
      exact row types (.next rfl) focus backed run
  | ⟨.back, false⟩ =>
    cases Scan.prev order route width small live past with
    | inl stop => exact done live stop.1 stop.2
    | inr hit =>
      obtain ⟨e, rest, y, g, eq, focus, backed, run⟩ := hit
      subst l
      exact row types (.prev rfl) focus backed run
  | ⟨.back, true⟩ =>
    cases Scan.peekPrev order route width small live past with
    | inl stop => exact done live stop.1 stop.2
    | inr hit =>
      obtain ⟨e, rest, y, g, eq, focus, backed, run⟩ := hit
      subst l
      exact row types (.prev rfl) focus backed run

theorem cursorLaw : CursorLaw := by
  intro f c cmp types order a
  constructor
  · obtain ⟨side, peek⟩ := a
    cases side <;> cases peek <;> rfl
  intro s allow d t small start w valid
  cases start with
  | failed => exact latched valid
  | ready =>
    have route := (Scan.family f order (types.1.trans types.2.symm)).2.1
    exact ready types order route small valid a _

end TableApi
