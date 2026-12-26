-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EditRouteSpec
import SpaceSpec

namespace SpaceRoute
open Spec Dispatch LeafEdit EditRoute Trusted.MirAst

def answer (ok : Prop) : Data → Prop
  | .word 0 => ¬ok
  | .test q => q ↔ ok
  | _ => False

def host (p : Page) (page : Bytes) :=
  Data.fields [.page page, .word p.order]

def query (p : Page) (page : Bytes) :=
  Event.call 2 [host p page] (.page page)

def number (p : Page) :=
  Data.fields [.word 0, .word 0, .word p.order]

def Cache (p : Page) (page : Bytes) :=
  Trace SpaceMir.body_2 [host p page] [] (.page page) ∧
    Trace SpaceMir.body_5 [host p page]
      [.call 8 [.word 0, .word 0, .word p.order] (number p)] (number p) ∧
    Trace SpaceMir.body_8 [.word 0, .word 0, .word p.order] [] (number p)

def openPage (c : Config) (page : Bytes) :=
  Event.call 3 [.page page, width c.keyWidth, width c.valueWidth] (reader c page)

def used (c : Config) (page : Bytes) :=
  Event.call 6 [reader c page] (.word (total c page))

def guard (p : Page) (c : Config) (page : Bytes) (i : Nat) :=
  let n := count page
  let rows := Event.call 4 [reader c page] (.word n)
  let size := [query p page, used c page, used c page]
  [query p page, openPage c page, rows] ++
    if n < 65535 then
      .call 5 [host p page] (number p) ::
        (if 0 < p.order then rows :: (if i < n then [] else size)
         else size)
    else []

abbrev Check (b : Body) (ok : Prop) :=
  Path b (answer ok) (fun _ _ => False)

def InsertLaw : Prop :=
  ∀ c s p xs page i (k v : Bytes), leaf c s p xs → s p = some page →
    i ≤ xs.length → page.length < 2 ^ 63 → k.length + v.length ≤ 4026531840 →
    Cache p page ∧
    Check SpaceMir.body_0 (sufficientInsert c p i k v page) 0
      (init [host p page, .word i, width c.keyWidth, width c.valueWidth,
        .bytes k, .bytes v])
      (guard p c page i)

def ReplaceLaw : Prop :=
  ∀ c s p xs page i (v : Bytes), leaf c s p xs → s p = some page →
    i < xs.length → page.length < 2 ^ 63 → v.length < 2 ^ 63 →
    let r := range (valueAt c page i) (valueAt c page (i + 1))
    let len := old c page i
    Cache p page ∧
    Check SpaceMir.body_1 (sufficientReplace c i v page) 0
      (init [host p page, .word i, width c.keyWidth, width c.valueWidth, .bytes v])
      [query p page, openPage c page, query p page, used c page,
        .call 7 [reader c page, .word i] (.tagged 1 [r]),
        .call 13 [Dispatch.unit, r] (.word len), used c page] ∧
    Trace SpaceMir.body_13 [Dispatch.unit, r] [] (.word len)

end SpaceRoute
