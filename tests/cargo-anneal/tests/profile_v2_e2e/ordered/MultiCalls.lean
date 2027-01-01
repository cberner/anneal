-- Copyright 2027 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import MultiRemoveSpec
import Init.RCases

namespace Ordered.Multimap.Code
open MultiFlow MultiMir
-- The longest success path crosses more than 200 local bindings. Allow
-- kernel reduction to follow the origin chain to the table argument.
set_option maxRecDepth 2048

theorem counts : Counts :=
  ⟨rfl, rfl, rfl⟩

theorem ranges : Ranges :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem gets : Gets :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

theorem insertWrapper : Wrapper insert insertInner :=
  rfl

theorem removeWrapper : Wrapper remove removeInner :=
  rfl

theorem firstInline : FirstInline :=
  rfl

theorem firstTree : FirstTree :=
  rfl

theorem treeHit : TreeInsert true :=
  rfl

theorem treeMiss : TreeInsert false :=
  rfl

theorem duplicate : Duplicate :=
  rfl

theorem promotion : Promotion :=
  ⟨rfl, rfl⟩

theorem build : Build :=
  ⟨rfl, fun b => by cases b <;> exact ⟨rfl, rfl⟩, fun b => by cases b <;> rfl⟩

theorem missingKey : MissingKey :=
  rfl

theorem missingInline : MissingInline :=
  rfl

theorem lastInline : LastInline :=
  rfl

theorem missingTree : MissingTree :=
  rfl

theorem lastTree : LastTree :=
  rfl

theorem collapse : Collapse :=
  rfl

theorem largeLeaf : LargeLeaf :=
  rfl

theorem branch : Branch :=
  rfl

theorem rebuild : Rebuild :=
  ⟨rfl, fun b => by cases b <;> exact ⟨rfl, rfl⟩, rfl⟩

theorem takeMissing : TakeMissing :=
  rfl

theorem takeInline : TakeInline :=
  ⟨rfl, rfl⟩

theorem takeTree : TakeTree :=
  ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩

end Ordered.Multimap.Code
