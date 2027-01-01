-- Copyright 2027 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import TableCodeSpec

namespace TableApi

inductive Decision where
  | present | missing | tree | found | absent | live | single | leaf
  | other | atSlot | atEnd | agree | fits | small

inductive MultiAction where
  | lookup | inline | publish | addMember | cutMember | erase
  | appendNew | appendOld | promote | freeRoot | queue
  | put | cut | disarm | read | openGroup | retire | empty
  | leafValues | treeValues | own | scan | bounds | full | len
  | inc | dec | subtractGroup

inductive MultiAnswer where
  | yes | no | found | count | zero | forward | empty | group
  | owned | range | inline | tree
  | number (n : Nat)

-- The first successor of choose is the zero arm. An attempt propagates
-- the residual on failure. Each consumes the iterator one slot at a time.
inductive Flow where
  | emit (a : MultiAction) (next : Flow)
  | choose (test : Decision) (zero one : Flow)
  | attempt (success : Flow)
  | each (body done : Flow)
  | again
  | out (result : MultiAnswer)
  | abort

structure Controller where
  definition : String
  name : String
  calls : List String
  code : Flow

end TableApi
