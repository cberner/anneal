-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import ReaderRunClient
import TagRunProof
import NativeWitness

namespace MVCC.ReaderRun
open TagRun (proved)

theorem law : Law := by
  have links := Links.law.allTxReadMir
  exact ⟨fun e b => proved (c := outer e b) links.link_beginRead (Client.start e b),
    fun e => proved (c := acquire e) links.link_allocateRead (Client.allocated e),
    fun r => proved (c := register r) links.link_registerRead (Client.track r),
    fun e => proved (c := snapshot e) links.link_snapshot (Client.pair e),
    fun p e => proved (c := tree p e) links.link_btree (Client.page p e),
    fun e => proved (c := directory e) links.link_tableTree (Client.table e),
    fun e => proved (c := build e) links.link_transaction (Client.newTransaction e),
    proved (c := guard) links.link_newRead Client.create,
    proved (c := destructor) links.link_guardDrop Client.release,
    proved (c := deallocate) links.link_deallocate Client.freed⟩

end MVCC.ReaderRun
