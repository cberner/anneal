-- Copyright 2026 The Fuchsia Authors
--
-- Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
-- <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
-- license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
-- This file may not be copied, modified, or distributed except according to
-- those terms.

prelude
import EarlyLater
import EarlySaving
import EarlyVolatile

namespace MVCC.EarlyDevice

theorem law : Law := by
  intro n r e possible
  cases e with
  | data => exact data n r
  | hold => exact hold n r
  | oldest => exact oldest n r
  | sweep => exact sweep n r
  | allocated => exact allocated n r
  | system => exact system n r
  | delete => exact delete n r
  | repair =>
    cases r with
    | enabled => exact repair n
    | _ => cases possible
  | checksum => exact checksum n r
  | pending => exact pending n r
  | firstFlush => exact firstFlush n r
  | store => exact store n r
  | secondFlush => exact secondFlush n r
  | finalize => exact finalize n r

end MVCC.EarlyDevice
