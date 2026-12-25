<!-- Copyright 2026 The Fuchsia Authors

Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
<LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
This file may not be copied, modified, or distributed except according to
those terms. -->

# Comparing two capture tools over the capture tests

This directory is part of a backup commit and not of the series.

A program that the base captures must give the same capture on every commit of
the stack, byte for byte, unless a commit message names the difference and its
reason. The capture integration tests hold more than 2,000 small programs in
all three modes. `dualrun.sh` runs these tests and does every capture with two
tools: the one of the tree under test, whose result the test sees, and the one
to compare with.

## Use

1. Build `anneal-rustc-capture` from the tree to compare with, and copy the
   binary. For the whole stack, that is level 0. For one commit, it is the
   parent.
2. Set up the environment in which the capture tests pass in the tree under
   test. `CARGO_TARGET_DIR` must be a directory that no other worktree uses.
   `ANNEAL_PREBUILT_DIR` must hold the compiled Lean modules of this tree, or
   four tests in `family_capture` fail.
3. Run `dualrun.sh TREE BASE_TOOL WORK_DIR --test-threads=4`. Further arguments
   go to the test executables, for example a filter.

The run takes 10 to 20 minutes on four cores. It prints the number of captures
for each mode and verdict:

| Verdict | Meaning |
| :--- | :--- |
| `same` | Both capture, with identical files. |
| `CHANGED` | Only the base captures, or the files differ. A commit message must name the reason. |
| `new capture` | Only the tree under test captures. |
| `same refusal` | Both refuse, for the same reasons. |
| `other reason` | Both refuse, with another text. |
| `OTHER` | One of the two ends in another way. Look at it. |

`WORK_DIR/log.jsonl` has one line per capture with the reasons, and
`WORK_DIR/log.jsonl.src` the source of every program that is not `same` or
`same refusal`. `WORK_DIR/output.txt` is the output of the tests.

## How it works

The tests start the binary `anneal-rustc-capture-test-bin`, whose path is
compiled into them. The script puts `dualcap.py` in its place and starts the
test executables directly, since cargo would build the binary again. At the end,
it puts the binary back.

`dualcap.py` runs the tool to compare with first, with exactly the same
arguments, and then puts the output path back into its former state.

Two tests fail under it and pass without it:
`typed_non_utf8_program_name_is_rejected_before_the_ice_hook` and
`non_utf8_program_names_fail_without_panicking_or_callback_evidence`. They
start the tool with a program name that is not UTF-8, which a script does not
receive.
