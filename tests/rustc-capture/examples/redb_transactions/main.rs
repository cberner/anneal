// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Reproduce the transaction proof on unmodified redb by Christopher Berner
//! and the redb contributors.
//! <https://github.com/cberner/redb/tree/9203dbccaaf0021baab2898820f32888c4120197>
//! is the original standalone pin. To reproduce both proofs set REDB_ROOT
//! to the ordered-map checkout instead.
//! <https://github.com/cberner/redb/tree/c64caaa41b960e0daa5bb3e06e91f88387c39dda>
//! Use Anneal's pinned Lean, nightly-2026-05-31 with rustc-dev and the
//! matching cargo-anneal and anneal-rustc-capture on PATH. From Anneal,
//! set REDB_ROOT to that checkout and run the following in Bash.
//! The crate is built for x86_64-unknown-linux-gnu, edition 2024,
//! with no Cargo features (no_std), panic=abort and overflow checks.
//!
//! ```text
//! set -eu
//! out=$(mktemp -d)
//! sysroot=$(rustc --print sysroot)
//! export LD_LIBRARY_PATH="$sysroot/lib:${LD_LIBRARY_PATH:-}"
//! export LIBRARY_PATH="$sysroot/lib:${LIBRARY_PATH:-}"
//! cargo --config ci/test-profile.toml run --locked --offline \
//!   -p anneal-rustc-capture-tests --example redb_transactions -- \
//!   "$REDB_ROOT" "$out/unit" "$sysroot"
//! ci/anneal-lean-run --memory-max-mb 7000 --timeout 5400 -- \
//!   cargo anneal verify \
//!   --capture "$(command -v anneal-rustc-capture)" --sysroot "$sysroot" \
//!   --lean "$(command -v lean)" --lean-memory-mb 5000 \
//!   --child-timeout-secs 1800 --request "$out/unit/request.json" \
//!   --artifacts "$out/art" --receipt-out "$out/receipt.json"
//! cargo anneal inspect "$out/receipt.json" --verify-artifacts "$out/art" \
//!   --require-exact-artifacts --allow-anneal-unstable=capture_alpha \
//!   --allow-anneal-unstable=mir_ast --allow-anneal-unstable=mir_semantics
//! ANNEAL_TEST_REDB="$REDB_ROOT" cargo --config ci/test-profile.toml test \
//!   --locked --offline -p anneal-rustc-capture-tests \
//!   --example redb_transactions rejects_stale_projection -- --ignored
//! ```
//!
//! For the joint replay use the ordered-map revision above in *both*
//! passes, with the same binaries. Continue in the same shell. The two
//! ignored tests verify the M3 pair, retain their checked contracts and
//! export the inputs of Ordered.verify. The next request imports the
//! actual specification and proof modules. It repeats capture, kernel
//! replay and the independent checker on the composite theorem. The
//! joint proof export takes about 558 MiB. The example sets a 576 MiB
//! export limit and allows 9 GiB of RAM for Lean and the verifier.
//!
//! ```text
//! export ANNEAL_TEST_REDB="$REDB_ROOT" ANNEAL_SYSROOT="$sysroot"
//! export ANNEAL_CAPTURE="$(command -v anneal-rustc-capture)"
//! export ANNEAL_LEAN="$(command -v lean)"
//! export ANNEAL_TEST_REDB_RECEIPTS="$out/pair"
//! export ANNEAL_TEST_REDB_ORDERED_INPUTS="$out/ordered"
//! mkdir "$out/pair"
//! ci/anneal-lean-run --memory-max-mb 8000 --timeout 9600 -- \
//!   cargo --config ci/test-profile.toml test --locked --offline \
//!   -p cargo-anneal-tests --no-default-features --test profile_v2_e2e -- \
//!   --ignored verifies_pinned_redb_mutator verifies_pinned_redb_update \
//!   --test-threads=1 --nocapture
//! cargo --config ci/test-profile.toml run --locked --offline \
//!   -p anneal-rustc-capture-tests --example redb_transactions -- \
//!   --join "$out/art" "$out/pair" "$out/ordered" "$out/combined"
//! ci/anneal-lean-run --memory-max-mb 9216 --timeout 10800 -- \
//!   cargo anneal verify --capture "$ANNEAL_CAPTURE" --sysroot "$sysroot" \
//!   --lean "$ANNEAL_LEAN" --lean-memory-mb 6600 --child-timeout-secs 3600 \
//!   --request "$out/combined/request.json" --artifacts "$out/joint" \
//!   --receipt-out "$out/joint.json" --max-inspector-output-bytes 268435456 \
//!   --max-proof-export-bytes 603979776 --export-lean-lib
//! cargo anneal inspect "$out/joint.json" --verify-artifacts "$out/joint" \
//!   --require-exact-artifacts --allow-anneal-unstable=capture_alpha \
//!   --allow-anneal-unstable=mir_ast --allow-anneal-unstable=mir_semantics \
//!   --allow-anneal-unstable=refinement
//! cargo --config ci/test-profile.toml run --locked --offline \
//!   -p anneal-rustc-capture-tests --example redb_transactions -- \
//!   --check-join "$out/art" "$out/pair" "$out/ordered" "$out/joint"
//! export ANNEAL_TEST_REDB_JOINT_LIB="$out/joint/lean-lib"
//! name=redb::ordered::replays_joint_redb_transaction_edit
//! client=(cargo --config ci/test-profile.toml test --locked --offline
//!   -p cargo-anneal-tests --no-default-features --test profile_v2_e2e
//!   -- --ignored --exact "$name")
//! "${client[@]}" --list > "$out/joint-tests"
//! grep -Fx "$name: test" "$out/joint-tests"
//! ci/anneal-lean-run --memory-max-mb 8000 --timeout 2400 -- \
//!   "${client[@]}" --test-threads=1 --nocapture
//! ```
//!
//! Proof.verify proves Spec.specs for a selected unit of three transaction
//! ID operations. The auxiliary proof.mir_observations in the retained
//! request bind each MirEvidence module to the same compiler session.
//! The host checks the digest of every declared Rust source, including
//! inactive files. Capture checks each body against Runtime(PostCleanup).
//! NativeWitness proves Links.Law for every controller in methods.rs and
//! both promotions. A missing or ambiguous mapping fails verification.
//!
//! NativeRun.lean follows the typed operands, retags, storage lifetimes,
//! call instantiations and edges. NativeProof.lean shows how to project
//! a normal execution onto Controller.lean, including the residual locals
//! at each loop cut. ControllerPath.lean starts with a concrete machine
//! and an admitted sequence of typed blocks. The machine supplies
//! single-instruction effects and scalar values. The proof derives the
//! branch list and full sequence of frame effects through return, with
//! no bound on loop turns. Models relates local values to their origins.
//! Frame requires each primitive to respect its service contract,
//! including stuttering on hidden steps. Assume Rust safety,
//! non-panicking assertions, valid discriminants, faithful dynamic dispatch
//! and no reentry. Type fingerprints erase regions. They confer no type
//! equality or access rights. Only the selected bodies have a UB proof.
//! Slots.lean separately interprets native MIR for the header selectors.
//!
//! ReaderOpen.lean decodes begin_read in one local ExclusiveWriter
//! database. ReaderCalls checks direct edges, critical sections and the
//! id and root returned together. ReaderCounts interprets changes to
//! live_read_transactions, including compensation and guard destruction.
//! Assume Arc implements strong ownership, Mutex serializes its state
//! and BTreeMap operations have their usual extensional effects.
//! ReaderOwners counts guard clones by their instantiated FnDef. Readers
//! models dependency on a particular guard, independently of its id.
//! Rust lifetimes protect borrowed views. TableHandles.lean includes untyped
//! tables and multimap owners. Untyped opens can consume another read
//! handle, including on lookup failure. ReadClient.lean uses the typed
//! map interface and checks that each yielded key and value can outlive
//! the transaction, table and iterator independently.
//!
//! Writers.lean separates the open or staged table from the directory.
//! StageCode.lean and FlushCode.lean follow close, reopen and finalization.
//! WriterClient.lean uses the M3 update relation for a fixed table. An
//! abandoned writer guard can leave the slot busy even after rollback.
//! Cancellation.lean follows the same I/O latch through Drop and abort,
//! checking which paths return pages and which leave repair required.
//! Persistent savepoint changes prevent a durability downgrade. A
//! refused setter does not consume the writer.
//!
//! Outcome.lean combines the durability setter, dispatch, memory protocol,
//! outer result and invalidation latch. Publication.lean interprets the
//! header stores under lock. The standalone theorem uses representative
//! paths to local error exits. The joint theorem below covers all
//! call-policy and service-error pairs. Loop bodies and their exhaustion
//! edges are checked separately. Quick repair forces the first flush
//! on paths reaching the second write. Assume successful iterator and
//! service calls follow their specified control flow without panicking.
//! Errors from the durable-id lookup or registration after a barrier
//! are conservative service cases. The local lock implementations here
//! need never produce them. Storage errors can make the disk outcome
//! uncertain. The model excludes recovery, reopening, deferred database
//! close and cross-process access.
//!
//! WriterNative.lean compares these caller outcomes with the releases of
//! the state mutex in WriterMemory, and opens readers on both sides.
//! WriterCalls checks the instantiated callees and closure origins.
//! WriterPins checks actual counts before and after pending registration
//! and clearing. WriterClose and WriterAbort follow savepoint cleanup
//! through the destructor, including failed commits and partial rollback.
//! These observations concern in-process visibility. External effects
//! include file operations, collection primitives and the actual reply
//! to each fallible call. Assume no arithmetic overflow on normal paths.
//!
//! Pages.lean and Ownership.lean track the global set of live extents
//! and the current writer's private subset. Reuse the M1 permission and
//! disjointness predicates via routing(). Shards.lean interprets the
//! private hash sets and sticky filter, including collisions. PageTracking
//! checks the separate data tracker and its reset and close results.
//! MemoryOps derives permissions and conditional retirement from these
//! structures. Assume coherent cache reads, whole-extent I/O and normalized
//! page identities. A buffer can outlive a page.
//!
//! Gates.lean follows the ownership branches. Path.lean and Moves.lean
//! derive the permissions used by the M1/M3 edits. Directory.lean covers
//! callbacks that can move the reserved path. Subtrees.lean checks target
//! selection inside multimap relocation. Packing.lean follows allocation,
//! copies, rewrites and conditional retirement in multimap promotion and
//! compaction. PackSites.lean checks nested checksums, ordinary builders,
//! subtree collapse and deferred release on drop. These laws assume that
//! consumed actions follow the checked call protocol. Iterator,
//! builder, guard and callback contracts supply the stated arguments,
//! frames and exclusive borrowing until release. M3 supplies legal trees,
//! traversal, sizes, update bytes and a link relation covering all edges
//! the directory and typed tables can follow. Assertions and storage
//! failures confer no successful continuation past the failed check.
//!
//! Horizons.lean, Pins.lean and Reclaim.lean model the reader, savepoint
//! and durable-ancestor pins, both freed tables, and the pending queues.
//! LivePins counts references and Cutoff computes the sorted-key queries
//! and savepoint horizon. QueueIndex decodes the input rows. RestoreRows
//! combines paginated data allocations with the pending allocation map.
//! Assume ordered collection iteration, checked arithmetic (including
//! counts, pagination and savepoint IDs), and M3 services for the tree
//! frames, allocation and retirement indexes, and page lineage.
//! Callbacks.lean follows process_unpersisted_data_freed instantiated
//! at process_freed_pages_nondurable, including the nested retain
//! closure and the volatile page release. NativeSweep computes processed
//! ids and the callback prefix. ServiceOps checks individual claims,
//! adoption, frees and edits against the same allocator state.
//!
//! Handoff.lean splits stored records from the immediate system drain,
//! including allocator snapshot retries. DeferredQueue.lean follows both
//! filters for unpersisted pages. Only successful registration allows the
//! deferred writer to drain the resulting vector. Its work flag is the
//! disjunction of the actual data and system storage replies.
//!
//! BitmapOps follows the u64 search and word updates. BitmapPool derives
//! Buddy grants from the unset leaf bits, even with inaccurate hints.
//! The file supplies the initial region geometry and free bit layout.
//! Growth has to extend beyond the old extents. Withdrawal requires a
//! free extent. Buddy.lean proves the interval and freshness laws for
//! free, split, coalesce and reissue, including different page orders.
//! RollbackOps accounts for each free position across buddy merges.
//! On rollback_growth a failed storage resize leaves the allocator
//! as it was after the drain.
//! On success the layout service supplies the saved bounds. Discard
//! drops the higher region bitmaps. Reserve follows the splits in the
//! last retained region. These operations determine exactly which
//! positions are still free.
//! Work.lean combines the allocator with the writer ledger, including
//! reset, rollback and adoption of volatile epilogue pages only after
//! rollback is impossible. AllocatorView.lean relates returned extents to
//! the bitmap after splits, coalescing or region withdrawal. The empty
//! abstract filter can represent a drained allocator with stale hits,
//! including between two publications in one commit. ReclaimClient.lean
//! checks concrete cutoffs, duplicate guards, savepoint drops, allocator
//! views and reuse at a different page order.
//!
//! HistoryProof.lean inducts over finite, single-threaded histories on one
//! ExclusiveWriter database, with no reentry, crash or external writer.
//! Reads, edits, drops and savepoint operations may interleave. A compound
//! call can have several adjacent events. For example, ByValue.law joins
//! an untyped lookup to the drop of its argument on all return paths.
//! A table remains tied to its registration after the transaction drops.
//! Failed registration, partial cleanup and late commit errors have
//! separate transitions. Bulk mutations supply an ordered sequence of
//! per-key updates and the final tree. A flush for another table may move
//! the directory while preserving this table's binding, including absence.
//! A borrowed writer point lookup or range traversal is one observation
//! against the live private binding. It takes no reader slot. The borrow
//! rules must prevent changes to that table until the traversal ends.
//! Even a read-only use of the writer table requires a successful open.
//! DraftCode.lean checks the store to the dirty flag and the savepoint
//! rejection under the same lock. The flag survives table close.
//!
//! Delayed.lean places the in-place removal at AccessGuard::drop. While
//! the guard holds the old bytes, readers can acquire and use snapshots.
//! Sibling operations must respect the borrow and preserve the selected
//! table. The deletion law requires a returned guard to be dropped.
//!
//! Boundary.lean connects the state at each cut to MIR effects and page
//! permissions. An invalidated allocator blocks new writers, so no later
//! sweep can rely on a failed pin. No progress or crash durability claim
//! is made. A single observation uses the supplied iterator position.
//! Use Lifetime.lean's Walk for a sequence of range results, including
//! both ends across clones. Gap.lean's Tour tracks a cursor's position,
//! peeks and direction reversals.
//!
//! Exit.lean is a safety relation, including internal commits with
//! post-commit processing disabled. Driver.lean takes ordinary writers'
//! service inputs and derives outcomes. M3 supplies ordered rows and
//! in-memory vectors matching the journal after any restore, including
//! empty system keys and the pagination of data when persisted.
//! NativeDispatch.lean derives the SweepTrace and publication outcomes
//! from the service inputs. QueueJournal checks both vectors against
//! the allocator's actual deferred pages. DirectDrain checks the calls
//! permitted after publication. PhysicalDriver derives Driver.Run from
//! these operations, without assuming the allocator decisions, grants,
//! extracted pages, processed ids or history. The service boundary still
//! requires actual tree calls, primitive frames and their order. HeldGuard
//! uses this driver across a delayed deletion. PhysicalSequence starts
//! with an empty file, tests the final pin and reissues the old page.
//! PreSweep.lean specifies the processed ids and eligible releases,
//! including failed claims and pagination gaps. A preparation error
//! before the sweep cannot free an old retirement. During a scan only
//! an ordered prefix of whole row callbacks may have completed. After
//! the sweep both lists must have been processed. A subsequent error
//! leaves the tracker removals in place. The epilogue marks ids only
//! after successful registration. Failed registration adds no work hint.
//! Partial private edits can precede abort, forced rollback or Drop.
//! After a successful durable memory commit, Extraction.lean uses the new
//! DATA_FREED_TABLE and settled pins. The proof derives when a second
//! publication is required and the visible header on success and error.
//! SweepClient.lean checks how releasing a pin before or after the first
//! scan changes that decision. A successful start requires healthy storage,
//! including after a rollback error. No assumption of progress is needed.
//!
//! Apply HistoryClient.lean for one fixed typed table. Other typed
//! tables still have distinct handles and guard transfers. Project
//! their values separately. In the standalone proof the M3 interface
//! remains a premise. QueryClient.lean proves the map, frame and traversal
//! laws with Anneal.Redb. Captures from a different source revision cannot
//! discharge the implementation obligations. Exercise.lean
//! checks an overlapping history on real decoded leaf bytes, including
//! rollback, publication, release and page reuse.
//! Epilogue.lean follows a second publication into both the durable and
//! deferred writer paths, including savepoints and allocator adoption.
//! Compound.lean exercises table deletion, independent directory updates,
//! delayed removal and a refused downgrade followed by a successful commit.
//!
//! In ordered/JointVerify.lean, MVCC.Joint.verify applies Ordered.verify
//! to the captured program. PublicMap and OrderedTrees connect normal
//! byte-slice tables to its codecs and directory format (#141). QueryCalls
//! instantiates the point and two-ended traversal results (#169, #170).
//! TypedBounds derives the slice limits from each stored column and
//! uses M3's typed range law for every pair of endpoint tags. It gives
//! both stores the same ordered list, even with mixed-end iteration.
//! For Range and RangeFull, follow the captured constructor through
//! encode_bounds to the cursor. Both sequential and Tree Borrows
//! capture profiles give the public call's exact guard sequence.
//! TransactionRead starts a fresh cursor after dropping the parent.
//! Check a back step followed by a front step on a singleton, and
//! repeat with the row's key as an exclusive upper bound.
//! RangeLog tracks the position of each live iterator through calls,
//! clones and releases. TableEvents and MoveTable use the same page
//! store for M3 edits (#171) and relocation (#172). PublicDriver derives
//! History. PublicSnapshot compares continuations after one acquisition
//! and distinguishes an absent table from a present empty one. The
//! examples exercise late errors, surviving table and range handles,
//! independent key and value owners and the last physical reader.
//!
//! LiveDriver checks typed call records throughout a history. Use
//! ReturningCall to derive these records from returning machines for
//! acquisition, release, abort and commit. MachineHistory checks that the
//! records match the machines and the same cursor ledger at every step.
//! MachineSnapshot compares two arbitrary continuations of the same
//! acquisition, starting from an empty file. MachineSupply constructs
//! sample machines for a record history with representable lock counts
//! and no resize reply on a latched error.
//! Each memory view must respect individual MIR instructions, edge
//! operands and primitive replies. The service identifies nested calls
//! and supplies the iterator, storage and callback inputs. Ordinary
//! operations still use PublicDriver, including the table and page
//! services. LiveExample retains a table through commit and an iterator
//! through abort.
//! SweepLink follows the two sweep callers through both tables. It
//! checks each processed id against the actual vector or singleton
//! sent to the tracker. HorizonImage follows the distinct lookups for
//! live pins, pending ancestors and work. ProcessImage binds the
//! deferred data range, copies and replacements to the same worker.
//! ClaimImage relates each predicate to the index from the preceding
//! call. RecycleRun separates cache invalidation of the original page
//! from the hint for a coalesced block. SweepImage supplies the driver
//! scan, including a deferred error after data processing but before
//! marking. It requires a loaded queue, matching allocation index and
//! the table service's cutoff for partial scans. The service still
//! supplies durable and system table replies and their callback order.
//! SweepHandoff derives the pending index agreement from directory
//! close. A completed sweep supplies the record for that commit. Both
//! workers use the same table bytes, tracker calls and allocator pages.
//! SweepStop distinguishes an omitted sweep from a failed prefix
//! and a complete traversal before a later error. A partial scan
//! uses the returned prefix, capped at the supplied row count.
//! BatchHistory starts at close with a populated retirement vector.
//! A reader spans a deferred commit and a durable commit. Materialize
//! assigns the previously unnumbered data pages their pagination keys
//! from the surviving vectors. This internal journal step is invisible
//! to the user map. The fixture checks both encoded rows for 401 pages,
//! including the stale key rejection and the still-live last page.
//! Use the named fields of Joint.Results to apply each theorem.
//! FiniteTable starts with a query, machine and ordered page deliveries.
//! The checked caller derives the schedule, return, guard value and
//! exact position of the last publication. TableCaller retains M3's
//! decoded guard, byte range and destructor route for a pending erase.
//! TablePayment applies the page log and any final guard edit.
//! PageEvents checks the allocation, writable-page and retirement calls
//! behind each delivered edit. PageCalls connects those records to the
//! sharded set, optional tracker, bitmap and ownership decisions.
//! ShardIndex computes the filter word, mask and lock index. ShardDevice
//! follows the atomic bit test through the locked set operation, including
//! a stale hit. OwnershipImage connects these calls to the grant and
//! ledger. It feeds remove's return into free_if_uncommitted and that
//! return into conditional_free. WriteGate checks the address and length
//! of an existing page and follows the order or storage error back to
//! the caller. The atomic, mutex, set and cache services supply their
//! primitive replies. The caller supplies a consistent layout and
//! identifies which helper invocations belong to each call.
//! PageRequests recovers the ordered requests from the public call.
//! PageRoutes uses each operation and its source to distinguish fresh
//! grants from in-place edits and retirements across that same log,
//! including the pending value guard's final mutation.
//! The last ignored test applies these laws after replay. It starts
//! empty, creates and publishes a directory entry, retains a table,
//! inserts a row and rolls back. Both byte-slice insertions run the
//! public M3 caller. FirstGrant uses the builder's 89-byte directory
//! and 21-byte row requests to derive the separate 128-byte and
//! 64-byte deliveries. The writer sees the pending value. The reader
//! keeps the empty table across the edit and rollback. TransactionTimeline
//! exercises MachineSnapshot on the same edits. It checks the returning
//! machines both before and after abort. A second history fills the
//! table before publication. Check the directory edit on the issued
//! page, including a 128-byte write at offset 256 with the fresh flag
//! clear. A storage error cannot explain that same return. Check the
//! guard and all nondurable barrier and registration outcomes. A
//! retained table opened after success returns the new value and
//! both scan orders.
//! Repeat the same edits and open a reader after any failure before
//! installation, an interrupted post-commit scan or success. Only the
//! pre-installation errors leave both readers on the initial snapshot.
//! Delivering the same bytes to another page fails. The small pages
//! exercise the worker protocol. They need no file of that page size.
//!
//! Check the assumptions array in joint.json and the ordered contract
//! report in pair/. This is a conditional functional result. The M3
//! calling convention, service implementations, physical counter
//! observations and callback frames remain inputs. CheckedExit derives
//! the return-slot and counter laws for a successful edit. PageHistory
//! retains the actual log prefix, including repeated writes.
//! ReaderLive and ReleaseLive interpret acquisition and guard release.
//! TypedPath relates each admitted run to a complete call record.
//! MirEval computes a returning run of a deterministic primitive
//! service. ReplayDevice checks the local frame on each instruction
//! and proves uniqueness on the underlying machine. DeviceImage
//! transfers an arbitrary admitted return through the memory view.
//! TagImage derives the exact branch choices and result for the call.
//! OpenImage follows the nested snapshot, registration and guard
//! constructor through the same read. A returning increment proves
//! there is room in the tracker. ReaderExample checks a compensating
//! drop with and without another reader. ImageExample keeps a reader
//! across a disk error, a late sweep error and success. SlotChoice,
//! LockRun and DecrementRun apply these checks to the slot and
//! reference counts. TagRun propagates Result and Option tags through
//! typed blocks and checks drops and field stores. ReadService relates
//! the outer read, snapshot, registration and constructor records to
//! their service replies. LiveDriver exposes whether a record returns
//! with checked u64 arithmetic, including construction failures. The
//! active lock and the map entry have distinct zero tests under
//! persistent pins. SaveBatch separates a savepoint's active guard
//! from a database-owned count. SaveCounter follows the increment,
//! conversion, last active unlock and eventual persistent decrement.
//! SaveName, SaveGuard and SaveOwner connect the two identifiers,
//! the reference taken from the guard and the exact destructor calls
//! to each history prefix. Count every allocated pair starting at zero,
//! including an ephemeral savepoint dropped on a later error. On this
//! fresh database the public id is the local id plus one. Persistent
//! creation also needs room for the next public id stored in
//! NEXT_SAVEPOINT_TABLE. The system-table service supplies that write.
//! This counter relation excludes reload and external allocation.
//! TransactionPins stages deletion with the last reader still present.
//! Dropping that reader unlocks the id without removing the persistent
//! entry. Because the writer both created and deleted the savepoint,
//! either settlement then removes the final reference.
//! DeferredLive, DurableLive, EarlyLive and CancelLive follow the writer
//! calls to their returns. SubmitRun derives dispatch, disarming and
//! invalidation from the caller fields and service results. PinLive
//! relates the registration call to the physical map after the sweep.
//! An injected add-reference error preserves the physical count. With
//! an existing active reference the nested lock call cannot yield that
//! error. SnapshotExample checks this distinction before the last drop.
//! BarrierRun checks the deferred header effects against the cache
//! response through the unlock or early I/O return. PublishRun follows
//! the durable clone and shared header separately. The service returns
//! a shrink flag. The typed machine uses it to decide whether to call
//! resize. Failure there preserves both slots, the primary selector
//! and the read-from-secondary flag. The layout is outside this
//! projection. The allocator service accounts for free space already
//! trimmed by try_shrink, even on a later error.
//! DeviceCall transfers checked primitive effects and the returned
//! value to every matching invocation. GrantSize derives the least
//! order for the requested byte count. CeilRun checks the operand of
//! trailing_zeros and the u8 conversion on each ceil_log2 path.
//! SpanRun checks page_size_bytes and address_range, including the
//! actual arithmetic bounds. AllocRun computes the search and growth
//! arguments, write span and returned buffer. AllocEntry follows that
//! same reply through both tracker insertions. PageWord constructs
//! the number from the size and selected position. GrantImage joins
//! the search, tracker and caller records, proving that the storage
//! span is disjoint from every live extent in the supplied layout.
//! GrowRun follows all four size calculations in grow, including
//! the check of the new length. It follows resize and sync_file
//! through each error or both installations. GrowDispatch joins
//! this result to the failed and successful searches using the
//! request order, second bitmap, hint plan and region width.
//! LayoutStack checks the nested calculate, len and region calls
//! using the constructor's returned fields. It checks a full
//! region stride even on a file with a single partial region. Both
//! the region and page index have 20 bits. ClaimGrid accounts for
//! each free position before and after selection, including losing
//! candidates. The returned span fits inside the new length.
//! This result takes the old layout and bitmap, individual
//! free_inner effects, tracker state and primitive storage replies.
//! TransactionGrowth applies GrowDispatch to the byte-slice insertion.
//! The failed search for 21 bytes triggers a resize from 192 bytes to
//! 320. The retry reserves page one for the actual leaf and leaves
//! page two free. Check both tracker updates, the returned writable
//! span and the installed table. A second example exercises growth
//! by a full region and the searches on either side of it.
//! AllocFailure propagates a storage error through the same typed
//! allocation calls. A failed growth skips the second search. A
//! failed write follows the reservation. Neither path inserts the
//! page in either tracker. AllocStop distinguishes a failed resize
//! from a failed sync. These results leave the storage payload,
//! physical file effects and later rollback to their services.
//! FreeOrder searches successive order bitmaps. FreeTail counts the
//! free suffix of the current last region. TrimPolicy applies one
//! iteration to that count. It proves that the resulting layout keeps
//! every live page, including when an entire region disappears.
//! FileSpace follows the reservations from record_alloc_inner while
//! shrinking a region. A removed region is represented by withdrawing
//! all of its free blocks. TrimWithdraw proves the exact effect on
//! positions even when the new end bisects a free block. TrimRecord
//! checks both call sites in resize and the direction of each split
//! against the captured worker. TrimBatch proves that these stacks,
//! in the supplied address order, yield the same final bitmap.
//! TrimRun derives the branch decisions and return from the mode and
//! each supplied layout and bitmap update. TrimTurns checks the resulting
//! call order against try_shrink, including every forced iteration.
//! TrimLive uses that reply in DurableLive. TrimExample checks the
//! retained reader and the one remaining page before and after a
//! storage resize error. The region service still supplies the initial
//! layout, reservations and relative order of nested callbacks.
//! PublishSite identifies each of the nine failure sites from the
//! returned error's origin. DurableLive proves that the same record
//! cannot justify another site, even with a different shrink policy.
//! Treat failure of try_shrink itself as an injected service error.
//! The pinned local loop returns Ok on its normal exits.
//! BitRun checks that each bitmap allocation sets and returns the index
//! found in this order's bitmap, or does neither on a miss. These
//! concrete machines interpret selected fields and service responses.
//! The erased Rust details above remain outside that interpretation.
//! ReleaseScan checks the order of callbacks even on extraction failure.
//! CancelRun follows the completed flag through Drop. UndoRun checks
//! the order of I/O tests, page drain and resize against both supplied
//! layout lengths. RollFrames follows the rollback loop across replay
//! chunks. CancelImage and UndoImage derive these records for the same
//! returning typed calls, including an implicit drop that skips rollback.
//! UndoLayout joins the two compared lengths and the second read of the
//! saved length to those calls. SavedSpace checks the resulting region
//! discard and last-region reservations against the original bounds.
//! SavedAbort derives the driver event with the retained free prefix.
//! The layout service supplies both layouts and the geometry of the
//! remaining live pages. AbortExample starts a reader, grows the file
//! from 256 to 448 bytes, takes a two-page block, then aborts. It
//! distinguishes a latched error from a failed and a successful resize.
//! DeferredTurns and DurableTurns follow the commit workers across
//! arbitrary batches of pending records and pages through publication,
//! late errors and cleanup. DeferredDevice and DurableDevice derive
//! these paths by induction on the actual iterator replies. Check the
//! page passed to push or free and both arguments of the durable store.
//! A failed barrier or registration leaves the deferred pages undrained.
//! Only an error after durable publication can follow its system drain.
//! BarrierImage and PublishImage identify the lock release and storage
//! result for the same returning machine. The pin call uses the same
//! work flag and result as the deferred worker. PostDevice follows
//! the epilogue across the mutation of the captured flag. AfterRelease
//! checks the store and page argument for each callback. PostImage
//! joins both segments with the same prefix of releases, second memory
//! call and optional tracker registration, including on early exit.
//! EarlyDevice and EarlyImage follow the prefix of stores or pushes
//! before a preparation error. They identify the failed call from
//! the worker selection and primitive replies, even when two helpers
//! use the same block number. The data service supplies the argument
//! values for the completed prefix. EarlyTurns checks their origins.
//! SystemSplit records the first system flush in a nondurable commit.
//! The extraction count includes all inherited pending pages, even on
//! a later error. The two successful diversion streams are computed
//! both from unpersisted membership and from the journal.
//! System trees, unrelated schemas and queue sources have service
//! contracts. FlushPages derives data page labels from the trees and
//! checks retirement queues against their page lists.
//! The proof does not establish Rust safety for the observed controller
//! bodies or progress of the underlying services.

#![feature(rustc_private)]

extern crate rustc_driver;
extern crate rustc_hir;
extern crate rustc_interface;
extern crate rustc_middle;

mod bridge;
mod joint;
mod methods;
mod projection;

use std::{
    collections::BTreeMap,
    env, fs,
    path::{Path, PathBuf},
    process::Command,
};

use rustc_driver::{Callbacks, Compilation};
use rustc_hir::def::DefKind;
use rustc_middle::ty::TyCtxt;
use serde_json::json;
use sha2::{Digest, Sha256};

const TARGET: &str = "x86_64-unknown-linux-gnu";
const SOURCES: &str = "cb9e073c6752210070f8efa984bc4fe77b101227f90c535981e755e14a6e130b";
// The M3 ordered map was verified with a different redb revision.
// Keep the original controller replay, and compile a second one from
// exactly the M3 files when composing the two results.
const ORDERED_SOURCES: &str = "6575f3992e712e27abf377b74750d3b620dfb5e64847bdabe85f60b2a7d1aafe";
const LEAN: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/examples/redb_transactions");
const MODULES: &[(&str, &str)] = &[
    ("Controller", "specification"),
    ("MirView", "specification"),
    ("NativeRun", "specification"),
    ("ControllerPath", "specification"),
    ("NativeLinks", "specification"),
    ("TxReadMir", "specification"),
    ("SchemaMir", "specification"),
    ("GapMir", "specification"),
    ("DraftMir", "specification"),
    ("StartMir", "specification"),
    ("FinishMir", "specification"),
    ("StageMir", "specification"),
    ("CommitMir", "specification"),
    ("PublishMir", "specification"),
    ("TrimMir", "specification"),
    ("ExtendMir", "specification"),
    ("AllocationMir", "specification"),
    ("OwnershipMir", "specification"),
    ("TxEditMir", "specification"),
    ("PathMir", "specification"),
    ("TxMoveMir", "specification"),
    ("PackMir", "specification"),
    ("Routing", "specification"),
    ("HorizonMir", "specification"),
    ("TableMir", "specification"),
    ("UnpersistedMir", "specification"),
    ("SaveMir", "specification"),
    ("BuddyMir", "specification"),
    ("BitmapMir", "specification"),
    ("SlotMir", "specification"),
    ("Slots", "specification"),
    ("ReadCode", "specification"),
    ("HandleCode", "specification"),
    ("TableHandles", "specification"),
    ("Readers", "specification"),
    ("ReaderCalls", "specification"),
    ("ReaderCounts", "specification"),
    ("ReaderOwners", "specification"),
    ("ReaderOpen", "specification"),
    ("SchemaCalls", "specification"),
    ("Protocol", "specification"),
    ("Publication", "specification"),
    ("WriterCode", "specification"),
    ("FinishCode", "specification"),
    ("CommitCode", "specification"),
    ("StageCode", "specification"),
    ("FlushCode", "specification"),
    ("ReturnCode", "specification"),
    ("PostCode", "specification"),
    ("Writers", "specification"),
    ("Cancellation", "specification"),
    ("Outcome", "specification"),
    ("AllocationCode", "specification"),
    ("OwnershipCode", "specification"),
    ("Pages", "specification"),
    ("Ownership", "specification"),
    ("Gates", "specification"),
    ("EditCode", "specification"),
    ("PathCode", "specification"),
    ("MoveCode", "specification"),
    ("Subtrees", "specification"),
    ("Moves", "specification"),
    ("Path", "specification"),
    ("PackCode", "specification"),
    ("PackSites", "specification"),
    ("Packing", "specification"),
    ("Directory", "specification"),
    ("HorizonCode", "specification"),
    ("TableCode", "specification"),
    ("QueueCode", "specification"),
    ("RepairCode", "specification"),
    ("TrackingCode", "specification"),
    ("SaveCode", "specification"),
    ("RestoreCode", "specification"),
    ("BuddyCode", "specification"),
    ("Horizons", "specification"),
    ("Buddy", "specification"),
    ("Reclaim", "specification"),
    ("Retirement", "specification"),
    ("Handoff", "specification"),
    ("DeferredQueue", "specification"),
    ("Work", "specification"),
    ("AllocatorView", "specification"),
    ("Pins", "specification"),
    ("DraftCode", "specification"),
    ("Queries", "specification"),
    ("World", "specification"),
    ("Operations", "specification"),
    ("Cleanup", "specification"),
    ("Install", "specification"),
    ("Exit", "specification"),
    ("GapCode", "specification"),
    ("History", "specification"),
    ("Lifetime", "specification"),
    ("Gap", "specification"),
    ("Boundary", "specification"),
    ("Delayed", "specification"),
    ("Extraction", "specification"),
    ("Continuation", "specification"),
    ("PreSweep", "specification"),
    ("SweepTrace", "specification"),
    ("Dispatch", "specification"),
    ("Driver", "specification"),
    ("ControllerRun", "specification"),
    ("WriterCalls", "specification"),
    ("WriterMemory", "specification"),
    ("WriterPins", "specification"),
    ("WriterAbort", "specification"),
    ("WriterClose", "specification"),
    ("WriterNative", "specification"),
    ("AllocatorCalls", "specification"),
    ("BitmapOps", "specification"),
    ("BitmapPool", "specification"),
    ("Shards", "specification"),
    ("PageTracking", "specification"),
    ("MemoryOps", "specification"),
    ("FileSpace", "specification"),
    ("LivePins", "specification"),
    ("Cutoff", "specification"),
    ("PageListCodec", "specification"),
    ("QueueIndex", "specification"),
    ("Unpersisted", "specification"),
    ("Callbacks", "specification"),
    ("SweepPlan", "specification"),
    ("NativeSweep", "specification"),
    ("ServiceOps", "specification"),
    ("GuardDrop", "specification"),
    ("QueueStore", "specification"),
    ("QueueJournal", "specification"),
    ("NativePrepare", "specification"),
    ("DirectDrain", "specification"),
    ("NativePost", "specification"),
    ("RollbackOps", "specification"),
    ("NativeDispatch", "specification"),
    ("RestoreRows", "specification"),
    ("PhysicalDriver", "specification"),
    ("HeldGuard", "specification"),
    ("TxSpec", "specification"),
    ("Spec", "specification"),
    ("TxProgram", "proof"),
    ("NativeClient", "proof"),
    ("NativeProof", "proof"),
    ("ControllerPathClient", "proof"),
    ("ControllerEdges", "proof"),
    ("ControllerSteps", "proof"),
    ("ControllerPathProof", "proof"),
    ("NativeWitness", "proof"),
    ("Ids", "proof"),
    ("SlotProof", "proof"),
    ("ReadProof", "proof"),
    ("HandleProof", "proof"),
    ("ReaderProof", "proof"),
    ("ReaderCallsProof", "proof"),
    ("ReaderCountsClient", "proof"),
    ("ReaderCountsProof", "proof"),
    ("ReaderOwnersProof", "proof"),
    ("ReaderOpenClient", "proof"),
    ("ReaderOpenProof", "proof"),
    ("SchemaCallsProof", "proof"),
    ("ReadClient", "proof"),
    ("PublicationProof", "proof"),
    ("WriterCodeProof", "proof"),
    ("FinishProof", "proof"),
    ("CommitProof", "proof"),
    ("StageCodeProof", "proof"),
    ("FlushCodeProof", "proof"),
    ("ReturnProof", "proof"),
    ("PostProof", "proof"),
    ("WriterProof", "proof"),
    ("WriterClient", "proof"),
    ("CancellationProof", "proof"),
    ("OutcomeProof", "proof"),
    ("AllocationProof", "proof"),
    ("OwnershipProof", "proof"),
    ("PagesProof", "proof"),
    ("CowProof", "proof"),
    ("PageClient", "proof"),
    ("GatesProof", "proof"),
    ("EditCodeProof", "proof"),
    ("PathCodeProof", "proof"),
    ("MoveCodeProof", "proof"),
    ("SubtreesProof", "proof"),
    ("MovesProof", "proof"),
    ("PathProof", "proof"),
    ("PackCodeProof", "proof"),
    ("PackSitesProof", "proof"),
    ("PackingProof", "proof"),
    ("DirectoryProof", "proof"),
    ("CowClient", "proof"),
    ("HorizonCodeProof", "proof"),
    ("TableCodeProof", "proof"),
    ("QueueCodeProof", "proof"),
    ("RepairCodeProof", "proof"),
    ("TrackingCodeProof", "proof"),
    ("SaveCodeProof", "proof"),
    ("RestoreCodeProof", "proof"),
    ("BuddyCodeProof", "proof"),
    ("HorizonProof", "proof"),
    ("BuddyProof", "proof"),
    ("ReclaimProof", "proof"),
    ("RetirementProof", "proof"),
    ("HandoffProof", "proof"),
    ("DeferredQueueProof", "proof"),
    ("WorkProof", "proof"),
    ("AllocatorViewProof", "proof"),
    ("PinProof", "proof"),
    ("ReclaimClient", "proof"),
    ("QueryProof", "proof"),
    ("QueryClient", "proof"),
    ("WorldProof", "proof"),
    ("ReaderSteps", "proof"),
    ("PaginationProof", "proof"),
    ("TxWriterSteps", "proof"),
    ("CleanupProof", "proof"),
    ("FlushProof", "proof"),
    ("InstallProof", "proof"),
    ("RollbackProof", "proof"),
    ("ExitProof", "proof"),
    ("Across", "proof"),
    ("LogProof", "proof"),
    ("HistoryProof", "proof"),
    ("LifetimeProof", "proof"),
    ("GapCodeProof", "proof"),
    ("GapProof", "proof"),
    ("HistoryClient", "proof"),
    ("Schedule", "proof"),
    ("Overlap", "proof"),
    ("Exercise", "proof"),
    ("BoundaryProof", "proof"),
    ("DelayedProof", "proof"),
    ("Epilogue", "proof"),
    ("Compound", "proof"),
    ("ExtractionProof", "proof"),
    ("ContinuationProof", "proof"),
    ("PreSweepProof", "proof"),
    ("SweepTraceProof", "proof"),
    ("DispatchProof", "proof"),
    ("DriverProof", "proof"),
    ("DriverClient", "proof"),
    ("SweepClient", "proof"),
    ("ControllerRunProof", "proof"),
    ("WriterCallsProof", "proof"),
    ("WriterMemoryClient", "proof"),
    ("PublishCut", "proof"),
    ("WriterMemoryProof", "proof"),
    ("WriterPinsProof", "proof"),
    ("WriterAbortProof", "proof"),
    ("WriterCloseProof", "proof"),
    ("WriterNativeClient", "proof"),
    ("WriterNativeProof", "proof"),
    ("AllocatorCallsProof", "proof"),
    ("BitmapClient", "proof"),
    ("BitmapProof", "proof"),
    ("BitmapPoolClient", "proof"),
    ("Enumeration", "proof"),
    ("BitmapPoolProof", "proof"),
    ("ShardsClient", "proof"),
    ("ShardsProof", "proof"),
    ("PageTrackingProof", "proof"),
    ("MemoryOpsClient", "proof"),
    ("MemoryOpsProof", "proof"),
    ("FileSpaceProof", "proof"),
    ("LivePinsClient", "proof"),
    ("LivePinsProof", "proof"),
    ("CutoffClient", "proof"),
    ("CutoffProof", "proof"),
    ("PageListClient", "proof"),
    ("PageListProof", "proof"),
    ("QueueIndexClient", "proof"),
    ("QueueIndexProof", "proof"),
    ("UnpersistedClient", "proof"),
    ("UnpersistedProof", "proof"),
    ("CallbackClient", "proof"),
    ("CallbackProof", "proof"),
    ("SweepPlanClient", "proof"),
    ("SweepPlanProof", "proof"),
    ("NativeSweepClient", "proof"),
    ("NativeSweepProof", "proof"),
    ("ServiceOpsClient", "proof"),
    ("ServiceOpsProof", "proof"),
    ("ServiceReuse", "proof"),
    ("GuardDropClient", "proof"),
    ("GuardDropProof", "proof"),
    ("QueueStoreClient", "proof"),
    ("QueueStoreProof", "proof"),
    ("QueueJournalClient", "proof"),
    ("QueueJournalProof", "proof"),
    ("NativePrepareClient", "proof"),
    ("NativePrepareProof", "proof"),
    ("DirectDrainClient", "proof"),
    ("DirectDrainProof", "proof"),
    ("NativePostClient", "proof"),
    ("NativePostProof", "proof"),
    ("RollbackOpsClient", "proof"),
    ("RollbackOpsProof", "proof"),
    ("NativeDispatchClient", "proof"),
    ("NativeDispatchProof", "proof"),
    ("RestoreRowsClient", "proof"),
    ("RestoreRowsProof", "proof"),
    ("PhysicalDriverClient", "proof"),
    ("PhysicalDriverProof", "proof"),
    ("PhysicalSequence", "proof"),
    ("HeldGuardClient", "proof"),
    ("HeldGuardProof", "proof"),
    ("TxVerify", "proof"),
    ("Proof", "proof"),
];

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

fn collect(root: &Path, dir: &Path, files: &mut BTreeMap<String, Vec<u8>>) -> Result<()> {
    for entry in fs::read_dir(root.join(dir))? {
        let entry = entry?;
        let file = dir.join(entry.file_name());
        let ty = entry.file_type()?;
        if ty.is_dir() {
            collect(root, &file, files)?;
        } else if !ty.is_file() {
            return Err(format!("expected a regular file: {}", file.display()).into());
        } else if file.extension().is_some_and(|x| x == "rs") {
            files.insert(file.to_str().ok_or("non-UTF8 path")?.into(), fs::read(entry.path())?);
        }
    }
    Ok(())
}

// Hash the same sorted relative paths and bytes used by both captures.
fn sources(redb: &Path, unit: &Path) -> Result<Vec<String>> {
    let mut files = BTreeMap::new();
    collect(redb, Path::new("src"), &mut files)?;
    let mut digest = Sha256::new();
    for (path, bytes) in &files {
        digest.update(path.as_bytes());
        digest.update([0]);
        digest.update((bytes.len() as u64).to_le_bytes());
        digest.update(bytes);
    }
    if !matches!(format!("{:x}", digest.finalize()).as_str(), SOURCES | ORDERED_SOURCES) {
        return Err("redb src differs from the pinned revision".into());
    }
    fs::create_dir(unit)?;
    for (name, bytes) in &files {
        let path = unit.join(name);
        fs::create_dir_all(path.parent().unwrap())?;
        fs::write(path, bytes)?;
    }
    Ok(files.into_keys().collect())
}

type Methods = &'static [(&'static str, &'static str)];

const CONTROLLERS: &[(&str, Methods)] = &[
    ("TxReadMir", methods::READERS),
    ("SchemaMir", methods::SCHEMA),
    ("GapMir", methods::GAP_PATHS),
    ("DraftMir", methods::DRAFT_PATHS),
    ("BuddyMir", methods::BUDDY_PATHS),
    ("BitmapMir", methods::BITMAP_PATHS),
    ("SaveMir", methods::SAVE_PATHS),
    ("UnpersistedMir", methods::UNPERSISTED_PATHS),
    ("TableMir", methods::TABLE_PATHS),
    ("HorizonMir", methods::HORIZON_PATHS),
    ("TxMoveMir", methods::MOVE_PATHS),
    ("PackMir", methods::PACK_PATHS),
    ("PathMir", methods::PATH_PATHS),
    ("TxEditMir", methods::EDIT_PATHS),
    ("OwnershipMir", methods::OWNERSHIP_PATHS),
    ("AllocationMir", methods::ALLOCATION_PATHS),
    ("PublishMir", methods::PUBLISH_PATHS),
    ("TrimMir", methods::TRIM_PATHS),
    ("ExtendMir", methods::EXTEND_PATHS),
    ("StageMir", methods::STAGE_PATHS),
    ("CommitMir", methods::COMMIT_PATHS),
    ("FinishMir", methods::FINISH_PATHS),
    ("StartMir", methods::START_PATHS),
];

#[derive(Default)]
struct Capture {
    bridge: bridge::Inputs,
    modules: BTreeMap<&'static str, String>,
}

impl Callbacks for Capture {
    fn config(&mut self, config: &mut rustc_interface::interface::Config) {
        anneal_rustc_capture::family::configure_session(config, &BTreeMap::new()).unwrap();
    }

    fn after_analysis<'tcx>(
        &mut self,
        _: &rustc_interface::interface::Compiler,
        tcx: TyCtxt<'tcx>,
    ) -> Compilation {
        assert!(tcx.dcx().has_errors().is_none());
        let mut ids = BTreeMap::new();
        for &id in tcx.mir_keys(()) {
            if matches!(tcx.def_kind(id), DefKind::Fn | DefKind::AssocFn | DefKind::Closure) {
                ids.entry(tcx.def_path_str(id.to_def_id())).or_insert_with(Vec::new).push(id);
            }
        }
        for &(module, names) in CONTROLLERS {
            let mut text =
                format!("prelude\nimport Controller\n\nnamespace {module}\nopen Flow\n\n");
            for &(label, path) in names {
                let Some([id]) = ids.get(path).map(Vec::as_slice) else {
                    panic!("missing or ambiguous controller {path}");
                };
                let body = tcx.mir_drops_elaborated_and_const_checked(*id).borrow();
                text.push_str(&projection::emit(tcx, &body, label, path));
                let arg = match label {
                    "setMode" => Some(2),
                    "equalMode" | "equalPost" | "multiple" => Some(1),
                    _ => None,
                };
                if let Some(i) = arg {
                    let local = rustc_middle::mir::Local::from_usize(i);
                    text.push_str(&projection::tags(tcx, body.local_decls[local].ty, label));
                }
                // Check each promoted operand of the two mode comparisons.
                // Its path alone would omit the enum variant being compared.
                if matches!(label, "helper" | "durableCommit") {
                    let values = tcx.promoted_mir(id.to_def_id());
                    let [value] = values.raw.as_slice() else {
                        panic!("expected one promoted comparison operand in {path}");
                    };
                    text.push_str(&projection::emit(
                        tcx,
                        value,
                        &format!("{label}Mode"),
                        &format!("{path}::promoted[0]"),
                    ));
                }
            }
            text.push_str(&format!("end {module}\n"));
            assert!(self.modules.insert(module, text).is_none());
        }
        let (spec, proof) = self.bridge.capture(tcx).expect("native MIR observations");
        self.modules.insert("NativeLinks", spec);
        self.modules.insert("NativeWitness", proof);
        assert!(tcx.dcx().has_errors().is_none());
        Compilation::Stop
    }
}

fn generate(unit: &Path, sysroot: &Path, files: &[String]) -> Result<Capture> {
    assert_eq!(
        rustc_interface::util::rustc_version_str(),
        Some("1.98.0-nightly (f8a08b688 2026-05-30)")
    );
    let root = unit.join("src/lib.rs");
    let args = [
        "redb_transactions",
        root.to_str().ok_or("non-UTF8 crate root")?,
        "--crate-name=redb",
        "--crate-type=lib",
        "--edition=2024",
        "--target",
        TARGET,
        "--emit=metadata,obj",
        "-Zextra-const-ub-checks",
        "-Copt-level=0",
        "-Cpanic=abort",
        "-Cdebug-assertions=no",
        "-Coverflow-checks=yes",
        "-Zmir-preserve-ub",
        "-Zmir-opt-level=0",
        "-Zallow-features=",
        "-Zthreads=1",
        "--sysroot",
        sysroot.to_str().ok_or("non-UTF8 sysroot")?,
    ];
    let mut capture = Capture::default();
    capture.bridge.sources = bridge::Inputs::inventory(unit, files)?;
    rustc_driver::run_compiler(&args.map(String::from), &mut capture);
    assert!(!capture.modules.is_empty());
    Ok(capture)
}

// Check the two native slot selectors on their actual layouts, separately
// from the total function proofs for the scalar transaction ID operations.
// Use the same inputs and compiler flags. Only rename the Lean namespace
// and remove absolute name qualifiers in generated strings.
fn selectors(unit: &Path, sysroot: &Path, files: &[String]) -> Result<String> {
    let temp = tempfile::tempdir()?;
    let dir = temp.path().join("selectors");
    let mut cmd = Command::new("anneal-rustc-capture");
    cmd.arg("capture")
        .arg("--sysroot")
        .arg(sysroot)
        .arg("--out-dir")
        .arg(&dir)
        .arg("--crate-root")
        .arg(unit.join("src/lib.rs"))
        .args([
            "--crate-name",
            "redb",
            "--target",
            TARGET,
            "--edition",
            "2024",
            "--panic",
            "abort",
            "--overflow-checks",
            "--select",
            "tree_store::page_store::page_manager::InMemoryState::latest_slot",
            "--select",
            "tree_store::page_store::header::DatabaseHeader::published_slot",
        ]);
    for file in files {
        cmd.arg("--source-file").arg(unit.join(file));
    }
    if !cmd.status()?.success() {
        return Err("slot selector capture failed".into());
    }
    Ok(fs::read_to_string(dir.join("Captured.lean"))?
        .replace("namespace Captured\n", "namespace SlotMir\n")
        .replace("end Captured\n", "end SlotMir\n")
        .replace("_root_.Char.ofNat", "Char.ofNat")
        .replace("_root_.String.ofList", "String.ofList"))
}

// Reuse the M1 routing interface verbatim, without its generated MIR or
// proofs. Its module named Spec would collide with this claim. Keep the
// input declarations in their own namespace and fail on a missing bound.
fn routing() -> Result<String> {
    fn part<'a>(src: &'a str, first: &str, until: &str) -> Result<&'a str> {
        let start = src.find(first).ok_or_else(|| format!("M1 lacks {first}"))?;
        let (body, _) = src[start..]
            .split_once(until)
            .ok_or_else(|| format!("M1 lacks {until} after {first}"))?;
        Ok(body)
    }
    let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../cargo-anneal/tests/fixtures/profile_v2_branch_layout");
    let spec = fs::read_to_string(dir.join("Spec.lean"))?;
    let journal = fs::read_to_string(dir.join("JournalSpec.lean"))?;
    let edits = fs::read_to_string(dir.join("LeafEditSpec.lean"))?;
    let grow = fs::read_to_string(dir.join("GrowSpec.lean"))?;
    let action = fs::read_to_string(dir.join("LeafActionSpec.lean"))?;
    Ok([
        "prelude\nimport Trusted.MirAst\n\nnamespace M1\n\n",
        part(&spec, "abbrev Bytes :=", "abbrev Store :=")?,
        part(&spec, "def offsetBytes ", "def fitsColumn ")?,
        part(&spec, "def keyStart ", "noncomputable def payload ")?,
        part(&spec, "def readNat :", "def readNumber ")?,
        part(&spec, "inductive Node where", "noncomputable def readLeaf ")?,
        part(&journal, "abbrev Directory :=", "def put ")?,
        part(&journal, "def Disjoint ", "def extent ")?,
        "namespace LeafEdit\n\n",
        part(&edits, "def extra ", "def insertSpace ")?,
        part(&edits, "def count ", "def write ")?,
        "end LeafEdit\n\n",
        part(&grow, "structure Source where", "def Source.call ")?,
        part(&action, "structure Slot where", "def first (x : Slot)")?,
        part(&action, "def Permission ", "def space (x : Slot)")?,
        "end Slot\nend M1\n",
    ]
    .concat())
}

fn id_scope() -> serde_json::Value {
    json!({
        "kind": "selected_unit",
        "roots": [
            "transaction_tracker::TransactionId::new",
            "transaction_tracker::TransactionId::next",
            "transaction_tracker::TransactionId::raw_id"
        ]
    })
}

fn main() -> Result<()> {
    let args = env::args_os().skip(1).map(PathBuf::from).collect::<Vec<_>>();
    if let [cmd, art, receipts, inputs, dest] = args.as_slice() {
        if cmd == Path::new("--join") {
            return joint::compose(art, receipts, inputs, dest);
        }
        if cmd == Path::new("--check-join") {
            return joint::confirm(art, receipts, inputs, dest);
        }
    }
    let [redb, unit, sysroot] = args.as_slice() else {
        return Err("expected a redb checkout, new directory and sysroot".into());
    };
    let files = sources(redb, unit)?;
    let mut capture = generate(unit, sysroot, &files)?;
    capture.modules.insert("SlotMir", selectors(unit, sysroot, &files)?);
    capture.modules.insert("Routing", routing()?);
    let mut inputs = Vec::new();
    for (module, text) in capture.bridge.modules {
        let path = format!("{module}.lean");
        fs::write(unit.join(&path), text)?;
        inputs.push(json!({"module": module, "path": path, "role": "specification"}));
    }
    for &(module, role) in MODULES {
        let path = format!("{module}.lean");
        if let Some(text) = capture.modules.remove(module) {
            fs::write(unit.join(&path), text)?;
        } else {
            fs::copy(Path::new(LEAN).join(&path), unit.join(&path))?;
        }
        inputs.push(json!({"module": module, "path": path, "role": role}));
    }
    assert!(capture.modules.is_empty());
    let request = json!({
        "schema_version": 1,
        "compilation": {
            "source_root": ".", "crate_root": "src/lib.rs", "crate_name": "redb",
            "edition": "2024", "target": TARGET, "panic": "abort",
            "overflow_checks": true, "cfg": [], "source_files": files
        },
        "scope": id_scope(),
        "proof": {
            "source_root": ".", "specification": "Spec.specs", "theorem": "Proof.verify",
            "sources": inputs, "mir_observations": capture.bridge.checks
        }
    });
    fs::write(unit.join("request.json"), serde_json::to_vec_pretty(&request)?)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn changed_sources_fail_before_capture() -> Result<()> {
        let temp = tempfile::tempdir()?;
        let dest = temp.path().join("unit");
        fs::create_dir(temp.path().join("src"))?;
        fs::write(temp.path().join("src/lib.rs"), "pub fn another_crate() {}")?;
        let err = sources(temp.path(), &dest).unwrap_err();
        assert!(err.to_string().contains("pinned revision"));
        assert!(!dest.exists());
        Ok(())
    }

    #[test]
    fn request_includes_every_authored_module_once() -> Result<()> {
        for file in fs::read_dir("examples/redb_transactions")? {
            let path = file?.path();
            if path.extension().is_some_and(|x| x == "lean") {
                let name = path.file_stem().unwrap().to_str().unwrap();
                assert_eq!(MODULES.iter().filter(|(m, _)| *m == name).count(), 1, "{name}");
            }
        }
        Ok(())
    }

    // Check the input list in both directions without a redb checkout.
    // Each authored file uses one import per line. A specification can
    // depend on generated specifications, never on a proof client.
    #[test]
    fn request_closes_over_lean_inputs() -> Result<()> {
        let roles: BTreeMap<_, _> = MODULES.iter().copied().collect();
        assert_eq!(roles.len(), MODULES.len());
        let mut generated = BTreeMap::from([("SlotMir", false), ("Routing", false)]);
        let mut paths = std::collections::BTreeSet::new();
        for &(module, methods) in CONTROLLERS {
            assert!(generated.insert(module, true).is_none());
            assert_eq!(roles[module], "specification");
            let labels: BTreeMap<_, _> = methods.iter().copied().collect();
            assert_eq!(labels.len(), methods.len(), "duplicate name in {module}");
            for &(_, path) in methods {
                assert!(paths.insert(path), "duplicate controller {path} in {module}");
            }
        }

        let mut pending = vec!["Spec", "Proof"];
        let mut seen = std::collections::BTreeSet::new();
        while let Some(module) = pending.pop() {
            if !seen.insert(module) {
                continue;
            }
            let role = roles[module];
            match module {
                "NativeLinks" => {
                    assert_eq!(role, "specification");
                    pending.push("NativeRun");
                    pending.extend(CONTROLLERS.iter().map(|(controller, _)| *controller));
                    continue;
                }
                "NativeWitness" => {
                    assert_eq!(role, "proof");
                    pending.extend(["NativeLinks", "NativeProof"]);
                    continue;
                }
                _ => {}
            }
            if let Some(controller) = generated.remove(module) {
                assert_eq!(role, "specification");
                if controller {
                    pending.push("Controller");
                }
                continue;
            }
            let source = fs::read_to_string(format!("examples/redb_transactions/{module}.lean"))?;
            for name in source.lines().filter_map(|line| line.strip_prefix("import ")) {
                if name.starts_with("Trusted.") || name.starts_with("Init.") {
                    continue;
                }
                if name.starts_with("Anneal.") || matches!(name, "Captured" | "Expected") {
                    assert_eq!(role, "proof", "proof import in {module}");
                    continue;
                }
                let (dep, dep_role) = roles.get_key_value(name).ok_or_else(|| name.to_owned())?;
                if role == "specification" {
                    assert_eq!(*dep_role, role, "{module} imports {name}");
                }
                pending.push(dep);
            }
        }
        assert!(generated.is_empty(), "unused generated input");
        assert_eq!(seen.len(), roles.len(), "unimported proof source");
        Ok(())
    }
}
