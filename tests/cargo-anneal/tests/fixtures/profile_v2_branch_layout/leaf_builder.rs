// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

#![no_std]

// To reproduce this verification on the original crate, set F to the
// absolute directory containing this file. In cberner/redb at
// 9203dbccaaf0021baab2898820f32888c4120197, run the following Bash commands
// with this revision of Anneal, nightly-2026-05-31 and Lean 4.35.0 on PATH.
// Use x86_64-unknown-linux-gnu with debug assertions and std disabled.
//
// set -eo pipefail
// sysroot=$(rustc --print sysroot)
// export LD_LIBRARY_PATH="$sysroot/lib:${LD_LIBRARY_PATH:-}"
// out=$(mktemp -d)
// find src -name '*.rs' | LC_ALL=C sort >"$out/files"
// files=()
// while read -r f; do files+=(--source-file "$f"); done <"$out/files"
//
// builder=tree_store::btree_base::RawLeafBuilder
// raw="$builder::<'a>"
// drop="<$builder<'_> as core::ops::drop::Drop>::drop"
// capture=(anneal-rustc-capture capture --sysroot "$sysroot"
//   --crate-root src/lib.rs "${files[@]}" --crate-name redb
//   --edition 2024 --panic abort --overflow-checks
//   --target x86_64-unknown-linux-gnu --experimental-tree-borrows)
// "${capture[@]}" --out-dir "$out/writer" --select "$raw::new" \
//   --select "$raw::append" --select "$drop" >"$out/writer.json"
//
// m=LeafMir
// dir=writer
// proof=()
// sed -e "s/^namespace Captured$/namespace $m/" \
//   -e "s/^end Captured$/end $m/" \
//   -e 's/_root_\.Char\.ofNat/Char.ofNat/g' \
//   -e 's/_root_\.List\>/List/g' \
//   -e 's/_root_\.String\.ofList/String.ofList/g' \
//   "$out/$dir/Captured.lean" >"$out/$m.lean"
// proof+=(--spec-file "$m=$out/$m.lean")
// for m in Spec FieldsSpec PageInputSpec WriteSpec LeafBuildSpec \
//     LeafInputSpec LeafExecSpec LeafNewSpec; do
//   proof+=(--spec-file "$m=$F/$m.lean")
// done
// for m in Tree Decode FieldBounds PageInputProofs WriteMemory \
//     WriteCount WriteTag WriteCopy WriteRun WriteInput LeafBuildProofs \
//     LeafNewRun TbTrace TbSteps SharedArith SharedTree SharedHeap \
//     SharedUse WriterFields LeafRecord SharedTypes LeafTypes \
//     SharedFrame SharedCall SharedReturn SharedRange SharedNodes \
//     SharedBorrow SharedSegment SharedRelease SharedRules SharedMethod \
//     CountRoots SharedRoots SharedFinish SharedSeed WriterTree \
//     WriterHeap WriterNodes WriterEvents WriterSegment WriterBorrow \
//     WriterRules WriterFrame WriterRoots WriterEntry WriterSupported \
//     LeafTypesEntry WriterSteps LeafContext LeafCall LeafState LeafEnds \
//     LeafStart LeafSlots WriterReference LeafSlice WriterBytes \
//     WriterIndex LeafLoan WriterCopy LeafWrite LeafWidth WriterSource \
//     LeafArgument LeafPlan LeafLocals SharedOption SharedSubslice \
//     SharedArray WriterSlice WriterSliceOffset WriterRetire WriterSpill \
//     WriterSpillValues WriterSpillLeaf LeafTemp LeafOffset WriterLive \
//     LeafReturn LeafScalar WriterOverflow LeafIncrement WriterArray \
//     LeafEncode LeafArray WriterCompare LeafCheckWidths LeafSection \
//     LeafBudget LeafKeyEnd LeafValueEnd LeafPositions LeafMarkSlot \
//     LeafPayload LeafAppend LeafPanicking LeafDrop LeafExecProofs \
//     LeafNewVerify; do
//   proof+=(--proof-file "$m=$F/$m.lean")
// done
// cargo anneal verify --export-lean-lib --lean-memory-mb 4096 \
//   --format json --artifacts "$out/art" \
//   --capture "$(command -v anneal-rustc-capture)" --sysroot "$sysroot" \
//   --lean "$(command -v lean)" rustc src/lib.rs \
//   --crate-name redb --edition 2024 --panic abort --overflow-checks \
//   "${files[@]}" --select "$raw::new" \
//   --spec-decl LeafNewSpec:LeafNew.specs \
//   --theorem LeafNewVerify:LeafNew.verify "${proof[@]}" >"$out/receipt.json"
// (
//   m=LeafMir
//   cd "$out/$dir"
//   export LEAN_PATH="$out/$dir:$out/art/lean-lib"
//   opts=(-j1 -DElab.async=false -Ddebug.skipKernelTC=false)
//   lean "${opts[@]}" -o Captured.olean Captured.lean
//   lean "${opts[@]}" --stdin <<EOF
// prelude
// import Captured
// import $m
// theorem same_program : $m.program = Captured.program := rfl
// theorem same_meta : $m.tbProgramMeta = Captured.tbProgramMeta := rfl
// EOF
// )
// cargo anneal inspect --format json --verify-artifacts "$out/art" \
//   --allow-anneal-unstable=capture_alpha,mir_ast,mir_semantics,refinement \
//   --require-exact-artifacts "$out/receipt.json"
//
// The Profile v2 receipt selects RawLeafBuilder::new. Keep the writer
// capture with the receipt. The conditional Profile v3 execution laws
// use that program and its Tree Borrows metadata. Both equalities
// check the renamed input against the original capture. There is no
// separate v3 receipt.
//
// Each call owns a full mutable page and builder allocation. Append
// also takes two separate shared slices. The release build budgets
// their total bytes by column and permits a larger allocation for an
// oversized singleton. Calls start with the preceding prefix encoded
// in fresh caller memory.

fn panicking() -> bool {
    false
}

pub mod tree_store {
    pub mod btree_base {
        const LEAF: u8 = 1;

        pub struct RawLeafBuilder<'a> {
            pub page: &'a mut [u8],
            pub fixed_key_size: Option<usize>,
            pub fixed_value_size: Option<usize>,
            pub num_pairs: usize,
            pub provisioned_key_bytes: usize,
            pub pairs_written: usize,
        }

        impl<'a> RawLeafBuilder<'a> {
            pub fn new(
                page: &'a mut [u8],
                num_pairs: usize,
                fixed_key_size: Option<usize>,
                fixed_value_size: Option<usize>,
                key_bytes: usize,
            ) -> Self {
                page[0] = LEAF;
                page[2..4].copy_from_slice(&u16::try_from(num_pairs).unwrap().to_le_bytes());
                RawLeafBuilder {
                    page,
                    fixed_key_size,
                    fixed_value_size,
                    num_pairs,
                    provisioned_key_bytes: key_bytes,
                    pairs_written: 0,
                }
            }

            fn value_end(&self, n: usize) -> usize {
                if let Some(fixed) = self.fixed_value_size {
                    return self.key_section_start() + self.provisioned_key_bytes + fixed * (n + 1);
                }
                let mut offset = 4 + size_of::<u32>() * n;
                if self.fixed_key_size.is_none() {
                    offset += size_of::<u32>() * self.num_pairs;
                }
                u32::from_le_bytes(
                    self.page[offset..(offset + size_of::<u32>())].try_into().unwrap(),
                ) as usize
            }

            fn key_section_start(&self) -> usize {
                let mut offset = 4;
                if self.fixed_key_size.is_none() {
                    offset += size_of::<u32>() * self.num_pairs;
                }
                if self.fixed_value_size.is_none() {
                    offset += size_of::<u32>() * self.num_pairs;
                }

                offset
            }

            fn key_end(&self, n: usize) -> usize {
                if let Some(fixed) = self.fixed_key_size {
                    return self.key_section_start() + fixed * (n + 1);
                }
                let offset = 4 + size_of::<u32>() * n;
                u32::from_le_bytes(
                    self.page[offset..(offset + size_of::<u32>())].try_into().unwrap(),
                ) as usize
            }

            pub fn append(&mut self, key: &[u8], value: &[u8]) {
                if let Some(key_width) = self.fixed_key_size {
                    assert_eq!(key_width, key.len());
                }
                if let Some(value_width) = self.fixed_value_size {
                    assert_eq!(value_width, value.len());
                }
                let key_offset = if self.pairs_written == 0 {
                    self.key_section_start()
                } else {
                    self.key_end(self.pairs_written - 1)
                };
                let value_offset = if self.pairs_written == 0 {
                    self.key_section_start() + self.provisioned_key_bytes
                } else {
                    self.value_end(self.pairs_written - 1)
                };

                let n = self.pairs_written;
                if self.fixed_key_size.is_none() {
                    let offset = 4 + size_of::<u32>() * n;
                    self.page[offset..(offset + size_of::<u32>())].copy_from_slice(
                        &u32::try_from(key_offset + key.len()).unwrap().to_le_bytes(),
                    );
                }
                self.page[key_offset..(key_offset + key.len())].copy_from_slice(key);
                let written_key_len = key_offset + key.len() - self.key_section_start();
                assert!(written_key_len <= self.provisioned_key_bytes);

                if self.fixed_value_size.is_none() {
                    let mut offset = 4 + size_of::<u32>() * n;
                    if self.fixed_key_size.is_none() {
                        offset += size_of::<u32>() * self.num_pairs;
                    }
                    self.page[offset..(offset + size_of::<u32>())].copy_from_slice(
                        &u32::try_from(value_offset + value.len()).unwrap().to_le_bytes(),
                    );
                }
                self.page[value_offset..(value_offset + value.len())].copy_from_slice(value);
                self.pairs_written += 1;
            }
        }

        impl Drop for RawLeafBuilder<'_> {
            fn drop(&mut self) {
                if !crate::panicking() {
                    assert_eq!(self.pairs_written, self.num_pairs);
                    assert_eq!(
                        self.key_section_start() + self.provisioned_key_bytes,
                        self.key_end(self.num_pairs - 1)
                    );
                }
            }
        }
    }
}
