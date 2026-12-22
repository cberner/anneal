// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Exercise the pinned XXH3 capture from tests/itree_diff/examples/xxh3.rs.
//! Pass the path to the x86-64 or AArch64 capture.json as the only argument.

use anneal_mir_eval::{
    AllocByte, Allocation, CallerMemory, CaptureInput, EvalConfig, FaultKind, IntWidth, Mutability,
    Outcome, ProbeConfig, Program, PtrVal, ScalarVal, Statement, TargetEndian, TerminalOut, Val,
    eval_body_with_caller_mem, probe_body,
};

fn run(program: &Program, name: &str, args: &[Val], mem: &CallerMemory) -> Outcome {
    let id = program
        .bodies
        .iter()
        .position(|body| body.identity == format!("rust-path-v1::xxh3::{name}"))
        .unwrap();
    eval_body_with_caller_mem(
        program,
        id,
        args,
        mem.clone(),
        100_000,
        &EvalConfig::profile_v2(TargetEndian::Little),
    )
    .outcome
}

fn allocation(bytes: Vec<AllocByte>) -> CallerMemory {
    CallerMemory {
        allocations: vec![Allocation {
            alloc_id: 1,
            align_log2: 0,
            mutability: Mutability::Mut,
            bytes,
            live: true,
        }],
    }
}

fn returned(ret: Val, mem: &CallerMemory) -> Outcome {
    Outcome::Returned(TerminalOut::Returned { ret, caller_mem: mem.clone() })
}

fn main() {
    let file = std::env::args_os().nth(1).expect("supply capture.json");
    let text = std::fs::read_to_string(file).unwrap();
    let CaptureInput::Manifest(manifest) = CaptureInput::from_json_str(&text).unwrap() else {
        panic!("expected capture manifest");
    };
    let program = manifest.into_program();
    let neon = program.bodies.iter().any(|b| b.identity.ends_with("load_bytes_neon"));
    assert_eq!(program.bodies.len(), if neon { 41 } else { 52 });
    let probe = ProbeConfig { max_cases: 2, ..ProbeConfig::default() };
    let config = EvalConfig::profile_v2(TargetEndian::Little);
    for id in 0..program.bodies.len() {
        let report = probe_body(&program, id, &probe, &config);
        // Some internal helpers unwind on short slices.
        assert_eq!(report.returned_count + report.unwound_count, 2, "{report:?}");
    }
    let empty = CallerMemory::default();
    let x = u64::MAX;
    let y = u64::MAX - 1;
    let product = u128::from(x) * u128::from(y);
    assert_eq!(
        run(&program, "mul128_and_xor", &[Val::u64(x), Val::u64(y)], &empty),
        returned(Val::u64((product ^ (product >> 64)) as u64), &empty)
    );

    let ptr = PtrVal { alloc_id: Some(1), offset_bytes: 0, width: IntWidth::Isize };
    let loads: &[(&str, usize)] = if neon {
        &[("load_bytes_neon", 16)]
    } else {
        &[("load_bytes_avx2", 4), ("load_bytes_avx512", 8)]
    };
    let width = if neon { IntWidth::I8 } else { IntWidth::I64 };
    let lane_size = width.byte_size();
    for &(name, lanes) in loads {
        for prov in [None, Some(1)] {
            let mut bytes = vec![AllocByte::Init { byte: 0, prov: None }; lane_size * lanes];
            bytes[lane_size * lanes - 1] = AllocByte::Init { byte: 7, prov };
            let mem = allocation(bytes);
            let lane = |bits| Val::Scalar(ScalarVal::new(width, !neon, bits));
            let mut expected = vec![lane(0); lanes];
            expected[lanes - 1] = lane(7 << (8 * (lane_size - 1)));
            assert_eq!(
                run(&program, name, &[Val::Ptr(ptr)], &mem),
                returned(Val::Array(expected), &mem)
            );
        }
    }
    // An invalid input reference is UB. A shape outside the admitted
    // single-access fragment must instead report a modeling limitation.
    let size = loads[0].1 * lane_size;
    let short = allocation(vec![AllocByte::Init { byte: 0, prov: None }; size - 1]);
    let args = [Val::Ptr(ptr)];
    let name = loads[0].0;
    assert!(matches!(run(&program, name, &args, &short),
        Outcome::Fault(err) if err.kind == FaultKind::Undefined));
    let mut extra = program.clone();
    let body = extra.bodies.iter_mut().find(|b| b.identity.ends_with(name)).unwrap();
    body.blocks.last_mut().unwrap().statements.push(Statement::Nop);
    let marked = allocation(vec![AllocByte::Init { byte: 0, prov: Some(1) }; size]);
    assert!(matches!(run(&extra, name, &args, &marked),
        Outcome::Fault(err) if err.kind == FaultKind::Unsupported));

    for len in [7, 8] {
        let mem = allocation((1..=len).map(|byte| AllocByte::Init { byte, prov: None }).collect());
        let args = [Val::SlicePtr { ptr, len: len.into() }, Val::usize_val(0)];
        let expected = if len == 7 {
            Outcome::Returned(TerminalOut::Unwound { caller_mem: mem.clone() })
        } else {
            returned(Val::u64(0x0807_0605_0403_0201), &mem)
        };
        assert_eq!(run(&program, "get_u64", &args, &mem), expected);
    }

    // Values from xxh3 at 9a1ebc79 with seed 7 and ascending bytes.
    for (len, lo, wide) in [
        (0, 10464923555624353464, 157695488691811852811004479343495509791),
        (1, 3190143244639781093, 126498416424508887494129186800408576229),
        (4, 3542861812883685078, 324176264172378287705522664556945833064),
        (9, 18128665957373051907, 176334781570522198457238931759708549326),
        (17, 14861717832022778786, 165998358683283987508644650102708112649),
        (240, 8945303496753004676, 202181703016921436092300655609654594007),
        (241, 15632747632777208598, 318012265486000674563065240224541156118),
        (1025u64, 13820366156739423282, 13256277143752561457938631238202469426),
    ] {
        let mem =
            allocation((0..len).map(|i| AllocByte::Init { byte: i as u8, prov: None }).collect());
        let args = [Val::SlicePtr { ptr, len }, Val::u64(7)];
        for (width, value) in [(64, Val::u64(lo)), (128, Val::u128(wide))] {
            let expected = returned(value, &mem);
            let paths: &[&str] = if len > 240 && neon {
                &["with_seed", "large_neon"]
            } else if len > 240 {
                &["with_seed", "large_avx2", "large_avx512"]
            } else {
                &["with_seed"]
            };
            for path in paths {
                let name = format!("hash{width}_{path}");
                let outcome = run(&program, &name, &args, &mem);
                if let Outcome::Fault(fault) = &outcome {
                    panic!("{name}({len} bytes): {fault:?}");
                }
                assert_eq!(outcome, expected, "{name}({len} bytes)");
            }
        }
    }
}
