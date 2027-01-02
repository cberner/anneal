// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Schema v5 Profile-v2 ADT/heap/call IR serde parity and fail-closed tests.

use std::collections::HashSet;

use anneal_mir_eval::{eval::is_fake_ptr_metadata_local_v2, *};
use serde::{Serialize, de::DeserializeOwned};
use serde_json::{Value, json};

fn rt<T: Serialize + DeserializeOwned + PartialEq + std::fmt::Debug>(wire: Value) -> T {
    let val: T = serde_json::from_value(wire.clone()).expect("deserialize wire JSON");
    assert_eq!(serde_json::to_value(&val).expect("re-serialize"), wire);
    val
}

fn rt_s<T: Serialize + DeserializeOwned + PartialEq + std::fmt::Debug>(raw: &str) -> T {
    rt(serde_json::from_str(raw).expect("valid JSON"))
}

const U8: Ty = Ty::Int(IntTy { width: IntWidth::I8, signed: false });

fn mk_struct(id: u32, fields: Vec<Ty>) -> Ty {
    let field_offsets = (0..fields.len()).collect();
    let layout = StructLayout { id, size: fields.len(), align_log2: 0, field_offsets };
    Ty::Struct(StructTy { layout, fields, lean_id: None })
}

fn prog_of(body: Body, ver: u32) -> Program {
    let w = json!({"scope": {"kind": "crate"}, "bodies": [], "mir_profile_version": ver});
    let mut p: Program = serde_json::from_value(w).unwrap();
    p.bodies.push(body);
    p
}

fn body_of(local_tys: Vec<Ty>, statements: Vec<Statement>, terminator: Terminator) -> Body {
    let blocks = vec![Block { statements, terminator, cleanup: false }];
    Body {
        arg_count: 0,
        is_unsafe: false,
        local_tys,
        blocks,
        identity: "test::v2_ir".into(),
        ..Body::default()
    }
}

fn assert_v2_unsup(body: Body) {
    let cfg = EvalConfig::profile_v2(TargetEndian::Little);
    let tr =
        eval_body_with_caller_mem(&prog_of(body, 2), 0, &[], CallerMemory::default(), 64, &cfg);
    assert!(
        matches!(tr.outcome, Outcome::Fault(ref f) if f.kind == FaultKind::Unsupported),
        "{:?}",
        tr.outcome
    );
}

#[test]
fn ty_adt_heap_and_rec_serde_predicates_and_fail_closed() {
    let u8_j = json!({"kind": "int", "width": "i8", "signed": false});
    let st: Ty = rt(
        json!({"kind":"struct","layout":{"id":11,"size":2,"align_log2":0,"field_offsets":[0,1]},"fields":[u8_j,{"kind":"bool"}]}),
    );
    let vec_u8: Ty = rt(json!({"kind": "vec", "elem": u8_j}));
    let box_sl: Ty = rt(json!({"kind": "box", "pointee": {"kind": "slice", "elem": u8_j}}));
    let rec: Ty = rt(
        json!({"kind":"rec_adt","id":7,"defn":{"kind":"struct","layout":{"id":7,"size":8,"align_log2":3,"field_offsets":[0]},"fields":[{"kind":"box","pointee":{"kind":"rec_self","id":7}}]}}),
    );
    let rec_self: Ty = rt_s(r#"{"kind":"rec_self","id":7}"#);
    let max = u128::MAX.to_string();
    let encs = [
        json!({"kind":"single"}),
        json!({"kind":"direct"}),
        json!({"kind":"niche","untagged":1,"first":0,"last":0,"start":max}),
    ];
    let enums: Vec<Ty> = encs.into_iter().enumerate().map(|(i, enc)| {
        let v0 = json!({"kind":"struct","layout":{"id":30,"size":16,"align_log2":4,"field_offsets":[]},"fields":[]});
        let v1 = json!({"kind":"struct","layout":{"id":31,"size":16,"align_log2":4,"field_offsets":[0]},"fields":[u8_j]});
        let lay = json!({"id":20+i,"size":16,"align_log2":4,"discr":{"width":"i128","signed":false},"discriminants":["0",max],"tag_offset":0,"tag":{"width":"i128","signed":false},"tag_valid_start":"0","tag_valid_end":max,"encoding":enc});
        rt(json!({"kind": "adt_enum", "layout": lay, "local": i == 1, "variants": [v0, v1]}))
    }).collect();

    let nz_u32: Ty = rt(json!({"kind": "non_zero", "width": "i32", "signed": false}));
    let f32_ty: Ty = rt(json!({"kind": "float", "width": "f32"}));
    let f64_ty: Ty = rt(json!({"kind": "float", "width": "f64"}));

    let all = [&st, &vec_u8, &box_sl, &rec, &rec_self, &enums[2], &nz_u32, &f32_ty, &f64_ty];
    let lays = [
        Some(LayoutData { size: 2, align_log2: 0 }),
        Some(LayoutData { size: 24, align_log2: 3 }),
        Some(LayoutData { size: 16, align_log2: 3 }),
        Some(LayoutData { size: 8, align_log2: 3 }),
        None,
        // Its tag covers bytes that the untagged variant leaves uninitialized.
        None,
        Some(LayoutData { size: 4, align_log2: 2 }),
        Some(LayoutData { size: 4, align_log2: 2 }),
        Some(LayoutData { size: 8, align_log2: 3 }),
    ];
    assert_eq!(all.into_iter().cloned().collect::<HashSet<Ty>>().len(), all.len());
    let cfg = EvalConfig::profile_v2(TargetEndian::Little);
    for (&ty, want_lay) in all.iter().zip(lays) {
        assert_eq!(layout_of_ty(ty, true), want_lay, "{ty:?}");
        let err = eval_const_lit(ty, &ConstLit::ZeroSized).unwrap_err();
        assert_eq!(err.kind, FaultKind::Unsupported);
        let b = body_of(vec![Ty::Unit, ty.clone()], vec![], Terminator::Ret);
        let rep = probe_body(&prog_of(b.clone(), 2), 0, &ProbeConfig::default(), &cfg);
        // `RecSelf` stands for the type that encloses it.
        let modeled = !matches!(ty, Ty::RecSelf { .. });
        assert_eq!(rep.unsupported_count, usize::from(!modeled), "{ty:?}");
        if !modeled {
            assert_v2_unsup(b);
        }
    }

    let ref_u8 = Ty::Ref { mutability: Mutability::Shared, pointee: Box::new(U8) };
    let ptr_u8 = Ty::RawPtr { mutability: Mutability::Shared, pointee: Box::new(U8) };
    assert!(st.is_retag_noop() && vec_u8.is_retag_noop() && enums[0].is_retag_noop());
    assert!(nz_u32.is_retag_noop() && f32_ty.is_retag_noop() && f64_ty.is_retag_noop());
    assert!(!box_sl.is_retag_noop() && !rec.is_retag_noop() && !rec_self.is_retag_noop());
    assert!(!mk_struct(1, vec![ref_u8]).is_retag_noop() && !mk_struct(2, vec![Ty::Str]).is_sized());
    assert!(all.into_iter().all(Ty::is_sized));
    assert!(!st.has_ref_v2() && vec_u8.has_ref_v2() && box_sl.has_ref_v2() && rec.has_ref_v2());
    assert!(!nz_u32.has_ref_v2() && !f32_ty.has_ref_v2() && !f64_ty.has_ref_v2());
    assert!(!rec_self.has_ref_v2() && mk_struct(3, vec![vec_u8]).has_ref_v2());
    assert!(!st.has_raw_ptr_v2() && !rec_self.has_raw_ptr_v2());
    assert!(!nz_u32.has_raw_ptr_v2() && !f32_ty.has_raw_ptr_v2() && !f64_ty.has_raw_ptr_v2());
    assert!(Ty::Vec { elem: Box::new(ptr_u8.clone()) }.has_raw_ptr_v2());
    assert!(Ty::Box { pointee: Box::new(ptr_u8.clone()) }.has_raw_ptr_v2());
    assert!(mk_struct(4, vec![ptr_u8]).has_raw_ptr_v2());

    let ovf = Ty::OverflowPair(IntTy { width: IntWidth::I8, signed: false });
    let tup = Ty::Tuple { fields: vec![U8, Ty::Bool] };
    assert!(mk_struct(5, vec![ovf.clone()]).structural_eq(&mk_struct(5, vec![tup.clone()])));
    assert!(Ty::Vec { elem: Box::new(ovf) }.structural_eq(&Ty::Vec { elem: Box::new(tup) }));
    let Ty::AdtEnum(mut flipped) = enums[1].clone() else { unreachable!() };
    flipped.local = !flipped.local;
    assert!(enums[1].structural_eq(&Ty::AdtEnum(flipped)));
}

#[test]
fn rvalue_cast_stmt_term_core_calls_round_trip_and_fail_closed() {
    let u8_j = json!({"kind": "int", "width": "i8", "signed": false});
    let ity = json!({"width": "i32", "signed": false});
    let _: [CastKind; 3] = rt_s(r#"["box_as_raw_ptr","box_as_ref","transmute"]"#);
    for raw in [
        r#"{"kind":"place_mention_place","place":{"local":0,"projection":[{"kind":"deref"}]}}"#,
        r#"{"kind":"assign","local":0,"value":{"kind":"cast","cast_kind":"box_as_raw_ptr","operand":{"kind":"constant","ty":{"kind":"int","width":"i8","signed":false},"lit":{"kind":"scalar","bits":"0"}},"ty":{"kind":"unit"}}}"#,
        r#"{"kind":"assign","local":0,"value":{"kind":"cast","cast_kind":"box_as_ref","operand":{"kind":"constant","ty":{"kind":"int","width":"i8","signed":false},"lit":{"kind":"scalar","bits":"0"}},"ty":{"kind":"unit"}}}"#,
        r#"{"kind":"assign","local":0,"value":{"kind":"cast","cast_kind":"transmute","operand":{"kind":"constant","ty":{"kind":"int","width":"i32","signed":false},"lit":{"kind":"scalar","bits":"0"}},"ty":{"kind":"float","width":"f32"}}}"#,
        r#"{"kind":"assign","local":0,"value":{"kind":"aggregate_struct","ty":{"kind":"unit"},"fields":[]}}"#,
        r#"{"kind":"assign","local":0,"value":{"kind":"aggregate_ordering","tag_bits":255}}"#,
        r#"{"kind":"assign","local":0,"value":{"kind":"aggregate_adt_enum","ty":{"kind":"unit"},"variant_idx":1,"fields":[]}}"#,
    ] {
        assert_v2_unsup(body_of(vec![Ty::Unit], vec![rt_s(raw)], Terminator::Ret));
    }

    for raw in [
        r#"{"kind":"call_ne","eq_callee":2,"args":[],"dst":0,"target":1,"unwind":"continue"}"#,
        r#"{"kind":"call_via","via":{"kind":"bound_map"},"callee":1,"args":[],"dst":0,"target":1,"unwind":"unreachable"}"#,
        r#"{"kind":"call_via","via":{"kind":"mapped_sum"},"callee":1,"args":[],"dst":0,"target":1,"unwind":"continue"}"#,
        r#"{"kind":"call_via","via":{"kind":"map_next"},"callee":1,"args":[],"dst":0,"target":1,"unwind":"continue"}"#,
        r#"{"kind":"call_via","via":{"kind":"chain_next","inserted":2},"callee":1,"args":[],"dst":0,"target":1,"unwind":"continue"}"#,
        r#"{"kind":"call_via","via":{"kind":"collect_map"},"callee":1,"args":[],"dst":0,"target":1,"unwind":"continue"}"#,
        r#"{"kind":"call_via","via":{"kind":"extend_map"},"callee":1,"args":[],"dst":0,"target":1,"unwind":"continue"}"#,
        r#"{"kind":"call_via","via":{"kind":"prefix_count"},"callee":1,"args":[],"dst":0,"target":1,"unwind":"continue"}"#,
        r#"{"kind":"call_via","via":{"kind":"option_none_or"},"callee":1,"args":[],"dst":0,"target":1,"unwind":"continue"}"#,
        r#"{"kind":"call_via","via":{"kind":"result_and_then"},"callee":1,"args":[],"dst":0,"target":1,"unwind":"continue"}"#,
        r#"{"kind":"call_via","via":{"kind":"result_inspect_err"},"callee":1,"args":[],"dst":0,"target":1,"unwind":"continue"}"#,
        r#"{"kind":"call_via","via":{"kind":"option_insert_with"},"callee":1,"args":[],"dst":0,"target":1,"unwind":"continue"}"#,
        r#"{"kind":"call_via","via":{"kind":"path_collect","mapper":7,"identity":"convert"},"callee":1,"args":[],"dst":0,"target":1,"unwind":"continue"}"#,
        r#"{"kind":"call_via","via":{"kind":"option_map_or"},"callee":1,"args":[],"dst":0,"target":1,"unwind":"continue"}"#,
        r#"{"kind":"call_via","via":{"kind":"ref_partial_eq","negate":true},"callee":3,"args":[],"dst":0,"target":1,"unwind":"terminate"}"#,
        r#"{"kind":"call_via","via":{"kind":"box_clone","pointee":{"kind":"bool"}},"callee":4,"args":[],"dst":0,"target":null,"unwind":"unreachable"}"#,
        r#"{"kind":"call_via","via":{"kind":"partial_ord","greater":false,"or_equal":true},"callee":5,"args":[],"dst":0,"target":1,"unwind":"continue"}"#,
        r#"{"kind":"drop","place":{"local":0,"projection":[]},"target":2,"unwind":"continue"}"#,
        r#"{"kind":"core_call","op":{"kind":"mem_size_of","ty":{"kind":"int","width":"i8","signed":false}},"args":[],"dst":{"local":0,"projection":[]},"target":0,"unwind":"continue"}"#,
        r#"{"kind":"core_call","op":{"kind":"vec_new","elem":{"kind":"int","width":"i8","signed":false}},"args":[],"dst":{"local":0,"projection":[]},"target":0,"unwind":"continue"}"#,
        r#"{"kind":"core_call","op":{"kind":"str_as_bytes"},"args":[],"dst":{"local":0,"projection":[]},"target":0,"unwind":"continue"}"#,
    ] {
        let b = body_of(vec![Ty::Unit], vec![], rt_s(raw));
        assert_v2_unsup(b.clone());
        let v1 = eval_body(&prog_of(b, 1), 0, &[], 16);
        assert!(matches!(v1.outcome, Outcome::Fault(ref f) if f.kind == FaultKind::Unsupported));
    }
    let alias: Terminator = serde_json::from_str(r#"{"kind":"call_ne","eq_callee":0,"args":[],"dst_local":5,"target":1,"unwind":"continue"}"#).unwrap();
    assert!(matches!(alias, Terminator::CallNe { dst_local: 5, .. }));

    let mut ops: Vec<Value> = "slice_get_unchecked_range slice_get_unchecked_index str_as_bytes vec_len vec_push vec_push_path vec_resize vec_extend_from_slice vec_index vec_index_mut vec_deref vec_deref_mut vec_reserve box_from_vec box_deref box_deref_mut box_clone slice_iter slice_into_iter slice_enumerate slice_zip slice_chunks_exact slice_next range_inclusive_new range_rev range_into_iter range_next"
        .split_whitespace().map(|k| json!({"kind": k})).collect();
    let num = "num_next_multiple_of num_div_ceil num_checked_shl num_count_ones num_trailing_zeros num_next_power_of_two num_is_power_of_two non_zero_get non_zero_new non_zero_new_unchecked num_overflowing_mul";
    ops.extend(num.split_whitespace().map(|k| json!({"kind": k, "width": "i32", "signed": false})));
    for k in ["mem_size_of", "mem_zeroed", "default_val", "scalar_clone", "partial_eq_ne"] {
        ops.push(json!({"kind": k, "ty": u8_j}));
    }
    ops.push(json!({"kind": "x86_detect", "feature": "avx512f"}));
    for k in ["x86_mul_epu32", "x86_set1_epi32", "x86_set_epi64"] {
        ops.push(json!({"kind": k, "ty": u8_j}));
    }
    for k in ["x86_srli_epi64", "x86_slli_epi64", "x86_shuffle_epi32"] {
        ops.push(json!({"kind": k, "ty": u8_j, "imm": 7}));
    }
    for k in ["try_branch_result", "from_residual_result"] {
        ops.push(json!({"kind": k, "ok": u8_j, "err": {"kind": "bool"}}));
    }
    ops.push(json!({"kind": "slice_map"}));
    ops.push(json!({"kind": "slice_take_while"}));
    ops.push(json!({"kind": "borrow_key"}));
    ops.push(json!({"kind": "range_full_bound"}));
    ops.push(json!({"kind": "range_key_bound", "end": false}));
    ops.push(json!({"kind": "bound_as_ref"}));
    ops.push(json!({"kind": "bound_map_bytes"}));
    ops.push(json!({"kind": "arc_as_bytes"}));
    ops.push(json!({"kind": "arc_clone_bytes"}));
    ops.push(json!({"kind": "slice_to_vec_bytes"}));
    ops.push(json!({"kind": "iter_chain"}));
    ops.push(json!({"kind": "range_is_empty"}));
    ops.push(json!({"kind": "option_or_range"}));
    ops.push(json!({"kind": "option_eq_word_ref"}));
    for kind in [
        "result_map_some",
        "bool_then_some",
        "vec_is_empty",
        "vec_clear_word",
        "vec_take_word",
        "slice_first_word",
        "slice_reverse_word",
        "option_gt_word_ref",
    ] {
        ops.push(json!({"kind": kind}));
    }
    ops.push(json!({"kind": "deque_extend"}));
    ops.push(json!({"kind": "deque_push_front"}));
    ops.push(json!({"kind": "deque_reserve"}));
    ops.push(json!({"kind": "deque_len"}));
    ops.push(json!({"kind": "vec_extend_move"}));
    ops.push(json!({"kind": "option_map_to_vec"}));
    ops.push(json!({"kind": "vec_into_iter_next_back"}));
    ops.push(json!({"kind": "vec_into_iter_rev"}));
    ops.push(json!({"kind": "option_vec_as_deref"}));
    ops.push(json!({"kind": "option_clone_vec"}));
    ops.push(json!({"kind": "slice_last_mut"}));
    ops.push(json!({"kind": "vec_pop"}));
    ops.push(json!({"kind": "slice_to_vec_usize"}));
    ops.push(json!({"kind": "option_expect", "inner": u8_j}));
    ops.push(json!({"kind": "option_fallback", "use_default": false}));
    ops.push(json!({"kind": "option_borrow", "mutability": "shared", "inner": u8_j}));
    for k in ["try_branch_option", "from_residual_option"] {
        ops.push(json!({"kind": k, "inner": u8_j}));
    }
    for k in ["vec_new", "vec_with_capacity"] {
        ops.push(json!({"kind": k, "elem": u8_j}));
    }
    ops.extend([
        json!({"kind": "mem_size_of_val", "pointee": u8_j}),
        json!({"kind": "ptr_cast", "mutability": "shared"}),
        json!({"kind": "ref_int_partial_eq", "int_ty": ity, "is_ne": true}),
        json!({"kind": "ref_int_ord_cmp", "int_ty": ity}),
        json!({"kind": "unit_partial_eq", "is_ne": false}),
        json!({"kind": "non_null_new_unchecked", "pointee": u8_j}),
        json!({"kind": "int_from_le_bytes", "int_ty": ity}),
        json!({"kind": "int_to_be_bytes", "int_ty": ity}),
        json!({"kind": "int_from_be_bytes", "int_ty": ity}),
        json!({"kind": "int_to_ne_bytes", "int_ty": ity}),
        json!({"kind": "int_from_ne_bytes", "int_ty": ity}),
        json!({"kind": "int_from", "src": ity, "dst": {"width": "i64", "signed": true}}),
        json!({"kind": "int_try_from", "src": ity, "dst": {"width": "i8", "signed": true}}),
        json!({"kind": "result_unwrap", "ok_ty": u8_j, "err_ty": u8_j}),
        json!({"kind": "slice_first_chunk", "elem": u8_j, "len": 8}),
        json!({"kind": "slice_last_chunk", "elem": u8_j, "len": 8}),
        json!({"kind": "slice_as_chunks", "elem": u8_j, "len": 8}),
        json!({"kind": "slice_as_chunks_mut", "elem": u8_j, "len": 8}),
        json!({"kind": "slice_get", "elem": u8_j}),
        json!({"kind": "slice_last", "elem": u8_j}),
        json!({"kind": "slice_copy_from_slice", "elem": u8_j}),
        json!({"kind": "slice_index_range_to", "elem": u8_j, "mutability": "shared"}),
        json!({"kind": "array_ref_try_from_slice", "elem": u8_j, "len": 8}),
        json!({"kind": "array_try_from_slice", "elem": u8_j, "len": 8}),
        json!({"kind": "box_new", "pointee": u8_j}),
    ]);
    for wire in ops {
        let _: CoreCallOp = rt(wire);
    }

    let mk = |s: &str, t: &str| -> Body {
        serde_json::from_str(&format!(
            r#"{{"arg_count":1,"is_unsafe":false,"identity":"test::fake","local_tys":[{{"kind":"int","width":"isize","signed":false}},{{"kind":"ref","mutability":"shared","pointee":{{"kind":"slice","elem":{{"kind":"int","width":"i8","signed":false}}}}}},{{"kind":"raw_ptr","mutability":"shared","pointee":{{"kind":"slice","elem":{{"kind":"int","width":"i8","signed":false}}}}}}],"blocks":[{{"statements":[{{"kind":"assign","local":2,"value":{{"kind":"fake_address_of","place":{{"local":1,"projection":[{{"kind":"deref"}}]}}}}}},{{"kind":"assign","local":0,"value":{{"kind":"unary","op":"ptr_metadata","operand":{{"kind":"copy","local":2}}}}}},{s}],"terminator":{t}}}]}}"#
        )).unwrap()
    };
    let (nop, ret) = (r#"{"kind":"nop"}"#, r#"{"kind":"ret"}"#);
    let pm = r#"{"kind":"place_mention_place","place":{"local":2,"projection":[]}}"#;
    let dr =
        r#"{"kind":"drop","place":{"local":2,"projection":[]},"target":0,"unwind":"continue"}"#;
    assert!(is_fake_ptr_metadata_local_v2(&mk(nop, ret), 2));
    assert!(
        !is_fake_ptr_metadata_local_v2(&mk(pm, ret), 2)
            && !is_fake_ptr_metadata_local_v2(&mk(nop, dr), 2)
    );
}

#[test]
fn manifest_extra_v5_metadata_and_external_stub_decode_and_fail_closed() {
    let mut raw: Value =
        serde_json::from_str(include_str!("fixtures/schema_v5_golden.json")).unwrap();
    raw["configuration"]["allowed_unstable_features"] = json!(["raw_ref_op"]);
    raw["configuration"]["assumed_stubs"] = json!(["crate::ext_stub"]);
    raw["census"][0]["excluded_by"] = json!("core::fmt::Debug");
    raw["census"][0]["assumed_stub_reason"] = json!("external contract");
    raw["program"]["scope"] = json!({"kind": "crate", "excluded_traits": ["core::fmt::Debug"]});
    raw["program"]["bodies"].as_array_mut().unwrap().push(json!({"arg_count":0,"is_unsafe":false,"local_tys":[{"kind":"unit"}],"blocks":[],"identity":"rust-path-v1::ext_stub","is_external":true}));
    let inp = CaptureInput::from_json_str(&raw.to_string()).expect("decode manifest");
    assert_eq!(inp.manifest().expect("manifest").program.scope, Scope::Crate);
    assert_v2_unsup(inp.into_program().bodies.pop().unwrap());
}

#[test]
fn x86_requirement_round_trips_and_gates_calls() {
    let wire = |feature: Option<&[&str]>| {
        let mut body = json!({"arg_count": 0, "is_unsafe": false, "local_tys": [{"kind": "unit"}],
            "blocks": [{"statements": [], "terminator": {"kind": "ret"}}], "identity": "test::f"});
        if let Some(feature) = feature {
            body["target_feature"] = json!(feature);
        }
        body
    };
    for feature in [None, Some(&["avx2"][..]), Some(&["avx512bw", "avx512f", "sse4.1"])] {
        let _: Body = rt(wire(feature));
    }
    assert!(serde_json::from_value::<Body>(wire(Some(&["avx2", "unknown"]))).is_err());

    for (caller, callee, ok) in [
        (None, None, true),
        (None, Some(&["sse2"][..]), true),
        (None, Some(&["avx2"]), false),
        (Some(&["avx2"][..]), Some(&["avx2"]), true),
        (Some(&["avx512f"]), Some(&["avx2"]), true),
        (Some(&["avx2"]), Some(&["avx512f"]), false),
        (Some(&["avx2"]), Some(&["avx2", "bmi1"]), false),
        (Some(&["avx512bw", "bmi1"]), Some(&["avx2", "bmi1"]), true),
    ] {
        let mut body = wire(caller);
        body["identity"] = json!("test::caller");
        body["blocks"] = json!([
            {"statements": [], "terminator": {"kind": "call", "callee": 1, "args": [], "dst": 0,
                "target": 1, "unwind": "continue"}},
            {"statements": [], "terminator": {"kind": "ret"}},
        ]);
        let mut p = prog_of(serde_json::from_value(body).unwrap(), 1);
        p.bodies.push(serde_json::from_value(wire(callee)).unwrap());
        let outcome = eval_body(&p, 0, &[], 16).outcome;
        assert_eq!(
            matches!(outcome, Outcome::Returned(_)),
            ok,
            "{caller:?} -> {callee:?}: {outcome:?}"
        );
        if !ok {
            assert!(matches!(outcome, Outcome::Fault(ref f) if f.kind == FaultKind::Unsupported));
        }
    }
}

/// Every operation of `CoreCallOp` in the capture schema, by the fields it
/// carries. The names are those that `anneal-rustc-capture` writes.
#[test]
fn every_core_call_op_round_trips() {
    const PLAIN: &str = "slice_len slice_get_unchecked_range_to slice_get_unchecked_range_from \
        slice_get_unchecked_range slice_get_unchecked_index str_as_bytes fmt_write_str \
        usize_unchecked_sub slice_iter slice_into_iter slice_enumerate slice_zip slice_map slice_take_while \
        slice_chunks_exact slice_next range_inclusive_new range_rev range_into_iter range_next \
        result_map_some bool_then_some vec_is_empty vec_clear_word vec_take_word \
        slice_first_word slice_reverse_word option_gt_word_ref \
        vec_len vec_push vec_push_path vec_resize vec_extend_from_slice vec_index vec_index_mut vec_deref \
        borrow_key range_full_bound bound_as_ref bound_map_bytes arc_as_bytes arc_clone_bytes \
        slice_to_vec_bytes iter_chain range_is_empty option_or_range \
        option_eq_word_ref deque_extend deque_push_front deque_reserve deque_len \
        vec_extend_move option_map_to_vec \
        vec_into_iter_next_back vec_into_iter_rev option_vec_as_deref \
        option_clone_vec slice_last_mut vec_pop slice_to_vec_usize vec_deref_mut \
        vec_reserve box_from_vec box_deref box_deref_mut box_clone atomic_fence \
        array_as_slice slice_as_ref_bytes cow_as_bytes cow_clone cow_from_slice \
        cow_from_vec cow_identity cow_into_owned arc_service_ref vec_index_full \
        str_to_string string_as_str vec_into_iter vec_into_iter_next \
        vec_collect_owned slice_take range_len range_clone slice_windows \
        vec_index_range \
        atomic_compiler_fence spin_loop panic_abort neon_detect neon_reinterpret_u64_u8 \
        neon_reinterpret_u32_u8 neon_uzp1_u32 neon_uzp2_u32 neon_get_low_u32 \
        neon_movn_u64 neon_mull_u32 neon_mlal_u32 neon_mlal_high_u32";
    const ON_INT: &str = "num_midpoint num_is_multiple_of num_next_multiple_of num_div_ceil num_checked_add \
        num_checked_mul num_checked_sub num_checked_shl num_saturating_add num_saturating_sub \
        num_saturating_mul num_wrapping_shl num_wrapping_shr num_rotate_left num_rotate_right \
        num_leading_zeros num_count_ones num_trailing_zeros num_count_zeros num_swap_bytes \
        num_reverse_bits num_to_le num_from_le num_to_be num_from_be num_next_power_of_two \
        num_is_power_of_two non_zero_get non_zero_new non_zero_new_unchecked num_overflowing_add \
        num_overflowing_sub num_overflowing_mul cmp_min cmp_max cmp_clamp";
    const TY: &str = "mem_replace mem_swap manually_drop_new manually_drop_into_inner \
        maybe_uninit_uninit maybe_uninit_new maybe_uninit_zeroed maybe_uninit_write \
        maybe_uninit_as_ptr maybe_uninit_as_mut_ptr maybe_uninit_assume_init \
        maybe_uninit_assume_init_read maybe_uninit_assume_init_ref maybe_uninit_assume_init_mut \
        mem_size_of mem_zeroed simd_splat simd_from_array simd_to_array x86_mul_epu32 \
        x86_set1_epi32 x86_set_epi64 simd_add simd_sub simd_mul simd_div simd_rem simd_shl \
        simd_shr simd_and simd_or simd_xor simd_eq simd_ne simd_lt simd_le simd_gt simd_ge \
        default_val scalar_clone ptr_write_unaligned ptr_write ptr_swap partial_eq_ne neon_ld1 \
        neon_st1";
    const ELEM: &str = "slice_last slice_get slice_get_range slice_copy_within \
        slice_copy_from_slice slice_is_empty \
        ptr_copy_from_nonoverlapping ptr_copy_from slice_as_ptr slice_as_mut_ptr \
        slice_from_raw_parts slice_from_raw_parts_mut vec_new vec_with_capacity";
    const ELEM_LEN: &str = "slice_as_chunks_mut slice_first_chunk slice_last_chunk \
        slice_as_chunks array_ref_try_from_slice array_try_from_slice array_eq";
    const INNER: &str = "option_is_some option_is_none option_take option_unwrap option_expect \
        try_branch_option from_residual_option unsafe_cell_new unsafe_cell_get \
        unsafe_cell_raw_get unsafe_cell_get_mut unsafe_cell_into_inner cell_new cell_as_ptr \
        cell_get cell_set cell_replace cell_get_mut cell_into_inner atomic_new atomic_load \
        atomic_store atomic_swap atomic_compare_exchange atomic_compare_exchange_weak \
        atomic_fetch_add atomic_fetch_sub atomic_fetch_and atomic_fetch_or atomic_fetch_xor \
        atomic_fetch_max atomic_fetch_min atomic_as_ptr atomic_get_mut atomic_into_inner";
    const INT_TY: &str = "ref_int_ord_cmp int_to_le_bytes int_from_le_bytes int_to_be_bytes \
        int_from_be_bytes int_to_ne_bytes int_from_ne_bytes";
    const MUT_POINTEE: &str = "ptr_add ptr_offset ptr_sub ptr_wrapping_offset ptr_wrapping_add \
        ptr_wrapping_sub ptr_byte_offset ptr_byte_add ptr_byte_sub ptr_wrapping_byte_offset \
        ptr_wrapping_byte_add ptr_wrapping_byte_sub ptr_is_null ptr_null ptr_is_aligned";
    const MUT_ELEM: &str = "slice_index_range slice_index_range_from slice_index_range_to \
        slice_split_at ptr_slice_from_raw_parts vec_as_ptr";

    let int = json!({ "width": "i16", "signed": true });
    let ty = json!({ "kind": "int", "width": "i8", "signed": false });
    let groups = [
        (PLAIN, json!({})),
        (ON_INT, int.clone()),
        (TY, json!({ "ty": ty })),
        (ELEM, json!({ "elem": ty })),
        (ELEM_LEN, json!({ "elem": ty, "len": 4 })),
        ("slice_sort_by_key", json!({ "path": [1, 0] })),
        (INNER, json!({ "inner": ty })),
        (INT_TY, json!({ "int_ty": int })),
        (MUT_POINTEE, json!({ "mutability": "mut", "pointee": ty })),
        (MUT_ELEM, json!({ "mutability": "shared", "elem": ty })),
        ("ptr_copy_nonoverlapping ptr_copy", json!({ "src_mutability": "shared", "elem": ty })),
        ("ptr_read_unaligned ptr_read", json!({ "mutability": "shared", "ty": ty })),
        ("manually_drop_deref", json!({ "mutability": "mut", "ty": ty })),
        ("x86_srli_epi64 x86_slli_epi64 x86_shuffle_epi32", json!({ "ty": ty, "imm": 47 })),
        (
            "mem_size_of_val mem_align_of_val non_null_new_unchecked box_new",
            json!({ "pointee": ty }),
        ),
        ("result_unwrap result_is_ok result_is_err", json!({ "ok_ty": ty, "err_ty": ty })),
        ("try_branch_result from_residual_result", json!({ "ok": ty, "err": ty })),
        ("int_from int_try_from", json!({ "src": int, "dst": int })),
        ("ref_int_partial_eq", json!({ "int_ty": int, "is_ne": true })),
        ("range_key_bound", json!({ "end": true })),
        ("unit_partial_eq ordering_eq", json!({ "is_ne": true })),
        ("byte_slice_cmp", json!({ "op": "lt", "by_ref": false })),
        ("ordering_test", json!({ "op": "lt" })),
        ("x86_detect", json!({ "feature": "sse4.1" })),
        ("neon_shrn_u64 neon_ext_u64 neon_shr_u64 neon_shl_u64", json!({ "imm": 1 })),
        ("option_borrow", json!({ "mutability": "shared", "inner": ty })),
        ("option_fallback", json!({ "use_default": true })),
        ("ptr_cast", json!({ "mutability": "mut" })),
    ];
    let mut seen = HashSet::new();
    for (kinds, fields) in groups {
        for kind in kinds.split_whitespace() {
            let mut wire = fields.clone();
            wire["kind"] = json!(kind);
            assert!(seen.insert(rt::<CoreCallOp>(wire)), "{kind} parses like another operation");
        }
    }
    const ITERATOR: &str = "size_hint slice_next_back slice_nth array_into_iter array_next \
        vec_into_iter vec_next vec_drain drain_next drain_drop";
    for op in ITERATOR.split_whitespace() {
        let wire = json!({ "kind": "iterator", "op": { "kind": op } });
        assert!(seen.insert(rt::<CoreCallOp>(wire)), "{op} parses like another operation");
    }
    // Operations that share one kind, by the operation that they carry.
    let families = [
        ("slice", "swap reverse", json!({ "elem": ty })),
        ("slice", "binary_search", int.clone()),
        ("structural", "clone", json!({ "ty": ty, "copies": true })),
        ("structural", "cmp", json!({ "ty": ty })),
        ("structural", "eq", json!({ "ty": ty, "is_ne": false })),
        ("vec", "is_empty clear truncate pop insert remove swap_remove extend_vec", json!({})),
        ("vec", "index_range", json!({ "mutability": "mut" })),
        ("vec", "from_elem", json!({ "elem": ty, "copies": true, "zeroes": false })),
        ("vec", "from_slice", json!({ "elem": ty, "copies": false })),
        ("vec", "mem_take", json!({ "ty": ty })),
        ("btree_set", "new len contains insert", json!({ "elem": ty })),
        ("x86", "set1_epi8 shuffle_epi8", json!({ "vector": "m128i" })),
        (
            "x86",
            "mm256_andnot_si256 mm256_cmpeq_epi8 mm512_broadcast_i32x4 mm512_maskz_mov_epi8 \
             mm512_maskz_loadu_epi8 mm512_mask_storeu_epi8 bextr2_u32",
            json!({}),
        ),
        ("x86", "mm512_gf2p8affine_epi64_epi8", json!({ "imm": 1 })),
    ];
    for (family, kinds, fields) in families {
        for kind in kinds.split_whitespace() {
            let mut op = fields.clone();
            op["kind"] = json!(kind);
            let wire = json!({ "kind": family, "op": op });
            assert!(seen.insert(rt::<CoreCallOp>(wire)), "{family}::{kind} is not distinct");
        }
    }
    assert_eq!(seen.len(), 342);
    assert!(serde_json::from_value::<CoreCallOp>(json!({ "kind": "slice_sort" })).is_err());
}

/// The types, rvalues and terminators of unions, function pointers, trait
/// objects and cells.
#[test]
fn indirect_and_shared_constructs_round_trip() {
    let u8_j = json!({ "kind": "int", "width": "i8", "signed": false });
    let layout = json!({ "id": 5, "size": 1, "align_log2": 0, "field_offsets": [0, 0] });
    let union_j =
        json!({ "kind": "union", "layout": layout, "fields": [u8_j, { "kind": "bool" }] });
    let fn_ptr_j = json!({ "kind": "fn_ptr", "id": 4 });
    for wire in [
        union_j.clone(),
        fn_ptr_j.clone(),
        json!({ "kind": "fn_def", "id": 3 }),
        json!({ "kind": "dyn_metadata", "trait_id": 2 }),
        json!({ "kind": "unsafe_cell", "inner": u8_j }),
        json!({ "kind": "atomic", "inner": u8_j }),
    ] {
        let _: Ty = rt(wire);
    }
    // Neither has a statically known size, so no local has the type.
    for wire in [json!({ "kind": "fmt_formatter" }), json!({ "kind": "dyn_trait", "trait_id": 2 })]
    {
        assert_v2_unsup(body_of(vec![Ty::Unit, rt(wire)], vec![], Terminator::Ret));
    }

    let copy = |local: u32| json!({ "kind": "copy", "local": local });
    for wire in [
        json!({ "kind": "aggregate_union", "union_ty": union_j, "field_idx": 1, "val": copy(1) }),
        json!({
            "kind": "aggregate_raw_ptr", "pointee_ty": { "kind": "slice", "elem": u8_j },
            "mutability": "mut", "data_ptr": copy(1), "meta": copy(1),
        }),
        json!({ "kind": "reify_fn_ptr", "callee": 0, "operand": copy(1), "ty": fn_ptr_j }),
    ] {
        let _: Rvalue = rt(wire);
    }
    let terminators = [
        ("vtable_call", json!({ "trait_id": 2, "slot_idx": 3 })),
        ("call_indirect", json!({ "abi": { "kind": "c", "unwind": false }, "func": copy(1) })),
    ];
    for (kind, fields) in terminators {
        let mut wire = json!({
            "kind": kind, "args": [copy(1)], "dst": 0, "target": 0, "unwind": "continue",
        });
        wire.as_object_mut().unwrap().extend(fields.as_object().unwrap().clone());
        let _: Terminator = rt(wire);
    }
}
