// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Expansion of bodies that no command line and no source text produces.
//! `tests/rustc-capture/tests/ops/library_bodies.rs` covers the rest.

use std::collections::{BTreeSet, HashMap, HashSet};

use rustc_hir::{self as hir, intravisit};
use rustc_middle::mir::{StatementKind, TerminatorKind};
use rustc_session::config::Input;
use rustc_span::{DUMMY_SP, Symbol, def_id::DefIndex, edition::Edition};

use super::*;
use crate::{
    capture::FeaturePolicy::Normal,
    extract::{enter_stub_scope, extract_body_with_aliasing, types, with_aliasing_mode},
    family::lower::tests::{run_unit_tcx_on, run_unit_tcx_with},
};

/// The body of a function that makes one library call, in block 0.
const ONE_CALL: &str = "pub fn f(_x: &mut bool, o: Option<Vec<u8>>) -> bool { o.is_none() }";

/// Run `f` on the unoptimized MIR of the function `f` of `src`.
fn with_body(src: &str, f: impl for<'tcx> FnOnce(TyCtxt<'tcx>, mir::Body<'tcx>) + Send) {
    with_configured_body(src, |_| {}, f);
}

/// [`with_body`] with further options of the compiler.
fn with_configured_body(
    src: &str,
    more: impl FnOnce(&mut rustc_session::config::Options),
    f: impl for<'tcx> FnOnce(TyCtxt<'tcx>, mir::Body<'tcx>) + Send,
) {
    with_crate(src, more, |tcx| {
        let mut items = tcx.hir_crate_items(()).definitions();
        let def = items.find(|d| tcx.def_path_str(d.to_def_id()) == "f").unwrap();
        let body = tcx.mir_drops_elaborated_and_const_checked(def).borrow().clone();
        f(tcx, body);
    });
}

/// Run `f` on the crate `src` in the default mode. The compiler can read the
/// source of the library, as one from the command line can.
fn with_crate(
    src: &str,
    more: impl FnOnce(&mut rustc_session::config::Options),
    f: impl for<'tcx> FnOnce(TyCtxt<'tcx>) + Send,
) {
    let configure = |opts: &mut rustc_session::config::Options| {
        opts.unstable_features = rustc_feature::UnstableFeatures::Allow;
        opts.real_rust_source_base_dir = Some(opts.sysroot.path().join("lib/rustlib/src/rust"));
        more(opts);
    };
    run_unit_tcx_with("expand", src, configure, |tcx| {
        with_aliasing_mode(ir::AliasingMode::NoAliasingV2, || f(tcx));
    });
}

/// The paths of the library functions whose bodies `body` takes.
fn expanded<'tcx>(tcx: TyCtxt<'tcx>, body: &mir::Body<'tcx>) -> Vec<String> {
    let env = TypingEnv::fully_monomorphized();
    expand_library_calls(tcx, env, body).sites.into_iter().map(|site| site.path).collect()
}

#[test]
fn only_the_sequential_model_takes_library_bodies() {
    with_body(ONE_CALL, |tcx, body| {
        assert_eq!(expanded(tcx, &body), ["core::option::Option::<T>::is_none"]);
        for mode in [ir::AliasingMode::TreeBorrowsV3, ir::AliasingMode::ConcurrentV2] {
            with_aliasing_mode(mode, || assert_eq!(expanded(tcx, &body), [""; 0], "{mode:?}"));
        }
    });
}

/// An assumed function may return a reference to any place, so no step of the
/// model may be left out in a program with one.
#[test]
fn an_assumed_function_that_returns_a_reference_keeps_every_call() {
    let src = "pub struct S<'a>(&'a u32);
        pub fn number(x: &u32) -> u32 { *x }
        pub fn reference(x: &u32) -> &u32 { x }
        pub fn part(x: &u32) -> Option<S<'_>> { Some(S(x)) }
        pub fn buffer() -> Vec<u32> { Vec::new() }
        pub fn unknown<T>(x: T) -> T { x }
        pub fn f(o: Option<Vec<u8>>) -> bool { o.is_none() }";
    with_body(src, |tcx, body| {
        for (stub, replaced) in [
            ("number", true),
            ("reference", false),
            ("part", false),
            ("buffer", false),
            ("unknown", false),
        ] {
            let mut items = tcx.hir_crate_items(()).definitions();
            let stub_def = items.find(|d| tcx.def_path_str(d.to_def_id()) == stub).unwrap();
            let stubs = std::iter::once(stub_def.to_def_id());
            let _scope = enter_stub_scope(
                tcx,
                stubs,
                std::iter::empty(),
                false,
                std::iter::empty(),
                ir::AliasingMode::NoAliasingV2,
            );
            let expansion = expand_library_calls(tcx, TypingEnv::fully_monomorphized(), &body);
            assert_eq!(expansion.sites.len(), usize::from(replaced), "{stub}");
            let kept = expansion.kept.get(&mir::START_BLOCK);
            assert_eq!(kept.is_some_and(|why| why.contains("assumed function")), !replaced);
        }
        assert_eq!(expanded(tcx, &body).len(), 1);
    });
}

/// The library function that block 0 of `body` calls, listed or not.
fn called<'tcx>(body: &mir::Body<'tcx>) -> Library<'tcx> {
    let term = body.basic_blocks[mir::START_BLOCK].terminator();
    let TerminatorKind::Call { func, .. } = &term.kind else { panic!("{term:?}") };
    let (def, args) = concrete_callee(func).unwrap();
    unlisted(def, args)
}

fn unlisted<'tcx>(def: DefId, args: ty::GenericArgsRef<'tcx>) -> Library<'tcx> {
    Library { callee: ty::Instance::new_raw(def, args), def, path: String::new(), rewrite: None }
}

/// The library body runs before the result is stored, so it must not be able
/// to change where the result goes.
#[test]
fn a_result_goes_to_a_fixed_place() {
    use mir::ProjectionElem::{ConstantIndex, Index};
    let src = "pub fn f(mut a: [bool; 2], i: usize, o: &Option<Vec<u8>>) { let b = o.is_none(); }";
    with_body(src, |tcx, body| {
        let first = ConstantIndex { offset: 0, min_length: 2, from_end: false };
        let index = Index(mir::Local::from_u32(2));
        for (elem, kept) in [(first, None), (index, Some("the call stores its result at an index"))]
        {
            let mut body = body.clone();
            let term = body.basic_blocks_mut()[mir::START_BLOCK].terminator_mut();
            let TerminatorKind::Call { destination, .. } = &mut term.kind else {
                panic!("{term:?}")
            };
            *destination = tcx.mk_place_elem(local(1), elem);
            let expansion = expand_library_calls(tcx, TypingEnv::fully_monomorphized(), &body);
            let reason = expansion.kept.get(&mir::START_BLOCK).map(String::as_str);
            assert_eq!((reason, expansion.sites.len()), (kept, usize::from(kept.is_none())));
        }
    });
}

/// A contract that covers a call takes precedence, so none may claim a call
/// that it does not model.
#[test]
fn some_conversions_and_unwraps_have_no_contract() {
    for (src, callee) in [
        ("pub fn f(x: u64) -> u64 { u64::from(x) }", "<T as core::convert::From<T>>::from"),
        (
            "pub fn f(r: Result<u8, core::array::TryFromSliceError>) -> u8 { r.unwrap() }",
            "core::result::Result::<T, E>::unwrap",
        ),
    ] {
        with_body(src, |tcx, body| {
            let term = body.basic_blocks[mir::START_BLOCK].terminator();
            let TerminatorKind::Call { func, .. } = &term.kind else { panic!("{term:?}") };
            let (def, args) = concrete_callee(func).unwrap();
            let env = TypingEnv::fully_monomorphized();
            let err = core_call_op(tcx, env, def, args).unwrap_err();
            assert!(err.starts_with(&format!("unsupported core/alloc call `{callee}`")), "{err}");
        });
    }
}

/// Capture has its own rules for `==` of a type of the crate, whose impl is a
/// captured body.
#[test]
fn comparisons_run_library_bodies_where_capture_has_no_rule() {
    let refs_eq = "core::cmp::impls::<impl core::cmp::PartialEq<&B> for &A>::eq";
    let option_eq = "<core::option::Option<T> as core::cmp::PartialEq>::eq";
    let refs_cmp = "core::cmp::impls::<impl core::cmp::Ord for &A>::cmp";
    let option_cmp = "<core::option::Option<T> as core::cmp::Ord>::cmp";
    for (ty, call, bodies) in [
        ("S", "a == b", &[][..]),
        ("S", "Ord::cmp(&a, &b).is_eq()", &[refs_cmp]),
        ("Option<S>", "a == b", &[refs_eq, option_eq]),
        ("Option<S>", "Ord::cmp(&a, &b).is_eq()", &[refs_cmp, option_cmp]),
    ] {
        let src = format!(
            "use std::cmp::Ordering;\n\
             pub struct S(pub u8);\n\
             impl PartialEq for S {{ fn eq(&self, _: &S) -> bool {{ true }} }}\n\
             impl Eq for S {{}}\n\
             impl PartialOrd for S {{\n\
                 fn partial_cmp(&self, _: &S) -> Option<Ordering> {{ None }}\n\
             }}\n\
             impl Ord for S {{ fn cmp(&self, _: &S) -> Ordering {{ Ordering::Equal }} }}\n\
             pub fn f(a: &{ty}, b: &{ty}) -> bool {{ {call} }}"
        );
        with_body(&src, |tcx, body| assert_eq!(expanded(tcx, &body), bodies, "{ty}: {call}"));
    }
}

/// The body of `unwrap_unchecked` also makes a call that capture refuses, so
/// check the reason for refusing the function itself.
#[test]
fn an_unsafe_function_runs_no_body() {
    let src = "pub fn f(o: Option<u32>) -> u32 { unsafe { o.unwrap_unchecked() } }";
    with_body(src, |tcx, body| {
        let env = TypingEnv::fully_monomorphized();
        let library = expandable_call(tcx, env, &body, mir::START_BLOCK).unwrap();
        assert_eq!(library_body(tcx, env, &library).unwrap_err(), "it is unsafe to call");
    });
}

/// `Option::insert` is safe to call, and nothing in its body faults. Capture
/// refuses it for the `unsafe` function that is a part of it.
#[test]
fn a_function_with_an_unsafe_part_runs_no_body() {
    with_body("pub fn f(o: &mut Option<u32>) { o.insert(3); }", |tcx, body| {
        let env = TypingEnv::fully_monomorphized();
        let library = expandable_call(tcx, env, &body, mir::START_BLOCK).unwrap();
        let err = library_body(tcx, env, &library).unwrap_err();
        let part = "core::option::Option::<T>::unwrap_unchecked";
        assert_eq!(err, format!("its MIR holds the body of the unsafe `{part}`"));
    });
}

/// The functions of the library that can run for a replaced call: those that
/// [`expandable`] and [`elements::FORWARDS`] list, their parts, and the
/// closures in any of them. The second result has those that capture refuses
/// for an unsafe part. A part need not have MIR of its own here. What is
/// inlined into it is then a part of the function around it, too.
fn can_run(tcx: TyCtxt<'_>) -> (HashSet<DefId>, HashSet<DefId>) {
    let defs = tcx.crates(()).iter().flat_map(|&krate| {
        let index = 0..tcx.num_extern_def_ids(krate);
        index.map(move |i| DefId { krate, index: DefIndex::from_usize(i) })
    });
    let (mut pending, mut closures) = (Vec::new(), HashMap::<_, Vec<_>>::new());
    for def in defs.filter(|&def| tcx.def_kind(def).is_fn_like() && tcx.is_mir_available(def)) {
        let Some(path) = core_or_alloc_def_path(tcx, def) else { continue };
        if tcx.is_closure_like(def) {
            closures.entry(tcx.typeck_root_def_id(def)).or_default().push(def);
        } else if (expandable(tcx, def, &path) || elements::FORWARDS.contains(&&*path))
            && !is_unsafe_fn(tcx, def)
        {
            pending.push(def);
        }
    }
    let (mut run, mut refused) = (HashSet::new(), HashSet::new());
    while let Some(def) = pending.pop() {
        let body = tcx.is_mir_available(def).then(|| tcx.instance_mir(ty::InstanceKind::Item(def)));
        if body.is_some_and(|body| unsafe_part(tcx, body).is_some()) {
            refused.insert(def);
        } else if run.insert(def) {
            pending.extend(body.into_iter().flat_map(parts));
            pending.extend(closures.remove(&def).unwrap_or_default());
        }
    }
    (run, refused)
}

/// The path of `def` in its crate and the line of its definition. The compiler
/// numbers the `impl`s of a module, so the path alone would name another
/// function if this process saw a different set of them.
fn place_in_crate(tcx: TyCtxt<'_>, def: DefId) -> (String, usize) {
    let start = tcx.sess.source_map().lookup_char_pos(tcx.def_span(def).lo());
    (tcx.def_path(def).to_string_no_crate_verbose(), start.line)
}

/// Whether the body of each function and closure of the library crate `name`
/// has an `unsafe` block. The compiler reads the source of the crate for this,
/// so the blocks that come from a macro count.
fn unsafe_blocks(name: &str) -> HashMap<(String, usize), bool> {
    struct Unsafe(bool);
    impl<'v> intravisit::Visitor<'v> for Unsafe {
        fn visit_block(&mut self, block: &'v hir::Block<'v>) {
            self.0 |= matches!(block.rules, hir::BlockCheckMode::UnsafeBlock(_));
            intravisit::walk_block(self, block);
        }
    }
    let sysroot = crate::family::lower::tests::test_explicit_sysroot();
    let root = sysroot.join("lib/rustlib/src/rust/library").join(name).join("src/lib.rs");
    let configure = |opts: &mut rustc_session::config::Options| {
        opts.crate_name = Some(name.into());
        opts.crate_types = vec![rustc_session::config::CrateType::Rlib];
        opts.edition = rustc_span::edition::Edition::Edition2024;
        opts.lint_cap = Some(rustc_session::lint::Level::Allow);
        opts.unstable_features = rustc_feature::UnstableFeatures::Allow;
        opts.unstable_opts.force_unstable_if_unmarked = true;
    };
    let mut found = HashMap::new();
    run_unit_tcx_on(Input::File(root), configure, None, |tcx| {
        // The docs of this module rely on it.
        let has_attr = rustc_hir::find_attr!(tcx.hir_krate_attrs(), RustcPreserveUbChecks);
        assert!(has_attr, "`{name}` has no `#![rustc_preserve_ub_checks]`");
        for def in tcx.hir_body_owners().filter(|&def| tcx.def_kind(def).is_fn_like()) {
            let mut code = Unsafe(false);
            intravisit::Visitor::visit_body(&mut code, tcx.hir_body_owned_by(def));
            found.insert(place_in_crate(tcx, def.to_def_id()), code.0);
        }
    });
    found
}

/// The docs of this module say why the code in these functions is no problem.
/// The test asks the compiler about every function that can run.
#[test]
fn no_other_library_function_has_unsafe_code() {
    let blocks = ["core", "alloc"].map(|name| (name, unsafe_blocks(name)));
    with_body(ONE_CALL, |tcx, _| {
        let (run, refused) = can_run(tcx);
        let paths = |defs: Vec<DefId>| {
            let paths = defs.into_iter().map(|def| core_or_alloc_def_path(tcx, def).unwrap());
            paths.collect::<BTreeSet<_>>()
        };
        assert_eq!(run.len(), 3184, "{:#?}", paths(run.iter().copied().collect()));
        let (mut with_unsafe_code, mut without_body) = (Vec::new(), Vec::new());
        for def in run {
            let krate = tcx.crate_name(def.krate);
            let (_, blocks) = blocks.iter().find(|(name, _)| krate.as_str() == *name).unwrap();
            match blocks.get(&place_in_crate(tcx, def)) {
                Some(true) => with_unsafe_code.push(def),
                Some(false) => {}
                None => without_body.push(def),
            }
        }
        let known = [
            "<core::iter::adapters::filter::Filter<I, P> as \
             core::iter::traits::iterator::Iterator>::count",
            "<core::ops::control_flow::ControlFlow<B, C> as core::cmp::PartialEq>::eq",
            "<core::result::Result<T, E> as core::cmp::Ord>::cmp",
            "<core::result::Result<T, E> as core::cmp::PartialEq>::eq",
            "core::mem::replace",
            "core::mem::swap",
            "core::num::<impl usize>::checked_add",
            "core::num::<impl usize>::checked_sub",
            "core::num::nonzero::NonZero::<T>::get",
            "core::num::nonzero::NonZero::<T>::new",
            "core::str::<impl str>::as_bytes",
            // These make the message of a panic.
            "core::fmt::Arguments::<'a>::from_str",
            "core::fmt::Arguments::<'a>::new",
            "core::fmt::rt::Argument::<'_>::new_debug",
            "core::iter::traits::iterator::Iterator::collect",
            "core::ptr::non_null::NonNull::<T>::as_ptr",
            "core::ptr::non_null::NonNull::<T>::cast",
            "core::ptr::non_null::NonNull::<T>::from_ref",
        ];
        assert_eq!(paths(with_unsafe_code), known.map(Into::into).into());
        // This one stands for a shim, whose body the compiler makes.
        let shim = "core::ops::function::FnOnce::call_once";
        assert_eq!(paths(without_body), BTreeSet::from([shim.into()]));
        let with_unsafe_parts = [
            "<core::iter::adapters::filter_map::FilterMap<I, F> as \
             core::iter::traits::iterator::Iterator>::next_chunk",
            "<core::iter::adapters::take::Take<I> as \
             core::iter::adapters::take::SpecTake>::spec_fold",
            "<core::iter::adapters::take::Take<I> as \
             core::iter::adapters::take::SpecTake>::spec_for_each",
            "core::iter::adapters::filter::Filter::<I, P>::next_chunk_dropless",
            "core::option::Option::<T>::as_mut_slice",
            "core::option::Option::<T>::as_pin_mut",
            "core::option::Option::<T>::as_pin_ref",
            "core::option::Option::<T>::as_slice",
            "core::option::Option::<T>::get_or_insert_with",
            "core::option::Option::<T>::get_or_try_insert_with",
            "core::option::Option::<T>::insert",
        ];
        assert_eq!(paths(refused.into_iter().collect()), with_unsafe_parts.map(Into::into).into());
    });
}

/// Run `f` on the path and the MIR of each function that can run and has some.
fn for_each_body<'tcx>(tcx: TyCtxt<'tcx>, mut f: impl FnMut(String, &mir::Body<'tcx>)) {
    for def in can_run(tcx).0.into_iter().filter(|&def| tcx.is_mir_available(def)) {
        let path = core_or_alloc_def_path(tcx, def).unwrap();
        f(path, tcx.instance_mir(ty::InstanceKind::Item(def)));
    }
}

/// The docs of this module say why the `unsafe` block of `mem::replace` is no
/// problem: all that it does is to copy a value out of the place behind its
/// argument and to store another one there. The function itself is one block of
/// these two statements. No method that holds its body does anything with that
/// place between the two, and no block ends there.
#[test]
fn the_unsafe_code_of_replace_is_a_copy_and_a_store() {
    with_body(ONE_CALL, |tcx, _| {
        let replace = "core::mem::replace";
        let mut holders = BTreeSet::new();
        for_each_body(tcx, |path, body| {
            let is_replace = |def| core_or_alloc_def_path(tcx, def).as_deref() == Some(replace);
            if path != replace && !parts(body).any(is_replace) {
                return;
            }
            // What the blocks do besides the storage of locals.
            let blocks = body.basic_blocks.iter().map(|block| {
                let kinds = block.statements.iter().map(|statement| &statement.kind);
                let run = kinds.filter(|kind| {
                    !matches!(kind, StatementKind::StorageLive(_) | StatementKind::StorageDead(_))
                });
                run.map(|kind| format!("{kind:?}")).collect::<Vec<_>>()
            });
            let blocks: Vec<_> = blocks.collect();
            if path == replace {
                assert_eq!(blocks, [["_0 = copy (*_1)", "(*_1) = move _2"]]);
                let end = body.basic_blocks[mir::START_BLOCK].terminator();
                assert!(matches!(end.kind, TerminatorKind::Return), "{body:?}");
            }
            let found = blocks.iter().flat_map(|run| run.windows(2)).filter(|pair| {
                let from = pair[0].split_once(" = copy ").map(|(_, from)| from);
                let to = pair[1].split_once(" = ").map(|(to, _)| to);
                from.is_some_and(|from| from.contains("(*_") && to == Some(from))
            });
            assert_eq!(found.count(), 1, "{path}: {body:?}");
            holders.insert(path);
        });
        let forward = |ty: &str, method: &str| {
            format!("<{ty} as core::iter::traits::iterator::Iterator>::{method}")
        };
        let back = |ty: &str| {
            format!("<{ty} as core::iter::traits::double_ended::DoubleEndedIterator>::next_back")
        };
        let ends = [
            "core::option::Item<A>",
            "core::option::Iter<'a, A>",
            "core::option::IterMut<'a, A>",
            "core::option::IntoIter<A>",
            "core::iter::sources::once::Once<T>",
        ];
        let skip = "core::iter::adapters::skip::Skip<I>";
        let mut expected: BTreeSet<_> =
            ends.iter().flat_map(|ty| [forward(ty, "next"), back(ty)]).collect();
        expected.extend(["next", "nth"].map(|method| forward(skip, method)));
        expected.extend(
            ["replace", "take", "take_if"].map(|m| format!("core::option::Option::<T>::{m}")),
        );
        expected.extend([replace, "core::mem::take"].map(Into::into));
        assert_eq!(holders, expected);
    });
}

/// The docs of this module say that the body of `mem::swap` never runs, because
/// it calls an intrinsic that has no contract.
#[test]
fn a_body_that_holds_swap_is_refused() {
    let src = "#![feature(iter_partition_in_place)]
        pub fn f(xs: &mut [u8]) -> usize { xs.iter_mut().partition_in_place(|x| *x == 0) }";
    with_body(src, |tcx, body| {
        let (swap, holder) =
            ("core::mem::swap", "core::iter::traits::iterator::Iterator::partition_in_place");
        let mut holders = BTreeSet::new();
        for_each_body(tcx, |path, body| {
            let is_swap = |def| core_or_alloc_def_path(tcx, def).as_deref() == Some(swap);
            if path == swap || parts(body).any(is_swap) {
                holders.insert(path);
            }
        });
        assert_eq!(holders, BTreeSet::from([swap, holder].map(Into::into)));

        let env = TypingEnv::fully_monomorphized();
        let expansion = expand_library_calls(tcx, env, &body);
        assert!(expansion.sites.iter().any(|site| site.path == holder));
        let intrinsic = "core::intrinsics::typed_swap_nonoverlapping";
        let refused = expansion.body.basic_blocks.iter().filter_map(|block| {
            let TerminatorKind::Call { func, .. } = &block.terminator().kind else { return None };
            let (def, args) = concrete_callee(func)?;
            let is_intrinsic = core_or_alloc_def_path(tcx, def).as_deref() == Some(intrinsic);
            is_intrinsic.then(|| core_call_op(tcx, env, def, args).unwrap_err())
        });
        let refused: Vec<_> = refused.collect();
        assert_eq!(refused.len(), 1, "{refused:?}");
        let reason = format!("unsupported core/alloc call `{intrinsic}`");
        assert!(refused[0].starts_with(&reason), "{refused:?}");
    });
}

/// `tests/methods.rs` calls each method of `Option` and `Result` and each
/// conversion whose body can run, except for those that are named here.
#[test]
fn every_function_has_a_program() {
    with_crate(
        include_str!("tests/methods.rs"),
        |_| {},
        |tcx| {
            let programs = tcx.hir_body_owners().filter(|&def| tcx.def_kind(def).is_fn_like());
            let called: BTreeSet<_> = programs
                .flat_map(|def| {
                    expanded(tcx, &tcx.mir_drops_elaborated_and_const_checked(def).borrow())
                })
                .collect();
            let (run, _) = can_run(tcx);
            let types =
                ["core::option::", "core::result::", "<T as core::convert::", "core::convert::"];
            let listed: Vec<_> = run
                .into_iter()
                .filter(|&def| !tcx.is_closure_like(def))
                .map(|def| (def, core_or_alloc_def_path(tcx, def).unwrap()))
                .filter(|(def, path)| {
                    expandable(tcx, *def, path) && types.iter().any(|of| path.starts_with(of))
                })
                .map(|(_, path)| path)
                .collect();
            assert_eq!(listed.len(), 100);
            let missing: BTreeSet<_> = listed.into_iter().filter(|p| !called.contains(p)).collect();
            let exceptions = [
                // The library does not export it.
                "core::option::Option::<T>::len",
                // Contracts cover every call of these three.
                "core::option::Option::<T>::unwrap",
                "core::result::Result::<T, E>::is_err",
                "core::result::Result::<T, E>::is_ok",
                // These need more than the model has
                // (`refuses_library_functions_that_need_more_than_the_model_has`).
                "core::option::Option::<T>::get_or_insert",
                "core::option::Option::<T>::get_or_insert_default",
                "core::option::Option::<T>::into_flat_iter",
                "core::result::Result::<T, E>::iter",
                "core::result::Result::<T, E>::iter_mut",
            ];
            assert_eq!(missing, exceptions.map(Into::into).into());
        },
    );
}

/// `tests/iterators.rs` has a program for each iterator of the library whose
/// type capture has.
#[test]
fn every_iterator_has_a_program() {
    fn missing<'tcx>(tcx: TyCtxt<'tcx>) -> BTreeSet<String> {
        let mut locals = HashSet::new();
        let programs = tcx.hir_body_owners().filter(|&def| tcx.def_kind(def).is_fn_like());
        for def in programs {
            for decl in &tcx.mir_drops_elaborated_and_const_checked(def).borrow().local_decls {
                let types = decl.ty.walk().filter_map(|arg| arg.as_type());
                locals.extend(types.filter_map(|t| Some(t.ty_adt_def()?.did())));
            }
        }

        let slice_iter = tcx.get_diagnostic_item(Symbol::intern("SliceIter")).unwrap();
        let slice_iter = tcx.type_of(slice_iter);
        let lifetime = tcx.lifetimes.re_erased.into();
        let iter_of = |elem: ty::Ty<'tcx>| {
            slice_iter.instantiate(tcx, &[lifetime, elem.into()]).skip_norm_wip()
        };
        let byte = tcx.types.u8;
        // The items of the last one are iterators themselves.
        let args = [byte, iter_of(byte), iter_of(iter_of(byte))];
        let has = |imp| {
            args.iter().any(|&arg| {
                let args = ty::GenericArgs::for_item(tcx, imp, |param, _| match param.kind {
                    ty::GenericParamDefKind::Lifetime => lifetime,
                    ty::GenericParamDefKind::Type { .. } => arg.into(),
                    ty::GenericParamDefKind::Const { .. } => {
                        ty::Const::from_target_usize(tcx, 1).into()
                    }
                });
                types::ty(tcx, tcx.type_of(imp).instantiate(tcx, args).skip_norm_wip()).is_ok()
            })
        };
        let next = tcx.require_lang_item(hir::LangItem::IteratorNext, DUMMY_SP);
        let iterators = tcx.all_impls(tcx.trait_of_assoc(next).unwrap()).filter_map(|imp| {
            let adt = tcx.type_of(imp).skip_binder().ty_adt_def()?;
            has(imp).then(|| adt.did())
        });
        iterators.filter(|adt| !locals.contains(adt)).map(|adt| tcx.def_path_str(adt)).collect()
    }
    let edition = |opts: &mut rustc_session::config::Options| opts.edition = Edition::Edition2021;
    with_crate(include_str!("tests/iterators.rs"), edition, |tcx| {
        let exceptions = [
            // These are fields of `Flatten`, of `FlatMap`, and of the iterators
            // of an `Option`.
            "std::iter::adapters::flatten::FlattenCompat",
            "std::option::Item",
            // Capture has it as the index of a slice, and refuses its `next`.
            "std::ops::RangeFrom",
        ];
        assert_eq!(missing(tcx), exceptions.map(Into::into).into());
    });
}

/// `to_vec` copies the bytes of `TrivialClone` elements, padding included,
/// which a loop over them does not.
#[test]
fn a_clone_that_copies_bytes_runs_no_loop() {
    with_body("pub fn f<'a>(s: &[&'a u8]) -> Vec<&'a u8> { s.to_vec() }", |tcx, body| {
        let env = TypingEnv::fully_monomorphized();
        let library = expandable_call(tcx, env, &body, mir::START_BLOCK).unwrap();
        let err = library_body(tcx, env, &library).unwrap_err();
        assert!(err.ends_with("values by copying their bytes"), "{err}");
    });
}

/// An intrinsic need not run its own body, and an attribute may make the call
/// run other code.
#[test]
fn an_intrinsic_or_a_function_for_some_processors_runs_no_body() {
    let intrinsic = "#![feature(core_intrinsics)] #![allow(internal_features)]
        pub fn f(x: u32) -> u32 { std::intrinsics::ctpop(x) }";
    let avx = "use std::arch::x86_64::*;
        #[target_feature(enable = \"avx2\")] pub fn f(x: i32) -> __m256i { _mm256_set1_epi32(x) }";
    for (src, reason) in [
        (intrinsic, "it has no MIR body"),
        (avx, "target-feature entry obligations are unsupported"),
    ] {
        with_body(src, |tcx, body| {
            let env = TypingEnv::fully_monomorphized();
            let err = library_body(tcx, env, &called(&body)).unwrap_err();
            assert_eq!(err, reason);
        });
    }
}

#[test]
fn only_the_result_of_the_last_pass_runs() {
    with_body(ONE_CALL, |tcx, body| {
        let optimized = tcx.instance_mir(called(&body).callee.def);
        assert!(is_optimized_function(optimized));
        #[allow(deprecated)]
        let changes: [fn(&mut mir::Body<'_>); 4] = [
            |body| {
                let error = rustc_span::ErrorGuaranteed::unchecked_error_guaranteed();
                body.tainted_by_errors = Some(error);
            },
            |body| body.phase = MirPhase::Runtime(RuntimePhase::PostCleanup),
            |body| body.injection_phase = Some(body.phase),
            |body| {
                let own = body.local_decls[mir::RETURN_PLACE].ty;
                let kind = rustc_hir::CoroutineKind::Coroutine(rustc_hir::Movability::Movable);
                body.coroutine = Some(Box::new(mir::CoroutineInfo::initial(kind, own, own)));
            },
        ];
        for change in changes {
            let mut body = optimized.clone();
            change(&mut body);
            assert!(!is_optimized_function(&body));
        }
    });
}

/// The generic arguments of a call fit its function. Others would leave a type
/// that does not exist, such as the target of a `u32`, or a type parameter.
#[test]
fn a_body_that_is_not_monomorphized_does_not_run() {
    let src = "pub fn f(o: &Option<Box<u8>>) -> bool { o.as_deref().is_some() }";
    with_body(src, |tcx, body| {
        let env = TypingEnv::fully_monomorphized();
        let callee = called(&body);
        library_body(tcx, env, &callee).unwrap();
        let no_pointer = tcx.mk_args(&[tcx.types.u32.into()]);
        let err = library_body(tcx, env, &unlisted(callee.def, no_pointer));
        assert_eq!(err.unwrap_err(), "its MIR cannot be monomorphized");
    });
    with_body(ONE_CALL, |tcx, body| {
        let env = TypingEnv::fully_monomorphized();
        let callee = called(&body).def;
        let own = ty::GenericArgs::identity_for_item(tcx, callee);
        let err = library_body(tcx, env, &unlisted(callee, own));
        assert_eq!(err.unwrap_err(), "its MIR is still generic or erroneous");
    });
}

/// The compiler makes the body of a shim. The one for a function item has its
/// own rule ([`function_item_call`]).
#[test]
fn a_call_of_a_shim_stays_a_call() {
    let src = "#![feature(fn_traits)]
        pub fn f(x: u32) -> u32 { g.call_once((x,)) } fn g(x: u32) -> u32 { x }";
    with_body(src, |tcx, body| {
        let env = TypingEnv::fully_monomorphized();
        let Library { callee, def, .. } = called(&body);
        let callee = ty::Instance::try_resolve(tcx, env, def, callee.args);
        let callee = callee.unwrap().unwrap();
        assert!(matches!(callee.def, ty::InstanceKind::FnPtrShim(..)), "{callee:?}");
        assert!(expandable_call(tcx, env, &body, mir::START_BLOCK).is_none());
    });
}

/// The call of a function item gets a local for each argument, also in a body
/// that takes no library body. The local comes from the code that has the call.
#[test]
fn an_argument_of_a_function_item_comes_from_the_code_with_the_call() {
    let map = "core::option::Option::<T>::map".to_owned();
    for (src, origin) in [
        ("pub fn f(x: u32) -> u32 { g.call_once((x,)) }", None),
        ("pub fn f(o: Option<u32>) -> Option<u32> { o.map(g) }", Some((mir::START_BLOCK, map))),
    ] {
        let src = format!("#![feature(fn_traits)] {src} fn g(x: u32) -> u32 {{ x }}");
        with_body(&src, |tcx, body| {
            let own = body.local_decls.len();
            let expansion = expand_library_calls(tcx, TypingEnv::fully_monomorphized(), &body);
            let mut calls = expansion.body.basic_blocks.iter().filter_map(|block| {
                let TerminatorKind::Call { args, .. } = &block.terminator().kind else {
                    return None;
                };
                Some(args[0].node.place().unwrap().local)
            });
            let arg = calls.next().unwrap();
            assert!(calls.next().is_none() && arg.as_usize() >= own, "{src}: {arg:?}");
            assert_eq!(expansion.local_origin(arg), origin, "{src}");
        });
    }
}

/// The blocks of a library body do not all lie on an unwind path.
#[test]
fn a_call_on_an_unwind_path_stays_a_call() {
    with_body(ONE_CALL, |tcx, mut body| {
        body.basic_blocks_mut()[mir::START_BLOCK].is_cleanup = true;
        assert_eq!(expanded(tcx, &body), [""; 0]);
    });
}

/// Only a call with the ABI "rust-call" passes a tuple to be spread.
#[test]
fn a_spread_argument_needs_a_tuple() {
    with_body(ONE_CALL, |tcx, mut body| {
        let env = TypingEnv::fully_monomorphized();
        let library = expandable_call(tcx, env, &body, mir::START_BLOCK).unwrap();
        let mut callee = library_body(tcx, env, &library).unwrap();
        callee.spread_arg = Some(mir::Local::from_usize(1));
        let err =
            splice(tcx, env, &mut body, mir::START_BLOCK, library.callee, callee).unwrap_err();
        assert_eq!(err, "it spreads an argument that the call does not pass as a tuple");
    });
}

/// A call that copies its argument tuple may leave the tuple in use, so the
/// function gets copies of the fields.
#[test]
fn a_function_reads_the_fields_of_a_tuple_as_the_call_reads_the_tuple() {
    with_body("pub fn f(_t: (u32, bool)) {}", |tcx, body| {
        let fields = |tuple| format!("{:?}", tuple_fields(tcx, &body, &tuple).unwrap());
        let moved = fields(mir::Operand::Move(local(1)));
        assert_eq!(moved, "[move (_1.0: u32), move (_1.1: bool)]");
        assert_eq!(fields(mir::Operand::Copy(local(1))), moved.replace("move", "copy"));
    });
}

/// The bodies that fill a `Vec` allocate from the global allocator.
#[test]
fn a_vec_with_another_allocator_is_not_filled() {
    let src = "#![feature(allocator_api)]
        pub fn f(v: &mut Vec<u8, &std::alloc::Global>, w: Vec<u8>) { v.extend(w) }";
    with_body(src, |tcx, body| {
        let env = TypingEnv::fully_monomorphized();
        let library = expandable_call(tcx, env, &body, mir::START_BLOCK).unwrap();
        let err = library_body(tcx, env, &library).unwrap_err();
        assert!(err.ends_with("is not a `Vec` with the global allocator"), "{err}");
    });
}

/// The body that the trait provides for `any` compares with a constant that the
/// compiler promoted out of it. The compiler would look that constant up in the
/// body that `any` resolves to. For a slice iterator that is another one, which
/// has no such constant.
#[test]
fn a_promoted_constant_belongs_to_the_method_that_runs() {
    /// The constants that a reference points to.
    struct Referents<'tcx>(Vec<mir::Const<'tcx>>);
    impl<'tcx> Visitor<'tcx> for Referents<'tcx> {
        fn visit_const_operand(&mut self, constant: &mir::ConstOperand<'tcx>, _: mir::Location) {
            self.0.extend(constant.const_.ty().is_ref().then_some(constant.const_));
        }
    }
    fn promoted<'tcx>(body: &mir::Body<'tcx>) -> Vec<mir::Const<'tcx>> {
        let mut found = Referents(Vec::new());
        found.visit_body(body);
        found.0
    }
    let src = "pub fn f(i: &mut std::slice::Iter<'_, u8>) -> bool { i.any(|x| *x == 0) }";
    with_body(src, |tcx, body| {
        let env = TypingEnv::fully_monomorphized();
        let own = tcx.instance_mir(called(&body).callee.def);
        let [mir::Const::Unevaluated(uv, _)] = promoted(own)[..] else { panic!("{own:?}") };
        assert!(uv.promoted.is_some());
        let args = called(&body).callee.args;
        let resolved = ty::Instance::try_resolve(tcx, env, uv.def, args).unwrap().unwrap();
        let resolved = resolved.def_id();
        assert_ne!(resolved, uv.def);
        assert!(tcx.promoted_mir(resolved).is_empty());
        let library = expandable_call(tcx, env, &body, mir::START_BLOCK).unwrap();
        assert_eq!(library.def, uv.def);
        let library = library_body(tcx, env, &library).unwrap();
        let [mir::Const::Val(..)] = promoted(&library)[..] else { panic!("{library:?}") };
    });
}

/// `Iterator::try_fold` stops with a `ControlFlow`. The other modes build none.
#[test]
fn only_the_sequential_model_builds_a_control_flow() {
    let src = "pub fn f() -> core::ops::ControlFlow<u8> { core::ops::ControlFlow::Break(1) }";
    let options = |opts: &mut rustc_session::config::Options| {
        opts.unstable_opts.mir_preserve_ub = true;
    };
    run_unit_tcx_with("control_flow", src, options, |tcx| {
        let def = tcx.hir_body_owners().next().unwrap();
        let body = tcx.mir_drops_elaborated_and_const_checked(def).borrow();
        let extract =
            |mode| extract_body_with_aliasing(tcx, def, &body, Normal(&[]), false, mode).map(drop);
        extract(ir::AliasingMode::NoAliasingV2).unwrap();
        for mode in [ir::AliasingMode::TreeBorrowsV3, ir::AliasingMode::ConcurrentV2] {
            let err = extract(mode).unwrap_err();
            assert!(err.contains("unsupported rvalue aggregate"), "{mode:?}: {err}");
        }
    });
}

#[test]
fn a_large_body_takes_no_library_body() {
    with_body(ONE_CALL, |tcx, mut body| {
        let last = mir::BasicBlock::from_usize(body.basic_blocks.len() - 1);
        let filler = body.basic_blocks[last].clone();
        let len = body.basic_blocks.len();
        body.basic_blocks_mut().extend(std::iter::repeat_n(filler, MAX_BLOCKS - len - 1));
        assert_eq!(expanded(tcx, &body).len(), 1);
        let filler = body.basic_blocks[last].clone();
        body.basic_blocks_mut().push(filler);
        assert_eq!(expanded(tcx, &body), [""; 0]);
    });
}

/// The MIR inliner of `rustc`: "If there are any locals without storage
/// markers, give them storage only for the duration of the call."
/// `core::option::Option::is_none` returns through a `_0` without markers and
/// marks the storage of its own temporaries.
/// https://github.com/rust-lang/rust/blob/f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1/compiler/rustc_mir_transform/src/inline.rs#L962-L964
#[test]
fn every_library_local_is_live_only_during_the_call() {
    with_body(ONE_CALL, |tcx, body| {
        let own = body.local_decls.len();
        let expansion = expand_library_calls(tcx, TypingEnv::fully_monomorphized(), &body);
        let added = expansion.body.local_decls.len() - own;
        assert!(added >= 2, "{:?}", expansion.body);
        let (mut live, mut dead) = (vec![0; added], vec![0; added]);
        for block in &*expansion.body.basic_blocks {
            for stmt in &block.statements {
                match stmt.kind {
                    StatementKind::StorageLive(l) if l.as_usize() >= own => {
                        live[l.as_usize() - own] += 1;
                    }
                    StatementKind::StorageDead(l) if l.as_usize() >= own => {
                        dead[l.as_usize() - own] += 1;
                    }
                    _ => {}
                }
            }
        }
        assert_eq!((live, dead), (vec![1; added], vec![1; added]), "{:?}", expansion.body);
    });
}

/// The return of a call frees every local of the callee. [`splice`] frees one
/// with storage markers only at its `StorageDead`, so each path to a `return`
/// must have that marker.
#[test]
fn every_marked_local_is_dead_at_a_return() {
    with_body(ONE_CALL, |tcx, _| {
        let mut with_markers = 0;
        for_each_body(tcx, |path, body| {
            let mut marked = BTreeSet::new();
            // The locals that may be live at the start of each block.
            let mut at_start = vec![None; body.basic_blocks.len()];
            at_start[mir::START_BLOCK.as_usize()] = Some(BTreeSet::new());
            let mut pending = vec![mir::START_BLOCK];
            while let Some(bb) = pending.pop() {
                let mut live = at_start[bb.as_usize()].clone().unwrap();
                for statement in &body.basic_blocks[bb].statements {
                    match statement.kind {
                        StatementKind::StorageLive(l) => {
                            marked.insert(l);
                            live.insert(l);
                        }
                        StatementKind::StorageDead(l) => {
                            live.remove(&l);
                        }
                        _ => {}
                    }
                }
                let term = body.basic_blocks[bb].terminator();
                if term.kind == TerminatorKind::Return {
                    assert_eq!(live, BTreeSet::new(), "{path}: {body:?}");
                }
                for next in term.successors() {
                    let known = &mut at_start[next.as_usize()];
                    let before = known.as_ref().map(BTreeSet::len);
                    let all = known.get_or_insert_with(BTreeSet::new);
                    all.extend(&live);
                    if before != Some(all.len()) {
                        pending.push(next);
                    }
                }
            }
            with_markers += usize::from(!marked.is_empty());
        });
        assert!(with_markers > 0);
    });
}

/// A switch on a constant keeps the block it takes. Its other edges lead to
/// one `unreachable` block, and the blocks behind them are gone.
#[test]
fn blocks_behind_a_constant_switch_are_left_out() {
    with_body(TWO_MOVES, |tcx, mut body| {
        let env = TypingEnv::fully_monomorphized();
        let library = expandable_call(tcx, env, &body, mir::START_BLOCK).unwrap();
        let mut callee = library_body(tcx, env, &library).unwrap();
        let before = callee.basic_blocks.len();
        let (switch, _) = arms(&callee);
        let term = callee.basic_blocks_mut()[switch].terminator_mut();
        let TerminatorKind::SwitchInt { discr, .. } = &mut term.kind else { unreachable!() };
        let (is_some, span) = (mir::interpret::Scalar::from_i64(1), rustc_span::DUMMY_SP);
        *discr = mir::Operand::const_from_scalar(tcx, tcx.types.isize, is_some, span);
        let own = body.basic_blocks.len();
        splice(tcx, env, &mut body, mir::START_BLOCK, library.callee, callee).unwrap();
        let added = &body.basic_blocks.raw[own..];
        // One of the two arms is gone, and the return and `unreachable` blocks
        // are new.
        assert!(added.len() < before + 2, "{body:?}");
        let last = mir::BasicBlock::from_usize(body.basic_blocks.len() - 1);
        assert_eq!(body.basic_blocks[last].terminator().kind, TerminatorKind::Unreachable);
        let targets = added.iter().find_map(|block| match &block.terminator().kind {
            TerminatorKind::SwitchInt { targets, .. } => Some(targets),
            _ => None,
        });
        let targets = targets.unwrap();
        assert_eq!(targets.target_for_value(0), last);
        assert_ne!(targets.target_for_value(1), last);
    });
}

/// The value of a zero-sized enum may never have been written, but a pointer to
/// one is still checked.
#[test]
fn a_zero_sized_discriminant_is_read_only_behind_a_pointer() {
    let src = "use std::convert::Infallible as Never;
        pub fn f(a: Option<Never>, b: &Option<Never>, c: Option<u8>) -> bool {
            matches!(a, Some(_)) | matches!(*b, Some(_)) | matches!(c, Some(_))
        }";
    with_body(src, |tcx, mut body| {
        let reads = |body: &mir::Body<'_>| {
            let stmts = body.basic_blocks.iter().flat_map(|block| &block.statements);
            let read = |stmt: &mir::Statement<'_>| match &stmt.kind {
                StatementKind::Assign(assign) => match assign.1 {
                    mir::Rvalue::Discriminant(place) => {
                        Some((place.local.index(), place.is_indirect()))
                    }
                    _ => None,
                },
                _ => None,
            };
            stmts.filter_map(read).collect::<Vec<_>>()
        };
        assert_eq!(reads(&body), [(1, false), (2, true), (3, false)]);
        zero_sized_discriminants(tcx, TypingEnv::fully_monomorphized(), &mut body).unwrap();
        assert_eq!(reads(&body), [(2, true), (3, false)]);
    });
}

/// Without a single variant that has values, no constant stands for the read.
#[test]
fn a_zero_sized_discriminant_needs_a_variant() {
    let src = "use std::convert::Infallible as Never;
        pub enum Two { A(Never), B(Never) }
        pub fn f(a: Option<Never>, b: Never, c: Two, d: ()) {}";
    with_body(src, |tcx, body| {
        let read = |i| {
            let mut body = body.clone();
            let t = local(i).ty(&body, tcx).ty.discriminant_ty(tcx);
            let decl = mir::LocalDecl::new(t, rustc_span::DUMMY_SP);
            let assign = (body.local_decls.push(decl).into(), mir::Rvalue::Discriminant(local(i)));
            push(&mut body, 0, StatementKind::Assign(Box::new(assign)));
            zero_sized_discriminants(tcx, TypingEnv::fully_monomorphized(), &mut body)
        };
        assert_eq!(read(1), Ok(()));
        for i in 2..=4 {
            let err = read(i).unwrap_err();
            assert!(err.starts_with("its MIR reads the variant of a zero-sized"), "_{i}: {err}");
        }
    });
}

type Edit = for<'tcx> fn(TyCtxt<'tcx>, &mut mir::Body<'tcx>);

/// `f` calls `Option::or` with its temporaries `_3` and `_4` and stores the
/// result in `_0`. The temporaries are assigned just before that, in block 0.
const TWO_MOVES: &str = "pub fn f(a: Option<u32>, b: Option<u32>) -> Option<u32> { a.or(b) }";

fn local<'tcx>(i: usize) -> mir::Place<'tcx> {
    mir::Local::from_usize(i).into()
}

fn push<'tcx>(body: &mut mir::Body<'tcx>, bb: usize, kind: StatementKind<'tcx>) {
    let source_info = mir::SourceInfo::outermost(rustc_span::DUMMY_SP);
    let bb = mir::BasicBlock::from_usize(bb);
    body.basic_blocks_mut()[bb].statements.push(mir::Statement::new(source_info, kind));
}

/// Make `_n = &raw mut place` the last statement of block `bb`, for a new
/// local.
fn point_to<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &mut mir::Body<'tcx>,
    bb: usize,
    place: mir::Place<'tcx>,
) {
    let t = ty::Ty::new_mut_ptr(tcx, place.ty(&*body, tcx).ty);
    let pointer = body.local_decls.push(mir::LocalDecl::new(t, rustc_span::DUMMY_SP));
    let value = mir::Rvalue::RawPtr(mir::RawPtrKind::Mut, place);
    push(body, bb, StatementKind::Assign(Box::new((pointer.into(), value))));
}

fn set_arg<'tcx>(body: &mut mir::Body<'tcx>, i: usize, arg: mir::Operand<'tcx>) {
    let term = body.basic_blocks_mut()[mir::START_BLOCK].terminator_mut();
    let TerminatorKind::Call { args, .. } = &mut term.kind else { panic!("{term:?}") };
    args[i].node = arg;
}

fn payload<'tcx>(tcx: TyCtxt<'tcx>, local: mir::Local) -> mir::Place<'tcx> {
    let some = tcx.mk_place_downcast_unnamed(local.into(), rustc_abi::VariantIdx::from_usize(1));
    tcx.mk_place_field(some, FieldIdx::ZERO, tcx.types.u32)
}

/// `rustc` passes a place of its own in every call of a crate's function, so no
/// source text leads here. The MIR of a library function has no such rule.
#[test]
fn a_call_that_passes_a_place_with_a_pointer_to_it_stays_a_call() {
    let borrowed = "which the call passes, may exist";
    let twice = "the call passes parts of _3 twice";
    let cases: [(&str, Edit, Option<&str>); 13] = [
        ("unchanged", |_, _| {}, None),
        ("argument", |tcx, body| point_to(tcx, body, 0, local(3)), Some(borrowed)),
        ("result", |tcx, body| point_to(tcx, body, 0, local(0)), Some(borrowed)),
        (
            "payload of an argument",
            |tcx, body| point_to(tcx, body, 0, payload(tcx, mir::Local::from_usize(4))),
            Some(borrowed),
        ),
        ("another local", |tcx, body| point_to(tcx, body, 0, local(1)), None),
        (
            "new storage",
            |tcx, body| {
                point_to(tcx, body, 0, local(3));
                push(body, 0, StatementKind::StorageDead(mir::Local::from_usize(3)));
                push(body, 0, StatementKind::StorageLive(mir::Local::from_usize(3)));
            },
            None,
        ),
        // Only the second of two iterations finds the pointer.
        (
            "back edge",
            |tcx, body| {
                point_to(tcx, body, 1, local(0));
                let last = mir::BasicBlock::from_usize(1);
                body.basic_blocks_mut()[last].terminator_mut().kind =
                    TerminatorKind::Goto { target: mir::START_BLOCK };
            },
            Some(borrowed),
        ),
        // Only one of the two ways to the call makes the pointer.
        (
            "join",
            |tcx, body| {
                let term = body.basic_blocks[mir::START_BLOCK].terminator.clone();
                let source_info = term.as_ref().unwrap().source_info;
                let end = |kind| Some(mir::Terminator { source_info, kind });
                let blocks = body.basic_blocks_mut();
                let first = blocks.push(mir::BasicBlockData::new(None, false));
                let call = blocks.push(mir::BasicBlockData::new(term, false));
                blocks[first].terminator = end(TerminatorKind::Goto { target: call });
                let discr = mir::Operand::const_from_scalar(
                    tcx,
                    tcx.types.bool,
                    mir::interpret::Scalar::from_bool(true),
                    rustc_span::DUMMY_SP,
                );
                let targets = mir::SwitchTargets::static_if(0, first, call);
                blocks[mir::START_BLOCK].terminator =
                    end(TerminatorKind::SwitchInt { discr, targets });
                point_to(tcx, body, first.as_usize(), local(3));
            },
            Some(borrowed),
        ),
        ("same argument", |_, body| set_arg(body, 1, mir::Operand::Move(local(3))), Some(twice)),
        ("copied argument", |_, body| set_arg(body, 1, mir::Operand::Copy(local(3))), None),
        (
            "argument as the result",
            |_, body| {
                let term = body.basic_blocks_mut()[mir::START_BLOCK].terminator_mut();
                let TerminatorKind::Call { destination, .. } = &mut term.kind else { panic!() };
                *destination = local(3);
            },
            Some(twice),
        ),
        (
            "place behind a pointer",
            |tcx, body| {
                let t = ty::Ty::new_mut_ptr(tcx, body.local_decls[mir::Local::from_usize(3)].ty);
                let pointer = body.local_decls.push(mir::LocalDecl::new(t, rustc_span::DUMMY_SP));
                let behind = tcx.mk_place_deref(pointer.into());
                set_arg(body, 0, mir::Operand::Move(behind));
            },
            Some("the call passes a place behind a pointer"),
        ),
        // The `drop` of a type gets a pointer to its value.
        (
            "dropped",
            |_, body| {
                let term = body.basic_blocks[mir::START_BLOCK].terminator.clone();
                let source_info = term.as_ref().unwrap().source_info;
                let blocks = body.basic_blocks_mut();
                let target = blocks.push(mir::BasicBlockData::new(term, false));
                let kind = TerminatorKind::Drop {
                    place: local(3),
                    target,
                    unwind: UnwindAction::Continue,
                    replace: false,
                    drop: None,
                    async_fut: None,
                };
                blocks[mir::START_BLOCK].terminator = Some(mir::Terminator { source_info, kind });
            },
            Some(borrowed),
        ),
    ];
    with_body(TWO_MOVES, |tcx, original| {
        for (name, edit, reason) in cases {
            let mut body = original.clone();
            edit(tcx, &mut body);
            let mut blocks = body.basic_blocks.iter_enumerated();
            let is_call = |block: &mir::BasicBlockData<'_>| {
                matches!(block.terminator().kind, TerminatorKind::Call { .. })
            };
            let (call, _) = blocks.find(|(_, block)| is_call(block)).unwrap();
            let expansion = expand_library_calls(tcx, TypingEnv::fully_monomorphized(), &body);
            let kept = expansion.kept.get(&call).map(String::as_str);
            match reason {
                None => assert_eq!((expansion.sites.len(), kept), (1, None), "{name}"),
                Some(reason) => {
                    assert_eq!(expansion.sites.len(), 0, "{name}");
                    assert!(kept.is_some_and(|kept| kept.contains(reason)), "{name}: {kept:?}");
                }
            }
        }
    });
}

/// Two fields of a place are apart, except in a union. A dereference of the
/// same pointer, or an index, may lead to the same memory.
#[test]
fn places_overlap_unless_their_fields_differ() {
    let src = "pub union U { pub a: u32, pub b: u32 }
        pub struct S { pub p: (u32, u32), pub u: U, pub r: [u32; 2] }
        pub fn f(_s: S, _t: S) {}";
    with_body(src, |tcx, body| {
        let field = |place, i| {
            let i = FieldIdx::from_usize(i);
            let t = match *mir::Place::ty(&place, &body, tcx).ty.kind() {
                ty::Tuple(elems) => elems[i.as_usize()],
                ty::Adt(adt, args) => {
                    adt.non_enum_variant().fields[i].ty(tcx, args).skip_norm_wip()
                }
                _ => unreachable!(),
            };
            tcx.mk_place_field(place, i, t)
        };
        let (s, t) = (local(1), local(2));
        let (pair, union, array) = (field(s, 0), field(s, 1), field(s, 2));
        let at =
            |i| tcx.mk_place_elem(array, mir::ProjectionElem::Index(mir::Local::from_usize(i)));
        for (a, b, overlap) in [
            (s, t, false),
            (s, pair, true),
            (pair, union, false),
            (field(pair, 0), field(pair, 1), false),
            (field(pair, 0), field(pair, 0), true),
            (field(union, 0), field(union, 1), true),
            (at(1), at(2), true),
        ] {
            for (a, b) in [(a, b), (b, a)] {
                assert_eq!(in_place::may_overlap(tcx, &body, a, b), overlap, "{a:?} {b:?}");
            }
        }
    });
}

/// The contract of a call that `f` makes covers the call whatever its operands
/// are, so that the choice between contract and body does not depend on them.
#[test]
fn a_contract_does_not_ask_for_the_kind_of_an_operand() {
    for src in [
        "pub fn f(o: &Option<u32>) -> bool { o.is_some() }",
        "pub fn f(o: &Option<&u8>) -> bool { o.is_none() }",
        "pub fn f(o: &mut Option<u32>) -> Option<u32> { o.take() }",
        "pub fn f(o: Option<u32>) -> u32 { o.unwrap() }",
        "pub fn f(o: Option<&[u8]>) -> &[u8] { o.unwrap() }",
        "pub fn f(o: Option<Vec<u8>>) -> Vec<u8> { o.unwrap() }",
        "pub fn f(r: Result<u8, core::num::TryFromIntError>) -> u8 { r.unwrap() }",
        "pub fn f(x: u8) -> u32 { x.into() }",
    ] {
        with_body(src, |tcx, body| {
            assert_eq!(expanded(tcx, &body), [""; 0], "{src}");
            let term = body.basic_blocks[mir::START_BLOCK].terminator();
            let TerminatorKind::Call { func, args, destination, .. } = &term.kind else {
                panic!("{src}: {term:?}")
            };
            let (def, generic_args) = concrete_callee(func).unwrap();
            let op = core_call_op(tcx, TypingEnv::fully_monomorphized(), def, generic_args);
            let op = op.unwrap_or_else(|err| panic!("{src}: {err}"));
            let args = args.iter().map(|arg| arg.node.ty(&body, tcx));
            let tys: Vec<_> = std::iter::once(destination.ty(&body, tcx).ty)
                .chain(args)
                .map(|t| ty(tcx, t).unwrap())
                .collect();
            let locals = 1..tys.len() as u32;
            let moves = locals.clone().map(|local| ir::Operand::Move { local }).collect();
            assert!(admits(core_call(op.clone(), moves), &tys), "{src}");
            let copies = locals.map(|local| ir::Operand::Copy { local }).collect();
            assert!(admits(core_call(op, copies), &tys), "{src}");
        });
    }
}

/// The contract of `Option::map_or` is for a closure without captures, a `u64`
/// and a struct of integers. Any other call runs the body.
#[test]
fn a_contract_for_a_closure_covers_only_its_signature() {
    let map_or = "core::option::Option::<T>::map_or";
    for (src, expected) in [
        ("pub struct H(u64); pub fn f(o: Option<H>) -> u64 { o.map_or(0, |h| h.0) }", &[][..]),
        (
            "pub struct H(u32); pub fn f(o: Option<H>) -> u32 { o.map_or(0, |h| h.0) }",
            &[map_or][..],
        ),
        (
            "pub struct H([u64; 1]); pub fn f(o: Option<H>) -> u64 { o.map_or(0, |h| h.0[0]) }",
            &[map_or][..],
        ),
        (
            "pub struct H(u64);
             pub fn f(o: Option<H>, n: u64) -> u64 { o.map_or(0, move |h| h.0 ^ n) }",
            &[map_or][..],
        ),
    ] {
        with_body(src, |tcx, body| assert_eq!(expanded(tcx, &body), expected, "{src}"));
    }
}

/// The optimized body of the library function that `f` calls in block 0.
fn library<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &mir::Body<'tcx>,
) -> (ty::Instance<'tcx>, mir::Body<'tcx>) {
    let env = TypingEnv::fully_monomorphized();
    let library = expandable_call(tcx, env, body, mir::START_BLOCK).unwrap();
    let callee = library_body(tcx, env, &library).unwrap();
    (library.callee, callee)
}

/// A callee that [`splice`] cannot place leaves the caller as it is.
#[test]
fn a_body_that_does_not_fit_the_call_is_refused() {
    let cases: [(Edit, &str); 4] = [
        (
            |_, callee| {
                let (switch, [_, some]) = arms(callee);
                end_with(callee, switch, TerminatorKind::Goto { target: some });
            },
            "its MIR names a field of a variant that it has not tested",
        ),
        (|_, callee| callee.arg_count -= 1, "its MIR takes another number of arguments"),
        (|_, callee| callee.required_consts = None, "its required constants are unknown"),
        (
            |_, callee| {
                let blocks = callee.basic_blocks_mut().iter_mut();
                for block in blocks.filter(|b| b.terminator().kind == TerminatorKind::Return) {
                    block.terminator_mut().kind = TerminatorKind::CoroutineDrop;
                }
            },
            "unsupported terminator coroutine_drop",
        ),
    ];
    let src = "pub fn f(o: Option<u32>) -> Result<u32, u8> { o.ok_or(1) }";
    with_body(src, |tcx, mut body| {
        let env = TypingEnv::fully_monomorphized();
        let (callee, library) = library(tcx, &body);
        let (blocks, locals) = (body.basic_blocks.len(), body.local_decls.len());
        for (edit, reason) in cases {
            let mut library = library.clone();
            edit(tcx, &mut library);
            let err = splice(tcx, env, &mut body, mir::START_BLOCK, callee, library).unwrap_err();
            assert!(err.starts_with(reason), "{err}");
            assert_eq!((body.basic_blocks.len(), body.local_decls.len()), (blocks, locals));
        }
        splice(tcx, env, &mut body, mir::START_BLOCK, callee, library).unwrap();
    });
}

/// A program that aborts has none of the cleanup blocks of a library body, so
/// no other block may lead into one.
#[test]
fn an_aborting_program_takes_no_body_that_enters_a_cleanup_block() {
    let configure = |opts: &mut rustc_session::config::Options| {
        opts.cg.panic = Some(rustc_target::spec::PanicStrategy::Abort);
    };
    let src = "pub fn f(o: Option<u32>) -> Result<u32, u8> { o.ok_or(1) }";
    with_configured_body(src, configure, |tcx, mut body| {
        let env = TypingEnv::fully_monomorphized();
        let (callee, library) = library(tcx, &body);
        let mut entered = library.clone();
        let (switch, _) = arms(&entered);
        let source_info = entered.basic_blocks[switch].terminator().source_info;
        let kind = TerminatorKind::UnwindResume;
        let cleanup = mir::BasicBlockData::new(Some(mir::Terminator { source_info, kind }), true);
        let cleanup = entered.basic_blocks_mut().push(cleanup);
        end_with(&mut entered, switch, TerminatorKind::Goto { target: cleanup });
        let err = splice(tcx, env, &mut body, mir::START_BLOCK, callee, entered).unwrap_err();
        assert!(err.contains("cleanup"), "{err}");
        splice(tcx, env, &mut body, mir::START_BLOCK, callee, library).unwrap();
    });
}

/// An unwind out of the library body goes on as one out of the call did.
#[test]
fn an_unwind_leaves_the_library_body_as_it_left_the_call() {
    let src = "pub fn f(v: Vec<u8>, o: Option<u32>) -> Option<Vec<u8>> { o.map(|_| v) }";
    let src = src.replace("|_| v", "g") + " fn g(_: u32) -> Vec<u8> { Vec::new() }";
    let src = src.replace("v: Vec<u8>, ", "");
    with_body(&src, |tcx, original| {
        let own = original.basic_blocks.len();
        let resume = mir::BasicBlock::from_usize(own);
        for action in [
            UnwindAction::Continue,
            UnwindAction::Unreachable,
            UnwindAction::Terminate(mir::UnwindTerminateReason::Abi),
            UnwindAction::Cleanup(resume),
        ] {
            let mut body = original.clone();
            let term = body.basic_blocks_mut()[mir::START_BLOCK].terminator_mut();
            let source_info = term.source_info;
            *term.unwind_mut().unwrap() = action;
            let kind = TerminatorKind::UnwindResume;
            let end = mir::BasicBlockData::new(Some(mir::Terminator { source_info, kind }), true);
            body.basic_blocks_mut().push(end);
            let (callee, library) = library(tcx, &body);
            let env = TypingEnv::fully_monomorphized();
            splice(tcx, env, &mut body, mir::START_BLOCK, callee, library).unwrap();
            let added = || body.basic_blocks.iter().skip(own + 1);
            let left: Vec<_> = added()
                .filter(|block| !block.is_cleanup)
                .filter_map(|block| block.terminator().unwind().copied())
                .collect();
            assert!(!left.is_empty(), "{body:?}");
            for unwind in left {
                // Either at once, or through the cleanup of the library body.
                let mut last = unwind;
                while let UnwindAction::Cleanup(bb) = last
                    && bb != resume
                {
                    last = match body.basic_blocks[bb].terminator().kind {
                        TerminatorKind::Goto { target } => UnwindAction::Cleanup(target),
                        TerminatorKind::UnwindResume => UnwindAction::Continue,
                        TerminatorKind::Unreachable => UnwindAction::Unreachable,
                        TerminatorKind::UnwindTerminate(reason) => UnwindAction::Terminate(reason),
                        TerminatorKind::Drop { target, .. } => UnwindAction::Cleanup(target),
                        ref other => panic!("{other:?}"),
                    };
                }
                assert_eq!(last, action, "{body:?}");
            }
        }
    });
}

/// `unwrap` formats the error through a `&dyn Debug` that it makes for this
/// alone. A body that uses the reference elsewhere, or gets it from another
/// place, keeps the call, which has no lowering.
#[test]
fn a_plain_panic_erases_only_a_reference_made_for_it() {
    let src = "pub fn f(r: Result<u32, u8>) -> u32 { r.unwrap() }";
    let cases: [(&str, Edit, bool); 3] = [
        ("unchanged", |_, _| {}, true),
        (
            "another use",
            |_, body| {
                let (bb, error) = failure(body);
                let t = body.local_decls[error].ty;
                let copy = body.local_decls.push(mir::LocalDecl::new(t, rustc_span::DUMMY_SP));
                let value = mir::Operand::Copy(error.into());
                let value = mir::Rvalue::Use(value, mir::WithRetag::Yes);
                push(body, bb.as_usize(), StatementKind::Assign(Box::new((copy.into(), value))));
            },
            false,
        ),
        (
            "another source",
            |_, body| {
                let (bb, error) = failure(body);
                for stmt in &mut body.basic_blocks_mut()[bb].statements {
                    if let StatementKind::Assign(assign) = &mut stmt.kind
                        && assign.0.as_local() == Some(error)
                    {
                        let value = mir::Operand::Copy(error.into());
                        assign.1 = mir::Rvalue::Use(value, mir::WithRetag::Yes);
                    }
                }
            },
            false,
        ),
    ];
    with_body(src, |tcx, body| {
        let env = TypingEnv::fully_monomorphized();
        let callee = called(&body).callee;
        let library = tcx.instance_mir(callee.def).clone();
        let library = callee
            .try_instantiate_mir_and_normalize_erasing_regions(tcx, env, EarlyBinder::bind(library))
            .unwrap();
        for (name, edit, plain) in cases {
            let mut library = library.clone();
            edit(tcx, &mut library);
            let (bb, error) = failure(&library);
            let before = library.local_decls[error].ty;
            plain_panics(tcx, &mut library);
            let TerminatorKind::Call { args, .. } = &library.basic_blocks[bb].terminator().kind
            else {
                panic!("{name}")
            };
            assert_eq!(args.len() == 1, plain, "{name}: {library:?}");
            assert_eq!(library.local_decls[error].ty != before, plain, "{name}");
        }
    });
}

/// The block of a library body that calls `core::result::unwrap_failed`, and
/// the local that holds the error.
fn failure(body: &mir::Body<'_>) -> (mir::BasicBlock, mir::Local) {
    let blocks = body.basic_blocks.iter_enumerated();
    let mut calls = blocks.filter_map(|(bb, block)| match &block.terminator().kind {
        TerminatorKind::Call { args, target: None, .. } if args.len() == 2 => {
            Some((bb, args[1].node.place()?.as_local()?))
        }
        _ => None,
    });
    calls.next().unwrap_or_else(|| panic!("{body:?}"))
}

/// `rustc` has evaluated the `None` that `Option::as_ref` returns. The crate's
/// own MIR builds one, and only that has a lowering for each payload.
#[test]
fn a_constant_without_fields_is_built_like_one_of_the_crate() {
    let src = "pub fn f(o: &Option<Vec<u8>>) -> Option<&Vec<u8>> { o.as_ref() }";
    let constants = |body: &mir::Body<'_>| {
        let statements = body.basic_blocks.iter().flat_map(|block| &block.statements);
        let mut kinds = (0, 0);
        for stmt in statements {
            let StatementKind::Assign(assign) = &stmt.kind else { continue };
            match &assign.1 {
                mir::Rvalue::Use(mir::Operand::Constant(c), _) if c.const_.ty().is_enum() => {
                    kinds.0 += 1;
                }
                mir::Rvalue::Aggregate(kind, fields) if fields.is_empty() => {
                    let mir::AggregateKind::Adt(_, variant, ..) = **kind else { continue };
                    assert_eq!(variant.as_usize(), 0);
                    kinds.1 += 1;
                }
                _ => {}
            }
        }
        kinds
    };
    with_body(src, |tcx, body| {
        let library = called(&body);
        assert_eq!(constants(tcx.instance_mir(library.callee.def)), (1, 0));
        let callee = library_body(tcx, TypingEnv::fully_monomorphized(), &library).unwrap();
        assert_eq!(constants(&callee), (0, 1));
    });
}

/// The library bodies that capture can run now read a field only of the variant
/// that they have tested, and so do the bodies that `rustc` builds from a
/// `match`. This includes the ways in which the optimizer writes a test.
#[test]
fn methods_of_option_and_result_test_a_variant_before_its_fields() {
    let src = "pub fn f(o: Option<u8>, r: Result<u8, u8>) -> bool { o.is_none() }";
    with_body(src, |tcx, body| {
        let mut checked = 0;
        for local in body.args_iter() {
            let ty::Adt(adt, _) = *body.local_decls[local].ty.kind() else { unreachable!() };
            let impls = tcx.inherent_impls(adt.did()).iter();
            for &def in impls.flat_map(|&imp| tcx.associated_item_def_ids(imp)) {
                if tcx.is_mir_available(def) {
                    let env = TypingEnv::post_analysis(tcx, def);
                    let checks = variants::check(tcx, env, tcx.optimized_mir(def));
                    assert_eq!(checks, Ok(()), "{def:?}");
                    checked += 1;
                }
            }
        }
        assert!(checked >= 90, "{checked}");
    });
    for src in [
        "pub fn f(o: Option<Result<u8, u16>>) -> u8 { match o { Some(Ok(x)) => x, _ => 0 } }",
        "pub fn f(o: &mut Option<u32>) { if let Some(x) = o { *x += 1; } }",
        // No value has the other variant.
        "pub fn f(r: Result<u8, std::convert::Infallible>) -> u8 { let Ok(x) = r; x }",
        "pub fn f(r: Result<u8, std::convert::Infallible>) -> u8 {
            match r { Ok(x) => x, Err(e) => match e {} }
        }",
    ] {
        with_body(src, |tcx, body| {
            let env = TypingEnv::fully_monomorphized();
            assert_eq!(variants::check(tcx, env, &body), Ok(()), "{src}: {body:?}");
        });
    }
    // The same holds in a library body that knows of no such type.
    let src = "pub fn f(r: Result<u8, std::convert::Infallible>) -> u8 {
        r.unwrap_or_else(|e| match e {})
    }";
    with_body(src, |tcx, body| assert_eq!(expanded(tcx, &body).len(), 1));
}

/// The blocks that a switch of `body` leads to for the values 0 and 1.
fn arms(body: &mir::Body<'_>) -> (mir::BasicBlock, [mir::BasicBlock; 2]) {
    let mut blocks = body.basic_blocks.iter_enumerated();
    blocks
        .find_map(|(bb, block)| match &block.terminator().kind {
            TerminatorKind::SwitchInt { targets, .. } => {
                Some((bb, [0, 1].map(|value| targets.target_for_value(value))))
            }
            _ => None,
        })
        .unwrap_or_else(|| panic!("{body:?}"))
}

fn end_with<'tcx>(body: &mut mir::Body<'tcx>, bb: mir::BasicBlock, kind: TerminatorKind<'tcx>) {
    body.basic_blocks_mut()[bb].terminator_mut().kind = kind;
}

/// Make `kind` the first statement of block `bb`.
fn put_first<'tcx>(body: &mut mir::Body<'tcx>, bb: mir::BasicBlock, kind: StatementKind<'tcx>) {
    let source_info = mir::SourceInfo::outermost(rustc_span::DUMMY_SP);
    let statements = &mut body.basic_blocks_mut()[bb].statements;
    statements.insert(0, mir::Statement::new(source_info, kind));
}

fn copy<'tcx>(to: mir::Place<'tcx>, from: mir::Place<'tcx>) -> StatementKind<'tcx> {
    let value = mir::Rvalue::Use(mir::Operand::Copy(from), mir::WithRetag::No);
    StatementKind::Assign(Box::new((to, value)))
}

/// Without a test of the variant on every way to it, a field has no meaning in
/// the model.
#[test]
fn a_field_of_an_untested_variant_is_refused() {
    let own =
        "pub fn f(o: Option<u32>, p: Option<u32>) -> u32 { match o { Some(x) => x, _ => 0 } }";
    let behind = "pub fn f(o: &mut Option<u32>, p: Option<u32>) -> u32 {
        match o { Some(x) => *x, _ => 0 } }";
    let element = "pub fn f(o: [Option<u32>; 2], i: usize) -> u32 {
        match o[i] { Some(x) => x, _ => 0 } }";
    let cases: [(&str, &str, Edit); 8] = [
        ("no test", own, |_, body| {
            let (switch, [_, some]) = arms(body);
            end_with(body, switch, TerminatorKind::Goto { target: some });
        }),
        ("test of the other variant", own, |_, body| {
            let (switch, [none, some]) = arms(body);
            let term = body.basic_blocks_mut()[switch].terminator_mut();
            let TerminatorKind::SwitchInt { targets, .. } = &mut term.kind else { panic!() };
            for target in targets.all_targets_mut() {
                *target = if *target == some { none } else { some };
            }
        }),
        ("test of another place", own, |_, body| {
            for stmt in &mut body.basic_blocks_mut()[mir::START_BLOCK].statements {
                if let StatementKind::Assign(assign) = &mut stmt.kind
                    && let mir::Rvalue::Discriminant(place) = &mut assign.1
                {
                    *place = local(2);
                }
            }
        }),
        ("write after the test", own, |_, body| {
            let (_, [_, some]) = arms(body);
            put_first(body, some, copy(local(1), local(2)));
        }),
        ("one way without a test", own, |_, body| {
            let (_, [none, some]) = arms(body);
            put_first(body, none, copy(local(1), local(2)));
            end_with(body, none, TerminatorKind::Goto { target: some });
        }),
        ("write behind the pointer", behind, |tcx, body| {
            let (_, [_, some]) = arms(body);
            put_first(body, some, copy(tcx.mk_place_deref(local(1)), local(2)));
        }),
        ("write through another pointer", own, |tcx, body| {
            // `_n = &raw mut _1` in block 0, and `*_n = copy _2` after the
            // test.
            let n = body.local_decls.len();
            point_to(tcx, body, 0, local(1));
            let (_, [_, some]) = arms(body);
            put_first(body, some, copy(tcx.mk_place_deref(local(n)), local(2)));
        }),
        ("another index", element, |_, _| {}),
    ];
    for (what, src, edit) in cases {
        with_body(src, |tcx, mut body| {
            edit(tcx, &mut body);
            let env = TypingEnv::fully_monomorphized();
            let err = variants::check(tcx, env, &body).expect_err(&format!("{what}: {body:?}"));
            assert!(err.starts_with("its MIR names a field of a variant that it has not"), "{err}");
        });
    }
}

/// A call of a function item through a trait becomes a direct call, unless a
/// pointer to the tuple of its arguments may exist.
#[test]
fn a_function_item_is_called_without_its_trait() {
    let src = "#![feature(fn_traits)]
        pub fn f(x: u32) -> u32 { g.call_once((x,)) } fn g(x: u32) -> u32 { x }";
    let callee = |tcx: TyCtxt<'_>, body: &mir::Body<'_>| {
        let term = &body.basic_blocks[mir::START_BLOCK].terminator().kind;
        let TerminatorKind::Call { func, args, .. } = term else { panic!("{term:?}") };
        (tcx.def_path_str(concrete_callee(func).unwrap().0), args.len())
    };
    with_body(src, |tcx, mut body| {
        let env = TypingEnv::fully_monomorphized();
        let direct = expand_library_calls(tcx, env, &body);
        assert_eq!(callee(tcx, &direct.body), ("g".into(), 1));
        assert_eq!(direct.body.local_decls.len(), body.local_decls.len() + 1);

        let term = &body.basic_blocks[mir::START_BLOCK].terminator().kind;
        let TerminatorKind::Call { args, .. } = term else { panic!("{term:?}") };
        let tuple = args[1].node.place().unwrap();
        point_to(tcx, &mut body, 0, tuple);
        let kept = expand_library_calls(tcx, env, &body);
        assert_eq!(callee(tcx, &kept.body), ("std::ops::FnOnce::call_once".into(), 2));
        let reason = &kept.kept[&mir::START_BLOCK];
        assert!(reason.contains("which the call passes, may exist"), "{reason}");
    });
}

/// A derived `==` compares the discriminants of both values first. After that
/// it tests the variant of one of them and assumes that of the other.
#[test]
fn an_assumption_about_a_variant_is_a_test() {
    let src = "pub fn f(a: &Result<u8, u16>, b: &Result<u8, u16>) -> bool { a.eq(b) }";
    with_body(src, |tcx, body| {
        let env = TypingEnv::fully_monomorphized();
        let eq = called(&body);
        let callee = ty::Instance::try_resolve(tcx, env, eq.def, eq.callee.args);
        let callee = callee.unwrap().unwrap();
        let eq = Library { callee, def: callee.def_id(), ..eq };
        let mut library = library_body(tcx, env, &eq).unwrap();
        assert_eq!(variants::check(tcx, env, &library), Ok(()), "{library:?}");

        let mut assumptions = 0;
        for stmt in library.basic_blocks_mut().iter_mut().flat_map(|block| &mut block.statements) {
            if let StatementKind::Intrinsic(intrinsic) = &stmt.kind
                && let mir::NonDivergingIntrinsic::Assume(_) = **intrinsic
            {
                stmt.make_nop(true);
                assumptions += 1;
            }
        }
        assert_eq!(assumptions, 2, "{library:?}");
        assert!(variants::check(tcx, env, &library).is_err(), "{library:?}");
    });
}

/// The library's overflow checks run exactly if the crate is compiled with
/// them.
#[test]
fn library_overflow_checks_follow_the_crate() {
    let src = "pub fn f(v: &[u32]) -> u32 { v.iter().sum() }";
    for checks in [true, false] {
        let configure = |opts: &mut rustc_session::config::Options| {
            opts.cg.overflow_checks = Some(checks);
        };
        with_configured_body(src, configure, |tcx, body| {
            let expansion = expand_library_calls(tcx, TypingEnv::fully_monomorphized(), &body);
            let is_check = |block: &&mir::BasicBlockData<'_>| {
                matches!(&block.terminator().kind, TerminatorKind::Assert { msg, .. }
                    if msg.is_optional_overflow_check())
            };
            let found = expansion.body.basic_blocks.iter().filter(is_check).count();
            assert_eq!(found, usize::from(checks));
        });
    }
}
