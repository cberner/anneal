// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Which generic definitions downstream crates can instantiate, and which
//! instances a crate has. `tests/rustc-capture` checks the resulting census.

use rustc_session::config::{CrateType, Options};

use super::*;
use crate::family::lower::tests::run_unit_tcx_with;

/// Run `check` on the generic definitions of a crate that has neither stubs nor
/// excluded traits.
fn with_generics(
    source: &str,
    crate_type: CrateType,
    check: impl FnOnce(TyCtxt<'_>, &GenericIndex, &BTreeSet<u32>) + Send,
) {
    let configure = |opts: &mut Options| {
        opts.crate_types = vec![crate_type];
        opts.unstable_features = rustc_feature::UnstableFeatures::Allow;
    };
    run_unit_tcx_with("generics", source, configure, |tcx| {
        let body_owners = tcx.hir_body_owners().map(|def| def.local_def_index.as_u32()).collect();
        let (exclusions, stubs) = (ExclusionIndex::default(), StubIndex::default());
        let generics = GenericIndex::new(tcx, &body_owners, &exclusions, &stubs);
        check(tcx, &generics, &body_owners);
    });
}

/// The paths of the instances that a crate and `roots` use, in order.
fn used<'tcx>(
    tcx: TyCtxt<'tcx>,
    generics: &GenericIndex,
    body_owners: &BTreeSet<u32>,
    roots: Vec<ty::Instance<'tcx>>,
) -> Vec<String> {
    let instances = generics.used_instances(tcx, body_owners, roots).unwrap();
    let mut paths: Vec<_> =
        instances.into_iter().map(|instance| extract::instance_path(tcx, instance)).collect();
    paths.sort();
    paths
}

/// Capture refuses a closure in a generic function in the other two profiles.
/// So there it is not covered through its instances, and a function still is.
#[test]
fn closures_are_covered_only_in_the_default_profile() {
    use ir::AliasingMode::{ConcurrentV2, NoAliasingV2, TreeBorrowsV3};
    let source = "pub fn f() { g(0u8) } fn g<T>(t: T) { let h = |_: T| (); h(t) }";
    with_generics(source, CrateType::Rlib, |tcx, _, body_owners| {
        for mode in [NoAliasingV2, TreeBorrowsV3, ConcurrentV2] {
            let _scope = mode.enter();
            let (exclusions, stubs) = (ExclusionIndex::default(), StubIndex::default());
            let generics = GenericIndex::new(tcx, body_owners, &exclusions, &stubs);
            let covers = |kind| generics.covered_callables(tcx).any(|d| tcx.def_kind(d) == kind);
            assert!(covers(DefKind::Fn), "{mode:?}");
            assert_eq!(covers(DefKind::Closure), mode == NoAliasingV2, "{mode:?}");
        }
    });
}

#[test]
fn downstream_use_finds_what_other_crates_can_instantiate() {
    for (name, source, open, instances) in [
        (
            "arguments_passed_on",
            "pub fn api<T: Copy>(t: T) { on_t(t); on_u8(7u8) }
             fn on_t<T>(_t: T) {}
             fn on_u8<T>(_t: T) {}",
            &["api", "on_t"][..],
            &["on_u8::<u8>"][..],
        ),
        (
            "body_of_a_closure",
            "pub fn api<T: Copy>(t: T) { (|| on_t(t))() }
             fn on_t<T>(_t: T) {}",
            &["api", "api::{closure#0}", "on_t"],
            &[],
        ),
        (
            // The closure is not covered through its instances, because its
            // constant is no function.
            "body_of_a_closure_in_a_constant",
            "pub struct S<T>(T);
             impl<T: Copy> S<T> { pub const CALL: fn(T) = |t| on_t(t); }
             fn on_t<T>(_t: T) {}",
            &["S::<T>::CALL", "on_t"],
            &[],
        ),
        (
            // Only downstream crates call the closures.
            "closures_behind_impl_trait",
            "pub fn checker() -> impl Fn() { || item(1u8) }
             pub fn made() -> impl Fn() { maker(1u16) }
             fn maker<T: Copy>(t: T) -> impl Fn() { move || item(t) }
             fn item<T>(_t: T) {}",
            &[],
            &["item::<u16>", "item::<u8>", "maker::<u16>", "maker::<u16>::{closure#0}"],
        ),
        (
            "promoted_constant",
            "pub fn api<T: 'static>(t: T) { let f: &'static fn(T) = &(on_t::<T> as _); f(t) }
             fn on_t<T>(_t: T) {}",
            &["api", "on_t"],
            &[],
        ),
        (
            "drop_of_a_private_field",
            "pub struct Outer(#[allow(dead_code)] Inner<u8>);
             struct Inner<T>(T);
             impl<T> Drop for Inner<T> { fn drop(&mut self) {} }",
            &["<Inner<T> as core::ops::drop::Drop>::drop"],
            &[],
        ),
        (
            "returned_impl_trait",
            "struct Steps<T>(T);
             impl<T> Iterator for Steps<T> {
                 type Item = T;
                 fn next(&mut self) -> Option<T> { None }
             }
             pub fn steps() -> impl Iterator<Item = u8> { Steps(3) }",
            &["<Steps<T> as core::iter::traits::iterator::Iterator>::next"],
            &[],
        ),
        (
            // `api` names neither the method of the impl nor `inherited`.
            "methods_of_a_bound",
            "trait Hidden { fn m(&self); fn inherited(&self) {} }
             pub struct Wrap<T>(pub T);
             impl<T> Hidden for Wrap<T> { fn m(&self) {} }
             #[allow(private_bounds)] pub fn api<P: Hidden>(p: &P) { p.m() }",
            &["<Wrap<T> as Hidden>::m", "Hidden::inherited", "api"],
            &[],
        ),
        (
            "trait_that_others_can_implement",
            "pub trait Open { fn go(&self) {} }
             impl Open for u8 {}",
            &["Open::go"],
            &[],
        ),
        (
            "method_with_its_own_parameter",
            "trait Hidden { fn go<U>(&self, _u: U) {} }
             impl Hidden for u8 {}
             pub fn api<U>(u: U) { 1u8.go(u) }",
            &["Hidden::go", "api"],
            &[],
        ),
        (
            // The privacy pass does not look behind `Outer::Part`.
            "associated_type_of_impl_trait",
            "pub trait Inner { fn m<T>(&self, t: T); }
             pub trait Outer { type Part: Inner; fn part(&self) -> Self::Part; }
             struct A;
             struct B;
             impl Inner for B { fn m<T>(&self, t: T) { on_t(t) } }
             impl Outer for A { type Part = B; fn part(&self) -> B { B } }
             fn on_t<T>(_t: T) {}
             pub fn get() -> impl Outer { A }",
            &["<B as Inner>::m", "on_t"],
            &[],
        ),
        (
            // A crate that implements `Open` creates a vtable with `go`.
            "private_supertrait",
            "trait Hidden { fn go(&self); }
             impl<T> Hidden for T { fn go(&self) { on_t::<T>() } }
             fn on_t<T>() {}
             #[allow(private_bounds)] pub trait Open: Hidden { fn own(&self); }",
            &["<T as Hidden>::go", "on_t"],
            &[],
        ),
        (
            "no_public_generic_item",
            "struct Steps<T>(T);
             impl<T: Copy> Iterator for Steps<T> {
                 type Item = T;
                 fn next(&mut self) -> Option<T> { Some(self.0) }
             }
             pub fn step() -> Option<u8> { Steps(3).next() }",
            &[],
            &["<Steps<u8> as core::iter::traits::iterator::Iterator>::next"],
        ),
        (
            "private_module",
            "mod m {
                 pub struct Solver<T>(pub T);
                 impl<T> Solver<T> { pub fn run(&self) {} }
             }
             pub fn api<T>(_t: T) { m::Solver(1u8).run() }",
            &["api"],
            &["m::Solver::<u8>::run"],
        ),
        (
            "private_trait",
            "trait Hidden { fn go(&self) {} }
             impl Hidden for u8 {}
             pub fn api<T>(_t: T) { 1u8.go() }",
            &["api"],
            &["<u8 as Hidden>::go"],
        ),
        (
            // Nothing in the crate calls any of these functions.
            "functions_behind_impl_trait",
            "fn item<T>(_t: T) -> u8 { 1 }
             fn nested<T>() -> impl Fn(T) -> u8 { item::<T> }
             trait Hidden { fn go(&self) -> u8 { 1 } }
             impl Hidden for u8 {}
             pub trait Make { fn make(&self) -> impl Fn(u32) -> u8; }
             impl Make for u8 { fn make(&self) -> impl Fn(u32) -> u8 { item::<u32> } }
             pub fn mapped() -> impl Iterator<Item = u8> { (0..3).map(item::<u8>) }
             pub fn passed_on() -> impl Fn(u16) -> u8 { nested::<u16>() }
             pub fn method() -> impl Fn(&u8) -> u8 { <u8 as Hidden>::go }",
            &[],
            &[
                "<u8 as Hidden>::go",
                "item::<u16>",
                "item::<u32>",
                "item::<u8>",
                "nested::<u16>",
            ],
        ),
    ] {
        with_generics(source, CrateType::Rlib, |tcx, generics, body_owners| {
            let downstream = generics.downstream_use(tcx, ir::CrateType::Lib).unwrap();
            let mut found: Vec<_> =
                downstream.open.iter().map(|&def| extract::canonical_def_path(tcx, def)).collect();
            found.sort();
            assert_eq!(found, open, "{name}");
            assert_eq!(used(tcx, generics, body_owners, downstream.fixed), instances, "{name}");
            // No crate can depend on a binary.
            let of_binary = generics.downstream_use(tcx, ir::CrateType::Bin).unwrap();
            assert!(of_binary.open.is_empty() && of_binary.fixed.is_empty(), "{name}");
        });
    }
}

/// Whether downstream crates can instantiate `m::Un::g` in a crate that also
/// has `item`. No name but the private ones leads to `m::Un`.
fn opens_unnamed_type(item: &str) -> bool {
    let source = format!(
        "#![allow(private_bounds, private_interfaces, dead_code)]
         mod m {{
             pub struct Un;
             impl Un {{ pub fn g<T>(&self, _t: T) {{}} fn private<T>(&self, _t: T) {{}} }}
         }}
         trait Leads {{ type To; }}
         trait Convert<T> {{}}
         struct Private;
         impl Leads for Private {{ type To = m::Un; }}
         impl Convert<m::Un> for Private {{}}
         impl Convert<m::Un> for u8 {{}}
         {item}"
    );
    let mut is_open = false;
    with_generics(&source, CrateType::Rlib, |tcx, generics, _| {
        let downstream = generics.downstream_use(tcx, ir::CrateType::Lib).unwrap();
        let mut paths = downstream.open.iter().map(|&def| extract::canonical_def_path(tcx, def));
        assert!(!paths.clone().any(|path| path == "m::Un::private"), "{item}");
        is_open = paths.any(|path| path == "m::Un::g");
    });
    is_open
}

/// Downstream code can use a public item that names something private if rustc
/// computes or infers a public type from it.
#[test]
fn downstream_use_finds_types_that_a_private_name_leads_to() {
    for item in [
        "pub struct S { pub f: <Private as Leads>::To }",
        "pub enum E { V(<Private as Leads>::To) }",
        "pub static S: <Private as Leads>::To = m::Un;",
        "pub const C: <Private as Leads>::To = m::Un;",
        "pub type A = <Private as Leads>::To;",
        "pub fn f(_: fn(<Private as Leads>::To)) {}",
        "pub fn f(_: impl Fn(<Private as Leads>::To)) {}",
        "impl Iterator for Private {
             type Item = <Private as Leads>::To;
             fn next(&mut self) -> Option<m::Un> { None }
         }
         pub fn f() -> impl Iterator<Item = <Private as Leads>::To> { Private }",
        "pub trait T { type X: Into<<Private as Leads>::To>; }",
        "pub trait T { const X: Option<<Private as Leads>::To>; }",
        "pub struct S<T = <Private as Leads>::To>(pub T);",
        "pub struct S<T: Leads>(pub T::To);",
        "pub trait T<X> {} impl T<<Private as Leads>::To> for u8 {}",
        "pub trait T {} impl T for <Private as Leads>::To {}",
        "pub struct S<T>(T); impl S<<Private as Leads>::To> { pub fn f() {} }",
        "pub trait T<X> {} impl<X> T<X> for u8 where Private: Leads<To = X> {}",
        "pub trait T<X> {} impl<X> T<X> for u8 where Private: Convert<X> {}",
        "pub trait T<X>: Convert<X> {}",
        "pub fn f<X>() -> X where Private: Convert<X> { loop {} }",
        "pub fn f<T: Convert<X>, X>(_: T) -> X { loop {} }",
    ] {
        assert!(opens_unnamed_type(item), "{item}");
    }
    // rustc refuses downstream code whose types name something private, and
    // such code never sees the type of a private function.
    for item in [
        "",
        "pub struct S; impl From<Private> for S { fn from(_: Private) -> S { S } }",
        "pub fn f(_: Private) {}",
        "fn f() -> impl Iterator<Item = <Private as Leads>::To> { None.into_iter() }",
    ] {
        assert!(!opens_unnamed_type(item), "{item}");
    }
}

#[test]
fn downstream_use_finds_the_functions_that_constants_point_to() {
    for (constants, open_body, instances) in [
        (
            "const F: fn(X) = on_t::<X>;",
            "(Holder::<u8>::F)(1)",
            &["on_t::<u8>"][..],
        ),
        (
            "const F: &'static dyn Fn(X) = &on_t::<X>;",
            "(Holder::<u8>::F)(1)",
            &["on_t::<u8>"],
        ),
        (
            "const F: &'static [Option<fn(X)>] = &[None, Some(|x| on_t(x))];",
            "Holder::<u8>::F[1].unwrap()(1)",
            &["on_t::<u8>"],
        ),
        (
            "const F: fn(X) = <X as Hidden>::G;",
            "(Holder::<u8>::F)(1)",
            &["on_t::<u8>"],
        ),
        // `T` can be any type that implements the private trait.
        ("", "(T::G)(t)", &["on_t::<u16>", "on_t::<u8>"]),
    ] {
        let source = format!(
            "struct Holder<X>(core::marker::PhantomData<X>);
             impl<X: Hidden> Holder<X> {{ {constants} }}
             trait Hidden: Copy + 'static {{ const G: fn(Self) = on_t::<Self>; }}
             impl Hidden for u8 {{}}
             impl Hidden for u16 {{}}
             fn on_t<T>(_t: T) {{}}
             #[allow(private_bounds)] pub fn api<T: Hidden>(t: T) {{ {open_body} }}"
        );
        with_generics(&source, CrateType::Rlib, |tcx, generics, body_owners| {
            let downstream = generics.downstream_use(tcx, ir::CrateType::Lib).unwrap();
            let on_t = tcx.iter_local_def_id().find(|&def| {
                generics.contains(def) && extract::canonical_def_path(tcx, def) == "on_t"
            });
            assert!(!downstream.open.contains(&on_t.unwrap()), "{constants} {open_body}");
            let used = used(tcx, generics, body_owners, downstream.fixed);
            assert_eq!(used, instances, "{constants} {open_body}");
        });
    }
}

/// A trait that no other crate can name or implement, with these items, and the
/// functions that they name. Downstream crates can use the items through `Api`.
fn sealed_trait(items: &str) -> String {
    format!(
        "mod m {{ use super::*; pub trait Sealed: Copy + 'static {{ {items} }} }}
         impl m::Sealed for u8 {{}}
         impl m::Sealed for u16 {{}}
         pub trait Api: m::Sealed {{}}
         fn on_t<T>(_t: T) {{}}
         const fn pointer<T>() -> fn(T) {{ on_t::<T> }}
         fn item<T>() -> impl Fn(T) {{ on_t::<T> }}"
    )
}

/// Downstream crates can call what a provided item hands out for each impl.
#[test]
fn used_instances_include_those_that_provided_items_name() {
    for items in [
        "const F: fn(Self) = on_t::<Self>;",
        "const F: fn(Self) = pointer::<Self>();",
        "const F: Option<fn(Self)> = Some(Self::G); const G: fn(Self) = on_t::<Self>;",
        "fn go(&self) -> impl Fn(Self) { on_t::<Self> }",
        "fn go(&self) -> impl Fn(Self) { item::<Self>() }",
        "fn go(&self) -> (u8, impl Fn(Self)) { (1, |x| on_t(x)) }",
    ] {
        with_generics(&sealed_trait(items), CrateType::Rlib, |tcx, generics, body_owners| {
            let downstream = generics.downstream_use(tcx, ir::CrateType::Lib).unwrap();
            assert!(downstream.open.is_empty(), "{items}");
            let methods = inherited_methods(tcx, &ExclusionIndex::default()).unwrap().into_iter();
            let methods = methods.map(|(def, args)| ty::Instance::new_raw(def, args));
            let roots = methods.chain(downstream.fixed).collect();
            let mut used = used(tcx, generics, body_owners, roots);
            used.retain(|path| path.starts_with("on_t"));
            assert_eq!(used, ["on_t::<u16>", "on_t::<u8>"], "{items}");
        });
    }
}

/// rustc evaluates a constant only if something reads it, and evaluating one
/// can fail.
#[test]
fn downstream_use_evaluates_only_constants_that_can_be_read() {
    let failing = "assert!(size_of::<Self>() == 1)";
    let private = format!(
        "trait Hidden: Sized {{ const F: Option<fn(Self)> = {{ {failing}; None }}; }}
         impl Hidden for u16 {{}}
         #[allow(private_bounds)] pub trait Api: Hidden {{}}"
    );
    for source in [sealed_trait(&format!("const OK: () = {failing};")), private] {
        with_generics(&source, CrateType::Rlib, |tcx, generics, _| {
            let downstream = generics.downstream_use(tcx, ir::CrateType::Lib).unwrap();
            assert!(downstream.fixed.is_empty(), "{source}");
            assert!(tcx.dcx().has_errors().is_none(), "{source}");
        });
    }
}

/// [`GenericIndex::downstream_use`] relies on these results of rustc's privacy
/// pass for the methods that downstream crates call on a value of type `Pub`.
#[test]
fn items_of_an_impl_are_reachable_if_its_trait_is() {
    let source = "pub struct Pub<T>(T);
         pub trait Open { fn open(&self); }
         trait Hidden { fn hidden(&self); }
         impl<T> Open for Pub<T> { fn open(&self) {} }
         impl<T> Hidden for Pub<T> { fn hidden(&self) {} }
         impl<T> Pub<T> { pub fn public(&self) {} fn private(&self) {} }
         struct Priv<T>(T);
         impl<T> Open for Priv<T> { fn open(&self) {} }";
    with_generics(source, CrateType::Rlib, |tcx, generics, _| {
        let items = tcx.iter_local_def_id().filter(|&def| generics.contains(def));
        let mut reachable: Vec<_> = items
            .map(|def| (extract::canonical_def_path(tcx, def), is_reachable(tcx, def)))
            .collect();
        reachable.sort();
        let expected = [
            ("<Priv<T> as Open>::open", false),
            ("<Pub<T> as Hidden>::hidden", false),
            ("<Pub<T> as Open>::open", true),
            ("Pub::<T>::private", false),
            ("Pub::<T>::public", true),
        ];
        assert_eq!(reachable, expected.map(|(path, reachable)| (path.to_owned(), reachable)));
    });
}

#[test]
fn every_definition_is_open_with_an_unstable_language_feature() {
    let source = "fn on_t<T>(_t: T) {} pub fn f() { on_t(1u8) }";
    for (feature, open) in [("", 0), ("#![feature(trait_alias)]", 1), ("#![feature(test)]", 0)] {
        with_generics(&format!("{feature} {source}"), CrateType::Rlib, |tcx, generics, _| {
            let downstream = generics.downstream_use(tcx, ir::CrateType::Lib).unwrap();
            assert_eq!(downstream.open.len(), open, "{feature}");
        });
    }
}

#[test]
fn used_instances_include_those_of_code_that_capture_does_not_read() {
    for (source, crate_type, instance) in [
        (
            // rustc does not compile a private function that nothing calls.
            "#[allow(dead_code)] fn dead(x: u8) { helper(x) }
             fn helper<T>(_t: T) {}",
            CrateType::Rlib,
            "helper::<u8>",
        ),
        (
            // The bound of `twice` never holds, so there is no code to compile.
            "pub struct Shared<'a>(&'a u8);
             impl<'a> Shared<'a> {
                 pub fn twice(&self) -> Self where Self: Clone { self.clone() }
             }
             pub fn f() { helper(1u8) }
             fn helper<T>(_t: T) {}",
            CrateType::Rlib,
            "helper::<u8>",
        ),
        (
            // The function that calls `main` belongs to the standard library.
            "use std::process::{ExitCode, Termination};
             struct Exit<T>(T);
             impl<T> Termination for Exit<T> { fn report(self) -> ExitCode { ExitCode::SUCCESS } }
             fn main() -> Exit<u8> { Exit(0) }",
            CrateType::Executable,
            "<Exit<u8> as std::process::Termination>::report",
        ),
    ] {
        with_generics(source, crate_type, |tcx, generics, body_owners| {
            assert_eq!(used(tcx, generics, body_owners, Vec::new()), [instance]);
        });
    }
}

#[test]
fn coverage_is_complete_only_with_every_instance() {
    let source = "pub fn open<T>(_t: T) {}
         fn closed<T>(_t: T) {}
         struct Private<T>(T);
         impl<T> Private<T> { const SIZE: usize = 1; }";
    with_generics(source, CrateType::Rlib, |tcx, generics, _| {
        let downstream = generics.downstream_use(tcx, ir::CrateType::Lib).unwrap();
        let is_complete = |path: &str, instances: &[&str]| {
            let def = tcx.iter_local_def_id().find(|&def| {
                generics.contains(def) && extract::canonical_def_path(tcx, def) == path
            });
            let instances = instances.iter().map(|path| path.to_string()).collect();
            GenericIndex::coverage(tcx, def.unwrap(), instances, &downstream).1
        };
        assert!(is_complete("closed", &["closed::<u8>"]));
        assert!(!is_complete("closed", &[]));
        assert!(!is_complete("open", &["open::<u8>"]));
        assert!(is_complete("Private::<T>::SIZE", &[]));
    });
}
