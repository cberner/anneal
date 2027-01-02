// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Whole-crate coverage of generic functions and constants through their
//! instances.

use std::process::{Command, Output};

use super::common::*;

/// What the census says about one generic definition.
#[derive(Debug, PartialEq)]
struct Coverage {
    path: String,
    /// Whether the claim covers every instance.
    selected: bool,
    downstream: bool,
    instances: Vec<String>,
}

fn coverage(path: &str, selected: bool, downstream: bool, instances: &[&str]) -> Coverage {
    let instances = instances.iter().map(|path| path.to_string()).collect();
    Coverage { path: path.into(), selected, downstream, instances }
}

/// Every instance of the definition is captured.
fn covered(path: &str, instances: &[&str]) -> Coverage {
    coverage(path, true, false, instances)
}

/// Downstream crates can instantiate the definition with other arguments.
fn open(path: &str, instances: &[&str]) -> Coverage {
    coverage(path, false, true, instances)
}

/// Capture `source` in crate scope. Return the paths of the captured bodies
/// and the census entries of the generic definitions.
fn capture_crate(source: &str, args: &[&str]) -> (Vec<String>, Vec<Coverage>) {
    let fixture = Capture::new(source.as_bytes());
    let output = fixture.command().arg("--scope=crate").args(args).output().unwrap();
    assert!(output.status.success(), "{} {}", stdout(&output), stderr(&output));
    let manifest = fixture.manifest();
    let strings = |value: &serde_json::Value| -> Vec<String> {
        value.as_array().unwrap().iter().map(|s| s.as_str().unwrap().to_owned()).collect()
    };
    let bodies = manifest["program"]["bodies"].as_array().unwrap().iter();
    let bodies = bodies.map(|body| {
        body["identity"].as_str().unwrap().strip_prefix("rust-path-v1::").unwrap().to_owned()
    });
    let mut generics = Vec::new();
    for item in manifest["census"].as_array().unwrap() {
        let Some(generic) = item.get("generic") else { continue };
        assert_eq!(item["required"], true, "{item}");
        assert_eq!(item["has_body"], true, "{item}");
        generics.push(Coverage {
            path: item["path"].as_str().unwrap().into(),
            selected: item["selected"].as_bool().unwrap(),
            downstream: generic["instantiable_downstream"].as_bool().unwrap(),
            instances: strings(&generic["instances"]),
        });
    }
    (bodies.collect(), generics)
}

#[test]
fn crate_scope_covers_generic_items_through_their_instances() {
    // The definitions are those of the issue that asked for this. Downstream
    // crates can choose their arguments, so the claim covers only the
    // instances that this crate has.
    let (bodies, generics) = capture_crate(
        "
pub fn pair<T: Copy>(a: T, b: T) -> (T, T) { (b, a) }
pub struct Wrap<T> { pub v: T }
impl<T: Copy> Wrap<T> { pub fn get(&self) -> T { self.v } }
pub trait Matrix {
    fn width(&self) -> usize;
    fn twice(&self) -> usize { self.width() * 2 }
}

pub struct Dense { pub w: usize }
impl Matrix for Dense { fn width(&self) -> usize { self.w } }
pub fn use_pair(x: u32) -> u32 { pair(x, 1).0 }
pub fn use_wrap(x: &Wrap<u16>) -> u16 { x.get() }
",
        &[],
    );
    assert_eq!(
        bodies,
        [
            "<Dense as Matrix>::width",
            "use_pair",
            "use_wrap",
            "pair::<u32>",
            "Wrap::<u16>::get",
            "<Dense as Matrix>::twice"
        ]
    );
    assert_eq!(
        generics,
        [
            open("pair", &["pair::<u32>"]),
            open("Wrap::<T>::get", &["Wrap::<u16>::get"]),
            open("Matrix::twice", &["<Dense as Matrix>::twice"]),
        ]
    );
}

/// A solver that is generic over its private matrix type, as in `raptorq`.
const SOLVER: &str = "
trait Matrix {
    const SCALE: usize = 2;
    fn width(&self) -> usize;
    fn twice(&self) -> usize { self.width().wrapping_mul(Self::SCALE) }
    fn never_called(&self) -> usize { self.width() }
}
struct Dense { w: usize }
struct Sparse { w: u32 }
impl Matrix for Dense { fn width(&self) -> usize { self.w } }
impl Matrix for Sparse {
    fn width(&self) -> usize { self.w as usize }
    fn twice(&self) -> usize { 7 }
}
struct Solver<M> { matrix: M }
impl<M: Matrix> Solver<M> { fn run(&self) -> usize { self.matrix.twice() } }
fn solve<M: Matrix>(matrix: M) -> usize { Solver { matrix }.run() }
#[allow(dead_code)]
fn unused<T: Copy>(t: T) -> T { t }
pub fn dense(w: usize) -> usize { solve(Dense { w }) }
pub fn sparse(w: u32) -> usize { solve(Sparse { w }) }
";

fn solver_coverage() -> Vec<Coverage> {
    vec![
        covered("Matrix::SCALE", &[]),
        covered("Matrix::twice", &["<Dense as Matrix>::twice"]),
        covered(
            "Matrix::never_called",
            &["<Dense as Matrix>::never_called", "<Sparse as Matrix>::never_called"],
        ),
        covered("Solver::<M>::run", &["Solver::<Dense>::run", "Solver::<Sparse>::run"]),
        covered("solve", &["solve::<Dense>", "solve::<Sparse>"]),
        // Nothing was verified about a function without instances.
        coverage("unused", false, false, &[]),
    ]
}

#[test]
fn crate_scope_covers_private_generic_items_completely() {
    let (_, generics) = capture_crate(SOLVER, &[]);
    assert_eq!(generics, solver_coverage());

    // A public generic function changes nothing for the others, although
    // downstream crates run `solve::<Dense>` through it.
    let source = format!(
        "{SOLVER}
pub fn count<T: Copy>(_t: T) -> usize {{ solve(Dense {{ w: 3 }}) }}
"
    );
    let (_, generics) = capture_crate(&source, &[]);
    let mut expected = solver_coverage();
    expected.push(open("count", &[]));
    assert_eq!(generics, expected);

    // No crate depends on a binary, whatever is public in it.
    let (_, generics) = capture_crate(
        "
pub fn id<T: Copy>(t: T) -> T { t }
struct Guard<T: Copy>(T);
impl<T: Copy> Drop for Guard<T> { fn drop(&mut self) { id(self.0); } }
fn main() { id(1u8); }
",
        &["--crate-type=bin"],
    );
    let drop = coverage("<Guard<T> as core::ops::drop::Drop>::drop", false, false, &[]);
    assert_eq!(generics, [covered("id", &["id::<u8>"]), drop]);
}

/// Each instance of a generic function has closures of its own. The claim
/// covers them through the instances that run, like the function around them.
#[test]
fn crate_scope_covers_the_closures_of_generic_functions() {
    let (bodies, generics) = capture_crate(
        "
fn scale<T: Copy + Into<u32>>(x: T, by: u32) -> u32 {
    let term = move |x: T| x.into() ^ by;
    let twice = move |x: T| term(x) ^ term(x);
    twice(x)
}
pub fn byte(x: u8) -> u32 { scale(x, 3) }
pub fn half(x: u16) -> u32 { scale(x, 5) }
",
        &[],
    );
    let instances = [
        "scale::<u8>",
        "scale::<u16>",
        "scale::<u8>::{closure#1}",
        "scale::<u16>::{closure#1}",
        "scale::<u8>::{closure#0}",
        "scale::<u16>::{closure#0}",
    ];
    assert_eq!(bodies, [&["byte", "half"], &instances[..]].concat());
    assert_eq!(
        generics,
        [
            covered("scale", &["scale::<u16>", "scale::<u8>"]),
            covered(
                "scale::{closure#0}",
                &["scale::<u16>::{closure#0}", "scale::<u8>::{closure#0}"],
            ),
            covered(
                "scale::{closure#1}",
                &["scale::<u16>::{closure#1}", "scale::<u8>::{closure#1}"],
            ),
        ]
    );

    // Downstream crates choose the type that the closure takes, and `apply`
    // takes the closure.
    let (_, generics) = capture_crate(
        "
pub fn api<T: Copy>(t: T) -> T { apply(|x: T| x, t) }
fn apply<F: Fn(T) -> T, T: Copy>(f: F, t: T) -> T { f(t) }
pub fn local(x: u8) -> u8 { api(x) }
",
        &[],
    );
    assert_eq!(
        generics,
        [
            open("api", &["api::<u8>"]),
            open("api::{closure#0}", &["api::<u8>::{closure#0}"]),
            open("apply", &["apply::<{closure@api::<u8>::{closure#0}}, u8>"]),
        ]
    );

    // Only the library calls this closure, whose call has a contract.
    let (bodies, generics) = capture_crate(
        "
fn sort<T: Copy>(v: &mut [(u32, T)]) { v.sort_unstable_by_key(|x| x.0) }
pub fn sorted(v: &mut [(u32, u8)]) { sort(v) }
",
        &[],
    );
    assert_eq!(bodies, ["sorted", "sort::<u8>", "sort::<u8>::{closure#0}"]);
    assert_eq!(
        generics,
        [
            covered("sort", &["sort::<u8>"]),
            covered("sort::{closure#0}", &["sort::<u8>::{closure#0}"]),
        ]
    );
}

/// The other two profiles cover the closures in the same way. Each instance of
/// the function has a type of its own for the closure, and so a body of its
/// own.
#[test]
fn crate_scope_covers_the_closures_of_generic_functions_in_every_profile() {
    let source = "
fn keep<T>(x: T) -> T { let f = |a: T| a; f(x) }
fn pick<T: Copy, const N: usize>(x: T) -> usize { let f = move |_: T| N; f(x) }
pub fn byte(x: u8) -> u8 { keep(x) }
pub fn half(x: u16) -> u16 { keep(x) }
pub fn sizes(x: u8) -> usize { pick::<u8, 3>(x) + pick::<u8, 5>(x) }
pub fn open<T: Copy>(x: T) -> T { let f = |a: T| a; f(x) }
pub fn opened(x: u8) -> u8 { open(x) }
";
    for mode in [&[][..], &["--experimental-tree-borrows"], &["--concurrent"]] {
        let (bodies, generics) = capture_crate(source, mode);
        for closure in [
            "keep::<u8>::{closure#0}",
            "keep::<u16>::{closure#0}",
            "pick::<u8, 3>::{closure#0}",
            "pick::<u8, 5>::{closure#0}",
            "open::<u8>::{closure#0}",
        ] {
            assert_eq!(bodies.iter().filter(|b| *b == closure).count(), 1, "{mode:?}: {bodies:?}");
        }
        assert_eq!(
            generics,
            [
                covered("keep", &["keep::<u16>", "keep::<u8>"]),
                covered(
                    "keep::{closure#0}",
                    &["keep::<u16>::{closure#0}", "keep::<u8>::{closure#0}"]
                ),
                covered("pick", &["pick::<u8, 3>", "pick::<u8, 5>"]),
                covered(
                    "pick::{closure#0}",
                    &["pick::<u8, 3>::{closure#0}", "pick::<u8, 5>::{closure#0}"]
                ),
                // A downstream crate can choose another `T`.
                open("open", &["open::<u8>"]),
                open("open::{closure#0}", &["open::<u8>::{closure#0}"]),
            ],
            "{mode:?}"
        );
    }
}

/// Each crate has a definition that downstream crates can instantiate only
/// indirectly.
#[test]
fn crate_scope_follows_the_arguments_that_downstream_crates_choose() {
    for (name, source, expected) in [
        (
            // `on_t` takes the caller's type, and `on_u8` never does. Only
            // `api` uses `on_u8`, so its body names the instance to capture.
            "through_a_call",
            "
pub fn api<T: Copy>(t: T) -> (T, u8) { (on_t(t), on_u8(7)) }
fn on_t<T: Copy>(t: T) -> T { deeper(t) }
fn deeper<T: Copy>(t: T) -> T { t }
fn on_u8<T: Copy>(t: T) -> T { deeper_u8(t) }
fn deeper_u8<T: Copy>(t: T) -> T { t }
",
            vec![
                open("api", &[]),
                open("on_t", &[]),
                open("deeper", &[]),
                covered("on_u8", &["on_u8::<u8>"]),
                covered("deeper_u8", &["deeper_u8::<u8>"]),
            ],
        ),
        (
            "function_item_in_a_type",
            "
pub fn api<T: Copy>(t: T) -> T { apply(helper::<T>, t) }
fn apply<F: Copy, T: Copy>(_f: F, t: T) -> T { t }
fn helper<T: Copy>(t: T) -> T { t }
",
            vec![open("api", &[]), open("apply", &[]), open("helper", &[])],
        ),
        (
            "promoted_function_pointer",
            "
pub fn api<T: Copy + 'static>(t: T) -> T {
    let f: &'static fn(T) -> T = &(helper::<T> as fn(T) -> T);
    f(t)
}
fn helper<T: Copy>(t: T) -> T { t }
",
            vec![open("api", &[]), open("helper", &[])],
        ),
        (
            // Downstream crates drop the private field of `Outer`.
            "drop_glue",
            "
pub struct Outer(#[allow(dead_code)] Inner<u8>);
struct Inner<T: Copy>(T);
impl<T: Copy> Drop for Inner<T> { fn drop(&mut self) { helper(self.0) } }
fn helper<T: Copy>(_t: T) {}
impl Default for Outer { fn default() -> Self { loop {} } }
",
            vec![open("<Inner<T> as core::ops::drop::Drop>::drop", &[]), open("helper", &[])],
        ),
        (
            "trait_of_a_bound",
            "
trait Hidden { fn m(&self) -> u8; fn n(&self) -> u8 { 1 } }
pub struct Wrap<T>(pub T);
impl<T> Hidden for Wrap<T> { fn m(&self) -> u8 { helper::<T>() } }
fn helper<T>() -> u8 { 2 }
#[allow(private_bounds)]
pub fn api<P: Hidden>(p: &P) -> u8 { p.m() }
",
            vec![
                open("Hidden::n", &[]),
                open("<Wrap<T> as Hidden>::m", &[]),
                open("helper", &[]),
                open("api", &[]),
            ],
        ),
        (
            "returned_impl_trait",
            "
struct Steps<T>(T);
impl<T: Copy> Iterator for Steps<T> {
    type Item = T;
    fn next(&mut self) -> Option<T> { helper(self.0) }
}
fn helper<T>(_t: T) -> Option<T> { None }
pub fn steps() -> impl Iterator<Item = u32> { Steps(3) }
",
            vec![
                open("<Steps<T> as core::iter::traits::iterator::Iterator>::next", &[]),
                open("helper", &[]),
            ],
        ),
        (
            // The types behind `impl Outer` and `impl Outer::Part` are private.
            "associated_type_of_impl_trait",
            "
pub trait Inner { fn m<T: Copy>(&self, t: T) -> T; }
pub trait Outer { type Part: Inner; fn part(&self) -> Self::Part; }
struct A;
struct B;
impl Inner for B { fn m<T: Copy>(&self, t: T) -> T { helper(t) } }
impl Outer for A { type Part = B; fn part(&self) -> B { B } }
fn helper<T: Copy>(t: T) -> T { t }
pub fn get() -> impl Outer { A }
pub fn local() -> u8 { B.m(1) }
",
            vec![open("<B as Inner>::m", &["<B as Inner>::m::<u8>"]), open("helper", &["helper::<u8>"])],
        ),
        (
            // A crate that implements `Open` creates a vtable with `go`.
            "vtable_with_a_private_supertrait",
            "
trait Hidden { fn go(&self) -> u8; }
impl<T: Copy> Hidden for T { fn go(&self) -> u8 { helper(*self) } }
fn helper<T: Copy>(_t: T) -> u8 { 2 }
#[allow(private_bounds)] pub trait Open: Hidden { fn own(&self) -> u8; }
",
            vec![open("<T as Hidden>::go", &[]), open("helper", &[])],
        ),
        (
            // The privacy pass does not find `Unnamed` public.
            "type_that_a_private_name_leads_to",
            "
mod m {
    pub struct Unnamed(pub(crate) u8);
    impl Unnamed { pub fn g<T: Copy>(&self, t: T) -> T { t } }
}
trait Leads { type To; }
struct Private;
impl Leads for Private { type To = m::Unnamed; }
#[allow(private_interfaces)] pub struct Public { pub field: <Private as Leads>::To }
pub fn get() -> Public { Public { field: m::Unnamed(1) } }
pub fn local() -> u8 { m::Unnamed(1).g(2) }
",
            vec![open("m::Unnamed::g", &["m::Unnamed::g::<u8>"])],
        ),
        (
            // `Public.make().g(5u64)` compiles in a downstream crate.
            "type_from_a_private_name_in_an_impl_header",
            "
mod m {
    pub struct Unnamed(pub(crate) u8);
    impl Unnamed { pub fn g<T: Copy>(&self, t: T) -> T { t } }
    impl Default for Unnamed { fn default() -> Self { Unnamed(0) } }
}
trait Leads { type To; }
struct Private;
impl Leads for Private { type To = m::Unnamed; }
pub trait Make<T: Default> { fn make(&self) -> T { T::default() } }
pub struct Public;
impl Make<<Private as Leads>::To> for Public {}
#[inline] pub fn local() -> u8 { m::Unnamed(1).g(2u8) }
",
            vec![
                open("m::Unnamed::g", &["m::Unnamed::g::<u8>"]),
                open("Make::make", &["<Public as Make<<Private as Leads>::To>>::make"]),
            ],
        ),
        (
            // `make(1u8)` returns what the only `Convert` impl for `u8` says.
            "type_from_a_private_name_in_a_bound",
            "
mod m {
    pub struct Unnamed(pub(crate) u8);
    impl Unnamed { pub fn g<T: Copy>(&self, t: T) -> T { crate::helper(t) } }
}
trait Convert<T> { fn convert(self) -> T; }
impl Convert<m::Unnamed> for u8 { fn convert(self) -> m::Unnamed { m::Unnamed(self) } }
#[allow(private_bounds)] pub fn make<S: Convert<T>, T>(s: S) -> T { s.convert() }
fn helper<T: Copy>(t: T) -> T { t }
#[inline] pub fn local() -> u8 { m::Unnamed(1).g(2u8) }
",
            vec![
                open("m::Unnamed::g", &["m::Unnamed::g::<u8>"]),
                open("make", &[]),
                open("helper", &["helper::<u8>"]),
            ],
        ),
        (
            // No proof covers a definition that nothing in the crate uses.
            "unsound_without_an_instance",
            "
pub fn reinterpret<S: Copy, D: Copy>(s: S) -> D { unsafe { core::mem::transmute_copy(&s) } }
",
            vec![open("reinterpret", &[])],
        ),
        (
            "method_with_its_own_parameter",
            "
trait Hidden { fn g<U: Copy>(&self, u: U) -> U { u } }
struct X;
impl Hidden for X {}
pub fn api<U: Copy>(u: U) -> U { X.g(u) }
pub fn f() -> u8 { X.g(3) }
",
            vec![open("Hidden::g", &["<X as Hidden>::g::<u8>"]), open("api", &[])],
        ),
        (
            "trait_that_is_exported_elsewhere",
            "
mod hidden { pub trait Open { fn go(&self) -> u8 { 1 } } }
pub use hidden::Open as Renamed;
impl hidden::Open for u8 {}
",
            vec![open("hidden::Open::go", &["<u8 as hidden::Open>::go"])],
        ),
    ] {
        let (_, generics) = capture_crate(&format!("{source}\npub fn plain() {{}}\n"), &[]);
        assert_eq!(generics, expected, "{name}");
    }

    // A constant holds a function pointer for its arguments, which `open` runs
    // even if this crate does not.
    let (_, generics) = capture_crate(
        "
struct Holder<T>(core::marker::PhantomData<T>);
impl<T: Copy> Holder<T> { const F: fn(T) -> T = helper::<T>; }
trait Hidden: Copy + 'static { const SIZE: fn(Self) -> usize = size::<Self>; }
impl Hidden for u8 {}
impl Hidden for u16 {}
fn helper<T: Copy>(t: T) -> T { t }
fn size<T: Copy>(_t: T) -> usize { core::mem::size_of::<T>() }
#[allow(private_bounds)]
pub fn open<T: Hidden>(t: T) -> (usize, u8) { ((T::SIZE)(t), (Holder::<u8>::F)(1)) }
pub fn plain() -> usize { size(helper(3u32)) }
",
        &[],
    );
    assert_eq!(
        generics,
        [
            covered("Holder::<T>::F", &[]),
            covered("Hidden::SIZE", &[]),
            covered("helper", &["helper::<u32>", "helper::<u8>"]),
            covered("size", &["size::<u16>", "size::<u32>", "size::<u8>"]),
            open("open", &[]),
        ]
    );

    // A downstream crate can call the function that `get` returns, although it
    // cannot choose the arguments. Nothing in this crate calls that instance.
    let (_, generics) = capture_crate(
        "
fn item<T: Copy>(t: T) -> T { t }
fn nested<T: Copy>() -> impl Fn(T) -> T { item::<T> }
pub fn get() -> impl Fn(u8) -> u8 { nested::<u8>() }
pub fn plain() -> u16 { item(1) }
",
        &[],
    );
    assert_eq!(
        generics,
        [covered("item", &["item::<u16>", "item::<u8>"]), covered("nested", &["nested::<u8>"])]
    );

    // Here only the type argument of `Option` names the instance. A downstream
    // crate that calls the function compiles it, although it never runs.
    let source = "
fn helper<T: Copy>(t: T) -> T { t }
#[allow(unreachable_code)]
pub fn get() -> Option<impl Fn(u8) -> u8> { return None; Some(helper::<u8>) }
pub fn plain() -> u16 { helper(1) }
";
    let user = "pub fn f() -> Option<u8> { session::get().map(|helper| helper(1)) }";
    assert_eq!(helpers_compiled_downstream(source, user), ["helper::<u8>"]);
    let (_, generics) = capture_crate(source, &[]);
    assert_eq!(generics, [covered("helper", &["helper::<u16>", "helper::<u8>"])]);

    // Downstream crates can call a method of a sealed trait, but they cannot
    // implement the trait. A blanket impl is still closed if no public
    // definition is generic.
    let (bodies, generics) = capture_crate(
        "
mod hidden { pub trait Sealed { fn go(&self) -> u8 { super::id(1) } } }
impl hidden::Sealed for u8 {}
impl hidden::Sealed for u16 {}
pub trait Api: hidden::Sealed { fn run(&self) -> u8; }
impl Api for u8 { fn run(&self) -> u8 { *self } }
fn id<T: Copy>(t: T) -> T { t }
",
        &[],
    );
    assert_eq!(bodies.len(), 4, "{bodies:?}");
    let methods = ["<u16 as hidden::Sealed>::go", "<u8 as hidden::Sealed>::go"];
    assert_eq!(generics, [covered("hidden::Sealed::go", &methods), covered("id", &["id::<u8>"])]);
    let blanket = "
trait Ext { fn ext(&self) -> u8 { 1 } }
impl<T: Copy> Ext for T {}
pub fn f(x: u8) -> u8 { x.ext() }
";
    let (_, generics) = capture_crate(blanket, &[]);
    assert_eq!(generics, [covered("Ext::ext", &["<u8 as Ext>::ext"])]);

    // An unstable feature could give downstream crates other ways to use it.
    let source = format!("#![feature(trait_alias)]{blanket}");
    let (_, generics) = capture_crate(&source, &["--allow-unstable-feature=trait_alias"]);
    assert_eq!(generics, [open("Ext::ext", &["<u8 as Ext>::ext"])]);
}

/// Compile a crate with the source `user` that depends on a crate `session`
/// with this source. rustc prints which functions it compiles for `user`.
fn compile_downstream(source: &str, user: &str) -> Output {
    let directory = tempfile::tempdir().unwrap();
    let compile = |name: &str, source: &str, args: &[&str]| {
        let path = directory.path().join(format!("{name}.rs"));
        std::fs::write(&path, source).unwrap();
        Command::new(sysroot().join("bin/rustc"))
            .current_dir(&directory)
            .env("RUSTC_BOOTSTRAP", "1")
            .args(["--edition=2024", "--crate-type=rlib", "-Zprint-mono-items=yes"])
            .args(["--target=x86_64-unknown-linux-gnu", "--crate-name", name])
            .args(args)
            .arg("--sysroot")
            .arg(sysroot())
            .arg(path)
            .output()
            .unwrap()
    };
    let library = compile("session", source, &[]);
    assert!(library.status.success(), "{}", stderr(&library));
    compile("user", user, &["--extern=session=libsession.rlib"])
}

/// The instances of `helper` that rustc compiles for `user`.
fn helpers_compiled_downstream(source: &str, user: &str) -> Vec<String> {
    let out = compile_downstream(source, user);
    assert!(out.status.success(), "{}", stderr(&out));
    let mut helpers: Vec<_> = stdout(&out)
        .lines()
        .filter_map(|line| line.strip_prefix("MONO_ITEM fn session::")?.split(" @@ ").next())
        .filter(|path| path.starts_with("helper::<"))
        .map(str::to_owned)
        .collect();
    helpers.sort();
    helpers
}

/// Downstream crates can use what a trait provides that they can neither name
/// nor implement, if a public trait has it as a supertrait. The arguments are
/// fixed, but only downstream crates use these instances of `helper`.
#[test]
fn crate_scope_covers_functions_that_sealed_traits_hand_out() {
    for (item, call) in [
        ("const SIZE: fn(Self) -> usize = super::helper::<Self>;", "(T::SIZE)(t)"),
        (
            "const SIZE: fn(Self) -> usize = Self::NEXT;
             const NEXT: fn(Self) -> usize = super::helper::<Self>;",
            "(T::SIZE)(t)",
        ),
        ("fn go(&self) -> impl Fn(Self) -> usize { super::helper::<Self> }", "t.go()(t)"),
        ("fn go(&self) -> impl Fn(Self) -> usize { super::item::<Self>() }", "t.go()(t)"),
        (
            "fn go(&self) -> (u8, impl Fn(Self) -> usize) { (1, super::helper::<Self>) }",
            "(t.go().1)(t)",
        ),
    ] {
        let source = format!(
            "
mod hidden {{ pub trait Sealed: Copy + 'static {{ {item} }} }}
impl hidden::Sealed for u8 {{}}
impl hidden::Sealed for u16 {{}}
pub trait Api: hidden::Sealed {{}}
impl Api for u8 {{}}
impl Api for u16 {{}}
fn helper<T: Copy>(_t: T) -> usize {{ core::mem::size_of::<T>() }}
#[allow(dead_code)] fn item<T: Copy>() -> impl Fn(T) -> usize {{ helper::<T> }}
pub fn plain() -> usize {{ helper(3u32) }}
"
        );
        let user = format!(
            "fn probe<T: session::Api>(t: T) -> usize {{ {call} }}
             pub fn run() -> usize {{ probe(1u8) + probe(1u16) }}"
        );
        let compiled = helpers_compiled_downstream(&source, &user);
        assert_eq!(compiled, ["helper::<u16>", "helper::<u8>"], "{item}");
        let (_, generics) = capture_crate(&source, &[]);
        let helpers = ["helper::<u16>", "helper::<u32>", "helper::<u8>"];
        assert!(generics.contains(&covered("helper", &helpers)), "{item}: {generics:?}");
        assert!(generics.iter().all(|item| !item.downstream), "{item}: {generics:?}");
    }
}

/// A downstream crate can also call what a constant of such a trait points to,
/// although no captured function reads it. So the pointer must promise the
/// lifetimes of the function (rust-lang/rust#25860). With the first refused
/// constant, `(T::F)(&&(), x)` makes `x` live longer.
#[test]
fn crate_scope_checks_the_fn_pointers_of_sealed_traits() {
    let capture = |item: &str| {
        let source = format!(
            "
fn longer<'a, 'b>(_: &'a &'b (), x: &'b mut u8) -> &'a mut u8 {{ x }}
fn hidden<'b>(x: &'b mut u8) -> (&'static mut u8, core::marker::PhantomData<&'static &'b ()>) {{
    (x, core::marker::PhantomData)
}}
fn byte(x: u8) -> u8 {{ x }}
mod hidden_trait {{ pub trait Sealed: 'static {{ {item} }} }}
impl hidden_trait::Sealed for u8 {{}}
pub trait Api: hidden_trait::Sealed {{}}
impl Api for u8 {{}}
"
        );
        let output =
            Capture::new(source.as_bytes()).command().arg("--scope=crate").output().unwrap();
        (output.status.code(), status(&output).to_string())
    };
    for item in [
        "const F: for<'a, 'b> fn(&'a &'b (), &'b mut u8) -> &'a mut u8 = super::longer;",
        "const F: Option<fn(u8) -> u8> = Some(super::byte);",
    ] {
        let (code, report) = capture(item);
        assert_eq!(code, Some(0), "{item}: {report}");
    }
    let (signature, lifetimes) =
        ("may point to a function with another signature", "may promise other lifetimes");
    for (item, reason) in [
        (
            "const F: for<'b> fn(&'static &'static (), &'b mut u8) -> &'static mut u8 =
                 super::longer;",
            signature,
        ),
        (
            "const F: Option<for<'b> fn(&'static &'static (), &'b mut u8) -> &'static mut u8> =
                 Some(super::longer);",
            lifetimes,
        ),
        (
            "const F: &'static dyn for<'b> Fn(&'b mut u8) -> (
                 &'static mut u8,
                 core::marker::PhantomData<&'static &'b ()>,
             ) = &super::hidden;",
            lifetimes,
        ),
    ] {
        let (code, report) = capture(item);
        assert_eq!(code, Some(1), "{item}: {report}");
        assert!(report.contains(reason), "{item}: {report}");
    }
}

/// The downstream crates here would use `helper` with arguments that capture
/// does not know of, so capture counts on rustc to refuse them.
#[test]
fn rustc_refuses_downstream_crates_that_use_something_private() {
    const SUPERTRAIT: &str = "
trait Private: Copy + 'static {
    const SIZE: fn(Self) -> usize = helper::<Self>;
    fn go<U: Copy>(&self, u: U) -> usize { helper(u) }
}
impl Private for u8 {}
#[allow(private_bounds)] pub trait Api: Private {}
impl Api for u8 {}
";
    const TYPE: &str = "
struct Private;
#[allow(dead_code)]
impl Private { pub fn go<U: Copy>(&self, u: U) -> usize { helper(u) } }
#[allow(private_interfaces)] pub fn get() -> Private { Private }
pub struct Holder<T = Private>(pub T);
";
    for (items, function, error) in [
        (
            SUPERTRAIT,
            "f<T: session::Api>(t: T) -> usize { (T::SIZE)(t) }",
            "associated constant `SIZE` is private",
        ),
        (
            SUPERTRAIT,
            "f<T: session::Api>(t: T) -> usize { t.go(5u64) }",
            "method `go` is private",
        ),
        (TYPE, "f() -> usize { session::get().go(5u64) }", "type `session::Private` is private"),
        (
            TYPE,
            "f(x: &session::Holder) -> usize { x.0.go(5u64) }",
            "type `session::Private` is private",
        ),
    ] {
        let source = format!(
            "{items}
fn helper<T: Copy>(_t: T) -> usize {{ core::mem::size_of::<T>() }}
pub fn plain() -> usize {{ helper(3u32) }}
"
        );
        let out = compile_downstream(&source, &format!("pub fn {function}"));
        assert!(!out.status.success(), "{function}");
        assert!(stderr(&out).contains(error), "{function}: {}", stderr(&out));
        let (_, generics) = capture_crate(&source, &[]);
        assert!(generics.contains(&covered("helper", &["helper::<u32>"])), "{generics:?}");
        assert!(generics.iter().all(|item| !item.downstream), "{generics:?}");
    }
}

/// Capture finds instances that no captured body calls.
#[test]
fn crate_scope_captures_instances_that_other_code_uses() {
    // `assert_failed` formats the value, in a block that capture erases.
    let (bodies, generics) = capture_crate(
        "
struct Wrap<T>(T);
impl PartialEq for Wrap<u8> { fn eq(&self, other: &Self) -> bool { self.0 == other.0 } }
impl<T> core::fmt::Debug for Wrap<T> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result { f.write_str(\"w\") }
}
pub fn f(x: u8) { assert_eq!(Wrap(x), Wrap(x)); }
",
        &[],
    );
    let fmt = "<Wrap<u8> as core::fmt::Debug>::fmt";
    assert!(bodies.iter().any(|body| body == fmt), "{bodies:?}");
    assert_eq!(generics, [covered("<Wrap<T> as core::fmt::Debug>::fmt", &[fmt])]);

    // Neither stubs nor excluded impls are captured, but both run.
    let source = "
fn helper<T: Copy>(_t: T) {}
pub fn stub(x: u32) { helper(x) }
pub struct Plain(u16);
impl core::fmt::Debug for Plain {
    fn fmt(&self, _f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result { helper(self.0); Ok(()) }
}
pub fn f(x: u8) { helper(x) }
";
    let args = ["--assume-stub=stub", "--exclude-trait=core::fmt::Debug"];
    let (_, generics) = capture_crate(source, &args);
    let instances = ["helper::<u16>", "helper::<u32>", "helper::<u8>"];
    assert_eq!(generics, [covered("helper", &instances)]);

    // An `extern` function has no body that uses anything.
    let source = "
unsafe extern \"C\" { safe fn stub(x: u32) -> u32; }
fn helper<T: Copy>(t: T) -> T { t }
pub fn api<T: Copy>(t: T) -> (T, u32) { (t, stub(1)) }
pub fn f(x: u32) -> u32 { helper(stub(x)) }
";
    let (_, generics) = capture_crate(source, &["--assume-stub=stub"]);
    assert_eq!(generics, [covered("helper", &["helper::<u32>"]), open("api", &[])]);

    // What an excluded function contains belongs to it.
    let (bodies, generics) = capture_crate(
        "
pub struct Plain(u16);
impl core::fmt::Debug for Plain {
    fn fmt(&self, _f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        trait Local { fn m(&self) -> u8 { 1 } }
        impl Local for u16 {}
        self.0.m();
        Ok(())
    }
}
pub fn f() {}
",
        &["--exclude-trait=core::fmt::Debug"],
    );
    assert_eq!((bodies, generics), (vec!["f".to_owned()], Vec::new()));

    // An excluded generic impl passes on the arguments of downstream crates.
    let (_, generics) = capture_crate(
        "
pub struct Wrap<T>(pub T);
impl<T: Copy> core::fmt::Debug for Wrap<T> {
    fn fmt(&self, _f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result { helper(self.0); Ok(()) }
}
fn helper<T: Copy>(_t: T) {}
pub fn f(x: u8) { helper(x) }
",
        &["--exclude-trait=core::fmt::Debug"],
    );
    assert_eq!(generics, [open("helper", &["helper::<u8>"])]);
}

/// To find the instances, rustc evaluates constants of the standard library.
/// One that the shift uses names an intrinsic that capture refuses in
/// constants, but it never runs it.
#[cfg(target_arch = "x86_64")]
#[test]
fn crate_scope_with_generic_items_admits_library_constants() {
    let (_, generics) = capture_crate(
        "
use core::arch::x86_64::*;
pub fn id<T: Copy>(t: T) -> T { t }
pub fn f(x: u8) -> u8 { id(x) }
#[target_feature(enable = \"avx2\")]
pub fn shift(x: __m256i) -> __m256i { _mm256_srli_epi64::<4>(x) }
",
        &[],
    );
    assert_eq!(generics, [open("id", &["id::<u8>"])]);
}

#[test]
fn crate_scope_covers_methods_that_an_impl_inherits() {
    let (bodies, generics) = capture_crate(
        "
trait Conv<T> {
    fn conv(&self) -> T;
    fn both(&self) -> (T, T) { (self.conv(), self.conv()) }
    fn consume(self) -> u8 where Self: Sized { 3 }
}
struct X(u8);
impl Conv<u8> for X { fn conv(&self) -> u8 { self.0 } }
impl Conv<u16> for X { fn conv(&self) -> u16 { self.0 as u16 } }
// `consume` does not exist for a slice.
impl Conv<u8> for [u8] { fn conv(&self) -> u8 { 1 } }
pub fn f(x: u8) -> u8 { Conv::<u8>::conv(&X(x)) }
",
        &[],
    );
    let both = ["<X as Conv<u16>>::both", "<X as Conv<u8>>::both", "<[u8] as Conv<u8>>::both"];
    let consume = ["<X as Conv<u16>>::consume", "<X as Conv<u8>>::consume"];
    assert_eq!(bodies.len(), 4 + both.len() + consume.len(), "{bodies:?}");
    assert_eq!(generics, [covered("Conv::both", &both), covered("Conv::consume", &consume)]);
}

#[test]
fn crate_scope_covers_generic_types_and_constants() {
    // A constant has no instances of its own. The body holds the values.
    let fixture = Capture::new(
        b"
pub struct Open<const N: usize>;
impl<const N: usize> Open<N> {
    const HIDDEN: usize = N + 100;
    pub const PUBLIC: usize = N;
}
enum Closed<T> { A(T), B }
impl<T> Closed<T> { const SIZE: usize = core::mem::size_of::<T>(); }
union Bits<T: Copy> { _t: T }
struct Borrowed<'a>(&'a u8);
impl<'a> Borrowed<'a> { const LIFETIME_ONLY: usize = 5; }
pub fn f(x: u8) -> usize {
    let closed = if x == 0 { Closed::B } else { Closed::A(x) };
    let sum = Open::<7>::HIDDEN + Closed::<u16>::SIZE + Borrowed::LIFETIME_ONLY;
    match closed { Closed::A(v) => v as usize + sum, Closed::B => sum }
}
",
    );
    let output = fixture.command().arg("--scope=crate").output().unwrap();
    assert!(output.status.success(), "{} {}", stdout(&output), stderr(&output));
    let manifest = fixture.manifest();
    let mut constants = Vec::new();
    for item in manifest["census"].as_array().unwrap() {
        let path = item["path"].as_str().unwrap();
        if item["required"] == true && path != "Open::<N>::PUBLIC" {
            assert_eq!(item["selected"], true, "{item}");
        }
        if let Some(generic) = item.get("generic") {
            constants.push((path, generic["instantiable_downstream"].as_bool().unwrap()));
        }
    }
    assert_eq!(
        constants,
        [("Open::<N>::HIDDEN", false), ("Open::<N>::PUBLIC", true), ("Closed::<T>::SIZE", false)]
    );
    let program = manifest["program"].to_string();
    assert!(program.contains("107"), "{program}");
}

#[test]
fn crate_scope_refuses_generic_items_that_act_without_a_call() {
    const PLAIN: &str = "pub fn plain() {}\n";
    for (name, source, reason) in [
        (
            "inline_assembly",
            "pub fn a<T>(_t: T) { unsafe { core::arch::asm!(\"nop\") } }\n",
            "inline assembly is unsupported in generic functions",
        ),
        (
            "inline_assembly_in_a_closure",
            "pub fn a<T>(_t: T) { let f = || unsafe { core::arch::asm!(\"nop\") }; f() }\n",
            "inline assembly is unsupported in generic functions",
        ),
        (
            "export_name",
            "#[unsafe(export_name = \"memcpy\")] pub fn a<T>(_t: T) {}\n",
            "exported symbol name `memcpy` is unsupported",
        ),
        (
            "unsafe_constant",
            "pub trait T { const C: u8 = unsafe { 1 }; }\n",
            "unsafe blocks are unsupported in constants",
        ),
        (
            // Whoever reads the constant can call the instance.
            "constant_function_pointer",
            "fn id<T: Copy>(t: T) -> T { t }\npub const F: fn(u8) -> u8 = id::<u8>;\n",
            "a constant pointer to an instance of the generic function `id` is unsupported",
        ),
        (
            "attribute_of_a_generic_type",
            "#![feature(register_tool)]\n#![register_tool(tool)]\n\
             #[tool::unknown] pub struct W<T>(pub T);\n",
            "unmodeled attribute `tool::unknown` is unsupported",
        ),
        (
            "unsupported_instance",
            "fn f<T: Copy>(t: T) -> T { let _: &'static dyn Send = &1u8; t }\n\
             pub fn g() -> u8 { f(1) }\n",
            "marker-only trait objects without a principal trait are unsupported",
        ),
    ] {
        let fixture = Capture::new(format!("{source}{PLAIN}").as_bytes());
        let mut command = fixture.command();
        command.arg("--scope=crate");
        if source.contains("register_tool") {
            command.arg("--allow-unstable-feature=register_tool");
        }
        let output = command.output().unwrap();
        assert_refused(name, &fixture, &output, reason);
    }

    // Each instance of this impl uses another one. rustc does not report that,
    // because it compiles `stub` only in crates that call it.
    let source = format!(
        "pub struct Wrap<T>(pub T);
         impl<T: Copy> core::fmt::Debug for Wrap<T> {{
             fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {{
                 Wrap((self.0,)).fmt(f)
             }}
         }}
         #[inline] pub fn stub(x: u8) {{ let _ = format_args!(\"{{:?}}\", Wrap(x)); }}
         {PLAIN}"
    );
    let fixture = Capture::new(source.as_bytes());
    let args = ["--scope=crate", "--assume-stub=stub", "--exclude-trait=core::fmt::Debug"];
    let output = fixture.command().args(args).output().unwrap();
    let reason = "`<Wrap<T> as core::fmt::Debug>::fmt` seems to have an endless number of instances";
    assert_refused("endless_instances", &fixture, &output, reason);

    // Without an instance there is no code to verify.
    let fixture = Capture::new(b"pub fn pair<T: Copy>(a: T, b: T) -> (T, T) { (b, a) }\n");
    let output = fixture.command().arg("--scope=crate").output().unwrap();
    let reason = "a generic function is verified through its instances, and nothing in the crate \
                  uses one";
    assert_refused("only_generic", &fixture, &output, reason);
}
