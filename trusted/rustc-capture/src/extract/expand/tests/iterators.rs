// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Programs for each iterator of the library that capture has. They take items
//! one by one, in a loop, and with a method, also when no items are left, and
//! compare them with those of the documentation. `every_iterator_has_a_program`
//! checks that no iterator is missing. A test in `tests/differential`,
//! `library_iterators_have_their_documented_items_live`, runs the programs in
//! Miri, Lean, and the evaluator. It gives Lean 2 GB for each program, which
//! limits what one can do.
//!
//! The documentation is the comment on each method and iterator in
//! `library/core/src/iter/traits/iterator.rs` and
//! `library/core/src/iter/adapters/`, `rust-lang/rust`
//! `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`.

/// The items as the digits of a number, which shows how many there are and in
/// which order.
macro_rules! digits {
    ($iter:expr) => {{
        let mut n = 0;
        for x in $iter {
            n = 10 * n + x;
        }
        n
    }};
}
macro_rules! folded {
    ($iter:expr) => {
        $iter.fold(0, |n, x| 10 * n + x)
    };
}
/// The bounds of `size_hint` as digits.
macro_rules! hint {
    ($iter:expr) => {
        match $iter.size_hint() {
            (lower, Some(upper)) => 10 * lower + upper,
            (lower, None) => 1000 + lower,
        }
    };
}

/// The item, or 99.
fn item(x: Option<u32>) -> u32 {
    match x {
        Some(x) => x,
        None => 99,
    }
}
fn by_ref(x: Option<&u32>) -> u32 {
    match x {
        Some(x) => *x,
        None => 99,
    }
}
fn owned(x: Option<Box<u32>>) -> u32 {
    match x {
        Some(x) => *x,
        None => 99,
    }
}
fn counted(x: Option<(usize, &u32)>) -> u32 {
    match x {
        Some((i, x)) => 10 * i as u32 + *x,
        None => 99,
    }
}
fn pair(x: Option<&[u32]>) -> u32 {
    match x {
        Some(x) => 10 * x[0] + x[1],
        None => 99,
    }
}
fn second(mut it: std::slice::Iter<'_, u32>) -> u32 {
    it.next();
    by_ref(it.next())
}
trait Take {
    fn take(&self, it: &mut std::slice::Iter<'_, u32>) -> u32;
}
impl Take for u32 {
    fn take(&self, it: &mut std::slice::Iter<'_, u32>) -> u32 {
        *self + by_ref(it.next())
    }
}
fn boxes() -> Vec<Box<u32>> {
    let mut v = Vec::new();
    v.push(Box::new(1));
    v.push(Box::new(2));
    v
}

pub fn iter_ends() -> bool {
    let v = [1u32, 2, 3];
    let mut it = v.iter();
    let two = hint!(it) == 33 && by_ref(it.next()) == 1 && by_ref(it.next_back()) == 3;
    let last = hint!(it) == 11 && by_ref(it.next_back()) == 2;
    two && last && by_ref(it.next()) == 99 && by_ref(it.next_back()) == 99
}
pub fn iter_nth() -> bool {
    let v = [1u32, 2, 3];
    let mut it = v.iter();
    let some = by_ref(it.nth(1)) == 2 && by_ref(it.nth(0)) == 3;
    some && by_ref(it.nth(0)) == 99 && by_ref(v.iter().nth(usize::MAX)) == 99
}
pub fn iter_loops() -> bool {
    let v = [(1u8, 5u32), (2, 6)];
    let mut n = 0;
    for (a, b) in v.iter() {
        n = 100 * n + 10 * *a as u32 + *b;
    }
    n == 1526 && folded!(v.iter().map(|x| x.1)) == 56
}
pub fn iter_any() -> bool {
    let v = [1u32, 2, 3];
    let mut it = v.iter();
    it.any(|x| *x == 2) && by_ref(it.next()) == 3
}
/// A call of a function pointer passes the iterator as a whole.
pub fn iter_moved() -> bool {
    let v = [1u32, 2];
    let call: fn(std::slice::Iter<'_, u32>) -> u32 = second;
    call(v.iter()) == 2
}
/// So does one of a method of a trait object.
pub fn iter_lent() -> bool {
    let v = [1u32, 2];
    let mut it = v.iter();
    let object: &dyn Take = &7u32;
    object.take(&mut it) == 8 && by_ref(it.next()) == 2
}
pub fn iter_mut_ends() -> bool {
    let mut v = [1u32, 2, 3, 4];
    let mut it = v.iter_mut();
    if let (Some(x), Some(y), Some(z)) = (it.next(), it.next_back(), it.nth(1)) {
        *x = 5;
        *y = 6;
        *z = 7;
    }
    hint!(it) == 0 && v[0] == 5 && v[1] == 2 && v[2] == 7 && v[3] == 6
}
pub fn iter_mut_loops() -> bool {
    let mut v = [1u32, 2];
    v.iter_mut().for_each(|x| *x += 1);
    for x in v.iter_mut() {
        *x *= 2;
    }
    v[0] == 4 && v[1] == 6
}
pub fn chunks_exact_next() -> bool {
    let v = [1u32, 2, 3, 4, 5];
    let mut it = v.chunks_exact(2);
    let two = hint!(it) == 22 && pair(it.next()) == 12 && pair(it.next()) == 34;
    two && hint!(it) == 0 && pair(it.next()) == 99 && pair(v.chunks_exact(6).next()) == 99
}
pub fn chunks_exact_enumerated() -> bool {
    let v = [1u32, 2, 3, 4, 5];
    let mut n = 0;
    for (i, x) in v.chunks_exact(2).enumerate() {
        n = 1000 * n + 100 * i as u32 + pair(Some(x));
    }
    n == 12134
}
pub fn array_into_iter() -> bool {
    let mut it = [1u32, 2, 3].into_iter();
    let one = hint!(it) == 33 && item(it.next()) == 1 && hint!(it) == 22;
    let mut empty = [0u32; 0].into_iter();
    one && digits!(it) == 23 && hint!(empty) == 0 && item(empty.next()) == 99
}
pub fn array_into_iter_fold() -> bool {
    folded!([(1u8, 5u32), (2, 6)].into_iter().map(|x| x.1)) == 56
}
pub fn vec_into_iter_next() -> bool {
    let mut it = boxes().into_iter();
    // The iterator still has a box when it is dropped.
    hint!(it) == 22 && owned(it.next()) == 1 && hint!(it) == 11
}
pub fn vec_into_iter_fold() -> bool {
    folded!(boxes().into_iter().map(|x| *x)) == 12
}
pub fn vec_into_iter_empty() -> bool {
    let mut it = Vec::<Box<u32>>::new().into_iter();
    hint!(it) == 0 && owned(it.next()) == 99
}
pub fn drain_next() -> bool {
    let mut v = boxes();
    v.push(Box::new(3));
    let mut it = v.drain(0..2);
    let one = hint!(it) == 22 && owned(it.next()) == 1 && hint!(it) == 11;
    // The iterator drops the other item and moves the last one to the front.
    drop(it);
    one && v.len() == 1 && *v[0] == 3
}
pub fn drain_loop() -> bool {
    let mut v = boxes();
    let all = digits!(v.drain(0..2).map(|x| *x)) == 12;
    all && v.len() == 0 && owned(v.drain(0..0).next()) == 99
}
pub fn once() -> bool {
    let mut it = std::iter::once(5);
    hint!(it) == 11 && item(it.next()) == 5 && hint!(it) == 0 && item(it.next()) == 99
}
pub fn option_into_iter() -> bool {
    digits!(Some(5).into_iter()) == 5 && folded!(None::<u32>.into_iter()) == 0
}
pub fn option_iter() -> bool {
    let (some, none) = (Some(5), None::<u32>);
    let mut it = some.iter();
    let one = hint!(it) == 11 && by_ref(it.next()) == 5 && by_ref(it.next()) == 99;
    one && digits!(none.iter()) == 0
}
pub fn option_iter_mut() -> bool {
    let mut some = Some(5);
    some.iter_mut().for_each(|x| *x += 1);
    item(some) == 6
}

pub fn rev_ends() -> bool {
    let v = [1u32, 2, 3];
    let mut it = v.iter().rev();
    by_ref(it.next()) == 3 && by_ref(it.next_back()) == 1 && hint!(it) == 11
}
pub fn rev_loops() -> bool {
    let v = [1u32, 2];
    digits!(v.iter().rev()) == 21 && folded!(v.iter().rev()) == 21
}
pub fn rev_ranges() -> bool {
    digits!((0..3u32).rev()) == 210 && folded!((1..=2u32).rev()) == 21
}
pub fn enumerate_next() -> bool {
    let v = [5u32, 6, 7];
    let mut it = v.iter().enumerate();
    let one = hint!(it) == 33 && counted(it.next()) == 5 && hint!(it) == 22;
    one && digits!(it.map(|(i, x)| x - i as u32)) == 55
}
pub fn enumerate_rev() -> bool {
    let v = [5u32, 6];
    let mut it = v.iter().rev().enumerate();
    counted(it.next()) == 6 && counted(it.next()) == 15 && counted(it.next()) == 99
}
pub fn enumerate_any() -> bool {
    let v = [5u32, 6];
    v.iter().rev().enumerate().any(|(i, x)| i as u32 + *x == 6)
}
pub fn enumerate_fold() -> bool {
    folded!((4..6u32).enumerate().map(|(i, x)| x + i as u32)) == 46
}
pub fn zip_next() -> bool {
    let (a, b) = ([1u32, 2, 3], [4u32, 5]);
    let mut it = a.iter().zip(b.iter());
    let product = |x: Option<(&u32, &u32)>| match x {
        Some((x, y)) => *x * *y,
        None => 99,
    };
    let one = hint!(it) == 22 && product(it.next()) == 4 && hint!(it) == 11;
    one && product(it.next()) == 10 && product(it.next()) == 99
}
pub fn zip_fold() -> bool {
    let (a, b, c) = ([1u32, 2, 3], [4u32, 5], [3u32, 4, 5]);
    let sum = |((x, y), z): ((&u32, &u32), &u32)| x * y + z;
    folded!(a.iter().zip(b.iter()).zip(c.iter()).map(sum)) == 84
}
pub fn map_next() -> bool {
    let mut it = [1u32, 2, 3].into_iter().map(|x| x + 1);
    let one = hint!(it) == 33 && item(it.next()) == 2 && hint!(it) == 22;
    one && digits!(it) == 34
}
pub fn map_any() -> bool {
    let mut it = [1u32, 2].into_iter().map(|x| x + 1);
    it.any(|x| x == 2) && item(it.next()) == 3
}
pub fn filter_next() -> bool {
    let v = [1u32, 2];
    let mut it = v.iter().filter(|x| **x == 2);
    by_ref(it.next()) == 2 && by_ref(it.next()) == 99
}
pub fn filter_hints() -> bool {
    let v = [1u32, 2];
    hint!(v.iter().filter(|_| true)) == 2 && hint!(v.iter().filter_map(|x| Some(*x))) == 2
}
pub fn filter_loop() -> bool {
    let v = [1u32, 2];
    digits!(v.iter().filter(|x| **x != 1)) == 2
}
pub fn filter_fold() -> bool {
    let v = [1u32, 2];
    folded!(v.iter().filter(|x| **x != 1)) == 2
}
pub fn filter_map_next() -> bool {
    let v = [1u32, 2];
    let mut it = v.iter().filter_map(|x| if *x == 2 { Some(3) } else { None });
    item(it.next()) == 3 && item(it.next()) == 99
}
pub fn filter_map_fold() -> bool {
    let v = [1u32, 2];
    folded!(v.iter().filter_map(|x| if *x == 2 { Some(3) } else { None })) == 3
}
pub fn copied_ends() -> bool {
    let mut it = [1u32, 2, 3].iter().copied();
    hint!(it) == 33 && item(it.next()) == 1 && item(it.next_back()) == 3 && folded!(it) == 2
}
pub fn cloned_next() -> bool {
    let v = [1u32, 2, 3];
    let mut it = v.iter().cloned();
    hint!(it) == 33 && item(it.next()) == 1 && folded!(it) == 23
}
pub fn cloned_loop() -> bool {
    let v = boxes();
    digits!(v.iter().cloned().map(|x| *x)) == 12
}
pub fn fuse_next() -> bool {
    let mut it = (0..1u32).fuse();
    let one = hint!(it) == 11 && item(it.next()) == 0;
    one && item(it.next()) == 99 && hint!(it) == 0
}
pub fn fuse_fold() -> bool {
    folded!((1..3u32).fuse()) == 12
}
pub fn chain_next() -> bool {
    let (a, b) = ([1u32], [2u32]);
    let mut it = a.iter().chain(b.iter());
    by_ref(it.next()) == 1 && by_ref(it.next()) == 2
}
pub fn chain_next_back() -> bool {
    let (a, b) = ([1u32], [2u32]);
    let mut it = a.iter().chain(b.iter());
    by_ref(it.next_back()) == 2 && by_ref(it.next_back()) == 1
}
pub fn chain_loop() -> bool {
    let (a, b) = ([1u32], [2u32]);
    digits!(a.iter().chain(b.iter())) == 12
}
pub fn chain_any() -> bool {
    let (a, b) = ([0u32; 0], [2u32]);
    a.iter().chain(b.iter()).any(|x| *x == 2)
}
pub fn chain_fold() -> bool {
    let (a, b) = ([1u32], [2u32]);
    folded!(a.iter().chain(b.iter())) == 12
}
pub fn skip_next() -> bool {
    let v = [1u32, 2, 3, 4];
    let mut it = v.iter().skip(1);
    by_ref(it.next()) == 2 && by_ref(it.next()) == 3 && folded!(it) == 4
}
pub fn skip_loops() -> bool {
    let v = [1u32, 2, 3];
    digits!(v.iter().skip(0)) == 123 && folded!(v.iter().skip(2)) == 3
}
pub fn skip_all() -> bool {
    let v = [1u32, 2];
    by_ref(v.iter().skip(usize::MAX).next()) == 99 && folded!(v.iter().skip(2)) == 0
}
pub fn skip_max() -> bool {
    let v = [1u32, 2];
    folded!(v.iter().skip(usize::MAX)) == 0 && !v.iter().skip(usize::MAX).any(|_| true)
}
pub fn take_next() -> bool {
    let v = [1u32, 2, 3];
    let mut it = v.iter().take(2);
    hint!(it) == 22 && by_ref(it.next()) == 1 && hint!(it) == 11 && folded!(it) == 2
}
pub fn take_loops() -> bool {
    let v = [1u32, 2, 3];
    digits!(v.iter().take(0)) == 0 && digits!(v.iter().take(2)) == 12
}
pub fn take_all() -> bool {
    let v = [1u32, 2];
    let max = v.iter().take(usize::MAX);
    hint!(max) == 22 && folded!(max) == 12
}
pub fn flat_map_next() -> bool {
    let mut it = Some(2u32).into_iter().flat_map(|x| 1..x + 1);
    item(it.next()) == 1
}
pub fn flat_map_loop() -> bool {
    digits!((1..4u32).flat_map(|x| if x == 2 { None } else { Some(x) })) == 13
}
pub fn flat_map_fold() -> bool {
    folded!((1..3u32).flat_map(|x| Some(x))) == 12
}
pub fn flatten_next() -> bool {
    let v = [None, Some(1u32)];
    let mut it = v.iter().flatten();
    by_ref(it.next()) == 1 && by_ref(it.next()) == 99
}
