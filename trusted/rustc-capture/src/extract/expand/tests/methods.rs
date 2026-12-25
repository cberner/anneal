// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! A program for each library function whose body capture runs. It calls the
//! function on every variant of its arguments and compares the results with
//! those of the documentation. `every_function_has_a_program` checks that none
//! is missing. `library_functions_have_their_documented_results` in
//! `tests/differential` runs the programs in Miri, Lean, and the evaluator.
//!
//! The documentation is the comment on each function in
//! `library/core/src/{option,result}.rs` and `library/core/src/convert/`,
//! `rust-lang/rust` `f8a08b688cbe60acc386ed1fbd1b7cbaaf5576b1`.

#![feature(never_type, option_reduce, option_reference_flattening, option_zip)]
#![feature(result_option_map_or_default, unwrap_infallible)]

fn some() -> Option<u32> {
    Some(3)
}
fn none() -> Option<u32> {
    None
}
fn some_box() -> Option<Box<u32>> {
    Some(Box::new(6))
}
fn no_box() -> Option<Box<u32>> {
    None
}
fn ok() -> Result<u32, u8> {
    Ok(4)
}
fn err() -> Result<u32, u8> {
    Err(5)
}
fn ok_box() -> Result<Box<u32>, u8> {
    Ok(Box::new(7))
}
fn err_box() -> Result<Box<u32>, u8> {
    Err(8)
}

/// The payload, or 100.
fn opt(o: Option<u32>) -> u32 {
    match o {
        Some(x) => x,
        None => 100,
    }
}
/// The `Ok` payload, or 200 and the `Err` payload.
fn res(r: Result<u32, u8>) -> u32 {
    match r {
        Ok(x) => x,
        Err(e) => 200 + e as u32,
    }
}
fn double(x: u32) -> u32 {
    2 * x
}

pub fn option_is_some() -> bool {
    some_box().is_some() && !no_box().is_some()
}
pub fn option_is_some_and() -> bool {
    some().is_some_and(|x| x == 3)
        && !some().is_some_and(|x| x != 3)
        && !none().is_some_and(|_| true)
}
pub fn option_is_none() -> bool {
    !some_box().is_none() && no_box().is_none()
}
pub fn option_is_none_or() -> bool {
    some().is_none_or(|x| x == 3) && !some().is_none_or(|x| x != 3) && none().is_none_or(|_| false)
}
pub fn option_as_ref() -> bool {
    let (x, y) = (some(), none());
    opt(x.as_ref().copied()) == 3 && opt(y.as_ref().copied()) == 100
}
pub fn option_as_mut() -> bool {
    let (mut x, mut y) = (some(), none());
    if let Some(x) = x.as_mut() {
        *x += 1;
    }
    if let Some(y) = y.as_mut() {
        *y += 1;
    }
    opt(x) == 4 && opt(y) == 100
}
pub fn option_expect() -> bool {
    *some_box().expect("a value") == 6
}
pub fn option_unwrap() -> bool {
    *some_box().unwrap() == 6
}
pub fn option_unwrap_or() -> bool {
    *some_box().unwrap_or(Box::new(1)) == 6 && *no_box().unwrap_or(Box::new(1)) == 1
}
pub fn option_unwrap_or_else() -> bool {
    some().unwrap_or_else(|| 1) == 3 && none().unwrap_or_else(|| 1) == 1
}
pub fn option_unwrap_or_default() -> bool {
    some().unwrap_or_default() == 3 && none().unwrap_or_default() == 0
}
pub fn option_map() -> bool {
    opt(some().map(double)) == 6 && opt(none().map(double)) == 100
}
pub fn option_inspect() -> bool {
    opt(some().inspect(|x| assert!(*x == 3))) == 3 && opt(none().inspect(|_| panic!())) == 100
}
pub fn option_map_or() -> bool {
    some().map_or(1, double) == 6 && none().map_or(1, double) == 1
}
pub fn option_map_or_else() -> bool {
    some().map_or_else(|| 1, double) == 6 && none().map_or_else(|| 1, double) == 1
}
pub fn option_map_or_default() -> bool {
    some().map_or_default(double) == 6 && none().map_or_default(double) == 0
}
pub fn option_ok_or() -> bool {
    res(some().ok_or(5)) == 3 && res(none().ok_or(5)) == 205
}
pub fn option_ok_or_else() -> bool {
    res(some().ok_or_else(|| 5)) == 3 && res(none().ok_or_else(|| 5)) == 205
}
pub fn option_iter() -> bool {
    let (mut x, mut y) = (some(), none());
    x.iter_mut().for_each(|x| *x += 1);
    y.iter_mut().for_each(|y| *y += 1);
    opt(x.iter().next().copied()) == 4 && opt(y.iter().next().copied()) == 100
}
pub fn option_as_deref() -> bool {
    let (x, y) = (some_box(), no_box());
    opt(x.as_deref().copied()) == 6 && opt(y.as_deref().copied()) == 100
}
pub fn option_as_deref_mut() -> bool {
    let (mut x, mut y) = (some_box(), no_box());
    if let Some(x) = x.as_deref_mut() {
        *x += 1;
    }
    if let Some(y) = y.as_deref_mut() {
        *y += 1;
    }
    opt(x.as_deref().copied()) == 7 && opt(y.as_deref().copied()) == 100
}
pub fn option_and() -> bool {
    opt(some().and(Some(7))) == 7
        && opt(some().and(none())) == 100
        && opt(none().and(some())) == 100
        && opt(none().and(none())) == 100
}
pub fn option_and_then() -> bool {
    opt(some().and_then(|x| Some(x + 1))) == 4
        && opt(some().and_then(|_| None)) == 100
        && opt(none().and_then(|x| Some(x + 1))) == 100
}
pub fn option_filter() -> bool {
    opt(some().filter(|x| *x == 3)) == 3
        && opt(some().filter(|x| *x != 3)) == 100
        && opt(none().filter(|_| true)) == 100
}
pub fn option_or() -> bool {
    opt(some().or(Some(7))) == 3
        && opt(some().or(none())) == 3
        && opt(none().or(some())) == 3
        && opt(none().or(none())) == 100
}
pub fn option_or_else() -> bool {
    opt(some().or_else(|| Some(7))) == 3
        && opt(none().or_else(|| Some(7))) == 7
        && opt(none().or_else(|| None)) == 100
}
pub fn option_xor() -> bool {
    opt(some().xor(Some(7))) == 100
        && opt(some().xor(none())) == 3
        && opt(none().xor(some())) == 3
        && opt(none().xor(none())) == 100
}
pub fn option_take() -> bool {
    let (mut x, mut y) = (some_box(), no_box());
    let (from_x, from_y) = (x.take(), y.take());
    opt(from_x.as_deref().copied()) == 6
        && opt(from_y.as_deref().copied()) == 100
        && opt(x.as_deref().copied()) == 100
        && opt(y.as_deref().copied()) == 100
}
pub fn option_take_if() -> bool {
    let (mut x, mut y, mut z) = (some(), some(), none());
    let taken = x.take_if(|x| {
        *x += 1;
        *x == 4
    });
    let kept = y.take_if(|y| {
        *y += 1;
        *y == 3
    });
    opt(taken) == 4
        && opt(x) == 100
        && opt(kept) == 100
        && opt(y) == 4
        && opt(z.take_if(|_| true)) == 100
}
pub fn option_replace() -> bool {
    let (mut x, mut y) = (some(), none());
    opt(x.replace(9)) == 3 && opt(x) == 9 && opt(y.replace(9)) == 100 && opt(y) == 9
}
fn pair(o: Option<(u32, u8)>) -> u32 {
    match o {
        Some((x, y)) => x + y as u32,
        None => 100,
    }
}
pub fn option_zip() -> bool {
    pair(some().zip(Some(7))) == 10
        && pair(some().zip(None)) == 100
        && pair(none().zip(Some(7))) == 100
        && pair(none().zip(None)) == 100
}
pub fn option_zip_with() -> bool {
    let add = |x: u32, y: u8| x + y as u32;
    opt(some().zip_with(Some(7), add)) == 10
        && opt(some().zip_with(None, add)) == 100
        && opt(none().zip_with(Some(7), add)) == 100
        && opt(none().zip_with(None, add)) == 100
}
pub fn option_reduce() -> bool {
    let add = |x: u32, y: u32| x + y;
    opt(some().reduce(Some(7), add)) == 10
        && opt(some().reduce(none(), add)) == 3
        && opt(none().reduce(Some(7), add)) == 7
        && opt(none().reduce(none(), add)) == 100
}
pub fn option_unzip() -> bool {
    let (x, y) = Some((3, Box::new(7))).unzip();
    let (z, w) = None::<(u32, Box<u32>)>.unzip();
    opt(x) == 3
        && opt(y.as_deref().copied()) == 7
        && opt(z) == 100
        && opt(w.as_deref().copied()) == 100
}
pub fn option_copied() -> bool {
    let (mut x, mut y) = (3, 4);
    opt(Some(&x).copied()) == 3
        && opt(None::<&u32>.copied()) == 100
        && opt(Some(&mut x).copied()) == 3
        && opt(Some(&mut y).filter(|y| **y == 3).copied()) == 100
}
pub fn option_cloned() -> bool {
    let (mut x, mut y) = (3, 4);
    opt(Some(&x).cloned()) == 3
        && opt(None::<&u32>.cloned()) == 100
        && opt(Some(&mut x).cloned()) == 3
        && opt(Some(&mut y).filter(|y| **y == 3).cloned()) == 100
}
pub fn option_transpose() -> bool {
    let test = |o: Option<Result<u32, u8>>| match o.transpose() {
        Ok(o) => opt(o),
        Err(e) => 200 + e as u32,
    };
    test(Some(ok())) == 4 && test(Some(err())) == 205 && test(None) == 100
}
pub fn option_flatten() -> bool {
    opt(Some(some()).flatten()) == 3
        && opt(Some(none()).flatten()) == 100
        && opt(None::<Option<u32>>.flatten()) == 100
}
pub fn option_flatten_ref() -> bool {
    let (mut x, mut y) = (some(), none());
    opt(Some(&x).flatten_ref().copied()) == 3
        && opt(Some(&y).flatten_ref().copied()) == 100
        && opt(None::<&Option<u32>>.flatten_ref().copied()) == 100
        && opt(Some(&mut x).flatten_ref().copied()) == 3
        && opt(Some(&mut y).flatten_ref().copied()) == 100
}
pub fn option_flatten_mut() -> bool {
    let (mut x, mut y) = (some(), none());
    if let Some(x) = Some(&mut x).flatten_mut() {
        *x += 1;
    }
    if let Some(y) = Some(&mut y).flatten_mut() {
        *y += 1;
    }
    opt(x) == 4 && opt(y) == 100
}

pub fn result_is_ok() -> bool {
    ok_box().is_ok() && !err_box().is_ok()
}
pub fn result_is_ok_and() -> bool {
    ok().is_ok_and(|x| x == 4) && !ok().is_ok_and(|x| x != 4) && !err().is_ok_and(|_| true)
}
pub fn result_is_err() -> bool {
    !ok_box().is_err() && err_box().is_err()
}
pub fn result_is_err_and() -> bool {
    err().is_err_and(|e| e == 5) && !err().is_err_and(|e| e != 5) && !ok().is_err_and(|_| true)
}
pub fn result_ok() -> bool {
    opt(ok().ok()) == 4 && opt(err().ok()) == 100
}
pub fn result_err() -> bool {
    let test = |r: Result<u32, u8>| match r.err() {
        Some(e) => e as u32,
        None => 100,
    };
    test(ok()) == 100 && test(err()) == 5
}
pub fn result_as_ref() -> bool {
    let test = |r: Result<u32, u8>| match r.as_ref() {
        Ok(x) => *x,
        Err(e) => 200 + *e as u32,
    };
    test(ok()) == 4 && test(err()) == 205
}
pub fn result_as_mut() -> bool {
    let test = |mut r: Result<u32, u8>| {
        match r.as_mut() {
            Ok(x) => *x += 1,
            Err(e) => *e += 1,
        }
        res(r)
    };
    test(ok()) == 5 && test(err()) == 206
}
pub fn result_map() -> bool {
    res(ok().map(double)) == 8 && res(err().map(double)) == 205
}
pub fn result_map_or() -> bool {
    ok().map_or(1, double) == 8 && err().map_or(1, double) == 1
}
pub fn result_map_or_else() -> bool {
    ok().map_or_else(u32::from, double) == 8 && err().map_or_else(u32::from, double) == 5
}
pub fn result_map_or_default() -> bool {
    ok().map_or_default(double) == 8 && err().map_or_default(double) == 0
}
pub fn result_map_err() -> bool {
    res(ok().map_err(|e| e + 1)) == 4 && res(err().map_err(|e| e + 1)) == 206
}
pub fn result_inspect() -> bool {
    res(ok().inspect(|x| assert!(*x == 4))) == 4 && res(err().inspect(|_| panic!())) == 205
}
pub fn result_inspect_err() -> bool {
    res(ok().inspect_err(|_| panic!())) == 4 && res(err().inspect_err(|e| assert!(*e == 5))) == 205
}
pub fn result_as_deref() -> bool {
    let test = |r: Result<Box<u32>, u8>| match r.as_deref() {
        Ok(x) => *x,
        Err(e) => 200 + *e as u32,
    };
    test(ok_box()) == 7 && test(err_box()) == 208
}
pub fn result_as_deref_mut() -> bool {
    let test = |mut r: Result<Box<u32>, u8>| match r.as_deref_mut() {
        Ok(x) => {
            *x += 1;
            *x
        }
        Err(e) => 200 + *e as u32,
    };
    test(ok_box()) == 8 && test(err_box()) == 208
}
pub fn result_expect() -> bool {
    ok().expect("a value") == 4
}
pub fn result_unwrap() -> bool {
    ok().unwrap() == 4
}
pub fn result_unwrap_or_default() -> bool {
    ok().unwrap_or_default() == 4 && err().unwrap_or_default() == 0
}
pub fn result_expect_err() -> bool {
    err().expect_err("an error") == 5
}
pub fn result_unwrap_err() -> bool {
    err().unwrap_err() == 5
}
pub fn result_into_ok() -> bool {
    Ok::<u32, !>(4).into_ok() == 4
}
pub fn result_into_err() -> bool {
    Err::<!, u8>(5).into_err() == 5
}
pub fn result_and() -> bool {
    res(ok().and(Ok(7))) == 7
        && res(ok().and(err())) == 205
        && res(err().and(ok())) == 205
        && res(err().and(Err(6))) == 205
}
pub fn result_and_then() -> bool {
    res(ok().and_then(|x| Ok(x + 1))) == 5
        && res(ok().and_then(|x| Err(x as u8))) == 204
        && res(err().and_then(|x| Ok(x + 1))) == 205
}
pub fn result_or() -> bool {
    res(ok().or(Ok(7))) == 4
        && res(ok().or(err())) == 4
        && res(err().or(ok())) == 4
        && res(err().or(Err(6))) == 206
}
pub fn result_or_else() -> bool {
    res(ok().or_else(|e| Err(e + 1))) == 4
        && res(err().or_else(|e| Ok(e as u32))) == 5
        && res(err().or_else(|e| Err(e + 1))) == 206
}
pub fn result_unwrap_or() -> bool {
    ok().unwrap_or(1) == 4 && err().unwrap_or(1) == 1
}
pub fn result_unwrap_or_else() -> bool {
    ok().unwrap_or_else(u32::from) == 4 && err().unwrap_or_else(u32::from) == 5
}
pub fn result_copied() -> bool {
    res(Ok(&4).copied()) == 4
        && res(Err::<&u32, _>(5).copied()) == 205
        && res(Ok(&mut 4).copied()) == 4
        && res(Err::<&mut u32, _>(5).copied()) == 205
}
pub fn result_cloned() -> bool {
    res(Ok(&4).cloned()) == 4
        && res(Err::<&u32, _>(5).cloned()) == 205
        && res(Ok(&mut 4).cloned()) == 4
        && res(Err::<&mut u32, _>(5).cloned()) == 205
}
pub fn result_transpose() -> bool {
    let test = |r: Result<Option<u32>, u8>| match r.transpose() {
        Some(r) => res(r),
        None => 100,
    };
    test(Ok(some())) == 3 && test(Ok(none())) == 100 && test(Err(5)) == 205
}
pub fn result_flatten() -> bool {
    res(Ok(ok()).flatten()) == 4
        && res(Ok(err()).flatten()) == 205
        && res(Err::<Result<u32, u8>, _>(6).flatten()) == 206
}

pub fn from_and_into() -> bool {
    let x: u32 = double(1).into();
    u32::from(x) == 2
}
pub fn from_bool() -> bool {
    u8::from(true) == 1
        && u16::from(true) == 1
        && u32::from(true) == 1
        && u64::from(true) == 1
        && u128::from(true) == 1
        && usize::from(true) == 1
        && i8::from(true) == 1
        && i16::from(true) == 1
        && i32::from(true) == 1
        && i64::from(true) == 1
        && i128::from(true) == 1
        && isize::from(true) == 1
        && u8::from(false) == 0
        && u16::from(false) == 0
        && u32::from(false) == 0
        && u64::from(false) == 0
        && u128::from(false) == 0
        && usize::from(false) == 0
        && i8::from(false) == 0
        && i16::from(false) == 0
        && i32::from(false) == 0
        && i64::from(false) == 0
        && i128::from(false) == 0
        && isize::from(false) == 0
}
