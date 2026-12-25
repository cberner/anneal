// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! One function per modeled `Vec` operation. Each is safe, so its proof covers
//! every valid argument, including an index out of bounds and a length whose
//! allocation would be too large: those panic, which aborts here.

pub fn from_elem(n: usize) -> Vec<u8> {
    vec![0; n]
}

pub fn clone(v: &Vec<u8>) -> Vec<u8> {
    v.clone()
}

pub fn clear(v: &mut Vec<u8>) {
    v.clear()
}

pub fn truncate(v: &mut Vec<u8>, n: usize) {
    v.truncate(n)
}

pub fn insert(v: &mut Vec<u8>, i: usize) {
    v.insert(i, 0)
}

pub fn remove(v: &mut Vec<u8>, i: usize) -> u8 {
    v.remove(i)
}

pub fn pop(v: &mut Vec<u8>) -> Option<u8> {
    v.pop()
}

pub fn is_empty(v: &Vec<u8>) -> bool {
    v.is_empty()
}

pub fn to_vec(s: &[u8]) -> Vec<u8> {
    s.to_vec()
}

pub fn from_slice(s: &[u8]) -> Vec<u8> {
    Vec::from(s)
}

pub fn range(v: &Vec<u8>, a: usize, b: usize) -> &[u8] {
    &v[a..b]
}

pub fn range_mut(v: &mut Vec<u8>, a: usize, b: usize) -> &mut [u8] {
    &mut v[a..b]
}

pub fn extend(v: &mut Vec<u8>, s: &[u8]) {
    v.extend(s)
}

pub fn take(v: &mut Vec<u8>) -> Vec<u8> {
    core::mem::take(v)
}

pub fn clone_boxed(b: &Box<Vec<usize>>) -> Box<Vec<usize>> {
    b.clone()
}

pub fn swap_remove(v: &mut Vec<u8>, i: usize) -> u8 {
    v.swap_remove(i)
}

pub fn extend_vec(v: &mut Vec<u8>, w: &Vec<u8>) {
    v.extend(w)
}
