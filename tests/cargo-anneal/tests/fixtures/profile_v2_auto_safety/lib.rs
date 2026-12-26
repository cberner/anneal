// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Code whose safety proof needs no input from the user: references, slices and
//! their iterators, arrays, `Vec` fields, structs, enum fields, loops, calls
//! between functions, and unchecked indexes into constant tables.

use core::ops::Range;

/// A bit matrix that packs each row into words.
pub struct Grid {
    pub height: usize,
    pub width: usize,
    pub words: Vec<u64>,
}

impl Grid {
    fn row_words(&self) -> usize {
        self.width.div_ceil(64)
    }

    fn position(&self, row: usize, column: usize) -> (usize, u32) {
        (row * self.row_words() + column / 64, (column % 64) as u32)
    }

    pub fn get(&self, row: usize, column: usize) -> bool {
        let (word, bit) = self.position(row, column);
        self.words[word] & (1 << bit) != 0
    }

    pub fn set(&mut self, row: usize, column: usize, value: bool) {
        let (word, bit) = self.position(row, column);
        if value {
            self.words[word] |= 1 << bit;
        } else {
            self.words[word] &= !(1 << bit);
        }
    }

    pub fn swap(&mut self, row: usize, left: usize, right: usize) {
        let old = self.get(row, left);
        let new = self.get(row, right);
        self.set(row, left, new);
        self.set(row, right, old);
    }

    pub fn swap_rows(&mut self, top: usize, bottom: usize) {
        let words = self.row_words();
        for word in 0..words {
            self.words.swap(top * words + word, bottom * words + word);
        }
    }

    pub fn clear(&mut self) {
        for word in self.words.iter_mut() {
            *word = 0;
        }
    }

    pub fn count(&self, start: usize, end: usize) -> u32 {
        let mut ones = 0;
        for word in start..end {
            ones += self.words[word].count_ones();
        }
        ones
    }
}

/// Counters for the keys from `first` on.
pub struct Counters {
    pub name: String,
    pub first: usize,
    pub counts: Vec<u16>,
}

impl Counters {
    pub fn increment(&mut self, key: usize) {
        self.counts[key - self.first] += 1;
    }
}

/// Rows of different lengths, and a field that no function uses.
pub struct Table {
    pub frozen: bool,
    pub rows: Vec<Vec<u8>>,
    pub hits: [u32; 4],
    pub note: Option<Box<u8>>,
}

impl Table {
    pub fn get(&self, row: usize, column: usize) -> u8 {
        self.rows[row][column]
    }

    pub fn hit(&mut self, kind: usize) {
        if !self.frozen {
            self.hits[kind] += 1;
        }
    }

    pub fn size_in_bytes(&self) -> usize {
        core::mem::size_of::<Self>() + self.rows.len() * core::mem::size_of::<Vec<u8>>()
    }
}

/// A grid, some of whose rows may be in a table instead.
pub struct Split {
    pub grid: Grid,
    pub tail: Option<Table>,
    pub order: Vec<usize>,
}

impl Split {
    pub fn body_rows(&self) -> usize {
        match self.tail {
            None => self.grid.height,
            Some(ref tail) => self.grid.height - tail.rows.len(),
        }
    }

    pub fn swap_rows(&mut self, top: usize, bottom: usize) {
        if let Some(ref tail) = self.tail {
            assert!(top < self.grid.height - tail.rows.len());
            assert!(bottom < self.grid.height - tail.rows.len());
        }
        self.grid.swap_rows(top, bottom);
        self.order.swap(top, bottom);
    }
}

/// Follow parent links until a node is its own parent.
pub fn root(parents: &Vec<usize>, node: usize) -> usize {
    let mut node = node;
    while parents[node] != node {
        node = parents[node];
    }
    node
}

/// The index of the first threshold above `value`.
pub fn bucket(value: u32) -> usize {
    let thresholds: [u32; 4] = [10, 100, 1000, 10000];
    for index in 0..thresholds.len() {
        if value < thresholds[index] {
            return index;
        }
    }
    thresholds.len()
}

/// The largest value, read through an iterator over the slice.
pub fn largest(values: &[u64]) -> u64 {
    let mut largest = 0;
    for &value in values.iter() {
        if value > largest {
            largest = value;
        }
    }
    largest
}

/// Invert every word through a mutable iterator.
pub fn invert(words: &mut [u32]) {
    for word in words.iter_mut() {
        *word = !*word;
    }
}

/// Move the first value to the end, through indexes.
pub fn rotate(values: &mut [u32]) {
    let mut index = 1;
    while index < values.len() {
        let value = values[index - 1];
        values[index - 1] = values[index];
        values[index] = value;
        index += 1;
    }
}

fn store(words: &mut [u32], index: usize, word: u32) {
    words[index] = word;
}

/// Lend the slice to a function that writes it.
pub fn clear_first(words: &mut [u32]) {
    if !words.is_empty() {
        store(words, 0, 0);
    }
}

/// Add `source` to `target` in GF(2), through a zipped iterator.
pub fn combine(target: &mut [u64], source: &[u64]) {
    for (target, &source) in target.iter_mut().zip(source) {
        *target ^= source;
    }
}

/// `combine` that panics if `source` is shorter than `target`.
pub fn combine_all(target: &mut [u64], source: &[u64]) {
    let words = target.len();
    for (target, &source) in target.iter_mut().zip(&source[..words]) {
        *target ^= source;
    }
}

/// The number of positions at which both rows have a one.
pub fn overlap(left: &[u64], right: &[u64]) -> u32 {
    let mut ones = 0;
    for (left, right) in left.iter().zip(right.iter()) {
        ones += (*left & *right).count_ones();
    }
    ones
}

/// Whether the first row overlaps itself.
pub fn is_nonzero(row: &[u64]) -> bool {
    overlap(row, row) != 0
}

/// The sum of the bytes between the header and the checksum at the end.
pub fn sum_body(packet: &[u8], header: usize) -> u32 {
    let mut sum = 0;
    for &byte in packet[header..packet.len() - 1].iter() {
        sum += u32::from(byte);
    }
    sum
}

/// Set the words of a range.
pub fn fill(words: &mut [u32], range: Range<usize>, value: u32) {
    let mut word = range.start;
    while word < range.end {
        words[word] = value;
        word += 1;
    }
}

/// Clear the words from `start` on.
pub fn clear_rest(words: &mut [u32], start: usize) {
    for word in words[start..].iter_mut() {
        *word = 0;
    }
}

/// The number of ones in each byte.
const ONES: [u8; 256] = {
    let mut ones = [0; 256];
    let mut byte = 0;
    while byte < 256 {
        ones[byte] = (byte as u8).count_ones() as u8;
        byte += 1;
    }
    ones
};

/// The square of each number of ones that two bytes can have.
const SQUARES: [u16; 17] = [0, 1, 4, 9, 16, 25, 36, 49, 64, 81, 100, 121, 144, 169, 196, 225, 256];

/// The square of the number of ones, with unchecked indexes into the tables.
pub fn squared_ones(low: u8, high: u8) -> u16 {
    // SAFETY: `ONES` has an entry for each byte. The entries are at most 8, and
    // `SQUARES` has an entry for every sum of two of them.
    unsafe {
        let low = *ONES.get_unchecked(low as usize) as usize;
        let high = *ONES.get_unchecked(high as usize) as usize;
        *SQUARES.get_unchecked(low + high)
    }
}

/// Read through a reference to the argument or to a constant.
pub fn limit(limited: bool, limit: &u32) -> u32 {
    let limit: &u32 = if limited { limit } else { &1000 };
    *limit
}

pub fn narrow(value: usize) -> u16 {
    value.try_into().unwrap()
}

pub fn pack(tag: u8, id: u32) -> [u8; 4] {
    [tag, (id >> 16) as u8, (id >> 8) as u8, id as u8]
}

pub fn unpack(bytes: &[u8; 4]) -> (u8, u32) {
    (bytes[0], ((bytes[1] as u32) << 16) | ((bytes[2] as u32) << 8) | bytes[3] as u32)
}
