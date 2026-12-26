// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pairs of functions of which the second can take the place of the first.

/// Rows of a bit matrix, with 64 columns in each word.
pub struct Rows {
    pub target: Vec<u64>,
    pub source: Vec<u64>,
    pub chosen: usize,
}

impl Rows {
    /// Add `source` to `target` in GF(2).
    pub fn combine(&mut self) {
        let words = self.source.len();
        let mut word = 0;
        while word < words {
            self.target[word] ^= self.source[word];
            word += 1;
        }
    }

    /// `combine` with two words in each round.
    pub fn combine_unrolled(&mut self) {
        let words = self.source.len();
        let mut word = 0;
        while word < words {
            self.target[word] ^= self.source[word];
            word += 1;
            if word < words {
                self.target[word] ^= self.source[word];
                word += 1;
            }
        }
    }

    fn weight(&self, word: usize) -> u32 {
        self.source[word].count_ones()
    }

    /// Choose the lightest word from `start` on that is not empty.
    pub fn choose(&mut self, start: usize) -> u32 {
        let mut lightest = u32::MAX;
        for word in start..self.source.len() {
            let weight = self.weight(word);
            if weight != 0 && weight < lightest {
                self.chosen = word;
                lightest = weight;
            }
        }
        lightest
    }

    /// `choose` with the other test first.
    pub fn choose_reordered(&mut self, start: usize) -> u32 {
        let mut lightest = u32::MAX;
        for word in start..self.source.len() {
            let weight = self.weight(word);
            if weight < lightest && weight != 0 {
                lightest = weight;
                self.chosen = word;
            }
        }
        lightest
    }

    /// The first word from `start` on that is not empty in `target` and has
    /// `weight` bits in `source`. Panics if it looks past the end of `source`.
    pub fn find(&self, start: usize, weight: u32) -> Option<usize> {
        for word in start..self.target.len() {
            let target = self.target[word];
            if self.weight(word) == weight && target != 0 {
                return Some(word);
            }
        }
        None
    }

    /// `find` with the other test first, so it calls `weight` for fewer words.
    pub fn find_reordered(&self, start: usize, weight: u32) -> Option<usize> {
        for word in start..self.target.len() {
            let target = self.target[word];
            if target != 0 && self.weight(word) == weight {
                return Some(word);
            }
        }
        None
    }

    /// Set the lowest bit of a word that is less than `limit`.
    pub fn mark(&mut self, word: usize, limit: u64) -> bool {
        if self.target[word] < limit {
            let value = self.target[word];
            self.target[word] = value | 1;
            return true;
        }
        false
    }

    /// `mark` with one lookup before the test.
    pub fn mark_once(&mut self, word: usize, limit: u64) -> bool {
        let value = self.target[word];
        let low = value < limit;
        if low {
            self.target[word] = 1 | value;
        }
        low
    }

    fn cell(&self, row: usize, words: usize, word: usize) -> u64 {
        self.target[row * words + word]
    }

    /// Store a word of the first row of `target` in `chosen`, if each row has
    /// `words` words.
    pub fn pick(&mut self, words: usize, word: usize) {
        self.chosen = self.cell(0, words, word) as usize;
    }

    /// `pick` without the call. The first row starts at 0.
    pub fn pick_inlined(&mut self, _words: usize, word: usize) {
        self.chosen = self.target[word] as usize;
    }

    /// Whether a bit of `target` is set.
    pub fn get(&self, bit: usize) -> bool {
        let (word, mask) = position(bit);
        self.target[word] & mask != 0
    }

    /// `get` without the call, and with shifts instead of divisions.
    pub fn get_shifted(&self, bit: usize) -> bool {
        (self.target[bit >> 6] & (1 << (bit & 63))) > 0
    }

    /// Clear the chosen column in `rows` rows of `target`, which have `words`
    /// words each.
    pub fn clear(&mut self, rows: usize, words: usize) {
        for row in 0..rows {
            let (word, mask) = position(self.chosen);
            self.target[row * words + word] &= !mask;
        }
    }

    /// `clear` with a mask that is computed once.
    pub fn clear_hoisted(&mut self, rows: usize, words: usize) {
        let word = self.chosen / 64;
        let keep = !(1 << (self.chosen % 64));
        for row in 0..rows {
            self.target[row * words + word] &= keep;
        }
    }

    /// Clear the columns outside of `low..high` in the first word of each of
    /// `rows` rows of `target`, which have `words` words each.
    pub fn crop(&mut self, rows: usize, words: usize, low: u32, high: u32) {
        for row in 0..rows {
            let columns = Columns { low, high };
            self.target[row * words] &= columns.mask();
        }
    }

    /// `crop` with a mask that is computed once.
    pub fn crop_hoisted(&mut self, rows: usize, words: usize, low: u32, high: u32) {
        let columns = Columns { low, high };
        let mask = columns.mask();
        for row in 0..rows {
            self.target[row * words] &= mask;
        }
    }

    /// Not the same as `crop`: it leaves out the first row.
    pub fn crop_others(&mut self, rows: usize, words: usize, low: u32, high: u32) {
        let columns = Columns { low, high };
        let mask = columns.mask();
        for row in 1..rows {
            self.target[row * words] &= mask;
        }
    }

    /// Double `chosen` in each round.
    pub fn double(&mut self, rounds: usize) {
        for _ in 0..rounds {
            self.chosen += self.chosen;
        }
    }

    /// Not the same as `double`: it adds the value from before the first round.
    pub fn double_stale(&mut self, rounds: usize) {
        let chosen = self.chosen;
        for _ in 0..rounds {
            self.chosen += chosen;
        }
    }

    /// Follow the links in `source` from `start` on until there is a 0.
    pub fn last(&self, start: usize) -> usize {
        let mut word = start;
        while self.source[word] != 0 {
            word = self.source[word] as usize;
        }
        word
    }

    /// `last` with one read of each link.
    pub fn last_once(&self, start: usize) -> usize {
        let mut word = start;
        loop {
            let link = self.source[word];
            if link == 0 {
                return word;
            }
            word = link as usize;
        }
    }

    fn weight_or_zero(&self, word: usize) -> u32 {
        if word < self.source.len() { self.source[word].count_ones() } else { 0 }
    }

    /// Whether two words have more than `weight` bits.
    pub fn both(&self, left: usize, right: usize, weight: u32) -> bool {
        let left = self.weight_or_zero(left) > weight;
        let right = self.weight_or_zero(right) > weight;
        left && right
    }

    /// `both` in the other order, and without a call that is not needed.
    pub fn both_lazy(&self, left: usize, right: usize, weight: u32) -> bool {
        self.weight_or_zero(right) > weight && self.weight_or_zero(left) > weight
    }
}

/// Some columns of a word.
struct Columns {
    low: u32,
    high: u32,
}

impl Columns {
    fn mask(&self) -> u64 {
        (1 << self.high) - (1 << self.low)
    }
}

/// Rows of bytes.
pub struct Rest {
    pub width: usize,
    pub rows: Vec<Vec<u8>>,
}

/// Rows of which the last ones may be in `rest`, and an order of them.
pub struct Split {
    pub words: Vec<u64>,
    pub rest: Option<Rest>,
    pub order: Vec<usize>,
}

impl Split {
    fn height(&self) -> usize {
        self.words.len()
    }

    /// Swap two rows, which must not be in `rest`.
    pub fn exchange(&mut self, left: usize, right: usize) {
        if let Some(ref rest) = self.rest {
            assert!(left < self.height() - rest.rows.len());
            assert!(right < self.height() - rest.rows.len());
        }
        self.words.swap(left, right);
        self.order.swap(left, right);
    }

    /// `exchange` with one computation of the limit.
    pub fn exchange_once(&mut self, left: usize, right: usize) {
        if let Some(ref rest) = self.rest {
            let limit = self.height() - rest.rows.len();
            assert!(left < limit);
            assert!(right < limit);
        }
        self.words.swap(left, right);
        self.order.swap(left, right);
    }

    /// Like `exchange_once`, but swaps nothing if there is a `rest`.
    pub fn exchange_alone(&mut self, left: usize, right: usize) {
        if let Some(ref rest) = self.rest {
            let limit = self.height() - rest.rows.len();
            assert!(left < limit);
            assert!(right < limit);
            return;
        }
        self.words.swap(left, right);
        self.order.swap(left, right);
    }
}

/// The word of a bit, and the mask for it.
fn position(bit: usize) -> (usize, u64) {
    (bit / 64, 1 << (bit % 64))
}

/// Add `source` to `target` in GF(2).
pub fn add(target: &mut [u64], source: &[u64]) {
    for (target, &source) in target.iter_mut().zip(source) {
        *target ^= source;
    }
}

/// `add` with two words in each round.
pub fn add_unrolled(target: &mut [u64], source: &[u64]) {
    let mut words = target.iter_mut().zip(source);
    while let Some((target, &source)) = words.next() {
        *target ^= source;
        let Some((target, &source)) = words.next() else { break };
        *target ^= source;
    }
}

/// Not the same as `add`: it leaves out the last word of an odd number.
pub fn add_pairs(target: &mut [u64], source: &[u64]) {
    let mut words = target.iter_mut().zip(source);
    while let Some((first, &one)) = words.next() {
        let Some((second, &two)) = words.next() else { break };
        *first ^= one;
        *second ^= two;
    }
}

/// Panics if `index` is out of bounds.
pub fn lookup(table: &[u32; 256], index: usize) -> u32 {
    table[index]
}

/// Does not panic.
pub fn lookup_or_zero(table: &[u32; 256], index: usize) -> u32 {
    if index < 256 { table[index] } else { 0 }
}

/// How many bits a byte has.
const BITS: [u8; 256] = {
    let mut bits = [0; 256];
    let mut byte = 1;
    while byte < 256 {
        bits[byte] = bits[byte / 2] + (byte % 2) as u8;
        byte += 1;
    }
    bits
};

/// The cost of two bytes that have this number of bits.
const COST: [u8; 17] = [0, 3, 5, 6, 8, 10, 11, 13, 16, 17, 19, 22, 23, 25, 28, 30, 31];

/// The cost of two bytes.
pub fn cost(left: u8, right: u8) -> u8 {
    let left = BITS[left as usize] as usize;
    let right = BITS[right as usize] as usize;
    COST[left + right]
}

/// `cost` without bounds checks.
pub fn cost_unchecked(left: u8, right: u8) -> u8 {
    // SAFETY: A byte is less than 256. No entry of `BITS` is more than 8, so
    // the last index is at most 16.
    unsafe {
        let left = *BITS.get_unchecked(left as usize) as usize;
        let right = *BITS.get_unchecked(right as usize) as usize;
        *COST.get_unchecked(left + right)
    }
}

/// Not the same as `cost`: it counts the bits of `left` twice.
pub fn cost_left(left: u8, _right: u8) -> u8 {
    // SAFETY: As in `cost_unchecked`.
    unsafe {
        let left = *BITS.get_unchecked(left as usize) as usize;
        *COST.get_unchecked(left + left)
    }
}

/// How many entries are in `low..high`.
pub fn count(table: &[u32; 256], low: u32, high: u32) -> u32 {
    let mut found = 0;
    for index in 0..table.len() {
        if table[index] >= low && table[index] < high {
            found += 1;
        }
    }
    found
}

/// How many entries are above `low`, or also those that are `low`.
pub fn above(table: &[u32; 256], low: u32, or_low: bool) -> u32 {
    let mut found = 0;
    for index in 0..table.len() {
        if or_low {
            if table[index] >= low {
                found += 1;
            }
        } else if table[index] > low {
            found += 1;
        }
    }
    found
}

/// `above` with one loop for each kind of comparison.
pub fn above_unswitched(table: &[u32; 256], low: u32, or_low: bool) -> u32 {
    let mut found = 0;
    if or_low {
        for index in 0..table.len() {
            if table[index] >= low {
                found += 1;
            }
        }
    } else {
        for index in 0..table.len() {
            if table[index] > low {
                found += 1;
            }
        }
    }
    found
}

/// `count` with one read of each entry.
pub fn count_once(table: &[u32; 256], low: u32, high: u32) -> u32 {
    let mut found = 0;
    for index in 0..table.len() {
        let entry = table[index];
        if entry < low || entry >= high {
            continue;
        }
        found += 1;
    }
    found
}
