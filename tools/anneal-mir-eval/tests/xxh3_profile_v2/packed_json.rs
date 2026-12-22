// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Lossless packing of a large JSON document into a small JSON fixture.
//!
//! A capture repeats the same object keys and the same subtrees thousands of
//! times. The packed form names each once:
//!
//! - `shapes` lists the distinct object shapes: the value of `kind` (or
//!   `null`), then the other keys in order.
//! - An array `[0, a, b]` stands for the array `[a, b]`.
//! - An array `[n, a, b]` with `n > 0` stands for an object of shape `n - 1`
//!   whose other values are `a` and `b`.
//! - A string `$i` stands for entry `i` of `shared`, a subtree that occurs
//!   more than once.
//! - Every other scalar stands for itself.

use std::collections::BTreeMap;

use serde_json::{Map, Value, json};

/// Shortest encoded subtree worth a `shared` entry.
const MIN_SHARED_LEN: usize = 8;

/// Restore the document from its packed form.
pub fn unpack(packed: &Value) -> Value {
    let list = |key: &str| packed[key].as_array().expect("packed fixture table");
    let mut shared = Vec::new();
    // An entry refers only to earlier ones.
    for entry in list("shared") {
        let value = unpack_value(entry, list("shapes"), &shared);
        shared.push(value);
    }
    unpack_value(&packed["value"], list("shapes"), &shared)
}

fn unpack_value(packed: &Value, shapes: &[Value], shared: &[Value]) -> Value {
    match packed {
        Value::String(s) => match s.strip_prefix('$') {
            Some(idx) => shared[idx.parse::<usize>().expect("shared index")].clone(),
            None => packed.clone(),
        },
        Value::Array(items) => {
            let (tag, rest) = items.split_first().expect("packed arrays carry a tag");
            let values = rest.iter().map(|v| unpack_value(v, shapes, shared));
            let Some(shape) = (tag.as_u64().expect("shape tag") as usize).checked_sub(1) else {
                return Value::Array(values.collect());
            };
            let (kind, keys) = shapes[shape].as_array().and_then(|s| s.split_first()).unwrap();
            assert_eq!(keys.len(), rest.len(), "values of shape {shape}");
            let mut object = Map::new();
            if !kind.is_null() {
                object.insert("kind".into(), kind.clone());
            }
            object.extend(keys.iter().map(|k| k.as_str().unwrap().to_owned()).zip(values));
            Value::Object(object)
        }
        _ => packed.clone(),
    }
}

/// Pack `value` so that [`unpack`] restores it.
pub fn pack(value: &Value) -> Value {
    let mut shapes = Vec::new();
    let tagged = tag_shapes(value, &mut shapes);
    let mut counts = BTreeMap::new();
    count_subtrees(&tagged, &mut counts);
    let mut shared = Sharing { counts, index: BTreeMap::new(), entries: Vec::new() };
    let value = shared.share(&tagged, true);
    json!({ "shapes": shapes, "shared": shared.entries, "value": value })
}

fn tag_shapes(value: &Value, shapes: &mut Vec<Value>) -> Value {
    match value {
        Value::Object(object) => {
            let kind = object.get("kind").filter(|k| k.is_string());
            let others = object.iter().filter(|(k, _)| kind.is_none() || *k != "kind");
            let mut shape = vec![kind.cloned().unwrap_or(Value::Null)];
            shape.extend(others.clone().map(|(k, _)| json!(k)));
            let shape = Value::Array(shape);
            let idx = shapes.iter().position(|s| *s == shape).unwrap_or_else(|| {
                shapes.push(shape);
                shapes.len() - 1
            });
            let mut out = vec![json!(idx + 1)];
            out.extend(others.map(|(_, v)| tag_shapes(v, shapes)));
            Value::Array(out)
        }
        Value::Array(items) => {
            let mut out = vec![json!(0)];
            out.extend(items.iter().map(|v| tag_shapes(v, shapes)));
            Value::Array(out)
        }
        Value::String(s) => {
            assert!(!s.starts_with('$'), "string {s:?} would read back as a reference");
            value.clone()
        }
        _ => value.clone(),
    }
}

fn count_subtrees(value: &Value, counts: &mut BTreeMap<String, usize>) {
    if let Value::Array(items) = value {
        let count = counts.entry(value.to_string()).or_default();
        *count += 1;
        if *count == 1 {
            items.iter().for_each(|v| count_subtrees(v, counts));
        }
    }
}

struct Sharing {
    counts: BTreeMap<String, usize>,
    index: BTreeMap<String, usize>,
    entries: Vec<Value>,
}

impl Sharing {
    fn share(&mut self, value: &Value, inline: bool) -> Value {
        let Value::Array(items) = value else { return value.clone() };
        let key = value.to_string();
        if inline || self.counts[&key] < 2 || key.len() <= MIN_SHARED_LEN {
            return Value::Array(items.iter().map(|v| self.share(v, false)).collect());
        }
        if let Some(idx) = self.index.get(&key) {
            return json!(format!("${idx}"));
        }
        let entry = self.share(value, true);
        self.entries.push(entry);
        self.index.insert(key, self.entries.len() - 1);
        json!(format!("${}", self.entries.len() - 1))
    }
}
