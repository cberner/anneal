// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Bind each external artifact to the reviewed request and its replay.

use std::{
    collections::BTreeMap,
    path::{Path, PathBuf},
};

use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use super::{
    Compilation, CrateType, Scope, SymlinkPolicy, declared_file, error, read_input_file, write,
};
use crate::core::inspect::schema::valid_extern_name;

pub(super) const SCOPE_ERROR: &str =
    "--extern requires a selected library unit (--crate-type lib and --select or --instantiate)";

/// Preserve the artifact format but keep host paths out of request identity.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct ExternPin {
    pub(super) path: String,
    sha256: String,
}

fn retained_path(name: &str, source: &Path) -> Result<String, String> {
    if !valid_extern_name(name) {
        return Err(format!("invalid or reserved --extern crate name {name:?}"));
    }
    match source.extension().and_then(|ext| ext.to_str()) {
        Some(ext @ ("rlib" | "rmeta")) => Ok(format!("externs/lib{name}.{ext}")),
        _ => Err(format!("--extern `{name}` must name an .rlib or .rmeta file")),
    }
}

pub(super) fn parse_binding(raw: &str) -> Result<(String, PathBuf), String> {
    let Some((name, path)) = raw.split_once('=') else {
        return Err(format!("expected NAME=PATH external crate binding, got {raw:?}"));
    };
    retained_path(name, Path::new(path))?;
    Ok((name.to_owned(), PathBuf::from(path)))
}

impl ExternPin {
    fn validate(&self, name: &str) -> Result<(), String> {
        if retained_path(name, Path::new(&self.path))? != self.path
            || !crate::is_sha256_hex(&self.sha256)
        {
            return Err(format!("invalid retained path or SHA-256 for --extern `{name}`"));
        }
        Ok(())
    }
}

pub(super) fn stage_cli(
    inputs: &[(String, PathBuf)],
    work: &Path,
    originals: &mut Vec<(PathBuf, String)>,
) -> super::Result<BTreeMap<String, ExternPin>> {
    let mut pins = BTreeMap::new();
    for (name, original) in inputs {
        let path =
            retained_path(name, original).map_err(|msg| error("unsupported", "inputs", msg))?;
        let (bytes, sha256) =
            read_input_file(original, None, SymlinkPolicy::DereferenceRegular, "inputs")?;
        write(&work.join(&path), &bytes)?;
        originals.push((original.clone(), sha256.clone()));
        pins.insert(name.clone(), ExternPin { path, sha256 });
    }
    Ok(pins)
}

fn validate_scope(compilation: &Compilation, scope: &Scope) -> Result<(), &'static str> {
    if !compilation.externs.is_empty()
        && (compilation.crate_type != CrateType::Lib
            || compilation.stdlib_crate.is_some()
            || !matches!(scope, Scope::SelectedUnit { roots, instantiations, .. }
                if !roots.is_empty() || !instantiations.is_empty()))
    {
        return Err(SCOPE_ERROR);
    }
    Ok(())
}

/// Replaying the retained request, including in a batch or shard plan, must
/// check the recorded digest before handing any dependency to capture.
pub(super) fn stage_request(
    compilation: &Compilation,
    scope: &Scope,
    base: &Path,
    work: &Path,
    originals: &mut Vec<(PathBuf, String)>,
) -> super::Result<Vec<(String, PathBuf)>> {
    validate_scope(compilation, scope).map_err(|msg| error("unsupported", "request", msg))?;
    let mut inputs = Vec::new();
    for (name, pin) in &compilation.externs {
        pin.validate(name).map_err(|msg| error("unsupported", "request", msg))?;
        let original = declared_file(base, Path::new(&pin.path))?;
        let (bytes, sha256) =
            read_input_file(&original, Some(&original), SymlinkPolicy::Reject, "inputs")?;
        if sha256 != pin.sha256 {
            return Err(error(
                "unsupported",
                "inputs",
                format!("--extern `{name}` SHA-256 differs from the request"),
            ));
        }
        write(&work.join(&pin.path), &bytes)?;
        originals.push((original.clone(), sha256));
        inputs.push((name.clone(), original));
    }
    Ok(inputs)
}

pub(super) fn capture_digests(pins: &BTreeMap<String, ExternPin>) -> Option<Value> {
    (!pins.is_empty()).then(|| {
        json!(pins.iter().map(|(name, pin)| (name, &pin.sha256)).collect::<BTreeMap<_, _>>())
    })
}

/// Return only the retained files named by both the request and receipt.
pub(crate) fn retained_externs(
    request: &[u8],
    expected: &BTreeMap<String, String>,
) -> Result<Vec<(String, String)>, String> {
    // Older dependency-free receipts do not require a full current request.
    // Inspect the request even when the receipt declares no dependencies.
    let dom = crate::core::inspect::strict_json::StrictJsonDom::parse_with_max_bytes(
        request,
        request.len().max(1),
    )?;
    if expected.is_empty() && dom.pointer("/compilation/externs").is_none() {
        return Ok(Vec::new());
    }
    let request: super::Request = serde_json::from_value(dom).map_err(|e| e.to_string())?;
    validate_scope(&request.compilation, &request.scope)?;
    let pins = request.compilation.externs;
    if pins.len() != expected.len()
        || pins.iter().any(|(name, pin)| expected.get(name) != Some(&pin.sha256))
    {
        return Err("retained request externs disagree with receipt".to_owned());
    }
    pins.into_iter()
        .map(|(name, pin)| {
            pin.validate(&name)?;
            Ok((pin.path, pin.sha256))
        })
        .collect()
}
