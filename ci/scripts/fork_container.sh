#!/usr/bin/env bash
#
# Copyright 2026 The Fuchsia Authors
#
# Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
# <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
# license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
# This file may not be copied, modified, or distributed except according to
# those terms.

# Runs `ci/checks.toml` check commands in forks, which cannot run the
# `anneal-ci` engine. Each subcommand is one step of a `fork-ci.yml` job:
#
#   fork_container.sh image <env>...
#     Build `ci/docker/<env>.Dockerfile` as the local image `<env>:fork`. If
#     `FORK_IMAGE_TOKEN` is set, first look for the tree that a trunk run of
#     `fork-images.yml` saved of the image with the same inputs, and use that
#     instead; `ci/fork_image.py` explains which runs it accepts.
#
#   fork_container.sh save <env> <file>
#     Write the files of the local image `<env>:fork` to `<file>` as a
#     squashfs tree, for `fork-images.yml` to upload.
#
#   fork_container.sh use <env> <file>
#     Make `<env>:fork` from a tree that `save` wrote, without unpacking it:
#     mount `<file>`, import the small part of the tree as the image, and
#     have `run` mount the rest into the container. `use_tree` explains.
#
#   fork_container.sh blobs [zerocopy]
#     Vendor the locked crates with the `anneal-verify:fork` image and, when
#     asked, fetch the pinned zerocopy tree. After the image build, only this
#     step and `fetch-oleans` use the network.
#
#   fork_container.sh fetch-oleans
#     Make the directory that `run` shows as `/scratch/olean-cache`. If
#     `FORK_IMAGE_TOKEN` is set, fill it with the cache of compiled Lean
#     modules that a trunk run of `fork-ci.yml` saved, for
#     `ci/checks/ws_build.py --base-cache-dir`; `ci/fork_image.py` explains
#     which runs it accepts and why a stale cache is safe.
#
#   fork_container.sh save-oleans <file>
#     Pack that directory, which a build has filled, into `<file>` for
#     `fork-ci.yml` to upload.
#
#   fork_container.sh run <env> [option]... -- <command>...
#     Run a check command in `<env>:fork` with the mounts and isolation flags
#     of the engine's OCI backend
#     (`ci/engine/crates/sandbox/src/backends.rs`). `run_check` explains where
#     the container differs from that backend. Options:
#       --nested-sandbox    Let the command create sandboxes of its own, such
#                           as `bwrap`, in new user namespaces.
#       --mask-lean         Hide `lean` and `lake` and drop their directories
#                           from `PATH`, as the engine does for a sub-sandbox
#                           with `disable_lean_elab = true`.
#       --zerocopy          Mount the zerocopy tree that `blobs` fetched.
#       --env NAME=VALUE    Set one more environment variable.

set -euo pipefail
# Let a failing command substitution stop the script.
shopt -s inherit_errexit

die() {
  echo "fork_container.sh: $*" >&2
  exit 2
}

: "${GITHUB_WORKSPACE:?}"
: "${RUNNER_TEMP:?}"

VENDOR_DIR="${RUNNER_TEMP}/vendor"
ZEROCOPY_DIR="${RUNNER_TEMP}/zerocopy"
# Where `use` mounts the tree of `<env>:fork`, as `${TREE_DIR}/<env>`.
TREE_DIR="${RUNNER_TEMP}/tree"
# The image's configuration, in the tree that `save` writes.
TREE_CONFIG=.fork-image.json
# The cache of compiled Lean modules; `run` mounts its parent as `/scratch`.
OLEAN_CACHE_DIR="${RUNNER_TEMP}/scratch/olean-cache"
FORK_IMAGE_PY="${GITHUB_WORKSPACE}/ci/fork_image.py"

require_env_name() {
  if [[ ! "$1" =~ ^anneal-[a-z0-9-]+$ ]]; then
    die "invalid environment name: $1"
  fi
}

# Set `TREE_MOUNTS` to the `docker run` options that mount the large
# directories of the tree of `<env>:fork`, and `TREE_PATHS` to these
# directories, relative to the tree. Both are empty if the image was built
# here and so has all its files.
#
# The large directories are those in `/usr` and `/opt`, which hold the
# toolchains. `/usr/sbin` stays in the image: `docker run --init` mounts its
# init program there, and Docker cannot add a file to a read-only mount.
tree_mounts() {
  local root="${TREE_DIR}/$1"
  local dir rel
  TREE_MOUNTS=()
  TREE_PATHS=()
  if ! mountpoint -q "${root}"; then
    return 0
  fi
  for dir in "${root}"/usr/*/ "${root}"/opt/*/; do
    dir="${dir%/}"
    rel="${dir#"${root}"/}"
    if [ ! -d "${dir}" ] || [ -L "${dir}" ] || [ "${rel}" = usr/sbin ]; then
      continue
    fi
    TREE_MOUNTS+=(-v "${dir}:/${rel}:ro")
    TREE_PATHS+=("${rel}")
  done
}

# `docker load` of an image of these sizes takes a minute, most of a job's
# set-up. A squashfs tree needs no unpacking: the kernel reads from it what a
# check opens. Docker runs no container from a directory, so the image
# `<env>:fork` becomes the tree without its large directories, with the
# environment and working directory of the image that `save` saw, and
# `tree_mounts` adds the large directories to each container, read-only as
# the whole image is under `run`.
use_tree() {
  if [ "$#" -ne 2 ]; then
    die "use: expected an environment name and a file"
  fi
  local env_name="$1" file="$2"
  local root="${TREE_DIR}/${env_name}"
  local changes="${RUNNER_TEMP}/${env_name}.changes"
  local rel
  local -a excludes=("--exclude=./${TREE_CONFIG}") import_args=()
  require_env_name "${env_name}"
  sudo mkdir -p "${root}"
  sudo mount -t squashfs -o loop,ro "${file}" "${root}"
  tree_mounts "${env_name}"
  if [ "${#TREE_PATHS[@]}" -eq 0 ]; then
    die "use: ${file} holds no directory of /usr or /opt"
  fi
  for rel in "${TREE_PATHS[@]}"; do
    excludes+=("--exclude=./${rel}/*")
  done
  python3 -I -B "${FORK_IMAGE_PY}" import-args "${root}/${TREE_CONFIG}" \
    > "${changes}"
  mapfile -d '' -t import_args < "${changes}"
  rm -f "${changes}"
  # In the pipeline, `pipefail` reports a failure of either command. Only
  # root can read every file of the tree.
  sudo tar -C "${root}" --anchored "${excludes[@]}" -cf - . \
    | docker import "${import_args[@]}" - "${env_name}:fork" >&2
}

# Stop using a tree that `use_tree` could not make an image of.
drop_tree() {
  local root="${TREE_DIR}/$1"
  while mountpoint -q "${root}"; do
    sudo umount "${root}"
  done
  docker image rm --force "$1:fork" >/dev/null 2>&1 || true
}

# Use the tree of `<env>:fork` from a trunk run's artifact. Print `loaded` on
# success; print nothing if there is no such artifact or it cannot be used,
# so that the caller builds the image.
load_trunk_image() {
  local env_name="$1"
  local archive="${RUNNER_TEMP}/${env_name}.squashfs"
  local status=0
  if [ -z "${FORK_IMAGE_TOKEN:-}" ]; then
    return 0
  fi
  python3 -I -B "${FORK_IMAGE_PY}" \
    fetch "${env_name}" --out "${archive}" || status=$?
  if [ "${status}" -eq 0 ]; then
    # A process of its own: in a function called left of `||`, `set -e`
    # does not stop at a command that fails.
    bash "${BASH_SOURCE[0]}" use "${env_name}" "${archive}" || status=$?
    if [ "${status}" -eq 0 ]; then
      docker image inspect "${env_name}:fork" >/dev/null || status=$?
    fi
    if [ "${status}" -ne 0 ]; then
      drop_tree "${env_name}"
    fi
  fi
  if [ "${status}" -eq 0 ]; then
    echo loaded
  else
    rm -f "${archive}"
    echo "fork_container.sh: building ${env_name}:fork here" >&2
  fi
}

build_images() {
  if [ "$#" -eq 0 ]; then
    die "image: expected at least one environment name"
  fi
  local env_name loaded
  for env_name in "$@"; do
    require_env_name "${env_name}"
    loaded="$(load_trunk_image "${env_name}")"
    if [ "${loaded}" != loaded ]; then
      # An image that is built here holds all its files, so no container of
      # it may get the directories of a tree.
      if mountpoint -q "${TREE_DIR}/${env_name}"; then
        drop_tree "${env_name}"
      fi
      docker build \
        --file "${GITHUB_WORKSPACE}/ci/docker/${env_name}.Dockerfile" \
        --tag "${env_name}:fork" \
        "${GITHUB_WORKSPACE}"
    fi
    docker image ls "${env_name}:fork"
  done
}

save_image() {
  if [ "$#" -ne 2 ]; then
    die "save: expected an environment name and a file"
  fi
  require_env_name "$1"
  local config="${RUNNER_TEMP}/$1.config.json"
  local container
  if ! command -v mksquashfs >/dev/null; then
    sudo apt-get update
    sudo apt-get install --yes --no-install-recommends squashfs-tools
  fi
  # `use_tree` gives the image it imports this environment and working
  # directory, which a tree of files does not record.
  docker image inspect --format '{{json .Config}}' "$1:fork" > "${config}"
  container="$(docker create "$1:fork" true)"
  docker cp "${config}" "${container}:/${TREE_CONFIG}"
  rm -f "$2"
  # In the pipeline, `pipefail` reports a failure of either command.
  docker export "${container}" \
    | mksquashfs - "$2" -tar -comp zstd -Xcompression-level 9 -b 1M \
        -noappend -no-progress -quiet
  docker rm "${container}" >/dev/null
  rm -f "${config}"
  ls -l "$2"
}

vendor_crates() {
  local blob_dir="${RUNNER_TEMP}/blob"
  mkdir -p "${blob_dir}" "${VENDOR_DIR}"
  # The script strips Cargo configuration and credentials from the tree it
  # packs. Cargo downloads the crates into its home directory, which is the
  # image's `/opt/cargo`; that is read-only when it comes from a tree, so
  # give Cargo a home that it can write to.
  tree_mounts anneal-verify
  docker run --rm \
    -v "${GITHUB_WORKSPACE}:/work:ro" \
    -v "${blob_dir}:/out:rw" \
    "${TREE_MOUNTS[@]}" \
    -e CARGO_HOME=/tmp/cargo-home \
    -w /work \
    anneal-verify:fork \
    python3 -I -B /work/ci/docker/vendor_crates_blob.py \
      --output /out/vendor-crates.tar.zst
  tar --zstd -xf "${blob_dir}/vendor-crates.tar.zst" -C "${VENDOR_DIR}"
  # The container wrote the archive as root.
  sudo rm -rf "${blob_dir}"
  du -sh "${VENDOR_DIR}"
}

# Fetches the whole tree at the pinned commit, as the engine does for its
# `zerocopy` data blob.
fetch_zerocopy() {
  local pin="${GITHUB_WORKSPACE}/ci/pins/zerocopy-dogfood.json"
  local repository revision
  repository="$(jq -er .repository "${pin}")"
  revision="$(jq -er .revision "${pin}")"
  if [[ ! "${repository}" =~ ^[A-Za-z0-9_-]+/[A-Za-z0-9_-]+$ ]]; then
    die "invalid zerocopy repository in ${pin}"
  fi
  if [[ ! "${revision}" =~ ^[0-9a-f]{40}$ ]]; then
    die "invalid zerocopy revision in ${pin}"
  fi
  local git_dir="${RUNNER_TEMP}/zerocopy.git"
  git init --quiet --bare "${git_dir}"
  git -C "${git_dir}" fetch --quiet --depth 1 \
    "https://github.com/${repository}.git" "${revision}"
  mkdir -p "${ZEROCOPY_DIR}"
  git -C "${git_dir}" archive --format=tar "${revision}" \
    | tar -x -C "${ZEROCOPY_DIR}"
  rm -rf "${git_dir}"
  du -sh "${ZEROCOPY_DIR}"
}

fetch_blobs() {
  local want_zerocopy=0
  local blob
  for blob in "$@"; do
    case "${blob}" in
      zerocopy) want_zerocopy=1 ;;
      *) die "blobs: unknown data blob: ${blob}" ;;
    esac
  done
  vendor_crates
  if [ "${want_zerocopy}" -eq 1 ]; then
    fetch_zerocopy
  fi
}

# Prints the image's `PATH` without the directories whose names mention Lean
# or elan.
path_without_lean() {
  local image_env image_path dir
  local -a dirs kept=()
  image_env="$(docker image inspect \
    --format '{{range .Config.Env}}{{println .}}{{end}}' "$1")"
  image_path="$(sed -n 's/^PATH=//p' <<< "${image_env}")"
  if [ -z "${image_path}" ]; then
    die "run: image $1 sets no PATH"
  fi
  IFS=: read -r -a dirs <<< "${image_path}"
  for dir in "${dirs[@]}"; do
    case "${dir,,}" in
      *lean* | *elan*) ;;
      *) kept+=("${dir}") ;;
    esac
  done
  local IFS=:
  echo "${kept[*]}"
}

run_check() {
  if [ "$#" -eq 0 ]; then
    die "run: expected an environment name"
  fi
  local env_name="$1"
  shift
  require_env_name "${env_name}"

  local nested_sandbox=0 mask_lean=0
  local -a opts=()
  while [ "$#" -gt 0 ]; do
    case "$1" in
      --nested-sandbox)
        nested_sandbox=1
        shift
        ;;
      --mask-lean)
        opts+=(
          -v /dev/null:/opt/anneal-lean/bin/lean:ro
          -v /dev/null:/opt/anneal-lean/bin/lake:ro
        )
        mask_lean=1
        shift
        ;;
      --zerocopy)
        if [ ! -d "${ZEROCOPY_DIR}/zerocopy" ]; then
          die "run: no zerocopy tree; run \`blobs zerocopy\` first"
        fi
        opts+=(
          -v "${ZEROCOPY_DIR}:/opt/zerocopy-dogfood:ro"
          -e ANNEAL_ZEROCOPY_ROOT=/opt/zerocopy-dogfood/zerocopy
        )
        shift
        ;;
      --env)
        if [ "$#" -lt 2 ]; then
          die "run: --env needs NAME=VALUE"
        fi
        opts+=(-e "$2")
        shift 2
        ;;
      --)
        shift
        break
        ;;
      *)
        die "run: unknown option: $1"
        ;;
    esac
  done
  if [ "$#" -eq 0 ]; then
    die "run: expected a command after \`--\`"
  fi
  if [ ! -d "${VENDOR_DIR}" ]; then
    die "run: no vendored crates; run \`blobs\` first"
  fi
  if [ "${mask_lean}" -eq 1 ]; then
    local lean_free_path
    lean_free_path="$(path_without_lean "${env_name}:fork")"
    opts+=(-e "PATH=${lean_free_path}")
  fi

  # A check that contains Lean, a target crate or another child in a sandbox
  # of its own needs an unprivileged user namespace, `mount` and a fresh
  # `/proc`. The runner's AppArmor policy and Docker's default seccomp
  # profile, AppArmor profile and `/proc` masks each deny one of these, so
  # lift them only for such a check. The engine's `bwrap` backend runs checks
  # without them too.
  if [ "${nested_sandbox}" -eq 1 ]; then
    local userns_knob=/proc/sys/kernel/apparmor_restrict_unprivileged_userns
    if [ -e "${userns_knob}" ]; then
      sudo sysctl -w kernel.apparmor_restrict_unprivileged_userns=0
    fi
    opts+=(
      --security-opt=seccomp=unconfined
      --security-opt=apparmor=unconfined
      --security-opt=systempaths=unconfined
    )
  fi

  # `/tmp` is a runner directory, not the backend's `tmpfs`: builds and tests
  # run programs from it, and a `tmpfs` would take its space from the
  # runner's memory.
  mkdir -p "${RUNNER_TEMP}/scratch/home" "${RUNNER_TEMP}/tmp"
  tree_mounts "${env_name}"
  # Without capabilities, root in the container cannot write to the runner's
  # scratch directory, so run as the runner's user.
  local runner_uid runner_gid
  runner_uid="$(id -u)"
  runner_gid="$(id -g)"
  # The image's `ENV` supplies `PATH` and the nightly toolchain paths, as it
  # does under the engine's `bwrap` backend, which CI uses in `google/anneal`.
  # `--init` reaps orphaned processes, as `bwrap` does in its PID namespace;
  # some tests check that a killed grandchild is gone.
  docker run --rm \
    --init \
    --user "${runner_uid}:${runner_gid}" \
    --network=none \
    --read-only \
    --cap-drop=ALL \
    --security-opt=no-new-privileges:true \
    -v "${GITHUB_WORKSPACE}:/work:ro" \
    -v "${RUNNER_TEMP}/scratch:/scratch:rw" \
    -v "${RUNNER_TEMP}/tmp:/tmp:rw" \
    -v "${VENDOR_DIR}:/opt/anneal-cargo-vendor:ro" \
    "${TREE_MOUNTS[@]}" \
    -w /work \
    -e HOME=/scratch/home \
    -e TMPDIR=/tmp \
    "${opts[@]}" \
    "${env_name}:fork" \
    "$@"
}

# Make `OLEAN_CACHE_DIR`, with the trunk's cache of compiled Lean modules if
# there is one. The build takes a module from the cache only after it has
# checked the digests that the cache records for it, so a cache that is
# missing, old or damaged costs time and nothing else: the directory is then
# empty, or holds modules that the build compiles again.
fetch_olean_cache() {
  # Not the name that `fork-ci.yml` uploads, so that what is fetched is
  # never uploaded again as if this run had compiled it.
  local archive="${RUNNER_TEMP}/olean-cache.fetched.tar.zst"
  # Outside `/scratch`: the build sees the cache only once it is whole.
  local unpacked="${RUNNER_TEMP}/olean-cache.unpacked"
  local status=0
  if [ "$#" -ne 0 ]; then
    die "fetch-oleans takes no argument"
  fi
  if [ -e "${OLEAN_CACHE_DIR}" ] || [ -e "${unpacked}" ]; then
    die "fetch-oleans: ${OLEAN_CACHE_DIR} or ${unpacked} exists"
  fi
  mkdir -p "${RUNNER_TEMP}/scratch"
  if [ -n "${FORK_IMAGE_TOKEN:-}" ]; then
    python3 -I -B "${FORK_IMAGE_PY}" \
      fetch-oleans --out "${archive}" || status=$?
    if [ "${status}" -eq 0 ]; then
      mkdir "${unpacked}"
      tar --zstd -xf "${archive}" -C "${unpacked}" || status=$?
      rm -f "${archive}"
      if [ "${status}" -eq 0 ]; then
        mv "${unpacked}" "${OLEAN_CACHE_DIR}"
        echo "fork_container.sh: unpacked the trunk's Lean modules" >&2
        return 0
      fi
      # What a damaged archive left is made writable, then removed.
      chmod -R u+rwX "${unpacked}"
      rm -rf "${unpacked}"
    fi
    echo "fork_container.sh: no trunk Lean modules; compiling all" >&2
  fi
  mkdir "${OLEAN_CACHE_DIR}"
}

# Pack `OLEAN_CACHE_DIR` into `<file>`. The build fills the directory
# because it is empty and writable: `ci/prebuild_bundled_oleans.py` then
# records there every module that it compiled.
save_olean_cache() {
  if [ "$#" -ne 1 ]; then
    die "save-oleans takes: <file>"
  fi
  if [ ! -f "${OLEAN_CACHE_DIR}/manifest.json" ]; then
    die "save-oleans: no build has filled ${OLEAN_CACHE_DIR}"
  fi
  # `<file>` exists only if the whole cache is in it.
  tar --use-compress-program='zstd -T0 -3' -cf "$1.partial" \
    -C "${OLEAN_CACHE_DIR}" .
  mv "$1.partial" "$1"
}

if [ "$#" -eq 0 ]; then
  die "expected a subcommand: image, save, use, blobs, fetch-oleans," \
    "save-oleans or run"
fi
subcommand="$1"
shift
case "${subcommand}" in
  image) build_images "$@" ;;
  save) save_image "$@" ;;
  use) use_tree "$@" ;;
  blobs) fetch_blobs "$@" ;;
  fetch-oleans) fetch_olean_cache "$@" ;;
  save-oleans) save_olean_cache "$@" ;;
  run) run_check "$@" ;;
  *) die "unknown subcommand: ${subcommand}" ;;
esac
