#!/usr/bin/env bash
# Download the Charon and Aeneas binaries for the Aeneas commit pinned in lakefile.toml, and
# install the Rust toolchain that Charon needs.
#
# Usage: install-aeneas.sh DIR
#   Unpacks the nightly release of the pinned commit into DIR (unless DIR/aeneas exists,
#   e.g. restored from a cache) and installs its Rust toolchain with rustup. Prints the
#   toolchain name on the last line of its output, for RUSTUP_TOOLCHAIN.
#
# Aeneas publishes a release per nightly, tagged `nightly-<date>-<short commit>`, with an
# asset `aeneas-<os>-<arch>.tar.gz` holding `aeneas`, `charon`, `charon-driver`, the Lean
# backend and a `rust-toolchain` file. Only Linux x86-64 is handled here.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
dest="${1:?usage: install-aeneas.sh DIR}"

rev="$(sed -n '/name = "aeneas"/,/^\[/s/^rev = "\([0-9a-f]*\)"/\1/p' "$here/lakefile.toml")"
if [[ ! "$rev" =~ ^[0-9a-f]{40}$ ]]; then
  echo "could not read the Aeneas rev from lakefile.toml" >&2
  exit 1
fi

if [[ ! -x "$dest/aeneas" ]]; then
  tag="$(git ls-remote --tags https://github.com/AeneasVerif/aeneas "refs/tags/nightly-*-${rev:0:7}" \
    | awk '{print $2}' | sed 's|refs/tags/||' | sort | head -1)"
  if [[ -z "$tag" ]]; then
    echo "no nightly release of Aeneas commit $rev; pick a rev that has one" >&2
    exit 1
  fi
  echo "Downloading Aeneas release $tag" >&2
  mkdir -p "$dest"
  curl -sSfL "https://github.com/AeneasVerif/aeneas/releases/download/$tag/aeneas-linux-x86_64.tar.gz" \
    | tar xz -C "$dest"
fi

channel="$(sed -n 's/^channel = "\(.*\)"/\1/p' "$dest/rust-toolchain")"
if [[ -z "$channel" ]]; then
  echo "no toolchain channel in $dest/rust-toolchain" >&2
  exit 1
fi
rustup toolchain install "$channel" --profile minimal -c rustc-dev -c llvm-tools -c rust-src >&2
echo "$channel"
