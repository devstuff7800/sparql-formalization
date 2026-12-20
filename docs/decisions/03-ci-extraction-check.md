# Decision 03: checking in CI that the Lean translation is up to date

## The problem

`verification/SparqlOptCore/{Types,Funs}.lean` are generated from `rust/core` by Charon and
Aeneas (`verification/extract.sh`). CI builds the proofs on the committed Lean files, but
never regenerates them. If `rust/core` changes and nobody re-runs the extraction, CI stays
green while the proofs describe code that no longer exists. The check is
`extract.sh --check`, which needs `charon` and `aeneas` from the commit pinned in
`verification/lakefile.toml` (`0a8562fa5bf989a4ecfd7d89af51f6b70509142b`).

## What was checked (December 2026)

* Aeneas publishes **nightly releases** tagged with the commit. The pinned commit has the
  tags `nightly-2026.12.08-0a8562f` to `nightly-2026.12.11-0a8562f`.
* The release asset `aeneas-linux-x86_64.tar.gz` (about 158 MB) for
  `nightly-2026.12.08-0a8562f` downloads and contains `aeneas`, `charon`,
  `charon-driver`, `rust-toolchain` and the Lean backend (`backends/`). That matches the
  `aeneas-release` derivation in Aeneas's `flake.nix`, which copies the Charon release next
  to the `aeneas` binary.
* Its `rust-toolchain` asks for `nightly-2026-11-25` with the components `rustc-dev`,
  `llvm-tools`, `rust-src` and `miri`. `charon-driver` is dynamically linked and needs the
  `rustc-dev` libraries of exactly that nightly.
* Aeneas's `flake.nix` exports `packages.<system>.aeneas` and `charon` (README:
  `nix run github:aeneasverif/aeneas#charon`). It declares no binary cache (`nixConfig`
  has no substituters), so a Nix build compiles OCaml, Charon and a Rust toolchain from
  source.

**Not checked:** running `extract.sh --check` with these binaries. It was not run in this
environment, so whether the committed files are currently up to date is unknown. The first
CI run will tell.

## Options

### A. Download the pinned nightly release (recommended)

```yaml
  extraction:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v7
      - name: Install Charon and Aeneas (pinned)
        run: |
          mkdir -p "$RUNNER_TEMP/aeneas"
          curl -sSfL https://github.com/AeneasVerif/aeneas/releases/download/nightly-2026.12.08-0a8562f/aeneas-linux-x86_64.tar.gz \
            | tar xz -C "$RUNNER_TEMP/aeneas"
          echo "$RUNNER_TEMP/aeneas" >> "$GITHUB_PATH"
          rustup toolchain install nightly-2026-11-25 --profile minimal \
            -c rustc-dev -c llvm-tools -c rust-src
      - name: Check that SparqlOptCore is up to date
        run: RUSTUP_TOOLCHAIN=nightly-2026-11-25 verification/extract.sh --check
```

* Fast: a download and a toolchain install, a few minutes, with no compilation.
* The tag has to be kept in sync with the `rev` in `verification/lakefile.toml`. A small
  script can derive the tag from the `rev` (find the `nightly-*-<short rev>` tag), so there
  is only one place to change.
* Risk: nightly releases may be deleted after a while. Mitigation: cache the tarball with
  `actions/cache`, keyed on the rev, so a deleted release only matters for a new rev. When
  bumping Aeneas, pick a rev that has a release.
* Pass the toolchain explicitly as above, or check whether Charon picks it up from the
  `rust-toolchain` file in the tarball by itself. Confirm on the first run.

### B. Build with Nix from the flake

`nix build github:aeneasverif/aeneas/<rev>#aeneas` (and `#charon`), using
`cachix/install-nix-action` and a cache such as `magic-nix-cache` or a Cachix account.

* Fully reproducible from the rev, with no dependence on release assets.
* Slow without a cache. With no upstream cache, every cold build compiles everything.
  Needs a cache to be practical, and a Cachix account means a secret in the repository.

### C. Build with opam and rustup (the Aeneas README's route)

Install OCaml with opam, `opam install src --deps-only`, and let `make` build Charon.
This is the slowest and most fragile option (opam package versions drift). Only worth it if
A and B both fail.

### D. Run the check less often

Combine with A or B. Run the job only when `rust/core/**`, `verification/**` or
`extract.sh` change (a `paths:` filter), plus once a week. This lowers cost but leaves a
window in which drift is not caught. Not needed with A, which is cheap.

## Recommendation

* A, with the tarball cached on the rev and the tag derived from `lakefile.toml`.
* B as the fallback if the nightly release of a pinned rev disappears.
* Run the job on every push: with A it costs a few minutes.
