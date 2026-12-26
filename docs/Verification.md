# Verification and Reproduction

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Proof guide](Proof.md) ·
[Build log](verification/build.log) ·
[Setup log](verification/setup.log) ·
[Verification log](verification/verification.log) ·
[Palomar static log](verification/registry.log) ·
[Input manifest](verification/sources.sha256)

This document records the single-pass formal verification executed on a
dedicated `x86_64` Linux host on 2026-12-26 UTC (`08:26:08` to `08:44:11` UTC),
together with the offline `PalomarSubmission` static audit performed on this
standalone repository.

## Observed timings and resource usage (x86_64 Linux)

Starting from a clean project build directory with the pinned Mathlib v4.36.0
cache restored (`lake exe cache get`, recorded in
[setup.log](verification/setup.log)), the single-pass script
[`VERIFY_JOBS=4 bash scripts/verify.sh`](../scripts/verify.sh) completed in
**1,083 seconds (18 minutes 3 seconds)** with exit status `0`, zero build
errors, and zero warnings, followed inside the same pass by dual-kernel Lake
Comparator replay (`con-ron --jobs=2 --verified` and Lean's default kernel) via
[`scripts/compare.sh`](../scripts/compare.sh). All raw outputs are preserved
in [verification.log](verification/verification.log) and
[build.log](verification/build.log).

| Stage | Elapsed time (s) | Sampled peak RSS (KiB) | Outcome |
| --- | ---: | ---: | --- |
| Clean build (`Solution` and `Challenge`) | 813.85 | 4,074,040 | 18,837 jobs; 293 project modules built, 0 errors, 0 warnings |
| Static source & metadata audit | 0.31 | 105,640 | 294 `module` Lean files, 16 matched slots, 0 forbidden primitives |
| Pinned dependency audit | 0.51 | 90,936 | 9 pinned packages clean; `Challenge` `trust_level: high` |
| Exact rational finite stress tests (`scripts/finite.py`) | 1.00 | 20,768 | 136,704 configs, 109,812 equalities, 162 + 216 + 16,281 + 288 checks |
| Axiom check (`Axioms.lean`) | 2.22 | 6,000,760 | All 95 declarations use only `[propext, Classical.choice, Quot.sound]` |
| Lake Comparator total (`scripts/compare.sh`) | 267.05 | 8,205,328 | Export, declaration comparison, axiom scan, and dual-kernel replay passed |
| &nbsp;&nbsp;of which `con-ron --jobs=2 --verified` | 20.01 | 537,936 | `con-ron: accepted 79455 declarations (--verified)` |
| &nbsp;&nbsp;of which Lean default kernel (`leanchecker`) | 176.13 | 1,282,572 | `Lean default kernel accepts the solution` / `Your solution is okay!` |
| **Total single-pass verification** | **1,083** | **8,205,328 (~7.83 GiB)** | **Passed (`2026-12-26T08:44:11Z`)** |

In [`scripts/measure.py`](../scripts/measure.py), `seconds` measures wall-clock
duration per stage, `largest_child_maxrss_KiB` records Linux
`getrusage(RUSAGE_CHILDREN)` peak RSS, and `sampled_tree_rss_KiB` sums descendant
RSS at ~1-second intervals (individual kernel rows report single-process peak
sampled RSS and first-to-last observation span). The observed peak tree RSS
(~7.83 GiB) and total wall time (18.05 min; comparator 4.45 min, `con-ron`
20.01 s) sit well within Palomar's default `palomar-namespace-16x32-v1` runner
envelope (31.4 GiB RAM, 350-minute job budget, 60-minute initial `con-ron` cap).

## Scope of verification

1. **Independent specification and proof separation.**
   [`Challenge.lean`](../Challenge.lean) imports only `Mathlib` and shares its
   public definition preamble verbatim with
   [`Holsm/Statement.lean`](../Holsm/Statement.lean). Each of the 16 named
   theorems in `Challenge.lean` uses a private postulate `private axiom spec_*`
   of the exact theorem type on the specification side only.
   [`Solution.lean`](../Solution.lean) and its 291 imported modules under
   [`Holsm/`](../Holsm/) never import `Challenge.lean`, contain zero `sorry`
   or extra axioms, and prove all 16 comparison targets concretely.
2. **Axiom whitelist audit.**
   [`Axioms.lean`](../Axioms.lean) executes `#print axioms` on all 16
   comparison targets and 79 auxiliary declarations (95 declarations in total).
   Every declaration depends exclusively on `propext`, `Classical.choice`, and
   `Quot.sound`.
3. **Dual-kernel Lake Comparator replay.**
   [`scripts/compare.sh`](../scripts/compare.sh) checks that the committed
   [`comparator.json`](../comparator.json) omits `external_kernels` (as required
   for Palomar submission), writes a temporary configuration enabling
   `con-ron --jobs=2 --verified`, and executes `lake comparator` inside Linux
   `bubblewrap` namespaces (`scripts/bwrap-threads.sh` restores deterministic
   single-thread and hash-seed environment variables after `--clearenv`). Both
   `con-ron` (79,455 exported declarations) and Lean's default kernel accepted
   all 16 targets.
4. **Independent exact rational stress tests.**
   [`scripts/finite.py`](../scripts/finite.py) uses only Python's standard
   library (exact `int` and `fractions.Fraction`, zero randomness) to check:
   * **Momentum multiplicities:** hard-core gas with coupling $(2, 1)$ on
     $3 \times 3$, $4 \times 3$, and tilted cyclic tori
     $x - n y \bmod (n^2 + 1)$ ($n = 3, 4$) — 136,704 configurations, 8,236
     orbits, 270 cuts, and 109,812 exact momentum equalities and divisibility
     checks;
   * **Uniform Peierls kernel:** two-level dimer across 162 rational parameter
     tuples matching $\nu^2 / (e^2 + \nu^2)$ times the diamagnetic contact term;
   * **Open energy shells:** 216 strict shell crossings and 16,281 exact
     balanced discrete momentum decompositions;
   * **Extensive packing and pressure rescaling:** 288 exact rational instances
     of the insertion count, boundary budget, and positive quartic pressure
     coefficient.

## Post-verification standalone packaging and fingerprints

After the 2026-12-26 Linux verification run (whose 307-input digest recorded in
[verification.log](verification/verification.log) was
`d9055a398ae30b5320fff5e99dc0302aa956d35b0ee8badb83a392307fbf4b9d`), this
standalone repository updated only English documentation and Palomar v0.4
metadata (`README.md`, `formalization.yaml`, `CITATION.cff`, `docs/`,
`.github/workflows/palomar-preflight.yml`, `scripts/check.py`) together with
comment-only cleanup in 22 `.lean` files removing private monorepo commit
hashes and internal note numbers. **Every non-comment Lean token across all 294
`.lean` files is byte-for-byte identical to the VM-verified build**, as
verified by the comment-stripped digest checked in
[`scripts/check.py`](../scripts/check.py).

| Item | Checked value |
| --- | --- |
| Verification host (VM run) | `x86_64` Linux, Bash, Python 3.12.3, `bubblewrap 0.12.0` |
| Lean | `4.36.0`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| Lake | `5.0.0-src+611c117` |
| Mathlib | `v4.36.0`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (9 pinned packages) |
| `con-ron` (Linux VM run) | `v4.37.0-rc2`, SHA-256 `ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de` |
| `LICENSE` SHA-256 | `cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30` (verbatim Apache-2.0) |
| VM pre-packaging inputs (307 files) | `d9055a398ae30b5320fff5e99dc0302aa956d35b0ee8badb83a392307fbf4b9d` |
| Non-comment Lean SHA-256 (294 files) | `d095fcee7319c4848ac2dd0fb3fc6bb73916105aa2edce91a9ec03f536d4b7a2` |
| Current Lean SHA-256 (294 files) | `0525904add691c826cea82f21dd7fb7871583c71a81eb2b11692af252c4decc9` |
| Current Inputs SHA-256 (310 files) | `ae92dfb913b16b3f93527db4d6ec5eaf31515438f1f6815b57ccc9e74f41cd88` |
| Lean source inventory | 294 `module` files, 29,595 physical lines; longest file `Challenge.lean` (985 lines, 42,843 bytes) |
| Standalone checkout size | `319` files, `1,414,466` bytes (< 2 MiB; limit 500 MiB) |

## PalomarSubmission static checks

Against a clean checkout of
[`PalomarRegistry/PalomarSubmission`](https://github.com/PalomarRegistry/PalomarSubmission/tree/063828e4d5a13cb3a5f7a5f853b3c320e2d980dc)
at commit `063828e4d5a13cb3a5f7a5f853b3c320e2d980dc`, we ran its metadata
validator (`submission_contract.py`), source inspector
(`source_requirements.py`), comparator and manifest checks
(`verify_submission.py`), and ORCID validation against this standalone
repository. All static checks passed, as recorded in
[registry.log](verification/registry.log).

## Reproducing from a fresh checkout

Offline manifest and rational stress checks (no Lean installation required):

```sh
python3 -B scripts/check.py --manifest
python3 -B scripts/finite.py
```

Full Linux single-pass build, audit, and dual-kernel comparator replay (with
`elan`, Lean 4.36.0, `/opt/palomar/bin/con-ron`, `/opt/palomar/bin/bwrap`, and
`PalomarSubmission` installed):

```sh
export PATH="$HOME/.elan/bin:/opt/palomar/bin:$PATH"
export LEAN_NUM_THREADS=1 LEAN_IMPORT_WORKERS=1
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONHASHSEED=0
export GIT_OPTIONAL_LOCKS=0
lake exe cache get
VERIFY_JOBS=4 bash scripts/verify.sh
```

On GitHub Actions,
[`.github/workflows/palomar-preflight.yml`](../.github/workflows/palomar-preflight.yml)
invokes the official `PalomarRegistry/PalomarSubmission` workflow pinned at
`063828e4d5a13cb3a5f7a5f853b3c320e2d980dc` on `palomar-standard-v1` (requiring
the repository to be public).

## Limitations of local verification

The timings and peak memory above were observed on a dedicated `x86_64` Linux
verification host rather than Palomar's hosted CI runner. Hosted GitHub Actions
execution, advisory `nanoda` replay, Palomar Registry acceptance, and
independent peer review lie outside this local verification record.
