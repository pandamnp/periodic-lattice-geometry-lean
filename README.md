# Lean-checked periodic lattice geometry

**Version 0.1.0 · MIT license · Standalone formal geometry. This package is not a new physics result, a Wilson integral calculation, or a Yang–Mills mass-gap proof.**

A standalone four-module Lean 4 development for periodic side-44 combinatorics. It proves a projected ten-face forcing bound under explicit list coverage, cap and projected connectivity predicates; spatial positive-bond encodings and a nonempty-slab lower bound; equivalence of global temporal coverage with per-slab `NoPrivate`; and a cap coverage relaxation yielding a projected bound. These are reusable geometric components with explicitly delimited hypotheses, not a classification of actual distinct, connected Wilson plaquette support. The exact original gauge-theory source has not been integrated or replayed here.

Start with [THEOREMS.md](THEOREMS.md) for exact theorem interfaces and limits, [claims.json](claims.json) for status and source digests, and [verification/PROVENANCE.md](verification/PROVENANCE.md) for prior independent replay evidence fingerprints. The package includes a fresh exact-source replay report, [verification/replay.log](verification/replay.log). Separate model-assisted independent reviewers checked the source modules and private packaging. The included log records the exact-source historical replay; the source bytes and verifier are unchanged for this release. For example, [`Temporal.localIff`](THEOREMS.md#g3--temporal-coverage-is-same-slab-coverage) establishes `Global S ↔ ∀ t, NoPrivate (slab S t)` in the standalone canonical face model, not the original Wilson-support correspondence.

## Reproduce locally (Linux x86-64)

Requires an already installed official Linux x86-64 Lean 4.36.0 distribution matching the pinned release commit and executable digest, `bash`, `sha256sum`, `realpath`, and Python 3. No toolchain is bundled. The identified distribution archive digest is recorded in `verification/PROVENANCE.md`; verify your full toolchain against an authentic official distribution before trusting the result. The script checks the compiler executable hash and reported version but cannot, by itself, certify every dynamically linked library or prove publisher authenticity. It downloads nothing.

From the package root:

```sh
sha256sum --strict -c SHA256SUMS
LEAN_BIN="$(command -v lean)" bash verify.sh > local-replay.log
```

Supply the path to the already installed, pinned Lean executable; no executable is included. `verify.sh` builds disposable copies of the four source files in order with `--trust=0 -DwarningAsError=true`, checks all 40 declared axiom reports, uses only the imported standard library and preceding modules, and emits the result. It does not run hosted CI, use private repository files, invoke an external provider, or install software. The input digest and the printed source signatures should reproduce exactly; run with a matching trusted distribution. It does not establish mathematical originality or any external peer-review outcome.

## Maintainer, citation and AI assistance

Nathaniel Mapaye is the human research maintainer and coordinated the AI-assisted mathematical exploration, code generation and separate model-assisted verification. The checked Lean source is unchanged from the owner-reviewed package. Independent model-assisted verification is not human expert peer review, and no external endorsement or priority is claimed. The maintainer confirmed redistribution rights and approved this exact MIT release. Cite the version using [CITATION.cff](CITATION.cff); see [LICENSE](LICENSE) for the reuse terms. This toolkit does not establish the original physics claims or an unconditional mass gap.
