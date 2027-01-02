# CLEMENS

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24545484.svg)](https://doi.org/10.5281/zenodo.24545484)

[![Kernel certificate](https://github.com/BenFrohman/CLEMENS/actions/workflows/kernel-certificate.yml/badge.svg?branch=main)](https://github.com/BenFrohman/CLEMENS/actions/workflows/kernel-certificate.yml) [![Lean header](https://github.com/BenFrohman/CLEMENS/actions/workflows/lean-header.yml/badge.svg?branch=main)](https://github.com/BenFrohman/CLEMENS/actions/workflows/lean-header.yml) [![License: Apache-2.0](https://img.shields.io/badge/License-Apache%202.0-blue.svg)](LICENSE) [![ORCID](https://img.shields.io/badge/ORCID-0009--0006--7068--3718-brightgreen.svg)](https://orcid.org/0009-0006-7068-3718)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24546175.svg)](https://doi.org/10.5281/zenodo.24546175)

Conditional reduction for the Clemens conjecture in Lean 4.

The Clemens conjecture says that on a general quintic threefold $X \subset \mathbb{P}^4$ there are only finitely many rational curves of each degree $d$. This repository records, in Lean 4:

- the known range (Cotterill: the strong form for $1 \le d \le 11$; Ballico–Fontanari 2023: finiteness for smooth curves of degree $12$), taken as recorded data, not re-proved;
- the logical reduction that the full conjecture is equivalent to the birational tail $d \ge 12$ (`frohman_clemens_equivalence`, `clemens_iff_singular12_and_ge13`);
- dimension counts and Riemann–Roch bookkeeping on $\mathbb{P}^1$ (`ambientQuinticSpaceDim_eq_125`, `line_riemann_roch`, `normal_bundle_h1_eq_zero_iff_balanced`, …).

The tail $d \ge 12$ stays open. No term is supplied for the incidence-dimension statement in degrees $\ge 12$.

Modules: `Clemens/Basic.lean`, `Clemens/Conjecture.lean`, `Clemens/IncidenceRigidityEquivalence.lean`, `Clemens/IncidenceRigidityTheorem.lean`. The last two are alternative versions that declare the same names, so `lake build` checks each module on its own.

## Zenodo

- *A Machine-Checked Frontier Reduction and Cohomological Rigidity Equivalence for Clemens' Conjecture*: [10.5281/zenodo.24546175](https://doi.org/10.5281/zenodo.24546175)
- *Unconditional Lean 4 Records and New Bounds for Open Frontiers in Hodge, Clemens, and Elliptic Curve Torsion*: [10.5281/zenodo.24545484](https://doi.org/10.5281/zenodo.24545484)

This material is kept separate from `BenFrohman/HODGE`; the two are independent open problems.

## How to reproduce

One command, from a clone (needs [elan](https://github.com/leanprover/elan); it installs `leanprover/lean4:v4.22.0` from `lean-toolchain`):

```bash
lake exe cache get && lake build
```

The dependency lock file is `lake-manifest.json`. It was produced by Lake itself in the **Lake manifest** CI workflow, not written by hand.

## What CI checks

- **Kernel certificate** (`.github/workflows/kernel-certificate.yml`): installs the pinned toolchain with elan, records the toolchain and the sha256 of `lake-manifest.json`, runs `lake build`, scans every tracked `.lean` file and the full build log for `sorry`/`admit`/`native_decide`/`axiom` (no skip lists), runs `#print axioms` (`collectAxioms`) on every theorem, and replays every module through Lean's external kernel checker. The raw logs are uploaded as the `kernel-certificate` artifact of each run. Only that official CI artifact counts as a certificate.
- **Lean header** (`.github/workflows/lean-header.yml`): every Lean file starts with the copyright block (`scripts/lean_header.py --check .`).
- **Lake manifest** (`.github/workflows/lake-manifest.yml`): regenerates the lock file with `lake update` when the lakefile or toolchain changes.

Accepted axioms: `propext`, `Classical.choice`, `Quot.sound` only.

## License and citation

Lean code: Apache License 2.0 ([LICENSE](LICENSE), [NOTICE](NOTICE)). Papers: CC BY 4.0.

Copyright (c) 2026 Benjamin Stanley Frohman ([ORCID 0009-0006-7068-3718](https://orcid.org/0009-0006-7068-3718)), Independent Researcher, Texas, United States.

## Paper

- Published Zenodo paper (10.5281/zenodo.24545484): [status_record.pdf](paper/status_record.pdf), [hypothesis.pdf](paper/hypothesis.pdf)
