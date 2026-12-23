# Unlinked Confocal Kepler Ellipses and the Instability of Borromean Gravitational Orbits

[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-blue.svg)](LICENSE)

**Author:** Keven Crick (`kevencrick@icloud.com`, ORCID [0009-0005-1705-5205](https://orcid.org/0009-0005-1705-5205)), Independent Researcher
**Version:** `1.0.0` (2026-12-23) · **DOI:** `10.5281/zenodo.25552278` · **Concept DOI:** `10.5281/zenodo.25552277` · **License:** Apache-2.0
**Paper:** [`paper/main.pdf`](paper/main.pdf) (13 pages)

Can gravity hold bodies on three tracks that form the Borromean rings, and can such an orbit be stable? This release finds a topological obstruction on one simple route and certifies instability on another.

## Results

| Result | Evidence |
|---|---|
| Pairwise disjoint Kepler ellipses with a common focus and pairwise linking number 0 form an unlink. They are never the Borromean rings. | written proof |
| Three disjoint curves with pairwise linking number 0 and nonzero Milnor triple number, each within `delta` of a confocal Kepler ellipse: two of them come within `2 delta` of each other. | written proof, uses Milnor (1954) |
| The published equal-mass Borromean orbits with `N = 6, 12, 15, 18` are spectrally unstable. | computer-assisted, two architectures |
| Order of the semi-latera recta, no cyclic nesting of any length, nesting from linking count zero, shrinking inequality, algebra of the trace test and of the alternating ring mode | 32 Lean 4.37.0 theorems |

The key identity is `1/r(u) + 1/r(-u) = 2/p`. On a line through the focus the eccentricity cancels, so "inside" is the strict order of the semi-latera recta `p` and cannot be cyclic. Ellipses with a common *centre* have no such order, and three of them do form the Borromean rings.

### What Lean proves and what it does not

Lean checks the algebra listed in the last row. **Not formalized:** curves, ambient isotopy, the argument with disjoint shells, link homotopy, Milnor's invariant, matrices and differential equations. These are covered by the written proofs, which passed an internal automated review but have not been peer reviewed. Table 3 of the paper gives the boundary statement by statement.

### Certified traces

If all Floquet multipliers had modulus 1, the trace of the monodromy matrix would be at most `6N` in absolute value.

| `N` | bodies per ring | limit `6N` | certified trace | largest multiplier modulus at least | distance from confocal ellipses at least |
|---:|---:|---:|---|---:|---:|
| 6 | 2 | 36 | `[114.053760, 119.711147]` | `3.168` | `0.0954` |
| 12 | 4 | 72 | `[436.260676, 438.467173]` | `6.059` | `0.3003` |
| 15 | 5 | 90 | `[892.898828, 902.464255]` | `9.921` | `0.4113` |
| 18 | 6 | 108 | `[1989.306290, 1990.763767]` | `18.419` | `0.4787` |

The last column is half the certified track separation of the companion release (unit masses, `G = 1`, period `2 pi`).

## Scope

- The first two results are a topological obstruction for orbits **near confocal Kepler ellipses**. They do not exclude stable Borromean orbits elsewhere in phase space.
- The instability result is a linear statement about four orbits. It says nothing about other `N`, unequal masses or nonlinear dynamics.
- The stability condition for a ring around a central mass is classical: Maxwell 1859, Pendse 1935, Moeckel 1994, Roberts 2000, Vanderbei and Kolemen 2007. It is cited here and not claimed.
- The instability program has not been formally verified. Agreement between two architectures does not detect a logical error common to both runs.

## Contents

| Path | Content |
|---|---|
| `paper/` | `main.tex`, `references.bib`, figure source, `main.pdf` |
| `lean/` | Lean package `KeplerBorromeanCert`, no external packages |
| `src/ladder_instability.py`, `src/engine.cpp` | instability certifier and its 256-bit fixed-point engine |
| `src/orbit_existence_*.py`, `src/borromean_seeds*.json` | existence proofs of the orbits and their input data |
| `src/confocal_check.py`, `src/derived_values.py`, `src/make_figures.py` | exact test on random ellipses, derived numbers, figure |
| `data/results/` | results of the x86_64 runs, derived values, and `headline_values.json`, which pins the numbers of the paper |
| `repro/` | receipts of both architectures, aarch64 results, `verify_all.py` |

## Verify

Static check, Python standard library only, under a minute:

```bash
sha256sum --strict -c SHA256SUMS
python3 -B repro/verify_all.py
```

Repeat the instability proof (one core, `g++` required, about 4 to 25 minutes per line). Work in an empty directory:

```bash
S=/path/to/repo/src
python3 -I -B $S/ladder_instability.py names=BorrOrtho6b,BorrOrtho12_zero controls=1 inputs=$S out=a.json
python3 -I -B $S/ladder_instability.py names=BorrOrtho15_phi_zero,BorrOrtho18_phi_zero controls=0 inputs=$S out=b.json
```

Repeat the Lean build in `lean/`: `lake --wfail build KeplerBorromeanCert Audit`.

| Run | `cross_isa_digest` / audit digest | Digest of the original run | Seconds, x86_64 / aarch64 |
|---|---|---|---|
| `N = 6, 12`, 14 negative controls | `f2ad0ef73fb4bdbb` | `4c18d7bec8a61870` | 1001 / 246 |
| `N = 15, 18` | `0d4df1dd6e17a9e4` | `12d8a63e1c4ab341` | 1383 / 397 |
| Lean axiom audit, 13 controls | `d4fe0526bc070137` | `d4fe0526bc070137` | 119 / 52 |

Files and labels of the instability programs were renamed for release, which changes the digest but none of the numbers. The released programs reproduced the digests in the first column in a further run on aarch64. The Lean sources are byte-identical to the ones that were built.

## Contribution categories

- **Original Discovery (candidate):** the unlinking theorem for confocal ellipses, the closeness bound, the certified instability of four orbits.
- **Formalization:** the 32 Lean theorems, including the algebra of the classical ring condition.
- **Independent Verification:** both computations on two architectures, and a second certificate of the link type.

**Compounding leverage.** The trace test certifies instability of any periodic orbit without computing an eigenvalue, and the time-shift reduction applies to every orbit in which bodies follow each other on common tracks.

## Prior art

Round circles cannot be Borromean: Freedman and Skora 1987 ([doi](https://doi.org/10.4310/jdg/1214440725)), Lindström and Zetterström 1991 ([doi](https://doi.org/10.1080/00029890.1991.12000764)). General ellipses can: Howards 2006 ([doi](https://doi.org/10.1142/S0218216506005020)), Strange, Blair and Klotz 2025 ([arXiv](https://arxiv.org/abs/2509.15104)). Linking of two Kepler orbits: Kholshevnikov and Vassiliev 1999 ([doi](https://doi.org/10.1023/A:1008384004589)). Link homotopy: Milnor 1954 ([doi](https://doi.org/10.2307/1969685)). A search of arXiv, Crossref, zbMATH Open, MathOverflow and Zenodo in December 2026 found no earlier statement for three or more confocal ellipses; its limits are described in the paper.

Companion release with the orbits: *The Mathematics of Linked Gravitational Orbits*, [10.5281/zenodo.25540154](https://doi.org/10.5281/zenodo.25540154) (concept DOI [10.5281/zenodo.25540153](https://doi.org/10.5281/zenodo.25540153)).

## Citation and license

See [`CITATION.cff`](CITATION.cff). Apache License 2.0, see [`LICENSE`](LICENSE).
