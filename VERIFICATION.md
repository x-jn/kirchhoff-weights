# Local verification

## Reproduction

The toolchain is Lean 4.37.1. Mathlib is pinned to `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. The SHA-256 of `lake-manifest.json` is `4a48d5ef0ee1e7028b23bcea3f35a64e3058756651a6d25c37ad63fbbd91b1bd`. Use the commands in [README.md](README.md#reproduction) in a fresh checkout. The source-only check is

```sh
python3 -I scripts/verify.py --sources
```

The full local command checks the Mathlib cache, builds the proof library, audits local declarations, builds the separate specification, compares declarations and applies the results. The only intentional placeholders are the 26 proofs in [Challenge.lean](Challenge.lean). The specification contains no definition holes.

```sh
export LEAN_NUM_THREADS=1
python3 -I scripts/verify.py --run
```

The proof and verification input digest is `84bdbf289a6799c3709dc537a3b323f09293724973e0005fabd40eb7a3802683`. It is the SHA-256 of the UTF-8 lines `<sha256>  <path>` including a final LF, in path order, for all committed Lean files and `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, `comparator.json` and `scripts/verify.py`. Each file digest is lowercase hexadecimal. Paths are relative to the project root with a forward slash as separator.

## Coverage

| Scope | Files under checks or Verification | Axiom reports |
|---|---|---:|
| Undamped global theorem, classification integral and logarithmic subclass | Global, Criterion, LogSubclass | 11 |
| Denjoy–Carleman criterion, both directions with and without bounded regular damping | DenjoyCarleman, BoundedDC | 17 |
| Certified connection, passive tests, factors and rounding | Chain, Frequencies | 17 |
| Two schedules and their consequences | checks/Waits, Verification/Waits | 33 |
| Local theory, continuation and uniqueness | Local, Continuation, Uniqueness | 87 |
| Spectral representation, Stieltjes, global theory and uniform decay | Representation, Stieltjes, DampingGlobal, DampingUniform, Positive | 27 |
| Power, logarithmic and endpoint tests | DampingPowers, DampingLogWeights | 82 |
| Complex spectral applications | Complex | 2 |
| Finite stages and arbitrary waiting families | Trials, Waiting | 21 |
| Blow-up and integral equivalences | Blowup, Threshold | 13 |
| Relatively dense eigenfrequencies | Eigenfrequencies | 3 |
| Sharp powers and constant friction | SharpPowers, SharpFriction | 64 |
| Energy floors on every closed edge | EdgeFloor | 8 |
| Fixed waits and uniform choice of the starting scale | FamilyWaiting | 25 |
| Relatively dense spectra including continuous spectra | Operators | 26 |
| Euclidean and Riemannian applications | Domains, Manifolds | 68 |
| Independent application of each principal statement | Registration | 26 |
| A staircase weight beyond the quadratic phase test | SparseJumps | 7 |
| Cubic velocity condition and both alternatives for the iterated logarithm | BoundaryWeights | 5 |
| **Total** | **35 files** | **542** |

The individual applications are in [checks](checks) and [Verification](Verification). Some test intermediate implications. The [principal applications](checks/Registration.lean) instantiate each compared result directly. [RESULTS.md](RESULTS.md) gives links to the corresponding proofs.

The [module audit](scripts/Audit.lean) imports the private parts of every local proof module in a fresh environment and checks dependencies of types and values, including opaque values. This also covers generated declarations. The [comparison program](scripts/Compare.lean) uses separate environments and Lake's declaration comparison routines. These checks do not perform an independent kernel replay or an official Palomar verification.

## Recorded local run

The separate build tree used the pinned dependencies and previously built, unchanged Kirchhoff modules. The three extension libraries started without compiled objects. The final pass used the same proof sources as this distribution. All axiom reports were subsets of `propext`, `Classical.choice` and `Quot.sound`.

```text
Specification: 26 theorems, 64 definitions, 26 Mathlib imports, 965 lines, 56438 bytes.
Module layout: 2958 Lean files.
Sources: 2919/2919 library files reachable, 2955 local files inspected, 35 tests, 542 requested axiom reports.
Kirchhoff: 759 modules, 28693 declarations, 21100 theorems.
Weights: 667 modules, 9635 declarations, 7027 theorems.
Damping: 733 modules, 7703 declarations, 5819 theorems.
Unified: 760 modules, 10308 declarations, 5186 theorems.
Solution: 1 modules, 0 declarations, 0 theorems.
Dependency closure: 126720 constants. Axioms: [Quot.sound, Classical.choice, propext].
Audited 56339 local declarations.
Compared 26 theorem types and 64 definitions over 43381 constants.
Verified 35 tests and 542 axiom reports.
```

## Paper

The [paper build](scripts/build-paper.py) uses pdfLaTeX through latexmk with shell escape disabled. It compiles the TeX inputs and independently compiles the extracted ZIP, comparing the PDFs byte for byte. It checks for unresolved references, missing characters and overfull boxes. Digests for the [PDF](paper/main.pdf) and [archive](paper/source.zip) are in [SHA256SUMS](paper/SHA256SUMS). TeX, fonts and compression library versions can affect these digests on a different system.
