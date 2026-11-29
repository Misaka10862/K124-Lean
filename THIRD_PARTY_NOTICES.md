# Third-party dependencies and provenance

Copyright 2026 the original project author. The repository's Apache-2.0 license applies to that material. The mathematical methods and external results are credited in the manuscript and [related work](docs/RELATED-WORK.md).

| Dependency | License and distribution |
| --- | --- |
| Lean 4.33.1 | Apache-2.0. The compiler and standard library are obtained separately. [Pinned terms](https://github.com/leanprover/lean4/blob/v4.33.1/LICENSE) |
| Mathlib and Lake dependencies | Mathlib, Plausible, LeanSearchClient, ImportGraph, ProofWidgets, Aesop, Qq, and Batteries are Apache-2.0. Lean4 CLI is MIT. The lockfile pins the package revisions and each fetched package retains its own notices. [Pinned Mathlib license](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/LICENSE) |
| Alpöge–Claude Lean development | The original archive and the pinned public mirror do not state a redistribution license. Use the separately obtained upstream source for the extended replay. [Mirror's credit and license statement](https://github.com/CocoSgt/riemann-hypothesis-lean#credit-and-license) |
| Mok–Zheng Gaussian patch | Obtain the patch from the pinned public supplement. This release reserves the upstream licensing terms by linking the patch for local replay. [Pinned patch](https://gitlab.com/HermannWeyl2026/pointwise-hecke-certificates/-/raw/fabdbee9a6126411f35de7d9e881c38579be3c40/evidence/k108-k120/weaken_selmer.patch) |
| KummerCriterion and flt-regular | Apache-2.0. The exact source archives and module fingerprints are pinned in the replay recipe. [KummerCriterion](https://github.com/riccardobrasca/KummerCriterion/blob/470de714f3de5a1ec8c0f6209502c1c5272c2c43/LICENSE) · [flt-regular](https://github.com/leanprover-community/flt-regular/blob/bd81b78ba6e9f1c57215ff096e9e8f45d5d4b54b/LICENSE) |
| NumPy, SciPy, SymPy, OpenBLAS | BSD-3-Clause for these projects. Installed wheels can carry separate bundled-library notices. [NumPy](https://github.com/numpy/numpy/blob/v2.3.5/LICENSE.txt) · [SciPy](https://github.com/scipy/scipy/blob/v1.17.0/LICENSE.txt) · [SymPy](https://github.com/sympy/sympy/blob/sympy-1.14.0/LICENSE) · [OpenBLAS](https://github.com/OpenMathLib/OpenBLAS/blob/develop/LICENSE) |
| GMP and OpenMP runtime | GMP offers LGPL-3.0-or-later or GPL-2.0-or-later. The usual GCC Linux path uses libgomp under GPL-3.0 with the GCC Runtime Library Exception. [GMP licensing](https://gmplib.org/) · [GCC libgomp](https://gcc.gnu.org/onlinedocs/libgomp/) · [GCC Runtime Library Exception](https://www.gnu.org/licenses/gcc-exception-3.1.html) |

The release distributes source, mathematical data, and verification records. Libraries, toolchains, patched upstream files, compiled Lean objects, and compiled replay executables are acquired or built in the reader's environment under the relevant upstream terms.
