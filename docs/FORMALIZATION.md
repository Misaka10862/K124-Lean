# Formalization status

## Verified computations and constructions

- The standalone Lean certificate checks the stored integer arithmetic and the conditional finite-group deduction. [Lean replay and axiom report](../evidence/lean-package.log)
- The extended development derives the two signed Eisenstein shifted determinants from exact arithmetic with CRT. It checks classical Gaussian modular LU certificates and the Gaussian compact determinant unit via the generalized pencil. The C++/Python replay separately recomputes the finite arithmetic. [Lean module guide](../lean/upstream/README.md) · [Arithmetic replay](../evidence/recompute-v2.log)
- The Lean development constructs the rank-three definite unitary models and finite adelic spaces in use, checks their evaluation bases and the three concrete Hecke action tables, and verifies the classical Fourier tables and associated covering results. These results establish properties of the specified matrices and spaces. The passage from the Galois-side admissible witnesses to those spectra requires the comparisons below. [Three-probe checks](../evidence/three-probe-fourier-and-selmer.log) · [Probe 3 action](../evidence/unitary-action-three-hpc.log) · [Probe 5 action](../evidence/unitary-action-five-hpc.log)
- The concrete model of the Quillen group uses the 125th based homotopy group of the classifying space of the Quillen category of finite free integer modules. The Lean development constructs pieces of the localization and étale sheaf comparison. [Quillen model](../lean/upstream/QuillenFreeZ.lean) · [Étale Tate coefficients](../evidence/etale-tate-coefficients-hpc.log)

## Conditional Lean statements

| Declaration | Mathematical inputs |
| --- | --- |
| [strictSelmerVanishing62OfProbeSpectra](../lean/upstream/ThreeProbeSelmer.lean) | The pointwise estimate `OneCharU_s`, `ProbeSpectra62` for the three probes, the two exact determinant equalities supplied by the certificate development, and the coefficient and prime conditions in the signature. |
| [cyclotomicWeightComponentEqZeroAtOddPrime62](../lean/upstream/OddCyclotomicClassVanishing62.lean) | The pointwise estimate and the appropriate instances of `ProbeSpectra62`. The arithmetic development handles the prime split and verifies the regular-prime inputs needed for the small-prime case. |
| [rationalCyclotomicH2Twist63SubsingletonOfProbeSpectra](../lean/upstream/RationalH2FromProbeSpectra62.lean) | The same spectral and Selmer inputs. It combines the class-group result with the formalized cohomological reduction to the actual rational restricted-ramification Galois group. |
| [integerK124OddPrimeNotDvdOfProbeSpectra](../lean/upstream/IntegerK124Reduction.lean) | The conditional odd-prime result, finiteness, and comparison of the mod-prime quotient with the corresponding cohomology. |
| [integerK124SubsingletonOfRationalVanishingAndPrimeExclusion](../lean/upstream/IntegerK124FinitenessReduction.lean) | Finite generation and rational vanishing, exclusion of 2-torsion, and exclusion of odd primes in the group order. |

The remaining work includes supplying the actual spectral coverage for the pointwise witnesses, including global automorphic transfer, the required pure-inner-form and local–global compatibility, and the Type II attachment and comparison. The final K-theory step needs the classical finite-generation/rational-rank and 2-primary results for the concrete Quillen model and the odd-prime comparison through étale and restricted-ramification Galois cohomology.

## Trusted computation

The standalone three-file certificate uses ordinary Lean kernel reduction. Its archived axiom report lists only the standard logical axioms where applicable. Portions of the larger certificate chain use `native_decide` to evaluate statements on finite data, including determinant residues, LU witnesses, and Hecke or Fourier table entries. These declarations depend transitively on generated native-evaluation axioms reported by `#print axioms` in Lean 4.33.1. The correctness of the compiler, runtime, and implementations used during evaluation is part of the trusted computing base for those declarations. Mathematical premises present as theorem arguments appear in the signatures. They are separate from the axioms reported by `#print axioms`. [Lean proof validation reference](https://lean-lang.org/doc/reference/latest/ValidatingProofs/)

Use the recorded statements and axiom reports to check individual trust boundaries. For example, the all-odd-prime cohomology result reuses the native finite checks from the odd-prime arithmetic chain. The C++/Python replay and matching matrix hashes provide a second computation path for the arithmetic. [All-odd-prime class-group log](../evidence/odd-cyclotomic-class-vanishing-hpc.log) · [Galois cohomology log](../evidence/h2-from-three-probes-hpc.log)
