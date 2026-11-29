# A Lean Formalization Project for the Vanishing of K₁₂₄(ℤ): Certified Hecke Computations and Partial Formalization

Version **0.1.0** records exact Hecke computations and a partial Lean 4 formalization for degree 124. The computation specializes the two-field method to $e=62$, with inert probes at 2 and 5 over the Eisenstein field and at 3 over the Gaussian field. The formalization gives conditional deductions from these tests to cyclotomic class groups, Galois cohomology, and the degree-124 Quillen group. An unconditional end-to-end Lean theorem remains open within this project.

| Result | Verification and scope |
| --- | --- |
| Finite arithmetic | Exact signed $550\times550$ Eisenstein shifted determinants, classical Hecke tests, a modular $1240\times1240$ Gaussian matrix-pencil test, and a coprimality certificate. The original C++/Python replay recomputed the determinants. |
| Lean arithmetic and Hecke action | The standalone arithmetic builds with Lean's kernel reduction. The extended Lean development checks CRT and matrix identities, classical Fourier tables, and stored actions of the three unitary Hecke operators, with compiled finite checks where the logs record `native_decide`. |
| Conditional odd-prime conclusions | Given the pointwise estimate and three-probe spectral coverage, Lean proves vanishing of the $\omega^{-62}$ class-group component and the actual $H^2(G_{\{\ell\}},\mathbb F_\ell(63))$ for every odd prime $\ell$. |
| Remaining mathematical inputs | The pointwise Selmer estimate enters through the stated interface. The automorphic transfer and local–global comparisons needed to supply actual spectral coverage, as well as finiteness, the 2-primary calculation, and the odd-prime étale/Galois and Quillen–Lichtenbaum comparisons for the concrete Quillen group, remain to be integrated in Lean. |

See the [proof status and trust model](docs/FORMALIZATION.md) for declarations, hypotheses, and axiom logs. The [stage manuscript](核验稿.md), [earlier conditional draft](round3/条件性证明稿_中文.md), and [mathematical audits](docs/audits/) are in Chinese.

## Reproduce

Run the lightweight arithmetic checks from the repository root:

```sh
(cd lean && bash verify.sh)
```

Use Lean **4.33.1**, pinned in [lean/lean-toolchain](lean/lean-toolchain). The [reproduction guide](REPRODUCING.md) gives the independent arithmetic replay, the pinned dependencies and Lean instructions, and the matrix archive checks. [The v0.1.0 release](https://github.com/Misaka10862/K124-Lean/releases/tag/v0.1.0) contains a versioned source archive, the five large evaluation/action matrices, and SHA-256 checksums.

## Relation to prior work

The pointwise Selmer method comes from Alpöge and Claude's Step 17. Mok and Zheng report unconditional vanishing through degree 120 in a mathematical preprint with computational certificates and use the Gaussian field for their second test. Pintar's subsequent preprint through degree 200 includes degree 124 under an explicit pointwise Selmer hypothesis. Its main two-field test uses the Eisenstein field and $\mathbb Q(\sqrt{-7})$. It also discusses a possible direct single-place Eisenstein–Gaussian test in degree 124. This release contributes an independently produced implementation and exact certificates for that degree, including the inert-5 Eisenstein computation and the Gaussian compact test, together with partial Lean proofs. The methods and overlapping computations are credited in [Related work](docs/RELATED-WORK.md).

## Citation and license

Cite the versioned release using [CITATION.cff](CITATION.cff). Original project material is published under [Apache-2.0](LICENSE). See [third-party dependencies and provenance](THIRD_PARTY_NOTICES.md).
