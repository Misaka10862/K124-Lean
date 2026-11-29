# Related work

Literature and public code checked on 30 November 2026.

| Work | Relevance to degree 124 |
| --- | --- |
| Levent Alpöge, *Remark* (20 November 2026), Step 17 and note 6 | Source of the pointwise Selmer method. The accompanying Lean development is an upstream dependency. [Author's remark](https://alpo.ge/remark.pdf) |
| Leo Pintar, *Vanishing of K₄ₖ(ℤ) through degree 104 from Alpöge's Step 17* | Earlier two-field, certificate-based reduction, using a joint-representation argument with an explicit Selmer input. [Preprint record](https://hexagonmath.org/2611.00829) |
| Chung Pang Mok and Huimin Zheng, *Vanishing of K₄ₘ(ℤ) through degree 120* | Theorem 1 states unconditional vanishing for degrees through 120. Its paper proof draws on the Lean Step 17 development, including an extension for the Gaussian field, and uses separate exact computational certificates. The degree-124 computation here follows its single-place products and Eisenstein–Gaussian probes. [Preprint and certificates](https://hexagonmath.org/2611.00998v1) |
| Leo Pintar, *Two-field Hecke tests for vanishing of K₄ₖ(ℤ) through degree 200*, v1 | Theorem 1 includes degree 124 under the stated version of the pointwise `OneCharU_s` hypothesis for the two fields and range in that theorem. Its main calculation uses $\mathbb Q(\sqrt{-3})$ and $\mathbb Q(\sqrt{-7})$. Section 7 also identifies a direct single-place route for degree 124, including the rank-550 inert-5 determinant and Gaussian classical tests. [Preprint](https://hexagonmath.org/2611.01064v1) · [Computational release](https://github.com/leopintar05/hecke-k-theory-200/releases/tag/v1.0) |

This artifact implements the single-place products at the Eisenstein probes 2 and 5 and closes its residual candidate set at the Gaussian probe 3, including the rank-1,240 compact calculation. Its generators, stored matrices, modular and exact certificates, and partial Lean proof chain provide independent computational evidence for this route. The Eisenstein component and classical tests overlap with prior methods and computations. The preprints above provide mathematical arguments and arithmetic certificates. The public artifacts consulted yielded upstream Lean results for Step 17, and no end-to-end Lean proof for degree 124 was located in that search. The release makes no priority claim.
