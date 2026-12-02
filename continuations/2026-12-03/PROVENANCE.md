# Source provenance

The project proofs use the repository's existing license. Retain the repository-level LICENSE and THIRD_PARTY_NOTICES.md together with this snapshot.

| Layer | Provenance |
| --- | --- |
| Lean and mathlib | Use the separate Lean version and mathlib revision for each layer in upstream.json. The original project modules were built against these revisions. |
| Étale sites, sheaves and number fields | The 4.36 layer adapts selected definitions and proofs from [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks) and [NYLL](https://github.com/n-yamaguchi-0729/NYLL), both Apache-2.0. The comparison modules specialize coefficient universes and expose the maps on the original K124 objects. The finite étale source fingerprints are listed separately in evidence. |
| Cyclotomic classes | Use [KummerCriterion](https://github.com/riccardobrasca/KummerCriterion), [flt-regular](https://github.com/leanprover-community/flt-regular), the pinned [historical Fermat project](https://github.com/isomorphic-ai/fermat), and the finite-place sources identified by EllipticCurves in upstream.json. Compatibility edits are keyed to source fingerprints. |
| Quillen rank filtration | Uses the pinned [Quillen K-theory library](https://github.com/kangxyz/quillen-k-theory), including its Q-construction and Theorem A, and its pinned Aglib dependency. Quillen and Aglib are obtained separately. |
| Global class field theory and spectra | Obtain the pinned upstream distribution named alpoge in upstream.json separately, under its own terms. The completed-ring recipes select blocks from the upstream files by hash and byte range. The original upstream bodies for those recipes are not distributed here. |
| Numerical witnesses | The 311 data record algebraic integers in the Gaussian-period basis. The independent checker uses Python and SymPy. The optional class-number cross-check uses PARI/GP 2.13.3. |

The source index distinguishes project modules from external imports. The recorded overlay recipes capture the stored source changes against their particular reference checkouts. The verifier receipts document the provisioned environments and do not certify arbitrary future dependency revisions.
