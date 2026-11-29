# Lean 4 certificate for the degree-124 calculation

The files build with Lean 4.33.1 and its standard library. Run the following in
the directory containing this README.

```sh
bash verify.sh
```

To check that the Lean inputs match a copy of the original round-three data,
regenerate the source into a separate file and compare it.

```sh
mkdir -p build
python3 generate_data.py /path/to/k124_round3 build/CertificateData.lean
cmp CertificateData.lean build/CertificateData.lean
```

`K124.noLargeCommonPrime` excludes every large common prime from the two
recorded Eisenstein products and any of the six recorded Gaussian residues.
`K124.gaussianDeterminantNotDvd` transfers each residue check to a signed
determinant under its stated congruence. `K124.orderOneOfSelmerComparison`
derives order one from the three stated divisibility implications and the
comparison from prime divisors of the group order to nonzero strict Selmer
groups.

The numerical equalities use kernel reduction. The recorded determinants
come from the separate matrix computation, and the comparison and detection
statements enter the Lean result as explicit hypotheses. See the accompanying
Chinese proof audit for the mathematical meaning of those hypotheses.
