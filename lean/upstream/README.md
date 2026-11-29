# Lean verification of the number fields, Selmer reduction, and trace tests

`GaussianField.lean` constructs \(\mathbb Q(i)\) as the fourth cyclotomic
field and proves the discriminant, signature, and class number.
`GaussianGD.lean` proves the retained `GD` conditions in weight 62
from the inertia action at 2. `ProbePrimes.lean` verifies that all
three probes are unramified with residue degree two. `ProbeIdealNorm.lean`
computes the corresponding norms, and `FrobeniusProbeTrace.lean` applies
them to the pointwise target and the squared-Frobenius comparison.

`SelmerAtProbe.lean` and `NoSmallTrace.lean` show that a nonzero
Selmer length yields a witness with trace difference of norm less than
one at the chosen probe, given the upstream pointwise estimate
`OneCharU_s`. `PadicCoefficient.lean` verifies the length of the
residue module of the base coefficient ring. `StrictSelmerAtProbe.lean`
uses the upstream `vlen_one` and `len_eq_zero_iff` to apply that
consequence to continuous strict Selmer cocycles. The estimate
`OneCharU_s` remains a parameter of these deductions. `GaussianStrictProbe.lean`
gives the resulting witness at the actual weight-62 Gaussian probe.

`AdmissibleClassicalTrace.lean` extracts the rank-two witness,
newform attachment, and level condition from `Adm2A` and proves the
squared trace formula under the Frobenius comparison. `TypeIIInertProbe.lean`
establishes unramifiedness at the probes from the actual `LevelAway`
predicate, including at 2 when the level bound is 6.
`TypeIIGeometricNormalization.lean` checks the inverse-trace formula
and the geometric-to-arithmetic normalization for the Type II trace.
`RankThreeProbeLocal.lean` checks unramifiedness at primes away from
the coefficient characteristic in level two, the twisted weight
list, and geometric trace normalization given the upstream `FrobEig`.
`FrobeniusCyclotomicUntwistCore.lean` removes the negative cyclotomic twist
from rank-two `FrobEig` at a specified prime away from the coefficient
characteristic. It verifies unramifiedness and the polynomial using the
arithmetic Frobenius value of the cyclotomic character.
`RankTwoAlternating.lean` constructs the rank-two alternating unit
whose similitude is the determinant. `RankThreeInverseTrace.lean`
checks that scaled reciprocal roots determine the arithmetic
Frobenius trace in rank three.
`SpectralAlgebra.lean`
and `TraceCongruence.lean` prove the exact and small-norm shift formulas
for the three branches. `ProbeDeterminant.lean` proves the implication
from residual kernels to divisibility of integral determinants.
`EigenvalueDeterminant.lean` also proves the implication directly
from a small eigenvalue over a nonarchimedean normed extension. It also
handles the generalized eigenvalue of the Gaussian pair `(uE-B, E)`.
`MatrixLUCertificate.lean` proves the modular unit test from a triangular
factorization with unit pivots. `ModularDeterminantUnit.lean` transports
a modular unit determinant to every prime dividing the composite modulus.
The four `Gaussian*HeckeCertificate.lean` files use the saved unshifted
Hecke matrices and the exact four shifts. They verify modular
invertibility and apply it to every prime dividing the candidate. The
factorization and pivot data checks use `native_decide` and trust Lean's
native evaluation. The six `EisensteinProbe*` files form the shifted squares over the
integers and verify their determinant magnitudes via rational triangular
factorizations. Their data evaluations use `native_decide`.
`EisensteinClassicalDeterminants.lean` connects these exact values to the
constants used by `obstructionGcd`. `ShiftedHeckeEigenvectors.lean`
relates the small trace tests to eigenvalues of the shifted matrices.
`EisensteinClassicalTraceObstruction.lean` gives the resulting divisibility
criterion for the classical Eisenstein branches, and
`GaussianClassicalTraceExclusion.lean` uses the checked Gaussian
determinants to exclude small traces from the stated spectra.
`EisensteinRecoveredObstruction.lean` derives the unitary divisibility
criterion from the recovery identity and nonsingularity of the
evaluation matrix.
`GaussianSelmerComparison.lean` assembles the actual strict Selmer
vanishing theorem at the Gaussian probe. Its inputs include the pointwise
estimate, the Gaussian trace comparison, and indivisibility of the
unitary pencil determinant. The comparisons with eigenvectors of the
concrete Hecke matrices and the remaining determinant computations are
required to exclude every candidate. `DeterminantCRT.lean` provides
signed CRT reconstruction once the determinant residues are checked. Its
bound uses the absolute column sums of the concrete matrices.
`VerifiedRowDeterminant.lean` implements exact row reduction, checks
upper triangularity, and proves that successful runs give the determinant.
The first four reconstruction primes have been checked by this algorithm
for each actual Eisenstein unitary matrix.
`VerifiedRowDeterminantFast.lean` also verifies a reduction using a shared
inverse pivot and skipping updates on a checked zero prefix.

The build uses Lean 4.33.1, Mathlib at
`0df444a360eaa60ab8c11dca51a86af692955474`, and the patched modules from
Alpöge's source at `7cbf7a0c32fca1badf05931879a37c3f8a2b03b4`.
[Pinned upstream source](https://github.com/CocoSgt/riemann-hypothesis-lean/tree/7cbf7a0c32fca1badf05931879a37c3f8a2b03b4) · [Pinned Gaussian patch](https://gitlab.com/HermannWeyl2026/pointwise-hecke-certificates/-/raw/fabdbee9a6126411f35de7d9e881c38579be3c40/evidence/k108-k120/weaken_selmer.patch)

With the compiled upstream and Mathlib modules available on `LEAN_PATH`,
run `bash ../verify.sh` to build the arithmetic modules in `../build`. For
`StrictSelmerAtProbe`, compile the pinned upstream
`SmallClassNumbers/LenEqZeroIff.lean` as `LenEqZeroIff.olean` in this
directory. Then compile the following files in order.

```bash
export LEAN_PATH="$PWD:$PWD/../build:$LEAN_PATH"
for name in GaussianField GaussianGD ProbePrimes PadicCoefficient \
  SpectralAlgebra ProbeDeterminant EigenvalueDeterminant TraceCongruence \
  AdmissibleClassicalTrace SelmerAtProbe NoSmallTrace StrictSelmerAtProbe \
  ProbeIdealNorm FrobeniusProbeTrace GaussianStrictProbe \
  MatrixLUCertificate ModularDeterminantUnit \
  GaussianC4HeckeCertificate GaussianC8HeckeCertificate \
  GaussianJplusHeckeCertificate GaussianJminusHeckeCertificate \
  DeterminantAbsLU EisensteinProbe2TypeII EisensteinProbe2AdjointPlus \
  EisensteinProbe2AdjointMinus EisensteinProbe5TypeII \
  EisensteinProbe5AdjointPlus EisensteinProbe5AdjointMinus \
  EisensteinClassicalDeterminants TypeIIInertProbe ShiftedHeckeEigenvectors \
  TypeIIGeometricNormalization GaussianClassicalTraceExclusion RankThreeProbeLocal \
  GaussianSelmerComparison DeterminantCRT VerifiedRowDeterminant \
  RankTwoScaledRoots FrobeniusCyclotomicUntwistCore RankTwoAlternating \
  RankThreeInverseTrace VerifiedRowDeterminantFast EisensteinRecoveredObstruction \
  EisensteinClassicalTraceObstruction
do
  lean -DwarningAsError=true -o "$name.olean" "$name.lean" || exit 1
done
```

The four classical certificates can also be regenerated from the saved
matrices with `python3 generate_lu_certificate.py C4 --hecke` and the same
command for `C8`, `Jplus`, and `Jminus`. Regenerate the six Eisenstein
files with `python3 generate_eisenstein_certificates.py --source
../../round3/classical_e3_recomputed.json --output .`.

The shifted 1240-order Gaussian unitary matrix has also been verified from
the reconstructed evaluation and action matrices. After the earlier modules
are available, run `bash gaussian-pair/verify.sh REPLAY_ROOT BUILD_DIRECTORY`
with the directory produced by the original arithmetic replay as
`REPLAY_ROOT`. The script checks the input hashes, reproduces the LU
certificate with GMP, generates the Lean source, and checks all 31 row
groups before compiling `GaussianPairCertificate.lean`. The row and pivot
checks use `native_decide`. The large generated input literals can be
regenerated from the replay files.

To regenerate the two Eisenstein unitary arithmetic modules and
their first-prime tests, use
`python3 generate_eisenstein_unitary_arithmetic.py --source ../../round3/e62 --output BUILD_DIRECTORY`.
With the earlier modules and the generated directory on `LEAN_PATH`,
compile `EisensteinUnitaryCRT2` and `EisensteinUnitaryCRT5`, then
`EisensteinUnitaryPilot2` and `EisensteinUnitaryPilot5`. The
`determinantFromCheckedResidues` theorems state the exact all-residue
requirement for CRT. The first-prime pilot theorems give the actual first
residues. For the verified four-prime checks also compile
`EisensteinUnitaryBatchPilot2` and `EisensteinUnitaryBatchPilot5`, or
compile `EisensteinUnitaryFastCRT2` and `EisensteinUnitaryFastCRT5`
followed by their `EisensteinUnitaryFastPilot2` and
`EisensteinUnitaryFastPilot5` checks.

`generate_eisenstein_residue_batches.py` emits the remaining residue
checks and their aggregation modules. Generate them in the same build
directory with the verified arithmetic modules on `LEAN_PATH`. The
following commands use one Lean worker per batch. Set the parallel
worker count for the available machine.

```bash
python3 generate_eisenstein_residue_batches.py --source ../../round3/e62 \
  --output BUILD_DIRECTORY --batch-size 16 --fast
cd BUILD_DIRECTORY
export LEAN_PATH="$PWD:$LEAN_PATH"
export LEAN_NUM_THREADS=1
xargs -P 16 -n 1 bash -c 'lean -DwarningAsError=true -o "$1.olean" "$1.lean"' _ \
  < EisensteinUnitaryFastBatches.txt
lean -DwarningAsError=true -o EisensteinUnitaryFastCRT2Exact.olean EisensteinUnitaryFastCRT2Exact.lean
lean -DwarningAsError=true -o EisensteinUnitaryFastCRT5Exact.olean EisensteinUnitaryFastCRT5Exact.lean
```

The mixed replay uses the checked early batches and then reduces the
integer matrix over a composite modulus for each group of reconstruction
primes. It checks that the reduced matrix is triangular and transports the
result to every prime in that group. Running the original fast batches
or the mixed replay gives the same exact determinant statement for each
matrix. The completed HPC replay checked all 5,957 residues at \(q=2\)
and all 13,806 at \(q=5\). Both `EisensteinUnitaryGroupedCRT2Exact` and
`EisensteinUnitaryGroupedCRT5Exact` compiled with the standard axioms and
the recorded `native_decide` computations.

Generate the mixed replay from this directory using
`python3 generate_eisenstein_grouped_replay.py --source ../../round3/e62 --output BUILD_DIRECTORY --prime 2`.
Use the generated directory on `LEAN_PATH`, together with the preceding
compiled arithmetic modules. Copy the following five files into the
generated directory as needed and compile these modules in order.

```text
VerifiedGroupedRowDeterminant.lean
GroupedDeterminantResidues.lean
GroupedDeterminantFallback.lean
EisensteinGroupedPilot2.lean
EisensteinUnitaryGroupedCRT2.lean
```

The last file is produced by the generator. The pilot and existing
fast-batch objects can be reused when generated from the same source.
From the build directory, compile the modules in
`EisensteinUnitaryGroupedCRT2Batches.txt`, then compile the exact module.
The matching procedure for \(q=5\) uses `--prime 5` and the corresponding
module names. The source hashes and axiom audit for the completed replay
are recorded in `evidence/grouped-eisenstein-replay.*`.

To regenerate the three evaluation and action matrices and the
associated recovery checks, run
`python3 generate_eisenstein_recovery.py --source REPLAY_ROOT/e62 --output BUILD_DIRECTORY`.
It checks the three reconstructed file hashes before exposing the
entries to Lean. In the same build directory, compile
`EisensteinRecoveryEvaluationText`, `EisensteinRecoveryAction2Text`,
`EisensteinRecoveryAction5Text`, and `EisensteinRecoveryData` in that order.
Then compile `EisensteinRecoveryRank`, all modules listed in
`EisensteinRecoveryRows.txt`, and the two assembly modules
`EisensteinRecoveryExact2` and `EisensteinRecoveryExact5`. The rank and
row groups use native evaluation. The results are prerequisites of the
unitary divisibility criterion. Both assembly theorems, all 22 row
groups and the rank check passed on the HPC instance. Compile
`EisensteinUnitaryTraceObstruction.lean` with `EisensteinRecoveryData`
and the earlier `EisensteinRecoveredObstruction` available. It uses the
actual matrices and takes the recovery identities, nonsingularity, and
the exact shifted determinants as hypotheses. It proves divisibility
of the unscaled obstruction factors. Then compile
`EisensteinCertifiedUnitary.lean` to discharge the first two
hypotheses with the verified recovery and rank theorems.

For the Fourier comparison, compile `FourierMatrix` and
`SpectralScalarTransport`. From this directory, generate the five
coefficient tables with
`python3 generate_fourier_certificates.py --round3 ../../round3 --output BUILD_DIRECTORY`.
Compile `Eisenstein125Fourier`, `Eisenstein63Fourier`,
`GaussianC4Fourier`, `GaussianC8Fourier`,
and `GaussianJplusFourier`. These use the earlier classical
matrix certificates. They check seven Hecke operators and five
triangular evaluation matrices. `ClassicalNewformEigenvector` uses the
upstream Newform definition and the finite span statement for a newform.
`NewformActualFrobenius` imports `NewformAttachmentAtProbe` and the
replayed `CorGKOf`. It verifies the Frobenius polynomial at a specified
good rational place using Chebotarev and the audited rank-two result.
Compile `RankTwoHeckePolynomial` and `NewformHeckeAtProbeTrace` to extract
the trace and determinant. `RationalProbeAtValuation` chooses rational
Frobenius over the given valuation. `ClassicalProbeCharacters` checks
the parity and the character values needed by the matrix tests. The
conductor and finite Fourier span provide the inputs for these tests.
Compile `TypeIIActualFrobenius` after `AdmissibleClassicalTrace`,
`TypeIIGeometricNormalization`, `FrobeniusProbeTrace`,
`NewformHeckeAtProbeTrace` and `RationalProbeAtValuation` to obtain the
squared trace for the actual Type II witness. `EisensteinTypeIIProbe62`
uses the compiled `Eisenstein125Fourier` and `EisensteinProbeObstructions`
to construct the concrete eigenvectors at both probes. Its remaining
inputs are the level-three conductor bound and the Fourier span.
`FourierCoefficientSpan` proves the span from initial-coefficient
injectivity and the coefficients of actual basis forms.
Compile `QExpansionPeriodOrder`, `LevelThreeCuspNorm`, and
`LevelThreeCuspBound`. The first two can be built independently;
`LevelThreeCuspNorm` uses the upstream `HasChar` definition. The bound
uses the four translates and Mathlib's level-one order bound to prove
that the first 40 or 20 positive-index coefficients determine an actual
level-three cusp form of weight 125 or 63 with a fixed character.
Compile `LevelThreeFourierSpan` after the bound, `ClassicalProbeCharacters`,
`FourierCoefficientSpan`, and the two generated Eisenstein tables. It
derives each level-three newform span from `RealizesLevelThreeFourierTable`.
That hypothesis asks for cusp forms whose coefficients realize the
stored columns. See `evidence/level-three-fourier-bound.log` at the archive root.
`LevelThreeGenerators` and `EtaParabolicTransformation` can each be
compiled directly against Mathlib. They prove the three generators for
Gamma0(3) and the two Dedekind eta transformation formulas needed to
construct the eta quotients.
Next compile `LevelThreeEtaTransform`, then `LevelThreeEtaModularity`
and `LevelThreeEtaExpansion`. Compile `LevelThreeEtaAtZero` after the
expansion module, then `LevelThreeCuspConstruction` with the modularity
and cusp-zero modules available. These verify the two weight-three eta
quotients as modular forms on Gamma1(3) with odd character and their
product as a weight-six cusp form. The exact finite change of basis is
replayable with `python3 verify_level_three_eta_basis_change.py` from
`round3` and is also checked by the Lean modules below.
Compile `LevelThreeEtaLeadingCoefficients` and `LevelThreeEtaCuspMonomials`
after `LevelThreeCuspConstruction` and `LevelThreeCuspNorm`. Compile
`LevelThreeEtaBasis63` after the monomials and `LevelThreeFourierSpan`.
The theorem `levelThreeEtaFormsSpanWeight63` proves that the twenty
eta monomials span the actual weight-63 cusp space with odd character.
`EtaEulerProductCoefficients` can be compiled after `LevelThreeEtaExpansion`.
It identifies each Taylor coefficient of the Euler product with the
corresponding coefficient in the finite product.
Compile `EtaQuotientCoefficientIdentities` after the Euler and leading
coefficient modules to obtain the formal product relations for the eta
quotients. Compile `LevelThreeEisensteinWeightTwo`, followed by
`LevelThreeEisensteinCoefficients`, to construct the weight-two factor
and prove its integral Fourier series. Compile `LevelThreeEtaBasis125`
after the Eisenstein coefficients and `LevelThreeEtaCuspMonomials` and
`LevelThreeFourierSpan`. It proves that the resulting forty forms span
the actual weight-125 cusp space with odd character.
Compile `TruncatedSeriesCertificates`, then `EtaSeriesFiniteCertificates`
with `EtaQuotientCoefficientIdentities` available. Compile
`LevelThreeEtaTableArithmetic` with both eta bases available. This module
checks the numerical change to the original basis in Lean. Its finite
checks use native evaluation. `LevelThreeEtaVerifiedSpan` eliminates the
table-realization hypotheses for level three. With the existing
`EisensteinTypeIIProbe62` available, compile
`EisensteinTypeIIVerifiedFourier62` to use the verified span at both
Type II probes, leaving their conductor bound as an explicit premise.
Compile `EisensteinTypeIITameInertia`, `EisensteinTypeIIDeterminantLocal`,
`FiniteCyclotomicCharacterInertia`, and `NewformDeterminantNontrivial`
before `EisensteinTypeIIThreeInertia`. `NewformDeterminantNontrivial` uses
`TypeIIActualFrobenius` and Mathlib's theorem on primes in arithmetic
progressions. The assembly proves that exactly one of the two actual
Type II inertia characters at three is nontrivial. Compile
`TypeIILevelFromLevelThreeAttachment` after `NewformDeterminantNontrivial`.
It proves that an alternative level-three attachment of the same
representation forces the original newform to have level three. See
`evidence/eisenstein-type-ii-inertia.log` at the archive root.
`TypeIIQuadraticTwistAtProbe` proves the Frobenius comparison after an
unramified quadratic twist, given a newform attached to the twist.

Compile `FrobeniusProbeExists` and `EisensteinStrictProbe` after the
earlier Selmer sources. Compile `EisensteinProbeObstructions` after
`EisensteinCertifiedUnitary` and `EisensteinClassicalTraceObstruction`.
Once the generated `GaussianPairCertificate` is on `LEAN_PATH`,
compile `GaussianCertifiedProbe`, `ThreeProbeSelmer`,
and `KTheoryOrder62` in that order. The last two keep the complete
mathematical and numerical inputs visible in their type signatures.

`FiniteQuotientCocycles`, `FractionQuotientTorsion`, and
`SelmerTorsionLift` can be compiled independently against Mathlib.
They verify parts of the passage from the residual class group
comparison to a nonzero strict Selmer class.
Compile `ProcyclicCoboundary`, `PadicResidueTorsion`,
and `ResidualLocalCoboundary` after these independent modules.
With `LenEqZeroIff` and the upstream cyclotomic inertia theorem available,
compile `SelmerCoefficientTransport`, `StrictResidualSelmer`,
and `ResidualCharacterAtCoefficientPrime`. They verify the residual
coefficient embedding and a lifting criterion for the actual Selmer
predicate.

Compile `RationalCyclotomicResidue`, `ResidualAtTwoArithmetic62`,
`CoboundaryFromCentralElement`, and `FrobeniusCentralModuloInertia`,
then `ResidualAtTwo62` and `ResidualSelmerFromCyclotomicKernel`.
The local argument at two uses the nontrivial value of the residual
character on arithmetic Frobenius in weight 62.

Compile `BaseSelmerCoboundaryAtTwo` after `ResidualAtTwo62`, then
`ResidualSelmerAbove83`. The first proves the local coboundary condition
at two with the divisible p-adic quotient for every odd coefficient prime.
The second lifts a nontrivial unramified residual cocycle to the actual
strict Selmer predicate for primes above 83. The audit is in
`evidence/selmer-local-at-two.log` at the archive root.

Compile `CyclotomicKernelFixedField` and `CyclotomicPrincipalPrime`,
then `HilbertRestrictionLocal` and `SelmerFromCyclotomicClassCharacter`.
They connect the actual ideal class group to the strict Selmer predicate
by the Hilbert class field Artin isomorphism. The class character and its
equivariance remain explicit inputs. `CyclotomicFrobeniusConjugation`
and `RationalRestrictionContinuous` verify the transport of Frobenius
and continuity in the Krull topology. Compile `SelmerFromPrimeClassAction`
after those modules and the upstream `DenseFrobOutside` theorem. It
reduces equivariance to the ordinary cyclotomic action on prime ideal
classes.

`EquivariantClassDual` is independent of the number-field modules.
Compile it and `SelmerFromClassEigenvector` to apply the result to the
mod-prime ideal class group. The latter takes the verified action formula
on prime ideal classes and applies for coefficient primes above 83. Its
replay, including `ResidualSelmerFromCyclotomicKernel`,
`SelmerFromCyclotomicClassCharacter`, and `SelmerFromPrimeClassAction`,
is recorded in `evidence/selmer-class-above83.log`.
The archived sources for the earlier large-prime-only logs are in
`evidence/earlier-selmer-sources/`. Stage each earlier source under
its original module name when reproducing the corresponding log.
After the replay of `CorGKOf`,
`ThreeProbeCyclotomicClassVanishing` uses the closed pointwise theorem
and eliminates the nonzero class eigenvector under the stated
determinant and spectral inputs.

Compile `ClassGroupIdealTransport`, `ClassGroupRingAction`,
`ClassGroupResidueAction`, and `CyclotomicClassGroupAction` in that
order to construct the natural cyclotomic action and verify its
formula on prime ideal classes.

`RankThreeAttachment` uses `RankThreeProbeLocal` and the replayed
upstream `KeepLevel` module. It supplies the cuspidal representation and
identifies the Frobenius eigenvalues when the local Satake data is given.
`RankThreeSatakeAtProbe` supplies those data at finite places away from the
coefficient prime, including above two. `RankThreeCuspidalPacketData`
uses the replayed `CorGKOf` inputs to obtain the infinitesimal character
and sphericity of the same cuspidal representation at all finite places.
`SphericalOfSeparatedUnramifiedFactors` gives a separate local criterion
from the full local Langlands relation, unramified Weil characters, and
separation by the norm character. See `evidence/rank-three-local-spherical.log`.
`RankThreeRamifiedLatticeBasis` checks the Hensel lifts and the explicit
integral bases at 2 and 3. See `evidence/unitary-ramified-basis-hpc.log`.
Compile `RankThreeRamifiedFullLatticeIwasawa` next for the standard
unitary group given such a basis. Its full-lattice decomposition has
only the three standard axioms. See `evidence/ramified-unitary-iwasawa-hpc.log`.
`RankThreeRamifiedPrincipalSeries` takes the full-lattice Iwasawa
decomposition and constructs a smooth vector fixed by the full lattice,
with value one at the identity. Its two audits have the same three
axioms. See `evidence/ramified-principal-series-hpc.log`.
`UnramifiedCharactersClassNumberOne` factors continuous unramified
characters through Hilbert class field Artin reciprocity and proves
triviality in class number one. For the cohomological reduction,
`ClassDualWeightProjection` uses `EquivariantClassDual` to deduce
vanishing of the dual eigenspace from vanishing of the given eigenspace.
`CyclotomicClassFunctional` factors residual characters through the
actual mod-prime class group and derives equivariance from the prime
class identities. Compile it with `FiniteGroupCanonicalComparison62`
and `RationalRestrictionContinuous` on the import path. See
`evidence/cyclotomic-class-functional-hpc.log`.
`ResidualCocycleCoboundary62` uses this factorization, the dual
projection, and the local conditions to obtain a global coboundary
from class-weight vanishing. Its imports include
`CyclotomicFrobeniusConjugation` and `ResidualLocalCoboundary`.
See `evidence/residual-cocycle-coboundary-hpc.log`.
`ContinuousShaOneCriterion` proves triviality of the actual degree-one
continuous cohomology localization kernel once locally trivial cocycles
are global coboundaries. See `evidence/continuous-sha-one-criterion-hpc.log`.
`CyclotomicShaOne62` combines the two proofs on a continuous quotient
with the specified local coverage and unramified-away hypotheses.
See `evidence/cyclotomic-sha-one-hpc.log`.
`OnePrimePoitouTate` obtains degree-two vanishing for the dual
representation from the degree-one kernel and local action coverage
at the unique finite prime.
See `evidence/one-prime-poitou-tate-hpc.log`.
`AbsoluteRestrictionToGs` checks surjectivity of restriction to the
actual unramified-outside quotient and triviality on inertia away from
the prescribed set. See `evidence/absolute-restriction-to-gs-hpc.log`.
`RankOneCyclotomicTwists` verifies that the Cartier dual of a rank-one
weight-`n` representation has weight `1 - n` when the roots of unity
carry the cyclotomic action. See `evidence/rank-one-cyclotomic-twists-hpc.log`.
`GsCyclotomicTwists62` defines the residual character using the actual
restricted Galois group acting on roots of unity. It compares this
character to the absolute rational character and applies the Cartier
dual calculation and the one-prime Poitou–Tate result. The theorem
takes the degree-one kernel and local quotient surjectivity as inputs.
See `evidence/gs-cyclotomic-twists-hpc.log`.
`RationalCyclotomicCohomologyTwo63` uses the actual comparison between
a decomposition group and the local absolute Galois group to verify
surjectivity onto the residual cyclotomic quotient at the coefficient
prime. It concludes that the rational weight-63 degree-two cohomology
vanishes whenever the weight-`-62` cyclotomic class component vanishes.
See `evidence/rational-cyclotomic-h2-hpc.log`.
`RationalH2FromProbeSpectra62` combines this result with
`OddCyclotomicClassVanishing62`. Its conclusion holds for all odd primes
under the actual three-probe spectral coverage hypothesis. Its audit
records the same compiled arithmetic decisions as the odd class-group
theorem. See `evidence/h2-from-three-probes-hpc.log`.
`SimplicialRealizationFunctorial` constructs the continuous map on classifying
spaces induced by a functor and verifies its group homomorphism on positive
based homotopy groups. See `evidence/realization-witt-and-norm-kernel-hpc.log`.
`QuillenFreeOver` checks the ring-parametrized category of roofs and graph
composition. `QuillenAwayDenominators` clears all coordinates of a pair of
finite free vectors by one power of the inverted element. See
`evidence/quillen-denominators-stalk-and-borel-hpc.log`.


`SimplicialRealization` constructs the real geometric realization of a
simplicial set and verifies its final topology and attaching relations.
`QuillenFreeZ` uses the classifying space of the Quillen category of finite
free integer modules to define `IntegerK124` as its degree-125 homotopy
group in additive notation. `QuillenZSplitRoofs` identifies the graph
presentation of the morphisms with split roofs and proves that every
finite projective integer module is represented by a coordinate object.
See `evidence/adelic-unitary-class-set-hpc.log` for the replay and
[Quillen, Higher algebraic K-theory I](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/Quillen-Higher-I.pdf)
for the definition.
`IntegerK124Reduction` applies the concrete degree-two cohomology result
to exclude an odd prime in the order of `IntegerK124` given spectral
coverage, finiteness and the actual mod-prime comparison isomorphism.
Its odd-prime result has the exact arithmetic dependencies of
`RationalH2FromProbeSpectra62`. A second theorem combines odd-prime
exclusion and two-primary exclusion to prove that the finite group is
trivial. Compile this module with the Quillen construction and the
verified cohomology modules on the Lean path.
`IntegerK124FinitenessReduction` derives finiteness from finite generation
and vanishing upon rationalization. It also proves that the absence of a
nonzero element annihilated by two excludes two from the group's order.
Both steps feed into the existing prime-exclusion theorem. The three
audits use the standard axioms. See `evidence/integer-k-theory-reduction-hpc.log`.
`EtaleKummerPolynomial` proves the finite free and étale properties of
the affine root algebra, surjectivity on points, and the root relation
in the unit group. Compile it before `EtaleKummerCover`, which pulls the
cover back to a scheme and verifies the covering sieve on its small étale
site. `EtaleCyclotomicTwist` builds the mod-prime Tate coefficient
sheaf from units, pointwise tensor powers over `ZMod`, and sheafification.
It defines the actual degree-two group `integerEtaleH2Twist63` in
Mathlib's sheaf cohomology. See `evidence/etale-tate-coefficients-hpc.log`.
The Quillen–Lichtenbaum and étale–Galois comparison maps remain open in Lean.
Compile `RankThreeDeterminant62` after the class-number-one theorem
and `RankThreeCuspidalPacketData` to obtain determinant one for the
actual admissible Galois representation. `RankThreeProbeConjugation62`
checks conjugation fixes all three inert probe places and the two
ramified places. Both audits are in
`evidence/unitary-rank-three-determinant-and-places-hpc.log`.
`RankThreeRamifiedCompletionIwasawa` then instantiates the integral
basis and full-lattice decomposition on the actual dyadic Gaussian
and triadic Eisenstein completions. The six audits are in
`evidence/rank-three-actual-completions-hpc.log`.
`RankThreeSatakeDeterminant62` uses `RankThreeDeterminant62`
and the Frobenius attachment to check that the three normalized
Satake roots have product one away from the coefficient prime.
See `evidence/rank-three-satake-determinant-hpc.log`.
`RankThreeReciprocalSatake62` then uses conjugate self-duality
and `RankThreeInverseTrace` to obtain the reciprocal Satake triple and
the arithmetic Frobenius trace at a conjugation-fixed place.
See `evidence/rank-three-reciprocal-satake-hpc.log`.
`UnitaryOrbitCounts` computes the four finite orbit counts for the two
auxiliary fields. `HeckeAntisymmetry` and `UnitaryInvariantLift` verify
the negative eigenvector construction and the lift on the contraction
quotient. `FiniteAbelianPrimeQuotient` derives nonvanishing of the
mod-prime quotient from divisibility of the group order. Compile
`FiniteGroupCyclotomicComparison62` after that module and
`ThreeProbeCyclotomicClassVanishing` to verify the consequence of the
explicit Quillen–Lichtenbaum and Kummer isomorphism premise.
`FiniteGroupCanonicalComparison62` discharges the prime-class action
premise by using `CyclotomicClassGroupAction`.

For the small-prime reduction, compile `WeightAboveFive62`,
`SmallOddPrimeSplit62`, `ResidualSelmerAboveFive`,
`ResidualSelmerKernelAboveFive`, `CyclotomicClassCharacterAboveFive`,
`CyclotomicPrimeClassAboveFive`, and `CyclotomicClassEigenvectorAboveFive`
in that order. Reuse the previously compiled class-group and coefficient
modules. The checked statements and hashes are in
`evidence/small-odd-selmer-hpc.log` and `evidence/small-odd-selmer-hpc.sha256`.
Once the two grouped exact Eisenstein determinants are available, compile
`ThreeProbeClassComparisonAbove83` and `EisensteinAtUnobstructedPrime62`.
Both take the corresponding spectrum coverage as a premise. The former
uses all three probes for coefficient primes above 83. The latter
uses one of the two Eisenstein probes when its integer obstruction is
coprime to the coefficient prime above five. See the axiom reports and
source hashes in `evidence/three-probe-class-comparison-hpc.log`.
The completed odd-prime replay next checks `RegularClassNumbers62` and
`OddCyclotomicClassVanishing62`. The first uses the exact pinned
`KummerCriterion` and `flt-regular` source closure in
`regularity-source-closure.json`. On the remote Lean workspace, run
`python3 replay_small_odd_primes.py OUTPUT_PARENT VERIFIED_LEAN_PATH`
from this directory. Include the exact determinant and Fourier objects
in the verified import path. The runner emits `SMALL_ODD_PRIME_REPLAY_OK`
after checking all eleven project modules. The closure, proof sources,
and audited axioms for the final two modules are archived.

For the Gaussian classical comparisons, compile `CuspFormAtDivisibleLevel`,
`RaisedLevelFourierSpan`, and `GaussianOddCharacters`, then the three
table modules `GaussianC4Fourier`, `GaussianC8Fourier`, and
`GaussianJplusFourier` with the existing classical matrix certificates
on the import path. The table modules check their finite Hecke rows and
the initial coefficient determinants. The axiom reports are in
`evidence/gaussian-fourier-hpc.log`.
`GaussianClassicalAtThree` then relates the actual attached newform
trace to these matrices given the asserted levels and Fourier-span
hypotheses. See `evidence/gaussian-attached-classical-traces-hpc.log`.
`FiniteCuspNorm` transports a cusp form by slash to principal level
and constructs the level-one cusp form given by the finite product
of squared translates, with its product expansion. See
`evidence/gaussian-square-cusp-norm-hpc.log`.
`EtaCuspPower` checks the exact weight-twelve transformation of
`eta ^ 24` and its specialization to a scaled cusp representative.
`ContinuousEqualPowers` proves that two continuous nowhere-zero
functions with proportional powers have constant ratio on a connected
domain. See `evidence/gaussian-eta-cusp-powers-hpc.log`.
`EtaCuspProduct` uses both modules and the weight identity to prove the
actual eta-product slash formula up to a nonzero constant.
See `evidence/gaussian-eta-cusp-product-hpc.log`.
`EtaCuspQProfile` then uses `LevelThreeEtaExpansion` for the analytic
Euler factors and proves the actual local expansion and the
vanishing-at-cusp criterion. See `evidence/gaussian-eta-cusp-profile-hpc.log`.
`FiniteCuspNormBound` compares vanishing orders across periods and uses
the squared norm to give a finite coefficient bound. Compile
`GaussianModularGroupTables` and then `GaussianCuspBounds` to specialize
it to the three Gaussian classical spaces. See
`evidence/gaussian-cusp-norm-and-tables-hpc.log`.
`GaussianParabolicGeneration` checks that certified right-action
tables give the full group and right-coset cover.
`GaussianCharacterOfParabolics` extends the character law from those
generators. See `evidence/gaussian-parabolic-tables-hpc.log`.
`CuspFormFromCertifiedAtlas` proves eta-product holomorphy and builds
the actual cusp form from the atlas cover and the given cusp laws.
See `evidence/gaussian-cusp-form-atlas-hpc.log`.
Compile `EtaCuspTranslation`, `EtaCuspFormOfAtlas`, and `GaussianEtaAtlases`
to derive the parabolic multipliers of the actual eta products and
instantiate the cusp atlases at levels 8 and 16. See
`evidence/gaussian-eta-atlas-hpc.log`.
`GaussianEtaBasisForms` constructs the three families of actual cusp
forms of the required weights and characters from these atlases. See
`evidence/gaussian-eta-basis-hpc.log`.
`GaussianEtaFourierRows` connects their analytic Fourier expansions to
the exact integer tables using compiled convolution checks.
`GaussianClassicalFourierSpans` combines the coefficient bounds and
initial determinants to prove that these tables span each of the three
full character spaces. See `evidence/gaussian-classical-full-spans-hpc.log`.
`EtaFourierRecurrence` proves that the computed integer arrays
represent the finite formal-series coefficients whenever the initial
and recurrence identities hold. See `evidence/eta-fourier-recurrence-hpc.log`.
`EtaFourierOfActualProducts` proves the recurrence
for the actual power series of the dilated eta products given the
exponent and period identities. See `evidence/eta-actual-fourier-step-hpc.log`.
`ActualEtaFourierTable` uses `EtaFourierOfActualProducts` to identify
the coefficients of the cusp forms from the specified eta
identities and the checked integer convolutions.
See `evidence/actual-eta-fourier-table-criterion-hpc.log`.
`TypeIIRationalDeterminants` follows `EisensteinTypeIIThreeInertia`
and computes the ordered Eisenstein Type II inertia characters at
three, using the actual global determinant. See
`evidence/type-ii-rational-determinants-hpc.log`.
Compile `GaussianTypeIINormalizedLevel8` and `TypeIIMixedWeilDeligne`
next for the level-preserving twist and the two stable Weil lines with
zero monodromy. See `evidence/type-ii-ramified-weil-deligne-hpc.log`.
`TypeIIMixedLocalCharacters` applies local Artin reciprocity to the
two characters to obtain triviality on the full unit group and on
the required principal-unit subgroup, respectively. See
`evidence/type-ii-local-artin-hpc.log`.
`MixedPrincipalSeriesK1` constructs the actual smooth induced vector
with value one at the identity and right invariance under the classical
`K1` subgroup. It also proves openness and maximal-compact containment
for this subgroup. See `evidence/type-ii-principal-series-hpc.log`.
`TypeIIMixedLocalK1` applies the local Langlands laws to obtain a
`K1` fixed vector on the actual local representation when its
Weil--Deligne comparison and mixed inertia are given. See
`evidence/type-ii-local-langlands-fixed-hpc.log`.
`NewformLevelOfLocalK1` proves that the actual newform level divides
the prescribed level when the relevant local fixed-vector hypotheses
hold. See `evidence/newform-local-k1-level-hpc.log`.
`ActualQuadraticNewformTwist` compares the twisted Satake polynomials
and proves that the quadratic twist of the irreducible attached
representation again has an attached newform of the same weight.
See `evidence/type-ii-quadratic-newform-twist-hpc.log`.
`AttachedNewformLevelOfLocalK1` identifies the normalized attachment
with the classical adelization up to an unramified norm twist and
transports the local fixed-vector criterion. Compile
`TypeIILevelsOfRationalCompatibility` to instantiate level divisibility
by 6 and 8 and obtain the two Eisenstein Type II probe comparisons,
given the rational local-global compatibility inputs. The finite
Eisenstein coefficient checks use compiled evaluation. See
`evidence/type-ii-attached-level-comparison-hpc.log`.
`GaussianTypeIIOfRationalComparison` applies the proved Gaussian
Fourier spans and the level-eight conclusion to the actual Type II
trace at the third probe. See `evidence/gaussian-type-ii-level-and-spectrum-hpc.log`.
`TypeIIRationalCompatibilityOfClassical62` derives the local comparison
input from the classical `Hypotheses₂` bundle. At the coefficient prime
it uses the local characteristic-polynomial comparison and the gap
in the flag weights to force zero monodromy. See
`evidence/type-ii-classical-compatibility-hpc.log`.

For the definite Hermitian lattice argument, `BlichfeldtPackingWeight`
proves the finite pointwise bound and `BlichfeldtLatticeIntegral`
integrates it over a lattice fundamental domain to bound the integral
by the Haar covolume. See `evidence/blichfeldt-lattice-integral-hpc.log`.
`BlichfeldtShortVector` evaluates the needed lower bound for that
weight using ball volumes and proves that an integral-norm lattice of
covolume at most one in real dimension two, four or six contains a
unit vector. See `evidence/blichfeldt-short-vector-hpc.log`.
`SplitUnitFunctional` gives the integer-linear splitting from a
unit vector's pairing functional. `ComplexLatticeCovolume` computes
the real volume change by the complex determinant norm. See
`evidence/hermitian-lattice-splitting-and-covolume-hpc.log`.
`QuadraticIntegerLatticeCovolume` instantiates the canonical lattice
volume formula at the two actual fields. `FundamentalDomainProduct`
proves the multiplication rule for product bases. See
`evidence/quadratic-integer-lattice-covolume-hpc.log`.
`SingleComplexPlaceLattice` transports the canonical measure and the
ring-of-integers lattice to the unique complex place, giving planar
covolumes one and `√3 / 2` for the Gaussian and Eisenstein fields.
`ComplexIntegerPowerBasis` proves that the real fundamental-domain
volume in complex Euclidean coordinates is the corresponding power
of the planar covolume. `ComplexIntegerPowerUnitVector` then obtains
an actual nonzero integer-coordinate vector of squared length one in
complex ranks one through three. It assumes integral squared lengths,
planar covolume at most one, and squared determinant norm at most one.
See `evidence/single-complex-place-lattice-hpc.log` and
`evidence/complex-integer-power-hpc.log`.
`QuadraticIntegralHermitianNorm` proves that a real element of the
embedded integer ring is a rational integer and applies this to the
quadratic-form values. `HermitianIntegerUnitVector` factors a positive
determinant-one Gram matrix to obtain the complex norm model, then
constructs an integral vector of length one. `HermitianIntegerSplitting`
splits its line from the kernel of the Hermitian pairing in the actual
integer module. See
`evidence/hermitian-integer-splitting-hpc.log`.
`HermitianUnimodularComplement` shows that the lower-right Gram block is
positive definite with determinant one after an integral change of basis
splits off a unit line. `HermitianAdaptedIntegerBasis` uses the principal
ideal ring condition to choose an integral basis starting with that line
and completed by vectors in its pairing kernel.
See `evidence/hermitian-unimodular-complement-hpc.log`.
`HermitianIntegerGramChange` assembles the matrix congruence from that
basis. `LowRankUnimodularHermitian` inducts on the rank and proves integral
congruence to the identity in ranks at most three. The two unconditional
field instances are in `GaussianEisensteinHermitianStandard`. They use the
actual Gaussian and Eisenstein rings of integers. See
`evidence/low-rank-unimodular-hermitian-hpc.log`.
`RationalUnitaryBasisOfIntegralGram` makes a field-valued basis unitary
by an invertible integral coordinate change once its Gram matrix is
unimodular and integral. `HermitianGramValuations` supplies that Gram
matrix from entrywise integrality and unit determinant at every finite
place. See
`evidence/rational-unitary-gram-valuations-hpc.log`.
`HermitianGramCompletion` derives the same valuation conditions from
invertible integral Gram matrices in the actual finite completions. See
`evidence/hermitian-gram-completion-hpc.log`.
`FinitePlaceRationalMatrixApprox` finds a rational matrix in the right
coset of an actual local invertible matrix modulo the integral general
linear group. `AdelicRationalLocalBases` applies that result to a finite
adele matrix and chooses rational local bases that are the identity off a
finite set. See `evidence/adelic-rational-local-bases-hpc.log`.
`AdelicLocalBasisGlobalLattice` builds the full global lattice from that
family. `AdelicGlobalLatticeMembership` identifies it with the rational
intersection of the original completed local lattices. See
`evidence/adelic-global-lattice-hpc.log`.
`AdelicLatticeRationalApproximation` uses strong approximation to find
rational lattice points with an everywhere integral error after division
by a prescribed scalar clearing the inverse-matrix denominators.
`AdelicGlobalLatticeLocalBasis` proves that the span of the intersection
over each completed integer ring is the original local lattice.
`AdelicGlobalIntegralBasis` proves that one rational basis works at all
finite places over a principal ring of integers. `AdelicUnitaryGram`
proves that for a unitary adelic matrix this basis has an integral
unimodular Gram matrix and applies the low-rank classification to obtain
a single rational unitary representative at all finite places.
`LowRankUnitaryClassSet` proves that the standard level of the upstream
finite adelic unitary group has a single double coset modulo the rational
unitary group in ranks at most three for the Gaussian and Eisenstein
fields. The standard level imposes invertibility over the completed
integer ring at every finite place. See
`evidence/adelic-unitary-class-set-hpc.log`.
`UnitarySingleClassEvaluation` identifies the equivariant-form space at
this level with the rational stabilizer invariants by evaluation at the
identity. It also gives the coefficient action of a finite sum whose
representatives are expressed by rational factors. `UnitaryIntegralMonomial`
classifies the integral unitary matrices over an imaginary quadratic field.
`UnitaryRationalStabilizer` identifies the rational standard-level stabilizer
with those matrices. See `evidence/adelic-unitary-class-set-hpc.log`.

The supplied spectral coverage proof is integrated in six modules.
`SpectralPencil` proves unit separation in a local coefficient ring
from the determinant congruence and Bézout data.
`HeckeEvaluationCoordinates` derives complete coordinates from the
finite dimension bound and the nonsingular evaluation matrix.
`ConcreteProbeEvaluation62` applies this result to the existing
Gaussian and Eisenstein unitary spectral alternatives and to the
Eisenstein recovery identity. `HeckeNegativeSubspace` extends the
existing antisymmetrization theorem with a separating operator.
`ProbeNegativeTransfer62` composes the negative-space transfer with
the concrete spectral constructors. `UnitaryRightCosetHecke` gives
the finite Hecke sum and its evaluation formula on the existing
equivariant-form space. The constructor types retain the actual
evaluation and Hecke matrix identities and the necessary automorphic
input. See `evidence/spectral-coverage-integration-hpc.log`.

Compile `UnitaryBidegreePolynomial` and `NegativeInvariantExact` before
`UnitaryContractionDimension`. The first module defines the diagonal
grading of the six-variable polynomial ring, proves its monomial basis,
and constructs the injective contraction map. The second proves dimension
additivity for simultaneous invariants and negative eigenspaces. The third
applies it to the actual contraction quotient with equivariance inputs.
`UnitaryBidegreeSymmetries` constructs the coordinate-permutation and
exchange actions by variable renaming and verifies equivariance of contraction.
`UnitaryPolynomialQuotient` descends these actions and proves the dimension
difference for the specified quotient, as well as the coefficientwise
criterion for the negative spaces. `UnitaryExponentOrbits` classifies
permutation orbits by multisets of paired exponents and identifies exchange
with swapping their entries. `FiniteNegativeFunctions` gives the dimension
of negative functions under a finite involution. `UnitaryOrbitDimension`
identifies the bidegree coefficient space with these functions and applies
the dimension formula to the contraction quotient. `UnitarySortedOrbitEnumeration`
verifies that the original folds count distinct sorted rows and their
exchange-fixed rows. `UnitaryExponentTriple` provides sorted representatives
of the admissible exponent multisets. `UnitaryOrbitCodeEquivalence` identifies
the two counts with the two orbit cardinalities and derives dimensions 550
and 1240 on the diagonal-weight-zero contraction quotient in bidegree
`(61,61)`. The numerical specializations inherit the four compiled counts
from `UnitaryOrbitCounts`. The general comparison uses the standard axioms.
See `evidence/unitary-polynomial-quotient-hpc.log`.

`UnitaryDiagonalPolynomials` identifies the zero-weight submodule with the
fixed space of actual diagonal root substitutions. `UnitaryNormOneRoots`
identifies the embedded norm-one integers of the two fields with the fourth
and sixth roots of unity. `UnitaryMatrixPolynomials` establishes substitution,
composition, and evaluation for the two blocks of variables.
`UnitaryFullPolynomialRepresentation` defines the inverse-substitution
representation of the rational unitary group on the full contraction quotient.
`UnitaryPolynomialStabilizer` identifies all actions of the actual finite
lattice stabilizer on the bidegree polynomials and realizes every permitted
diagonal substitution and permutation. The replay source hashes and axiom
audits are in `evidence/unitary-polynomial-quotient-hpc.log`.

`UnitaryStabilizerNegativeQuotient` identifies the modeled quotient with
the negative invariants of the actual rational stabilizer. Using the
single-class evaluation, `UnitaryNegativeFormsDimension` identifies the
negative full-level finite adelic equivariant forms for the polynomial
coefficient representation with these invariants. The resulting dimension
theorems give 550 and 1240 and reuse the original compiled orbit counts.

`UnitaryPolynomialHeckeEvaluation` descends evaluation at points satisfying
the contraction relation to the quotient. It proves the scaling factor
and the evaluation formula for the finite Hecke sum under the specified
right coset decomposition. `UnitaryOrbitSeeds` constructs the signed orbit
columns in the negative quotient and proves their evaluation formula.

`UnitaryEvaluationSetup` computes the stored signed orbit rows over the
integers. `generate_unitary_evaluation_setup.py` checks both archived
encodings of the inputs and regenerates `EisensteinStoredEvaluationData`
and `GaussianStoredEvaluationData`. From the archive root, generate them
into a writable directory with `--source round3 --output <directory>`.
The two `StoredEvaluationRows` modules compare every entry against
`EisensteinRecoveryData` and `GaussianPairData`, respectively.
`GaussianStoredEvaluationRank` proves the Gaussian determinant is nonzero
using its residue 710421 modulo 1000003 and `VerifiedRowDeterminantFast`.
`UnitaryEvaluationSetupForms` matches the integer row formula to actual
forms. Compile `UnitaryStoredEvaluationBases` with both row certificates,
both rank certificates and the form comparison to get the linear coordinate
equivalences on the two negative form spaces. The three operator evaluation
matrices still require the concrete right coset comparisons. The source
hashes and axiom audits are in `evidence/unitary-stored-evaluation-hpc.log`.

`UnitaryNeighborCertificate` defines the numerator Gram and coset congruence
checks. From the archive root, use
`python3 -B evidence/generate_unitary_neighbor_certificates.py --source round3 --output <directory>`
to regenerate the `UnitaryStoredNeighbors2`, `UnitaryStoredNeighbors3` and
`UnitaryStoredNeighbors5` modules. They verify all three numerator lists and
their conjugation pairings. `UnitaryNeighborTrace` proves the weighted sum
identity when the summands on paired indices are complex conjugates.
`UnitaryNeighborRealization` translates the numerator congruence into actual
finite adelic coset equality given the compatible integer-ring equivalence.
`UnitaryHeckeCosetCoverage` derives the reindexing and right factors once
membership, distinctness and the cardinality of the target double coset are
proved. See `evidence/unitary-neighbors-hpc.log` for the replays and exact
axiom audits.

`UnitaryNeighborIntegerCoordinates` constructs the compatible integer-ring
equivalences for both auxiliary fields. `UnitaryConcreteNeighborCosets`
proves injectivity and identifies the conjugate coset for each stored inverse
representative at the three probes. `UnitaryNeighborAwayFromProbe` lifts each
inverse representative to a matrix unit over the completed integers at every
finite place whose prime ideal does not contain the probe prime.
`UnitaryInertProbeIdeals` constructs the unique finite places over 3 in the
Gaussian field and over 2 and 5 in the Eisenstein field.
`UnitaryNeighborProbeValuation` computes the valuation of the rational probe
prime and shows that the primitive inverse representatives have denominator
exactly one power of this prime at their probe place.
`UnitaryNeighborPolynomialEvaluation` identifies the two numerator actions
on the null cone, proves the factor `q^122` for bidegree `(61, 61)`, and proves
compatibility with conjugation for real points and real polynomial lifts. See
`evidence/unitary-concrete-neighbors-hpc.log` for the replays and axiom audits.

`UnitaryWittNeighborFactorization` proves membership in the standard
rank-three Witt neighbor double coset from the one-step denominator condition.
`UnitaryInertWittBasis` proves the norm and trace construction for the
Eisenstein probes at 2 and 5. `HermitianIsotropicLineCharts` constructs the
two charts on the actual projective isotropic lines and counts `p^3 + 1`
lines over a quadratic finite field over `ZMod p`. Its trace-fiber theorem
also covers characteristic two. See `evidence/unitary-witt-neighbors-hpc.log`.
`UnitaryInertProbeCompletions` constructs the integral Witt basis at each
of the three actual completions. `WittNeighborCosetCount` proves the
pairing and residue-label criteria and deduces a conditional upper bound on
the number of classes. The normalized columns and the coset comparison for
the actual groups remain inputs. See `evidence/unitary-inert-witt-completions-hpc.log`.

`UnitaryProbeDoubleCosets` transports the Witt membership theorem to the
standard lattice in each actual completion and verifies the local membership
of all 18, 84 and 630 inverse representatives. `AdicCompletionResidueComparison`
identifies the global prime quotient with the residue field of the completed
integers and proves compatibility with an extending automorphism. See
`evidence/probe-local-and-residue-hpc.log`.

`UnitaryProbeResidueFields` identifies the completed residue conjugation
with Frobenius and obtains the line and trace-zero counts at the three
inert places. `UnitaryProbeLocalDistinct` proves injectivity into each
local right quotient. `WittPrimitiveIsotropicColumns` constructs the
primitive residue line, its normalized lifts, and the exact integral
corrections. See `evidence/unitary-probe-local-labels-hpc.log`.

`UnitaryWittProbeConjugation` computes the completed maximal ideal and gives
the exact three divisibilities for conjugating by the Witt neighbor step.
`AdelicSingleProbeCosetComparison` proves a general one-place double-coset
equivalence and constructs the required section in a group restricted
product. The concrete finite-adelic unitary insertion remains to be checked.
See `evidence/unitary-witt-and-adelic-comparison-hpc.log`.

`WittIntegralCosetCriterion` identifies the three divisibilities of the
relative integral Witt matrix with equality of residue lines and mod-square
pairing of normalized columns. `RestrictedGaloisEtaleH2Core` checks the
algebraic exact-sequence, direct-limit, and invertible transfer arguments
for the planned restricted Galois comparison. See
`evidence/witt-integral-and-etale-core-hpc.log`.

`UnitaryWittOrbitBound` proves finiteness and the `q(q^3+1)` upper bound for
the right quotient of the Witt neighbor double coset.
`FiniteUnitaryProbeProjection` proves the conjugation compatibility at a
fixed place and constructs the actual finite-adelic unitary projection,
which takes the standard global level into the completed standard level.
See `evidence/unitary-witt-bound-and-projection-hpc.log`.

`UnitaryAdeleSinglePlaceInsertion` inserts a matrix unit and its inverse at
one finite place. `StandardFiniteAdeleUnitaryInsertion` constructs the
corresponding element of the actual standard finite-adelic unitary group
with its integral component lifts. `FiniteUnitaryProbeHecke` transports a
complete local list to the global Hecke reindexing using the local
projection and an integral section. See
`evidence/unitary-adelic-single-probe-hpc.log`.

`UnitaryProbeLocalExhaustion` transfers the Witt count to the standard
completed lattices and proves that the 18, 84, and 630 representatives are
exhaustive at 2, 3, and 5, respectively. `FiniteUnitaryProbeInsertion`
provides the actual integral section of the fixed-probe projection.
`UnitaryStoredAdelicHecke` uses local coverage to construct Hecke reindexing
for the stored inverse representatives. `UnitaryStoredHeckeTrace` verifies
the factor `q^122` and conjugate pairing on real inputs with a real
polynomial lift. See `evidence/unitary-certified-probe-hecke-hpc.log`.

`QuadraticOrbitTraceRows` identifies the six cached signed monomial terms
with the permutation sum and checks the integer trace formulas for both
quadratic rings. `QuadraticNeighborRowCertificate` verifies the cached row
algorithm and the coverage condition for half-open row blocks. See
`evidence/quadratic-rows-and-tate-hpc.log`.
`QuadraticRowCertificateOrbitAdapter` converts the ordered singleton and
pair data and the value-conjugation identity into the row checker's orbit
enumeration and value certificates. See
`evidence/quadratic-orbit-adapter-hpc.log`.

`UnitaryQuadraticSeedEvaluation` identifies the exact quadratic value with
evaluation of the actual signed polynomial class at the numerator-scaled
neighbor point. `UnitaryStoredRowInput` connects the stored points, seed
indices, exponent dictionary, and representative weights to the trace
sum. `UnitaryHeckeProbes62` constructs the actual three Hecke operators and
proves the generic paired-sum formula. Its three concrete definitions use
the checked numerator and coset-distinctness decisions. See
`evidence/quadratic-seed-evaluation-hpc.log` and
`evidence/hecke-operators-and-row-input-hpc.log`.

`UnitaryStoredRowPowerCache` proves that caching the coordinate powers
computes the original integer row. `UnitarySignedOrbitRealLift` gives the
real polynomial lift of each stored seed. `HeckeStoredActionPilot` checks
the first row of each action matrix, one compiled decision per matrix.
See `evidence/hecke-row-proofs-hpc.log`.

`UnitaryHeckePreservesNegative` identifies how entrywise conjugation of a
stored inverse representative swaps the two polynomial variable blocks.
The checked pairing of right cosets then proves that the actual Hecke sum
preserves exchange sign `-1` and defines its restriction to that subspace.
See `evidence/hecke-negative-preservation-hpc.log`.

`UnitaryStoredHeckeRowComparison` proves that a checked integer entry
equals the actual Hecke evaluation at the stored point scaled by `q^122`.
The proof uses the signed orbit seed at the standard lattice, its real
lift, and the checked pairing. The generic comparison uses standard
axioms. See `evidence/hecke-row-comparison-hpc.log`.

`UnitaryStoredHeckeActionMatrix` supplies the three restrictions at 2, 3,
and 5. Its concrete comparison theorems identify the entire archive
matrix with evaluation of the scaled Hecke operator on the proved basis,
given the integer row comparisons. Their seven numerical dependencies
are the previously checked neighbor and setup inputs. See
`evidence/hecke-concrete-action-hpc.log`.

`UnitaryPolynomialConjugation` applies CM conjugation to rational unitary
matrices, proves it preserves the rational level stabilizer, and proves
that swapping polynomial variables intertwines the two actions. For the
one-class form space it constructs a linear involution whose negative
eigenvectors give the existing negative space. See
`evidence/unitary-polynomial-conjugation-hpc.log`.

`UnitaryHeckeConjugation` proves that the checked conjugate right cosets
make the full Hecke sum commute with the involution. A full-level eigenvector
distinct from its conjugate then gives a nonzero actual negative eigenvector
with the same eigenvalue. See `evidence/conjugation-etale-roots-hpc.log`.

`EtaleRootsRepresentable` gives the affine representing scheme for the
root functor and proves the small étale sheaf condition for its presheaf.
`EtaleRootsAbelian` identifies the first Tate twist with the actual abelian
roots-of-unity sheaf. `EtaleRootGeometricFiber` identifies the geometric
fiber of the relative affine étale root object with the roots of unity in
the geometric field and proves the algebra-map evaluation formula.
See `evidence/conjugation-etale-roots-hpc.log`.
`EtaleAffineRootsStalk` identifies the underlying small-site stalk with
those roots, and `EtaleRootFiberAutomorphisms` computes the action induced
on the representing fiber by a field automorphism. See
`evidence/etale-roots-stalk-hpc.log`.

`EtaleRootsModuleStalk` verifies the linear equivalence and its evaluation
on germs. `RationalEtaleRootsPoint` instantiates it at the algebraic closure
of the rationals and computes the rational Galois action on the representing
fiber. See `evidence/etale-module-stalk-and-inertia-hpc.log` and
`evidence/rational-etale-and-quadratic-descent-hpc.log`.
`EtaleRootsStalkAction` computes the associated linear map on the actual
geometric germs, with the direction fixed by precomposition of lifts. See
`evidence/quillen-denominators-stalk-and-borel-hpc.log`.

`UnitaryExactRowFastTrace` computes successive powers by multiplication
and factors the quadratic trace pairing. Its correctness theorem
identifies the complete output row with the original checker.
`HeckeArchivedActionCache` proves that the predecoded arrays represent
exactly the three archive matrices and verifies the block checker.
`HeckeActionArchivePilot` checks one additional row at each probe with this
algorithm. See `evidence/hecke-fast-trace-hpc.log` and
`evidence/hecke-archive-height-hpc.log`.

`HeckeAction2FastRowsExact` checks every entry of the 550 by 550 action
matrix at 2. The proof uses 11 compiled decisions for disjoint half-open
row intervals of length 50, including two intervals checked with the
original evaluator. The aggregate verifies the bounds for every row.
See `evidence/hecke-matrix-two-hpc.log`.

`HeckeAction3FastRowsExact` checks every entry of the 1240 by 1240 action
matrix at 3. Its 31 compiled decisions cover disjoint intervals of length
40. `HeckeAction5FastRowsExact` checks every entry of the 550 by 550 matrix
at 5, using 22 disjoint 25-row intervals. `UnitaryProbeTwoCertifiedAction`,
`UnitaryProbeThreeCertifiedAction`, and `UnitaryProbeFiveCertifiedAction`
identify the three full stored matrices with the evaluation matrices of
the actual negative Hecke operators scaled by \(q^{122}\). The theorems
apply at any complex place of the indicated auxiliary field. See
`evidence/hecke-matrix-three-hpc.log`, `evidence/hecke-matrix-five-hpc.log`,
`evidence/unitary-action-and-height-lifts-hpc.log`,
`evidence/unitary-action-three-hpc.log`, and `evidence/unitary-action-five-hpc.log`.

`UnitaryProbeNegativeSpectrum` converts an actual nonzero Hecke eigenvector
on the negative space, with the indicated Satake eigenvalue and trace, into
a nonzero witness for the stored matrix pencil. It also transports the
Eisenstein and Gaussian trace predicates through a coefficient-field
isomorphism. See `evidence/unitary-negative-spectrum-hpc.log`.

`UnitaryProbeFullSpectrum` uses the checked rows and conjugation to derive
the three trace predicates from full-space eigenvectors separated from
their conjugates. It transports the witness back through the chosen
coefficient-field isomorphism. See `evidence/unitary-full-spectrum-and-powers-hpc.log`.

`RankThreePureInnerTwist` gives the matrix cocycle for the antidiagonal
Hermitian form and verifies that twisting its semilinear action gives the
standard form action. Its fixed-point theorem identifies the semilinear
fixed points with the Hermitian isometry equation. See
`evidence/unitary-pure-inner-cocycle-hpc.log`.

`RankThreeQuadraticDescent` proves the group action and cocycle identities
and the twist on the full quadratic group. `RankTwoProjectiveInertia`
verifies the line-preserving and line-exchanging cases for Frobenius in the
projective centralizer of quadratic inertia. See
`evidence/rational-etale-and-quadratic-descent-hpc.log` and
`evidence/etale-module-stalk-and-inertia-hpc.log`.

`UnitaryProbeReferenceLifts` verifies the three norm-minus-one reference
coordinates in the actual completed lattices and compares their row
divisibility with the archived height tests. `UnitaryProbeFirstColumn`
constructs an integral Witt frame with the chosen line as its first column.
`UnitaryProbeBorelHeight` identifies the integrality test on the first Witt
line with the valuation of the first diagonal entry of the Borel factor.
See `evidence/quillen-denominators-stalk-and-borel-hpc.log`.

`PrincipalUnitNormKernel` proves that conjugation-invariant characters on
principal units kill the norm kernel at the same congruence depth. See
`evidence/unitary-probe-reference-lifts-hpc.log` and
`evidence/realization-witt-and-norm-kernel-hpc.log`.
`AdjointDyadicPrincipalNorm` proves the depth-two principal norm
surjectivity in the actual Eisenstein completion at two. See
`evidence/spherical-height-sum-and-dyadic-norm-hpc.log`.

`UnitaryProbeHeightCounts` checks the three divisibility histograms on the
stored representatives, and sums the three normalized height contributions.
The histogram proof uses one compiled decision per probe.
`UnitarySphericalHeightSum` derives the three values from the upstream
normalized spherical transformation law and sums them. It takes the
Borel exponents of the local representatives as inputs.
`UnitaryWittNumeratorHeight` obtains the Borel exponent by the two
divisibility tests on the image of the reference vector.
`UnitaryStoredLocalSpherical` applies the resulting formula to the stored
inverse representatives in the actual completions at 2, 3, and 5.
For each concrete formula the audit records the two compiled decisions
for the stored numerators and the height counts. See
`evidence/hecke-archive-height-hpc.log` and
`evidence/spherical-height-sum-and-dyadic-norm-hpc.log`, together with
`evidence/tate-equivariance-and-numerator-height-hpc.log` and
`evidence/actual-tate-action-and-spherical-probes-hpc.log`.

`PadicProbeHeightLifts` constructs the three Hensel lifts of the indicated
norm equations with the prescribed residues modulo \(q^2\).
`ProbeHeightDivisibility` proves that the divisibility tests for a matrix
row are unchanged on integral coordinate lifts modulo \(q^2\). It also
proves that a scaled-unitary numerator cannot send a vector whose first
coordinate is one into the third power of the probe ideal. See
`evidence/unitary-action-and-height-lifts-hpc.log`.
`UnitaryProbePowerDivisibility` verifies that divisibility by any power
of the probe in the actual completed integer ring is equivalent to
divisibility of both quadratic integer coordinates. See
`evidence/unitary-full-spectrum-and-powers-hpc.log`.

`KummerRootSplitAlgebra` splits the actual root algebra by evaluation and
checks how coefficient automorphisms permute the factors.
`CyclotomicUnitRootDifferences` proves the factorization and unit-difference
certificates over the stated rings. `RootsOfUnityCyclicAction` identifies the
actual roots-of-unity module with `ZMod n` using a primitive root.
`TateTensorPowerCoordinates` proves the scalar-power action on the recursive
tensor module, including degree 63. `RationalEtaleStalkCyclotomic` identifies
the weight-one stalk action with the residual restricted Galois character.
`EtaleTateTensorStalk` identifies the actual presheaf and sheaf stalks with
the tensor powers. `EtaleTateStalkAction` proves equivariance of the
presheaf comparison for maps of the site point.
`RationalEtaleTateAction` computes the resulting restricted Galois
character at every nonnegative degree, and `EtaleTateSheafStalkAction`
transfers the equivariance to the actual sheaf stalk. See
`evidence/actual-tate-action-and-spherical-probes-hpc.log`,
`evidence/tate-equivariance-and-numerator-height-hpc.log`,
`evidence/rational-etale-stalk-character-hpc.log` and
`evidence/quillen-localization-tate-stalk-and-height-hpc.log`, together with
`evidence/quadratic-rows-and-tate-hpc.log`.

`QuillenAwayGraph` constructs the localization functor on roofs, and
`QuillenIntegerAwayMap` applies it to the concrete integer Quillen group.
`QuillenAwayGraphSpan` identifies the image graph with the span of the
original graph under the coordinate map into the localized ring. See
`evidence/quillen-localization-graph-span-hpc.log`.
`QuillenPIDSplitRoofs` proves the graph and split-span descriptions over a
principal ideal domain. `UnitaryWittProbeHeightCases` proves the three
possible Borel heights under the lattice tests. All three checks are
recorded in `evidence/quillen-localization-tate-stalk-and-height-hpc.log`.

`AlgebraicFormsArchimedeanType` recovers an algebraic form from the
full dual family of scalar archimedean components and preserves finite
Hecke eigenvalues. `UnitaryCompactArchimedeanType` identifies the
restriction of the compact unitary action with the polynomial coefficient
representation of the stored matrices. `EtaleUnitsKummer` uses
the finite étale root covers to prove local surjectivity of the power map
on units and epimorphy after sheafification. See
`evidence/unitary-compact-type-and-kummer-epi-hpc.log`.

`UnitarySphericalHeckeTranslations` compares the finite adelic representatives
with their local projections. It uses the right-coset reindexing at full level
to promote the normalized spherical sum at the identity to the eigenvalue
equation at every local point. See `evidence/unitary-spherical-hecke-translations-hpc.log`.

`EtaleKummerExact` identifies the actual roots presheaf with the kernel of
the power map and gives the Kummer short exact sequence after
sheafification. `EtaleUnitsRepresentable` proves that the underlying unit
presheaf is already a sheaf by representing it with the spectrum of
the integer Laurent polynomial ring. See
`evidence/etale-kummer-short-exact-and-units-hpc.log`.

`EtaleKummerCohomology` constructs the boundary on the same étale site,
proves exactness around it, and identifies the indicated cokernel with
degree-two roots cohomology when the degree-two units power map is injective.
`QuillenPowerTorsion` verifies the localization kernel Serre class and the
terminating image filtration of finitely generated power-torsion modules.
See `evidence/etale-kummer-boundary-and-power-filtration-hpc.log`.

`CyclotomicIntegralAlgebra` identifies the prime cyclotomic root algebra
over the integers with the cyclotomic field's ring of integers.
`CyclotomicEtaleCover` proves the relative cyclotomic cover is finite étale
and surjective of rank `ℓ - 1` when `ℓ` is invertible. The receipts are
`evidence/cyclotomic-integral-algebra-hpc.log` and
`evidence/cyclotomic-cover-and-unitary-actions-hpc.log`.

`UnitaryNormalizedPrincipalSeries` constructs a smooth normalized
full-lattice fixed vector with the Borel character used in the Hecke sum.
`UnitaryFiniteConjugation` proves the CM involution on the actual finite
adelic unitary group preserves the full level and verifies the separating
eigenvalue criterion under conjugation. See
`evidence/cyclotomic-cover-and-unitary-actions-hpc.log`.

`UnitaryPolynomialHighestWeight` verifies the complexified action and a
nonzero weight vector in the contraction quotient. `UnitaryWeightAtUpperBorel`
computes its upper triangular character in bidegree `(61,61)`.
`RankThreeConjugateSatakeSeparation` uses strong multiplicity one to
find a conjugate pair with different Satake multisets outside any prescribed
finite set, given distinct cuspidal representations and the conjugation
comparison. See `evidence/borel-weight-and-satake-separation-hpc.log`.

`UnitaryPrincipalSeriesHecke` evaluates the actual right translation sums on
smooth spherical principal-series vectors at all three probes.
`EtaleKummerPowerAction` identifies the Kummer power endomorphism on sheaf
cohomology with multiplication by its exponent. `LocalizedFiniteModuleDescent`
descends a finitely generated module over a localization to a finitely
generated submodule over the original ring. See
`evidence/principal-series-operators-and-kummer-action-hpc.log`.

`CyclotomicLocalizedAlgebra` compares the affine cyclotomic cover over the
prime-inverted integers with the localized ring of integers of the
cyclotomic field. `ClassGroupAwayPrincipalPrime` proves that extension of
ideals along a localization at a principal prime induces a class-group
isomorphism. `CyclotomicLocalizedClassGroup` applies this to the conductor
prime. `ClassGroupExtensionNaturality` proves that extension commutes with
the action of a ring automorphism and its lift to the localization.
These modules passed in v506–v508. The eleven audited declarations use the
three standard axioms. See
`evidence/cyclotomic-class-group-localization-hpc.log`.

`RankThreeSatakeTraceSeparation` proves that a determinant-one multiset
of three field units with equal traces under inversion is invariant under
inversion. Together with strong multiplicity one and the stated comparison
for the conjugate cuspidal representation, it yields a finite conjugate
pair with distinct first symmetric functions. v510 passed and both
audited declarations use the three standard axioms. See
`evidence/rank-three-satake-trace-separation-hpc.log`.

`GaussianAdditionalCandidate643` and `GaussianAdditionalCandidate277036009`
use the generated Gaussian pair and the four classical certificates to
check five nonzero determinant residues at each extra prime. Compile
`SmallPrimeCover62` and `GaussianProbePrimeUnits62` to verify the
arithmetic reduction for primes above 83. These checks use native
evaluation for the matrix residues. `StrictProbesAbove83` and
`GaussianTraceWithPrimeUnits62` give the local consequences.
`ThreeProbeSelmerAbove83` combines them with the closed pointwise theorem,
the two exact Eisenstein determinant hypotheses and the concrete spectral
coverage hypothesis. The subsequent `OddCyclotomicClassVanishing62`
entry point extends the class-group result to all odd primes under the
same coverage hypothesis.

Compile `ThreeProbeExactReplay62` with both exact determinant modules,
`ThreeProbeSelmerAbove83`, and `FiniteGroupCanonicalComparison62` on the
Lean path. This checked module discharges the determinant hypotheses.
Its two types retain the concrete spectral coverage and, for the
group-order result, the mod-prime cyclotomic comparison.

The HPC verification records and source hashes are under `evidence/`
at the archive root. The base arithmetic verifier uses Lean with its
standard library.
