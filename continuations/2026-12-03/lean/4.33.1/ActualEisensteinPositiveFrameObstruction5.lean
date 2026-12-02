import ActualResidueThreeObstruction5
import AdicCompletionResidueComparison
import ActualEisensteinHaarNormalization
import Development.AbelianVarietyTheory.Definitions.Foundations.IsSatVecUOfIsSphericalU

/-!
# The original positive-antidiagonal `HasSatAt` frame fails at three

The existing Eisenstein integral Witt frame has Gram matrix `-antiJ`.
The original `HasSatAt` asks for Gram matrix `antiJ`.  Here the stronger
obstruction is proved on the actual completion: no integral matrix unit
has that latter Gram matrix.  Its determinant would have norm minus one,
whose actual residue would be a square equal to minus one in the field of
three elements.

This excludes the literal original `HasSatAt` input at this ramified
place.  It does not obstruct the existing negative Gram frame, the actual
`psU` vector, or the unitary group identification `UJ (-J) = UJ J`.
It makes no assertion about global automorphic non-occurrence.
-/

noncomputable section

set_option quotPrecheck false

namespace K124.UnitaryNeighbors

open NumberField IsDedekindDomain Matrix Formalism.UG
open UpperTheory.V
open AdicCompletionResidueComparison

variable (w : HeightOneSpectrum (𝓞 (Kstar 3)))
variable [w.asIdeal.LiesOver (Ideal.span ({(3 : ℤ)} : Set ℤ))]

local notation "L3" => w.adicCompletion (Kstar 3)
local notation "O3" => Integers (Kstar 3) w
local notation "κ3" => CompletedResidue (Kstar 3) w
local notation "hw3" => eisensteinRamifiedConjugationFixed62 w
local notation "σ3" => cmConjAtFixedCompletion w hw3

/-- Restriction of the original completed conjugation to its own integer
ring.  The function is exactly the valuation-preserving conjugation. -/
def eisensteinRamified_integerConjugation5 : O3 ≃+* O3 := by
  let s : O3 →+* O3 := ((σ3).comp (w.adicCompletionIntegers (Kstar 3)).subtype).codRestrict
    (w.adicCompletionIntegers (Kstar 3)).toSubring fun x => by
      change Valued.v (σ3 (x : L3)) ≤ 1
      rw [valued_cmConjAtFixedCompletion]
      exact x.property
  exact
    { toFun := s
      invFun := s
      left_inv := fun x => Subtype.ext (cmConjAtFixedCompletion_involutive w hw3 x)
      right_inv := fun x => Subtype.ext (cmConjAtFixedCompletion_involutive w hw3 x)
      map_mul' := s.map_mul
      map_add' := s.map_add }

local notation "σO3" => eisensteinRamified_integerConjugation5 w

/-- Cardinality of the same completed residue field used for reduction. -/
theorem eisensteinRamified_completedResidue_natCard : Nat.card κ3 = 3 := by
  calc
    Nat.card κ3 = Formalism.ConjugateSelfDual.normV w :=
      (Nat.card_congr (comparison (Kstar 3) w).toEquiv).symm
    _ = 3 := RankThreeHaar.eisensteinRamified_residueCard w

private theorem eisensteinRamified_completedResidue_char5 : CharP κ3 3 := by
  apply (CharP.charP_iff_prime_eq_zero (R := κ3) Nat.prime_three).2
  have hm : (3 : 𝓞 (Kstar 3)) ∈ w.asIdeal := by
    have h : (3 : ℤ) ∈ w.asIdeal.under ℤ := by
      rw [← Ideal.over_def w.asIdeal (Ideal.span ({(3 : ℤ)} : Set ℤ))]
      exact Ideal.mem_span_singleton_self _
    change (algebraMap ℤ (𝓞 (Kstar 3))) (3 : ℤ) ∈ w.asIdeal at h
    simpa using h
  have hz := (globalResidueMap_eq_zero_iff (Kstar 3) w (3 : 𝓞 (Kstar 3))).2 hm
  have hcast : globalResidueMap (Kstar 3) w (3 : 𝓞 (Kstar 3)) = (3 : κ3) :=
    map_natCast (globalResidueMap (Kstar 3) w) 3
  exact hcast.symm.trans hz

/-- This obstruction is on the original completed integer ring and its
original conjugation, not on an auxiliary finite-field model. -/
theorem eisensteinRamified_integral_norm_ne_neg_one (u : O3) :
    σO3 u * u ≠ -1 := by
  intro hNorm
  letI : Finite κ3 := Nat.finite_of_card_ne_zero (by
    rw [eisensteinRamified_completedResidue_natCard w]
    decide)
  letI : Fintype κ3 := Fintype.ofFinite κ3
  letI : CharP κ3 3 := eisensteinRamified_completedResidue_char5 w
  have hcard : Fintype.card κ3 = 3 := by
    simpa only [Nat.card_eq_fintype_card] using eisensteinRamified_completedResidue_natCard w
  let red := IsLocalRing.residue O3
  have hRedConj : red (σO3 u) = red u :=
    fieldCardThree_ringHom_apply hcard
      (IsLocalRing.ResidueField.mapEquiv σO3).toRingHom (red u)
  have hred := congrArg red hNorm
  rw [map_mul, map_neg, map_one, hRedConj] at hred
  exact fieldCardThree_sq_ne_neg_one hcard (red u) (by simpa only [pow_two] using hred)

/-- No actual integral GL(3) element at the Eisenstein place has positive
antidiagonal Gram matrix.  This is the precise frame required by the
original `GlobalTheory.UnitaryBC.HasSatAt`. -/
theorem eisensteinRamified_no_positiveAntiJ_frame
    (b : GL (Fin 3) L3) (hb : b ∈ GlobalTheory.LFun.KGL w 3) :
    cT σ3 b.val * b.val ≠ antiJ L3 3 := by
  intro hGram
  change b ∈ (bc (n := Fin 3) (w.adicCompletionIntegers (Kstar 3)).subtype).range at hb
  obtain ⟨B, rfl⟩ := hb
  let ι := (w.adicCompletionIntegers (Kstar 3)).subtype
  change cT σ3 (B.val.map ι) * B.val.map ι = antiJ L3 3 at hGram
  have hDet := congrArg Matrix.det hGram
  have hAnti : (antiJ L3 3).det = -1 := by
    norm_num [antiJ, Matrix.det_fin_three]
  rw [hAnti] at hDet
  simp only [Matrix.det_mul, cT, Matrix.det_transpose] at hDet
  have hMapσ : ((B.val.map ι).map σ3).det = σ3 (B.val.map ι).det :=
    ((σ3).map_det (B.val.map ι)).symm
  have hMapι : (B.val.map ι).det = ι B.val.det := (ι.map_det B.val).symm
  rw [hMapσ, hMapι] at hDet
  apply eisensteinRamified_integral_norm_ne_neg_one w B.val.det
  apply Subtype.ext
  change σ3 (ι B.val.det) * ι B.val.det = (-1 : L3)
  exact hDet

#print axioms eisensteinRamified_completedResidue_natCard
#print axioms eisensteinRamified_integerConjugation5
#print axioms eisensteinRamified_integral_norm_ne_neg_one
#print axioms eisensteinRamified_no_positiveAntiJ_frame

end K124.UnitaryNeighbors
