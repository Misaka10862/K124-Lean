import UnitarySphericalHeightSum
import UnitaryProbeReferenceLifts
import UnitaryProbeDoubleCosets

/-! Detect the spherical exponent using the two congruence tests on an integral numerator. -/

namespace K124.UnitaryNeighbors

open Matrix Formalism.UG GlobalTheory.SatakeWeyl
open scoped Matrix

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000

variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
variable {σ : L →+* L}

local notation "V" => (Valued.v : Valuation L (WithZero (Multiplicative ℤ)))
local notation "O" => intL L

open private integralFrameInverseEntries from UnitaryProbeDoubleCosets

/-- An integral Witt frame with the designated first column preserves the
tests for integrality along the designated line. -/
theorem wittReferenceLineIntegral_iff (hσv : ∀ x, V (σ x) = V x) (T : GL (Fin 3) O)
    (hGram : cT (integralConjugation σ hσv) T.val * T.val = -antiHermitianGram3 O)
    (x : Fin 3 → O) (hColumn : ∀ i, T.val i 0 = -x i) (g : StandardUnitaryThree σ) (a : L) :
    firstWittLineIntegral ((standardUnitaryWittEquiv3 σ hσv T hGram).symm g) a ↔
      ∀ i, V ((g.val.val *ᵥ (a • fun j => (x j : L))) i) ≤ 1 := by
  let S := bc (intL L).subtype T
  have hW : mat ((standardUnitaryWittEquiv3 σ hσv T hGram).symm g) =
      (S⁻¹).val * g.val.val * S.val := by
    exact congrArg Units.val (standardUnitaryWittEquiv3_symm_val σ hσv T hGram g)
  have hS (i j : Fin 3) : V (S.val i j) ≤ 1 := (T.val i j).property
  have hSi (i j : Fin 3) : V ((S⁻¹).val i j) ≤ 1 :=
    integralFrameInverseEntries T i j
  have hVector : S.val *ᵥ Pi.single (0 : Fin 3) a = -(a • fun j => (x j : L)) := by
    ext i
    have he : S.val i 0 = -(x i : L) := congrArg (fun u : O => (u : L)) (hColumn i)
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, he, mul_comm]
  unfold firstWittLineIntegral
  rw [hW, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    integral_mulVec_iff S⁻¹ _ hSi (by simpa only [inv_inv] using hS), hVector]
  simp only [Matrix.mulVec_neg, Pi.neg_apply, Valuation.map_neg]

private theorem fraction_integral_iff_dvd (π y : O) (hπ : (π : L) ≠ 0) (j : ℕ) :
    V ((y : L) / (π : L)^j) ≤ 1 ↔ π^j ∣ y := by
  constructor
  · intro h
    refine ⟨⟨_, h⟩, Subtype.ext ?_⟩
    change (y : L) = (π : L)^j * ((y : L) / (π : L)^j)
    rw [mul_comm, div_mul_cancel₀ _ (pow_ne_zero _ hπ)]
  · rintro ⟨z, hz⟩
    have hZ : (y : L) = (π : L)^j * (z : L) := congrArg (fun u : O => (u : L)) hz
    rw [hZ, mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ hπ)]
    exact z.property

/-- The local Borel exponent equals the stored height classification of the
integral numerator on the reference line. -/
theorem wittBorelHeight_of_numerator (hσσ : ∀ x, σ (σ x) = x) (hσv : ∀ x, V (σ x) = V x)
    (T : GL (Fin 3) O) (hGram : cT (integralConjugation σ hσv) T.val * T.val = -antiHermitianGram3 O)
    (x : Fin 3 → O) (hColumn : ∀ i, T.val i 0 = -x i) (g : StandardUnitaryThree σ)
    (π : O) (hπ : V (π : L) = WithZero.exp (-1 : ℤ))
    (N : Matrix (Fin 3) (Fin 3) O)
    (hN : ∀ i j, (π : L) * g.val.val i j = (N i j : L))
    (hBottom : ¬ ∀ i, π^3 ∣ (N *ᵥ x) i) :
    let w := (standardUnitaryWittEquiv3 σ hσv T hGram).symm g
    ∃ (b : upperTriangularUnitary σ 3) (k : GU σ 3), k ∈ KU σ 3 ∧ w⁻¹ = b.val * k ∧
      V (mat b.val 0 0) = WithZero.exp (-(completedProbeHeight π (N *ᵥ x)).exponent) := by
  classical
  let w := (standardUnitaryWittEquiv3 σ hσv T hGram).symm g
  have hValueNonzero : V (π : L) ≠ 0 := by
    rw [hπ]
    exact WithZero.coe_ne_zero
  have hn : (π : L) ≠ 0 := (Valuation.ne_zero_iff V).1 hValueNonzero
  have hScale (a : L) (i : Fin 3) :
      (g.val.val *ᵥ (a • fun j => (x j : L))) i = a * ((N *ᵥ x) i : L) / (π : L) := by
    have hEntry (j : Fin 3) : g.val.val i j = (N i j : L) / (π : L) :=
      (eq_div_iff hn).2 ((mul_comm _ _).trans (hN i j))
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, hEntry,
      Subring.coe_add, Subring.coe_mul]
    ring
  have hTest (a : L) : firstWittLineIntegral w a ↔ ∀ i, V (a * ((N *ᵥ x) i : L) / (π : L)) ≤ 1 := by
    rw [wittReferenceLineIntegral_iff hσv T hGram x hColumn g a]
    simp only [hScale]
  have hCut (j : ℕ) : firstWittLineIntegral w ((π : L)⁻¹ ^ j) ↔ ∀ i, π^(j+1) ∣ (N *ᵥ x) i := by
    rw [hTest]
    refine forall_congr' fun i => ?_
    rw [show (π : L)⁻¹ ^ j * ((N *ᵥ x) i : L) / (π : L) = ((N *ᵥ x) i : L) / (π : L)^(j+1) by
      rw [pow_succ, ← div_div, div_eq_mul_inv (↑((N *ᵥ x) i) : L), inv_pow]
      rw [mul_comm ((π : L)^j)⁻¹]]
    exact fraction_integral_iff_dvd π ((N *ᵥ x) i) hn (j+1)
  have hTop : firstWittLineIntegral w (π : L) := (hTest _).2 fun i => by
    rw [mul_comm, mul_div_cancel_right₀ _ hn]
    exact ((N *ᵥ x) i).property
  have hBot : ¬ firstWittLineIntegral w ((π : L)⁻¹ ^ 2) := fun h => hBottom ((hCut 2).1 h)
  obtain ⟨b₀, k, hb, hk, hw⟩ := unitaryIwasawaWithFullIntegralGroup σ hσσ hσv 3 w⁻¹
  let b : upperTriangularUnitary σ 3 := ⟨b₀, hb⟩
  obtain ⟨r, hr, hrCases⟩ := wittProbeHeightCases hσv w b k hk hw (π : L) hπ hTop hBot
  have ha : firstWittLineIntegral w (π : L)⁻¹ ↔ ∀ i, π^2 ∣ (N *ᵥ x) i := by
    simpa only [pow_one] using hCut 1
  have hb' : firstWittLineIntegral w 1 ↔ ∀ i, π ∣ (N *ᵥ x) i := by
    simpa only [Nat.zero_add, pow_zero, pow_one] using hCut 0
  refine ⟨b, k, hk, hw, ?_⟩
  rw [hr]
  congr 2
  rcases hrCases with ⟨hr', h2⟩ | ⟨hr', hn2, h1⟩ | ⟨hr', hn1⟩
  · simp [hr', completedProbeHeight, ha.1 h2, ProbeHeight.exponent]
  · simp [hr', completedProbeHeight, mt ha.2 hn2, hb'.1 h1, ProbeHeight.exponent]
  · have hn2 : ¬ ∀ i, π^2 ∣ (N *ᵥ x) i := fun h => hn1 (hb'.2 fun i =>
      dvd_trans (dvd_pow_self π (by decide : (2 : ℕ) ≠ 0)) (h i))
    simp [hr', completedProbeHeight, hn2, mt hb'.2 hn1, ProbeHeight.exponent]

#print axioms wittReferenceLineIntegral_iff
#print axioms wittBorelHeight_of_numerator

end

end K124.UnitaryNeighbors
