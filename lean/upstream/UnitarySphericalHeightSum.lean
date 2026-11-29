import UnitaryWittProbeHeightCases
import UnitaryProbeHeightCounts

/-! Compare the three lattice heights with values of the normalized spherical function. -/

namespace K124.UnitaryNeighbors

open Formalism.UG GlobalTheory.SatakeWeyl
open scoped BigOperators

noncomputable section

variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
variable {σ : L →+* L}

/-- The first diagonal in the Borel factor determines the value on an inverse
representative, in the normalization of `IsSphericalU`. -/
theorem sphericalValue_of_borelHeight (q : ℕ) (α : Fin 1 → ℂ) (φ : GU σ 3 → ℂ)
    (hφ : IsSphericalU q α φ) (hOne : φ 1 = 1) (g : GU σ 3)
    (b : upperTriangularUnitary σ 3) (k : GU σ 3) (hk : k ∈ KU σ 3)
    (hg : g⁻¹ = b.val * k) (r : ℤ)
    (hv : Valued.v (mat b.val 0 0) = WithZero.exp (-r)) :
    φ g⁻¹ = α 0 ^ r * (q : ℂ) ^ (-r * 2) := by
  have hd : mat b.val 0 0 ≠ 0 := (unitaryBorelDiagonal (0 : Fin 3) b).ne_zero
  have hOrd : ordL (mat b.val 0 0) = r := by
    rw [Formalism.UG.P.fSatake_v_eq hd] at hv
    have hNeg := Multiplicative.ofAdd.injective (WithZero.coe_injective hv)
    exact neg_injective hNeg
  have hB := hφ b.val 1 k b.property hk
  rw [mul_one, hOne, mul_one, ← hg] at hB
  rw [hB]
  unfold chiDeltaU
  rw [Fin.prod_univ_one]
  simp only [Fin.val_zero, Nat.zero_lt_succ, dite_true]
  change α 0 ^ ordL (mat b.val 0 0) * (q : ℂ) ^ (-ordL (mat b.val 0 0) * (3 - 1 - 0)) = _
  norm_num [hOrd]

def ProbeHeight.exponent : ProbeHeight → ℤ
  | .minusOne => -1
  | .zero => 0
  | .plusOne => 1

/-- Given the Borel factors at the reps and their certified height counts, the
spherical sum is the distance-two eigenvalue polynomial. -/
theorem sphericalSum_of_probeHeightCounts {I : Type*} [Fintype I]
    (q : ℕ) (hq₁ : 1 ≤ q) (hq : (q : ℂ) ≠ 0)
    (α : Fin 1 → ℂ) (φ : GU σ 3 → ℂ) (hφ : IsSphericalU q α φ) (hOne : φ 1 = 1)
    (g : I → GU σ 3) (height : I → ProbeHeight)
    (hb : ∀ i, ∃ (b : upperTriangularUnitary σ 3) (k : GU σ 3), k ∈ KU σ 3 ∧
      (g i)⁻¹ = b.val * k ∧ Valued.v (mat b.val 0 0) = WithZero.exp (-(height i).exponent))
    (hMinus : heightCount height .minusOne = 1) (hZero : heightCount height .zero = q - 1)
    (hPlus : heightCount height .plusOne = q^4) :
    (∑ i, φ (g i)⁻¹) = (q : ℂ)^2 * (α 0 + (α 0)⁻¹) + (q - 1 : ℂ) := by
  have hValue (i : I) : φ (g i)⁻¹ = match height i with
    | .minusOne => (q : ℂ)^2 * (α 0)⁻¹
    | .zero => 1
    | .plusOne => ((q : ℂ)^2)⁻¹ * ((α 0)⁻¹)⁻¹ := by
    obtain ⟨b, k, hk, hg, hv⟩ := hb i
    rw [sphericalValue_of_borelHeight q α φ hφ hOne (g i) b k hk hg _ hv]
    cases hi : height i <;> norm_num [ProbeHeight.exponent, zpow_neg, mul_comm]
  have hSum := heightSum_eq_inertPolynomial q hq₁ hq ((α 0)⁻¹) height hMinus hZero hPlus
  simp only [inv_inv, add_comm ((α 0)⁻¹) (α 0)] at hSum
  refine Eq.trans ?_ hSum
  apply Finset.sum_congr rfl
  intro i _
  cases hi : height i <;> simpa only [hi, inv_inv] using hValue i

#print axioms sphericalValue_of_borelHeight
#print axioms sphericalSum_of_probeHeightCounts

end

end K124.UnitaryNeighbors
