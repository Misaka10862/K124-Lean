import UnitaryProbeBorelHeight

/-! The three possible Iwasawa exponents of the probe from the two lattice tests. -/

namespace K124.UnitaryNeighbors

open Matrix Formalism.UG GlobalTheory.SatakeWeyl

noncomputable section

variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]

local notation "V" => (Valued.v : Valuation L (WithZero (Multiplicative ℤ)))

/-- Integrality after applying the local representative to an element of the first Witt line. -/
def firstWittLineIntegral {σ : L →+* L} (g : GU σ 3) (a : L) : Prop :=
  ∀ i, V ((mat g *ᵥ Pi.single (0 : Fin 3) a) i) ≤ 1

/-- The first diagonal of the Borel factor of the inverse representative
has one of the three exponents detected by the finite lattice tests. -/
theorem wittProbeHeightCases {σ : L →+* L}
    (hσv : ∀ x, V (σ x) = V x) (g : GU σ 3)
    (b : upperTriangularUnitary σ 3) (k : GU σ 3) (hk : k ∈ KU σ 3)
    (hg : g⁻¹ = b.val * k) (π : L) (hπ : V π = WithZero.exp (-1 : ℤ))
    (hTop : firstWittLineIntegral g π) (hBottom : ¬ firstWittLineIntegral g ((π⁻¹)^2)) :
    ∃ r : ℤ, V (mat b.val 0 0) = WithZero.exp (-r) ∧
      ((r = -1 ∧ firstWittLineIntegral g π⁻¹) ∨
       (r = 0 ∧ ¬ firstWittLineIntegral g π⁻¹ ∧ firstWittLineIntegral g 1) ∨
       (r = 1 ∧ ¬ firstWittLineIntegral g 1)) := by
  let d := unitaryBorelDiagonal (σ := σ) (n := 3) (0 : Fin 3)
  have hNonzero : V (mat b.val 0 0) ≠ 0 :=
    (Valuation.ne_zero_iff V).2 (d b).ne_zero
  let r := -WithZero.log (V (mat b.val 0 0))
  have hValue : V (mat b.val 0 0) = WithZero.exp (-r) := by
    calc
      _ = WithZero.exp (WithZero.log (V (mat b.val 0 0))) := (WithZero.exp_log hNonzero).symm
      _ = WithZero.exp (-r) := congrArg WithZero.exp (neg_neg _).symm
  have hInv : V π⁻¹ = WithZero.exp (1 : ℤ) := by
    rw [map_inv₀, hπ]
    have hProd : WithZero.exp (-1 : ℤ) * WithZero.exp (1 : ℤ) = 1 := by
      rw [← WithZero.exp_add]
      norm_num [WithZero.exp_zero]
    have hπ₀ : WithZero.exp (-1 : ℤ) ≠ 0 :=
      ne_of_gt (WithZero.zero_lt_coe _)
    calc
      _ = (WithZero.exp (-1 : ℤ))⁻¹ *
          (WithZero.exp (-1 : ℤ) * WithZero.exp (1 : ℤ)) := by rw [hProd, mul_one]
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hπ₀, one_mul]
  have hInv2 : V ((π⁻¹)^2) = WithZero.exp (2 : ℤ) := by
    rw [map_pow, hInv, pow_two, ← WithZero.exp_add] <;> norm_num
  have cut (a : L) (s : ℤ) (ha : V a = WithZero.exp (-s)) :
      firstWittLineIntegral g a ↔ r ≤ s := by
    change (∀ i, V ((mat g *ᵥ Pi.single (0 : Fin 3) a) i) ≤ 1) ↔ _
    rw [wittBorelValuationThreshold hσv g b k hk hg a, ha, hValue, WithZero.exp_le_exp]
    omega
  have cTop := cut π 1 hπ
  have cBot := cut ((π⁻¹)^2) (-2) (by simpa using hInv2)
  have cNeg := cut π⁻¹ (-1) (by simpa using hInv)
  have cZero := cut 1 0 (by rw [map_one, neg_zero, WithZero.exp_zero])
  have hL : ¬ r ≤ -2 := fun h => hBottom (cBot.mpr h)
  have hU : r ≤ 1 := cTop.mp hTop
  refine ⟨r, hValue, ?_⟩
  have hCases : r = -1 ∨ r = 0 ∨ r = 1 := by omega
  rcases hCases with hr | hr | hr
  · exact Or.inl ⟨hr, cNeg.mpr hr.le⟩
  · exact Or.inr (Or.inl ⟨hr, fun h => by have := cNeg.mp h; omega, cZero.mpr hr.le⟩)
  · exact Or.inr (Or.inr ⟨hr, fun h => by have := cZero.mp h; omega⟩)

#print axioms wittProbeHeightCases

end

end K124.UnitaryNeighbors
