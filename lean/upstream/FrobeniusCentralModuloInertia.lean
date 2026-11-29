import ReciprocityTheory.GaloisValuations.Global
import Mathlib.Tactic.Group

namespace K124

open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal

/-- A Frobenius lift commutes with each decomposition automorphism on
the residue field. -/
theorem frobeniusCentralModuloInertia {F Ω : Type*}
    [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
    {A : ValuationSubring Ω} {q : ℕ} {τ : G F Ω}
    (hFrob : IsFrob A q τ) {g : G F Ω} (hg : g ∈ Dec (F := F) A) :
    τ⁻¹ * g * τ * g⁻¹ ∈ Ine (F := F) A := by
  have hInv := (Dec (F := F) A).inv_mem hg
  have hConj : IsFrob A q (g * τ * g⁻¹) := by
    refine ⟨mem_Dec.mp ((Dec (F := F) A).mul_mem
      ((Dec (F := F) A).mul_mem hg (mem_Dec.mpr hFrob.1)) hInv), ?_⟩
    intro x hx
    have hy : A.valuation ((g⁻¹ : G F Ω) x) ≤ 1 :=
      (A.valuation_le_one_iff _).mpr
        ((apply_mem_iff_of_mem_Dec hInv x).mpr ((A.valuation_le_one_iff _).mp hx))
    have hExpr : (g * τ * g⁻¹) x - x ^ q =
        g (τ ((g⁻¹ : G F Ω) x) - ((g⁻¹ : G F Ω) x) ^ q) := by
      simp only [AlgEquiv.mul_apply, map_sub, map_pow, mul_inv_apply]
    rw [hExpr, valuation_apply_lt_one_iff hg]
    exact hFrob.2 _ hy
  simpa only [mul_assoc] using inv_mul_mem_Ine_of_isFrob hFrob hConj

#print axioms frobeniusCentralModuloInertia

end K124
