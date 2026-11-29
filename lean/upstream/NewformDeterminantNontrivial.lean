import TypeIIActualFrobenius
import ClassicalProbeCharacters
import Mathlib.NumberTheory.LSeries.PrimesInAP

namespace K124

open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
  GlobalTheory.GalOfCusp UpperTheory.V.Af
open private semisimpleOfIrreducible from TypeIIActualFrobenius

/-- The determinant of the untwisted attachment realizes every unit value
of the nebentypus. A good prime in that congruence class supplies the value. -/
theorem newformDeterminantUnitValue
    {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    {ℓ e : ℕ} [Fact ℓ.Prime] (he : 1 ≤ e)
    (ι : Qbar ℓ ≃+* ℂ) (f : Newform (2 * e + 1))
    (W : G ℚ Ω →* GL (Fin 2) (Qbar ℓ)) (hCont : Continuous W) (hIrr : IsIrr W)
    (hDet : IsCycWt ℓ 0 (Matrix.GeneralLinearGroup.det.comp W))
    (hAtt : f.Att ι (tw W (cycBar ℚ Ω ℓ ^ (-(e : ℤ)))))
    (b : (ZMod f.M)ˣ) : ∃ g : G ℚ Ω, (W g).val.det = ι.symm (f.χ b.val) := by
  let : NeZero f.M := ⟨f.pos.ne'⟩
  obtain ⟨q, hq, hp, hResidue⟩ := Nat.forall_exists_prime_gt_and_eq_mod b.isUnit (max ℓ f.M)
  have hqℓ : ℓ < q := (le_max_left ℓ f.M).trans_lt hq
  have hqM : f.M < q := (le_max_right ℓ f.M).trans_lt hq
  have hGood : ¬ q ∣ f.M := fun h => (not_le_of_gt hqM) (Nat.le_of_dvd f.pos h)
  let : Fact q.Prime := ⟨hp⟩
  obtain ⟨A, hA⟩ := (UpperTheory.V.Chr.placesQ Ω).1 q hp
  obtain ⟨v, τ, hNorm, hAway, hV, hτ⟩ := rationalFrobeniusAtValuation Ω hqℓ.ne' A hA
  have hGood' : ¬ normV v ∣ f.M := by rwa [hNorm]
  have hNorm' : normV v ≠ 0 := by rw [hNorm]; exact hp.ne_zero
  have hτ' : IsFrob A (normV v) τ := by rwa [hNorm]
  have h := (newformHeckeAtProbeTrace ι he f W hCont (semisimpleOfIrreducible W hIrr)
    hDet hAtt v hGood' hAway hNorm' A hV τ hτ').2.2
  rw [hNorm, hResidue] at h
  exact ⟨τ⁻¹, h⟩

theorem weight125NewformDeterminantMinusOne
    {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    {ℓ : ℕ} [Fact ℓ.Prime]
    (ι : Qbar ℓ ≃+* ℂ) (f : Newform 125)
    (W : G ℚ Ω →* GL (Fin 2) (Qbar ℓ)) (hCont : Continuous W) (hIrr : IsIrr W)
    (hDet : IsCycWt ℓ 0 (Matrix.GeneralLinearGroup.det.comp W))
    (hAtt : f.Att ι (tw W (cycBar ℚ Ω ℓ ^ (-(62 : ℤ))))) :
    ∃ g : G ℚ Ω, (W g).val.det = -1 := by
  obtain ⟨g, hg⟩ := newformDeterminantUnitValue (e := 62) (by decide) ι f W hCont hIrr
    hDet hAtt (-1 : (ZMod f.M)ˣ)
  refine ⟨g, ?_⟩
  change (W g).val.det = ι.symm (f.χ (-1)) at hg
  rw [show f.χ (-1) = -1 from oddNewformNebentypus f (by decide), map_neg, map_one] at hg
  exact hg

#print axioms newformDeterminantUnitValue
#print axioms weight125NewformDeterminantMinusOne

end K124
