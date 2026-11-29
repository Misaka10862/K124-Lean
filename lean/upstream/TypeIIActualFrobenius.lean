import NewformHeckeAtProbeTrace
import RationalProbeAtValuation
import AdmissibleClassicalTrace
import TypeIIGeometricNormalization
import FrobeniusProbeTrace

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

namespace K124

open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
  Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V.Af
open private traceConjugateFinThree from AdmissibleClassicalTrace

private theorem semisimpleOfIrreducible {Γ F : Type} [Group Γ] [Field F] {n : ℕ}
    (W : Γ →* GL (Fin n) F) (h : IsIrr W) : IsSSRep W := by
  intro U hInv
  rcases h.2.2 U le_top hInv with rfl | rfl
  · exact ⟨⊤, fun _ _ _ => Submodule.mem_top, isCompl_bot_top⟩
  · refine ⟨⊥, ?_, isCompl_top_bot⟩
    intro g v hv
    have hv0 : v = 0 := by simpa using hv
    rw [hv0, Matrix.mulVec_zero]
    exact Submodule.zero_mem _

/-- At an inert probe, the actual admissible classical witness yields the
square-Frobenius trace of its attached newform if the rational prime is good
and the nebentypus value is quadratic there. -/
theorem admissibleTypeIIActualFrob
    {K Ω : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    [Algebra K Ω] [IsScalarTower ℚ K Ω]
    {q ℓ e M : ℕ} [Fact q.Prime] [Fact ℓ.Prime] (he : 1 ≤ e) (hne : q ≠ ℓ)
    (ι : Qbar ℓ ≃+* ℂ) (ρ : G K Ω →* GL (Fin 3) (Qbar ℓ))
    (hAdm : UpperTheory.V.Z.Win.Dn.Adm2A ι e M ρ)
    (A : ValuationSubring Ω) (hA : A.valuation (q : Ω) < 1)
    (σ : G K Ω) (hσ : IsFrob A (q ^ 2) σ) :
    ∃ (W : G ℚ Ω →* GL (Fin 2) (Qbar ℓ)) (f : Newform (2 * e + 1)),
      IsIrr W ∧ f.Att ι (tw W (cycBar ℚ Ω ℓ ^ (-(e : ℤ)))) ∧
      Level ℓ M ![(e : ℤ), -(e : ℤ)] W ∧
      IsCycWt ℓ 0 (Matrix.GeneralLinearGroup.det.comp W) ∧
      (¬ q ∣ f.M → (f.χ (q : ZMod f.M)) ^ 2 = 1 →
        (ρ σ).val.trace = 1 + ((ι.symm (f.a q)) ^ 2 -
          2 * ι.symm (f.χ (q : ZMod f.M)) * ((q : Qbar ℓ) ^ e) ^ 2) /
          ((q : Qbar ℓ) ^ e) ^ 2) := by
  rcases hAdm with ⟨W, hIrr, ⟨⟨f, hAtt⟩, _⟩, hLevel, hDet, g, hg⟩
  refine ⟨W, f, hIrr, hAtt, hLevel, hDet, ?_⟩
  intro hGood hChi
  obtain ⟨v, τ, hNorm, hAway, hAv, hτ⟩ := rationalFrobeniusAtValuation Ω hne A hA
  have hqPos : q ≠ 0 := (Fact.out : q.Prime).ne_zero
  have hGood' : ¬ normV v ∣ f.M := by rwa [hNorm]
  have hNorm' : normV v ≠ 0 := by rwa [hNorm]
  have hτ' : IsFrob A (normV v) τ := by rwa [hNorm]
  obtain ⟨hU, hTrace, hD⟩ := newformHeckeAtProbeTrace ι he f W hLevel.cont
    (semisimpleOfIrreducible W hIrr) hDet hAtt v hGood' hAway hNorm' A hAv τ hτ'
  rw [hNorm, map_inv] at hTrace hD
  have hSquare := unramifiedImageOfFrobSquare hτ hσ W hU
  have hconj := congrArg Matrix.trace (hg σ)
  rw [traceConjugateFinThree] at hconj
  have hPlus : (ρ σ).val.trace = 1 + (W (σ.restrictScalars ℚ)).val.trace := by
    rw [hconj]
    simp [Matrix.trace, Fin.sum_univ_three, Fin.sum_univ_two]
    ring
  have hChi' : (ι.symm (f.χ (q : ZMod f.M))) ^ 2 = 1 := by
    rw [← map_pow, hChi, map_one]
  have hx : (q : Qbar ℓ) ^ e ≠ 0 := pow_ne_zero _ (by exact_mod_cast hqPos)
  rw [hPlus, hSquare, Units.val_pow_eq_pow_val, traceSquareFinTwo]
  have ht := typeIITraceFromGeometricNormalization (W τ) ((q : Qbar ℓ) ^ e)
    (ι.symm (f.χ (q : ZMod f.M))) (ι.symm (f.a q)) hx hChi' hTrace hD
  calc
    _ = 1 + (W τ).val.trace ^ 2 - 2 * (W τ).val.det := by ring
    _ = _ := ht

#print axioms admissibleTypeIIActualFrob

end K124
