import TypeIIActualFrobenius
import Development.AutomorphicArithmetic.AutomorphicVarieties.BuildingsResidueChars.IsIrrTwistAndRepIsoOfTwistRepIso

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

namespace K124

open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal
  Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V.Af
open private semisimpleOfIrreducible from TypeIIActualFrobenius

private theorem quadraticTwistPreservesDet {Γ F : Type} [Group Γ] [Field F]
    (W : Γ →* GL (Fin 2) F) (κ : Γ →* Fˣ) (hκ : ∀ s, κ s ^ 2 = 1) :
    Matrix.GeneralLinearGroup.det.comp (tw W κ) = Matrix.GeneralLinearGroup.det.comp W := by
  ext s : 1
  apply Units.ext
  change (tw W κ s).val.det = (W s).val.det
  have hp : ((κ s).val : F) ^ 2 = 1 := by
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val (hκ s)
  rw [tw_val, Matrix.det_smul, Fintype.card_fin, hp, one_mul]

private theorem quadraticTwistContinuous {Γ F : Type} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [Field F] [TopologicalSpace F] [IsTopologicalRing F]
    (W : Γ →* GL (Fin 2) F) (hW : Continuous W) (κ : Γ →* Fˣ) (hκ : Continuous κ) :
    Continuous (tw W κ) := by
  have hMat : Continuous fun s => (tw W κ s).val := by
    have h := (Units.continuous_val.comp hκ).smul (Units.continuous_val.comp hW)
    change Continuous (fun s : Γ => (κ s).val • (W s).val) at h
    simpa only [tw_val] using h
  refine Units.continuous_iff.2 ⟨hMat, ?_⟩
  simpa only [Function.comp_def, map_inv] using hMat.comp continuous_inv

/-- A quadratic twist unramified at the probe is trivial on the inert
Frobenius. The newform obtained after twisting therefore gives the
original rank-two squared-Frobenius trace. -/
theorem typeIITraceOfQuadraticTwistAtInertProbe
    {K Ω : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    [Algebra K Ω] [IsScalarTower ℚ K Ω]
    {q ℓ e : ℕ} [Fact q.Prime] [Fact ℓ.Prime] (he : 1 ≤ e) (hne : q ≠ ℓ)
    (ι : Qbar ℓ ≃+* ℂ) (W : G ℚ Ω →* GL (Fin 2) (Qbar ℓ))
    (hCont : Continuous W) (hIrr : IsIrr W)
    (hDet : IsCycWt ℓ 0 (Matrix.GeneralLinearGroup.det.comp W))
    (A : ValuationSubring Ω) (hA : A.valuation (q : Ω) < 1)
    (σ : G K Ω) (hσ : IsFrob A (q ^ 2) σ)
    (κ : G ℚ Ω →* (Qbar ℓ)ˣ) (hContκ : Continuous κ) (hκ : ∀ s, κ s ^ 2 = 1)
    (hUnramκ : ∀ s ∈ Ine (F := ℚ) A, κ s = 1)
    (g : Newform (2 * e + 1)) (hAtt : g.Att ι (tw (tw W κ) (cycBar ℚ Ω ℓ ^ (-(e : ℤ)))))
    (hGood : ¬ q ∣ g.M) (hChi : (g.χ (q : ZMod g.M)) ^ 2 = 1) :
    1 + (W (σ.restrictScalars ℚ)).val.trace =
      1 + ((ι.symm (g.a q)) ^ 2 - 2 * ι.symm (g.χ (q : ZMod g.M)) * ((q : Qbar ℓ) ^ e) ^ 2) /
        ((q : Qbar ℓ) ^ e) ^ 2 := by
  obtain ⟨v, τ, hNorm, hAway, hAv, hτ⟩ := rationalFrobeniusAtValuation Ω hne A hA
  have hqPos : q ≠ 0 := (Fact.out : q.Prime).ne_zero
  have hGood' : ¬ normV v ∣ g.M := by rwa [hNorm]
  have hNorm' : normV v ≠ 0 := by rwa [hNorm]
  have hτ' : IsFrob A (normV v) τ := by rwa [hNorm]
  have hIrr' : IsIrr (tw W κ) := (UpperTheory.isIrr_twist_and_repIso_of_twist_repIso _ _ 2 κ).1 W hIrr
  have hDet' : IsCycWt ℓ 0 (Matrix.GeneralLinearGroup.det.comp (tw W κ)) := by
    rw [quadraticTwistPreservesDet W κ hκ]
    exact hDet
  obtain ⟨hU, hTrace, hD⟩ := newformHeckeAtProbeTrace ι he g (tw W κ)
    (quadraticTwistContinuous W hCont κ hContκ) (semisimpleOfIrreducible _ hIrr') hDet'
    hAtt v hGood' hAway hNorm' A hAv τ hτ'
  rw [hNorm, map_inv] at hTrace hD
  have hκσ : κ (σ.restrictScalars ℚ) = 1 :=
    (unramifiedImageOfFrobSquare hτ hσ κ hUnramκ).trans (hκ τ)
  have hEq : tw W κ (σ.restrictScalars ℚ) = W (σ.restrictScalars ℚ) := by
    change Matrix.GeneralLinearGroup.scalar (Fin 2) (κ (σ.restrictScalars ℚ)) *
      W (σ.restrictScalars ℚ) = _
    rw [hκσ, map_one, one_mul]
  have hSquare := unramifiedImageOfFrobSquare hτ hσ (tw W κ) hU
  have hChi' : (ι.symm (g.χ (q : ZMod g.M))) ^ 2 = 1 := by
    rw [← map_pow, hChi, map_one]
  have hx : (q : Qbar ℓ) ^ e ≠ 0 := pow_ne_zero _ (by exact_mod_cast hqPos)
  rw [← hEq, hSquare, Units.val_pow_eq_pow_val, traceSquareFinTwo]
  have ht := typeIITraceFromGeometricNormalization (tw W κ τ) ((q : Qbar ℓ) ^ e)
    (ι.symm (g.χ (q : ZMod g.M))) (ι.symm (g.a q)) hx hChi' hTrace hD
  calc
    _ = 1 + (tw W κ τ).val.trace ^ 2 - 2 * (tw W κ τ).val.det := by ring
    _ = _ := ht

#print axioms typeIITraceOfQuadraticTwistAtInertProbe

end K124
