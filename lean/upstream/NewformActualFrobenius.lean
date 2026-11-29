import NewformAttachmentAtProbe
import Development.AutomorphicArithmetic.AutomorphicVarieties.AutomorphicForms.LevelIso
import Development.AutomorphicArithmetic.AutomorphicVarieties.AutomorphicForms.TemperedLocalComponents.SelfDualQ
import Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ThresholdArguments.DenseThresholdCases.TIsoOfFrob
import Development.AutomorphicArithmetic.AutomorphicVarieties.AutomorphicForms.HermitianTwists.EvPl
import Development.AutomorphicArithmetic.AutomorphicVarieties.SmallClassNumbers.CorGKOf

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

namespace K124

open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
  Formalism.MainNotions.N Formalism.L2.Host
  GlobalTheory.CuspRep GlobalTheory.GalOfCusp GlobalTheory.HeckeGal
  UpperTheory.V UpperTheory.V.Af UpperTheory.V.SmallClassNumbers Polynomial

open private exists_hchar sat_stable hasSat_invT exDual isTwistOf_twist from
  Development.AutomorphicArithmetic.AutomorphicVarieties.AutomorphicForms.TemperedLocalComponents.SelfDualQ
open private regularFromNewformInfChar from NewformAttachmentAtProbe

/-- Polarization of the rational automorphic attachment via the determinant.
The proof uses the Artin, duality and multiplicity-one inputs of the
recompiled upstream pointwise argument. -/
private theorem rationalAttachmentPolarized
    (P : Hypotheses')
    {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (ι : Qbar ℓ ≃+* ℂ)
    (W : G ℚ Ω →* GL (Fin 2) (Qbar ℓ)) (π : TR.CuspSub ℚ 2)
    (hDet : IsCycWt ℓ 0 (Matrix.GeneralLinearGroup.det.comp W)) (hAtt : AttR ι W π) :
    ∃ χ : HChar ℚ, π.Polarized χ := by
  let θ := Matrix.GeneralLinearGroup.det.comp W
  obtain ⟨J, hJ⟩ := rankTwoAlternatingUnit (Qbar ℓ)
  have hDual : DualTw W θ := ⟨J, fun s => hJ (W s).val⟩
  obtain ⟨art, ha⟩ := P.litN.aut.art ℚ Ω
  obtain ⟨χ, _, _, hχ⟩ := exists_hchar ha ι (show IsCycWt ℓ 0 θ from hDet) ((2 : ℤ) - 1)
  refine ⟨χ, ⟨fun v v' => by rw [Subsingleton.elim v v'], ?_⟩⟩
  obtain ⟨π₁, h₁⟩ := exDual ℚ 2 π
  obtain ⟨B, hl, hr, hf, hc, hX⟩ := P.gkR ℚ 2 π
  refine isSelfDualBy_of_iso B hl hr hf hc hX h₁ (isTwistOf_twist π₁ χ)
    (P.smoR ℚ 2 one_le_two _ _ ?_)
  filter_upwards [hAtt.2, eventually_not_mem ℚ ℓ,
    (GlobalTheory.Mem.UnrAe.unr_ae_and_level ℚ χ).1] with w ⟨S, hS, hE⟩ hw hu
  exact ⟨S, hS, sat_stable hDual ha hχ hw hu hE ▸ (hasSat_invT h₁ hS).twist hu⟩

/-- At every good rational place the attached newform gives the actual
geometric Frobenius polynomial. The original cofinite attachment identifies
the witness with the Galois representation supplied by the audited
rank-two theorem. -/
theorem newformFrobeniusAtGoodPlace
    {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (ι : Qbar ℓ ≃+* ℂ) (e : ℕ) (he : 1 ≤ e)
    (f : Newform (2 * e + 1)) (W : G ℚ Ω →* GL (Fin 2) (Qbar ℓ))
    (hCont : Continuous W) (hSS : IsSSRep W)
    (hDet : IsCycWt ℓ 0 (Matrix.GeneralLinearGroup.det.comp W))
    (hAtt : f.Att ι (tw W (cycBar ℚ Ω ℓ ^ (-(e : ℤ)))))
    (w : HeightOneSpectrum (𝓞 ℚ)) (hGood : ¬ normV w ∣ f.M)
    (hAway : (ℓ : 𝓞 ℚ) ∉ w.asIdeal) :
    ∃ B : Multiset ℂ, FrobEig ι W w B ∧
      (B.map fun b => X - C ((normV w : ℂ) ^ e * b)).prod = f.heckePoly (normV w) := by
  let P : Hypotheses' :=
    (UpperTheory.V.HV.DescentVanishingReductions.published_hypotheses_from_patching_alt
      UpperTheory.V.SmallClassNumbers.litN UpperTheory.V.Z.Tf.SR.descWeak).toClassicalTheorems
  obtain ⟨π, hW, hInf, hSat⟩ := newformUntwistedAttachment P.newform ι e he f W hSS hAtt
    ((UpperTheory.V.Af.Rn.evPl.2 f.M f.pos).and (eventually_not_mem ℚ ℓ))
  obtain ⟨χ, hPol⟩ := rationalAttachmentPolarized P ι W π hDet hW
  let : Fact ((2 : ℕ) = 2) := ⟨rfl⟩
  obtain ⟨R, _, _, hR⟩ := P.galR ℚ Ω ℓ ι 2 one_le_two π χ
    (regularFromNewformInfChar π e he hInf) hPol
  have hIso : RepIso R W := by
    refine iso_of_frobenius_of_printed_results P ℚ Ω ℓ ι 2 R W hR.cont hCont hR.ss hSS ?_
    filter_upwards [hW.2, eventually_not_mem ℚ ℓ] with v ⟨B, hB, hFrob⟩ hv
    exact ⟨_, hR.frob v hv B hB, hFrob⟩
  obtain ⟨B, hB, hPoly⟩ := hSat w hGood
  exact ⟨algSat 2 (normV w) B, (hR.frob w hAway B hB).of_iso hIso, hPoly⟩

#print axioms newformFrobeniusAtGoodPlace

end K124
