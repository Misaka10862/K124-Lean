import RankThreeSatakeAtProbe
import Development.AutomorphicArithmetic.AutomorphicVarieties.SmallClassNumbers.CorGKOf

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

namespace K124

open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
  GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af
  UpperTheory.V.SmallClassNumbers

private theorem rankThreeInfinitesimalCharacter62 :
    infOf (![(61 : ℤ), -1, -63] : Fin 3 → ℤ) = ({(62 : ℂ), 0, -62} : Multiset ℂ) := by
  norm_num [infOf, Fin.univ_val_map, List.ofFn_succ]
  rfl

/-- The admissible rank-three witness supplies a cuspidal representation
with the global spherical data and the infinitesimal character needed
for definite unitary transfer. -/
theorem rankThreeCuspidalPacketData62
    {K Ω : Type} [Field K] [NumberField K] [IsCMField K]
    [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (ι : Qbar ℓ ≃+* ℂ)
    (ρ : G K Ω →* GL (Fin 3) (Qbar ℓ)) (h : UpperTheory.V.Z.J.Adm3U_s ι 62 2 ρ) :
    ∃ π : CuspSub K 3, GlobalTheory.ContraPair.DualIsConj π ∧
      (∀ τ, π.HasInfChar τ ({(62 : ℂ), 0, -62} : Multiset ℂ)) ∧
      (∀ w : HeightOneSpectrum (𝓞 K), ∃ B, (CG.mk π).HasSat w B) ∧
      ∀ w : HeightOneSpectrum (𝓞 K), (ℓ : 𝓞 K) ∉ w.asIdeal →
        ∀ B, (CG.mk π).HasSat w B → FrobEig ι (tw ρ (cycBar K Ω ℓ)⁻¹) w (algSat 3 (normV w) B) := by
  let P : UpperTheory.V.Af.Hypotheses' :=
    (UpperTheory.V.HV.DescentVanishingReductions.published_hypotheses_from_patching_alt
      UpperTheory.V.SmallClassNumbers.litN UpperTheory.V.Z.Tf.SR.descWeak).toClassicalTheorems
  obtain ⟨π, hSig, hSat, hFrob⟩ := rankThreeGloballySpherical62 P hℓ2 ι ρ h
  refine ⟨π, hSig.2.1, ?_, hSat, hFrob⟩
  intro τ
  rw [← rankThreeInfinitesimalCharacter62]
  exact hSig.1 τ

#print axioms rankThreeCuspidalPacketData62

end K124
