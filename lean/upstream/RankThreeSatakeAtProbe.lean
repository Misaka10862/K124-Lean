import RankThreeProbeLocal
import Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ThresholdArguments.DenseThresholdCases.KeepLevel
import Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ThresholdArguments.DenseThresholdCases.SatK

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace K124

open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual
  ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc
  Formalism.MainNotions.N Polynomial GlobalTheory.CuspRep GlobalTheory.WeilDeligne
  GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.GalOfCusp
  UpperTheory.V UpperTheory.V.Af UpperTheory.V.Keep UpperTheory.V.Z.Win

attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

private theorem rankThreeFullLevelEq {K : Type} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) :
    GlobalTheory.LFun.KGL w 3 = GlobalTheory.SplitWeil.KO (w.adicCompletion K) (Fin 3) := by
  have hO : Formalism.UG.Ov K w = (ValuativeRel.valuation (w.adicCompletion K)).integer := by
    ext x
    change Valued.v x ≤ 1 ↔ ValuativeRel.valuation (w.adicCompletion K) x ≤ 1
    rw [← (ValuativeRel.valuation (w.adicCompletion K)).vle_one_iff]
    change Valued.v x ≤ 1 ↔ Valued.v x ≤ Valued.v (1 : w.adicCompletion K)
    rw [map_one]
  change Formalism.UG.GLint (Fin 3) (Formalism.UG.Ov K w) = _
  rw [hO]
  rfl

private theorem rankThreeSphericalAway62
    (P : UpperTheory.V.Af.Hypotheses')
    {K Ω : Type} [Field K] [NumberField K] [IsCMField K]
    [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (ι : Qbar ℓ ≃+* ℂ)
    (ρ : G K Ω →* GL (Fin 3) (Qbar ℓ)) (h : UpperTheory.V.Z.J.Adm3U_s ι 62 2 ρ)
    (π : CuspSub K 3) (hReg : (CG.mk π).IsRegAlg)
    (hDual : GlobalTheory.ContraPair.DualIsConj π)
    (hAtt : AttC ι (tw ρ (cycBar K Ω ℓ)⁻¹) π)
    (w : HeightOneSpectrum (𝓞 K)) (hℓ : (ℓ : 𝓞 K) ∉ w.asIdeal)
    (A : ValuationSubring Ω) (hA : IsPlaceOver A w) :
    ∃ B : Multiset ℂˣ, (CG.mk π).HasSat w B := by
  let r := tw ρ (cycBar K Ω ℓ)⁻¹
  have hLevel : Level ℓ 2 ![(61 : ℤ), -1, -63] r := admissibleRankThreeTwistedLevel62 ι ρ h
  have hWit := h.toAdm3.aut.2 hLevel.cont
  have hPol : GlobalTheory.ContraPair.PolarizedPair π (quadChar K ^ 3) :=
    ⟨fun v => by rw [locInf_pow, quadChar_locInf], by
      rw [map_pow, compNorm_quadChar, one_pow]
      exact (GlobalTheory.ContraPair.dualIsConjBy_one π).2 hDual⟩
  obtain ⟨_, _, hWD⟩ := compatT (_root_.UpperTheory.Gal.SV.rowOf' P.litN.aut.gal)
    K Ω ℓ ι 3 (by decide) r π hLevel.cont hReg ⟨_, hPol⟩ hAtt
  obtain ⟨⟨τ, hτ⟩, hLoc⟩ := local_comp_complex_of_printed_results P K 3 π w
  obtain ⟨rc, hrc⟩ := P.exists_reciprocity_dense hA
  have hRec := _root_.UpperTheory.V.Z.Desc.W.isRecT_of_isRecT P hrc
  have hGuard := guard_of plainRec hReg hAtt hWit (Or.inl hℓ) hRec hτ
  have hWDAt := (((hWD w τ hτ).1 A hA rc hRec).1 hℓ).isWDOf hGuard.2
  have hUnr := levelTwoUnramifiedAway r hLevel.away w hℓ A hA
  let χ : Fin 3 → G K Ω →* (Qbar ℓ)ˣ := fun _ => 1
  have hχ : ∀ i, KillsMu 1 (χ i) := by
    intro i s _
    rfl
  have hDiag : IsDiagOn r (Ine (F := K) A) χ := by
    refine ⟨1, fun s hs => ?_⟩
    simp [hUnr s hs, χ]
  obtain ⟨η, a, hη, hModel, _, hIne⟩ := weil_deligne_away_of_printed_results P K Ω ℓ ι 3 1
    (by decide) r hLevel.cont w hℓ A hA χ hχ hDiag _ hWDAt
  have hChar (s : ↥(Ine (F := K) A)) : (rc (algNorm τ)).charPol (ineIncl hA s) = (X - 1) ^ 3 := by
    have hη1 (i : Fin 3) : η i s = 1 := by
      apply hη i s
      intro z hz
      have hz' : z = 1 := by simpa only [pow_one] using hz
      simp [hz']
    rw [← hModel, WD.charPol_mk, hIne, Matrix.charpoly_toLin', Matrix.charpoly_diagonal]
    simp [hη1, Finset.prod_const]
  have hSph := sphV (_root_.UpperTheory.V.Z.Win.toV' hrc) τ hGuard.2.2 3 hChar
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hSph
  have hSatLoc := satake_local_of_printed_results P K 3 w τ
  obtain ⟨B, hBLoc⟩ := hSatLoc.1 ⟨v, hv0, fun g hg => by
    simpa using hv ⟨g, rankThreeFullLevelEq w ▸ hg⟩⟩
  refine ⟨B, ?_⟩
  change GlobalTheory.LFun.HasSatGL (n := 3) (V := ↥π.V) w (π.finPart.comp (locGL K 3 w)) B
  exact (hSatLoc.2 (↥π.V) π.finPart (hLoc τ hτ) B).2 hBLoc

private theorem rankThreeCuspidalComparison62
    (P : UpperTheory.V.Af.Hypotheses')
    {K Ω : Type} [Field K] [NumberField K] [IsCMField K]
    [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (ι : Qbar ℓ ≃+* ℂ)
    (ρ : G K Ω →* GL (Fin 3) (Qbar ℓ)) (h : UpperTheory.V.Z.J.Adm3U_s ι 62 2 ρ)
    (π : CuspSub K 3) (hReg : (CG.mk π).IsRegAlg)
    (hDual : GlobalTheory.ContraPair.DualIsConj π)
    (hAtt : AttC ι (tw ρ (cycBar K Ω ℓ)⁻¹) π) :
    π ∈ SigK K ![(61 : ℤ), -1, -63] 2 ∧
      ∀ w : HeightOneSpectrum (𝓞 K), (ℓ : 𝓞 K) ∉ w.asIdeal →
        ∀ B, (CG.mk π).HasSat w B → FrobEig ι (tw ρ (cycBar K Ω ℓ)⁻¹) w (algSat 3 (normV w) B) := by
  have hLevel := admissibleRankThreeTwistedLevel62 ι ρ h
  have hWeights : StrictAnti (![(61 : ℤ), -1, -63] : Fin 3 → ℤ) := by
    refine Fin.strictAnti_iff_succ_lt.2 fun i => ?_
    fin_cases i <;> decide
  exact levelKA_alt P K 3 (by decide) _ hWeights 2 (by decide) ℓ hℓ2 Ω ι _ π hLevel
    (oddTw' _ (oddA_of_unl h.unl)) (h.toAdm3.aut.2 hLevel.cont) hReg hDual hAtt

/-- A rank-three witness of level two is spherical at a specified finite
place away from the coefficient prime, including above two. -/
theorem rankThreeSatakeAtProbe62
    (P : UpperTheory.V.Af.Hypotheses')
    {K Ω : Type} [Field K] [NumberField K] [IsCMField K]
    [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (ι : Qbar ℓ ≃+* ℂ)
    (ρ : G K Ω →* GL (Fin 3) (Qbar ℓ)) (h : UpperTheory.V.Z.J.Adm3U_s ι 62 2 ρ)
    (w : HeightOneSpectrum (𝓞 K)) (hℓ : (ℓ : 𝓞 K) ∉ w.asIdeal)
    (A : ValuationSubring Ω) (hA : IsPlaceOver A w) (σ : G K Ω) (hσ : IsFrob A (normV w) σ) :
    ∃ (π : CuspSub K 3) (B : Multiset ℂˣ),
      π ∈ SigK K ![(61 : ℤ), -1, -63] 2 ∧ (CG.mk π).HasSat w B ∧
        ι (ρ σ⁻¹).val.trace = (B.map fun b => (b : ℂ)).sum := by
  obtain ⟨π, hReg, hDual, hAtt⟩ := h.toAdm3.aut.1
  obtain ⟨hSig, hComp⟩ := rankThreeCuspidalComparison62 P hℓ2 ι ρ h π hReg hDual hAtt
  obtain ⟨B, hB⟩ := rankThreeSphericalAway62 P ι ρ h π hReg hDual hAtt w hℓ A hA
  exact ⟨π, B, hSig, hB, rankThreeGeometricTraceOfFrobEig ι ρ w hℓ A hA σ hσ B (hComp w hℓ B hB)⟩

/-- The same cuspidal representation of a rank-three witness is spherical
at every finite place, with the specified Frobenius comparison. -/
theorem rankThreeGloballySpherical62
    (P : UpperTheory.V.Af.Hypotheses')
    {K Ω : Type} [Field K] [NumberField K] [IsCMField K]
    [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (ι : Qbar ℓ ≃+* ℂ)
    (ρ : G K Ω →* GL (Fin 3) (Qbar ℓ)) (h : UpperTheory.V.Z.J.Adm3U_s ι 62 2 ρ) :
    ∃ π : CuspSub K 3, π ∈ SigK K ![(61 : ℤ), -1, -63] 2 ∧
      (∀ w : HeightOneSpectrum (𝓞 K), ∃ B, (CG.mk π).HasSat w B) ∧
      ∀ w : HeightOneSpectrum (𝓞 K), (ℓ : 𝓞 K) ∉ w.asIdeal →
        ∀ B, (CG.mk π).HasSat w B → FrobEig ι (tw ρ (cycBar K Ω ℓ)⁻¹) w (algSat 3 (normV w) B) := by
  obtain ⟨π, hReg, hDual, hAtt⟩ := h.toAdm3.aut.1
  obtain ⟨hSig, hComp⟩ := rankThreeCuspidalComparison62 P hℓ2 ι ρ h π hReg hDual hAtt
  refine ⟨π, hSig, fun w => ?_, hComp⟩
  by_cases h2 : (2 : 𝓞 K) ∈ w.asIdeal
  · have hℓ : (ℓ : 𝓞 K) ∉ w.asIdeal := by
      intro hl
      have hcop : Nat.Coprime ℓ 2 := (Nat.coprime_primes Fact.out Nat.prime_two).mpr hℓ2
      obtain ⟨a, b, hab⟩ : IsCoprime (ℓ : 𝓞 K) (2 : 𝓞 K) := Nat.Coprime.cast hcop
      exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr
        (hab ▸ w.asIdeal.add_mem (w.asIdeal.mul_mem_left a hl) (w.asIdeal.mul_mem_left b h2)))
    exact rankThreeSphericalAway62 P ι ρ h π hReg hDual hAtt w hℓ (placeOf Ω w) (isPlaceOver_placeOf Ω w)
  · exact satake_k_of_printed_results P K 3 2 π hSig.2.2 w h2

#print axioms rankThreeSatakeAtProbe62
#print axioms rankThreeGloballySpherical62

end K124
