import NewformAttachmentAtProbe
import TypeIIActualFrobenius
import Development.AutomorphicArithmetic.AutomorphicVarieties.SmallClassNumbers.CorGKOf
import Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ThresholdArguments.DenseThresholdCases.BrAutNew
import Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.KatoQuadraticCharacters.NewformTwistNorms.AutomorphicNewformOfHyp
import Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.KatoQuadraticCharacters.NewformTwistNorms.NewformOfAdmissibleTwist

namespace K124

open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
  GlobalTheory.GalOfCusp GlobalTheory.HeckeGal GlobalTheory.CuspRep
  UpperTheory.V UpperTheory.V.Af Formalism.MainNotions.N Formalism.L2.Host Polynomial

open private semisimpleOfIrreducible from TypeIIActualFrobenius
open private GlobalTheory.Ord2.AutNewformCopy.charpoly_smul GlobalTheory.Ord2.AutNewformCopy.ss_tw from
  Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.KatoQuadraticCharacters.NewformTwistNorms.AutomorphicNewformOfHyp
open private UpperTheory.V.Af.NewformAutomorphy.ev_not_mem from
  Development.AutomorphicArithmetic.AutomorphicVarieties.AutomorphicForms.TemperedLocalComponents.NewformAut

set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

private theorem quadraticHeckeExpoEqZero (χ : HChar ℚ) (hχ : χ.OrderDvd 2) (v : InfinitePlace ℚ) :
    TR.expo χ v = 0 := by
  have he : χ * χ = 1 := by simpa only [HChar.OrderDvd, pow_two] using hχ
  have h := TR.expo_mul χ χ v
  rw [he, TR.expo_one] at h
  linear_combination -(1 / 2 : ℂ) * h

private theorem frobEigOfFiniteHeckeTwist
    {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] {ℓ : ℕ} [Fact ℓ.Prime]
    (ι : Qbar ℓ ≃+* ℂ) (W : G ℚ Ω →* GL (Fin 2) (Qbar ℓ)) (η : G ℚ Ω →* (Qbar ℓ)ˣ)
    (art : Neutral.B1.Ideles ℚ →* Gab ℚ Ω) (ha : IsGlobalArtin art)
    (χ : HChar ℚ) (hχ : IsLAdicOf art ι χ 0 η)
    (w : HeightOneSpectrum (𝓞 ℚ)) (hUnr : ∀ (A : ValuationSubring Ω), IsPlaceOver A w →
      ∀ s ∈ Ine (F := ℚ) A, η s = 1) (hχw : χ.UnrAt w)
    (B : Multiset ℂˣ) (hB : FrobEig ι W w (algSat 2 (normV w) B)) :
    FrobEig ι (tw W η) w (algSat 2 (normV w) (B.map (· * χ.val w))) := by
  intro A hA
  obtain ⟨hI, hF⟩ := hB A hA
  refine ⟨fun s hs => ?_, fun g hg => ?_⟩
  · apply Units.ext
    rw [tw_val, hI s hs, hUnr A hA s hs, Units.val_one, one_smul] <;> rfl
  · have hVal := congrArg ι (hχ.frob_unr ha (Or.inr rfl) hχw hA hg)
    rw [map_inv₀, ι.apply_symm_apply] at hVal
    have hGeom : ι.toRingHom ((η g⁻¹ : (Qbar ℓ)ˣ) : Qbar ℓ) = (χ.val w : ℂ) := by
      change ι ((η g⁻¹ : (Qbar ℓ)ˣ) : Qbar ℓ) = (χ.val w : ℂ)
      rw [map_inv, Units.val_inv_eq_inv_val, map_inv₀, hVal, inv_inv]
    rw [tw_val, GlobalTheory.Ord2.AutNewformCopy.charpoly_smul ι.toRingHom _ _ (η g⁻¹).ne_zero _ (hF g hg), hGeom]
    let scale : ℂ := (((normV w : ℝ) ^ ((((2 : ℕ) : ℝ) - 1) / 2) : ℝ) : ℂ)
    have hSatake (Bs : Multiset ℂˣ) :
        algSat 2 (normV w) Bs = Bs.map (fun b : ℂˣ => scale * (b : ℂ)) := by
      unfold algSat
      change Multiset.map (fun x : ℂ => scale * x)
        (Bs.bind fun b : ℂˣ => ({(b : ℂ)} : Multiset ℂ)) = _
      simp only [Multiset.bind_singleton, Multiset.map_map, Function.comp_def]
    simp only [hSatake, Multiset.map_map, Function.comp_def, Units.val_mul]
    apply congrArg Multiset.prod
    apply Multiset.map_congr rfl
    intro x _
    apply congrArg (fun u : ℂ => X - C u)
    ring

private theorem classicalAttachmentOfCuspidalAttachment
    (repNew : Br.RepNewAE)
    {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] {ℓ : ℕ} [Fact ℓ.Prime]
    (ι : Qbar ℓ ≃+* ℂ) (e : ℕ) (he : 1 ≤ e)
    (V : G ℚ Ω →* GL (Fin 2) (Qbar ℓ)) (π : TR.CuspSub ℚ 2) (hV : AttR ι V π)
    (hInf : ∀ v, π.HasInfChar v {1 / 2 + (e : ℂ), 3 / 2 - (↑(2 * e + 1) : ℂ) + (e : ℂ)}) :
    ∃ g : Newform (2 * e + 1), g.Att ι (tw V (cycBar ℚ Ω ℓ ^ (-(e : ℤ)))) := by
  obtain ⟨g, hg⟩ := repNew (2 * e + 1) (by omega) (e : ℤ) π (by simpa only [Int.cast_natCast] using hInf)
  refine ⟨g, GlobalTheory.Ord2.AutNewformCopy.ss_tw _ _ hV.1, ?_⟩
  filter_upwards [hg, hV.2, eventually_not_mem ℚ ℓ] with w ⟨B, hB, hPoly⟩ ⟨B', hB', hF⟩ hℓ A hA
  have hEq : B' = B := hB'.unique hB
  rw [hEq] at hF
  obtain ⟨hUnr, hFrob⟩ := hF A hA
  refine ⟨fun s hs => ?_, fun σ hσ => ?_⟩
  · have hCy : cycBar ℚ Ω ℓ s = 1 := by
      simp only [cycBar, MonoidHom.comp_apply, GlobalTheory.WeilDeligne.cycZ_of_mem_Ine hA hℓ hs, map_one]
    apply Units.ext
    rw [tw_val, hUnr s hs]
    simp [MonoidHom.zpow_apply, hCy]
  · have hCy : (cycBar ℚ Ω ℓ σ : Qbar ℓ) = (normV w : Qbar ℓ) := by
      change algebraMap ℚ_[ℓ] (Qbar ℓ) (PadicInt.Coe.ringHom ((cycZ ℚ Ω ℓ σ : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) = _
      rw [cycZ_of_isFrob hℓ hA hσ, map_natCast, map_natCast]
    have hTw : (cycBar ℚ Ω ℓ ^ (-(e : ℤ))) σ⁻¹ = cycBar ℚ Ω ℓ σ ^ e := by
      rw [MonoidHom.zpow_apply, map_inv, zpow_neg, inv_zpow, inv_inv, zpow_natCast]
    rw [tw_val, GlobalTheory.Ord2.AutNewformCopy.charpoly_smul ι.toRingHom _ _
      ((cycBar ℚ Ω ℓ ^ (-(e : ℤ))) σ⁻¹).ne_zero _ (hFrob σ hσ), hTw,
      Units.val_pow_eq_pow_val, hCy, map_pow, map_natCast]
    simpa only [zpow_natCast] using hPoly

/-- A quadratic twist of the actual attached rank-two representation
again has an actual attached newform with the same weight. -/
theorem newformExistsForQuadraticTwist
    {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {ℓ : ℕ} [Fact ℓ.Prime]
    (ι : Qbar ℓ ≃+* ℂ) (e : ℕ) (he : 1 ≤ e)
    (f : Newform (2 * e + 1)) (W : G ℚ Ω →* GL (Fin 2) (Qbar ℓ)) (hIrr : IsIrr W)
    (hAtt : f.Att ι (tw W (cycBar ℚ Ω ℓ ^ (-(e : ℤ)))))
    (η : G ℚ Ω →* (Qbar ℓ)ˣ) (M : ℕ) (hM : 1 ≤ M) (hη : KillsMu M η) (hSq : ∀ s, η s ^ 2 = 1) :
    ∃ g : Newform (2 * e + 1), g.Att ι (tw (tw W η) (cycBar ℚ Ω ℓ ^ (-(e : ℤ)))) := by
  let H : HypothesesH' := UpperTheory.V.HV.DescentVanishingReductions.published_hypotheses_from_patching_alt
    UpperTheory.V.SmallClassNumbers.litN UpperTheory.V.Z.Tf.SR.descWeak
  obtain ⟨π, hπ, hInf, _⟩ := newformUntwistedAttachment H.toClassicalTheorems.newform ι e he f W
    (semisimpleOfIrreducible W hIrr) hAtt
    ((UpperTheory.V.Af.Rn.evPl.2 f.M f.pos).and (eventually_not_mem ℚ ℓ))
  obtain ⟨a, ha⟩ := H.litN.aut.art ℚ Ω
  have hηc : Continuous η := GlobalTheory.Ord2.TwNewform.cont_kills hM hη
  have hη₂ : η ^ (2 : ℕ) = 1 := MonoidHom.ext fun s => by simpa only [MonoidHom.pow_apply, MonoidHom.one_apply] using hSq s
  obtain ⟨χ, ⟨hχ₂, hχ⟩, _⟩ := exists_unique_hchar_of_finite_order ha ι η hηc (by decide : 0 < (2 : ℕ)) hη₂
  have hITw : IsIrr (tw W η) := (UpperTheory.isIrr_twist_and_repIso_of_twist_repIso _ _ 2 η).1 W hIrr
  have hTw : AttR ι (tw W η) (π.twist χ) := by
    refine ⟨semisimpleOfIrreducible _ hITw, ?_⟩
    have hM₀ : M ≠ 0 := by omega
    filter_upwards [hπ.2, UpperTheory.V.Af.NewformAutomorphy.ev_not_mem M hM₀] with w ⟨B, hB, hF⟩ hw
    have hU (A : ValuationSubring Ω) (hA : IsPlaceOver A w) (s : G ℚ Ω) (hs : s ∈ Ine (F := ℚ) A) : η s = 1 :=
      hη s (UpperTheory.inertia_fixes_roots_of_unity_prime_to_residue_char ℚ Ω w A hA M hw s hs)
    obtain ⟨A, hA⟩ := exists_isPlaceOver Ω w
    have hχw := (hχ.unr_iff ha (Or.inr rfl) hA).1 (hU A hA)
    exact ⟨B.map (· * χ.val w), hB.twist hχw, frobEigOfFiniteHeckeTwist ι W η a ha χ hχ w hU hχw B hF⟩
  have hInfTw (v : InfinitePlace ℚ) : (π.twist χ).HasInfChar v
      {1 / 2 + (e : ℂ), 3 / 2 - (↑(2 * e + 1) : ℂ) + (e : ℂ)} := by
    simpa [quadraticHeckeExpoEqZero χ hχ₂ v] using (hInf v).twist χ
  exact classicalAttachmentOfCuspidalAttachment
    (Br.repNewAE_of_printsH_of_repEig H (Br.repEig_of_printsH_of_hermEx H Br.hermEx)) ι e he _ _ hTw hInfTw

#print axioms newformExistsForQuadraticTwist

end K124
