import RankThreeSatakeDeterminant62
import RankThreeInverseTrace
import Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.ClozelCohomology.ContinuousEntryPairings.IsPairingOfIsAutCsd
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Algebra.BigOperators.Ring.Multiset

namespace K124

open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
  GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af
  UpperTheory.V.Z.J UpperTheory.V.SmallClassNumbers Polynomial

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

private theorem inversionFixedTriple {F : Type} [Field F] [CharZero F]
    (B : Multiset Fˣ) (hCard : B.card = 3) (hProd : B.prod = 1)
    (hInv : B.map (·⁻¹) = B) : ∃ z : Fˣ, B = {z, 1, z⁻¹} := by
  let f (a : Fˣ) : F := 1 - (a : F)
  have hInvProd : (Multiset.map (fun a : Fˣ => ((a⁻¹ : Fˣ) : F)) B).prod = 1 := by
    calc
      _ = ((B.map (·⁻¹)).map (Units.coeHom F)).prod := by
        rw [Multiset.map_map] <;> rfl
      _ = 1 := by rw [hInv, ← (Units.coeHom F).map_multiset_prod B, hProd, map_one]
  have hEq : (B.map f).prod = (B.map fun a : Fˣ => f a⁻¹).prod := by
    simpa only [Multiset.map_map, Function.comp_def] using
      (congrArg (fun s : Multiset Fˣ => (s.map f).prod) hInv).symm
  have hNeg : (B.map fun a : Fˣ => f a⁻¹).prod = -(B.map f).prod := by
    calc
      _ = (B.map fun a : Fˣ => -((a⁻¹ : Fˣ) : F) * f a).prod := by
        apply congrArg Multiset.prod
        refine Multiset.map_congr rfl fun a _ => ?_
        simp only [f, Units.val_inv_eq_inv_val]
        field_simp [a.ne_zero] <;> ring
      _ = _ := by
        rw [Multiset.prod_map_mul,
          show (B.map fun a : Fˣ => -((a⁻¹ : Fˣ) : F)) =
            (B.map fun a : Fˣ => ((a⁻¹ : Fˣ) : F)).map Neg.neg by rw [Multiset.map_map] <;> rfl,
          Multiset.prod_map_neg, Multiset.card_map, hCard, hInvProd]
        ring
  have hZero : (B.map f).prod = 0 := by
    have he := hEq.trans hNeg
    have hs : (2 : F) * (B.map f).prod = 0 := by linear_combination he
    exact (mul_eq_zero.mp hs).resolve_left two_ne_zero
  have hOne : (1 : Fˣ) ∈ B := by
    obtain ⟨a, ha, hf⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hZero)
    change 1 - (a : F) = 0 at hf
    have ha1 : a = 1 := Units.ext (sub_eq_zero.mp hf).symm
    simpa only [ha1] using ha
  obtain ⟨R, hR⟩ := Multiset.exists_cons_of_mem hOne
  have hRCard : R.card = 2 := by rw [hR, Multiset.card_cons] at hCard; omega
  obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.mp hRCard
  have hp : a * b = 1 := by simpa [hR, hab] using hProd
  have hb : b = a⁻¹ := by
    calc
      b = a⁻¹ * (a * b) := by group
      _ = a⁻¹ := by rw [hp, mul_one]
  refine ⟨a, ?_⟩
  rw [hR, hab, hb]
  exact Multiset.cons_swap _ _ _

/-- Conjugate self-duality makes the Satake multiset reciprocal at a
place fixed by the automorphism of the auxiliary field. -/
theorem rankThreeSatakeInvariantUnderInv62
    {K : Type} [Field K] [NumberField K] [IsCMField K]
    (π : CuspSub K 3) (hDual : GlobalTheory.ContraPair.DualIsConj π)
    (w : HeightOneSpectrum (𝓞 K)) (hFixed : UpperTheory.V.Af.Bc.cPl w = w)
    (B : Multiset ℂˣ) (hB : (CG.mk π).HasSat w B) : B.map (·⁻¹) = B := by
  let P : UpperTheory.V.Af.Hypotheses' :=
    (UpperTheory.V.HV.DescentVanishingReductions.published_hypotheses_from_patching_alt
      UpperTheory.V.SmallClassNumbers.litN UpperTheory.V.Z.Tf.SR.descWeak).toClassicalTheorems
  have hCsd : π.IsCsd := GlobalTheory.CsdBack.isCsd_of_paired
    P.litN.aut.fin K 3 π (P.litN.aut.gk K 3 π) hDual
  have hB' : (CG.mk π).HasSat (UpperTheory.V.Af.Bc.cPl w) B := hFixed.symm ▸ hB
  exact CG.HasSat.unique ((UpperTheory.satake_parameters_complex_conjugate K w).1 3 π hCsd B hB') hB

/-- The actual cuspidal representation of a rank-three witness has a
reciprocal triple at the conjugation-fixed place and the same
parameter for geometric and arithmetic trace. -/
theorem rankThreeTraceAtConjugationFixedPlace62
    {K Ω : Type} [Field K] [NumberField K] [IsCMField K]
    [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (hClass : classNumber K = 1)
    (ι : Qbar ℓ ≃+* ℂ) (ρ : G K Ω →* GL (Fin 3) (Qbar ℓ))
    (h : Adm3U_s ι 62 2 ρ)
    (w : HeightOneSpectrum (𝓞 K)) (hFixed : UpperTheory.V.Af.Bc.cPl w = w)
    (hℓ : (ℓ : 𝓞 K) ∉ w.asIdeal) (A : ValuationSubring Ω) (hA : IsPlaceOver A w)
    (σ : G K Ω) (hσ : IsFrob A (normV w) σ) :
    ∃ (π : CuspSub K 3) (z : ℂˣ),
      GlobalTheory.ContraPair.DualIsConj π ∧
      (∀ τ, π.HasInfChar τ ({(62 : ℂ), 0, -62} : Multiset ℂ)) ∧
      (∀ v : HeightOneSpectrum (𝓞 K), ∃ B, (CG.mk π).HasSat v B) ∧
      (CG.mk π).HasSat w ({z, 1, z⁻¹} : Multiset ℂˣ) ∧
      ι (ρ σ).val.trace = (z : ℂ) + 1 + (↑(z⁻¹) : ℂ) := by
  obtain ⟨π, hDual, hInf, hSat, hFrob⟩ :=
    rankThreeCuspidalPacketDataWithDeterminant62 hℓ2 hClass ι ρ h
  obtain ⟨B, hB⟩ := hSat w
  obtain ⟨hCard, hProd, hEig⟩ := hFrob w hℓ B hB
  obtain ⟨z, rfl⟩ := inversionFixedTriple B hCard hProd (rankThreeSatakeInvariantUnderInv62 π hDual w hFixed B hB)
  refine ⟨π, z, hDual, hInf, hSat, hB, ?_⟩
  let F := Qbar ℓ
  let zₗ : Fˣ := Units.map ι.symm.toRingHom.toMonoidHom z
  have hz : ι (zₗ : F) = (z : ℂ) := ι.apply_symm_apply _
  have hzi : ι (↑(zₗ⁻¹) : F) = (↑(z⁻¹) : ℂ) := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, hz, Units.val_inv_eq_inv_val]
  have hq : (normV w : F) ≠ 0 := Nat.cast_ne_zero.mpr (zero_lt_one.trans
    (NumberField.HeightOneSpectrum.one_lt_absNorm w)).ne'
  have hcyc : ((cycBar K Ω ℓ σ : Fˣ) : F) = (normV w : F) := by
    change algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)
      (((ReciprocityTheory.Gal.cycZ K Ω ℓ σ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) : ℚ_[ℓ]) = _
    rw [ReciprocityTheory.Gal.cycZ_of_isFrob hℓ hA hσ]
    simp
  have hScale := (hEig A hA).2 σ hσ
  rw [tw_val, MonoidHom.inv_apply, map_inv (cycBar K Ω ℓ), inv_inv, hcyc, map_inv ρ] at hScale
  have hF : (((normV w : F) • ((ρ σ)⁻¹).val).charpoly) =
      (X - C ((normV w : F) * (zₗ : F))) * (X - C (normV w : F)) *
        (X - C ((normV w : F) * (↑(zₗ⁻¹) : F))) := by
    apply Polynomial.map_injective ι.toRingHom ι.injective
    rw [hScale]
    simp only [algSat, show (((3 : ℕ) : ℝ) - 1) / 2 = 1 by norm_num,
      Real.rpow_one, Complex.ofReal_natCast]
    simp [hz, hzi, mul_assoc]
  rw [rankThreeArithmeticTraceOfScaledReciprocalRoots (ρ σ) (normV w : F) hq zₗ hF,
    map_add, map_add, map_one, hz, hzi]

#print axioms rankThreeSatakeInvariantUnderInv62
#print axioms rankThreeTraceAtConjugationFixedPlace62

end K124
