import RankThreeDeterminant62
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

namespace K124

open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
  GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Z.J Polynomial
open scoped Matrix

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

private theorem splitCharpolyThreeDeterminant {F : Type} [Field F]
    (A : Matrix (Fin 3) (Fin 3) F) (S : Multiset F)
    (h : A.charpoly = (S.map fun x => X - C x).prod) :
    S.card = 3 ∧ A.det = S.prod := by
  have hd := congrArg natDegree h
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, natDegree_multiset_prod_X_sub_C_eq_card] at hd
  have hEval : (-A).det = (S.map fun x => -x).prod := by
    have he := congrArg (eval (0 : F)) h
    rw [Matrix.eval_charpoly, eval_multiset_prod, Multiset.map_map] at he
    simpa [Matrix.smul_one_eq_diagonal] using he
  rw [Matrix.det_neg, Fintype.card_fin, Multiset.prod_map_neg, ← hd] at hEval
  exact ⟨hd.symm, mul_left_cancel₀ (pow_ne_zero _ (by simp)) hEval⟩

private theorem prodOfScaledMultiset {F : Type} [Field F] (c : F) (S : Multiset F) :
    (S.map fun x => c * x).prod = c ^ S.card * S.prod := by
  induction S using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    rw [ih, pow_succ]
    ac_rfl

/-- At a finite unramified comparison place, a trivial normalized
Galois determinant gives product one for the complex Satake roots. -/
theorem rankThreeSatakeProductEqOneOfFrobEig
    {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (ι : Qbar ℓ ≃+* ℂ)
    (ρ : G K Ω →* GL (Fin 3) (Qbar ℓ))
    (hDet : ∀ s, Matrix.GeneralLinearGroup.det (ρ s) = 1)
    (w : HeightOneSpectrum (𝓞 K)) (hℓ : (ℓ : 𝓞 K) ∉ w.asIdeal)
    (B : Multiset ℂˣ) (hEig : FrobEig ι (tw ρ (cycBar K Ω ℓ)⁻¹) w (algSat 3 (normV w) B)) :
    B.card = 3 ∧ B.prod = 1 := by
  obtain ⟨A, hA⟩ := exists_isPlaceOver Ω w
  obtain ⟨σ, hσ⟩ := exists_isFrob hA
  have hPoly := (hEig A hA).2 σ hσ
  rw [← Matrix.charpoly_map] at hPoly
  obtain ⟨hDegree, hProduct⟩ := splitCharpolyThreeDeterminant _ _ hPoly
  let roots : Multiset ℂ := Multiset.map (fun b : ℂˣ => (b : ℂ)) B
  have hRoots : roots.card = B.card := Multiset.card_map _ _
  have hParam : algSat 3 (normV w) B =
      Multiset.map (fun b : ℂ => (normV w : ℂ) * b) roots := by
    simp only [algSat, show (((3 : ℕ) : ℝ) - 1) / 2 = 1 by norm_num, Real.rpow_one,
      Complex.ofReal_natCast]
    change Multiset.map (fun b : ℂ => (normV w : ℂ) * b)
      (B.bind fun b : ℂˣ => ({(b : ℂ)} : Multiset ℂ)) = _
    exact congrArg (Multiset.map (fun b : ℂ => (normV w : ℂ) * b))
      (Multiset.bind_singleton B (fun b : ℂˣ => (b : ℂ)))
  have hCard : B.card = 3 := by
    rw [hParam, Multiset.card_map, hRoots] at hDegree
    exact hDegree
  have hScale : (algSat 3 (normV w) B).prod = (normV w : ℂ) ^ 3 * roots.prod := by
    calc
      _ = (Multiset.map (fun b : ℂ => (normV w : ℂ) * b) roots).prod :=
        congrArg Multiset.prod hParam
      _ = (normV w : ℂ) ^ roots.card * roots.prod := prodOfScaledMultiset _ roots
      _ = _ := by rw [hRoots, hCard]
  have hcyc : ((cycBar K Ω ℓ σ : (Qbar ℓ)ˣ) : Qbar ℓ) = (normV w : Qbar ℓ) := by
    change algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)
      (((ReciprocityTheory.Gal.cycZ K Ω ℓ σ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) : ℚ_[ℓ]) = _
    rw [ReciprocityTheory.Gal.cycZ_of_isFrob hℓ hA hσ]
    simp
  have hd : ((tw ρ (cycBar K Ω ℓ)⁻¹) σ⁻¹).val.det = (normV w : Qbar ℓ) ^ 3 := by
    have he : (ρ σ⁻¹).val.det = 1 := congrArg Units.val (hDet σ⁻¹)
    rw [tw_val, Matrix.det_smul, Fintype.card_fin, MonoidHom.inv_apply, map_inv,
      inv_inv, hcyc, he, mul_one]
  let T := ((tw ρ (cycBar K Ω ℓ)⁻¹) σ⁻¹).val
  have hMapDet : (T.map ι.toRingHom).det = ι T.det := (RingHom.map_det ι.toRingHom T).symm
  change (T.map ι.toRingHom).det = _ at hProduct
  rw [hMapDet] at hProduct
  change ι (((tw ρ (cycBar K Ω ℓ)⁻¹) σ⁻¹).val.det) = _ at hProduct
  rw [hd, map_pow, map_natCast, hScale] at hProduct
  have hn : 0 < normV w := zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm w)
  have hn' : (normV w : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hone : roots.prod = 1 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hn')
    rw [← hProduct, mul_one]
  refine ⟨hCard, Units.ext ?_⟩
  calc
    _ = roots.prod := (Units.coeHom ℂ).map_multiset_prod B
    _ = 1 := hone

/-- The packet data for either auxiliary field, including determinant one
at all places where the normalized Galois Frobenius is compared. -/
theorem rankThreeCuspidalPacketDataWithDeterminant62
    {K Ω : Type} [Field K] [NumberField K] [IsCMField K]
    [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (hClass : classNumber K = 1) (ι : Qbar ℓ ≃+* ℂ)
    (ρ : G K Ω →* GL (Fin 3) (Qbar ℓ)) (h : Adm3U_s ι 62 2 ρ) :
    ∃ π : CuspSub K 3, GlobalTheory.ContraPair.DualIsConj π ∧
      (∀ τ, π.HasInfChar τ ({(62 : ℂ), 0, -62} : Multiset ℂ)) ∧
      (∀ w : HeightOneSpectrum (𝓞 K), ∃ B, (CG.mk π).HasSat w B) ∧
      ∀ w : HeightOneSpectrum (𝓞 K), (ℓ : 𝓞 K) ∉ w.asIdeal →
        ∀ B, (CG.mk π).HasSat w B → B.card = 3 ∧ B.prod = 1 ∧
          FrobEig ι (tw ρ (cycBar K Ω ℓ)⁻¹) w (algSat 3 (normV w) B) := by
  obtain ⟨π, hDual, hInf, hSat, hFrob⟩ := rankThreeCuspidalPacketData62 hℓ2 ι ρ h
  refine ⟨π, hDual, hInf, hSat, fun w hw B hB => ?_⟩
  have hEig := hFrob w hw B hB
  obtain ⟨hc, hd⟩ := rankThreeSatakeProductEqOneOfFrobEig ι ρ
    (rankThreeUntwistedDeterminantEqOne62 hClass ι ρ h) w hw B hEig
  exact ⟨hc, hd, hEig⟩

#print axioms rankThreeSatakeProductEqOneOfFrobEig
#print axioms rankThreeCuspidalPacketDataWithDeterminant62

end K124
