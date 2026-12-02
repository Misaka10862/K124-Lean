import CMClassNorm

open NumberField Algebra
open scoped BigOperators nonZeroDivisors Classical
noncomputable section
namespace K124
open private eq_of_le_of_absNorm from CMIdealNorm
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

variable {K : Type} [Field K] [NumberField K] (F : IntermediateField ℚ K) [IsGalois F K]

private abbrev integralAction (σ : Gal(K/F)) := RingOfIntegers.mapAlgEquiv σ

private theorem norm_as_product (x : 𝓞 K) :
    algebraMap (𝓞 F) (𝓞 K) (Algebra.intNorm (𝓞 F) (𝓞 K) x) =
      ∏ σ : Gal(K/F), integralAction F σ x := by
  apply RingOfIntegers.ext
  change algebraMap (𝓞 F) K (Algebra.intNorm (𝓞 F) (𝓞 K) x) =
    algebraMap (𝓞 K) K (∏ σ : Gal(K/F), integralAction F σ x)
  rw [IsScalarTower.algebraMap_apply (𝓞 F) F K, Algebra.algebraMap_intNorm (L := K),
    Algebra.norm_eq_prod_automorphisms, map_prod]
  all_goals rfl

/-- Extension of the relative ideal norm is the product of the actual conjugate ideals. -/
theorem extend_relNorm_eq_galois_product (I : Ideal (𝓞 K)) :
    (Ideal.relNorm (𝓞 F) I).map (algebraMap (𝓞 F) (𝓞 K)) =
      ∏ σ : Gal(K/F), I.map (integralAction F σ).toRingHom := by
  apply eq_of_le_of_absNorm
  · rw [Ideal.map_relNorm, Ideal.span_le]
    rintro _ ⟨x, hx, rfl⟩
    change algebraMap (𝓞 F) (𝓞 K) (Algebra.intNorm (𝓞 F) (𝓞 K) x) ∈ _
    rw [norm_as_product]
    exact Ideal.prod_mem_prod (fun σ _ => Ideal.mem_map_of_mem _ hx)
  · have ha (σ : Gal(K/F)) : (I.map (integralAction F σ).toRingHom).absNorm = I.absNorm := by
      calc
        _ = (Ideal.relNorm (𝓞 F) (I.map (integralAction F σ))).absNorm :=
          (Ideal.absNorm_relNorm (𝓞 F) (𝓞 K) _).symm
        _ = (Ideal.relNorm (𝓞 F) I).absNorm :=
          congrArg Ideal.absNorm (Ideal.relNorm_map_algEquiv (R := 𝓞 F) (integralAction F σ) I)
        _ = _ := Ideal.absNorm_relNorm (𝓞 F) (𝓞 K) I
    rw [Ideal.absNorm_algebraMap, Ideal.absNorm_relNorm, map_prod]
    simp only [ha, Finset.prod_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank, IsFractionRing.finrank_eq (𝓞 F) F (𝓞 K) K]

private abbrev classAction (σ : Gal(K/F)) :=
  ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv σ.toRingEquiv)

theorem class_conjugates_in_extended_range (a : ClassGroup (𝓞 K)) :
    (∏ σ : Gal(K/F), classAction F σ a) ∈ (ClassGroup.extendedHom (𝓞 F) (𝓞 K)).range := by
  obtain ⟨I,rfl⟩ := ClassGroup.mk0_surjective a
  let J : (Ideal (𝓞 F))⁰ := ⟨Ideal.relNorm (𝓞 F) I.val, mem_nonZeroDivisors_iff_ne_zero.mpr
    (fun h => (mem_nonZeroDivisors_iff_ne_zero.mp I.2) (Ideal.relNorm_eq_bot_iff.mp h))⟩
  let D (σ : Gal(K/F)) : (Ideal (𝓞 K))⁰ := ⟨I.val.map (integralAction F σ).toRingHom,
    mem_nonZeroDivisors_iff_ne_zero.mpr (fun h => (mem_nonZeroDivisors_iff_ne_zero.mp I.2)
      ((Ideal.map_eq_bot_iff_of_injective (integralAction F σ).injective).mp h))⟩
  have hD (σ : Gal(K/F)) : classAction F σ (ClassGroup.mk0 I) = ClassGroup.mk0 (D σ) :=
    classGroupMulEquiv_mk0 _ _ _ rfl
  refine ⟨ClassGroup.mk0 J, ?_⟩
  rw [ClassGroup.extendedHom_mk0]
  simp_rw [hD]
  rw [← map_prod]
  apply congrArg ClassGroup.mk0
  apply Subtype.ext
  simpa only [SubmonoidClass.coe_finsetProd] using extend_relNorm_eq_galois_product F I.val

/-- For p prime to the relative degree, an invariant residue class must vanish
when p does not divide the class number of the intermediate field. -/
theorem fixed_class_mod_prime_eq_zero (p : ℕ) [Fact p.Prime]
    (hd : ¬ p ∣ Module.finrank F K) (hc : ¬ p ∣ classNumber F)
    (z : NsmulQuotient p (Additive (ClassGroup (𝓞 K))))
    (hz : ∀ σ : Gal(K/F), nsmulQuotientMap p
      (ClassGroup.mulEquiv (RingOfIntegers.mapRingEquiv σ.toRingEquiv)).toMonoidHom.toAdditive z = z) :
    z = 0 := by
  let A := Additive (ClassGroup (𝓞 K))
  let q := QuotientAddGroup.mk' (p • AddMonoidHom.id A).range
  let : Module (ZMod p) (NsmulQuotient p A) := QuotientAddGroup.zmodModule (fun x => ⟨x, by simp⟩)
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (p • AddMonoidHom.id A).range z
  obtain ⟨b,hb⟩ := class_conjugates_in_extended_range F a.toMul
  have hprod : (∏ σ : Gal(K/F), classAction F σ a.toMul) ^ classNumber F = 1 := by
    rw [← hb, ← map_pow]
    exact (congrArg (ClassGroup.extendedHom (𝓞 F) (𝓞 K)) (show b ^ classNumber F = 1 from pow_card_eq_one)).trans (map_one _)
  have hs : classNumber F • (∑ σ : Gal(K/F), Additive.ofMul (classAction F σ a.toMul)) = 0 := by
    rw [← ofMul_prod]
    exact hprod
  have hq := congrArg q hs
  have hf (σ : Gal(K/F)) : q (Additive.ofMul (classAction F σ a.toMul)) = q a := hz σ
  simp only [map_nsmul, map_sum, map_zero, hf, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank] at hq
  have hscalar : ((classNumber F * Module.finrank F K : ℕ) : ZMod p) • q a = 0 := by
    simpa only [Nat.cast_smul_eq_nsmul, mul_smul] using hq
  have hne : ((classNumber F * Module.finrank F K : ℕ) : ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff _ _).mp (fun h => ((Fact.out : p.Prime).dvd_mul.mp h).elim hc hd)
  calc
    q a = (((classNumber F * Module.finrank F K : ℕ) : ZMod p)⁻¹ *
        ((classNumber F * Module.finrank F K : ℕ) : ZMod p)) • q a := by rw [inv_mul_cancel₀ hne, one_smul]
    _ = 0 := by
      rw [mul_smul, hscalar]
      exact (smul_zero (((classNumber F * Module.finrank F K : ℕ) : ZMod p)⁻¹) :
        (((classNumber F * Module.finrank F K : ℕ) : ZMod p)⁻¹) • (0 : NsmulQuotient p A) = 0)

#print axioms extend_relNorm_eq_galois_product
#print axioms class_conjugates_in_extended_range
#print axioms fixed_class_mod_prime_eq_zero
end K124
