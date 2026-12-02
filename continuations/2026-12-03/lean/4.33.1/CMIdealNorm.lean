import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.RingTheory.Ideal.Norm.RelNorm

open NumberField NumberField.IsCMField Algebra
open scoped Classical
noncomputable section
namespace K124

variable (K : Type) [Field K] [NumberField K] [IsCMField K]
local notation "F" => maximalRealSubfield K

private theorem cmAut_univ :
    (Finset.univ : Finset (K ≃ₐ[F] K)) = {1, complexConj K} := by
  classical
  symm
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  have hcard : Nat.card (K ≃ₐ[F] K) = 2 :=
    (IsGalois.card_aut_eq_finrank F K).trans (IsQuadraticExtension.finrank_eq_two F K)
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hcard,
    Finset.card_pair (Ne.symm (complexConj_ne_one K))]

theorem cm_map_intNorm (x : 𝓞 K) :
    algebraMap (𝓞 F) (𝓞 K) (Algebra.intNorm (𝓞 F) (𝓞 K) x) =
      x * ringOfIntegersComplexConj K x := by
  classical
  apply RingOfIntegers.ext
  change algebraMap (𝓞 F) K (Algebra.intNorm (𝓞 F) (𝓞 K) x) = (x : K) * complexConj K x
  rw [IsScalarTower.algebraMap_apply (𝓞 F) F K, Algebra.algebraMap_intNorm (L := K),
    Algebra.norm_eq_prod_automorphisms, cmAut_univ K, Finset.prod_pair (Ne.symm (complexConj_ne_one K))]

  rfl

omit [IsCMField K] in
private theorem eq_of_le_of_absNorm (I J : Ideal (𝓞 K)) (hle : I ≤ J) (hN : I.absNorm = J.absNorm) :
    I = J := by
  by_cases hJ : J = ⊥
  · exact le_antisymm hle (hJ ▸ bot_le)
  obtain ⟨D, hD⟩ := (Ideal.dvd_iff_le.mpr hle)
  have hh : J.absNorm * D.absNorm = J.absNorm * 1 := by simpa only [← map_mul, ← hD, mul_one] using hN
  have hd1 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hJ)) hh
  simpa only [Ideal.absNorm_eq_one_iff.mp hd1, Ideal.mul_top] using hD

theorem cm_map_relNorm (I : Ideal (𝓞 K)) :
    (Ideal.relNorm (𝓞 F) I).map (algebraMap (𝓞 F) (𝓞 K)) =
      I * I.map (ringOfIntegersComplexConj K).toRingHom := by
  apply eq_of_le_of_absNorm
  · rw [Ideal.map_relNorm, Ideal.span_le]
    rintro _ ⟨x, hx, rfl⟩
    change algebraMap (𝓞 F) (𝓞 K) (Algebra.intNorm (𝓞 F) (𝓞 K) x) ∈ _
    rw [cm_map_intNorm]
    exact Ideal.mul_mem_mul hx (Ideal.mem_map_of_mem _ hx)
  · have hconj : (I.map (ringOfIntegersComplexConj K).toRingHom).absNorm = I.absNorm := by
      calc
        _ = ((Ideal.relNorm (𝓞 F)) (I.map (ringOfIntegersComplexConj K))).absNorm :=
          (Ideal.absNorm_relNorm (𝓞 F) (𝓞 K) _).symm
        _ = ((Ideal.relNorm (𝓞 F)) I).absNorm :=
          congrArg Ideal.absNorm (Ideal.relNorm_map_algEquiv (R := 𝓞 F) (ringOfIntegersComplexConj K) I)
        _ = _ := Ideal.absNorm_relNorm (𝓞 F) (𝓞 K) I
    rw [Ideal.absNorm_algebraMap, Ideal.absNorm_relNorm, map_mul, hconj,
      ← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 K) K, IsQuadraticExtension.finrank_eq_two F K, pow_two]

#print axioms cm_map_relNorm
end K124
