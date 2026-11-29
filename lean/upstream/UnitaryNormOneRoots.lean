import EisensteinStrictProbe
import GaussianField

/-! Identify the actual integral norm-one factors in the rank-three
stabilizers with roots of unity in the coefficient field. -/

namespace K124

open NumberField InfinitePlace UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV
open scoped ComplexConjugate

variable (K : Type*) [Field K] [NumberField K] [IsCMField K]

theorem normOneIntegerUnit_iff_torsion (u : (𝓞 K)ˣ) :
    IsCMField.ringOfIntegersComplexConj K u.val * u.val = 1 ↔
      u ∈ NumberField.Units.torsion K := by
  constructor
  · intro h
    have hfield : IsCMField.complexConj K (u : K) * (u : K) = 1 := by
      have hh := congrArg (algebraMap (𝓞 K) K) h
      rw [map_mul, map_one] at hh
      exact hh
    apply (NumberField.Units.mem_torsion K).2
    intro w
    have hEmb := congrArg w.embedding hfield
    rw [map_mul, IsCMField.complexEmbedding_complexConj, map_one,
      ← Complex.normSq_eq_conj_mul_self] at hEmb
    have hReal : Complex.normSq (w.embedding (u : K)) = 1 :=
      Complex.ofReal_injective (by simpa only [Complex.ofReal_one] using hEmb)
    have hSq : ‖w.embedding (u : K)‖ ^ 2 = (1 : ℝ) ^ 2 := by
      rw [Complex.sq_norm, hReal, one_pow]
    rw [← norm_embedding_eq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hSq with hPos | hNeg
    · exact hPos
    · linarith [norm_nonneg (w.embedding (u : K))]
  · intro h
    have hc : IsCMField.unitsComplexConj K u = u⁻¹ :=
      IsCMField.unitsComplexConj_torsion K ⟨u, h⟩
    have hVal := congrArg (fun v : (𝓞 K)ˣ => v.val) hc
    change IsCMField.ringOfIntegersComplexConj K u.val = u.inv at hVal
    rw [hVal]
    exact u.inv_val

/-- Every complex root of the indicated order comes from a norm-one integer,
and every norm-one integer supplies such a root. -/
theorem embeddedNormOneInteger_iff (w : InfinitePlace K) (z : ℂˣ) :
    (∃ a : 𝓞 K, IsCMField.ringOfIntegersComplexConj K a * a = 1 ∧
      w.embedding (a : K) = (z : ℂ)) ↔
      z ∈ rootsOfUnity (NumberField.Units.torsionOrder K) ℂ := by
  rw [← NumberField.Units.map_complexEmbedding_torsion K w.embedding, Subgroup.mem_map]
  constructor
  · rintro ⟨a, ha, hz⟩
    let u : (𝓞 K)ˣ := ⟨a, IsCMField.ringOfIntegersComplexConj K a,
      by simpa only [mul_comm] using ha, ha⟩
    refine ⟨u, (normOneIntegerUnit_iff_torsion K u).1 ha, ?_⟩
    exact _root_.Units.ext hz
  · rintro ⟨u, hu, hz⟩
    exact ⟨u.val, (normOneIntegerUnit_iff_torsion K u).2 hu,
      congrArg (fun v : ℂˣ => v.val) hz⟩

theorem gaussianEmbeddedNormOneInteger_iff (w : InfinitePlace GaussianField) (z : ℂˣ) :
    (∃ a : 𝓞 GaussianField,
      IsCMField.ringOfIntegersComplexConj GaussianField a * a = 1 ∧
      w.embedding (a : GaussianField) = (z : ℂ)) ↔ z ∈ rootsOfUnity 4 ℂ := by
  rw [embeddedNormOneInteger_iff,
    IsCyclotomicExtension.Rat.torsionOrder_eq (n := 4) (K := GaussianField)]
  norm_num

theorem eisensteinEmbeddedNormOneInteger_iff (w : InfinitePlace (Kstar 3)) (z : ℂˣ) :
    (∃ a : 𝓞 (Kstar 3),
      IsCMField.ringOfIntegersComplexConj (Kstar 3) a * a = 1 ∧
      w.embedding (a : Kstar 3) = (z : ℂ)) ↔ z ∈ rootsOfUnity 6 ℂ := by
  rw [embeddedNormOneInteger_iff,
    IsCyclotomicExtension.Rat.torsionOrder_eq (n := 3) (K := Kstar 3)]
  norm_num

#print axioms normOneIntegerUnit_iff_torsion
#print axioms embeddedNormOneInteger_iff
#print axioms gaussianEmbeddedNormOneInteger_iff
#print axioms eisensteinEmbeddedNormOneInteger_iff

end K124
