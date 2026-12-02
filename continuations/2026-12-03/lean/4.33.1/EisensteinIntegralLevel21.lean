import ActualPureInnerCompletionBasis9
import ActualKPlusPsU20

/-! At the actual ramified Eisenstein prime the negative integral Witt frame identifies
the identity-Gram full lattice level with the original antidiagonal full lattice `KU`.
The formulas use the image of integral GL in field GL, which is the subgroup
in the definition of `UnitaryNeighbors.standardCompletionLevel3`. -/
noncomputable section
namespace K124.UnitaryNeighbors
open NumberField IsDedekindDomain Matrix Formalism.UG UpperTheory.V

section
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
variable {s : L →+* L} (hs : ∀ x, Valued.v (s x) = Valued.v x)
  (T : GL (Fin 3) (intL L))
  (hT : cT (integralConjugation s hs) T.val * T.val = -antiHermitianGram3 (intL L))

/-- Exact pullback of the image of integral GL on the standard unitary group. -/
theorem integralWittLevel_mem_iff21 (g : GU s 3) :
    (standardUnitaryWittEquiv3 s hs T hT g).val ∈ (bc (n := Fin 3) (intL L).subtype).range
      ↔ g ∈ KU s 3 := by
  let H := (bc (n := Fin 3) (intL L).subtype).range
  let t := bc (intL L).subtype T
  have ht : t ∈ H := ⟨T, rfl⟩
  have hgu : g ∈ KU s 3 ↔ g.val ∈ H := by
    change (g.val ∈ GU s 3 ∧ g.val ∈ H) ↔ g.val ∈ H
    exact and_iff_right g.property
  rw [hgu, standardUnitaryWittEquiv3_val]
  change t * g.val * t⁻¹ ∈ H ↔ g.val ∈ H
  constructor
  · intro hg
    have hm := H.mul_mem (H.mul_mem (H.inv_mem ht) hg) ht
    have he : t⁻¹ * (t * g.val * t⁻¹) * t = g.val := by group
    simpa only [he] using hm
  · exact fun hg => H.mul_mem (H.mul_mem ht hg) (H.inv_mem ht)
end

variable (w : HeightOneSpectrum (𝓞 (Kstar 3))) [w.asIdeal.LiesOver (Ideal.span {(3 : ℤ)})]
local notation "L3" => w.adicCompletion (Kstar 3)
local notation "σ3" => cmConjAtFixedCompletion w (eisensteinRamifiedConjugationFixed62 w)
local notation "standard3" => UJ σ3 (1 : Matrix (Fin 3) (Fin 3) L3)
set_option quotPrecheck false
local notation "level3" => (bc (n := Fin 3) (intL L3).subtype).range.comap (standard3).subtype

/-- The equivalence and its inverse are continuous on the actual matrix groups. -/
theorem integralWittEquiv_bicontinuous21 {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
    (s : L →+* L) (hs : ∀ x, Valued.v (s x) = Valued.v x)
    (T : GL (Fin 3) (intL L))
    (hT : cT (integralConjugation s hs) T.val * T.val = -antiHermitianGram3 (intL L)) :
    let e := standardUnitaryWittEquiv3 s hs T hT
    Continuous e ∧ Continuous e.symm := by
  let t := bc (intL L).subtype T
  constructor
  · apply continuous_induced_rng.2
    change Continuous (fun g : GU s 3 => t * g.val * t⁻¹)
    exact (continuous_const.mul continuous_subtype_val).mul continuous_const
  · apply continuous_induced_rng.2
    change Continuous (fun g : UJ s (1 : Matrix (Fin 3) (Fin 3) L) => t⁻¹ * g.val * t)
    exact (continuous_const.mul continuous_subtype_val).mul continuous_const

/-- The equivalence and its full integral level are produced over the original completion. -/
theorem eisensteinRamifiedIntegralLevel21 :
    ∃ e : GU σ3 3 ≃* standard3, Continuous e ∧ Continuous e.symm ∧ (level3).comap e.toMonoidHom = KU σ3 3 := by
  let hs := valued_cmConjAtFixedCompletion w (eisensteinRamifiedConjugationFixed62 w)
  obtain ⟨T, hT⟩ := eisensteinRamifiedCompletionIntegralBasis3 w
  have hc := integralWittEquiv_bicontinuous21 σ3 hs T hT
  refine ⟨standardUnitaryWittEquiv3 σ3 hs T hT, hc.1, hc.2, ?_⟩
  ext g
  exact integralWittLevel_mem_iff21 hs T hT g

#print axioms integralWittLevel_mem_iff21
#print axioms eisensteinRamifiedIntegralLevel21
end K124.UnitaryNeighbors
end
