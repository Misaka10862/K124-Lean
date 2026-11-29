import ContinuousShaOneCriterion
import ResidualCocycleCoboundary62

namespace K124

open CategoryTheory NumberField GroundTheory.ProfCoh
  Formalism.ConjugateSelfDual ReciprocityTheory.Gal

/-- A cohomology group on a quotient of the absolute group inherits
the result for residual cocycles when its local maps cover the
allowed decomposition groups. The action is the actual negative
weight of the cyclotomic character. -/
theorem shaOneSubsingletonOfCyclotomicClassVanishing62
    (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [IsAlgClosure ℚ Ω]
    (ℓ : ℕ) [Fact ℓ.Prime] (hOdd : 2 < ℓ)
    (C : IntermediateField ℚ Ω) [NumberField C]
    [IsCyclotomicExtension {ℓ} ℚ C] [Normal ℚ C]
    (hWeight : ∀ v : cyclotomicWeightSpace62 (cyclotomicClassGroupAction Ω ℓ C), v = 0)
    {Γ ι : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    {H : ι → Type} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)] [∀ v, IsTopologicalGroup (H v)]
    (r : G ℚ Ω →ₜ* Γ) (hr : Function.Surjective r)
    (φ : ∀ v, H v →ₜ* Γ) (M : Rep.{0} (ULift.{0} ℤ) Γ) [IsDiscreteRep M] (e : M ≃+ ZMod ℓ)
    (hAct : ∀ g : G ℚ Ω, ∀ m : M,
      e (M.ρ (r g) m) = residualSelmerCharacter Ω ℓ 62 g * e m)
    (hAway : ∀ A : ValuationSubring Ω, ¬ A.valuation (ℓ : Ω) < 1 →
      ∀ s ∈ Ine (F := ℚ) A, r s = 1)
    (hLocalCover : ∀ A : ValuationSubring Ω, A.valuation (ℓ : Ω) < 1 →
      ∃ (v : ι) (a : G ℚ Ω), ∀ g ∈ Dec (F := ℚ) A, ∃ u : H v, φ v u = r (a * g * a⁻¹)) :
    Subsingleton (ptSha φ M 1) := by
  apply shaOneSubsingletonOfLocallyTrivialCocycles φ M
  intro w hwCont hw hLocal
  let z : G ℚ Ω → ZMod ℓ := fun g => e (w (r g))
  have hzCont : Continuous z :=
    ((hwCont.comp_continuous (continuous_toMonoidHom r)).comp e).continuous
  have hz (g h : G ℚ Ω) :
      z (g * h) = z g + residualSelmerCharacter Ω ℓ 62 g * z h := by
    change e (w (r (g * h))) = _
    rw [map_mul r, hw, map_add, hAct]
  have hZero : w 1 = 0 := by
    have h := hw 1 1
    simp only [one_mul, map_one, Module.End.one_apply] at h
    exact add_left_cancel (show w 1 + 0 = w 1 + w 1 by rw [add_zero]; exact h) |>.symm
  let χ := (residualTwistOnUnits ℓ 62).comp (rationalCyclotomicResidue Ω ℓ)
  have hχ (g : G ℚ Ω) : residualSelmerCharacter Ω ℓ 62 g = χ g :=
    residualSelmerCharacter_eq_residueTwist Ω ℓ 62 g
  have hχNZ (g : G ℚ Ω) : χ g ≠ 0 := Units.ne_zero _
  have hzχ (g h : G ℚ Ω) : z (g * h) = z g + χ g * z h := by rw [hz, hχ]
  have hzOne : z 1 = 0 := by
    change e (w (r 1)) = 0
    rw [map_one, hZero, map_zero]
  have hInv (a : G ℚ Ω) : χ a * χ a⁻¹ = 1 := by rw [← map_mul χ, mul_inv_cancel, map_one]
  have hχConj (a g : G ℚ Ω) : χ (a * g * a⁻¹) = χ g := by
    rw [map_mul χ, map_mul χ, mul_right_comm, hInv a, one_mul]
  have hzConj (a g : G ℚ Ω) : z (a * g * a⁻¹) = χ a * z g + (1 - χ g) * z a := by
    have he : z a + χ a * z a⁻¹ = 0 := by rw [← hzχ, mul_inv_cancel, hzOne]
    rw [hzχ (a * g) a⁻¹, hzχ a g, map_mul χ]
    linear_combination χ g * he
  have hAway' (A : ValuationSubring Ω) (hA : ¬ A.valuation (ℓ : Ω) < 1)
      (s : G ℚ Ω) (hs : s ∈ Ine (F := ℚ) A) : z s = 0 := by
    change e (w (r s)) = 0
    rw [hAway A hA s hs, hZero, map_zero]
  have hAt' (A : ValuationSubring Ω) (hA : A.valuation (ℓ : Ω) < 1) :
      ∃ m : ZMod ℓ, ∀ g ∈ Dec (F := ℚ) A, z g = residualSelmerCharacter Ω ℓ 62 g * m - m := by
    obtain ⟨v, a, hv⟩ := hLocalCover A hA
    obtain ⟨m, hm⟩ := hLocal v
    refine ⟨(χ a)⁻¹ * (e m + z a), fun g hg => ?_⟩
    obtain ⟨u, hu⟩ := hv g hg
    have hu' : z (a * g * a⁻¹) = χ (a * g * a⁻¹) * e m - e m := by
      change e (w (r (a * g * a⁻¹))) = _
      rw [← hu, hm, hu, map_sub, hAct, hχ]
    rw [hzConj, hχConj] at hu'
    have he : χ a * z g = (χ g - 1) * (e m + z a) := by linear_combination hu'
    rw [hχ]
    apply mul_left_cancel₀ (hχNZ a)
    rw [he]
    field_simp [hχNZ a] <;> ring
  obtain ⟨m, hm⟩ := residualCocycleCoboundaryOfCyclotomicClassVanishing62
    Ω ℓ hOdd C hWeight z hzCont hz hAway' hAt'
  refine ⟨e.symm m, fun s => ?_⟩
  obtain ⟨g, rfl⟩ := hr s
  apply e.injective
  rw [map_sub, hAct, AddEquiv.apply_symm_apply]
  exact hm g

#print axioms shaOneSubsingletonOfCyclotomicClassVanishing62

end K124
