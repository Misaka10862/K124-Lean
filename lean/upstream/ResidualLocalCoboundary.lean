import FiniteQuotientCocycles
import Mathlib.FieldTheory.Finite.Basic

namespace K124

/-- The action may be a power of the projection used for the finite quotient.
Triviality on the local projection kernel suffices. -/
theorem residualLocalCoboundaryOfProjection {G F : Type*} [Group G] [Field F]
    [Fintype F] [Fintype Fˣ]
    (π : G →* Fˣ) (χ : Fˣ →* F) (D : Subgroup G) (z : G → F)
    (hz : ∀ g h, z (g * h) = z g + χ (π g) * z h)
    (hZero : ∀ g ∈ D, π g = 1 → z g = 0) :
    ∃ m : F, ∀ g ∈ D, z g = χ (π g) * m - m := by
  classical
  let πD : D →* Fˣ := π.comp D.subtype
  let Q : Subgroup Fˣ := πD.range
  let pr : D →* Q := πD.rangeRestrict
  let χQ : Q →* F := χ.comp Q.subtype
  have hSurj : Function.Surjective pr := πD.rangeRestrict_surjective
  obtain ⟨s, hs⟩ := hSurj.hasRightInverse
  let zD : D → F := z ∘ D.subtype
  have hCocycle (a b : D) : zD (a * b) = zD a + χQ (pr a) * zD b := hz a.val b.val
  have hKer (a : pr.ker) : zD a.val = 0 := by
    have h := congrArg Subtype.val (MonoidHom.mem_ker.mp a.property)
    exact hZero a.val.val a.val.property h
  obtain ⟨m, hm⟩ := coboundaryOfCocycleTrivialOnKernel pr s hs χQ zD
    hCocycle hKer (FiniteField.card_cast_subgroup_card_ne_zero Q)
  exact ⟨m, fun a ha => hm ⟨a, ha⟩⟩

/-- The untwisted projection is the character itself in this specialization. -/
theorem residualLocalCoboundary {G F : Type*} [Group G] [Field F]
    [Fintype F] [Fintype Fˣ]
    (χ : G →* Fˣ) (D : Subgroup G) (z : G → F)
    (hz : ∀ g h, z (g * h) = z g + (χ g : F) * z h)
    (hZero : ∀ g ∈ D, χ g = 1 → z g = 0) :
    ∃ m : F, ∀ g ∈ D, z g = (χ g : F) * m - m :=
  residualLocalCoboundaryOfProjection χ (Units.coeHom F) D z hz hZero

#print axioms residualLocalCoboundaryOfProjection
#print axioms residualLocalCoboundary

end K124
