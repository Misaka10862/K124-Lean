import CyclotomicTateRestriction

open CategoryTheory AlgebraicGeometry
open Stacks.EtaleCohomology
noncomputable section
namespace K124

variable {X Y : Scheme.{0}} (f : Y ⟶ X) (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{1})

/-- Pullback on cohomology along a deck map, using the canonical transport
of the pulled-back coefficient sheaf over the base. -/
def deckCohomologyMap (s : Y ⟶ Y) (hs : f = s ≫ f) (i : ℕ) :=
  etaleCohomologyPullback s ((smallEtalePullbackAbComp' s f f hs).hom.app F) i

theorem deckCohomologyMap_restriction (s : Y ⟶ Y) (hs : f = s ≫ f)
    (i : ℕ) (x : Sheaf.H.{1} F i) :
    deckCohomologyMap f F s hs i (etaleCohomologyPullback f (𝟙 _) i x) =
      etaleCohomologyPullback f (𝟙 _) i x := by
  unfold deckCohomologyMap
  rw [etaleCohomologyPullback_comp s f f hs]
  simp

/-- To show vanishing on the base, only the deck-invariant classes upstairs
have to be killed. This permits other eigenspaces of the cyclotomic cover
to have nonzero cohomology. -/
theorem integerEtaleH2Twist63_subsingleton_of_deckInvariants (ℓ : ℕ) [Fact ℓ.Prime]
    (h : ∀ y : Sheaf.H.{1} ((smallEtalePullbackAb (integerCyclotomicProjection ℓ)).obj
        (etaleTateSheaf (integerPrimeInvertedSpec ℓ) ℓ 63)) 2,
      (∀ (s : _ ≅ _) (hs : integerCyclotomicProjection ℓ = s.hom ≫ integerCyclotomicProjection ℓ),
        deckCohomologyMap (integerCyclotomicProjection ℓ) _ s.hom hs 2 y = y) → y = 0) :
    Subsingleton (integerEtaleH2Twist63 ℓ) := by
  apply subsingleton_of_forall_eq 0
  intro x
  apply integerEtaleH2Twist63_cyclotomicRestriction_injective ℓ
  rw [map_zero]
  apply h
  intro s hs
  exact deckCohomologyMap_restriction _ _ _ hs 2 x

#print axioms deckCohomologyMap_restriction
#print axioms integerEtaleH2Twist63_subsingleton_of_deckInvariants
end K124
