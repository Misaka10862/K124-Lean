import QuillenIntegerAwayMap

/-!
# The two integer roof models are equivalent

The original `QuillenFreeZ` and the later ring-parameterized
`QuillenFreeOver ℤ` store exactly the same graph and roof conditions.
This file supplies the reverse functor and the explicit equivalence.
It does not identify K-groups with étale cohomology.

-/

namespace K124

open CategoryTheory

noncomputable section

/-- Recover the original integer roof skeleton from its ring-parameterized copy. -/
def integerQuillenOverInverse : QuillenFreeOver ℤ ⥤ QuillenFreeZ where
  obj X := ⟨X.rank⟩
  map f := ⟨f.graph, f.singleValued, f.saturated, f.surjective⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The comparison of the two concrete integer skeletons is an equivalence.
Both natural isomorphisms are identities on the unchanged graph data. -/
def integerQuillenModelEquivalence : QuillenFreeZ ≌ QuillenFreeOver ℤ where
  functor := integerQuillenFreeFunctor
  inverse := integerQuillenOverInverse
  unitIso := NatIso.ofComponents (fun X => Iso.refl X) (by
    intro X Y f
    change f ≫ 𝟙 Y = 𝟙 X ≫ f
    rw [Category.comp_id, Category.id_comp])
  counitIso := NatIso.ofComponents (fun X => Iso.refl X) (by
    intro X Y f
    change f ≫ 𝟙 Y = 𝟙 X ≫ f
    rw [Category.comp_id, Category.id_comp])
  functor_unitIso_comp X := by
    change 𝟙 (integerQuillenFreeFunctor.obj X) ≫ 𝟙 _ = 𝟙 _
    exact Category.id_comp _

@[simp]
theorem integerQuillenModelEquivalence_zero :
    integerQuillenModelEquivalence.functor.obj QuillenFreeZ.zeroObject =
      QuillenFreeOver.zeroObject := rfl

@[simp]
theorem integerQuillenOverInverse_zero :
    integerQuillenOverInverse.obj (QuillenFreeOver.zeroObject : QuillenFreeOver ℤ) =
      QuillenFreeZ.zeroObject := rfl

/-- The functor on integer roofs does not identify distinct morphisms. -/
theorem integerQuillenFreeFunctor_map_injective (X Y : QuillenFreeZ) :
    Function.Injective (integerQuillenFreeFunctor.map : (X ⟶ Y) →
      (integerQuillenFreeFunctor.obj X ⟶ integerQuillenFreeFunctor.obj Y)) := by
  intro f g h
  have hback := congrArg integerQuillenOverInverse.map h
  exact hback

#print axioms integerQuillenOverInverse
#print axioms integerQuillenModelEquivalence
#print axioms integerQuillenFreeFunctor_map_injective

end

end K124
