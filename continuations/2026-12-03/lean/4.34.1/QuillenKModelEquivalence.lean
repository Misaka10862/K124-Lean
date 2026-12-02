import QuillenModelEquivalence
import Batteries.Tactic.OpenPrivate

/-!
# Homotopy functoriality and the integer K-model equivalence

The existing realization file constructs induced maps but does not record
their identity and composition laws on based homotopy groups. Here those
laws are proved on representatives. They identify the two concrete integer
K-models in every degree, without arithmetic comparison assumptions.

-/

namespace K124.SimplicialRealization

open CategoryTheory
open scoped Topology Topology.Homotopy
open private mapLoop from SimplicialRealizationFunctorial

universe u v

noncomputable section

section Based

variable {N X Y Z : Type*}
variable [DecidableEq N] [Nonempty N]
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {x : X} {y : Y} {z : Z}

/-- The identity continuous map induces the identity on based homotopy groups. -/
theorem basedHomotopyMap_id :
    basedHomotopyMap (N := N) (ContinuousMap.id X) (rfl : (ContinuousMap.id X) x = x) =
      MonoidHom.id (HomotopyGroup N X x) := by
  ext a
  refine Quotient.inductionOn a ?_
  intro α
  change (Quotient.mk' (mapLoop (ContinuousMap.id X) rfl α) :
    HomotopyGroup N X x) = Quotient.mk' α
  apply congrArg Quotient.mk'
  apply GenLoop.ext
  intro t
  rfl

/-- Composition of based continuous maps induces composition of homomorphisms. -/
theorem basedHomotopyMap_comp (f : C(X, Y)) (hf : f x = y)
    (g : C(Y, Z)) (hg : g y = z) :
    basedHomotopyMap (N := N) (g.comp f) ((congrArg g hf).trans hg) =
      (basedHomotopyMap g hg).comp (basedHomotopyMap f hf) := by
  ext a
  refine Quotient.inductionOn a ?_
  intro α
  change (Quotient.mk' (mapLoop (g.comp f) ((congrArg g hf).trans hg) α) :
    HomotopyGroup N Z z) = Quotient.mk' (mapLoop g hg (mapLoop f hf α))
  apply congrArg Quotient.mk'
  apply GenLoop.ext
  intro t
  rfl

end Based

section Classifying

variable {C D E : Type u} [Category.{v} C] [Category.{v} D] [Category.{v} E]

@[simp]
theorem classifyingMap_id (C : Type u) [Category.{v} C] :
    classifyingMap (𝟭 C) = ContinuousMap.id (ClassifyingSpace C) := by
  change realizationMap (𝟙 (CategoryTheory.nerve C)) = _
  exact realizationMap_id (CategoryTheory.nerve C)

theorem classifyingMap_comp (F : C ⥤ D) (G : D ⥤ E) :
    classifyingMap (F ⋙ G) = (classifyingMap G).comp (classifyingMap F) := by
  change realizationMap (CategoryTheory.nerveMap (F ⋙ G)) =
    (realizationMap (CategoryTheory.nerveMap G)).comp
      (realizationMap (CategoryTheory.nerveMap F))
  rw [← realizationMap_comp]
  rfl

@[simp]
theorem classifyingHomotopyMap_id (C : Type u) [Category.{v} C] (x : C) (n : ℕ) :
    classifyingHomotopyMap (𝟭 C) x n =
      MonoidHom.id (HomotopyGroup.Pi (n + 1) (ClassifyingSpace C) (classifyingVertex C x)) := by
  have hId (f : C(ClassifyingSpace C, ClassifyingSpace C))
      (hf : f (classifyingVertex C x) = classifyingVertex C x)
      (he : f = ContinuousMap.id _) :
      basedHomotopyMap (N := Fin (n + 1)) f hf = MonoidHom.id _ := by
    subst f
    exact basedHomotopyMap_id
  exact hId (classifyingMap (𝟭 C)) (classifyingMap_vertex (𝟭 C) x) (classifyingMap_id C)

theorem classifyingHomotopyMap_comp (F : C ⥤ D) (G : D ⥤ E) (x : C) (n : ℕ) :
    classifyingHomotopyMap (F ⋙ G) x n =
      (classifyingHomotopyMap G (F.obj x) n).comp (classifyingHomotopyMap F x n) := by
  simpa only [classifyingHomotopyMap, classifyingMap_comp] using
    (basedHomotopyMap_comp (N := Fin (n + 1))
      (classifyingMap F) (classifyingMap_vertex F x)
      (classifyingMap G) (classifyingMap_vertex G (F.obj x)))

end Classifying

#print axioms basedHomotopyMap_id
#print axioms basedHomotopyMap_comp
#print axioms classifyingHomotopyMap_comp

end

end K124.SimplicialRealization

namespace K124

open CategoryTheory SimplicialRealization

noncomputable section

/-- The explicit roof functors are strict inverses. -/
theorem integerQuillenFreeFunctor_comp_inverse :
    integerQuillenFreeFunctor ⋙ integerQuillenOverInverse = 𝟭 QuillenFreeZ := rfl

theorem integerQuillenOverInverse_comp_functor :
    integerQuillenOverInverse ⋙ integerQuillenFreeFunctor = 𝟭 (QuillenFreeOver ℤ) := rfl

/-- The original integer Quillen group equals its ring-parameterized model
up to an explicit multiplicative equivalence, in every degree. -/
def integerQuillenKModelEquiv (n : ℕ) : IntegerQuillenK n ≃* FreeQuillenK ℤ n where
  toFun := classifyingHomotopyMap integerQuillenFreeFunctor QuillenFreeZ.zeroObject n
  invFun := classifyingHomotopyMap integerQuillenOverInverse QuillenFreeOver.zeroObject n
  left_inv a := by
    calc
      _ = classifyingHomotopyMap (𝟭 QuillenFreeZ) QuillenFreeZ.zeroObject n a :=
        (DFunLike.congr_fun (classifyingHomotopyMap_comp integerQuillenFreeFunctor
          integerQuillenOverInverse QuillenFreeZ.zeroObject n) a).symm
      _ = a := DFunLike.congr_fun (classifyingHomotopyMap_id _ QuillenFreeZ.zeroObject n) a
  right_inv a := by
    calc
      _ = classifyingHomotopyMap (𝟭 (QuillenFreeOver ℤ)) QuillenFreeOver.zeroObject n a :=
        (DFunLike.congr_fun (classifyingHomotopyMap_comp integerQuillenOverInverse
          integerQuillenFreeFunctor QuillenFreeOver.zeroObject n) a).symm
      _ = a := DFunLike.congr_fun (classifyingHomotopyMap_id _ QuillenFreeOver.zeroObject n) a
  map_mul' a b :=
    (classifyingHomotopyMap integerQuillenFreeFunctor QuillenFreeZ.zeroObject n).map_mul a b

/-- The degree-124 identification used to move between the two concrete models. -/
def integerK124ModelAddEquiv : IntegerK124 ≃+ Additive (FreeQuillenK ℤ 124) :=
  (integerQuillenKModelEquiv 124).toAdditive

#print axioms integerQuillenKModelEquiv
#print axioms integerK124ModelAddEquiv

end

end K124
