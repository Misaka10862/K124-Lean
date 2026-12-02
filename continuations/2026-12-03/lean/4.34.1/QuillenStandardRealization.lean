import QuillenKModelEquivalence
import K124NativeSimplexComparison
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.CategoryTheory.Adjunction.Unique

/-! Identification of the project's concrete quotient realization with
Mathlib's geometric realization, by its universal property against singular
simplices. The homeomorphism is natural in the simplicial set. -/

namespace K124.SimplicialRealization
open CategoryTheory Opposite K124.NativeSimplex
universe u
noncomputable section

def quotientToTop : SSet.{u} ⥤ TopCat.{u} where
  obj X := TopCat.of (Space X)
  map f := TopCat.ofHom (realizationMap f)
  map_id X := by rw [realizationMap_id]; rfl
  map_comp f g := by rw [realizationMap_comp]; rfl

private def toSing {X : SSet.{u}} {Y : TopCat.{u}} (f : quotientToTop.obj X ⟶ Y) :
    X ⟶ TopCat.toSSet.obj Y where
  app n := ↾fun x => (Y.toSSetObjEquiv n).symm (f.hom.comp ((⟨simplex X n.unop x, simplex_continuous ..⟩ : C(_, _)).comp ⟨coeOld, (weightsHomeo _).continuous⟩))
  naturality := by
    intro n m g
    apply ConcreteCategory.hom_ext
    intro x
    apply (Y.toSSetObjEquiv m).injective
    apply ContinuousMap.ext
    intro t
    change f (simplex X m.unop (X.map g x) (coeOld t)) =
      f (simplex X n.unop x (coeOld (t.map g.unop.toOrderHom)))
    exact congrArg (fun z : Space X => f z) ((simplex_map X g.unop x (coeOld t)).trans
      (congrArg (simplex X n.unop x) (coeOld_map _ _).symm))

private def fromSingFun {X : SSet.{u}} {Y : TopCat.{u}} (f : X ⟶ TopCat.toSSet.obj Y) :
    Space X → Y :=
  Quot.lift (fun ⟨n,x,t⟩ => Y.toSSetObjEquiv (op n) (f.app (op n) x) (coeNew t)) (by
    intro a b h
    cases h with
    | map g x t =>
      change Y.toSSetObjEquiv _ (f.app _ (X.map g.op x)) (coeNew t) = _
      rw [f.naturality_apply]
      rw [TopCat.toSSetObjEquiv_naturality_apply]
      exact congrArg _ (coeNew_map g.toOrderHom t).symm)

private def fromSing {X : SSet.{u}} {Y : TopCat.{u}} (f : X ⟶ TopCat.toSSet.obj Y) :
    quotientToTop.obj X ⟶ Y :=
  TopCat.ofHom ⟨fromSingFun f, (continuous_iff _ _).2
    (fun n x => (Y.toSSetObjEquiv _ (f.app (op n) x)).continuous.comp (weightsHomeo _).symm.continuous)⟩

private def quotientHomEquiv (X : SSet.{u}) (Y : TopCat.{u}) :
    (quotientToTop.obj X ⟶ Y) ≃ (X ⟶ TopCat.toSSet.obj Y) where
  toFun := toSing
  invFun := fromSing
  left_inv f := by
    ext x
    change fromSingFun (toSing f) x = f x
    refine Quot.inductionOn x ?_
    rintro ⟨n,x,t⟩
    rfl
  right_inv f := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    apply (Y.toSSetObjEquiv n).injective
    apply ContinuousMap.ext
    intro t
    exact congrArg (Y.toSSetObjEquiv n (f.app n x)) ((weightsHomeo _).symm_apply_apply t)

def quotientSingularAdj : quotientToTop.{u} ⊣ TopCat.toSSet := Adjunction.mkOfHomEquiv
  { homEquiv := quotientHomEquiv
    homEquiv_naturality_left_symm := by
      intro X' X Y f g
      ext x
      change fromSingFun (f ≫ g) x = fromSingFun g (realizationMap f x)
      refine Quot.inductionOn x ?_
      rintro ⟨n,x,t⟩
      rfl
    homEquiv_naturality_right := by
      intro X Y Y' f g
      apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      intro x
      apply (Y'.toSSetObjEquiv n).injective
      apply ContinuousMap.ext
      intro t
      rfl }

def standardRealizationNatIso : quotientToTop.{u} ≅ SSet.toTop :=
  quotientSingularAdj.leftAdjointUniq sSetTopAdj

def standardRealizationHomeo (X : SSet.{u}) : Space X ≃ₜ SSet.toTop.obj X :=
  TopCat.homeoOfIso (standardRealizationNatIso.app X)

/-- The comparison sends the explicit point of a labelled simplex to the same
point of the singular simplex supplied by Mathlib's adjunction unit. -/
theorem standardRealizationHomeo_simplex (X : SSet.{u}) (n : SimplexCategory)
    (x : X.obj (op n)) (t : stdSimplex ℝ (Fin (n.len + 1))) :
    standardRealizationHomeo X (simplex X n x t) =
      (SSet.toTop.obj X).toSSetObjEquiv (op n) ((sSetTopAdj.unit.app X).app (op n) x) (coeNew t) := by
  have h := Adjunction.homEquiv_leftAdjointUniq_hom_app quotientSingularAdj sSetTopAdj X
  change (quotientHomEquiv X _ ((standardRealizationNatIso.hom.app X))) = _ at h
  exact congrArg (fun F : X ⟶ TopCat.toSSet.obj (SSet.toTop.obj X) =>
    (SSet.toTop.obj X).toSSetObjEquiv (op n) (F.app (op n) x) (coeNew t)) h

/-- The standard-realization point of the zero rank Quillen object. -/
def standardZeroVertex : SSet.toTop.obj (CategoryTheory.nerve QuillenFreeZ) :=
  TopCat.toSSetObj₀Equiv (((sSetTopAdj.unit.app (CategoryTheory.nerve QuillenFreeZ)).app
    (op (SimplexCategory.mk 0))) (ComposableArrows.mk₀ QuillenFreeZ.zeroObject))

theorem standardRealizationHomeo_zeroVertex :
    standardRealizationHomeo (CategoryTheory.nerve QuillenFreeZ)
      (classifyingVertex QuillenFreeZ QuillenFreeZ.zeroObject) = standardZeroVertex := by
  let X := CategoryTheory.nerve QuillenFreeZ
  let n := SimplexCategory.mk 0
  let a : X.obj (op n) := ComposableArrows.mk₀ QuillenFreeZ.zeroObject
  let t : stdSimplex ℝ (Fin (n.len + 1)) := stdSimplex.vertex 0
  let σ := (sSetTopAdj.unit.app X).app (op n) a
  refine (standardRealizationHomeo_simplex X n a t).trans ?_
  change (SSet.toTop.obj X).toSSetObjEquiv (op n) σ (coeNew t) =
    (SSet.toTop.obj X).toSSetObjEquiv (op n) σ default
  exact congrArg _ (Subsingleton.elim (coeNew t) default)

open private mapLoop from SimplicialRealizationFunctorial

/-- A homeomorphism and a specified basepoint equality induce an isomorphism
of the existing (topological) based homotopy groups. -/
def basedHomeoGroupEquiv {N X Y : Type*} [DecidableEq N] [Nonempty N] [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) {x : X} {y : Y} (h : e x = y) :
    HomotopyGroup N X x ≃* HomotopyGroup N Y y := by
  subst y
  let f : C(X,Y) := ⟨e,e.continuous⟩
  let g : C(Y,X) := ⟨e.symm,e.symm.continuous⟩
  let F := basedHomotopyMap (N := N) f (x := x) rfl
  let G := basedHomotopyMap (N := N) g (x := e x) (e.symm_apply_apply x)
  refine { toFun := F, invFun := G, map_mul' := F.map_mul, left_inv := ?_, right_inv := ?_ }
  · intro a
    refine Quotient.inductionOn a ?_
    intro α
    change (Quotient.mk' (mapLoop g _ (mapLoop f _ α)) : HomotopyGroup N X x) = Quotient.mk' α
    apply congrArg Quotient.mk'
    apply GenLoop.ext
    intro t
    exact e.symm_apply_apply _
  · intro a
    refine Quotient.inductionOn a ?_
    intro α
    change (Quotient.mk' (mapLoop f _ (mapLoop g _ α)) : HomotopyGroup N Y (e x)) = Quotient.mk' α
    apply congrArg Quotient.mk'
    apply GenLoop.ext
    intro t
    exact e.apply_symm_apply _

/-- The actual degree-124 group of the proof package, as the 125th homotopy
group of Mathlib's standard realization of the original Quillen nerve. -/
def integerK124StandardRealizationEquiv :
    IntegerK124 ≃+ Additive (HomotopyGroup.Pi 125 (SSet.toTop.obj (CategoryTheory.nerve QuillenFreeZ))
      standardZeroVertex) :=
  (basedHomeoGroupEquiv (N := Fin 125) (standardRealizationHomeo _)
    standardRealizationHomeo_zeroVertex).toAdditive

#print axioms standardRealizationHomeo_simplex
#print axioms standardRealizationHomeo_zeroVertex
#print axioms basedHomeoGroupEquiv
#print axioms integerK124StandardRealizationEquiv
#print axioms quotientSingularAdj
#print axioms standardRealizationNatIso
#print axioms standardRealizationHomeo
end
end K124.SimplicialRealization
