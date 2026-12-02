import K124GraphLocalizationSquare
open CategoryTheory CategoryTheory.Limits
open scoped Topology.Homotopy Simplicial
namespace K124.GraphLocalizationSquare
open Quillen
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- An unbased equivalence square gives a commutative square on the original
homotopy groups. The target comparison track is formed from the actual square
homotopy and the two prescribed comparison/zero paths. -/
private theorem correctedEquivSquare {X Y X' Y' : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']
    (f : C(X,Y)) (g : C(X',Y')) (a : ContinuousMap.HomotopyEquiv X X')
    (b : ContinuousMap.HomotopyEquiv Y Y') (H : (b.toFun.comp f).Homotopy (g.comp a.toFun))
    (x : X) (y : Y) (hf : f x = y) (x' : X') (y' : Y') (pa : Path (a.toFun x) x')
    (pg : Path (g x') y') (n : ℕ) :
    ∃ (es : HomotopyGroup.Pi (n+1) X x ≃* HomotopyGroup.Pi (n+1) X' x')
      (et : HomotopyGroup.Pi (n+1) Y y ≃* HomotopyGroup.Pi (n+1) Y' y'),
      ∀ z, et (Quillen.piMap n f hf z) = Quillen.pathTransport pg (n+1)
        (Quillen.homotopyGroupMap g rfl (es z)) := by
  subst y
  let pb : Path (b.toFun (f x)) y' := (H.evalAt x).trans ((pa.map g.continuous).trans pg)
  let es := (Quillen.homotopyEquivPiEquiv a (x := x) rfl n).trans (Quillen.pathTransportMulEquiv pa n)
  let et := (Quillen.homotopyEquivPiEquiv b (x := f x) rfl n).trans (Quillen.pathTransportMulEquiv pb n)
  refine ⟨es,et,?_⟩
  intro z
  have ht : (((Path.refl (f x)).map b.toFun.continuous).trans pb).Homotopic pb :=
    ⟨Path.Homotopy.reflTrans pb⟩
  have h := Quillen.homotopyGroupMap_based_square f g a.toFun b.toFun H x x' (f x) y'
    (Path.refl _) pg pa pb ht (n+1) z
  simpa only [es, et, MulEquiv.trans_apply, Quillen.homotopyEquivPiEquiv_apply, Quillen.pathTransportMulEquiv_apply, Quillen.piMap, Quillen.homotopyGroupMapHom_apply, Quillen.pathTransport_refl, Equiv.refl_apply] using h

private abbrev homeoMap (C : Type) [Category.{0} C] :
    C(K124.SimplicialRealization.ClassifyingSpace C, Quillen.ClassifyingSpace C) :=
  ⟨K124.SimplicialRealization.standardRealizationHomeo _, (K124.SimplicialRealization.standardRealizationHomeo _).continuous⟩

private theorem classMap_naturality {C D : Type} [Category.{0} C] [Category.{0} D] (F : C ⥤ D) :
    (homeoMap D).comp (K124.SimplicialRealization.classifyingMap F) =
      (Quillen.classifyingSpaceMapUniversal F).comp (homeoMap C) := by
  rw [Quillen.classifyingSpaceMapUniversal_eq]
  apply ContinuousMap.ext
  intro x
  exact ConcreteCategory.congr_hom
    (K124.SimplicialRealization.standardRealizationNatIso.hom.naturality (CategoryTheory.nerveMap F)) x

private def mixedComparison {C : Type} [Category.{0} C] {D : Type*} [Category* D]
    (E : C ≌ D) :
    ContinuousMap.HomotopyEquiv (K124.SimplicialRealization.ClassifyingSpace C) (Quillen.ClassifyingSpace D) :=
  (K124.SimplicialRealization.standardRealizationHomeo _).toHomotopyEquiv.trans
    (Quillen.equivalenceClassifyingHomotopyEquivUniversal E)

variable (p : ℕ) [Fact p.Prime]
private abbrev alpha := mixedComparison ExternalQuillen.graphOriginalQEquivalence
private abbrev beta := mixedComparison (PIDExternal.graphOriginalQEquivalence (R := Localization (S p)))

private def squareHomotopy :
    ((beta p).toFun.comp (K124.SimplicialRealization.classifyingMap (old p))).Homotopy
      ((Quillen.classifyingSpaceMapUniversal (loc p)).comp alpha.toFun) := by
  let H := Quillen.classifyingSpaceUniversalHomotopy (integerGraphLocalizationSquare p).inv
  refine (H.compContinuousMap (homeoMap QuillenFreeZ)).cast ?_ ?_
  · rw [Quillen.classifyingSpaceMapUniversal_comp]
    apply ContinuousMap.ext
    intro z
    exact congrArg (Quillen.classifyingSpaceMapUniversal (target p))
      (ContinuousMap.congr_fun (classMap_naturality (old p)) z).symm
  · rw [Quillen.classifyingSpaceMapUniversal_comp]
    rfl

open private coordinate_zero_isZero zero_point_eq from K124OriginalGroupComparison

private abbrev x0 := SimplicialRealization.classifyingVertex QuillenFreeZ QuillenFreeZ.zeroObject
private def sourcePath : Path (alpha.toFun x0) ExternalQuillen.E.kBasepoint := by
  let α := ExternalQuillen.E.qIsoOfIso (coordinate_zero_isZero.iso (isZero_zero _))
  let γ := Quillen.classifyingSpacePath α.hom
  refine γ.cast ?_ rfl
  change Quillen.classifyingSpaceMapUniversal ExternalQuillen.graphToOriginalQ
    (SimplicialRealization.standardRealizationHomeo _ x0) = _
  rw [show SimplicialRealization.standardRealizationHomeo _ x0 =
    Quillen.classifyingSpacePoint QuillenFreeZ.zeroObject from
    SimplicialRealization.standardRealizationHomeo_zeroVertex.trans zero_point_eq]
  exact Quillen.classifyingSpaceMapUniversal_point _ _

private theorem originalMap_apply_eq_piMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (n : ℕ) (f : C(X,Y)) (h : f x = y) (a : HomotopyGroup.Pi (n+1) X x) :
    SimplicialRealization.basedHomotopyMap f h a = Quillen.piMap n f h a := by
  refine Quotient.inductionOn a ?_
  intro l
  rfl

/-- A commuting square of positive K-groups with the *specified handoff map* and
the canonical scalar-localization K-map as its horizontal arrows. Both vertical
arrows are isomorphisms. Their basepoint corrections use the actual square homotopy. -/
theorem integerQuillenAwayMap_conjugate (n : ℕ) :
    ∃ (es : IntegerQuillenK n ≃* ExternalQuillen.E.K n)
      (et : IntegerAwayQuillenK (p : ℤ) n ≃* (K124NativeResolution.PE (K124NativeResolution.Away p)).K n),
      ∀ z, et (integerQuillenAwayMap (p : ℤ) (primeInt_ne_zero p) n z) =
        (K124NativeResolution.projectiveOpenExact (S p)).universalKMap n (es z) := by
  let L := K124NativeResolution.projectiveOpenExact (S p)
  let f := SimplicialRealization.classifyingMap (old p)
  let g := Quillen.classifyingSpaceMapUniversal L.mapQ
  have hf := SimplicialRealization.classifyingMap_vertex (old p) QuillenFreeZ.zeroObject
  let pg := L.universalQZeroBasePath
  obtain ⟨es,et,h⟩ := correctedEquivSquare f g alpha (beta p) (squareHomotopy p)
    x0 _ hf ExternalQuillen.E.kBasepoint _ sourcePath pg n
  refine ⟨es,et,?_⟩
  intro z
  change et (SimplicialRealization.basedHomotopyMap f hf z) = _
  rw [originalMap_apply_eq_piMap]
  refine (h z).trans ?_
  exact (Quillen.pathTransportMulEquiv_apply pg n (Quillen.piMap n g rfl (es z))).symm

#print axioms integerQuillenAwayMap_conjugate

end
end K124.GraphLocalizationSquare
