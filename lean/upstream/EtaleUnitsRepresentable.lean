import EtaleUnitsKummer

/-! The sections used in the Kummer sequence satisfy descent before sheafification. -/

namespace K124

open AlgebraicGeometry CategoryTheory Opposite Polynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

open private specSectionEquiv ringMorphismEquiv from EtaleRootsRepresentable

private abbrev LaurentInteger := Localization.Away (X : Polynomial ℤ)

private def laurentGenerator : LaurentIntegerˣ :=
  (IsLocalization.Away.algebraMap_isUnit (S := LaurentInteger) (X : Polynomial ℤ)).unit

private theorem laurentGenerator_val :
    (laurentGenerator : LaurentInteger) = algebraMap (Polynomial ℤ) LaurentInteger X :=
  (IsLocalization.Away.algebraMap_isUnit (S := LaurentInteger) (X : Polynomial ℤ)).unit_spec

private def unitPolynomialHom {R : Type} [CommRing R] (a : Rˣ) : Polynomial ℤ →+* R :=
  Polynomial.eval₂RingHom (Int.castRingHom R) (a : R)

private theorem unitPolynomialHom_X {R : Type} [CommRing R] (a : Rˣ) :
    unitPolynomialHom a X = (a : R) := Polynomial.eval₂_X _ _

private def laurentUnitHom {R : Type} [CommRing R] (a : Rˣ) : LaurentInteger →+* R :=
  IsLocalization.Away.lift (X : Polynomial ℤ) (g := unitPolynomialHom a) (by
    rw [unitPolynomialHom_X]
    exact a.isUnit)

/-- A map from the integer Laurent polynomial ring is determined by a unit. -/
def laurentHomEquivUnits (R : Type) [CommRing R] :
    (LaurentInteger →+* R) ≃ Rˣ where
  toFun f := Units.map f.toMonoidHom laurentGenerator
  invFun := laurentUnitHom
  left_inv f := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (X : Polynomial ℤ))
    dsimp only [laurentUnitHom]
    rw [IsLocalization.Away.lift_comp]
    apply RingHom.ext
    intro p
    induction p using Polynomial.induction_on' with
    | add p r hp hr =>
        simp only [map_add, hp, hr]
    | monomial n a =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow,
          unitPolynomialHom_X]
        change unitPolynomialHom _ (C a) * f (laurentGenerator : LaurentInteger) ^ n =
          f (algebraMap _ LaurentInteger (C a)) * f (algebraMap _ LaurentInteger X) ^ n
        rw [laurentGenerator_val, show C a = (a : Polynomial ℤ) by simp,
          map_intCast, map_intCast, map_intCast]
  right_inv a := by
    apply Units.ext
    change laurentUnitHom a (laurentGenerator : LaurentInteger) = (a : R)
    rw [laurentGenerator_val]
    unfold laurentUnitHom
    rw [IsLocalization.Away.lift_eq, unitPolynomialHom_X]

private def bigUnitsPresheaf : Scheme.{0}ᵒᵖ ⥤ Type :=
  Scheme.Γ ⋙ commRingUnits ⋙ forget AddCommGrpCat.{0}

private def unitsYonedaIso : yoneda.obj (Spec (.of LaurentInteger)) ≅ bigUnitsPresheaf := by
  let A : CommRingCat.{0} := .of LaurentInteger
  refine NatIso.ofComponents (fun U ↦ (Equiv.trans (specSectionEquiv A U.unop)
    (Equiv.trans (ringMorphismEquiv A Γ(U.unop, ⊤))
      (laurentHomEquivUnits (Γ(U.unop, ⊤) : Type)))).toIso) ?_
  intro U V f
  apply ConcreteCategory.hom_ext
  intro g
  apply Additive.toMul.injective
  apply Units.ext
  change ((Scheme.ΓSpecIso A).inv ≫ (f.unop ≫ g).appTop) (laurentGenerator : LaurentInteger) =
    f.unop.appTop (((Scheme.ΓSpecIso A).inv ≫ g.appTop) (laurentGenerator : LaurentInteger))
  rw [Scheme.Hom.comp_appTop] <;> rfl

/-- The actual presheaf of units on the small étale site is represented by the
restriction of the multiplicative group scheme, so is already a sheaf. -/
theorem etaleUnitsPresheaf_isSheaf (X : Scheme.{0}) :
    Presheaf.IsSheaf X.smallEtaleTopology (etaleUnitsPresheaf X) := by
  haveI : Scheme.etaleTopology.{0}.Subcanonical := by
    apply GrothendieckTopology.Subcanonical.of_le (K := Scheme.fppfTopology)
    apply Scheme.grothendieckTopology_monotone
    intro U V f hf
    haveI : Etale f := hf
    exact ⟨inferInstance, inferInstance⟩
  let I := Scheme.Etale.forget X
  haveI : I.LocallyCoverDense (Scheme.etaleTopology.over X) :=
    inferInstanceAs ((MorphismProperty.Over.forget
      (show MorphismProperty Scheme.{0} from @Etale) ⊤ X).LocallyCoverDense _)
  haveI : RepresentablyFlat I := flat_of_preservesFiniteLimits I
  haveI : I.IsContinuous X.smallEtaleTopology (Scheme.etaleTopology.over X) :=
    Functor.isContinuous_iff_coverPreserving.mpr
      (I.coverPreserving_restrictedTopology (Scheme.etaleTopology.over X))
  let F := I ⋙ Over.forget X
  haveI : F.IsContinuous X.smallEtaleTopology Scheme.etaleTopology :=
    Functor.isContinuous_comp I (Over.forget X) _ (Scheme.etaleTopology.over X) _
  have hBig : Presheaf.IsSheaf Scheme.etaleTopology bigUnitsPresheaf :=
    (Presheaf.isSheaf_of_iso_iff unitsYonedaIso).1 ((isSheaf_iff_isSheaf_of_type _ _).2
      (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _))
  have hSmall := F.op_comp_isSheaf_of_isSheaf X.smallEtaleTopology Scheme.etaleTopology _ hBig
  apply (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget AddCommGrpCat.{1})).2
  change Presheaf.IsSheaf X.smallEtaleTopology
    ((F.op ⋙ bigUnitsPresheaf) ⋙ CategoryTheory.uliftFunctor.{1})
  rw [isSheaf_iff_isSheaf_of_type, Presieve.isSheaf_comp_uliftFunctor_iff]
  exact (isSheaf_iff_isSheaf_of_type _ _).1 hSmall

/-- The sheaf in the Kummer complex and the actual sheaf of units agree. -/
def etaleUnitsSheafIsoPresheaf (X : Scheme.{0}) :
    etaleUnitsSheaf X ≅ (⟨etaleUnitsPresheaf X, etaleUnitsPresheaf_isSheaf X⟩ :
      Sheaf X.smallEtaleTopology AddCommGrpCat.{1}) :=
  (sheafificationIso (⟨etaleUnitsPresheaf X, etaleUnitsPresheaf_isSheaf X⟩ :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{1})).symm

#print axioms laurentHomEquivUnits
#print axioms etaleUnitsPresheaf_isSheaf
#print axioms etaleUnitsSheafIsoPresheaf

end

end K124
