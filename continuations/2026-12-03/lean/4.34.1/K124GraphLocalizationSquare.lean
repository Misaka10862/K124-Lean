import K124GraphScalarBaseChange
import Quillen.Topology.ClassifyingSpace.UniverseHomotopy
import Quillen.Topology.HomotopyGroups.BasedMapNaturality

open CategoryTheory CategoryTheory.ExactCategory CategoryTheory.Limits
open scoped nonZeroDivisors Topology.Homotopy
namespace K124.GraphLocalizationSquare
open K124NativeResolution GraphBaseChange
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem integer_comparison_map {X Y : QuillenFreeZ} (f : X ⟶ Y) :
    ExternalQuillen.graphToOriginalQ.map f =
      (PIDExternal.graphToOriginalQ (R := ℤ)).map (integerQuillenFreeFunctor.map f) := by
  let u := ExternalQuillen.graphToOriginalQ.map f
  obtain ⟨s,hs⟩ := Quillen.IsoQuotient.mkHom_surjective (ExternalQuillen.qobj X).obj (ExternalQuillen.qobj Y).obj u
  have hu : Quillen.Q.mkHom ExternalQuillen.E.deflation ExternalQuillen.E.inflation s = u := hs
  have hf : ExternalQuillen.spanRoof s = f := (congrArg ExternalQuillen.qHomToRoof hu).trans
    ((ExternalQuillen.originalHomEquiv X Y).apply_symm_apply f)
  let t : PIDExternal.QSpan (integerQuillenFreeFunctor.obj X) (integerQuillenFreeFunctor.obj Y) := s
  apply (PIDExternal.originalHomEquiv (integerQuillenFreeFunctor.obj X) (integerQuillenFreeFunctor.obj Y)).injective
  change PIDExternal.qHomToRoof (X := integerQuillenFreeFunctor.obj X) (Y := integerQuillenFreeFunctor.obj Y) u = _
  rw [← hu]
  refine Eq.trans ?_ ((PIDExternal.originalHomEquiv _ _).apply_symm_apply _).symm
  change PIDExternal.spanRoof t = integerQuillenFreeFunctor.map f
  rw [← hf]
  rfl

variable (p : ℕ) [Fact p.Prime]
abbrev S := Submonoid.powers (p : ℤ)
theorem primeInt_ne_zero : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
instance localizedIntegers_domain : IsDomain (Localization (S p)) :=
  IsLocalization.isDomain_localization <| by
    rintro _ ⟨n,rfl⟩
    exact mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero _ (primeInt_ne_zero p))
instance localizedIntegers_pid : IsPrincipalIdealRing (Localization (S p)) where
  principal I := by
    have h := Submodule.IsPrincipal.map_ringHom (algebraMap ℤ (Localization (S p)))
      (IsPrincipalIdealRing.principal (I.under ℤ))
    rwa [IsLocalization.map_under (S p)] at h

abbrev old := integerQuillenFreeFunctor ⋙ oldFunctor (p : ℤ) (primeInt_ne_zero p)
abbrev loc := (projectiveOpenExact (S p)).mapQ
abbrev target := PIDExternal.graphToOriginalQ (R := Localization (S p))

/-- A natural isomorphism for the precise original graph localization, on the
original integer category (not just the generic free-module copy). -/
def integerGraphLocalizationSquare : ExternalQuillen.graphToOriginalQ ⋙ loc p ≅ old p ⋙ target p :=
  NatIso.ofComponents (fun X => (graphScalarNaturality (p : ℤ) (primeInt_ne_zero p)).app
    (integerQuillenFreeFunctor.obj X)) (by
    intro X Y f
    change (loc p).map (ExternalQuillen.graphToOriginalQ.map f) ≫ _ = _ ≫ _
    rw [integer_comparison_map]
    exact (graphScalarNaturality (p : ℤ) (primeInt_ne_zero p)).hom.naturality (integerQuillenFreeFunctor.map f))

#print axioms integerGraphLocalizationSquare
end
end K124.GraphLocalizationSquare
