import EtaleUnitsKummer
import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-! The kernel of the Kummer power map on the actual small étale site. -/

namespace K124

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

open private etaleAbelianRootsPresheaf from EtaleRootsAbelian

private abbrev SectionUnits {X : Scheme.{0}} (U : X.Etaleᵒᵖ) :=
  (Γ(U.unop.left, ⊤) : Type)ˣ

private def unliftUnit {M : Type} (x : ULift.{1} (Additive M)) : M := x.down.toMul

/-- Include the roots of unity among the units of each section ring. -/
def etaleKummerInclusion (X : Scheme.{0}) (n : ℕ) :
    etaleAbelianRootsPresheaf X n ⟶ etaleUnitsPresheaf X where
  app U := AddCommGrpCat.uliftFunctor.{1, 0}.map
    (AddCommGrpCat.ofHom ((rootsOfUnity (n + 1) (Γ(U.unop.left, ⊤) : Type)).subtype.toAdditive))
  naturality U V f := by
    apply ConcreteCategory.hom_ext
    intro x
    rfl

private theorem etaleKummerInclusion_injective (X : Scheme.{0}) (n : ℕ) (U : X.Etaleᵒᵖ) :
    Function.Injective ((etaleKummerInclusion X n).app U) := by
  intro a b h
  apply ULift.ext
  apply Additive.toMul.injective
  apply Subtype.ext
  exact congrArg (unliftUnit (M := SectionUnits U)) h

private instance etaleKummerInclusion_mono (X : Scheme.{0}) (n : ℕ) :
    Mono (etaleKummerInclusion X n) where
  right_cancellation a b h := by
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro x
    apply etaleKummerInclusion_injective X n U
    exact congrArg (fun t ↦ t.app U x) h

private theorem etaleKummerInclusion_comp_power (X : Scheme.{0}) (n : ℕ) :
    etaleKummerInclusion X n ≫ etaleUnitsPower X n = 0 := by
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro x
  let root : rootsOfUnity (n + 1) (Γ(U.unop.left, ⊤) : Type) := x.down.toMul
  change ULift.up (Additive.ofMul ((root : SectionUnits U) ^ (n + 1))) =
    ULift.up (Additive.ofMul (1 : SectionUnits U))
  rw [(mem_rootsOfUnity (n + 1) root.val).1 root.property]

private def rootOfKilledUnit {X : Scheme.{0}} {n : ℕ}
    {A : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{1}} (g : A ⟶ etaleUnitsPresheaf X)
    (hg : g ≫ etaleUnitsPower X n = 0) (U : X.Etaleᵒᵖ) (x : A.obj U) :
    rootsOfUnity (n + 1) (Γ(U.unop.left, ⊤) : Type) := by
  let a : SectionUnits U := unliftUnit (g.app U x)
  refine ⟨a, (mem_rootsOfUnity (n + 1) a).2 ?_⟩
  have h := congrArg (fun t : A ⟶ etaleUnitsPresheaf X ↦ t.app U x) hg
  exact congrArg (unliftUnit (M := SectionUnits U)) h

private def etaleKummerKernelLift {X : Scheme.{0}} {n : ℕ}
    {A : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{1}} (g : A ⟶ etaleUnitsPresheaf X)
    (hg : g ≫ etaleUnitsPower X n = 0) : A ⟶ etaleAbelianRootsPresheaf X n where
  app U := AddCommGrpCat.ofHom {
    toFun := fun x ↦ ULift.up (Additive.ofMul (rootOfKilledUnit g hg U x))
    map_zero' := by
      apply etaleKummerInclusion_injective X n U
      exact (g.app U).hom.map_zero
    map_add' := by
      intro x y
      apply etaleKummerInclusion_injective X n U
      exact (g.app U).hom.map_add x y }
  naturality U V f := by
    apply ConcreteCategory.hom_ext
    intro x
    apply etaleKummerInclusion_injective X n V
    have h := ConcreteCategory.congr_hom ((etaleKummerInclusion X n).naturality f)
      (ULift.up (Additive.ofMul (rootOfKilledUnit g hg U x)))
    exact (ConcreteCategory.congr_hom (g.naturality f) x).trans h

private def etaleKummerPresheafKernel (X : Scheme.{0}) (n : ℕ) :
    IsLimit (KernelFork.ofι (etaleKummerInclusion X n) (etaleKummerInclusion_comp_power X n)) :=
  KernelFork.IsLimit.ofι' _ _ (fun g hg ↦
    ⟨etaleKummerKernelLift g hg, by
      apply NatTrans.ext
      funext U
      apply ConcreteCategory.hom_ext
      intro x
      rfl⟩)

/-- The Kummer complex of presheaves, before taking the sheafification. -/
def etaleKummerPresheafComplex (X : Scheme.{0}) (n : ℕ) :
    ShortComplex (X.Etaleᵒᵖ ⥤ AddCommGrpCat.{1}) :=
  ShortComplex.mk (etaleKummerInclusion X n) (etaleUnitsPower X n) (etaleKummerInclusion_comp_power X n)

/-- The root presheaf is the kernel of the power map on units, for any exponent. -/
theorem etaleKummerPresheafComplex_exact (X : Scheme.{0}) (n : ℕ) :
    (etaleKummerPresheafComplex X n).Exact :=
  (etaleKummerPresheafComplex X n).exact_of_f_is_kernel (etaleKummerPresheafKernel X n)

/-- The Kummer complex of abelian étale sheaves. The left term is the
sheafification of the already representable roots presheaf. -/
abbrev etaleKummerSheafComplex (X : Scheme.{0}) (n : ℕ) :
    ShortComplex (Sheaf X.smallEtaleTopology AddCommGrpCat.{1}) :=
  (etaleKummerPresheafComplex X n).map (presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{1})

/-- For a power invertible on the base scheme, the Kummer sequence is short exact. -/
theorem etaleKummerSheafComplex_shortExact (X : Scheme.{0}) (n : ℕ)
    (h : IsUnit (n + 1 : Γ(X, ⊤))) : (etaleKummerSheafComplex X n).ShortExact := by
  let F := presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{1}
  refine {
    exact := (etaleKummerPresheafComplex_exact X n).map F
    mono_f := ?_
    epi_g := etaleUnitsSheafPower_epi X n h }
  change Mono (F.map (etaleKummerInclusion X n))
  infer_instance

/-- Its left term is canonically the actual roots-of-unity sheaf. -/
def etaleKummerSheafComplex_rootsIso (X : Scheme.{0}) (n : ℕ) :
    (etaleKummerSheafComplex X n).X₁ ≅ etaleAbelianRootsSheaf X n :=
  (sheafificationIso (etaleAbelianRootsSheaf X n)).symm

#print axioms etaleKummerInclusion
#print axioms etaleKummerPresheafComplex_exact
#print axioms etaleKummerSheafComplex_shortExact
#print axioms etaleKummerSheafComplex_rootsIso

end

end K124
