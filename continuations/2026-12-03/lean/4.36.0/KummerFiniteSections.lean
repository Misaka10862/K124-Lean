import FiniteClosedFiberSite
import Mathlib.Algebra.Category.Grp.Limits
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry EtaleCohomology Opposite
noncomputable section
namespace K124.FiniteSite
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false
universe u

private abbrev sections (X : Scheme.{u}) (V : X.Etale) :=
  sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{u} ⋙ (evaluation X.Etaleᵒᵖ AddCommGrpCat.{u}).obj (op V)

private def kerPoint (X : Scheme.{u}) (V : X.Etale) (n : ℕ) :
    ((sections X V).map (etaleMultiplicativeGroupPower X n)).hom.ker ≃ rootsOfUnity n (Γ(V.left, ⊤)) where
  toFun t := ⟨t.val.toMul, t.property⟩
  invFun z := ⟨Additive.ofMul z.val,z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Actual sections of the sheaf kernel, identified using preservation of kernels
by evaluation. The target is the usual subgroup of the units of global functions. -/
def kummerSections (X : Scheme.{u}) (V : X.Etale) (n : ℕ) :
    (etaleRootsOfUnitySheaf X n).obj.obj (op V) ≃ rootsOfUnity n (Γ(V.left, ⊤)) :=
  let E := sections X V
  let p := etaleMultiplicativeGroupPower X n
  ((PreservesKernel.iso E p ≪≫ AddCommGrpCat.kernelIsoKer (E.map p)).addCommGroupIsoToAddEquiv.toEquiv).trans
    (kerPoint X V n)

theorem kummerSections_coe (X : Scheme.{u}) (V : X.Etale) (n : ℕ)
    (x : (etaleRootsOfUnitySheaf X n).obj.obj (op V)) :
    ((kummerSections X V n x : rootsOfUnity n (Γ(V.left, ⊤))) : (Γ(V.left, ⊤) : Type u)ˣ) =
      (((kernel.ι (etaleMultiplicativeGroupPower X n)).hom.app (op V)) x).toMul := by
  let E := sections X V
  let p := etaleMultiplicativeGroupPower X n
  have h : (PreservesKernel.iso E p).hom ≫ kernel.ι (E.map p) = E.map (kernel.ι p) := by
    rw [PreservesKernel.iso_hom, kernelComparison_comp_ι]
  exact congrArg Additive.toMul (ConcreteCategory.congr_hom h x)

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

def rootsToPush (n : ℕ) : etaleRootsOfUnitySheaf Y n ⟶ (etaleAbelianPushforward f).obj (etaleRootsOfUnitySheaf X n) :=
  (etaleAbelianPullbackPushforwardAdjunction f).homEquiv _ _ (etaleRootsOfUnityPullback f n)

theorem rootsToPush_ι (n : ℕ) :
    rootsToPush f n ≫ (etaleAbelianPushforward f).map (kernel.ι (etaleMultiplicativeGroupPower X n)) =
      kernel.ι (etaleMultiplicativeGroupPower Y n) ≫ etaleMultiplicativeGroupToPushforward f := by
  let adj := etaleAbelianPullbackPushforwardAdjunction f
  change adj.homEquiv _ _ _ ≫ (etaleAbelianPushforward f).map _ = _
  rw [← adj.homEquiv_naturality_right, etaleRootsOfUnityPullback_ι, adj.homEquiv_naturality_left]
  exact congrArg (fun h => kernel.ι (etaleMultiplicativeGroupPower Y n) ≫ h)
    (etaleMultiplicativeGroupPullback_adjunct f)

theorem rootsToPush_sections (n : ℕ) (V : Y.Etale) (x : (etaleRootsOfUnitySheaf Y n).obj.obj (op V)) :
    kummerSections X ((etaleBaseChange f).obj V) n ((rootsToPush f n).hom.app (op V) x) =
      restrictRootsOfUnity (pullback.fst V.hom f).appTop.hom.toMonoidHom n (kummerSections Y V n x) := by
  apply Subtype.ext
  have h := congrArg (fun g : etaleRootsOfUnitySheaf Y n ⟶
      (etaleAbelianPushforward f).obj (etaleMultiplicativeGroupSheaf X) => (g.hom.app (op V)) x)
    (rootsToPush_ι f n)
  rw [kummerSections_coe]
  change _ = Units.map _ ((kummerSections Y V n x : rootsOfUnity n _) : (Γ(V.left, ⊤) : Type u)ˣ)
  rw [kummerSections_coe]
  exact congrArg Additive.toMul h

theorem rootsToPush_bijective_of_units (n : ℕ) (V : Y.Etale)
    (h : Function.Bijective (restrictRootsOfUnity (pullback.fst V.hom f).appTop.hom.toMonoidHom n)) :
    Function.Bijective ((rootsToPush f n).hom.app (op V)) := by
  let a := kummerSections Y V n
  let b := kummerSections X ((etaleBaseChange f).obj V) n
  let r := restrictRootsOfUnity (pullback.fst V.hom f).appTop.hom.toMonoidHom n
  have he : (fun x => (rootsToPush f n).hom.app (op V) x) = b.symm ∘ r ∘ a := by
    funext x
    exact b.injective ((rootsToPush_sections f n V x).trans (b.apply_symm_apply _).symm)
  rw [show (⇑((rootsToPush f n).hom.app (op V))) = b.symm ∘ r ∘ a from he]
  exact b.symm.bijective.comp (h.comp a.bijective)

#print axioms kummerSections
#print axioms rootsToPush_sections
#print axioms rootsToPush_bijective_of_units
end K124.FiniteSite
