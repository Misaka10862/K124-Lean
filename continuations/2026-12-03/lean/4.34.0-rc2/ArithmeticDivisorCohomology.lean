import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.FieldTheory.Galois.Profinite
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.GaloisCohomology.ConstantSheafGaloisModule
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.GaloisCohomology.MultiplicativeGroupGaloisModule
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.GroupCohomology.DegreeOneCocycles
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ClosedPointDirectSumCohomology
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Curves.ClosedPointDivisorSheaf
import Mathlib.Tactic

noncomputable section
universe u
namespace K124.Purity
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open Stacks.GroupCohomology Stacks.EtaleCohomology

private theorem compact_integer_cocycle_zero (G : Type u) [Group G] [TopologicalSpace G]
    [CompactSpace G] (c : G → ULift.{u+1} ℤ) (hl : IsLocallyConstant c)
    (hm : ∀ a b, c (a*b) = c b + c a) (g : G) : c g = 0 := by
  let hfin := hl.range_finite
  let : Finite (Set.range c) := hfin.to_subtype
  obtain ⟨m,n,hmn,h⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ => (⟨c (g^n), _, rfl⟩ : Set.range c))
  have hp (j : ℕ) : (c (g^j)).down = (j : ℤ) * (c g).down := by
    induction j with
    | zero =>
      have h1 := congrArg ULift.down (hm 1 1)
      simp only [one_mul] at h1
      change (c 1).down = (c 1).down + (c 1).down at h1
      simpa using (show (c 1).down = 0 by omega)
    | succ j ih =>
      rw [pow_succ, hm]
      change (c g).down + (c (g^j)).down = ((j+1 : ℕ) : ℤ) * (c g).down
      rw [ih]
      push_cast
      ring
  have hh := congrArg (fun a : Set.range c => a.1.down) h
  change (c (g^m)).down = (c (g^n)).down at hh
  rw [hp, hp] at hh
  have hn : (m:ℤ) ≠ n := by exact_mod_cast hmn
  apply ULift.ext
  change (c g).down = 0
  rcases mul_eq_zero.mp (show ((m:ℤ)-n)*(c g).down=0 by rw [sub_mul,hh,sub_self]) with hz|hz
  · exact (hn (sub_eq_zero.mp hz)).elim
  · exact hz

theorem trivialIntegerH1 (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] : IsZero (continuousGroupCohomology.{u,u+1} G 1
        (trivialContinuousGModule G (ULift.{u+1} ℤ))) := by
  apply isZero_continuousGroupCohomology_one_of_forall_isCoboundary
  intro c hl hm
  let d : G → ULift.{u+1} ℤ := c
  have hd : IsLocallyConstant d := hl
  have hm' : ∀ a b, d (a*b) = d b + d a := hm
  refine ⟨0, fun g => ?_⟩
  rw [map_zero, sub_zero]
  exact (compact_integer_cocycle_zero G d hd hm' g).symm

attribute [local instance] Stacks.EtaleCohomology.isGrothendieckAbelian_sheaf_smallEtale_objectUniverse
attribute [local instance] GeometricPoint.residueFieldAlgebra

theorem constantInteger_field_H1 (K : Type u) [Field K] :
    Subsingleton (Sheaf.H.{u+1,u+1}
      ((constantSheaf (Spec (.of K)).smallEtaleTopology Ab.{u+1}).obj
        (AddCommGrpCat.of (ULift.{u+1} ℤ))) 1) := by
  let B := BigEtaleSite.containing (Spec (.of K))
  let hK : B.Contains (Spec (.of K)) := BigEtaleSite.contains_containing _
  let s := GeometricPoint.ofAlgebraicClosure K
  apply (subsingleton_smallEtaleSheafH_iff_isZero_continuousGroupCohomology B K hK s _ 1).mpr
  let e := (Stacks.Cohomology.DenseSubsiteGlobal.constantSheafRestrictionIso
    (SmallEtale.topology B (Spec (.of K)) hK) (Spec (.of K)).smallEtaleTopology
    (SmallEtale.toEtaleSite B (Spec (.of K)) hK) Ab.{u+1}).app
      (AddCommGrpCat.of (ULift.{u+1} ℤ))
  let a := (etaleContinuousGModuleEquivalence.{u,u+1} B K hK s).functor.mapIso e ≪≫
    constantContinuousGModuleIso B K hK s (ULift.{u+1} ℤ)
  apply (trivialIntegerH1 (GeometricPoint.absoluteGaloisGroup s)).of_iso
    ((continuousGroupCohomologyFunctor.{u,u+1} _ 1).mapIso a)

theorem closedPointDivisorSheaf_H1 (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X] :
    Subsingleton (Sheaf.H.{u+1,u+1} (closedPointDivisorSheaf.{u,u+1} X) 1) := by
  unfold closedPointDivisorSheaf
  apply subsingleton_sheafH_sigma_smallEtale_small.{u+1}
  intro x
  let i := X.fromSpecResidueField x.1
  let : IsClosedImmersion i := isClosed_singleton_iff_isClosedImmersion.mp x.2
  have := constantInteger_field_H1 (X.residueField x.1)
  exact Equiv.subsingleton (sheafHSmallEtalePushforwardAddEquiv i _ 1).symm.toEquiv

#print axioms constantInteger_field_H1
#print axioms closedPointDivisorSheaf_H1
end K124.Purity
end
