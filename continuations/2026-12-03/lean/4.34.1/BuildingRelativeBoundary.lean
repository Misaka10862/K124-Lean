import BuildingRelativeCells
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial BigOperators
noncomputable section
namespace K124.RankGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
variable {C : Type v} [Category C] [Preadditive C] [HasCoproducts.{u} C] (R : C)

section General
variable {X : SSet.{u}} (S : X.Subcomplex)

/-- The generator in mathlib's actual relative simplicial chain complex. -/
def relativeGenerator {n : ℕ} (x : X _⦋n⦌) : R ⟶ (S.pair.chainComplex R).X n :=
  X.ιChainComplex x ≫ (S.pair.chainComplexπ R).f n

theorem relativeGenerator_of_mem {n : ℕ} (x : X _⦋n⦌) (hs : x ∈ S.obj (op ⦋n⦌)) :
    relativeGenerator R S x = 0 := by
  let s : S.toSSet _⦋n⦌ := ⟨x,hs⟩
  have h : S.toSSet.ιChainComplex s ≫ (SSet.chainComplexMap S.ι R).f n = X.ιChainComplex x :=
    SSet.ι_chainComplexMap_f S.toSSet X S.ι R s
  let π := (S.pair.chainComplexπ R).f n
  let m := (SSet.chainComplexMap S.ι R).f n
  let u := S.toSSet.ιChainComplex (R := R) s
  have hm : m ≫ π = 0 := S.pair.chainComplex_condition_f R n
  calc
    _ = (u ≫ m) ≫ π := congrArg (fun t => t ≫ π) h.symm
    _ = u ≫ (m ≫ π) := Category.assoc _ _ _
    _ = 0 := (congrArg (fun t => u ≫ t) hm).trans comp_zero

theorem relativeGenerator_d {n : ℕ} (x : X _⦋n+1⦌) :
    relativeGenerator R S x ≫ (S.pair.chainComplex R).d (n+1) n =
      ∑ i : Fin (n+2), ((-1 : ℤ)^i.val) • relativeGenerator R S (X.δ i x) := by
  let π := S.pair.chainComplexπ R
  let d := (S.pair.chainComplex R).d (n+1) n
  let dX := (X.chainComplex R).d (n+1) n
  let u := X.ιChainComplex (R := R) x
  have hπ : π.f (n+1) ≫ d = dX ≫ π.f n := π.comm _ _
  calc
    _ = u ≫ (π.f (n+1) ≫ d) := Category.assoc _ _ _
    _ = (u ≫ dX) ≫ π.f n := (congrArg (fun t => u ≫ t) hπ).trans (Category.assoc _ _ _).symm
    _ = (∑ i : Fin (n+2), ((-1 : ℤ)^i.val) • X.ιChainComplex (X.δ i x)) ≫ π.f n :=
      congrArg (fun t => t ≫ π.f n) (X.ιChainComplex_d R x)
    _ = _ := by simp only [relativeGenerator,Preadditive.sum_comp,Preadditive.zsmul_comp,π]
end General

variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {H : Submodule K V} (hH : Module.finrank K (V ⧸ H) = 1)

abbrev buildingPair (H : Submodule K V) := (onVertices (hyperplaneCore H)).pair

include hH in
/-- In positive link degree the actual boundary on an attached generator is
the signed link boundary with the suspension sign. -/
theorem relative_boundary_prepend {n : ℕ} (l : omitted H)
    (t : Cell ↥(openUpperStar l.val) (n+1)) :
    relativeGenerator R (onVertices (hyperplaneCore H)) (prepend l t).val.val ≫
        ((buildingPair H).chainComplex R).d (n+2) (n+1) =
      -(∑ i : Fin (n+2), ((-1 : ℤ)^i.val) •
        relativeGenerator R (onVertices (hyperplaneCore H)) (prepend l (delete t i)).val.val) := by
  have h₀ := relativeGenerator_of_mem R (onVertices (hyperplaneCore H)) _
    (zero_face_in_core hH l t)
  change relativeGenerator R _ ((nerve _).δ 0 (prepend l t).val.val) = 0 at h₀
  have hs (i : Fin (n+2)) : (nerve _).δ i.succ (prepend l t).val.val =
      (prepend l (delete t i)).val.val := congrArg Subtype.val (succ_face_prepend l t i)
  rw [relativeGenerator_d, Fin.sum_univ_succ]
  simp only [h₀, smul_zero, zero_add, hs, Fin.val_succ, pow_succ, mul_neg, mul_one,
    neg_smul, Finset.sum_neg_distrib]

include hH in
/-- At link degree zero this is exactly the negative augmentation, landing
at the original omitted vertex. -/
theorem relative_boundary_edge (l : omitted H) (t : Cell ↥(openUpperStar l.val) 0) :
    relativeGenerator R (onVertices (hyperplaneCore H)) (prepend l t).val.val ≫
        ((buildingPair H).chainComplex R).d 1 0 =
      - relativeGenerator R (onVertices (hyperplaneCore H)) (ComposableArrows.mk₀ l.val) := by
  have h₀ := relativeGenerator_of_mem R (onVertices (hyperplaneCore H)) _
    (zero_face_in_core hH l t)
  change relativeGenerator R _ ((nerve _).δ 0 (prepend l t).val.val) = 0 at h₀
  have h₁ : (nerve _).δ 1 (prepend l t).val.val = ComposableArrows.mk₀ l.val :=
    ComposableArrows.ext₀ rfl
  rw [relativeGenerator_d, Fin.sum_univ_two, h₀, h₁]
  simp

#print axioms relative_boundary_prepend
#print axioms relative_boundary_edge
end K124.RankGeometry
