import BuildingHyperplane
import Mathlib.AlgebraicTopology.SimplicialSet.NerveNondegenerate
import Mathlib.Order.Fin.Tuple

open CategoryTheory Opposite Quillen
open scoped Simplicial
noncomputable section
namespace K124.RankGeometry
universe u
variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V]

abbrev Cell (P : Type u) [PartialOrder P] (n : ℕ) := ↥((nerve P).nonDegenerate n)
abbrev RelativeCell (H : Submodule K V) (n : ℕ) :=
  {x : Cell (SubspaceBuilding K V) n //
    x.val ∉ (onVertices (hyperplaneCore H)).obj (op ⦋n⦌)}

private theorem cellVertices {P : Type u} [PartialOrder P] {n : ℕ} (x : Cell P n) :
    StrictMono x.val.obj := (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono _).1 x.property

private def fromFlag {P : Type u} [PartialOrder P] {n : ℕ} (f : Fin (n+1) → P) (hf : StrictMono f) :
    Cell P n := ⟨hf.monotone.functor,(PartialOrder.mem_nerve_nonDegenerate_iff_strictMono _).2 hf⟩

private theorem cell_ext {P : Type u} [PartialOrder P] {n : ℕ} {a b : Cell P n}
    (h : ∀ i, a.val.obj i = b.val.obj i) : a = b :=
  Subtype.ext (nerve.ext_of_isThin (funext h))

open private core_up strict_above_good from BuildingHyperplane

/-- A missing simplex has a unique omitted first vertex. -/
def omittedHead {H : Submodule K V} {n : ℕ} (x : RelativeCell H n) : omitted H :=
  ⟨x.val.val.obj 0, fun h => x.property (fun i => core_up
    (leOfHom (x.val.val.map (homOfLE (Fin.zero_le i)))) h)⟩

private def tail {H : Submodule K V} {n : ℕ} (x : RelativeCell H (n+1)) :
    Cell ↥(openUpperStar (omittedHead x).val) n :=
  fromFlag (fun i => ⟨x.val.val.obj i.succ,cellVertices x.val (show (0 : Fin (n+2)) < i.succ by exact Nat.zero_lt_succ i.val)⟩)
    (fun _ _ h => cellVertices x.val (Fin.succ_lt_succ_iff.mpr h))

/-- Prepend an omitted line to a genuine simplex of its upper link. -/
def prepend {H : Submodule K V} {n : ℕ} (l : omitted H) (t : Cell ↥(openUpperStar l.val) n) :
    RelativeCell H (n+1) := by
  let f : Fin (n+2) → SubspaceBuilding K V := Fin.cons l.val (fun i => (t.val.obj i).val)
  have hf : StrictMono f := Fin.strictMono_cons.mpr
    ⟨fun i => (t.val.obj i).property, fun i j hij => cellVertices t hij⟩
  exact ⟨fromFlag f hf, fun he => l.property (he 0)⟩

/-- Normalized relative (n+1)-simplices are indexed bijectively by the omitted
lines and normalized n-simplices in the corresponding quotient building links. -/
def relativeCellsEquiv (H : Submodule K V) (n : ℕ) :
    RelativeCell H (n+1) ≃ (Σ l : omitted H, Cell ↥(openUpperStar l.val) n) where
  toFun x := ⟨omittedHead x,tail x⟩
  invFun a := prepend a.1 a.2
  left_inv x := by
    apply Subtype.ext
    apply cell_ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  right_inv a := by
    rcases a with ⟨l,t⟩
    have he : tail (prepend l t) = t := cell_ext fun i => by apply Subtype.ext; rfl
    exact congrArg (fun q : Cell ↥(openUpperStar l.val) n =>
      (⟨l,q⟩ : Σ k : omitted H, Cell ↥(openUpperStar k.val) n)) he

/-- Delete the indicated vertex of a nondegenerate simplex using the original
simplicial face map, which preserves nondegeneracy for a poset nerve. -/
def delete {P : Type u} [PartialOrder P] {n : ℕ} (x : Cell P (n+1)) (i : Fin (n+2)) :
    Cell P n :=
  ⟨(nerve P).δ i x.val,(PartialOrder.mem_nerve_nonDegenerate_iff_strictMono _).2
      ((cellVertices x).comp (Fin.strictMono_succAbove i))⟩

/-- The first face of an attached simplex lies in the core and hence is
removed by the actual relative chain quotient. -/
theorem zero_face_in_core [FiniteDimensional K V] {H : Submodule K V}
    (hH : Module.finrank K (V ⧸ H) = 1) {n : ℕ}
    (l : omitted H) (t : Cell ↥(openUpperStar l.val) n) :
    (delete (prepend l t).val 0).val ∈ (onVertices (hyperplaneCore H)).obj (op ⦋n⦌) := by
  intro i
  let f : Fin (n+2) → SubspaceBuilding K V := Fin.cons l.val (fun j => (t.val.obj j).val)
  change f ((0 : Fin (n+2)).succAbove i) ∈ hyperplaneCore H
  rw [Fin.succAbove_zero_apply]
  exact strict_above_good H hH l (t.val.obj i).property

/-- Every other face is the corresponding link face with the same line vertex.
Its alternating sign in the relative boundary is the negative of the link sign. -/
theorem succ_face_prepend {H : Submodule K V} {n : ℕ} (l : omitted H)
    (t : Cell ↥(openUpperStar l.val) (n+1)) (i : Fin (n+2)) :
    delete (prepend l t).val i.succ = (prepend l (delete t i)).val := by
  apply cell_ext
  intro j
  let f : Fin (n+3) → SubspaceBuilding K V := Fin.cons l.val (fun k => (t.val.obj k).val)
  refine Fin.cases ?_ (fun k => ?_) j
  · change f (i.succ.succAbove 0) = l.val
    rw [Fin.succ_succAbove_zero]
    rfl
  · change f (i.succ.succAbove k.succ) = (t.val.obj (i.succAbove k)).val
    rw [Fin.succ_succAbove_succ]
    rfl

#print axioms relativeCellsEquiv
#print axioms zero_face_in_core
#print axioms succ_face_prepend
end K124.RankGeometry
