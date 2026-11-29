import QuillenFreeZ
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.EuclideanDomain

namespace K124

open CategoryTheory Module

noncomputable section

/-- Over the integers, a submodule of a finite torsion-free module is
saturated exactly when its inclusion has a linear retraction. -/
theorem integerSubmodule_saturated_iff_split {V : Type} [AddCommGroup V]
    [Module.Finite ℤ V] [Module.IsTorsionFree ℤ V] (S : Submodule ℤ V) :
    (∀ n : ℤ, n ≠ 0 → ∀ x : V, n • x ∈ S → x ∈ S) ↔
      ∃ r : V →ₗ[ℤ] S, ∀ x : S, r (x : V) = x := by
  constructor
  · intro hS
    let Q := V ⧸ S
    letI : Module.IsTorsionFree ℤ Q := by
      rw [Module.isTorsionFree_iff_smul_eq_zero]
      intro n t ht
      by_cases hn : n = 0
      · exact Or.inl hn
      · right
        obtain ⟨x, rfl⟩ := S.mkQ_surjective t
        change n • (Submodule.Quotient.mk x : V ⧸ S) = 0 at ht
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at ht
        exact (Submodule.Quotient.mk_eq_zero S).2 (hS n hn x ht)
    letI : Module.Finite ℤ Q := Module.Finite.of_surjective S.mkQ S.mkQ_surjective
    obtain ⟨s, hs⟩ := S.mkQ.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr S.mkQ_surjective)
    let p : V →ₗ[ℤ] V := LinearMap.id - s.comp S.mkQ
    have hp (x : V) : p x ∈ S := by
      rw [← Submodule.ker_mkQ S]
      change S.mkQ (x - s (S.mkQ x)) = 0
      have hAt : S.mkQ (s (S.mkQ x)) = S.mkQ x := LinearMap.congr_fun hs _
      rw [map_sub, hAt, sub_self]
    let r : V →ₗ[ℤ] S := p.codRestrict S hp
    refine ⟨r, fun x => Subtype.ext ?_⟩
    change (x : V) - s (S.mkQ (x : V)) = (x : V)
    have hz : S.mkQ (x : V) = 0 := (Submodule.Quotient.mk_eq_zero S).2 x.property
    rw [hz, map_zero, sub_zero]
  · rintro ⟨r, hr⟩ n hn x hx
    have hAt : r (n • x) = (⟨n • x, hx⟩ : S) := hr ⟨n • x, hx⟩
    have hMul : n • (r x : V) = n • x := by
      calc
        _ = ((n • r x : S) : V) := rfl
        _ = (r (n • x) : V) := congrArg Subtype.val (r.map_smul n x).symm
        _ = _ := congrArg Subtype.val hAt
    have hEq : (r x : V) = x := smul_right_injective V hn hMul
    rw [← hEq]
    exact (r x).property

namespace QuillenFreeZ

/-- Finite projective integer modules are represented by the objects in the
finite free skeleton. -/
theorem exists_coordinateObject (V : Type) [AddCommGroup V]
    [Module.Finite ℤ V] [Module.Projective ℤ V] :
    ∃ X : QuillenFreeZ, Nonempty (ModuleAt X ≃ₗ[ℤ] V) := by
  let q : (V →₀ ℤ) →ₗ[ℤ] V := Finsupp.linearCombination ℤ id
  have hSurj : Function.Surjective q := fun v =>
    ⟨Finsupp.single v 1, by simp only [q, Finsupp.linearCombination_single, one_smul, id_eq]⟩
  obtain ⟨s, hs⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hSurj)
  have hLeft : Function.LeftInverse q s := LinearMap.congr_fun hs
  letI : Module.IsTorsionFree ℤ V :=
    Function.Injective.moduleIsTorsionFree s hLeft.injective s.map_smul
  obtain ⟨n, basis⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := V)
  exact ⟨⟨n⟩, ⟨basis.equivFun.symm⟩⟩

/-- Each graph roof has the usual presentation by a split inclusion of a
submodule and a linear surjection to the source. -/
theorem Roof.exists_splitSpan {X Y : QuillenFreeZ} (f : Roof X Y) :
    ∃ (S : Submodule ℤ (ModuleAt Y)) (p : S →ₗ[ℤ] ModuleAt X),
      (∃ r : ModuleAt Y →ₗ[ℤ] S, ∀ x : S, r (x : ModuleAt Y) = x) ∧
      Function.Surjective p ∧
      ∀ y x, (y, x) ∈ f.graph ↔ ∃ t : S, (t : ModuleAt Y) = y ∧ p t = x := by
  let a := (LinearMap.fst ℤ (ModuleAt Y) (ModuleAt X)).comp f.graph.subtype
  let b := (LinearMap.snd ℤ (ModuleAt Y) (ModuleAt X)).comp f.graph.subtype
  let S := a.range
  have hMem (y : ModuleAt Y) : y ∈ S ↔ ∃ x, (y, x) ∈ f.graph := by
    constructor
    · rintro ⟨z, hz⟩
      change z.val.1 = y at hz
      refine ⟨z.val.2, ?_⟩
      rw [← hz]
      exact z.property
    · rintro ⟨x, hx⟩
      exact ⟨⟨(y, x), hx⟩, rfl⟩
  have hSat (n : ℤ) (hn : n ≠ 0) (y : ModuleAt Y) (hy : n • y ∈ S) : y ∈ S :=
    (hMem y).2 (f.saturated n hn y ((hMem _).1 hy))
  letI : Module.Finite ℤ (ModuleAt Y) := Module.Finite.of_basis (Pi.basisFun ℤ (Fin Y.rank))
  have hSplit := (integerSubmodule_saturated_iff_split S).1 hSat
  have hInj : Function.Injective a := by
    intro z z' h
    change z.val.1 = z'.val.1 at h
    apply Subtype.ext
    apply Prod.ext h
    apply f.singleValued z.property
    rw [h]
    exact z'.property
  let e : f.graph ≃ₗ[ℤ] S := LinearEquiv.ofBijective a.rangeRestrict ⟨by
    intro z z' h
    exact hInj (congrArg Subtype.val h), by
    rintro ⟨y, z, hz⟩
    exact ⟨z, Subtype.ext hz⟩⟩
  let p := b.comp e.symm.toLinearMap
  have hSurj : Function.Surjective p := by
    intro x
    obtain ⟨y, hy⟩ := f.surjective x
    let z : f.graph := ⟨(y, x), hy⟩
    refine ⟨e z, ?_⟩
    change b (e.symm (e z)) = x
    rw [e.symm_apply_apply] <;> rfl
  refine ⟨S, p, hSplit, hSurj, fun y x => ?_⟩
  constructor
  · intro h
    let z : f.graph := ⟨(y, x), h⟩
    refine ⟨e z, rfl, ?_⟩
    change b (e.symm (e z)) = x
    rw [e.symm_apply_apply] <;> rfl
  · rintro ⟨t, rfl, ht⟩
    let z := e.symm t
    have hy : z.val.1 = (t : ModuleAt Y) := congrArg Subtype.val (e.apply_symm_apply t)
    have hx : z.val.2 = x := ht
    rw [← hy, ← hx]
    exact z.property

/-- The graph of a surjection from a direct summand gives the corresponding
morphism in the graph presentation of the Quillen category. -/
def Roof.of_splitSpan {X Y : QuillenFreeZ} (S : Submodule ℤ (ModuleAt Y))
    (p : S →ₗ[ℤ] ModuleAt X) (hp : Function.Surjective p)
    (hS : ∃ r : ModuleAt Y →ₗ[ℤ] S, ∀ x : S, r (x : ModuleAt Y) = x) : Roof X Y where
  graph := (S.subtype.prod p).range
  singleValued := by
    rintro y x x' ⟨t, ht⟩ ⟨t', ht'⟩
    change ((t : ModuleAt Y), p t) = (y, x) at ht
    change ((t' : ModuleAt Y), p t') = (y, x') at ht'
    have hf : t = t' := Subtype.ext ((congrArg Prod.fst ht).trans (congrArg Prod.fst ht').symm)
    exact (congrArg Prod.snd ht).symm.trans ((congrArg p hf).trans (congrArg Prod.snd ht'))
  saturated := by
    rintro n hn y ⟨x, t, ht⟩
    change ((t : ModuleAt Y), p t) = (n • y, x) at ht
    have hFirst : (t : ModuleAt Y) = n • y := congrArg Prod.fst ht
    have hMem : n • y ∈ S := by rw [← hFirst]; exact t.property
    letI : Module.Finite ℤ (ModuleAt Y) := Module.Finite.of_basis (Pi.basisFun ℤ (Fin Y.rank))
    let s : S := ⟨y, (integerSubmodule_saturated_iff_split S).2 hS n hn y hMem⟩
    exact ⟨p s, s, rfl⟩
  surjective := by
    intro x
    obtain ⟨t, ht⟩ := hp x
    refine ⟨t.val, t, ?_⟩
    change ((t : ModuleAt Y), p t) = (t.val, x)
    rw [ht]

end QuillenFreeZ

#print axioms integerSubmodule_saturated_iff_split
#print axioms QuillenFreeZ.exists_coordinateObject
#print axioms QuillenFreeZ.Roof.exists_splitSpan
#print axioms QuillenFreeZ.Roof.of_splitSpan

end
end K124
