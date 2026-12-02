import QuillenRoofLayers
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Category.Preorder

namespace K124.QuillenFreeZ
open CategoryTheory Module
noncomputable section

/-- Admissible layers in P. Both ends are primitive sublattices of P. -/
@[ext] structure IntegralLayer (P : QuillenFreeZ) where
  lo : Submodule ℤ (ModuleAt P)
  hi : Submodule ℤ (ModuleAt P)
  le : lo ≤ hi
  lo_sat : ∀ n : ℤ, n ≠ 0 → ∀ x, n • x ∈ lo → x ∈ lo
  hi_sat : ∀ n : ℤ, n ≠ 0 → ∀ x, n • x ∈ hi → x ∈ hi

namespace IntegralLayer
variable {P X : QuillenFreeZ}

instance : PartialOrder (IntegralLayer P) where
  le a b := b.lo ≤ a.lo ∧ a.hi ≤ b.hi
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ hab hbc := ⟨hbc.1.trans hab.1, hab.2.trans hbc.2⟩
  le_antisymm a b hab hba := IntegralLayer.ext (le_antisymm hba.1 hab.1) (le_antisymm hab.2 hba.2)

def ofRoof (f : X ⟶ P) : IntegralLayer P where
  lo := f.lower
  hi := f.upper
  le := f.lower_le_upper
  lo_sat := f.lower_saturated
  hi_sat := f.saturated

theorem realized (l : IntegralLayer P) : ∃ (X : QuillenFreeZ) (f : X ⟶ P), ofRoof f = l := by
  let L := l.lo.comap l.hi.subtype
  let Q := l.hi ⧸ L
  let : Module.IsTorsionFree ℤ Q := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro r x hx
    by_cases hr : r = 0
    · exact Or.inl hr
    · right
      obtain ⟨v,rfl⟩ := L.mkQ_surjective x
      change r • (Submodule.Quotient.mk v : l.hi ⧸ L) = 0 at hx
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hx
      exact (Submodule.Quotient.mk_eq_zero L).2 (l.lo_sat r hr v.val hx)
  let : Module.Finite ℤ Q := Module.Finite.of_surjective L.mkQ L.mkQ_surjective
  obtain ⟨n,b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := Q)
  let X : QuillenFreeZ := ⟨n⟩
  let q : l.hi →ₗ[ℤ] ModuleAt X := b.equivFun.toLinearMap.comp L.mkQ
  have hq : Function.Surjective q := b.equivFun.surjective.comp L.mkQ_surjective
  let f : X ⟶ P := Roof.of_splitSpan l.hi q hq ((integerSubmodule_saturated_iff_split l.hi).1 l.hi_sat)
  have hm (p : ModuleAt P) (x : ModuleAt X) : (p,x) ∈ f.graph ↔ ∃ s : l.hi, s.val = p ∧ q s = x := by
    change (∃ s : l.hi, ((s : ModuleAt P), q s) = (p,x)) ↔ _
    simp only [Prod.mk.injEq]
  refine ⟨X,f, IntegralLayer.ext ?_ ?_⟩
  · ext p
    change (p,0) ∈ f.graph ↔ p ∈ l.lo
    rw [hm]
    constructor
    · rintro ⟨s,rfl,hs⟩
      have hz : L.mkQ s = 0 := b.equivFun.injective (hs.trans b.equivFun.map_zero.symm)
      exact (Submodule.Quotient.mk_eq_zero L).1 hz
    · intro hp
      let s : l.hi := ⟨p, l.le hp⟩
      refine ⟨s,rfl,?_⟩
      have hz : L.mkQ s = 0 := (Submodule.Quotient.mk_eq_zero L).2 hp
      change b.equivFun (L.mkQ s) = 0
      rw [hz,map_zero]
  · ext p
    change (∃ x, (p,x) ∈ f.graph) ↔ p ∈ l.hi
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨s,rfl,_⟩ := (hm p x).1 hx
      exact s.property
    · intro hp
      let s : l.hi := ⟨p,hp⟩
      exact ⟨q s,(hm p _).2 ⟨s,rfl,rfl⟩⟩

def overToLayer (P : QuillenFreeZ) : Over P ⥤ IntegralLayer P where
  obj a := ofRoof a.hom
  map {a b} h := homOfLE <| (Roof.unique_factor_iff_layer_le a.hom b.hom).1
    ⟨h.left,Over.w h,fun t ht => Roof.comp_mono b.hom (ht.trans (Over.w h).symm)⟩

instance (P : QuillenFreeZ) : (overToLayer P).Faithful where
  map_injective {a b} {h k} _ := by
    apply Over.OverMorphism.ext
    exact Roof.comp_mono b.hom ((Over.w h).trans (Over.w k).symm)

instance (P : QuillenFreeZ) : (overToLayer P).Full where
  map_surjective {a b} h := by
    obtain ⟨t, ht, _⟩ := (Roof.unique_factor_iff_layer_le a.hom b.hom).2 (leOfHom h)
    exact ⟨Over.homMk t ht, Subsingleton.elim _ _⟩

instance (P : QuillenFreeZ) : (overToLayer P).EssSurj where
  mem_essImage l := by
    obtain ⟨X,f,h⟩ := realized l
    exact ⟨Over.mk f, ⟨eqToIso h⟩⟩

instance (P : QuillenFreeZ) : (overToLayer P).IsEquivalence where

def overEquivalence (P : QuillenFreeZ) : Over P ≌ IntegralLayer P :=
  (overToLayer P).asEquivalence

#print axioms realized
#print axioms overEquivalence
end IntegralLayer
end
end K124.QuillenFreeZ
