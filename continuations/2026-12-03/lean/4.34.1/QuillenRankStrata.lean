import QuillenZSplitRoofs
import Mathlib.RingTheory.Noetherian.Orzech
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! Rank filtration of the graph model of Quillen's category of free integer modules. -/

namespace K124.QuillenFreeZ
open CategoryTheory Module
noncomputable section

theorem rank_mono {X Y : QuillenFreeZ} (f : X ⟶ Y) : X.rank ≤ Y.rank := by
  obtain ⟨S, p, _, hp, _⟩ := f.exists_splitSpan
  have h₁ := LinearMap.finrank_le_finrank_of_surjective hp
  have h₂ := LinearMap.finrank_le_finrank_of_injective (f := S.subtype) S.injective_subtype
  have hr (T : QuillenFreeZ) : finrank ℤ (ModuleAt T) = T.rank := by
    simpa using Module.finrank_eq_card_basis (Pi.basisFun ℤ (Fin T.rank))
  simpa only [hr] using h₁.trans h₂

/-- An isomorphism of coordinate modules, regarded as a total graph roof. -/
def Roof.ofLinearIso {X Y : QuillenFreeZ} (e : ModuleAt X ≃ₗ[ℤ] ModuleAt Y) : Roof X Y where
  graph := LinearMap.ker (LinearMap.fst ℤ (ModuleAt Y) (ModuleAt X) -
    e.toLinearMap.comp (LinearMap.snd ℤ (ModuleAt Y) (ModuleAt X)))
  singleValued := by
    intro y x x' hx hx'
    change y - e x = 0 at hx
    change y - e x' = 0 at hx'
    exact e.injective ((sub_eq_zero.mp hx).symm.trans (sub_eq_zero.mp hx'))
  saturated := by
    intro _ _ y _
    exact ⟨e.symm y, sub_eq_zero.mpr (e.apply_symm_apply y).symm⟩
  surjective := fun x => ⟨e x, sub_self _⟩

@[simp] theorem Roof.mem_ofLinearIso {X Y : QuillenFreeZ} (e : ModuleAt X ≃ₗ[ℤ] ModuleAt Y)
    (y : ModuleAt Y) (x : ModuleAt X) : (y,x) ∈ (Roof.ofLinearIso e).graph ↔ y = e x :=
  sub_eq_zero

private theorem eq_of_graph {X Y : QuillenFreeZ} {f g : Roof X Y} (h : f.graph = g.graph) : f = g := by
  cases f; cases g; cases h; rfl

/-- A graph roof between objects in one rank stratum has full domain and
is the graph of a unique integral linear isomorphism. -/
theorem existsUnique_linearIso_of_rank_eq {X Y : QuillenFreeZ} (f : X ⟶ Y)
    (hRank : X.rank = Y.rank) : ∃! e : ModuleAt X ≃ₗ[ℤ] ModuleAt Y, Roof.ofLinearIso e = f := by
  obtain rfl : X = Y := by cases X; cases Y; congr
  obtain ⟨S, p, ⟨r, hr⟩, hp, hg⟩ := f.exists_splitSpan
  let t := p.comp r
  have hs : Function.Surjective t := by
    intro x
    obtain ⟨s, rfl⟩ := hp x
    exact ⟨s.val, congrArg p (hr s)⟩
  have hi : Function.Injective t := IsNoetherian.injective_of_surjective_endomorphism t hs
  let e := LinearEquiv.ofBijective t ⟨hi, hs⟩
  have htotal (y : ModuleAt X) : ((r y : S) : ModuleAt X) = y :=
    hi (congrArg p (hr (r y)))
  have hf : Roof.ofLinearIso e.symm = f := by
    apply eq_of_graph
    ext ⟨y,x⟩
    rw [Roof.mem_ofLinearIso, hg]
    constructor
    · rintro rfl
      refine ⟨r (e.symm x), htotal _, ?_⟩
      exact e.apply_symm_apply x
    · rintro ⟨s, rfl, rfl⟩
      apply e.injective
      exact (congrArg p (hr s)).trans (e.apply_symm_apply _).symm
  refine ⟨e.symm, hf, ?_⟩
  intro d hd
  have h := hd.trans hf.symm
  apply LinearEquiv.ext
  intro x
  have hx : (d x,x) ∈ (Roof.ofLinearIso d).graph := (Roof.mem_ofLinearIso _ _ _).mpr rfl
  rw [h, Roof.mem_ofLinearIso] at hx
  exact hx

@[simp] theorem Roof.ofLinearIso_refl (X : QuillenFreeZ) :
    Roof.ofLinearIso (LinearEquiv.refl ℤ (ModuleAt X)) = 𝟙 X := by
  apply eq_of_graph
  ext ⟨y,x⟩
  rw [Roof.mem_ofLinearIso]
  change y = x ↔ y - x = 0
  exact sub_eq_zero.symm

@[simp] theorem Roof.ofLinearIso_trans {X Y Z : QuillenFreeZ}
    (e : ModuleAt X ≃ₗ[ℤ] ModuleAt Y) (d : ModuleAt Y ≃ₗ[ℤ] ModuleAt Z) :
    (Roof.ofLinearIso (e.trans d) : X ⟶ Z) = @CategoryStruct.comp QuillenFreeZ _ X Y Z (Roof.ofLinearIso e) (Roof.ofLinearIso d) := by
  apply eq_of_graph
  ext ⟨z,x⟩
  rw [Roof.mem_ofLinearIso]
  change z = d (e x) ↔ ∃ y, (z,y) ∈ (Roof.ofLinearIso d).graph ∧ (y,x) ∈ (Roof.ofLinearIso e).graph
  simp only [Roof.mem_ofLinearIso]
  exact ⟨fun h => ⟨e x, h, rfl⟩, fun ⟨_, h, rfl⟩ => h⟩

/-- The categorical isomorphism associated to an integral change of coordinates. -/
def isoOfLinearIso {X Y : QuillenFreeZ} (e : ModuleAt X ≃ₗ[ℤ] ModuleAt Y) : X ≅ Y where
  hom := Roof.ofLinearIso e
  inv := Roof.ofLinearIso e.symm
  hom_inv_id := by rw [← Roof.ofLinearIso_trans]; simp
  inv_hom_id := by rw [← Roof.ofLinearIso_trans]; simp

/-- In the Quillen rank filtration exactly the isomorphisms preserve rank. -/
theorem isIso_iff_rank_eq {X Y : QuillenFreeZ} (f : X ⟶ Y) : IsIso f ↔ X.rank = Y.rank := by
  constructor
  · intro h
    exact Nat.le_antisymm (rank_mono f) (rank_mono (inv f))
  · intro h
    obtain ⟨e, rfl, _⟩ := existsUnique_linearIso_of_rank_eq f h
    exact (isoOfLinearIso e).isIso_hom

/-- The whole endomorphism monoid of a rank object is the integral general linear group.
The equivalence respects the categorical multiplication convention. -/
def rankStratumEndEquiv (X : QuillenFreeZ) :
    (ModuleAt X ≃ₗ[ℤ] ModuleAt X) ≃* CategoryTheory.End X := by
  let φ : (ModuleAt X ≃ₗ[ℤ] ModuleAt X) →* CategoryTheory.End X :=
    { toFun := Roof.ofLinearIso, map_one' := Roof.ofLinearIso_refl X
      map_mul' := fun e d => Roof.ofLinearIso_trans d e }
  exact MulEquiv.ofBijective φ ⟨by
       intro e d he
       apply LinearEquiv.ext
       intro x
       have hx : (e x,x) ∈ (Roof.ofLinearIso e).graph := (Roof.mem_ofLinearIso _ _ _).mpr rfl
       change Roof.ofLinearIso e = Roof.ofLinearIso d at he
       rw [he, Roof.mem_ofLinearIso] at hx
       exact hx,
     fun f => (existsUnique_linearIso_of_rank_eq f rfl).exists⟩

#print axioms rank_mono
#print axioms existsUnique_linearIso_of_rank_eq
#print axioms isIso_iff_rank_eq
#print axioms rankStratumEndEquiv

end
end K124.QuillenFreeZ
