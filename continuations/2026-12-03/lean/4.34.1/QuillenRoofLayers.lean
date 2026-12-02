import QuillenRankStrata

/-! The ordered layers in Quillen's rank filtration.
For two actual graph roofs with the same target, layer inclusion is equivalent to the
existence of a unique intervening roof in the category over that target. -/

namespace K124.QuillenFreeZ
open CategoryTheory
noncomputable section

namespace Roof
variable {X Y P : QuillenFreeZ}

def upper (f : X ⟶ P) : Submodule ℤ (ModuleAt P) where
  carrier := {p | ∃ x, (p,x) ∈ f.graph}
  zero_mem' := ⟨0, f.graph.zero_mem⟩
  add_mem' := fun ⟨x,hx⟩ ⟨z,hz⟩ => ⟨x+z, f.graph.add_mem hx hz⟩
  smul_mem' := fun n _ ⟨x,hx⟩ => ⟨n • x, f.graph.smul_mem n hx⟩

def lower (f : X ⟶ P) : Submodule ℤ (ModuleAt P) where
  carrier := {p | (p,0) ∈ f.graph}
  zero_mem' := f.graph.zero_mem
  add_mem' := by
    intro p q hp hq
    simpa using f.graph.add_mem hp hq
  smul_mem' := by
    intro n p hp
    simpa using f.graph.smul_mem n hp

theorem lower_le_upper (f : X ⟶ P) : f.lower ≤ f.upper := fun _ h => ⟨0, h⟩

theorem lower_saturated (f : X ⟶ P) (n : ℤ) (hn : n ≠ 0) (p : ModuleAt P)
    (hp : n • p ∈ f.lower) : p ∈ f.lower := by
  obtain ⟨x,hx⟩ := f.saturated n hn p ⟨0,hp⟩
  have hzero : n • x = 0 := f.singleValued (f.graph.smul_mem n hx) hp
  have he : x = 0 := smul_right_injective _ hn (hzero.trans (smul_zero n).symm)
  change (p,0) ∈ f.graph
  simpa only [he] using hx

private theorem transport {f : X ⟶ P} {g : Y ⟶ P} (hlo : g.lower ≤ f.lower)
    {p q : ModuleAt P} {x : ModuleAt X} {y : ModuleAt Y}
    (hp : (p,y) ∈ g.graph) (hq : (q,y) ∈ g.graph) (hqx : (q,x) ∈ f.graph) : (p,x) ∈ f.graph := by
  have hdiff : (p - q, (0 : ModuleAt Y)) ∈ g.graph := by
    simpa only [Prod.mk_sub_mk, sub_self] using g.graph.sub_mem hp hq
  have hd : (p-q,(0 : ModuleAt X)) ∈ f.graph := hlo hdiff
  simpa only [Prod.mk_add_mk, sub_add_cancel, zero_add] using f.graph.add_mem hd hqx

private def middleGraph (f : X ⟶ P) (g : Y ⟶ P) :
    Submodule ℤ (ModuleAt Y × ModuleAt X) where
  carrier := {a | ∃ p, (p,a.1) ∈ g.graph ∧ (p,a.2) ∈ f.graph}
  zero_mem' := ⟨0,g.graph.zero_mem,f.graph.zero_mem⟩
  add_mem' := by
    rintro a b ⟨p,hp,fp⟩ ⟨q,hq,fq⟩
    exact ⟨p+q,g.graph.add_mem hp hq,f.graph.add_mem fp fq⟩
  smul_mem' := by
    rintro n a ⟨p,hp,fp⟩
    exact ⟨n • p,g.graph.smul_mem n hp,f.graph.smul_mem n fp⟩

/-- The arrow between marked subquotients when one layer lies in another. -/
def layerFactor (f : X ⟶ P) (g : Y ⟶ P)
    (hlo : g.lower ≤ f.lower) (hup : f.upper ≤ g.upper) : X ⟶ Y where
  graph := middleGraph f g
  singleValued := by
    rintro y x x' ⟨p,hp,fp⟩ ⟨q,hq,fq⟩
    exact f.singleValued fp (transport hlo hp hq fq)
  saturated := by
    rintro n hn y ⟨x,p,hp,fp⟩
    obtain ⟨q,hq⟩ := g.surjective y
    have hqx : (n • q,x) ∈ f.graph := transport hlo (g.graph.smul_mem n hq) hp fp
    obtain ⟨z,hz⟩ := f.saturated n hn q ⟨x,hqx⟩
    exact ⟨z,q,hq,hz⟩
  surjective := by
    intro x
    obtain ⟨p,hp⟩ := f.surjective x
    obtain ⟨y,hy⟩ := hup (show p ∈ f.upper from ⟨x,hp⟩)
    exact ⟨y,p,hy,hp⟩

private theorem graph_ext {f g : X ⟶ Y} (h : f.graph = g.graph) : f = g := by
  cases f; cases g; cases h; rfl

theorem layerFactor_comp (f : X ⟶ P) (g : Y ⟶ P) (hlo : g.lower ≤ f.lower) (hup : f.upper ≤ g.upper) :
    layerFactor f g hlo hup ≫ g = f := by
  apply graph_ext
  ext ⟨p,x⟩
  change (∃ y, (p,y) ∈ g.graph ∧ ∃ q, (q,y) ∈ g.graph ∧ (q,x) ∈ f.graph) ↔ _
  refine ⟨fun ⟨y,hp,q,hq,fq⟩ => transport hlo hp hq fq, ?_⟩
  intro hp
  obtain ⟨y,hy⟩ := hup (show p ∈ f.upper from ⟨x,hp⟩)
  exact ⟨y,hy,p,hy,hp⟩

theorem comp_mono {f₁ f₂ : X ⟶ Y} (g : Y ⟶ P) (h : f₁ ≫ g = f₂ ≫ g) : f₁ = f₂ := by
  apply graph_ext
  ext ⟨y,x⟩
  obtain ⟨p,hp⟩ := g.surjective y
  have test (a : X ⟶ Y) : (p,x) ∈ (a ≫ g).graph ↔ (y,x) ∈ a.graph := by
    change (∃ z, (p,z) ∈ g.graph ∧ (z,x) ∈ a.graph) ↔ _
    exact ⟨fun ⟨z,hz,ha⟩ => (g.singleValued hz hp) ▸ ha, fun ha => ⟨y,hp,ha⟩⟩
  rw [← test f₁, ← test f₂, h]

/-- The morphisms in the category over P are precisely the arrows of the
ordered set of layers, with the upper inclusion forward and the lower reversed. -/
theorem unique_factor_iff_layer_le (f : X ⟶ P) (g : Y ⟶ P) :
    (∃! t : X ⟶ Y, t ≫ g = f) ↔ g.lower ≤ f.lower ∧ f.upper ≤ g.upper := by
  constructor
  · rintro ⟨t,rfl,_⟩
    constructor
    · intro p hp
      change ∃ y, (p,y) ∈ g.graph ∧ (y,0) ∈ t.graph
      exact ⟨0,hp,t.graph.zero_mem⟩
    · rintro p ⟨x,y,hy,_⟩
      exact ⟨y,hy⟩
  · rintro ⟨hlo,hup⟩
    exact ⟨layerFactor f g hlo hup, layerFactor_comp _ _ _ _, fun t ht =>
      comp_mono g (ht.trans (layerFactor_comp _ _ _ _).symm)⟩

#print axioms lower_saturated
#print axioms layerFactor_comp
#print axioms unique_factor_iff_layer_le
end Roof
end
end K124.QuillenFreeZ
