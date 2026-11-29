import GroundTheory.ProfiniteCohomology.RealPlaces.OrderTwo
import GroundTheory.ProfiniteCohomology.PoitouTate.PoitouTateNineTermGs

namespace K124

open CategoryTheory groupCohomology GroundTheory.ProfCoh

noncomputable section

private theorem continuousCohomologyOneEqZeroIff
    {k G : Type} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (A : Rep.{0} k G) [IsDiscreteRep A] (z : GroundTheory.ProfCoh.cocycles A 1) :
    cohomologyπ A 1 z = 0 ↔
      ∃ m : A, ∀ g : G, cochainOf A (cocycleι A 1 z) ![g] = A.ρ g m - m := by
  change ((cochainsComplex A).homologyπ 1).hom z = 0 ↔ _
  rw [homologyπ_eq_zero_iff, CochainComplex.prev_nat_succ]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨cochainOf A w Fin.elim0, fun g => ?_⟩
    have he := congrArg (fun c => cochainOf A c ![g]) hw
    rw [OrderTwo.cochainOf_d_zero] at he
    exact he.symm
  · rintro ⟨m, hm⟩
    refine ⟨mkCochain A (fun _ => m) (IsLocallyConstant.const m), ?_⟩
    apply cochainOf_injective
    funext v
    have hv : v = ![v 0] := by funext i; fin_cases i; rfl
    rw [hv, OrderTwo.cochainOf_d_zero]
    exact (hm (v 0)).symm

/-- The actual continuous cohomology kernel in degree one is zero if
every locally trivial locally constant cocycle is a coboundary. -/
theorem shaOneSubsingletonOfLocallyTrivialCocycles
    {G ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {H : ι → Type} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)] [∀ v, IsTopologicalGroup (H v)]
    (φ : ∀ v, H v →ₜ* G) (A : Rep.{0} (ULift.{0} ℤ) G) [IsDiscreteRep A]
    (hCob : ∀ z : G → A, IsLocallyConstant z →
      (∀ g h, z (g * h) = z g + A.ρ g (z h)) →
      (∀ v, ∃ m : A, ∀ u : H v, z (φ v u) = A.ρ (φ v u) m - m) →
      ∃ m : A, ∀ g : G, z g = A.ρ g m - m) :
    Subsingleton (ptSha φ A 1) := by
  letI : ∀ v : ι, IsDiscreteRep (Rep.res (φ v).toMonoidHom A) :=
    fun v => IsDiscreteRep.res (continuous_toMonoidHom (φ v)) A
  have hZero (a : ptSha φ A 1) : a = 0 := by
    apply Subtype.ext
    change a.val = 0
    obtain ⟨c, hc⟩ := cohomologyπ_surjective A 1 a.val
    let z (g : G) := cochainOf A (cocycleι A 1 c) ![g]
    have he (g : G) : (![g] : Fin 1 → G) = fun _ => g := by funext i; fin_cases i; rfl
    have hzCont : IsLocallyConstant z := by
      simp only [z, he]
      exact (((cochainsComplex A).iCycles 1).hom c).property.comp_continuous
        (continuous_pi fun _ => continuous_id)
    have hz (g h : G) : z (g * h) = z g + A.ρ g (z h) := by
      have hEq := OrderTwo.cocycle_one A c g h
      change A.ρ g (z h) - z (g * h) + z g = 0 at hEq
      calc
        z (g * h) = z (g * h) + (A.ρ g (z h) - z (g * h) + z g) := by rw [hEq, add_zero]
        _ = _ := by abel
    have hLocal (v : ι) : ∃ m : A, ∀ u : H v, z (φ v u) = A.ρ (φ v u) m - m := by
      have hRes := ptRes_eq_zero_of_mem_ptSha φ A a.property v
      let Av := Rep.res (φ v).toMonoidHom A
      let f : Av ⟶ Av := 𝟙 Av
      let p := (φ v).toMonoidHom
      let hp := continuous_toMonoidHom (φ v)
      change cohomologyMapAlong p hp f 1 a.val = 0 at hRes
      rw [← hc, cohomologyMapAlong_cohomologyπ] at hRes
      obtain ⟨m, hm⟩ := (continuousCohomologyOneEqZeroIff Av _).mp hRes
      refine ⟨m, fun u => ?_⟩
      have hv := hm u
      rw [cochainOf_cocycleι_cocyclesMapAlong] at hv
      have hpu : (p : H v → G) ∘ (![u] : Fin 1 → H v) = ![φ v u] := by
        funext i
        fin_cases i
        rfl
      change f.hom (cochainOf A (cocycleι A 1 c) (p ∘ ![u])) =
        A.ρ (φ v u) m - m at hv
      rw [hpu] at hv
      exact hv
    rw [← hc]
    exact (continuousCohomologyOneEqZeroIff A c).mpr (hCob z hzCont hz hLocal)
  exact ⟨fun x y => (hZero x).trans (hZero y).symm⟩

#print axioms shaOneSubsingletonOfLocallyTrivialCocycles

end

end K124
