import Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.SemisimpleLevels.FixedUnr

namespace K124

open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
  GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL
  GlobalTheory.GalOfCusp GlobalTheory.CuspRep Polynomial

attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

open private link link_all eq_one_of_dvd from
  Development.AutomorphicArithmetic.AutomorphicVarieties.ModularityArgument.SemisimpleLevels.FixedUnr

set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

/-- Separated unramified Weil factors force a Weil–Deligne parameter to be unramified. -/
theorem wdUnramifiedOfSeparatedFactors
    {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    {n : ℕ} (w : HeightOneSpectrum (𝓞 F)) (A : ValuationSubring Ω) (h : IsPlaceOver A w)
    (x : WD h) (μ : Fin n → Weil h →* ℂˣ)
    (hPol : ∀ s : Weil h, x.charPol s = ∏ i, (X - C (μ i s : ℂ)))
    (hUnit : ∀ i (s : Ine (F := F) A), μ i (ineIncl h s) = 1)
    (hNo : ∀ i j, ∃ s : Weil h, (μ i s : ℂ) ≠ ((normV w : ℕ) : ℂ) ^ deg s * μ j s) :
    x.unr := by
  obtain ⟨m, b, hb⟩ := x.exists_rep
  have hPoly (s : Weil h) : (b.ρ s).charpoly = ∏ i, (X - C (μ i s : ℂ)) := by
    rw [← WD.charPol_mk, hb, hPol]
  have hMono : b.N = 0 := by
    by_contra hn
    obtain ⟨i, j, he⟩ := link b μ hPoly hn
    obtain ⟨s, hs⟩ := hNo i j
    exact hs (link_all μ hUnit he s)
  rw [← hb, WD.unr_mk]
  refine ⟨hMono, fun t => eq_one_of_dvd _ (b.semisimple _) (n := n) ?_⟩
  rw [hPoly]
  simp [hUnit]

/-- The local correspondence carries the unramified parameter to a spherical representation. -/
theorem sphericalOfSeparatedUnramifiedFactors
    {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    {n : ℕ} (w : HeightOneSpectrum (𝓞 F)) (A : ValuationSubring Ω) (h : IsPlaceOver A w)
    (rc : IrrGL (w.adicCompletion F) → WD h) (hRec : IsRec h rc)
    (σ : SmIrr (GL (Fin n) (w.adicCompletion F))) (μ : Fin n → Weil h →* ℂˣ)
    (hPol : ∀ s : Weil h, (rc (algNorm σ)).charPol s = ∏ i, (X - C (μ i s : ℂ)))
    (hUnit : ∀ i (s : Ine (F := F) A), μ i (ineIncl h s) = 1)
    (hNo : ∀ i j, ∃ s : Weil h, (μ i s : ℂ) ≠ ((normV w : ℕ) : ℂ) ^ deg s * μ j s) :
    GlobalTheory.SmGL.IsSpherical σ.ρ := by
  have hUnr := wdUnramifiedOfSeparatedFactors w A h (rc (algNorm σ)) μ hPol hUnit hNo
  obtain ⟨_, _, _, _, H⟩ := hRec
  obtain ⟨v, hv0, hv⟩ := UpperTheory.hasFixed_of_algNorm_fixed_ne_bot F w n σ _ le_rfl ((H.sph _).2 hUnr)
  exact (Submodule.ne_bot_iff _).2 ⟨v, GlobalTheory.Parabolic.mem_fixed.2 hv, hv0⟩

#print axioms wdUnramifiedOfSeparatedFactors
#print axioms sphericalOfSeparatedUnramifiedFactors

end K124
