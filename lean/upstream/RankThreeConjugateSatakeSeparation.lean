import Development.AutomorphicArithmetic.AutomorphicVarieties.AutomorphicForms.StrongMultiplicityOne.Strong
import Development.AutomorphicArithmetic.AutomorphicVarieties.AutomorphicForms.BcDefs

/-! Use strong multiplicity one to locate a finite conjugate pair with different Satake data. -/

namespace K124

open NumberField IsDedekindDomain GlobalTheory.CuspRep UpperTheory.V.Af

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] [NumberField K] [IsCMField K]

/-- Two distinct cuspidal representations whose Satake parameters are exchanged
by field conjugation differ outside any prescribed finite set at a non-fixed
place. This supplies a place at which a separating Hecke operator can be sought. -/
theorem exists_conjugateSatake_difference (π πc : CuspSub K 3) (hne : π.V ≠ πc.V)
    (hSat : ∀ w : HeightOneSpectrum (𝓞 K), ∃ B, (CG.mk π).HasSat w B)
    (hConj : ∀ (w : HeightOneSpectrum (𝓞 K)) (B : Multiset ℂˣ),
      (CG.mk πc).HasSat w B ↔ (CG.mk π).HasSat (Bc.cPl w) B)
    (S : Set (HeightOneSpectrum (𝓞 K))) (hS : S.Finite) :
    ∃ w ∉ S, Bc.cPl w ≠ w ∧ ∃ (B B' : Multiset ℂˣ),
      (CG.mk π).HasSat w B ∧ (CG.mk π).HasSat (Bc.cPl w) B' ∧ B ≠ B' := by
  classical
  by_contra hnone
  have hOutside : ∀ᶠ w in Filter.cofinite, w ∉ S := by
    apply Filter.eventually_cofinite.2
    exact hS.subset fun _ hx ↦ not_not.mp hx
  apply hne
  apply UpperTheory.V.Af.strongMultOneC K 3 π πc
  filter_upwards [hOutside] with w hw
  obtain ⟨B, hB⟩ := hSat w
  have hB' : (CG.mk π).HasSat (Bc.cPl w) B := by
    by_cases hfix : Bc.cPl w = w
    · rwa [hfix]
    · obtain ⟨C, hC⟩ := hSat (Bc.cPl w)
      have he : B = C := by
        by_contra hDiff
        exact hnone ⟨w, hw, hfix, B, C, hB, hC, hDiff⟩
      rwa [he]
  have hBc := (hConj w B).2 hB'
  rw [CG.hasSat_mk] at hB hBc
  exact ⟨B, hB, hBc⟩

#print axioms exists_conjugateSatake_difference

end

end K124
