import RankThreeConjugateSatakeSeparation
import Development.AutomorphicArithmetic.AutomorphicVarieties.BuildingsResidueChars.SatakeParametersComplexConjugate
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Algebra.BigOperators.Ring.Multiset

/-! For determinant-one rank-three parameters, the first Hecke eigenvalue
separates distinct conjugate Satake multisets. -/

namespace K124

open NumberField IsDedekindDomain GlobalTheory.CuspRep UpperTheory.V.Af

noncomputable section

set_option maxRecDepth 12000
set_option maxHeartbeats 3800000
set_option backward.isDefEq.respectTransparency false

private abbrev satakeSum {F : Type} [Field F] (B : Multiset Fˣ) :=
  (B.map ((↑) : Fˣ → F)).sum

private theorem inverse_first_eq_of_product_one {F : Type} [Field F]
    (a b c : Fˣ) (hp : a * b * c = 1) : a⁻¹ = b * c := by
  calc
    _ = a⁻¹ * (a * b * c) := by rw [hp, mul_one]
    _ = _ := by group

/-- In rank three, the trace and inverse trace agree at determinant one
only if the entire multiset is invariant under inversion. -/
theorem satakeTriple_inv_eq_of_trace_eq {F : Type} [Field F] (B : Multiset Fˣ)
    (hc : B.card = 3) (hp : B.prod = 1)
    (ht : satakeSum B = satakeSum (B.map (·⁻¹))) : B.map (·⁻¹) = B := by
  have hOne : (1 : Fˣ) ∈ B := by
    induction B using Multiset.induction_on with
    | empty => simp at hc
    | cons a B _ =>
      have hcard : B.card = 2 := by rw [Multiset.card_cons] at hc; omega
      obtain ⟨b, c, rfl⟩ := Multiset.card_eq_two.mp hcard
      have hprod : a * b * c = 1 := by simpa [mul_assoc] using hp
      have ha : a⁻¹ = b * c := inverse_first_eq_of_product_one a b c hprod
      have hb : b⁻¹ = a * c :=
        inverse_first_eq_of_product_one b a c (by simpa only [mul_comm b a] using hprod)
      have hc' : c⁻¹ = a * b :=
        inverse_first_eq_of_product_one c a b (by rw [mul_assoc c a b, mul_comm c (a * b)]; exact hprod)
      have hv : (a : F) * (b : F) * (c : F) = 1 := congrArg Units.val hprod
      have heq : (a : F) + (b : F) + (c : F) =
          (b : F) * (c : F) + (a : F) * (c : F) + (a : F) * (b : F) := by
        simpa [satakeSum, ha, hb, hc', add_assoc] using ht
      have hz : ((a : F) - 1) * ((b : F) - 1) * ((c : F) - 1) = 0 := by
        calc
          _ = ((a : F) * (b : F) * (c : F) - 1) +
              ((a : F) + (b : F) + (c : F) -
                ((b : F) * (c : F) + (a : F) * (c : F) + (a : F) * (b : F))) := by ring
          _ = 0 := by simp only [hv, heq, sub_self, add_zero]
      rcases mul_eq_zero.mp hz with h | h
      · rcases mul_eq_zero.mp h with h | h
        · have : a = 1 := Units.ext (sub_eq_zero.mp h)
          simp [this]
        · have : b = 1 := Units.ext (sub_eq_zero.mp h)
          simp [this]
      · have : c = 1 := Units.ext (sub_eq_zero.mp h)
        simp [this]
  obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hOne
  have hcard : R.card = 2 := by rw [Multiset.card_cons] at hc; omega
  obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp hcard
  have hab : a * b = 1 := by simpa using hp
  have hb : b = a⁻¹ := by
    calc
      _ = a⁻¹ * (a * b) := by group
      _ = _ := by rw [hab, mul_one]
  rw [hb]
  change Multiset.map (fun x : Fˣ => x⁻¹) (1 ::ₘ a ::ₘ a⁻¹ ::ₘ 0) =
    1 ::ₘ a ::ₘ a⁻¹ ::ₘ 0
  simp only [Multiset.map_cons, Multiset.map_zero, inv_one, inv_inv]
  exact congrArg (Multiset.cons 1) (Multiset.cons_swap a⁻¹ a 0)

/-- At a conjugate pair where the actual rank-three Satake multisets differ,
it suffices to compare their first symmetric functions. -/
theorem exists_conjugateSatake_trace_difference {K : Type} [Field K] [NumberField K] [IsCMField K]
    (π πc : CuspSub K 3) (hne : π.V ≠ πc.V) (hCsd : π.IsCsd)
    (hSat : ∀ w : HeightOneSpectrum (𝓞 K), ∃ B, (CG.mk π).HasSat w B)
    (hConj : ∀ (w : HeightOneSpectrum (𝓞 K)) (B : Multiset ℂˣ),
      (CG.mk πc).HasSat w B ↔ (CG.mk π).HasSat (Bc.cPl w) B)
    (S : Set (HeightOneSpectrum (𝓞 K))) (hS : S.Finite)
    (hProd : ∀ w ∉ S, ∀ B, (CG.mk π).HasSat w B → B.card = 3 ∧ B.prod = 1) :
    ∃ w ∉ S, Bc.cPl w ≠ w ∧ ∃ (B B' : Multiset ℂˣ),
      (CG.mk π).HasSat w B ∧ (CG.mk π).HasSat (Bc.cPl w) B' ∧ satakeSum B ≠ satakeSum B' := by
  obtain ⟨w, hw, hnePlace, B, B', hB, hB', hneSat⟩ :=
    exists_conjugateSatake_difference π πc hne hSat hConj S hS
  have hflip : B'.map (·⁻¹) = B :=
    CG.HasSat.unique ((UpperTheory.satake_parameters_complex_conjugate K w).1 3 π hCsd B' hB') hB
  have hflip' : B.map (·⁻¹) = B' := by
    rw [← hflip, Multiset.map_map]
    simp
  obtain ⟨hc, hp⟩ := hProd w hw B hB
  refine ⟨w, hw, hnePlace, B, B', hB, hB', fun ht ↦ hneSat ?_⟩
  have he : satakeSum B = satakeSum (B.map (·⁻¹)) := by rwa [hflip']
  exact (satakeTriple_inv_eq_of_trace_eq B hc hp he).symm.trans hflip'

#print axioms satakeTriple_inv_eq_of_trace_eq
#print axioms exists_conjugateSatake_trace_difference

end

end K124
