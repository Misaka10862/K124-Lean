import AdelicGlobalLatticeMembership
import Development.AbelianVarietyTheory.Proofs.UnitaryExistence.FiniteAdeleStrongApproximationModNat

namespace K124

open NumberField IsDedekindDomain HeightOneSpectrum Matrix
open scoped BigOperators Classical

noncomputable section

private theorem finiteCommonDenominator {R ι : Type*} [CommRing R] [IsDomain R]
    (s : Finset ι) (good : ι → R → Prop)
    (hmul : ∀ i a b, good i b → good i (a * b))
    (hex : ∀ i ∈ s, ∃ d, d ≠ 0 ∧ good i d) :
    ∃ d, d ≠ 0 ∧ ∀ i ∈ s, good i d := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨a, ha, hai⟩ := hex i (Finset.mem_insert_self i s)
    obtain ⟨b, hb, hbs⟩ := ih (fun j hj => hex j (Finset.mem_insert_of_mem hj))
    refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
    intro j hj
    rcases Finset.mem_insert.1 hj with hji | hjs
    · subst j
      rw [mul_comm]
      exact hmul i b a hai
    · exact hmul j a b (hbs j hjs)

private theorem finiteAdeleDenominator (K : Type) [Field K] [NumberField K]
    (a : FiniteAdeleRing (𝓞 K) K) :
    ∃ d : 𝓞 K, d ≠ 0 ∧ ∀ v : HeightOneSpectrum (𝓞 K),
      (algebraMap (𝓞 K) (v.adicCompletion K) d) * a v ∈ v.adicCompletionIntegers K := by
  let good (v : HeightOneSpectrum (𝓞 K)) (d : 𝓞 K) : Prop :=
    (algebraMap (𝓞 K) (v.adicCompletion K) d) * a v ∈ v.adicCompletionIntegers K
  have hfin : {v | a v ∉ v.adicCompletionIntegers K}.Finite := Filter.eventually_cofinite.1 a.2
  have hmul (v : HeightOneSpectrum (𝓞 K)) (b d : 𝓞 K) (hd : good v d) : good v (b * d) := by
    change (algebraMap (𝓞 K) (v.adicCompletion K) (b * d)) * a v ∈ v.adicCompletionIntegers K
    rw [map_mul, mul_assoc]
    exact mul_mem (coe_mem_adicCompletionIntegers v b) hd
  have hloc (v : HeightOneSpectrum (𝓞 K)) : ∃ d, d ≠ 0 ∧ good v d := by
    obtain ⟨d, hd, hda⟩ := adicCompletion.mul_nonZeroDivisor_mem_adicCompletionIntegers v (a v)
    refine ⟨d, nonZeroDivisors.ne_zero hd, ?_⟩
    change algebraMap (𝓞 K) (v.adicCompletion K) d * a v ∈ v.adicCompletionIntegers K
    rw [mul_comm]
    exact hda
  obtain ⟨d, hd, hbad⟩ := finiteCommonDenominator hfin.toFinset good hmul (fun v _ => hloc v)
  refine ⟨d, hd, ?_⟩
  intro v
  by_cases hv : a v ∈ v.adicCompletionIntegers K
  · exact mul_mem (coe_mem_adicCompletionIntegers v d) hv
  · exact hbad v (hfin.mem_toFinset.2 hv)

/-- One nonzero global integer makes every entry of a finite-adelic matrix integral at every place. -/
theorem finiteAdeleMatrixIntegralDenominator (K ι : Type) [Field K] [NumberField K]
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι (FiniteAdeleRing (𝓞 K) K)) :
    ∃ d : 𝓞 K, d ≠ 0 ∧ ∀ (v : HeightOneSpectrum (𝓞 K)) i j,
      algebraMap (𝓞 K) (v.adicCompletion K) d * (finiteAdeleMatrixAt K ι v A) i j ∈
        v.adicCompletionIntegers K := by
  let good (ij : ι × ι) (d : 𝓞 K) : Prop := ∀ v : HeightOneSpectrum (𝓞 K),
    algebraMap (𝓞 K) (v.adicCompletion K) d * (A ij.1 ij.2) v ∈ v.adicCompletionIntegers K
  have hmul (ij : ι × ι) (b d : 𝓞 K) (hd : good ij d) : good ij (b * d) := by
    intro v
    rw [map_mul, mul_assoc]
    exact mul_mem (coe_mem_adicCompletionIntegers v b) (hd v)
  obtain ⟨d, hd, hall⟩ := finiteCommonDenominator Finset.univ good hmul
    (fun ij _ => finiteAdeleDenominator K (A ij.1 ij.2))
  exact ⟨d, hd, fun v i j => hall (i, j) (Finset.mem_univ _) v⟩

/-- Strong approximation modulo a nonzero field multiple of the everywhere integral adeles. -/
theorem finiteAdeleApproximationModScalar (K : Type) [Field K] [NumberField K]
    (t : K) (ht : t ≠ 0) (a : FiniteAdeleRing (𝓞 K) K) :
    ∃ (x : K) (z : FiniteAdeleRing (𝓞 K) K), (∀ v, z v ∈ v.adicCompletionIntegers K) ∧
      a = algebraMap K _ x + algebraMap K _ t * z := by
  let e := algebraMap K (FiniteAdeleRing (𝓞 K) K)
  obtain ⟨x, z, hz, he⟩ := GlobalTheory.AdLat.exists_eq_algebraMap_add_nsmul K 1 (by decide) (e t⁻¹ * a)
  have h : e t * (e t⁻¹ * a) = a := by
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ ht, map_one, one_mul]
  rw [he, one_nsmul, mul_add, ← map_mul] at h
  exact ⟨t * x, z, hz, h.symm⟩

/-- Evaluation takes the inverse of a finite-adelic matrix unit to the local matrix inverse. -/
theorem finiteAdeleMatrixAt_inv (K ι : Type) [Field K] [NumberField K]
    [Fintype ι] [DecidableEq ι] (g : (Matrix ι ι (FiniteAdeleRing (𝓞 K) K))ˣ)
    (v : HeightOneSpectrum (𝓞 K)) :
    finiteAdeleMatrixAt K ι v g.inv = (finiteAdeleMatrixAt K ι v g.val)⁻¹ := by
  let e := finiteAdeleMatrixAt K ι v
  have hdet : IsUnit (e g.val).det :=
    (Matrix.isUnit_iff_isUnit_det (e g.val)).mp (g.isUnit.map e)
  have hprod : e g.inv * e g.val = 1 := by rw [← map_mul, g.inv_val, map_one]
  change e g.inv = (e g.val)⁻¹
  calc
    e g.inv = e g.inv * (e g.val * (e g.val)⁻¹) := by
      rw [Matrix.mul_nonsing_inv (e g.val) hdet, Matrix.mul_one]
    _ = (e g.inv * e g.val) * (e g.val)⁻¹ := (mul_assoc _ _ _).symm
    _ = (e g.val)⁻¹ := by rw [hprod, Matrix.one_mul]

/-- A vector in the adelic lattice admits a rational lattice approximation modulo an integral error. -/
theorem finiteAdeleLatticeRationalApproximation (K ι : Type) [Field K] [NumberField K]
    [Fintype ι] [DecidableEq ι] (g : (Matrix ι ι (FiniteAdeleRing (𝓞 K) K))ˣ)
    (t : K) (ht : t ≠ 0)
    (hT : ∀ (v : HeightOneSpectrum (𝓞 K)) i j,
      algebraMap K (v.adicCompletion K) t * (finiteAdeleMatrixAt K ι v g.inv) i j ∈
        v.adicCompletionIntegers K)
    (y : ι → FiniteAdeleRing (𝓞 K) K)
    (hY : ∀ (v : HeightOneSpectrum (𝓞 K)) i,
      (finiteAdeleMatrixAt K ι v g.inv *ᵥ (fun j => (y j) v)) i ∈ v.adicCompletionIntegers K) :
    ∃ (x : ι → K) (z : ι → FiniteAdeleRing (𝓞 K) K),
      (∀ i v, (z i) v ∈ v.adicCompletionIntegers K) ∧
      (∀ i, y i = algebraMap K _ (x i) + algebraMap K _ t * z i) ∧
      ∀ (v : HeightOneSpectrum (𝓞 K)) i,
        ((finiteAdeleMatrixAt K ι v g.val)⁻¹ *ᵥ (fun j => algebraMap K (v.adicCompletion K) (x j))) i ∈
          v.adicCompletionIntegers K := by
  choose x z hz he using fun i => finiteAdeleApproximationModScalar K t ht (y i)
  refine ⟨x, z, hz, he, ?_⟩
  intro v i
  rw [← finiteAdeleMatrixAt_inv K ι g v]
  let H := finiteAdeleMatrixAt K ι v g.inv
  let e := algebraMap K (v.adicCompletion K)
  let E := ∑ j, (e t * H i j) * (z j) v
  have hE : E ∈ v.adicCompletionIntegers K :=
    (v.adicCompletionIntegers K).toSubring.sum_mem fun j _ => mul_mem (hT v i j) (hz j v)
  have hCoord (j : ι) : (y j) v = e (x j) + e t * (z j) v :=
    congrArg (fun a : FiniteAdeleRing (𝓞 K) K => a v) (he j)
  have hSplit : (H *ᵥ (fun j => (y j) v)) i = (H *ᵥ (fun j => e (x j))) i + E := by
    change (∑ j, H i j * (y j) v) = (∑ j, H i j * e (x j)) + (∑ j, (e t * H i j) * (z j) v)
    simp only [hCoord, mul_add, Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ac_rfl
  have hL := hY v i
  change (H *ᵥ (fun j => (y j) v)) i ∈ v.adicCompletionIntegers K at hL
  rw [hSplit] at hL
  have hX := sub_mem hL hE
  rw [add_sub_cancel_right] at hX
  exact hX

#print axioms finiteAdeleMatrixIntegralDenominator
#print axioms finiteAdeleApproximationModScalar
#print axioms finiteAdeleMatrixAt_inv
#print axioms finiteAdeleLatticeRationalApproximation

end
end K124
