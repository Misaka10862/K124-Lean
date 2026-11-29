import FinitePlaceRationalMatrixApprox
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing

namespace K124

open NumberField IsDedekindDomain HeightOneSpectrum Matrix Filter
open scoped Classical

noncomputable section

/-- Evaluate a finite-adelic matrix in the completion at a finite place. -/
abbrev finiteAdeleMatrixAt (K : Type*) [Field K] [NumberField K]
    (ι : Type*) [Fintype ι] [DecidableEq ι] (v : HeightOneSpectrum (𝓞 K)) :
    Matrix ι ι (FiniteAdeleRing (𝓞 K) K) →+* Matrix ι ι (v.adicCompletion K) :=
  (RestrictedProduct.evalRingHom (fun w : HeightOneSpectrum (𝓞 K) => w.adicCompletion K) v).mapMatrix

/-- An invertible finite-adelic matrix belongs to the integral general linear
group at all but finitely many finite places. -/
theorem finiteAdeleMatrixEventuallyIntegralUnit (K : Type*) [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (g : (Matrix ι ι (FiniteAdeleRing (𝓞 K) K))ˣ) :
    ∀ᶠ v in Filter.cofinite, ∃ P : Matrix ι ι (v.adicCompletionIntegers K), IsUnit P ∧
      (v.adicCompletionIntegers K).subtype.mapMatrix P = finiteAdeleMatrixAt K ι v g.val := by
  have hVal : ∀ᶠ v in Filter.cofinite, ∀ i j,
      ((finiteAdeleMatrixAt K ι v) g.val) i j ∈ v.adicCompletionIntegers K :=
    Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => (g.val i j).2
  have hInv : ∀ᶠ v in Filter.cofinite, ∀ i j,
      ((finiteAdeleMatrixAt K ι v) g.inv) i j ∈ v.adicCompletionIntegers K :=
    Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => (g.inv i j).2
  filter_upwards [hVal, hInv] with v hv hi
  let e := finiteAdeleMatrixAt K ι v
  let ρ := (v.adicCompletionIntegers K).subtype
  let P : Matrix ι ι (v.adicCompletionIntegers K) := Matrix.of fun i j => ⟨(e g.val) i j, hv i j⟩
  let Q : Matrix ι ι (v.adicCompletionIntegers K) := Matrix.of fun i j => ⟨(e g.inv) i j, hi i j⟩
  have hP : ρ.mapMatrix P = e g.val := rfl
  have hQ : ρ.mapMatrix Q = e g.inv := rfl
  have hinj : Function.Injective (ρ.mapMatrix : Matrix ι ι (v.adicCompletionIntegers K) →+*
      Matrix ι ι (v.adicCompletion K)) := by
    intro X Y h
    apply Matrix.ext
    intro i j
    exact Subtype.ext (congrFun (congrFun h i) j)
  have hPQ : P * Q = 1 := by
    apply hinj
    rw [map_mul, hP, hQ, ← map_mul, g.val_inv, map_one, map_one]
  have hQP : Q * P = 1 := by
    apply hinj
    rw [map_mul, hP, hQ, ← map_mul, g.inv_val, map_one, map_one]
  exact ⟨P, ⟨⟨P, Q, hPQ, hQP⟩, rfl⟩, hP⟩

/-- Every invertible finite-adelic matrix determines local rational bases
that match its local right cosets and are the identity off a finite set. -/
theorem finiteAdeleMatrixRationalLocalBases (K : Type*) [Field K] [NumberField K]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (g : (Matrix ι ι (FiniteAdeleRing (𝓞 K) K))ˣ) :
    ∃ S : Set (HeightOneSpectrum (𝓞 K)), S.Finite ∧
      ∃ B : HeightOneSpectrum (𝓞 K) → Matrix ι ι K,
        (∀ v ∉ S, B v = 1) ∧ (∀ v, IsUnit (B v)) ∧
        ∀ v, ∃ P : Matrix ι ι (v.adicCompletionIntegers K), IsUnit P ∧
          (algebraMap K (v.adicCompletion K)).mapMatrix (B v) =
            finiteAdeleMatrixAt K ι v g.val * (v.adicCompletionIntegers K).subtype.mapMatrix P := by
  let good (v : HeightOneSpectrum (𝓞 K)) : Prop :=
    ∃ P : Matrix ι ι (v.adicCompletionIntegers K), IsUnit P ∧
      (v.adicCompletionIntegers K).subtype.mapMatrix P = finiteAdeleMatrixAt K ι v g.val
  let S : Set (HeightOneSpectrum (𝓞 K)) := {v | ¬ good v}
  have hFin : S.Finite := Filter.eventually_cofinite.1 (finiteAdeleMatrixEventuallyIntegralUnit K g)
  have localAt (v : HeightOneSpectrum (𝓞 K)) := finitePlaceRationalBasisInLocalCoset K v
    (finiteAdeleMatrixAt K ι v g.val) (g.isUnit.map (finiteAdeleMatrixAt K ι v))
  let C (v : HeightOneSpectrum (𝓞 K)) := Classical.choose (localAt v)
  have hChosen (v : HeightOneSpectrum (𝓞 K)) := Classical.choose_spec (localAt v)
  let B (v : HeightOneSpectrum (𝓞 K)) := if v ∈ S then C v else 1
  refine ⟨S, hFin, B, ?_, ?_, ?_⟩
  · intro v hv
    simp [B, hv]
  · intro v
    by_cases hv : v ∈ S
    · simpa [B, hv, C] using (hChosen v).1
    · simp [B, hv]
  · intro v
    by_cases hv : v ∈ S
    · simpa [B, hv, C] using (hChosen v).2
    · obtain ⟨P, ⟨u, hu⟩, hP⟩ := (not_not.mp hv : good v)
      let ρ := (v.adicCompletionIntegers K).subtype
      let e := algebraMap K (v.adicCompletion K)
      have hP' : ρ.mapMatrix u.val = finiteAdeleMatrixAt K ι v g.val := by rw [hu]; exact hP
      refine ⟨u.inv, (u⁻¹).isUnit, ?_⟩
      change e.mapMatrix (B v) = finiteAdeleMatrixAt K ι v g.val * ρ.mapMatrix u.inv
      have hB : B v = 1 := if_neg hv
      rw [hB, ← hP', ← map_mul, u.val_inv, map_one, map_one]

#print axioms finiteAdeleMatrixEventuallyIntegralUnit
#print axioms finiteAdeleMatrixRationalLocalBases

end

end K124
