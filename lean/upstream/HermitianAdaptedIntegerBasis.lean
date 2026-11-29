import HermitianIntegerSplitting
import HermitianUnimodularComplement
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Basis.Prod

namespace K124

open Module NumberField InfinitePlace Matrix MeasureTheory
open scoped Classical ComplexOrder

noncomputable section

/-- Over a PID an integral coordinate basis can begin with a vector on
which an integral functional is one, with the remaining vectors in its kernel. -/
theorem unitLineAdaptedBasis (R : Type*) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (n : ℕ) (f : (Fin (n + 1) → R) →ₗ[R] R) (v : Fin (n + 1) → R) (hv : f v = 1) :
    ∃ b : Basis (Unit ⊕ Fin n) R (Fin (n + 1) → R),
      b (Sum.inl ()) = v ∧ ∀ j, f (b (Sum.inr j)) = 0 := by
  let e := splitUnitFunctional f v hv
  have : Module.Finite R f.ker := inferInstance
  have hDim : finrank R f.ker = n := by
    have h := e.finrank_eq
    rw [finrank_fintype_fun_eq_card, Fintype.card_fin, finrank_prod, finrank_self] at h
    omega
  obtain ⟨k, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := R) (M := f.ker)
  have hk : k = n := by
    have hr : finrank R f.ker = k := by simpa using (Module.finrank_eq_card_basis b)
    exact hr.symm.trans hDim
  subst k
  let bProd := (Basis.singleton Unit R).prod b
  refine ⟨bProd.map e.symm, ?_, ?_⟩
  · rw [Basis.map_apply]
    change ((bProd (Sum.inl ())).1 : R) • v + ((bProd (Sum.inl ())).2 : Fin (n + 1) → R) = v
    rw [Basis.prod_apply_inl_fst, Basis.prod_apply_inl_snd, Basis.singleton_apply]
    simp
  · intro j
    rw [Basis.map_apply]
    change f (((bProd (Sum.inr j)).1 : R) • v + ((bProd (Sum.inr j)).2 : Fin (n + 1) → R)) = 0
    rw [Basis.prod_apply_inr_fst, zero_smul, zero_add]
    exact (bProd (Sum.inr j)).2.property

/-- A positive unimodular integral Hermitian form in ranks one through
three has a basis beginning with a unit vector and its orthogonal complement. -/
theorem quadraticHermitianAdaptedIntegerBasis (K : Type*) [Field K] [NumberField K] [IsCMField K]
    [IsPrincipalIdealRing (𝓞 K)] (hTwo : finrank ℚ K = 2)
    (w : {v : InfinitePlace K // IsComplex v})
    (hPlane : ZLattice.covolume (complexPlaceIntegerLattice K w) volume ≤ 1)
    (n : ℕ) (hr : n + 1 ≤ 3) (H : Matrix (Fin (n + 1)) (Fin (n + 1)) (𝓞 K))
    (hPos : ((complexPlaceIntegerHom K w).mapMatrix H).PosDef) (hUnit : IsUnit H.det) :
    ∃ b : Basis (Unit ⊕ Fin n) (𝓞 K) (Fin (n + 1) → 𝓞 K),
      hermitianIntegerPairing K H (b (Sum.inl ())) (b (Sum.inl ())) = 1 ∧
      ∀ j, hermitianIntegerPairing K H (b (Sum.inl ())) (b (Sum.inr j)) = 0 := by
  have hDet := positiveIntegralHermitianUnitDetOne K hTwo w H hPos hUnit
  obtain ⟨v, _, hv, _⟩ :=
    quadraticHermitianIntegerSplit K hTwo w hPlane (n + 1) (by omega) hr H hPos hDet
  obtain ⟨b, hb, h⟩ := unitLineAdaptedBasis (𝓞 K) n (hermitianIntegerFunctional K H v) v hv
  refine ⟨b, ?_, ?_⟩
  · simpa only [hb] using hv
  · intro j
    rw [hb]
    exact h j

#print axioms unitLineAdaptedBasis
#print axioms quadraticHermitianAdaptedIntegerBasis

end

end K124
