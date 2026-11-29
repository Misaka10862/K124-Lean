import UnitaryFullPolynomialRepresentation
import UnitaryNormOneRoots

/-! Identify the actual rational stabilizer actions on the bidegree space. -/

namespace K124.UnitaryPolynomial

open NumberField InfinitePlace Module Matrix MvPolynomial
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
open GlobalTheory.BCT GlobalTheory.BCT.TraceBlocks
open scoped ComplexConjugate

noncomputable section

variable (K : Type) [Field K] [NumberField K] [IsCMField K]

/-- The rational stabilizer of the standard lattice at all finite places. -/
def polynomialStabilizer : Subgroup (UE K 3) :=
  (finiteUnitaryStandardLevel K 3).comap finPtHom

/-- Orders of the actual embedded norm-one integer units. -/
def NormOneRootsMatch (w : InfinitePlace K) (r : ℕ) : Prop :=
  ∀ z : ℂˣ, (∃ a : 𝓞 K, IsCMField.ringOfIntegersComplexConj K a * a = 1 ∧
    w.embedding (a : K) = (z : ℂ)) ↔ z ∈ rootsOfUnity r ℂ

private def monomialArgument {r : ℕ} (σ : Equiv.Perm (Fin 3)) (u : Fin 3 → rootsOfUnity r ℂ) :
    CoordinateMatrix ℂ := Matrix.of fun i j => if j = σ i then ((u i : ℂˣ) : ℂ) else 0

private theorem argument_injective (w : InfinitePlace K) : Function.Injective (unitaryArgument K w) := by
  intro a b h
  apply inv_injective
  apply Subtype.ext
  apply _root_.Units.ext
  apply Matrix.ext
  intro i j
  exact w.embedding.injective (congrFun (congrFun h i) j)

variable (hTwo : finrank ℚ K = 2) (w : {v : InfinitePlace K // IsComplex v})
variable {r : ℕ} [NeZero r] (hRoots : NormOneRootsMatch K w.val r)

include hTwo hRoots

private theorem stabilizer_argument (g : polynomialStabilizer K) :
    ∃ (σ : Equiv.Perm (Fin 3)) (u : Fin 3 → rootsOfUnity r ℂ),
      unitaryArgument K w.val g.val = monomialArgument σ u := by
  classical
  have hg : finPtHom (g.val)⁻¹ ∈ finiteUnitaryStandardLevel K 3 :=
    (polynomialStabilizer K).inv_mem g.property
  obtain ⟨σ, d, hd, hM⟩ := (rationalUnitaryStandardLevel_iff_monomial K hTwo w 3 (g.val)⁻¹).1 hg
  let f : (𝓞 K) →+* ℂ := w.val.embedding.comp (algebraMap (𝓞 K) K)
  have hne (j : Fin 3) : f (d j) ≠ 0 := by
    intro h
    have he := congrArg f (hd j)
    rw [map_mul, map_one, h, mul_zero] at he
    exact zero_ne_one he
  let z (j : Fin 3) := _root_.Units.mk0 (f (d j)) (hne j)
  let u (j : Fin 3) : rootsOfUnity r ℂ := ⟨z j, (hRoots (z j)).1 ⟨d j, hd j, rfl⟩⟩
  refine ⟨σ.symm, fun i => u (σ.symm i), ?_⟩
  apply Matrix.ext
  intro i j
  change w.val.embedding (((g.val)⁻¹).val.val i j) =
    if j = σ.symm i then f (d (σ.symm i)) else 0
  rw [hM i j]
  by_cases h : j = σ.symm i
  · have h' : i = σ j := ((congrArg σ h).trans (σ.apply_symm_apply i)).symm
    rw [if_pos h', if_pos h, h] <;> rfl
  · have h' : ¬ i = σ j := fun e =>
      h ((σ.symm_apply_apply j).symm.trans (congrArg σ.symm e.symm))
    rw [if_neg h', if_neg h, map_zero]

private theorem stabilizer_argument_surjective (σ : Equiv.Perm (Fin 3)) (u : Fin 3 → rootsOfUnity r ℂ) :
    ∃ g : polynomialStabilizer K, unitaryArgument K w.val g.val = monomialArgument σ u := by
  classical
  have hLift (j : Fin 3) := (hRoots (u (σ.symm j)).val).2 (u (σ.symm j)).property
  choose d hd hVal using hLift
  let M : Matrix (Fin 3) (Fin 3) (𝓞 K) := Matrix.of fun i j => if i = σ.symm j then d j else 0
  have hM := (quadraticIntegralUnitary_iff_monomial K hTwo w M).2 ⟨σ.symm, d, hd, fun _ _ => rfl⟩
  let f := algebraMap (𝓞 K) K
  let A := f.mapMatrix M
  let D := ((IsCMField.complexConj K).toRingHom.mapMatrix A)ᵀ
  have hDA : D * A = 1 := by
    have h := congrArg f.mapMatrix hM
    rw [map_mul, map_one] at h
    exact h
  let b : UE K 3 := ⟨⟨A, D, mul_eq_one_comm.mp hDA, hDA⟩, by
    change (D * 1) * A = 1
    simpa only [mul_one] using hDA⟩
  have hb : b ∈ polynomialStabilizer K :=
    (rationalUnitaryStandardLevel_iff_integral K 3 b).2 ⟨M, rfl, hM⟩
  let g : polynomialStabilizer K := ⟨b⁻¹, (polynomialStabilizer K).inv_mem hb⟩
  refine ⟨g, ?_⟩
  have hg : (g.val)⁻¹ = b := inv_inv b
  rw [unitaryArgument, hg]
  apply Matrix.ext
  intro i j
  change w.val.embedding (f (if i = σ.symm j then d j else 0)) =
    if j = σ i then ((u i : ℂˣ) : ℂ) else 0
  by_cases h : j = σ i
  · have h' : i = σ.symm j := ((congrArg σ.symm h).trans (σ.symm_apply_apply i)).symm
    rw [if_pos h', if_pos h, hVal j, ← h']
  · have h' : ¬ i = σ.symm j := fun he =>
      h ((σ.apply_symm_apply j).symm.trans (congrArg σ he.symm))
    rw [if_neg h', if_neg h, map_zero, map_zero]

/-- The standard level stabilizer is finite in the two auxiliary fields. -/
theorem polynomialStabilizer_finite : Finite (polynomialStabilizer K) := by
  let args : Equiv.Perm (Fin 3) × (Fin 3 → rootsOfUnity r ℂ) → CoordinateMatrix ℂ :=
    fun c => monomialArgument c.1 c.2
  let e (g : polynomialStabilizer K) : Set.range args :=
    ⟨unitaryArgument K w.val g.val, by
      obtain ⟨σ, u, h⟩ := stabilizer_argument K hTwo w hRoots g
      exact ⟨(σ, u), h.symm⟩⟩
  letI : Finite (Set.range args) := (Set.finite_range args).to_subtype
  apply Finite.of_injective e
  intro g h he
  exact Subtype.ext (argument_injective K w.val (congrArg Subtype.val he))

omit hTwo hRoots in
private theorem monomial_argument_action (m : ℕ) (g : polynomialStabilizer K)
    (σ : Equiv.Perm (Fin 3)) (u : Fin 3 → rootsOfUnity r ℂ)
    (h : unitaryArgument K w.val g.val = monomialArgument σ u) (p : fullBidegree ℂ m) :
    (unitaryBidegreeRepresentation K w.val m g.val p).val =
      rename (coordinatePerm σ) (diagonalScale (fun i => (u i : ℂˣ)) p.val) := by
  rw [unitaryBidegreeRepresentation_apply_val, h]
  have hB (i j : Fin 3) : conjugateEntries (monomialArgument σ u) i j =
      if j = σ i then ((u i).val⁻¹ : ℂˣ).val else 0 := by
    change (starRingEnd ℂ) (if j = σ i then ((u i : ℂˣ) : ℂ) else 0) = _
    by_cases hj : j = σ i
    · rw [if_pos hj, if_pos hj]
      simpa only [_root_.Units.val_inv_eq_inv_val] using Complex.conj_rootsOfUnity (u i).property
    · rw [if_neg hj, if_neg hj, map_zero]
  have hMono := matrixSubstitution_monomialMatrix (monomialArgument σ u)
    (conjugateEntries (monomialArgument σ u)) σ (fun i => (u i : ℂˣ)) (fun _ _ => rfl) hB
  exact congrArg (fun T : MvPolynomial Variables ℂ →ₐ[ℂ] MvPolynomial Variables ℂ => T p.val) hMono

/-- Every element of the actual stabilizer acts by a diagonal root of unity
substitution and a coordinate permutation. -/
theorem exists_stabilizer_action (m : ℕ) (g : polynomialStabilizer K) :
    ∃ (σ : Equiv.Perm (Fin 3)) (u : Fin 3 → rootsOfUnity r ℂ), ∀ p : fullBidegree ℂ m,
      (unitaryBidegreeRepresentation K w.val m g.val p).val =
        rename (coordinatePerm σ) (diagonalScale (fun i => (u i : ℂˣ)) p.val) := by
  obtain ⟨σ, u, h⟩ := stabilizer_argument K hTwo w hRoots g
  exact ⟨σ, u, monomial_argument_action K w m g σ u h⟩

/-- Every diagonal root of unity substitution and coordinate permutation
is realized by an element of the actual stabilizer. -/
theorem exists_stabilizer_action_realization (m : ℕ) (σ : Equiv.Perm (Fin 3))
    (u : Fin 3 → rootsOfUnity r ℂ) : ∃ g : polynomialStabilizer K, ∀ p : fullBidegree ℂ m,
      (unitaryBidegreeRepresentation K w.val m g.val p).val =
        rename (coordinatePerm σ) (diagonalScale (fun i => (u i : ℂˣ)) p.val) := by
  obtain ⟨g, h⟩ := stabilizer_argument_surjective K hTwo w hRoots σ u
  exact ⟨g, monomial_argument_action K w m g σ u h⟩

#print axioms polynomialStabilizer_finite
#print axioms exists_stabilizer_action
#print axioms exists_stabilizer_action_realization

end

end K124.UnitaryPolynomial
