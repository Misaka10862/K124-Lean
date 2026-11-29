import UnitaryPolynomialStabilizer
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

/-! Exact comparison of the modeled negative space with invariants of the
actual finite rational stabilizer on the full contraction quotient. -/

namespace K124.UnitaryPolynomial

open NumberField InfinitePlace Module MvPolynomial
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
open GlobalTheory.BCT GlobalTheory.BCT.TraceBlocks
open scoped BigOperators

noncomputable section

variable (K : Type) [Field K] [NumberField K] [IsCMField K]
variable (hTwo : finrank ℚ K = 2) (w : {v : InfinitePlace K // IsComplex v})
variable {r : ℕ} [NeZero r] (hRoots : NormOneRootsMatch K w.val r)
variable (ζ : ℂˣ) (hζ : IsPrimitiveRoot ζ r)

private theorem diagonalScale_one_apply (p : MvPolynomial Variables ℂ) :
    diagonalScale (fun _ => (1 : ℂˣ)) p = p := by
  have h : diagonalScale (fun _ => (1 : ℂˣ)) = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    cases i <;> simp [scaleVariables, diagonalFactors]
  rw [h] <;> rfl

private theorem rename_coordinateOne_apply (p : MvPolynomial Variables ℂ) :
    rename (coordinatePerm (1 : Equiv.Perm (Fin 3))) p = p := by
  have h : (coordinatePerm (1 : Equiv.Perm (Fin 3)) : Variables → Variables) = id := by
    funext i
    cases i <;> rfl
  rw [h, rename_id_apply]

include hTwo hRoots ζ hζ in
/-- On honest bidegree polynomials the actual fixed space has the required
diagonal weight and simultaneous permutation invariance. -/
theorem unitaryStabilizer_fixed_iff (m : ℕ) (p : fullBidegree ℂ m) :
    (∀ g : polynomialStabilizer K, unitaryBidegreeRepresentation K w.val m g.val p = p) ↔
      p.val ∈ diagonalBidegree ℂ r m ∧
      ∀ σ : Equiv.Perm (Fin 3), rename (coordinatePerm σ) p.val = p.val := by
  constructor
  · intro h
    constructor
    · apply (mem_diagonalBidegree_iff_fixed m ζ hζ p).2
      intro u
      obtain ⟨g, hg⟩ := exists_stabilizer_action_realization K hTwo w hRoots m 1 u
      have he := hg p
      rw [h g, rename_coordinateOne_apply] at he
      exact he.symm
    · intro σ
      obtain ⟨g, hg⟩ := exists_stabilizer_action_realization K hTwo w hRoots m σ (fun _ => 1)
      have he := hg p
      rw [h g] at he
      change p.val = rename (coordinatePerm σ) (diagonalScale (fun _ => (1 : ℂˣ)) p.val) at he
      rw [diagonalScale_one_apply] at he
      exact he.symm
  · rintro ⟨hd, hp⟩ g
    obtain ⟨σ, u, hg⟩ := exists_stabilizer_action K hTwo w hRoots m g
    apply Subtype.ext
    rw [hg p, (mem_diagonalBidegree_iff_fixed m ζ hζ p).1 hd u, hp σ]

include hTwo hRoots ζ hζ in
private theorem exchange_preserves_stabilizerFixed (m : ℕ) (p : fullBidegree ℂ m)
    (hp : ∀ g : polynomialStabilizer K, unitaryBidegreeRepresentation K w.val m g.val p = p) :
    ∀ g : polynomialStabilizer K, unitaryBidegreeRepresentation K w.val m g.val
      (exchangeBidegree ℂ 1 m p) = exchangeBidegree ℂ 1 m p := by
  obtain ⟨hd, hs⟩ := (unitaryStabilizer_fixed_iff K hTwo w hRoots ζ hζ m p).1 hp
  apply (unitaryStabilizer_fixed_iff K hTwo w hRoots ζ hζ m _).2
  constructor
  · exact (exchangeBidegree ℂ r m ⟨p.val, hd⟩).property
  · intro σ
    have hw : coordinateRepresentation ℂ 1 m σ p = p := Subtype.ext (hs σ)
    have hv : coordinateRepresentation ℂ 1 m σ (exchangeBidegree ℂ 1 m p) =
        exchangeBidegree ℂ 1 m p := by
      rw [← exchange_commutes_with_coordinates ℂ 1 m, hw]
    exact congrArg Subtype.val hv

private abbrev diagonalInclusion (r m : ℕ) : diagonalBidegree ℂ r m →ₗ[ℂ] fullBidegree ℂ m :=
  Submodule.inclusion (diagonalBidegree_le_full r m)

/-- Include the zero-diagonal-weight quotient into the full contraction quotient. -/
def diagonalFullQuotientMap (r m : ℕ) : contractionQuotient ℂ r m →ₗ[ℂ] fullContractionQuotient ℂ m :=
  (LinearMap.range (contractionMap ℂ r m)).mapQ (LinearMap.range (contractionMap ℂ 1 m))
    (diagonalInclusion r (m + 1)) (by
      rintro _ ⟨p, rfl⟩
      exact ⟨diagonalInclusion r m p, Subtype.ext rfl⟩)

private theorem projection_surjective (r m : ℕ) : Function.Surjective (contractionProjection ℂ r m) :=
  LinearMap.range_eq_top.mp (Submodule.range_mkQ _)

private theorem diagonalScale_contraction (u : Fin 3 → ℂˣ) :
    diagonalScale u (contraction ℂ) = contraction ℂ := by
  unfold contraction
  rw [map_sum]
  simp only [map_mul, scaleVariables, aeval_X, diagonalFactors]
  apply Finset.sum_congr rfl
  intro i _
  have hc : (C ((u i : ℂˣ) : ℂ) : MvPolynomial Variables ℂ) * C (((u i)⁻¹ : ℂˣ) : ℂ) = 1 := by
    rw [← map_mul, ← _root_.Units.val_mul, mul_inv_cancel, _root_.Units.val_one, map_one]
  rw [mul_mul_mul_comm, hc, one_mul]

include ζ hζ in
theorem diagonalFullQuotientMap_injective (m : ℕ) : Function.Injective (diagonalFullQuotientMap r m) := by
  have zero (x : contractionQuotient ℂ r m) (hx : diagonalFullQuotientMap r m x = 0) : x = 0 := by
    obtain ⟨p, rfl⟩ := projection_surjective r m x
    have hf : ((LinearMap.range (contractionMap ℂ 1 m)).mkQ) (diagonalInclusion r (m + 1) p) = 0 := hx
    have hm := LinearMap.mem_ker.mpr hf
    rw [Submodule.ker_mkQ] at hm
    obtain ⟨a, ha⟩ := hm
    have hprod : contraction ℂ * a.val = p.val := congrArg Subtype.val ha
    have haD : a.val ∈ diagonalBidegree ℂ r m := by
      apply (mem_diagonalBidegree_iff_fixed m ζ hζ a).2
      intro u
      let T := diagonalScale (fun i => (u i : ℂˣ))
      have hfix : T p.val = p.val :=
        (mem_diagonalBidegree_iff_fixed (m + 1) ζ hζ (diagonalInclusion r (m + 1) p)).1 p.property u
      have he := congrArg T hprod
      change T (contraction ℂ * a.val) = T p.val at he
      rw [map_mul, diagonalScale_contraction, hfix, ← hprod] at he
      exact mul_left_cancel₀ (contraction_ne_zero ℂ) he
    have hp : p ∈ LinearMap.range (contractionMap ℂ r m) := ⟨⟨a.val, haD⟩, Subtype.ext hprod⟩
    have hp' : p ∈ LinearMap.ker ((LinearMap.range (contractionMap ℂ r m)).mkQ) := by
      rwa [Submodule.ker_mkQ]
    exact LinearMap.mem_ker.mp hp'
  intro x y hxy
  apply sub_eq_zero.mp
  apply zero
  rw [map_sub, hxy, sub_self]

private theorem inclusion_commutes_exchange (r m : ℕ) (x : contractionQuotient ℂ r m) :
    exchangeQuotient ℂ 1 m (diagonalFullQuotientMap r m x) =
      diagonalFullQuotientMap r m (exchangeQuotient ℂ r m x) := by
  obtain ⟨p, rfl⟩ := projection_surjective r m x
  rfl

/-- View the restriction of a rational unitary representation to the full
lattice stabilizer as a representation by linear automorphisms. -/
def stabilizerLinearRepresentation {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (UE K 3) V) : polynomialStabilizer K →* V ≃ₗ[ℂ] V :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv ℂ V).toMonoidHom.comp
    (MonoidHom.toHomUnits (ρ.comp (polynomialStabilizer K).subtype))

set_option backward.isDefEq.respectTransparency false in
/-- The actual rational stabilizer invariants in the exchange-negative
subspace of the full contraction quotient. -/
abbrev stabilizerNegativeQuotient (m : ℕ) : Submodule ℂ (fullContractionQuotient ℂ m) :=
  fixedNegative (F := ℂ) (stabilizerLinearRepresentation K (unitaryFullQuotientRepresentation K w.val m))
    (exchangeQuotient ℂ 1 m)

include ζ hζ in
private theorem inclusion_intertwines (m : ℕ) (g : polynomialStabilizer K)
    (σ : Equiv.Perm (Fin 3)) (u : Fin 3 → rootsOfUnity r ℂ)
    (hg : ∀ p : fullBidegree ℂ (m + 1), (unitaryBidegreeRepresentation K w.val (m + 1) g.val p).val =
      rename (coordinatePerm σ) (diagonalScale (fun i => (u i : ℂˣ)) p.val))
    (x : contractionQuotient ℂ r m) :
    unitaryFullQuotientRepresentation K w.val m g.val (diagonalFullQuotientMap r m x) =
      diagonalFullQuotientMap r m (coordinateQuotientRepresentation ℂ r m σ x) := by
  obtain ⟨p, rfl⟩ := projection_surjective r m x
  change unitaryFullQuotientRepresentation K w.val m g.val
      (contractionProjection ℂ 1 m (diagonalInclusion r (m + 1) p)) =
    contractionProjection ℂ 1 m (diagonalInclusion r (m + 1) (coordinateRepresentation ℂ r (m + 1) σ p))
  rw [unitaryFullQuotientRepresentation_projection]
  apply congrArg (contractionProjection ℂ 1 m)
  apply Subtype.ext
  rw [hg (diagonalInclusion r (m + 1) p),
    (mem_diagonalBidegree_iff_fixed (m + 1) ζ hζ (diagonalInclusion r (m + 1) p)).1 p.property u] <;> rfl

include hTwo hRoots ζ hζ in
private def inclusion_negative (m : ℕ) :
    fixedNegative (coordinateQuotientRepresentation ℂ r m) (exchangeQuotient ℂ r m) →ₗ[ℂ]
      stabilizerNegativeQuotient K w m :=
  ((diagonalFullQuotientMap r m).comp (fixedNegative (coordinateQuotientRepresentation ℂ r m)
    (exchangeQuotient ℂ r m)).subtype).codRestrict (stabilizerNegativeQuotient K w m) (by
    intro x
    refine ⟨fun g => ?_, ?_⟩
    · obtain ⟨σ, u, hg⟩ := exists_stabilizer_action K hTwo w hRoots (m + 1) g
      change unitaryFullQuotientRepresentation K w.val m g.val (diagonalFullQuotientMap r m x.val) =
        diagonalFullQuotientMap r m x.val
      rw [inclusion_intertwines K w ζ hζ m g σ u hg, x.property.1 σ]
    · change exchangeQuotient ℂ 1 m (diagonalFullQuotientMap r m x.val) = -(diagonalFullQuotientMap r m x.val)
      rw [inclusion_commutes_exchange, x.property.2, map_neg])

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
include hTwo hRoots ζ hζ in
/-- Inclusion gives a linear equivalence from the modeled negative space to
the actual stabilizer invariants on the full polynomial quotient. -/
def stabilizerNegativeQuotientEquiv (m : ℕ) :
    fixedNegative (coordinateQuotientRepresentation ℂ r m) (exchangeQuotient ℂ r m) ≃ₗ[ℂ]
      stabilizerNegativeQuotient K w m := by
  let T := inclusion_negative (K := K) (hTwo := hTwo) (w := w)
    (hRoots := hRoots) (ζ := ζ) (hζ := hζ) m
  apply LinearEquiv.ofBijective T
  constructor
  · intro x y he
    have hv : diagonalFullQuotientMap r m x.val = diagonalFullQuotientMap r m y.val :=
      congrArg (fun q : stabilizerNegativeQuotient K w m => q.val) he
    exact Subtype.ext (diagonalFullQuotientMap_injective ζ hζ m hv)
  · intro x
    letI : Finite (polynomialStabilizer K) := polynomialStabilizer_finite K hTwo w hRoots
    letI : Fintype (polynomialStabilizer K) := Fintype.ofFinite _
    letI : Nonempty (polynomialStabilizer K) := ⟨1⟩
    let J := exchangeQuotient ℂ 1 m
    have hCard : (Fintype.card (polynomialStabilizer K) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    obtain ⟨b, hb, hFixed, hNeg⟩ := negativeInvariantVectorLift (G := polynomialStabilizer K)
      (F := ℂ) (V := fullBidegree ℂ (m + 1)) (W := fullContractionQuotient ℂ m)
      (stabilizerLinearRepresentation K (unitaryBidegreeRepresentation K w.val (m + 1)))
      (stabilizerLinearRepresentation K (unitaryFullQuotientRepresentation K w.val m))
      (contractionProjection ℂ 1 m) (projection_surjective 1 m)
      (fun g p => (unitaryFullQuotientRepresentation_projection K w.val m g.val p).symm)
      hCard two_ne_zero (exchangeBidegree ℂ 1 (m + 1)) J
      (exchangeBidegree_involutive ℂ 1 (m + 1)) (fun _ => rfl)
      (exchange_preserves_stabilizerFixed K hTwo w hRoots ζ hζ (m + 1))
      x.val x.property.1 x.property.2
    obtain ⟨hd, hσ⟩ := (unitaryStabilizer_fixed_iff K hTwo w hRoots ζ hζ (m + 1) b).1 hFixed
    let p : diagonalBidegree ℂ r (m + 1) := ⟨b.val, hd⟩
    have hp (σ : Equiv.Perm (Fin 3)) : coordinateRepresentation ℂ r (m + 1) σ p = p :=
      Subtype.ext (hσ σ)
    have he : exchangeBidegree ℂ r (m + 1) p = -p := by
      apply Subtype.ext
      exact congrArg (fun y : fullBidegree ℂ (m + 1) => y.val) hNeg
    let q := contractionProjection ℂ r m p
    have hq : q ∈ fixedNegative (coordinateQuotientRepresentation ℂ r m) (exchangeQuotient ℂ r m) := by
      refine ⟨fun σ => ?_, ?_⟩
      · change contractionProjection ℂ r m (coordinateRepresentation ℂ r (m + 1) σ p) = q
        rw [hp σ]
      · change contractionProjection ℂ r m (exchangeBidegree ℂ r (m + 1) p) = -q
        rw [he, map_neg]
    refine ⟨⟨q, hq⟩, Subtype.ext ?_⟩
    exact hb

#print axioms unitaryStabilizer_fixed_iff
#print axioms diagonalFullQuotientMap_injective
#print axioms stabilizerNegativeQuotientEquiv

end

end K124.UnitaryPolynomial
