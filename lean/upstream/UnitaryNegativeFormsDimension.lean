import UnitaryStabilizerNegativeQuotient
import UnitarySingleClassEvaluation
import UnitaryOrbitCodeEquivalence
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! The actual full-level equivariant form spaces with the polynomial
coefficient representation have the computed negative dimensions. -/

namespace K124.UnitaryPolynomial

open NumberField InfinitePlace Module
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
open GlobalTheory.BCT GlobalTheory.BCT.TraceBlocks
open UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable (K : Type) [Field K] [NumberField K] [IsCMField K]

abbrev polynomialLevelForms (w : InfinitePlace K) (m : ℕ) :
    Submodule ℂ (finU K 3 → fullContractionQuotient ℂ m) :=
  eqvM finPtHom (unitaryFullQuotientRepresentation K w m) (finiteUnitaryStandardLevel K 3)

/-- At the standard lattice the value of a negative form has exchange sign `-1`. -/
def negativePolynomialLevelForms (w : InfinitePlace K) (m : ℕ) :
    Submodule ℂ (polynomialLevelForms K w m) where
  carrier := {f | exchangeQuotient ℂ 1 m (f.val 1) = -(f.val 1)}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg
    change exchangeQuotient ℂ 1 m (f.val 1 + g.val 1) = -(f.val 1 + g.val 1)
    rw [map_add, neg_add, hf, hg]
  smul_mem' := by
    intro c f hf
    change exchangeQuotient ℂ 1 m (c • f.val 1) = -(c • f.val 1)
    rw [map_smul, hf, smul_neg]

variable (w : {v : InfinitePlace K // IsComplex v})

/-- For one lattice class the negative form is determined by its value at
the identity, and every actual stabilizer-invariant negative value is realized. -/
def negativePolynomialLevelEvaluation (m : ℕ)
    (hClass : Subsingleton (DoubleCoset.Quotient (ratFinU K 3 : Set (finU K 3))
      (finiteUnitaryStandardLevel K 3))) :
    negativePolynomialLevelForms K w.val m ≃ₗ[ℂ] stabilizerNegativeQuotient K w m := by
  let ρ := unitaryFullQuotientRepresentation K w.val m
  let R : Submodule ℂ (fullContractionQuotient ℂ m) :=
    rationalLevelInvariants finPtHom ρ (finiteUnitaryStandardLevel K 3)
  let E : polynomialLevelForms K w.val m ≃ₗ[ℂ] R :=
    finiteUnitaryStandardLevelEvaluation K 3 ρ hClass
  let T : negativePolynomialLevelForms K w.val m →ₗ[ℂ] stabilizerNegativeQuotient K w m := {
    toFun f := ⟨(E f.val).val, ⟨fun g => (E f.val).property g.val g.property, f.property⟩⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  refine LinearEquiv.ofBijective T ⟨?_, ?_⟩
  · intro a b h
    have he : (E a.val).val = (E b.val).val :=
      congrArg (fun v : stabilizerNegativeQuotient K w m => v.val) h
    exact Subtype.ext (E.injective (Subtype.ext he))
  · intro q
    let z : R := ⟨q.val, fun g hg => q.property.1 ⟨g, hg⟩⟩
    let f := E.symm z
    have hf : f.val 1 = q.val := congrArg (fun a : R => a.val) (E.apply_symm_apply z)
    have hn : f ∈ negativePolynomialLevelForms K w.val m := by
      change exchangeQuotient ℂ 1 m (f.val 1) = -(f.val 1)
      rw [hf]
      exact q.property.2
    exact ⟨⟨f, hn⟩, Subtype.ext hf⟩

theorem negativePolynomialLevelEvaluation_apply (m : ℕ)
    (hClass : Subsingleton (DoubleCoset.Quotient (ratFinU K 3 : Set (finU K 3))
      (finiteUnitaryStandardLevel K 3))) (f : negativePolynomialLevelForms K w.val m) :
    (negativePolynomialLevelEvaluation K w m hClass f).val = f.val.val 1 := rfl

/-- The actual negative form space and the counted finite polynomial space
are linearly equivalent by evaluation at the standard lattice. -/
def negativePolynomialLevelCoordinates (hTwo : finrank ℚ K = 2) {r : ℕ} [NeZero r]
    (hRoots : NormOneRootsMatch K w.val r) (ζ : ℂˣ) (hζ : IsPrimitiveRoot ζ r) (m : ℕ)
    (hClass : Subsingleton (DoubleCoset.Quotient (ratFinU K 3 : Set (finU K 3))
      (finiteUnitaryStandardLevel K 3))) :
    negativePolynomialLevelForms K w.val m ≃ₗ[ℂ]
      fixedNegative (coordinateQuotientRepresentation ℂ r m) (exchangeQuotient ℂ r m) :=
  (negativePolynomialLevelEvaluation K w m hClass).trans
    (stabilizerNegativeQuotientEquiv (K := K) (hTwo := hTwo) (w := w)
      (hRoots := hRoots) (ζ := ζ) (hζ := hζ) m).symm

private theorem complexPrimitiveUnit (r : ℕ) [NeZero r] : ∃ ζ : ℂˣ, IsPrimitiveRoot ζ r := by
  let h := Complex.isPrimitiveRoot_exp r (NeZero.ne r)
  exact ⟨(h.isUnit (NeZero.ne r)).unit, h.isUnit_unit (NeZero.ne r)⟩

theorem gaussianNegativePolynomialLevelForms_dim
    (w : {v : InfinitePlace GaussianField // IsComplex v}) :
    finrank ℂ (negativePolynomialLevelForms GaussianField w.val 60) = 1240 := by
  obtain ⟨ζ, hζ⟩ := complexPrimitiveUnit 4
  let e := negativePolynomialLevelCoordinates GaussianField w gaussianFinrank
    (gaussianEmbeddedNormOneInteger_iff w.val) ζ hζ 60 (gaussianLowRankUnitaryClassSet w 3 (by decide))
  exact e.finrank_eq.trans (gaussianNegativeContractionFinrank ℂ)

theorem eisensteinNegativePolynomialLevelForms_dim
    (w : {v : InfinitePlace (Kstar 3) // IsComplex v}) :
    finrank ℂ (negativePolynomialLevelForms (Kstar 3) w.val 60) = 550 := by
  obtain ⟨ζ, hζ⟩ := complexPrimitiveUnit 6
  have hTwo := (kstar 3 Nat.prime_three (by norm_num)).2.2.1
  let e := negativePolynomialLevelCoordinates (Kstar 3) w hTwo
    (eisensteinEmbeddedNormOneInteger_iff w.val) ζ hζ 60 (eisensteinLowRankUnitaryClassSet w 3 (by decide))
  exact e.finrank_eq.trans (eisensteinNegativeContractionFinrank ℂ)

#print axioms negativePolynomialLevelEvaluation
#print axioms negativePolynomialLevelEvaluation_apply
#print axioms negativePolynomialLevelCoordinates
#print axioms gaussianNegativePolynomialLevelForms_dim
#print axioms eisensteinNegativePolynomialLevelForms_dim

end

end K124.UnitaryPolynomial
