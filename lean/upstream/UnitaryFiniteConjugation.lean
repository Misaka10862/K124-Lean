import UnitaryPolynomialConjugation
import StandardFiniteAdeleUnitaryInsertion

/-! Identify the polynomial involution with CM conjugation on finite adelic forms. -/

namespace K124.UnitaryPolynomial

open NumberField InfinitePlace IsDedekindDomain HeightOneSpectrum Matrix Formalism.UG
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC
open GlobalTheory.BCT GlobalTheory.BCT.TraceBlocks
open UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.Af.Bc
open scoped Matrix BigOperators

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 3800000

variable (K : Type) [Field K] [NumberField K] [IsCMField K]

private abbrev finiteCMConj : FiniteAdeleRing (𝓞 K) K →+* FiniteAdeleRing (𝓞 K) K :=
  conjFin (GlobalTheory.DefU.ClassFin.cc K)

local notation "D" => finiteUnitaryMatrix K 3
local notation "G" => finU K 3
local notation "S" => finiteUnitaryStandardLevel K 3

private theorem conjugatedFiniteMatrix_isUnitary (g : G) :
    cT (finiteCMConj K) ((finiteCMConj K).mapMatrix (D g).val) *
      (finiteCMConj K).mapMatrix (D g).val = 1 := by
  let σ := finiteCMConj K
  let A := (D g).val
  have h : cT σ A * A = 1 := GlobalTheory.DefU.ClassFin.cT_pFin g.val
  have hT : σ.mapMatrix (cT σ A) = cT σ (σ.mapMatrix A) :=
    Matrix.ext fun _ _ ↦ rfl
  change cT σ (σ.mapMatrix A) * σ.mapMatrix A = 1
  simpa only [map_mul, map_one, hT] using congrArg σ.mapMatrix h

/-- Apply the actual finite-adele field conjugation entrywise to a unitary matrix. -/
def conjugateFiniteUnitary : G →* G where
  toFun g :=
    let B := GeneralLinearGroup.map (finiteCMConj K) (D g)
    ⟨⟨finGL K 3 B, GlobalTheory.DefU.ClassFin.finGL_mem_UA B
      (conjugatedFiniteMatrix_isUnitary K g)⟩, pInf_finGL B⟩
  map_one' := Subtype.ext (Subtype.ext (map_one
    ((finGL K 3).comp ((GeneralLinearGroup.map (finiteCMConj K)).comp D))))
  map_mul' g h := Subtype.ext (Subtype.ext (map_mul
    ((finGL K 3).comp ((GeneralLinearGroup.map (finiteCMConj K)).comp D)) g h))

theorem conjugateFiniteUnitary_matrix (g : G) :
    D (conjugateFiniteUnitary K g) = GeneralLinearGroup.map (finiteCMConj K) (D g) :=
  pFin_finGL _

private theorem finiteUnitaryMatrix_injective : Function.Injective D := by
  intro g h he
  apply Subtype.ext
  apply Subtype.ext
  apply Units.ext
  apply Matrix.ext
  intro i j
  have hg : GeneralLinearGroup.map (pInf K) g.val.val = 1 := g.property
  have hh : GeneralLinearGroup.map (pInf K) h.val.val = 1 := h.property
  exact ad_ext
    (congrArg (fun u : GL (Fin 3) (Cinf K) ↦ u.val i j) (hg.trans hh.symm))
    (congrArg (fun u : GL (Fin 3) (Af K) ↦ u.val i j) he)

/-- The actual finite conjugation commutes with projection of rational points. -/
theorem conjugateFiniteUnitary_finPtHom (u : UE K 3) :
    conjugateFiniteUnitary K (finPtHom u) = finPtHom (conjugateRationalUnitary K u) := by
  apply finiteUnitaryMatrix_injective K
  rw [conjugateFiniteUnitary_matrix, finiteUnitaryMatrix_finPtHom, finiteUnitaryMatrix_finPtHom]
  apply Units.ext
  apply Matrix.ext
  intro i j
  change finiteCMConj K (algebraMap K (FiniteAdeleRing (𝓞 K) K) (u.val.val i j)) =
    algebraMap K (FiniteAdeleRing (𝓞 K) K) ((conjugateRationalUnitary K u).val.val i j)
  rw [conjugateRationalUnitary_val]
  exact conjFin_algebraMap (GlobalTheory.DefU.ClassFin.cc K) _

/-- Conjugation permutes the local full-lattice conditions. -/
theorem conjugateFiniteUnitary_mem_level {g : G} (hg : g ∈ S) :
    conjugateFiniteUnitary K g ∈ S := by
  apply (finiteUnitaryStandardLevel_mem_iff K 3 _).2
  intro w
  let σ := GlobalTheory.DefU.ClassFin.cc K
  let v := conjSrc σ w
  obtain ⟨u, hu⟩ := (finiteUnitaryStandardLevel_mem_iff K 3 g).1 hg v
  let τ := conjLoc σ w
  let τ₀ : v.adicCompletionIntegers K →+* w.adicCompletionIntegers K :=
    (τ.comp (v.adicCompletionIntegers K).subtype).codRestrict (w.adicCompletionIntegers K)
      fun x ↦ StandardFiniteAdeleUnitaryInsertion.conjLoc_mem_integers σ w x.property
  refine ⟨GeneralLinearGroup.map τ₀ u, ?_⟩
  rw [conjugateFiniteUnitary_matrix]
  apply Matrix.ext
  intro i j
  change τ ((v.adicCompletionIntegers K).subtype (u.val i j)) =
    pLoc K w (conjFin σ ((D g).val i j))
  rw [pLoc_conjFin σ]
  exact congrArg τ (congrFun₂ hu i j)

variable (w : InfinitePlace K) (m : ℕ)
variable (hClass : Subsingleton (DoubleCoset.Quotient (ratFinU K 3 : Set (finU K 3))
  (finiteUnitaryStandardLevel K 3)))

local notation "J" => exchangeQuotient ℂ 1 m
local notation "C" => polynomialLevelConjugation K w m hClass

include hClass in
/-- The coefficient exchange at the standard lattice is the global
conjugation action on the actual vector-valued forms. -/
theorem polynomialLevelConjugation_apply (f : polynomialLevelForms K w m) (g : G) :
    (C f).val g = J (f.val (conjugateFiniteUnitary K g)) := by
  let F : polynomialLevelForms K w m := ⟨fun g ↦ J (f.val (conjugateFiniteUnitary K g)), by
    constructor
    · intro u x
      change J (f.val (conjugateFiniteUnitary K (finPtHom u * x))) = _
      rw [map_mul, conjugateFiniteUnitary_finPtHom, f.property.1,
        exchangeQuotient_rationalUnitary, conjugateRationalUnitary_involutive K w]
    · intro l hl x
      change J (f.val (conjugateFiniteUnitary K (x * l))) = J (f.val (conjugateFiniteUnitary K x))
      rw [map_mul, f.property.2 _ (conjugateFiniteUnitary_mem_level K hl)]⟩
  have hF : C f = F := by
    apply (finiteUnitaryStandardLevelEvaluation K 3 (unitaryFullQuotientRepresentation K w m) hClass).injective
    apply Subtype.ext
    change (C f).val 1 = J (f.val (conjugateFiniteUnitary K 1))
    rw [polynomialLevelConjugation_apply_one, map_one]
  exact congrArg (fun f : polynomialLevelForms K w m ↦ f.val g) hF

include hClass in
/-- A difference between eigenvalues on a coset and its conjugate supplies
the non-fixed vector used by the negative spectrum comparison. -/
theorem polynomialLevelConjugation_ne_of_eigenvalues
    {I : Type} [Fintype I] (f : polynomialLevelForms K w m) (hf : f ≠ 0)
    (r : I → G) (a a' : ℂ) (haa : a ≠ a')
    (h : ∀ g, (∑ j, f.val (g * r j)) = a • f.val g)
    (h' : ∀ g, (∑ j, f.val (g * conjugateFiniteUnitary K (r j))) = a' • f.val g) :
    f ≠ C f := by
  intro he
  have hAt (g : G) : (∑ j, (C f).val (g * r j)) = a' • (C f).val g := by
    simp_rw [polynomialLevelConjugation_apply, map_mul]
    rw [← map_sum J, h', map_smul]
  have hEqual (g : G) : a • f.val g = a' • f.val g := by
    have hh := hAt g
    rw [← he, h g] at hh
    exact hh
  apply hf
  apply Subtype.ext
  funext g
  have hz : (a - a') • f.val g = 0 := by rw [sub_smul, hEqual g, sub_self]
  have hh := congrArg (fun v : fullContractionQuotient ℂ m ↦ (a - a')⁻¹ • v) hz
  simpa only [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr haa), one_smul, smul_zero,
    Submodule.coe_zero, Pi.zero_apply] using hh

#print axioms conjugateFiniteUnitary_finPtHom
#print axioms conjugateFiniteUnitary_mem_level
#print axioms polynomialLevelConjugation_apply
#print axioms polynomialLevelConjugation_ne_of_eigenvalues

end

end K124.UnitaryPolynomial
