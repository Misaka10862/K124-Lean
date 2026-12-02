import ActualKPlusEisenstein20
import Development.AbelianVarietyTheory.Definitions.Divisors.LineOppositeParabolicUnitaryLeviSectionEq

/-!
The finite reduction-determinant quotient is dealt with on the actual
normalized unitary principal series: -I acts trivially on the entire
original `psU`, hence on every actual subquotient.  At the Eisenstein
place, fixedness by the sign kernel is therefore equivalent to fixedness
by the full original `KU`. No connected-parahoric identification or LLC
membership is assumed in this argument.
-/

noncomputable section

open Matrix Formalism.UG GlobalTheory.PRep GlobalTheory.LGrp

namespace K124.KPlusGeometry20

variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
  (σ : L →+* L) (n : ℕ)

def minusBorel : (borelU σ n).Q :=
  ⟨minusIdentity σ n, (mem_borelU_Q σ n _).2 (by
    intro i j hij
    change (-1 : Matrix (Fin n) (Fin n) L) i j = 0
    simp [Matrix.one_apply, ne_of_gt hij])⟩

theorem minusBorel_mul_self : minusBorel σ n * minusBorel σ n = 1 :=
  Subtype.ext (minusIdentity_mul_self σ n)

theorem minusBorel_projection :
    ((borelU σ n).p (minusBorel σ n)).val = fun _ => (-1 : Lˣ) := by
  funext i
  apply Units.ext
  change (-1 : Matrix (Fin n) (Fin n) L) i i = -1
  simp

theorem unrU_minusBorel (α : Fin (n / 2) → ℂˣ) :
    unrU L α ((borelU σ n).p (minusBorel σ n)).val = 1 := by
  rw [minusBorel_projection, unrU_apply]
  simp [GlobalTheory.LGrp.ordL_eq]

variable [LocallyCompactSpace (GU σ n)]

/-- The original positive half-modulus is trivial on this finite-order
element. Positivity fixes the square root, rather than selecting a sign. -/
theorem deltaHalf_minusBorel : (borelU σ n).deltaHalf (minusBorel σ n) = 1 := by
  have hsq : (borelU σ n).delta (minusBorel σ n) *
      (borelU σ n).delta (minusBorel σ n) = 1 := by
    rw [← map_mul, minusBorel_mul_self, map_one]
  have hsqR := congrArg (fun x : NNReal => (x : ℝ)) hsq
  change ((borelU σ n).delta (minusBorel σ n) : ℝ) *
    ((borelU σ n).delta (minusBorel σ n) : ℝ) = 1 at hsqR
  have hδ : ((borelU σ n).delta (minusBorel σ n) : ℝ) = 1 := by
    have hnonneg := NNReal.coe_nonneg ((borelU σ n).delta (minusBorel σ n))
    nlinarith
  apply Units.ext
  rw [LeviDatum.deltaHalf_coe, hδ, Real.sqrt_one, Complex.ofReal_one]
  simp only [Units.val_one]

/-- -I fixes every vector of the actual normalized `psU`, independently
of irreducibility, boundedness or a packet-membership assertion. -/
theorem psU_minusIdentity (α : Fin (n / 2) → ℂˣ)
    (f : (borelU σ n).IndSpace (charRep ((unrU L α).comp (torusU σ n).subtype))) :
    psU σ α (minusIdentity σ n) f = f := by
  apply Subtype.ext
  apply Subtype.ext
  funext g
  change f.val.val (g * minusIdentity σ n) = f.val.val g
  rw [minusIdentity_central]
  have h := LeviDatum.IndSpace.law (borelU σ n) f (minusBorel σ n) g
  change f.val.val (minusIdentity σ n * g) = _ at h
  simpa only [deltaHalf_minusBorel, Units.val_one, one_smul, charRep_apply,
    MonoidHom.comp_apply, Subgroup.coe_subtype, unrU_minusBorel, one_mul] using h

/-- The central identity descends through the actual subrepresentation
and actual surjective intertwiner defining a subquotient of psU. -/
theorem subquot_psU_minusIdentity
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GU σ n) V) (α : Fin (n / 2) → ℂˣ)
    (hπ : IsSubquot π (psU σ α)) (v : V) :
    π (minusIdentity σ n) v = v := by
  obtain ⟨S, f, hf⟩ := hπ
  obtain ⟨x, rfl⟩ := hf v
  have hx : S.toRepresentation (minusIdentity σ n) x = x := by
    apply Subtype.ext
    exact psU_minusIdentity σ n α x.val
  simpa only [hx] using
    (Representation.IntertwiningMap.isIntertwining _ _ f (minusIdentity σ n) x).symm

#print axioms deltaHalf_minusBorel
#print axioms psU_minusIdentity
#print axioms subquot_psU_minusIdentity

end K124.KPlusGeometry20

namespace K124.UnitaryNeighbors

open NumberField IsDedekindDomain UpperTheory.V KPlusGeometry20

variable (w : HeightOneSpectrum (𝓞 (Kstar 3)))
  [w.asIdeal.LiesOver (Ideal.span {(3 : ℤ)})]

local notation "L3" => w.adicCompletion (Kstar 3)
local notation "hw3" => eisensteinRamifiedConjugationFixed62 w
local notation "σ3" => cmConjAtFixedCompletion w hw3

local instance eisensteinLocalCompact20 : LocallyCompactSpace (GU σ3 3) :=
  locallyCompact_GU σ3 (cmConjAtFixedCompletion_continuous w hw3) 3

/-- Exact removal of the finite sign quotient on the original psU;
the parameter z is arbitrary, so the same Stage19 z can be used. -/
theorem eisenstein_psU_signKernelFixed_iff_fullKU20
    (z : ℂˣ)
    (f : (borelU σ3 3).IndSpace
      (charRep ((unrU L3 (n := 3) (fun _ : Fin 1 => z)).comp (torusU σ3 3).subtype))) :
    (∀ k : KU σ3 3, k ∈ eisensteinKUSignKernel20 w →
      psU σ3 (fun _ : Fin 1 => z) k.val f = f) ↔
      (∀ k ∈ KU σ3 3, psU σ3 (fun _ : Fin 1 => z) k f = f) := by
  constructor
  · intro h
    exact (eisensteinKU_fixed_iff_kernel_and_minus20 w _ f).2
      ⟨h, psU_minusIdentity σ3 3 (fun _ : Fin 1 => z) f⟩
  · intro h
    exact ((eisensteinKU_fixed_iff_kernel_and_minus20 w _ f).1 h).1

/-- The same finite-quotient comparison holds for every actual
irreducible principal-series constituent, with its original action. -/
theorem eisenstein_InUPSU_signKernelFixed_iff_fullKU20
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GU σ3 3) V) (z : ℂˣ)
    (hπ : InUPSU π (fun _ : Fin 1 => z)) (v : V) :
    (∀ k : KU σ3 3, k ∈ eisensteinKUSignKernel20 w → π k.val v = v) ↔
      (∀ k ∈ KU σ3 3, π k v = v) := by
  constructor
  · intro h
    exact (eisensteinKU_fixed_iff_kernel_and_minus20 w π v).2
      ⟨h, subquot_psU_minusIdentity σ3 3 π (fun _ : Fin 1 => z) hπ.2 v⟩
  · intro h
    exact ((eisensteinKU_fixed_iff_kernel_and_minus20 w π v).1 h).1

#print axioms eisenstein_psU_signKernelFixed_iff_fullKU20
#print axioms eisenstein_InUPSU_signKernelFixed_iff_fullKU20

end K124.UnitaryNeighbors

end
