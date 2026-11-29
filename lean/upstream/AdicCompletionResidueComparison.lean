import Mathlib

/-!
# Residue fields of Dedekind-domain adic completions

Target: Lean 4.33.1 and Mathlib commit
  0df444a360eaa60ab8c11dca51a86af692955474.

This module is based on the residue comparison supplied by the 6 Pro
temporary session. Its replay log records the Lean verification and scope.

The principal comparison theorem below does NOT assume density of global
integers, surjectivity of their reduction, or finiteness of either residue
field. The global-integer representative step uses the Dedekind-domain lemma
`exists_valuation_sub_lt_of_integer`, separately from fraction-field density.

For automorphisms we construct the action on the completed residue field by
transport. Compatibility with an actual automorphism of the completed integer
ring is proved assuming that automorphism and its extension equation. This
file does not construct an automorphism of the completed field itself.
-/

set_option autoImplicit false

noncomputable section

open scoped WithZero
open IsDedekindDomain

namespace AdicCompletionResidueComparison

universe u w

variable {R : Type u} [CommRing R] [IsDedekindDomain R]
variable (K : Type w) [Field K] [Algebra R K] [IsFractionRing R K]
variable (v : HeightOneSpectrum R)

/-- The valuation subring, viewed as a type rather than as a subring object. -/
abbrev Integers := ↥(v.adicCompletionIntegers K)

/-- The residue field of the completed integer ring. -/
abbrev CompletedResidue := IsLocalRing.ResidueField (Integers K v)

/-- The existing Mathlib algebra map; no new embedding is chosen. -/
def integerMap : R →+* Integers K v := algebraMap R (Integers K v)

/-- Reduction of a global integer in the completed residue field. -/
def globalResidueMap : R →+* CompletedResidue K v :=
  (IsLocalRing.residue (Integers K v)).comp (integerMap K v)

@[simp]
theorem globalResidueMap_apply (r : R) :
    globalResidueMap K v r =
      IsLocalRing.residue (Integers K v) (integerMap K v r) := rfl

/-- The two canonical embeddings have the same underlying value. -/
@[simp]
theorem integerMap_coe (r : R) :
    ((integerMap K v r : Integers K v) : v.adicCompletion K) =
      algebraMap R (v.adicCompletion K) r := rfl

/-- The global map into the completed integer ring is injective. Its kernel
must not be confused with the kernel after taking residues. -/
theorem integerMap_injective : Function.Injective (integerMap K v) := by
  intro r s h
  have hc : algebraMap R (v.adicCompletion K) r =
      algebraMap R (v.adicCompletion K) s := by
    simpa only [integerMap_coe] using
      congrArg (fun z : Integers K v => (z : v.adicCompletion K)) h
  apply IsFractionRing.injective R K
  apply (algebraMap K (v.adicCompletion K)).injective
  simpa only [IsScalarTower.algebraMap_apply R K (v.adicCompletion K)] using hc

theorem ker_integerMap : RingHom.ker (integerMap K v) = ⊥ :=
  (RingHom.injective_iff_ker_eq_bot (integerMap K v)).mp (integerMap_injective K v)

/-- The completion valuation extends the fraction-field valuation. -/
@[simp]
theorem valuation_algebraMap (b : K) :
    (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)
        (algebraMap K (v.adicCompletion K) b) = v.valuation K b := by
  change (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)
      (b : v.adicCompletion K) = v.valuation K b
  exact v.valuedAdicCompletion_eq_valuation' b

/-- Equality of residues is exactly the strict valuation bound on a difference. -/
theorem residue_eq_iff (s t : Integers K v) :
    IsLocalRing.residue (Integers K v) s =
        IsLocalRing.residue (Integers K v) t ↔
      (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)
        ((s : v.adicCompletion K) - (t : v.adicCompletion K)) < 1 := by
  calc
    IsLocalRing.residue (Integers K v) s =
          IsLocalRing.residue (Integers K v) t ↔
        IsLocalRing.residue (Integers K v) (s - t) = 0 := by
          rw [map_sub, sub_eq_zero]
    _ ↔ s - t ∈ IsLocalRing.maximalIdeal (Integers K v) :=
      IsLocalRing.residue_eq_zero_iff (s - t)
    _ ↔ (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)
          ((s : v.adicCompletion K) - (t : v.adicCompletion K)) < 1 :=
      Valuation.mem_maximalIdeal_iff
        (v := (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)) (a := s - t)

/-- The zero fibre of global reduction is the specified height-one prime. -/
theorem globalResidueMap_eq_zero_iff (r : R) :
    globalResidueMap K v r = 0 ↔ r ∈ v.asIdeal := by
  change IsLocalRing.residue (Integers K v) (integerMap K v r) = 0 ↔ _
  rw [IsLocalRing.residue_eq_zero_iff]
  refine (Valuation.mem_maximalIdeal_iff
    (v := (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)) (a := integerMap K v r)).trans ?_
  change (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)
      ((algebraMap R K r : K) : v.adicCompletion K) < 1 ↔ r ∈ v.asIdeal
  rw [v.valuedAdicCompletion_eq_valuation', v.valuation_of_algebraMap]
  exact v.intValuation_lt_one_iff_mem r

/-- Kernel API for the composite, not for the injective map into the integers. -/
theorem ker_globalResidueMap :
    RingHom.ker (globalResidueMap K v) = v.asIdeal := by
  ext r
  change globalResidueMap K v r = 0 ↔ r ∈ v.asIdeal
  exact globalResidueMap_eq_zero_iff K v r

/-- Equivalently, pullback of the local maximal ideal is the original prime. -/
theorem comap_maximalIdeal :
    (IsLocalRing.maximalIdeal (Integers K v)).comap (integerMap K v) =
      v.asIdeal := by
  ext r
  change integerMap K v r ∈ IsLocalRing.maximalIdeal (Integers K v) ↔
      r ∈ v.asIdeal
  rw [← IsLocalRing.residue_eq_zero_iff]
  exact globalResidueMap_eq_zero_iff K v r

/-- Step 1: density produces a fraction-field element, not a global integer. -/
theorem exists_fractionField_close (x : v.adicCompletion K) :
    ∃ b : K,
      (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)
        (algebraMap K (v.adicCompletion K) b - x) < 1 := by
  have hzero : IsOpen {y : v.adicCompletion K |
      (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) y < 1} := by
    simpa only [Valuation.restrict_lt_one_iff] using
      (Valued.isOpen_ball (v.adicCompletion K) (Γ₀ := ℤᵐ⁰) 1)
  have hball : IsOpen {y : v.adicCompletion K |
      (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) (y - x) < 1} :=
    hzero.preimage (continuous_id.sub continuous_const)
  have hd : Dense (Set.range (algebraMap K (v.adicCompletion K))) :=
    IsDedekindDomain.HeightOneSpectrum.denseRange_algebraMap K v
  obtain ⟨y, hy, hyclose⟩ := Dense.exists_mem_open hd hball
    (show ({y : v.adicCompletion K |
      (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) (y - x) < 1}).Nonempty
      from ⟨x, by simp⟩)
  obtain ⟨b, rfl⟩ := hy
  exact ⟨b, hyclose⟩

/-- Step 2: a close fraction is v-integral; a Dedekind approximation then gives
an element of the original global ring with the same residue. -/
theorem exists_global_integer_close (x : Integers K v) :
    ∃ r : R,
      (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)
        (algebraMap R (v.adicCompletion K) r - (x : v.adicCompletion K)) < 1 := by
  obtain ⟨b, hb⟩ := exists_fractionField_close K v (x : v.adicCompletion K)
  have hx : (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)
      (x : v.adicCompletion K) ≤ 1 := x.property
  have hbint : v.valuation K b ≤ 1 := by
    rw [← valuation_algebraMap K v b]
    calc
      (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)
          (algebraMap K (v.adicCompletion K) b) =
          (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)
            ((algebraMap K (v.adicCompletion K) b - (x : v.adicCompletion K)) +
              (x : v.adicCompletion K)) := by rw [sub_add_cancel]
      _ ≤ 1 := Valuation.map_add_le _ hb.le hx
  obtain ⟨r, hr⟩ :=
    v.exists_valuation_sub_lt_of_integer hbint (1 : (ℤᵐ⁰)ˣ)
  have hrb : (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)
      (algebraMap R (v.adicCompletion K) r -
        algebraMap K (v.adicCompletion K) b) < 1 := by
    calc
      (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)
          (algebraMap R (v.adicCompletion K) r -
            algebraMap K (v.adicCompletion K) b) =
          (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)
            (algebraMap K (v.adicCompletion K) (algebraMap R K r - b)) := by
              rw [map_sub (algebraMap K (v.adicCompletion K)),
                IsScalarTower.algebraMap_apply R K (v.adicCompletion K)]
      _ = v.valuation K (algebraMap R K r - b) :=
        valuation_algebraMap K v _
      _ < 1 := by simpa only [Units.val_one] using hr
  refine ⟨r, ?_⟩
  calc
    (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)
        (algebraMap R (v.adicCompletion K) r - (x : v.adicCompletion K)) =
        (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)
          ((algebraMap R (v.adicCompletion K) r -
              algebraMap K (v.adicCompletion K) b) +
            (algebraMap K (v.adicCompletion K) b - (x : v.adicCompletion K))) := by
              congr 1
              ring
    _ < 1 := Valuation.map_add_lt _ hrb hb

/-- Every completed integral element has a global integer with the same residue. -/
theorem exists_global_representative (x : Integers K v) :
    ∃ r : R, globalResidueMap K v r = IsLocalRing.residue (Integers K v) x := by
  obtain ⟨r, hr⟩ := exists_global_integer_close K v x
  refine ⟨r, (residue_eq_iff K v (integerMap K v r) x).2 ?_⟩
  simpa only [integerMap_coe] using hr

/-- This is the surjectivity needed for the comparison theorem. It is stronger
than merely citing surjectivity of `IsLocalRing.residue`. -/
theorem globalResidueMap_surjective :
    Function.Surjective (globalResidueMap K v) := by
  intro z
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective (R := Integers K v) z
  exact exists_global_representative K v x

/-- The canonical map out of R/v, before packaging it as an equivalence. -/
def quotientToResidue : (R ⧸ v.asIdeal) →+* CompletedResidue K v :=
  Ideal.Quotient.lift v.asIdeal (globalResidueMap K v)
    (fun r hr => (globalResidueMap_eq_zero_iff K v r).2 hr)

@[simp]
theorem quotientToResidue_mk (r : R) :
    quotientToResidue K v (Ideal.Quotient.mk v.asIdeal r) =
      globalResidueMap K v r := rfl

theorem quotientToResidue_injective :
    Function.Injective (quotientToResidue K v) :=
  RingHom.lift_injective_of_ker_le_ideal v.asIdeal
    (fun r hr => (globalResidueMap_eq_zero_iff K v r).2 hr)
    (le_of_eq (ker_globalResidueMap K v))

theorem quotientToResidue_surjective :
    Function.Surjective (quotientToResidue K v) := by
  intro z
  obtain ⟨r, hr⟩ := globalResidueMap_surjective K v z
  exact ⟨Ideal.Quotient.mk v.asIdeal r, hr⟩

/-- The canonical residue-field comparison. No finiteness hypothesis is used. -/
def comparison : (R ⧸ v.asIdeal) ≃+* CompletedResidue K v :=
  RingEquiv.ofBijective (quotientToResidue K v)
    ⟨quotientToResidue_injective K v, quotientToResidue_surjective K v⟩

@[simp]
theorem comparison_mk (r : R) :
    comparison K v (Ideal.Quotient.mk v.asIdeal r) = globalResidueMap K v r := rfl

/-- The square with the global quotient map commutes as ring homomorphisms. -/
theorem comparison_comp_mk :
    (comparison K v).toRingHom.comp (Ideal.Quotient.mk v.asIdeal) =
      globalResidueMap K v := by
  ext r
  rfl

/-- This uniqueness equation is the precise sense in which the map is canonical. -/
theorem comparison_unique (e : (R ⧸ v.asIdeal) ≃+* CompletedResidue K v)
    (he : ∀ r : R, e (Ideal.Quotient.mk v.asIdeal r) = globalResidueMap K v r) :
    e = comparison K v := by
  ext z
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact (he r).trans (comparison_mk K v r).symm

/-! ## Automorphisms fixing the prime -/

/-- The existing fraction-field extension of a global ring automorphism.
No preservation of the prime is needed for this algebraic extension. -/
def fractionAut (sigma : R ≃+* R) : K ≃+* K :=
  IsFractionRing.ringEquivOfRingEquiv sigma

@[simp]
theorem fractionAut_algebraMap (sigma : R ≃+* R) (r : R) :
    fractionAut K sigma (algebraMap R K r) = algebraMap R K (sigma r) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap sigma r

/-- An automorphism preserving the ideal induces an automorphism of R/v.
The map-equality orientation accepted by `Ideal.quotientEquiv` is reversed. -/
def quotientAut (sigma : R ≃+* R)
    (hprime : v.asIdeal.map sigma.toRingHom = v.asIdeal) :
    (R ⧸ v.asIdeal) ≃+* (R ⧸ v.asIdeal) :=
  Ideal.quotientEquiv v.asIdeal v.asIdeal sigma hprime.symm

@[simp]
theorem quotientAut_mk (sigma : R ≃+* R)
    (hprime : v.asIdeal.map sigma.toRingHom = v.asIdeal) (r : R) :
    quotientAut v sigma hprime (Ideal.Quotient.mk v.asIdeal r) =
      Ideal.Quotient.mk v.asIdeal (sigma r) := rfl

/-- The induced action on the completed residue field, constructed without
assuming an extension to the completed integer ring. -/
def completedResidueAut (sigma : R ≃+* R)
    (hprime : v.asIdeal.map sigma.toRingHom = v.asIdeal) :
    CompletedResidue K v ≃+* CompletedResidue K v :=
  ((comparison K v).symm.trans (quotientAut v sigma hprime)).trans (comparison K v)

@[simp]
theorem completedResidueAut_comparison (sigma : R ≃+* R)
    (hprime : v.asIdeal.map sigma.toRingHom = v.asIdeal) (z : R ⧸ v.asIdeal) :
    completedResidueAut K v sigma hprime (comparison K v z) =
      comparison K v (quotientAut v sigma hprime z) := by
  simp only [completedResidueAut, RingEquiv.trans_apply, RingEquiv.symm_apply_apply]

@[simp]
theorem completedResidueAut_globalResidueMap (sigma : R ≃+* R)
    (hprime : v.asIdeal.map sigma.toRingHom = v.asIdeal) (r : R) :
    completedResidueAut K v sigma hprime (globalResidueMap K v r) =
      globalResidueMap K v (sigma r) := by
  rw [← comparison_mk K v r, completedResidueAut_comparison,
    quotientAut_mk, comparison_mk]

/-- Compatibility with an actual completed-integer automorphism.
No existence of `tau` is silently asserted here. -/
theorem comparison_naturality (sigma : R ≃+* R)
    (hprime : v.asIdeal.map sigma.toRingHom = v.asIdeal)
    (tau : Integers K v ≃+* Integers K v)
    (hext : ∀ r : R, tau (integerMap K v r) = integerMap K v (sigma r))
    (z : R ⧸ v.asIdeal) :
    IsLocalRing.ResidueField.mapEquiv tau (comparison K v z) =
      comparison K v (quotientAut v sigma hprime z) := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [comparison_mk, quotientAut_mk, comparison_mk]
  change IsLocalRing.residue (Integers K v) (tau (integerMap K v r)) =
    IsLocalRing.residue (Integers K v) (integerMap K v (sigma r))
  rw [hext]

/-- Reduction of any actual extension agrees with the transported action. -/
theorem mapEquiv_eq_completedResidueAut (sigma : R ≃+* R)
    (hprime : v.asIdeal.map sigma.toRingHom = v.asIdeal)
    (tau : Integers K v ≃+* Integers K v)
    (hext : ∀ r : R, tau (integerMap K v r) = integerMap K v (sigma r)) :
    IsLocalRing.ResidueField.mapEquiv tau = completedResidueAut K v sigma hprime := by
  ext y
  obtain ⟨z, rfl⟩ := (comparison K v).surjective y
  exact (comparison_naturality K v sigma hprime tau hext z).trans
    (completedResidueAut_comparison K v sigma hprime z).symm

/-! ## A separate Frobenius-transfer interface

The following result transports a power formula already proved modulo v.
It does not infer the nontriviality of a residue automorphism merely from
stability of v, or infer a quadratic residue degree merely from v = (p).
-/

/-- Every ring equivalence respects powers. In characteristic p this is the
commutative square with the Frobenius endomorphisms. -/
theorem comparison_pow (p : ℕ) (z : R ⧸ v.asIdeal) :
    comparison K v (z ^ p) = (comparison K v z) ^ p :=
  map_pow (comparison K v) z p

/-- It suffices to prove the Frobenius formula on global representatives.
Primality/characteristic hypotheses belong to the proof of `hpow`, not to
this purely algebraic transport statement. -/
theorem completedResidueAut_eq_pow_of_representatives (p : ℕ)
    (sigma : R ≃+* R) (hprime : v.asIdeal.map sigma.toRingHom = v.asIdeal)
    (hpow : ∀ r : R, Ideal.Quotient.mk v.asIdeal (sigma r) =
      (Ideal.Quotient.mk v.asIdeal r) ^ p)
    (y : CompletedResidue K v) :
    completedResidueAut K v sigma hprime y = y ^ p := by
  obtain ⟨r, rfl⟩ := globalResidueMap_surjective K v y
  rw [completedResidueAut_globalResidueMap]
  calc
    globalResidueMap K v (sigma r) =
        comparison K v (Ideal.Quotient.mk v.asIdeal (sigma r)) :=
      (comparison_mk K v (sigma r)).symm
    _ = comparison K v ((Ideal.Quotient.mk v.asIdeal r) ^ p) :=
      congrArg (comparison K v) (hpow r)
    _ = (globalResidueMap K v r) ^ p := by rw [comparison_pow, comparison_mk]

/-- The same power formula for the residue action of an actual extension. -/
theorem mapEquiv_eq_pow_of_representatives (p : ℕ)
    (sigma : R ≃+* R) (hprime : v.asIdeal.map sigma.toRingHom = v.asIdeal)
    (tau : Integers K v ≃+* Integers K v)
    (hext : ∀ r : R, tau (integerMap K v r) = integerMap K v (sigma r))
    (hpow : ∀ r : R, Ideal.Quotient.mk v.asIdeal (sigma r) =
      (Ideal.Quotient.mk v.asIdeal r) ^ p)
    (y : CompletedResidue K v) :
    IsLocalRing.ResidueField.mapEquiv tau y = y ^ p := by
  rw [mapEquiv_eq_completedResidueAut K v sigma hprime tau hext]
  exact completedResidueAut_eq_pow_of_representatives K v p sigma hprime hpow y

/-! ## Independent finite-quadratic-field lemma

This identifies a *nonidentity* algebra automorphism of a quadratic finite
field extension. Establishing the quadratic degree and the nonidentity
hypothesis for an arithmetic prime is a separate arithmetic input.
-/

/-- Over a finite base field, the nonidentity automorphism of a quadratic
finite extension is the cardinality-power Frobenius. This includes
characteristic two. -/
theorem quadratic_aut_eq_frobenius
    (F : Type*) [Field F] [Fintype F]
    (L : Type*) [Field L] [Finite L] [Algebra F L]
    (hdim : Module.finrank F L = 2)
    (s : L ≃ₐ[F] L) (hne : s ≠ 1) (x : L) :
    s x = x ^ Fintype.card F := by
  obtain ⟨n, hn⟩ :=
    (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow F L).2 s
  have hnlt : n.val < 2 := by simpa only [hdim] using n.isLt
  have hnzero : n.val ≠ 0 := by
    intro hz
    apply hne
    simpa only [hz, pow_zero] using hn.symm
  have hnone : n.val = 1 := by omega
  have hs : FiniteField.frobeniusAlgEquivOfAlgebraic F L = s := by
    simpa only [hnone, pow_one] using hn
  calc
    s x = FiniteField.frobeniusAlgEquivOfAlgebraic F L x :=
      congrArg (fun e : L ≃ₐ[F] L => e x) hs.symm
    _ = x ^ Fintype.card F := rfl

/-- The prime-field specialization used at inert quadratic primes. -/
theorem quadratic_zmod_aut_eq_pow
    (p : ℕ) [Fact p.Prime]
    (L : Type*) [Field L] [Finite L] [Algebra (ZMod p) L]
    (hdim : Module.finrank (ZMod p) L = 2)
    (s : L ≃ₐ[ZMod p] L) (hne : s ≠ 1) (x : L) :
    s x = x ^ p := by
  simpa only [ZMod.card] using
    quadratic_aut_eq_frobenius (ZMod p) L hdim s hne x

end AdicCompletionResidueComparison

#print axioms AdicCompletionResidueComparison.ker_globalResidueMap
#print axioms AdicCompletionResidueComparison.globalResidueMap_surjective
#print axioms AdicCompletionResidueComparison.comparison
#print axioms AdicCompletionResidueComparison.comparison_mk
#print axioms AdicCompletionResidueComparison.comparison_naturality
#print axioms AdicCompletionResidueComparison.mapEquiv_eq_pow_of_representatives
#print axioms AdicCompletionResidueComparison.quadratic_zmod_aut_eq_pow
