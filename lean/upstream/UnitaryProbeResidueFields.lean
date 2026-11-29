import AdicCompletionResidueComparison
import UnitaryInertProbeCompletions
import HermitianIsotropicLineCharts
import WittNeighborCosetCount

/-! The residue fields at the actual inert unitary probes, with the action
of the completed CM conjugation and the two finite cardinalities. -/

namespace K124.UnitaryNeighbors

open NumberField IsDedekindDomain HeightOneSpectrum Formalism.UG
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV UpperTheory.V.Af.Bc
open AdicCompletionResidueComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000

variable {K : Type} [Field K] [NumberField K] [IsCMField K]
variable (p : ℕ) (pp : p.Prime) (hp : (Ideal.span ({(p : 𝓞 K)} : Set (𝓞 K))).IsPrime)

local notation "v" => principalProbePlace K p pp.ne_zero hp
local notation "hv" => principalProbePlace_conjugation p pp.ne_zero hp
local notation "L" => HeightOneSpectrum.adicCompletion K v
local notation "O" => Integers K v
local notation "k" => CompletedResidue K v

theorem probeResidue_char : CharP k p := by
  apply (CharP.charP_iff_prime_eq_zero (R := k) pp).2
  have hz := (globalResidueMap_eq_zero_iff K v (p : 𝓞 K)).2 (Ideal.mem_span_singleton_self _)
  simpa only [map_natCast] using hz

theorem probeResidue_card (hNorm : normV v = p ^ 2) : Nat.card k = p ^ 2 :=
  (Nat.card_congr (comparison K v)).symm.trans hNorm

theorem probeResidue_finite (hNorm : normV v = p ^ 2) : Finite k := by
  apply Nat.finite_of_card_ne_zero
  rw [probeResidue_card p pp hp hNorm]
  exact pow_ne_zero _ pp.ne_zero

/-- The prime-field algebra of the actual completed residue field. -/
def probeResidueAlgebra : Algebra (ZMod p) k := by
  letI := probeResidue_char p pp hp
  exact ZMod.algebra k p

theorem probeResidue_finrank (hNorm : normV v = p ^ 2) :
    letI := probeResidueAlgebra p pp hp
    Module.finrank (ZMod p) k = 2 := by
  letI : Fact p.Prime := ⟨pp⟩
  letI := probeResidueAlgebra p pp hp
  letI := probeResidue_finite p pp hp hNorm
  have h : Nat.card k = Nat.card (ZMod p) ^ Module.finrank (ZMod p) k :=
    Module.natCard_eq_pow_finrank
  rw [probeResidue_card p pp hp hNorm, Nat.card_zmod] at h
  exact Nat.pow_right_injective pp.two_le h.symm

/-- The actual CM conjugation on the completed integers as a ring equivalence. -/
def probeIntegerConj : O ≃+* O := by
  let σ := cmConjAtFixedCompletion v hv
  let s := integralConjugation σ (valued_cmConjAtFixedCompletion v hv)
  have hinv (x : O) : s (s x) = x := Subtype.ext (cmConjAtFixedCompletion_involutive v hv x)
  exact
    { toFun := s
      invFun := s
      left_inv := hinv
      right_inv := hinv
      map_mul' := s.map_mul
      map_add' := s.map_add }

def probeResidueConj : k ≃+* k := IsLocalRing.ResidueField.mapEquiv (probeIntegerConj p pp hp)

theorem probeResidueConj_eq_frobenius {b : ℤ} (e : Coeff b ≃+* 𝓞 K)
    (he : ∀ x, coefficientEmbedding e (star x) = IsCMField.complexConj K (coefficientEmbedding e x))
    (hGenerator : star (QuadraticAlgebra.omega : Coeff b) = QuadraticAlgebra.omega ^ p)
    (x : k) : probeResidueConj p pp hp x = x ^ p := by
  letI := probeResidue_char p pp hp
  letI : Fact p.Prime := ⟨pp⟩
  let c := RingOfIntegers.mapRingEquiv (IsCMField.complexConj K).toRingEquiv
  let red := globalResidueMap K v
  let ω : Coeff b := QuadraticAlgebra.omega
  have hω : c (e ω) = e (star ω) := RingOfIntegers.ext (he ω).symm
  have hReduce (r : 𝓞 K) : probeResidueConj p pp hp (red r) = red (c r) := by
    change IsLocalRing.residue O (probeIntegerConj p pp hp (integerMap K v r)) =
      IsLocalRing.residue O (integerMap K v (c r))
    congr 1
    apply Subtype.ext
    change cmConjAtFixedCompletion v hv (algebraMap (𝓞 K) L r) = algebraMap (𝓞 K) L (c r)
    simp only [IsScalarTower.algebraMap_apply (𝓞 K) K L, cmConjAtFixedCompletion_above] <;> rfl
  obtain ⟨r, rfl⟩ := globalResidueMap_surjective K v x
  rw [hReduce]
  obtain ⟨z, rfl⟩ := e.surjective r
  let f := red.comp (c.toRingHom.comp e.toRingHom)
  let g := (frobenius k p).comp (red.comp e.toRingHom)
  have hEq : f ω = g ω := by
    change red (c (e ω)) = (red (e ω)) ^ p
    rw [hω, show star ω = ω ^ p from hGenerator, map_pow, map_pow]
  have hz : z = (z.re : Coeff b) + (z.im : Coeff b) * ω := by
    apply QuadraticAlgebra.ext <;>
      simp [ω, QuadraticAlgebra.omega, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
  change f z = g z
  calc
    f z = f ((z.re : Coeff b) + (z.im : Coeff b) * ω) := congrArg f hz
    _ = g ((z.re : Coeff b) + (z.im : Coeff b) * ω) := by simp only [map_add, map_mul, map_intCast, hEq]
    _ = g z := congrArg g hz.symm

theorem probeResidue_line_and_trace_card (hNorm : normV v = p ^ 2)
    (hConj : ∀ x : k, probeResidueConj p pp hp x = x ^ p) :
    Nat.card (HermitianIsotropicLineCharts.IsotropicLine p k) = p ^ 3 + 1 ∧
      Nat.card (WittNeighborCosetCount.TraceZero (probeResidueConj p pp hp)) = p := by
  letI : Fact p.Prime := ⟨pp⟩
  letI := probeResidueAlgebra p pp hp
  letI := probeResidue_finite p pp hp hNorm
  letI := Fintype.ofFinite k
  have hdim := probeResidue_finrank p pp hp hNorm
  refine ⟨HermitianIsotropicLineCharts.card_isotropicLine p k hdim, ?_⟩
  have ht (x : k) : x + probeResidueConj p pp hp x = 0 ↔ Algebra.trace (ZMod p) k x = 0 := by
    rw [hConj, ← HermitianIsotropicLineCharts.algebraMap_trace p k hdim x]
    rw [← map_zero (algebraMap (ZMod p) k)]
    exact (algebraMap (ZMod p) k).injective.eq_iff
  let f := Equiv.subtypeEquivRight ht
  exact (Nat.card_congr f).trans (HermitianIsotropicLineCharts.trace_fiber_card p k hdim 0)

theorem gaussianProbe_residue_card_and_frobenius :
    let p := 3
    let pp := Nat.prime_three
    let hp := gaussianProbeIdeal_prime
    let Fp := CompletedResidue GaussianField (principalProbePlace GaussianField p pp.ne_zero hp)
    (∀ x : Fp, probeResidueConj p pp hp x = x ^ p) ∧
      Nat.card (HermitianIsotropicLineCharts.IsotropicLine p Fp) = p ^ 3 + 1 ∧
      Nat.card (WittNeighborCosetCount.TraceZero (probeResidueConj p pp hp)) = p := by
  let w := gaussianProbePlace
  letI : w.asIdeal.LiesOver (Ideal.span {(3 : ℤ)}) :=
    principalProbePlace_liesOver (K := GaussianField) 3 Nat.prime_three gaussianProbeIdeal_prime
  have hF := probeResidueConj_eq_frobenius 3 Nat.prime_three gaussianProbeIdeal_prime
    gaussianIntegerCoordinates gaussianIntegerCoordinates_conj (by decide)
  exact ⟨hF, probeResidue_line_and_trace_card 3 Nat.prime_three gaussianProbeIdeal_prime
    (gaussianProbeIdealNorm w) hF⟩

theorem eisensteinProbe_residue_card_and_frobenius (q : ℕ) (hq : q = 2 ∨ q = 5) :
    let pp : q.Prime := by rcases hq with rfl | rfl <;> decide
    let hp := eisensteinProbeIdeal_prime q hq
    let Fp := CompletedResidue (Kstar 3) (principalProbePlace (Kstar 3) q pp.ne_zero hp)
    (∀ x : Fp, probeResidueConj q pp hp x = x ^ q) ∧
      Nat.card (HermitianIsotropicLineCharts.IsotropicLine q Fp) = q ^ 3 + 1 ∧
      Nat.card (WittNeighborCosetCount.TraceZero (probeResidueConj q pp hp)) = q := by
  let pp : q.Prime := by rcases hq with rfl | rfl <;> decide
  let hp := eisensteinProbeIdeal_prime q hq
  let w := eisensteinProbePlace q hq
  letI : w.asIdeal.LiesOver (Ideal.span {(q : ℤ)}) :=
    principalProbePlace_liesOver (K := Kstar 3) q pp hp
  have hω : star (QuadraticAlgebra.omega : Coeff (-1)) = QuadraticAlgebra.omega ^ q := by
    rcases hq with rfl | rfl <;> decide
  have hF := probeResidueConj_eq_frobenius q pp hp eisensteinIntegerCoordinates
    eisensteinIntegerCoordinates_conj hω
  have hqSet : q ∈ ({2, 5} : Set ℕ) := by simpa using hq
  exact ⟨hF, probeResidue_line_and_trace_card q pp hp (eisensteinKstarProbeNorm q hqSet w) hF⟩

#print axioms probeResidue_card
#print axioms probeResidue_finrank
#print axioms probeResidueConj_eq_frobenius
#print axioms probeResidue_line_and_trace_card
#print axioms gaussianProbe_residue_card_and_frobenius
#print axioms eisensteinProbe_residue_card_and_frobenius

end

end K124.UnitaryNeighbors
