import CuspFormFromCertifiedAtlas
import EtaCuspTranslation

namespace K124

open UpperHalfPlane ModularForm CongruenceSubgroup ModularGroup UpperTheory.V.Af
open scoped BigOperators MatrixGroups ModularForm

noncomputable section

/-- The common cusp geometry for a family of eta products with fixed
dilation integers and level. -/
structure EtaCuspAtlas (N c d : ℕ) where
  representatives : Fin c → SL(2, ℤ)
  widths : Fin c → ℕ
  widths_pos : ∀ i, 0 < widths i
  divisors : Fin d → ℤ
  divisors_pos : ∀ j, 0 < divisors j
  factors : ∀ i j, EtaCuspFactor (representatives i) (divisors j)
  frequency : Fin c → Fin d → ℕ
  frequency_pos : ∀ i j, 0 < frequency i j
  frequency_identity : ∀ i j,
    (frequency i j : ℤ) * (factors i j).h = (widths i : ℤ) * (factors i j).g
  covers : ∀ γ : SL(2, ℤ), ∃ i : Fin c, ∃ t : ℤ,
    γ * (representatives i * T ^ t)⁻¹ ∈ Gamma0 N
  generates : Gamma0 N = Subgroup.closure (insert (-1) (Set.range fun i : Fin c =>
    representatives i * T ^ (widths i : ℤ) * (representatives i)⁻¹))

def EtaCuspAtlas.orderTimesTwentyFour {N c d : ℕ} (A : EtaCuspAtlas N c d)
    (r : Fin d → ℤ) (i : Fin c) : ℤ := ∑ j, (A.frequency i j : ℤ) * r j

private theorem phaseOfTwentyFourMultiple (t : ℤ) : etaTranslationPhase (24 * t) = 1 := by
  calc
    _ = Complex.exp ((t : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) := by
      simp only [etaTranslationPhase, Int.cast_mul, Int.cast_ofNat]
      congr 1
      ring
    _ = _ := Complex.exp_int_mul_two_pi_mul_I t

private theorem phaseOfTwelve : etaTranslationPhase 12 = -1 := by
  simp only [etaTranslationPhase, Int.cast_ofNat]
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (12 : ℂ) / 24 =
    (Real.pi : ℂ) * Complex.I by ring, Complex.exp_pi_mul_I]

theorem etaTranslationPhaseOfRemainder {n : ℤ} (h : n % 24 = 0 ∨ n % 24 = 12) :
    etaTranslationPhase n = if n % 24 = 0 then 1 else -1 := by
  have he : n = 24 * (n / 24) + n % 24 := by omega
  calc
    etaTranslationPhase n = etaTranslationPhase (24 * (n / 24)) * etaTranslationPhase (n % 24) :=
      (congrArg etaTranslationPhase he).trans (etaTranslationPhaseAdd ..)
    _ = _ := by
      rw [phaseOfTwentyFourMultiple, one_mul]
      rcases h with hz | ht
      · simp [hz, etaTranslationPhase]
      · simp [ht, phaseOfTwelve]

/-- A factored atlas, the phase table, and strictly positive cusp
orders give an actual cusp form of the specified character. -/
def etaCuspFormOfAtlas {N c d k : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (A : EtaCuspAtlas N c d) (r : Fin d → ℤ)
    (hweight : ∑ j, r j = 2 * (k : ℤ))
    (hneg : dilatedEtaProduct A.divisors r ∣[(k : ℤ)] (-1 : SL(2, ℤ)) =
      χ (-1) • dilatedEtaProduct A.divisors r)
    (hphase : ∀ i, etaTranslationPhase (A.orderTimesTwentyFour r i) =
      χ (((A.representatives i * T ^ (A.widths i : ℤ) * (A.representatives i)⁻¹) 1 1 : ℤ) : ZMod N))
    (hpositive : ∀ i, 0 < A.orderTimesTwentyFour r i) :
    {f : CuspForm (Gamma1 N) (k : ℤ) // HasChar k χ f} := by
  have hChar : HasChar k χ (dilatedEtaProduct A.divisors r) := by
    refine hasCharOfParabolicGenerators _ A.generates hneg fun i => ?_
    rw [← hphase i]
    exact etaProductParabolicMultiplier (A.representatives i) A.divisors r A.divisors_pos
      (A.factors i) k hweight (A.widths i : ℤ) (fun j => A.frequency i j) (A.frequency_identity i)
  have hZero (i : Fin c) : IsZeroAtImInfty (dilatedEtaProduct A.divisors r ∣[(k : ℤ)] A.representatives i) :=
    etaProductTranslatedZeroAtCusp (A.representatives i) A.divisors r A.divisors_pos
      (A.factors i) k hweight (A.widths_pos i) (A.frequency i) (A.frequency_pos i)
      (A.frequency_identity i) (hpositive i)
  exact ⟨cuspFormOfCertifiedAtlas A.representatives A.covers hChar
    (dilatedEtaProductHolomorphic A.divisors r A.divisors_pos) hZero, hChar⟩

#print axioms etaTranslationPhaseOfRemainder
#print axioms etaCuspFormOfAtlas

end

end K124
