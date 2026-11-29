import CertificateData

namespace K124

/-- The divisor characterization of primality over the natural numbers. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

def cutoff : Nat := 2 ^ 31

def smallPart : Nat :=
  (smallPrimePowers.map fun f => f.1 ^ f.2).prod

def obstruction2 : Nat := c2 * j2 * u2
def obstruction5 : Nat := c5 * j5 * u5

theorem shiftedDeterminantScalings :
    w2 = 2 ^ 550 * u2 ∧ w5 = 2 ^ 550 * u5 := by decide +kernel

theorem obstructionGcd :
    Nat.gcd obstruction2 obstruction5 = recordedGcd := by decide +kernel

theorem gcdSmallPartFactorization :
    recordedGcd = smallPart * remainingPart := by decide +kernel

theorem radicalCover :
    candidate ^ 3 = remainingPart * coverQuotient := by decide +kernel

theorem combinedGaussianResidue :
    gaussianResidues.prod % candidate = combinedResidue := by decide +kernel

theorem closingIntegerIdentity :
    bezoutInverse * (combinedResidue : Int) + bezoutCoefficient * (candidate : Int) = 1 := by
  decide +kernel

private theorem coprimeOfPrimeNotDvd {p n : Nat} (hp : IsPrime p) (hn : ¬ p ∣ n) :
    Nat.Coprime p n := by
  apply Nat.gcd_eq_one_iff.mpr
  intro d hdp hdn
  rcases hp.2 d hdp with h | rfl
  · exact h
  · exact False.elim (hn hdn)

private theorem coprimeOfBoundedPowers {p : Nat} (hp : IsPrime p)
    (factors : List (Nat × Nat))
    (h : ∀ f ∈ factors, 0 < f.1 ∧ f.1 < p) :
    Nat.Coprime p ((factors.map fun f => f.1 ^ f.2).prod) := by
  induction factors with
  | nil => exact Nat.coprime_one_right p
  | cons f factors ih =>
    obtain ⟨hpos, hlt⟩ := h f (by simp)
    have base : Nat.Coprime p f.1 :=
      coprimeOfPrimeNotDvd hp (fun hd => Nat.not_le_of_gt hlt (Nat.le_of_dvd hpos hd))
    apply Nat.coprime_mul_iff_right.mpr
    exact ⟨base.pow_right f.2, ih (fun g hg => h g (List.mem_cons_of_mem f hg))⟩

private theorem smallBasesBelowCutoff :
    smallPrimePowers.all (fun f => decide (0 < f.1 ∧ f.1 < cutoff)) = true := by
  decide +kernel

/-- Every large prime common to the two Eisenstein obstructions divides the candidate. -/
theorem largePrimeDvdCandidate {p : Nat} (hp : IsPrime p) (large : cutoff < p)
    (h2 : p ∣ obstruction2) (h5 : p ∣ obstruction5) : p ∣ candidate := by
  have coprimeSmall : Nat.Coprime p smallPart := by
    apply coprimeOfBoundedPowers hp
    intro f hf
    obtain ⟨hpos, hlt⟩ := of_decide_eq_true ((List.all_eq_true.mp smallBasesBelowCutoff) f hf)
    exact ⟨hpos, Nat.lt_trans hlt large⟩
  have hg := Nat.dvd_gcd h2 h5
  rw [obstructionGcd, gcdSmallPartFactorization] at hg
  have hremaining := coprimeSmall.dvd_of_dvd_mul_left hg
  have hpow : p ∣ candidate ^ 3 := by
    rw [radicalCover]
    exact Nat.dvd_trans hremaining (Nat.dvd_mul_right remainingPart coverQuotient)
  by_cases hd : Dvd.dvd p candidate
  · exact hd
  · have hcop := (coprimeOfPrimeNotDvd hp hd).pow_right 3
    have hone := Nat.gcd_eq_one_iff.mp hcop p (Nat.dvd_refl p) hpow
    exact False.elim (Nat.not_le_of_gt (by decide : 1 < 2) (hone ▸ hp.1))

private theorem gaussianResidueUnits :
    gaussianResidues.all (fun r => decide (Nat.Coprime candidate r)) = true := by
  decide +kernel

/-- The six recorded Gaussian determinant or interpolation residues are units modulo H. -/
theorem gaussianUnit {r : Nat} (hr : r ∈ gaussianResidues) : Nat.Coprime candidate r :=
  of_decide_eq_true ((List.all_eq_true.mp gaussianResidueUnits) r hr)

/-- The finite obstruction at the three probes excludes every large prime. -/
theorem noLargeCommonPrime {p : Nat} (hp : IsPrime p) (large : cutoff < p)
    (h2 : p ∣ obstruction2) (h5 : p ∣ obstruction5)
    (h3 : ∃ r ∈ gaussianResidues, p ∣ r) : False := by
  have hd := largePrimeDvdCandidate hp large h2 h5
  obtain ⟨r, hr, hpr⟩ := h3
  have hone := Nat.gcd_eq_one_iff.mp (gaussianUnit hr) p hd hpr
  exact Nat.not_le_of_gt (by decide : 1 < 2) (hone ▸ hp.1)

/-- Logical composition of the pointwise implications with the finite certificate. -/
theorem excludeStrictSelmer (selmerNonzero : Nat → Prop)
    (eisensteinAt2 : ∀ p, IsPrime p → cutoff < p → selmerNonzero p → p ∣ obstruction2)
    (eisensteinAt5 : ∀ p, IsPrime p → cutoff < p → selmerNonzero p → p ∣ obstruction5)
    (gaussianAt3 : ∀ p, IsPrime p → cutoff < p → selmerNonzero p →
      p ∣ candidate → ∃ r ∈ gaussianResidues, p ∣ r)
    {p : Nat} (hp : IsPrime p) (large : cutoff < p) : ¬ selmerNonzero p := by
  intro hs
  have h2 := eisensteinAt2 p hp large hs
  have h5 := eisensteinAt5 p hp large hs
  have hc := largePrimeDvdCandidate hp large h2 h5
  exact noLargeCommonPrime hp large h2 h5 (gaussianAt3 p hp large hs hc)

#print axioms closingIntegerIdentity
#print axioms obstructionGcd
#print axioms noLargeCommonPrime
#print axioms excludeStrictSelmer

end K124
