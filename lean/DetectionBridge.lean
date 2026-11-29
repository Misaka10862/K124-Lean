import FiniteCertificate

namespace K124

/-- A signed determinant with a recorded unit residue is indivisible by any
prime dividing the candidate modulus. -/
theorem gaussianDeterminantNotDvd {p r : Nat} {determinant : Int}
    (hp : IsPrime p) (hH : p ∣ candidate) (hr : r ∈ gaussianResidues)
    (hresidue : determinant % (candidate : Int) = (r : Int)) :
    ¬ (p : Int) ∣ determinant := by
  intro hdet
  have hH' := Int.natCast_dvd_natCast.mpr hH
  have hmod : (p : Int) ∣ determinant % (candidate : Int) := by
    rw [Int.emod_def]
    exact Int.dvd_sub hdet (Int.dvd_mul_of_dvd_left hH')
  rw [hresidue] at hmod
  have hone := Nat.gcd_eq_one_iff.mp (gaussianUnit hr) p hH (Int.natCast_dvd_natCast.mp hmod)
  exact Nat.not_le_of_gt (by decide : 1 < 2) (hone ▸ hp.1)

private theorem existsPrimeDivisor (n : Nat) (hn : 2 ≤ n) :
    ∃ p, IsPrime p ∧ p ∣ n := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∀ d, d ∣ n → d = 1 ∨ d = n
    · exact ⟨n, ⟨hn, h⟩, Nat.dvd_refl n⟩
    · obtain ⟨d, hd⟩ := Classical.not_forall.mp h
      have hdn : d ∣ n := Classical.byContradiction (fun hnd => hd (fun hd' => False.elim (hnd hd')))
      have hne : d ≠ 1 := fun heq => hd (fun _ => Or.inl heq)
      have hltn : d < n := Nat.lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdn)
        (fun heq => hd (fun _ => Or.inr heq))
      have hdpos : d ≠ 0 := fun hz => by
        rw [hz, Nat.zero_dvd] at hdn
        omega
      obtain ⟨p, hp, hpD⟩ := ih d hltn (by omega)
      exact ⟨p, hp, Nat.dvd_trans hpD hdn⟩

/-- For a positive order, the external small-prime reduction and the three
pointwise implications suffice to force order one. -/
theorem orderOneOfSelmerComparison {order : Nat} (positive : 0 < order)
    (selmerNonzero : Nat → Prop)
    (comparison : ∀ p, IsPrime p → p ∣ order → cutoff < p ∧ selmerNonzero p)
    (eisensteinAt2 : ∀ p, IsPrime p → cutoff < p → selmerNonzero p → p ∣ obstruction2)
    (eisensteinAt5 : ∀ p, IsPrime p → cutoff < p → selmerNonzero p → p ∣ obstruction5)
    (gaussianAt3 : ∀ p, IsPrime p → cutoff < p → selmerNonzero p →
      p ∣ candidate → ∃ r ∈ gaussianResidues, p ∣ r) :
    order = 1 := by
  by_cases h : order = 1
  · exact h
  · obtain ⟨p, hp, horder⟩ := existsPrimeDivisor order (by omega)
    obtain ⟨large, hs⟩ := comparison p hp horder
    exact False.elim (excludeStrictSelmer selmerNonzero eisensteinAt2 eisensteinAt5 gaussianAt3 hp large hs)

#print axioms gaussianDeterminantNotDvd
#print axioms orderOneOfSelmerComparison

end K124
