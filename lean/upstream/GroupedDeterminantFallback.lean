import GroupedDeterminantResidues

namespace K124

/-- If the collective pivot search fails, check each modulus on its own. -/
def checkDeterminantBatch {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (d : ℤ) (records : List (ℕ × ℕ)) : Bool :=
  checkGroupedDeterminant A (records.map Prod.fst).prod d ||
    records.all (fun record => checkGroupedDeterminant A record.1 d)

theorem determinantBatchSound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (d : ℤ) (records : List (ℕ × ℕ)) (h : checkDeterminantBatch A d records = true) :
    ∀ record ∈ records,
      (A.map fun z => (z : ZMod record.1)).det = (d : ZMod record.1) := by
  cases hGrouped : checkGroupedDeterminant A (records.map Prod.fst).prod d with
  | true => exact groupedCheckCoversBatch A d records hGrouped
  | false =>
    have hIndividual : records.all (fun r => checkGroupedDeterminant A r.1 d) = true := by
      simpa [checkDeterminantBatch, hGrouped] using h
    intro record hr
    exact determinantResidueOfGroupedCheck A d _ _ (dvd_refl _) (List.all_eq_true.mp hIndividual _ hr)

#print axioms determinantBatchSound

end K124
