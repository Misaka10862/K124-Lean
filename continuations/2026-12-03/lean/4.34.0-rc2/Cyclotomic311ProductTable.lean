import Cyclotomic311OrbitProduct
namespace K124.Period311
set_option maxHeartbeats 0
set_option maxRecDepth 20000
open scoped BigOperators
private def bucket : Array ℕ := #[5,0,2,4,4,1,1,0,1,3,3,0,3,0,2,0,3,1,0,2,0,4,2,3,0,2,2,2,4,1,2,2,0,4,3,1,2,4,4,4,2,0,1,3,4,4,0,0,2,0,4,0,4,4,4,1,1,1,3,2,4,0,4,3,2,1,1,4,0,2,3,3,4,3,1,1,1,0,1,2,4,1,2,0,3,2,0,0,1,0,1,0,2,1,2,3,4,1,2,3,1,2,2,3,1,0,1,4,1,4,3,3,3,0,3,4,0,3,4,1,1,0,2,4,1,3,0,4,4,2,3,3,3,2,1,3,2,2,4,2,0,4,0,0,1,2,0,4,3,3,3,1,3,4,2,3,3,2,4,3,1,3,3,3,4,0,2,1,0,0,4,0,2,4,2,2,3,1,2,3,3,3,2,4,4,0,3,1,4,2,0,1,1,4,3,0,4,3,0,3,3,3,4,1,4,1,0,1,3,2,2,1,3,2,1,4,3,2,1,2,0,1,0,1,0,0,2,3,0,2,1,4,2,1,0,1,1,1,3,4,3,3,2,0,4,1,1,2,3,4,0,4,2,3,1,1,1,4,4,4,0,4,0,2,0,0,4,4,3,1,0,2,4,4,4,2,1,3,4,0,2,2,1,4,2,2,2,0,3,2,4,0,2,0,1,3,0,2,0,3,0,3,3,1,0,1,1,4,4,2,0]
private def coeffTable : Array ℤ := #[-56,-48,-45,-52,-48,14,14,11,12,11,17,11,10,12,12,10,12,12,17,11,14,11,12,11,14,14,14,11,12,11,-48,-56,-48,-45,-52,11,14,14,11,12,12,17,11,10,12,11,10,12,12,17,17,11,10,12,12,11,14,14,11,12,-52,-48,-56,-48,-45,12,11,14,14,11,12,12,17,11,10,10,12,12,17,11,12,17,11,10,12,12,11,14,14,11,-45,-52,-48,-56,-48,11,12,11,14,14,14,11,12,11,14,11,10,12,12,17,12,12,17,11,10,11,12,11,14,14,-48,-45,-52,-48,-56]

def productCoeff (i j k : Fin 5) : ℤ := coeffTable[25*i.val+5*j.val+k.val]?.getD 0

private def flag (i : Fin 5) (t : C) : ℤ := if bucket[t.val]?.getD 5=i.val then 1 else 0

private theorem indicator_flag : ∀ i : Fin 5, ∀ t : C, indicator i t = flag i t := by decide +kernel

private def countLoop (i j : Fin 5) (t : C) : ℕ → ℤ
  | 0 => 0
  | n+1 => countLoop i j t n + flag i (n:C)*flag j (t-(n:C))

private theorem partial_sum (i j : Fin 5) (t : C) (n : ℕ) :
    countLoop i j t n = ∑ a ∈ Finset.range n, indicator i (a:C) * indicator j (t-(a:C)) := by
  induction n with
  | zero => simp [countLoop]
  | succ n ih => rw [countLoop,Finset.sum_range_succ,ih,indicator_flag i,indicator_flag j]

private theorem conv_eval (i j : Fin 5) (t : C) :
    conv (indicator i) (indicator j) t = countLoop i j t 311 := by
  rw [partial_sum]
  let f (a : C) := indicator i a * indicator j (t-a)
  have e (x : Fin 311) : ZMod.finEquiv 311 x = (x.val:C) :=
    (ZMod.natCast_zmod_val (ZMod.finEquiv 311 x)).symm
  calc
    _ = ∑ x : Fin 311, f (ZMod.finEquiv 311 x) := (Equiv.sum_comp (ZMod.finEquiv 311).toEquiv f).symm
    _ = ∑ x : Fin 311, f (x.val:C) := Finset.sum_congr rfl fun x _=>congrArg f (e x)
    _ = _ := Fin.sum_univ_eq_sum_range (fun a : ℕ=>f (a:C)) 311

private def atZero (i j : Fin 5) : ℤ := if i=j then 62 else 0
private theorem row_0 : ∀ j : Fin 5, countLoop 0 j 0 311 = atZero 0 j ∧
    ∀ k : Fin 5, countLoop 0 j (representative k) 311 = productCoeff 0 j k + atZero 0 j := by decide +kernel
private theorem row_1 : ∀ j : Fin 5, countLoop 1 j 0 311 = atZero 1 j ∧
    ∀ k : Fin 5, countLoop 1 j (representative k) 311 = productCoeff 1 j k + atZero 1 j := by decide +kernel
private theorem row_2 : ∀ j : Fin 5, countLoop 2 j 0 311 = atZero 2 j ∧
    ∀ k : Fin 5, countLoop 2 j (representative k) 311 = productCoeff 2 j k + atZero 2 j := by decide +kernel
private theorem row_3 : ∀ j : Fin 5, countLoop 3 j 0 311 = atZero 3 j ∧
    ∀ k : Fin 5, countLoop 3 j (representative k) 311 = productCoeff 3 j k + atZero 3 j := by decide +kernel
private theorem row_4 : ∀ j : Fin 5, countLoop 4 j 0 311 = atZero 4 j ∧
    ∀ k : Fin 5, countLoop 4 j (representative k) 311 = productCoeff 4 j k + atZero 4 j := by decide +kernel

noncomputable section
local instance : Fact (Nat.Prime 311) := ⟨by decide⟩
variable {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {311} ℚ K] {ζ : K}

/-- The small integer convolution table is the multiplication table of the actual fixed field. -/
theorem basis_mul (hζ : IsPrimitiveRoot ζ 311) (i j : Fin 5) :
    period hζ i * period hζ j = value hζ (productCoeff i j) := by
  have hh : countLoop i j 0 311 = atZero i j ∧ ∀ k : Fin 5,
      countLoop i j (representative k) 311 = productCoeff i j k + atZero i j := by
    fin_cases i
    · exact row_0 j
    · exact row_1 j
    · exact row_2 j
    · exact row_3 j
    · exact row_4 j

  apply mul_period_of_counts hζ i j _ (atZero i j)
  · exact (conv_eval i j 0).trans hh.1
  · intro k; exact (conv_eval i j _).trans (hh.2 k)

#print axioms basis_mul
end
end K124.Period311
