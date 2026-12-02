import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic

noncomputable section
namespace K124
open NumberField IntermediateField

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K]
  [IsCyclotomicExtension {p} ℚ K]

private abbrev unitKernel := (powMonoidHom 62 : (ZMod p)ˣ →* (ZMod p)ˣ).ker

def weight63Subgroup : Subgroup Gal(K/ℚ) :=
  (unitKernel p).map (IsCyclotomicExtension.Rat.galEquivZMod p K).symm.toMonoidHom

def weight63FixedField : IntermediateField ℚ K := fixedField (weight63Subgroup p K)

theorem weight63Subgroup_card : Nat.card (weight63Subgroup p K) = (p - 1).gcd 62 := by
  let e := (IsCyclotomicExtension.Rat.galEquivZMod p K).symm.subgroupMap (unitKernel p)
  have h : Nat.card (weight63Subgroup p K) = Nat.card (unitKernel p) := Nat.card_congr e.symm.toEquiv
  rw [h, unitKernel, IsCyclic.card_powMonoidHom_ker, Nat.card_eq_fintype_card,
    ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : p.Prime)]

theorem weight63FixedField_relative_degree :
    Module.finrank (weight63FixedField p K) K = (p - 1).gcd 62 :=
  (IntermediateField.finrank_fixedField_eq_card (weight63Subgroup p K)).trans (weight63Subgroup_card p K)

theorem weight63FixedField_degree :
    Module.finrank ℚ (weight63FixedField p K) = (p - 1) / (p - 1).gcd 62 := by
  rw [← Module.finrank_div_finrank_cancel_right_of_nontrivial ℚ (weight63FixedField p K) K,
    weight63FixedField_relative_degree, IsCyclotomicExtension.Rat.finrank p K,
    Nat.totient_prime (Fact.out : p.Prime)]

theorem weight63_relative_prime_to_degree : ¬ p ∣ Module.finrank (weight63FixedField p K) K := by
  rw [weight63FixedField_relative_degree]
  intro hp
  have h := hp.trans (Nat.gcd_dvd_left (p-1) 62)
  have hlt : p - 1 < p := by have := (Fact.out : p.Prime).two_le; omega
  exact (Nat.not_dvd_of_pos_of_lt (by have := (Fact.out : p.Prime).two_le; omega) hlt) h

theorem weight63_character_on_relativeAut (σ : Gal(K/weight63FixedField p K)) :
    ((IsCyclotomicExtension.Rat.galEquivZMod p K (σ.restrictScalars ℚ))⁻¹)^62 = 1 := by
  have hmem := ((IntermediateField.fixingSubgroupEquiv (weight63FixedField p K)).symm σ).property
  change σ.restrictScalars ℚ ∈ (fixedField (weight63Subgroup p K)).fixingSubgroup at hmem
  rw [fixingSubgroup_fixedField] at hmem
  obtain ⟨u, hu, he⟩ := hmem
  have hχ : IsCyclotomicExtension.Rat.galEquivZMod p K (σ.restrictScalars ℚ) = u := by
    rw [← he]; exact (IsCyclotomicExtension.Rat.galEquivZMod p K).apply_symm_apply u
  change u ^ 62 = 1 at hu
  rw [hχ, inv_pow, hu, inv_one]

#print axioms weight63FixedField_degree
#print axioms weight63_relative_prime_to_degree
#print axioms weight63_character_on_relativeAut
end K124
