import FractionQuotientTorsion
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Ideal.Quotient.Operations

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace K124

abbrev PadicIntegerQuotient (ℓ : ℕ) [Fact ℓ.Prime] :=
  ℚ_[ℓ] ⧸ (Algebra.linearMap ℤ_[ℓ] ℚ_[ℓ]).range

/-- The mod-ℓ residue field embeds as the ℓ-torsion of the p-adic
fraction quotient, compatibly with multiplication by p-adic integers. -/
theorem padicResidueTorsionEmbedding (ℓ : ℕ) [Fact ℓ.Prime] :
    ∃ i : ZMod ℓ →+ PadicIntegerQuotient ℓ,
      Function.Injective i ∧
      (∀ m : PadicIntegerQuotient ℓ, ℓ • m = 0 ↔ ∃ a, i a = m) ∧
      ∀ (u : ℤ_[ℓ]) (a : ZMod ℓ), u • i a = i (PadicInt.toZMod u * a) := by
  let I : Ideal ℤ_[ℓ] := Ideal.span {(ℓ : ℤ_[ℓ])}
  let f : ℤ_[ℓ] →+* ZMod ℓ := PadicInt.toZMod
  have hp : ℓ.Prime := Fact.out
  have hSurj : Function.Surjective f := fun a =>
    ⟨(a.val : ℤ_[ℓ]), (map_natCast f _).trans (ZMod.natCast_zmod_val a)⟩
  have hKer : RingHom.ker f = I := by
    change RingHom.ker (PadicInt.toZMod : ℤ_[ℓ] →+* ZMod ℓ) = _
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p]
  let e : (ℤ_[ℓ] ⧸ I) ≃+* ZMod ℓ :=
    (Ideal.quotEquivOfEq hKer.symm).trans (RingHom.quotientKerEquivOfSurjective hSurj)
  have he (u : ℤ_[ℓ]) : e (Ideal.Quotient.mk I u) = f u := by
    simp [e]
  obtain ⟨j, hj, hRange⟩ := fractionQuotientTorsion (K := ℚ_[ℓ]) (ℓ : ℤ_[ℓ])
    (Nat.cast_ne_zero.mpr hp.ne_zero) (IsFractionRing.injective ℤ_[ℓ] ℚ_[ℓ])
  let i : ZMod ℓ →+ PadicIntegerQuotient ℓ := j.toAddMonoidHom.comp e.symm.toAddMonoidHom
  refine ⟨i, hj.comp e.symm.injective, ?_, ?_⟩
  · intro m
    have hN : ℓ • m = 0 ↔ ∃ x, j x = m := by
      simpa only [Nat.cast_smul_eq_nsmul] using hRange m
    rw [hN]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨e x, congrArg j (e.symm_apply_apply x)⟩
    · rintro ⟨a, h⟩
      exact ⟨e.symm a, h⟩
  · intro u a
    change u • j (e.symm a) = j (e.symm (f u * a))
    have hu : e.symm (f u) = Ideal.Quotient.mk I u := e.injective (by simp [he])
    rw [map_mul, hu]
    have hs : u • e.symm a = Ideal.Quotient.mk I u * e.symm a := Algebra.smul_def _ _
    rw [← hs, map_smul]

#print axioms padicResidueTorsionEmbedding

end K124
