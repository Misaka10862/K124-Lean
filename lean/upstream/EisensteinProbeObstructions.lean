import EisensteinCertifiedUnitary
import EisensteinClassicalTraceObstruction

namespace K124

open EisensteinRecovery

/-- The trace comparison at an Eisenstein probe specifies a classical
Hecke eigenvector or a vector of the unitary matrix pencil. -/
inductive EisensteinSpectralTrace (F : Type*) [Field F] (q : ℕ)
    {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) (J : Matrix (Fin m) (Fin m) ℤ)
    (B : Matrix I I ℤ) (t : F) : Prop
  | typeII (a : F) (v : Fin n → F) (hv : v ≠ 0)
      (he : (C.map fun x => (x : F)).mulVec v = a • v)
      (ht : t = 1 + (a ^ 2 - 2 * (-1 : F) * (q : F) ^ 124) / (q : F) ^ 124)
  | adjoint (a : F) (v : Fin m → F) (hv : v ≠ 0)
      (he : (J.map fun x => (x : F)).mulVec v = a • v)
      (ht : t = (a ^ 2 / ((-1 : F) * (q : F) ^ 62) - 2) ^ 2 - 1)
  | unitary (a z : F) (v : I → F) (hv : v ≠ 0)
      (he : (B.map fun x => (x : F)).mulVec v =
        ((q : F) ^ 122 * a) • (evaluation.map fun x => (x : F)).mulVec v)
      (ha : a = (q : F) ^ 2 * (z + z⁻¹) + ((q : F) - 1))
      (ht : t = z + 1 + z⁻¹)

abbrev EisensteinSpectralTraceAtTwo (F : Type*) [Field F] (t : F) :=
  EisensteinSpectralTrace F 2 EisensteinProbe2TypeII.T EisensteinProbe2AdjointPlus.T action2 t

abbrev EisensteinSpectralTraceAtFive (F : Type*) [Field F] (t : F) :=
  EisensteinSpectralTrace F 5 EisensteinProbe5TypeII.T EisensteinProbe5AdjointPlus.T action5 t

private theorem padicAlgClIntNorm {ℓ : ℕ} [Fact ℓ.Prime] (z : ℤ) :
    ‖(z : PadicAlgCl ℓ)‖ = ‖(z : ℚ_[ℓ])‖ := by
  simpa only [map_intCast] using PadicAlgCl.norm_extends ℓ (z : ℚ_[ℓ])

private theorem adjointSmallAtProbe {F : Type*} [NormedField F] (q t : F)
    (h : ‖t - (1 + q ^ 124 + (q ^ 124)⁻¹)‖ < 1) :
    ‖t - (1 + (q ^ 62) ^ 2 + ((q ^ 62)⁻¹) ^ 2)‖ < 1 := by
  have hp : (q ^ 62) ^ 2 = q ^ 124 := by rw [← pow_mul]
  rw [hp, inv_pow, hp]
  exact h

theorem eisensteinObstructionAtTwo {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    (hDet : EisensteinUnitaryCRT2.shifted.det = EisensteinUnitaryCRT2.expected)
    (t : PadicAlgCl ℓ) (h : EisensteinSpectralTraceAtTwo (PadicAlgCl ℓ) t)
    (hSmall : ‖t - (1 + (2 : PadicAlgCl ℓ) ^ 124 + ((2 : PadicAlgCl ℓ) ^ 124)⁻¹)‖ < 1) :
    ℓ ∣ obstruction2 := by
  rcases h with ⟨a, v, hv, he, rfl⟩ | ⟨a, v, hv, he, rfl⟩ | ⟨a, z, v, hv, he, ha, rfl⟩
  · exact dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (eisensteinProbe2TypeIISmallTraceDvdC2 padicAlgClIntNorm a v hv he hSmall) _) _
  · exact dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (eisensteinProbe2AdjointSmallTraceDvdJ2
        padicAlgClIntNorm a v hv he (adjointSmallAtProbe 2 _ hSmall)) _) _
  · exact dvd_mul_of_dvd_right
      (eisensteinCertifiedUnitaryAtTwo hℓ2 hDet a z v hv he ha hSmall) _

theorem eisensteinObstructionAtFive {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    (hDet : EisensteinUnitaryCRT5.shifted.det = EisensteinUnitaryCRT5.expected)
    (t : PadicAlgCl ℓ) (h : EisensteinSpectralTraceAtFive (PadicAlgCl ℓ) t)
    (hSmall : ‖t - (1 + (5 : PadicAlgCl ℓ) ^ 124 + ((5 : PadicAlgCl ℓ) ^ 124)⁻¹)‖ < 1) :
    ℓ ∣ obstruction5 := by
  rcases h with ⟨a, v, hv, he, rfl⟩ | ⟨a, v, hv, he, rfl⟩ | ⟨a, z, v, hv, he, ha, rfl⟩
  · exact dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (eisensteinProbe5TypeIISmallTraceDvdC5 padicAlgClIntNorm a v hv he hSmall) _) _
  · exact dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (eisensteinProbe5AdjointSmallTraceDvdJ5
        padicAlgClIntNorm a v hv he (adjointSmallAtProbe 5 _ hSmall)) _) _
  · exact dvd_mul_of_dvd_right
      (eisensteinCertifiedUnitaryAtFive hℓ2 hDet a z v hv he ha hSmall) _

#print axioms eisensteinObstructionAtTwo
#print axioms eisensteinObstructionAtFive

end K124
