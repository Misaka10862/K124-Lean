import GaussianParabolicGeneration
import Development.AutomorphicArithmetic.AutomorphicVarieties.AutomorphicForms.Newform

namespace K124

open UpperTheory.V.Af UpperHalfPlane CongruenceSubgroup ModularGroup
open scoped MatrixGroups ModularForm

/-- A translation law for a slash translate gives a law for the associated
cusp stabilizer. -/
theorem cuspStabilizerLawOfTranslateLaw {k : ℤ} (f : ℍ → ℂ)
    (α : SL(2, ℤ)) (w : ℤ) (a : ℂ)
    (h : (f ∣[k] α) ∣[k] (T ^ w) = a • (f ∣[k] α)) :
    f ∣[k] (α * T ^ w * α⁻¹) = a • f := by
  rw [SlashAction.slash_mul, SlashAction.slash_mul, h, ModularForm.SL_smul_slash,
    ← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]

/-- Check a character law on the parabolic generators and `-I`. -/
theorem hasCharOfParabolicGenerators {N k m : ℕ} {χ : DirichletCharacter ℂ N}
    {f : ℍ → ℂ} (p : Fin m → SL(2, ℤ))
    (hgen : Gamma0 N = Subgroup.closure (insert (-1) (Set.range p)))
    (hneg : f ∣[(k : ℤ)] (-1 : SL(2, ℤ)) = χ (-1) • f)
    (hp : ∀ i, f ∣[(k : ℤ)] (p i) = χ ((p i 1 1 : ℤ) : ZMod N) • f) :
    HasChar k χ f := by
  let a : Gamma0 N →* ℂ := χ.toMonoidHom.comp (Gamma0Map N)
  let H : Subgroup SL(2, ℤ) :=
    { carrier := {γ | ∃ h : γ ∈ Gamma0 N, f ∣[(k : ℤ)] γ = a ⟨γ, h⟩ • f}
      one_mem' := ⟨one_mem _, by
        change f ∣[(k : ℤ)] (1 : SL(2, ℤ)) = a 1 • f
        simp⟩
      mul_mem' := by
        rintro γ δ ⟨hγ, hfγ⟩ ⟨hδ, hfδ⟩
        refine ⟨mul_mem hγ hδ, ?_⟩
        change f ∣[(k : ℤ)] (γ * δ) = a ((⟨γ, hγ⟩ : Gamma0 N) * ⟨δ, hδ⟩) • f
        rw [SlashAction.slash_mul, hfγ, ModularForm.SL_smul_slash, hfδ, smul_smul, map_mul]
      inv_mem' := by
        rintro γ ⟨hγ, hfγ⟩
        refine ⟨inv_mem hγ, ?_⟩
        let δ : Gamma0 N := ⟨γ, hγ⟩
        have hab : a δ⁻¹ * a δ = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
        change f ∣[(k : ℤ)] γ⁻¹ = a δ⁻¹ • f
        calc
          _ = a δ⁻¹ • (a δ • (f ∣[(k : ℤ)] γ⁻¹)) := by rw [smul_smul, hab, one_smul]
          _ = a δ⁻¹ • ((a δ • f) ∣[(k : ℤ)] γ⁻¹) := by rw [ModularForm.SL_smul_slash]
          _ = _ := by rw [show a δ • f = f ∣[(k : ℤ)] γ from hfγ.symm,
                        ← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one] }
  have hH : Gamma0 N ≤ H := by
    rw [hgen, Subgroup.closure_le]
    intro γ hγ
    have hΓ : γ ∈ Gamma0 N := hgen.symm ▸ Subgroup.subset_closure hγ
    refine ⟨hΓ, ?_⟩
    change f ∣[(k : ℤ)] γ = χ ((γ 1 1 : ℤ) : ZMod N) • f
    simp only [Set.mem_insert_iff] at hγ
    rcases hγ with rfl | ⟨i, rfl⟩
    · simpa using hneg
    · exact hp i
  intro γ hγ
  obtain ⟨_, he⟩ := hH hγ
  exact he

#print axioms cuspStabilizerLawOfTranslateLaw
#print axioms hasCharOfParabolicGenerators

end K124
