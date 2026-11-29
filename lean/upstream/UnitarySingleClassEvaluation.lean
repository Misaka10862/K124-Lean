import LowRankUnitaryClassSet

namespace K124

open GlobalTheory.BCT.TraceBlocks
open NumberField GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions
open GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped BigOperators Classical

noncomputable section

variable {G H V : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]

/-- The vectors fixed by all rational elements whose image is in the level subgroup. -/
def rationalLevelInvariants (ι : H →* G) (ρ : Representation ℂ H V) (L : Subgroup G) :
    Submodule ℂ V where
  carrier := {v | ∀ h : H, ι h ∈ L → ρ h v = v}
  zero_mem' := by intro h _; exact map_zero (ρ h)
  add_mem' := by
    intro x y hx hy h hh
    rw [map_add, hx h hh, hy h hh]
  smul_mem' := by
    intro a v hv h hh
    rw [map_smul, hv h hh]

/-- With one double coset, evaluation at the identity identifies equivariant
forms with the invariants of the rational level stabilizer. -/
def singleClassEvaluation (ι : H →* G) (ρ : Representation ℂ H V) (L : Subgroup G)
    (hFactor : ∀ g : G, ∃ h : H, ∃ l ∈ L, g = ι h * l) :
    eqvM ι ρ L ≃ₗ[ℂ] rationalLevelInvariants ι ρ L := by
  let evaluation : eqvM ι ρ L →ₗ[ℂ] rationalLevelInvariants ι ρ L := {
    toFun := fun f => ⟨f.val 1, by
      intro h hh
      have e₁ := f.property.1 h 1
      have e₂ := f.property.2 (ι h) hh 1
      rw [mul_one] at e₁
      rw [one_mul] at e₂
      exact e₁.symm.trans e₂⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  refine LinearEquiv.ofBijective evaluation ⟨?_, ?_⟩
  · intro f g h
    have hOne : f.val 1 = g.val 1 := congrArg Subtype.val h
    apply Subtype.ext
    funext x
    obtain ⟨a, l, hl, rfl⟩ := hFactor x
    calc
      _ = ρ a (f.val 1) := by
        rw [f.property.2 l hl (ι a)]
        simpa only [mul_one] using f.property.1 a 1
      _ = ρ a (g.val 1) := congrArg (ρ a) hOne
      _ = _ := by
        rw [g.property.2 l hl (ι a)]
        simpa only [mul_one] using (g.property.1 a 1).symm
  · intro v
    choose a l hl he using hFactor
    let F : G → V := fun x => ρ (a x) v.val
    have hValue {x : G} (b : H) {k : G} (hk : k ∈ L) (hEq : x = ι b * k) :
        F x = ρ b v.val := by
      have hMult : ι (b⁻¹ * a x) = k * (l x)⁻¹ := by
        rw [map_mul, map_inv]
        calc
          _ = (ι b)⁻¹ * (ι (a x) * l x) * (l x)⁻¹ := by group
          _ = (ι b)⁻¹ * (ι b * k) * (l x)⁻¹ := by rw [← he x, hEq]
          _ = _ := by group
      have hIn : ι (b⁻¹ * a x) ∈ L := by
        rw [hMult]
        exact L.mul_mem hk (L.inv_mem (hl x))
      have hFix := v.property (b⁻¹ * a x) hIn
      change ρ (a x) v.val = ρ b v.val
      calc
        _ = ρ (b * (b⁻¹ * a x)) v.val := by rw [mul_inv_cancel_left]
        _ = _ := by rw [map_mul, Module.End.mul_apply, hFix]
    have hF : F ∈ eqvM ι ρ L := by
      constructor
      · intro b x
        have hEq : ι b * x = ι (b * a x) * l x := by
          conv_lhs => rw [he x]
          rw [map_mul, mul_assoc]
        rw [hValue (b * a x) (hl x) hEq, map_mul, Module.End.mul_apply]
      · intro k hk x
        have hEq : x * k = ι (a x) * (l x * k) := by
          conv_lhs => rw [he x, mul_assoc]
        exact hValue (a x) (L.mul_mem (hl x) hk) hEq
    refine ⟨⟨F, hF⟩, Subtype.ext ?_⟩
    have hOne : (1 : G) = ι (1 : H) * 1 := by simp
    change F 1 = v.val
    rw [hValue 1 L.one_mem hOne, map_one] <;> rfl

/-- The full-level equivariant forms in the actual finite-adelic group are
determined by the value at the standard lattice when the class set is one. -/
def finiteUnitaryStandardLevelEvaluation (K : Type) [Field K] [NumberField K] [IsCMField K]
    (r : ℕ) (ρ : Representation ℂ (UE K r) V)
    (hClass : Subsingleton (DoubleCoset.Quotient (ratFinU K r : Set (finU K r))
      (finiteUnitaryStandardLevel K r))) :
    eqvM finPtHom ρ (finiteUnitaryStandardLevel K r) ≃ₗ[ℂ]
      rationalLevelInvariants finPtHom ρ (finiteUnitaryStandardLevel K r) := by
  apply singleClassEvaluation
  intro g
  let R := ratFinU K r
  let S := finiteUnitaryStandardLevel K r
  have hEq : DoubleCoset.mk R S 1 = DoubleCoset.mk R S g := hClass.elim _ _
  obtain ⟨δ, hδ, k, hk, e⟩ := (DoubleCoset.eq R S 1 g).1 hEq
  obtain ⟨b, hb, h⟩ := hδ
  let β : UE K r := ⟨b, hb⟩
  have hβ : finPtHom β = δ := by
    apply Subtype.ext
    apply Subtype.ext
    change ((finPtHom β : finU K r) : UA K r).val = δ.val.val
    rw [finPtHom_apply, FinPtLoc.finPt_eq]
    exact h
  exact ⟨β, k, hk, by rw [hβ]; simpa only [mul_one] using e⟩

/-- At the identity, a finite sum over coset representatives acts by the
sum of the rational factors on the coefficient vector. -/
theorem evaluationAtOneCosetSum (ι : H →* G) (ρ : Representation ℂ H V) (L : Subgroup G)
    {I : Type} [Fintype I] (g : I → G) (γ : I → H) (k : I → G)
    (hk : ∀ i, k i ∈ L) (hFactor : ∀ i, g i = ι (γ i) * k i) (f : eqvM ι ρ L) :
    (∑ i, f.val (g i)) = (∑ i, ρ (γ i)) (f.val 1) := by
  rw [LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [hFactor i, f.property.2 (k i) (hk i) (ι (γ i))]
  simpa only [mul_one] using f.property.1 (γ i) 1

#print axioms singleClassEvaluation
#print axioms finiteUnitaryStandardLevelEvaluation
#print axioms evaluationAtOneCosetSum

end
end K124
