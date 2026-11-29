import RankThreePureInnerTwist

/-! The order-two descent actions and the full matrix cocycle for the standard form. -/

namespace K124.UnitaryDescent

open Matrix

variable {R : Type*} [CommRing R]

private theorem inverseTranspose_involutive (g : GL (Fin 3) R) :
    inverseTranspose (inverseTranspose g) = g :=
  inverseTranspose.left_inv g

private theorem map_inverseTranspose (σ : R →+* R) (g : GL (Fin 3) R) :
    Matrix.GeneralLinearGroup.map σ (inverseTranspose g) =
      inverseTranspose (Matrix.GeneralLinearGroup.map σ g) := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rfl

private theorem standardAction_involutive (σ : R →+* R) (hσ : σ.comp σ = RingHom.id R)
    (g : GL (Fin 3) R) : standardAction σ (standardAction σ g) = g := by
  change inverseTranspose (Matrix.GeneralLinearGroup.map σ
    (inverseTranspose (Matrix.GeneralLinearGroup.map σ g))) = g
  rw [map_inverseTranspose, inverseTranspose_involutive]
  change ((Matrix.GeneralLinearGroup.map σ).comp (Matrix.GeneralLinearGroup.map σ)) g = g
  rw [← Matrix.GeneralLinearGroup.map_comp, hσ, Matrix.GeneralLinearGroup.map_id,
    MonoidHom.id_apply]

private theorem wittAction_involutive (σ : R →+* R) (hσ : σ.comp σ = RingHom.id R)
    (g : GL (Fin 3) R) : gramAction σ (wittGram R) (gramAction σ (wittGram R) g) = g := by
  let J := wittGram R
  have hJ : standardAction σ J = J⁻¹ := by
    calc
      _ = J * gramAction σ J J * J⁻¹ := (rankThreeWittTwist R σ J).symm
      _ = J⁻¹ := by rw [rankThreeWittCocycle R σ, one_mul]
  unfold gramAction
  change J⁻¹ * standardAction σ (J⁻¹ * standardAction σ g * J) * J = g
  rw [map_mul, map_mul, map_inv, hJ, standardAction_involutive σ hσ]
  group

/-- For a quadratic coefficient automorphism, `false` denotes the identity and `true` conjugation. -/
def wittQuadraticAction (σ : R →+* R) (b : Bool) (g : GL (Fin 3) R) : GL (Fin 3) R :=
  if b then gramAction σ (wittGram R) g else g

/-- The corresponding quadratic action for the identity Gram matrix. -/
def standardQuadraticAction (σ : R →+* R) (b : Bool) (g : GL (Fin 3) R) : GL (Fin 3) R :=
  if b then standardAction σ g else g

/-- The matrix cocycle on the order-two quotient. -/
def wittQuadraticCocycle (R : Type*) [CommRing R] (b : Bool) : GL (Fin 3) R :=
  if b then wittGram R else 1

theorem wittQuadraticAction_comp (σ : R →+* R) (hσ : σ.comp σ = RingHom.id R)
    (a b : Bool) (g : GL (Fin 3) R) :
    wittQuadraticAction σ (a.xor b) g = wittQuadraticAction σ a (wittQuadraticAction σ b g) := by
  cases a <;> cases b <;> simp [wittQuadraticAction, wittAction_involutive σ hσ]

theorem standardQuadraticAction_comp (σ : R →+* R) (hσ : σ.comp σ = RingHom.id R)
    (a b : Bool) (g : GL (Fin 3) R) :
    standardQuadraticAction σ (a.xor b) g =
      standardQuadraticAction σ a (standardQuadraticAction σ b g) := by
  cases a <;> cases b <;> simp [standardQuadraticAction, standardAction_involutive σ hσ]

theorem wittQuadraticCocycle_comp (σ : R →+* R) (a b : Bool) :
    wittQuadraticCocycle R (a.xor b) =
      wittQuadraticCocycle R a * wittQuadraticAction σ a (wittQuadraticCocycle R b) := by
  cases a <;> cases b <;>
    simp [wittQuadraticCocycle, wittQuadraticAction, rankThreeWittCocycle,
      show gramAction σ (wittGram R) 1 = 1 by simp [gramAction]]

theorem wittQuadraticCocycle_twist (σ : R →+* R) (a : Bool) (g : GL (Fin 3) R) :
    wittQuadraticCocycle R a * wittQuadraticAction σ a g * (wittQuadraticCocycle R a)⁻¹ =
      standardQuadraticAction σ a g := by
  cases a <;> simp [wittQuadraticCocycle, wittQuadraticAction, standardQuadraticAction, rankThreeWittTwist]

#print axioms wittQuadraticAction_comp
#print axioms standardQuadraticAction_comp
#print axioms wittQuadraticCocycle_comp
#print axioms wittQuadraticCocycle_twist

end K124.UnitaryDescent
