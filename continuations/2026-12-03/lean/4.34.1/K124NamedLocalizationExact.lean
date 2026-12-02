import K124LocalizationHomotopySquare
open CategoryTheory CategoryTheory.ExactCategory
namespace K124.GraphLocalizationSquare
open K124NativeResolution
noncomputable section

private theorem transportMiddle {A B C D B' C' : Type*}
    [Group A] [Group B] [Group C] [Group D] [Group B'] [Group C']
    (e : B ≃* B') (d : C ≃* C') (f : B →* C) (g : B' →* C')
    (t : A →* B') (b : C' →* D)
    (w : ∀ x, d (f x) = g (e x)) (h₁ : t.range = g.ker) (h₂ : g.range = b.ker) :
    ∃ (u : Additive A →+ Additive B) (v : Additive C →+ Additive D),
      u.range = (MonoidHom.toAdditive f).ker ∧ (MonoidHom.toAdditive f).range = v.ker := by
  let u := MonoidHom.toAdditive (e.symm.toMonoidHom.comp t)
  let v := MonoidHom.toAdditive (b.comp d.toMonoidHom)
  refine ⟨u,v,?_,?_⟩
  · ext x
    change (∃ a : Additive A, e.symm (t a.toMul) = x.toMul) ↔ f x.toMul = 1
    constructor
    · rintro ⟨a,ha⟩
      apply d.injective
      rw [d.map_one,w,← ha,e.apply_symm_apply]
      exact (show t a.toMul ∈ g.ker from h₁ ▸ (show t a.toMul ∈ t.range from ⟨_,rfl⟩))
    · intro hx
      have hu : e x.toMul ∈ g.ker := by
        change g (e x.toMul) = 1
        rw [← w, hx, map_one]
      obtain ⟨a,ha⟩ := (show e x.toMul ∈ t.range from h₁.symm ▸ hu)
      exact ⟨Additive.ofMul a, e.injective ((e.apply_symm_apply _).trans ha)⟩
  · ext y
    change (∃ a : Additive B, f a.toMul = y.toMul) ↔ b (d y.toMul) = 1
    constructor
    · rintro ⟨a,ha⟩
      have hg : d y.toMul ∈ g.range := ⟨e a.toMul,(w a.toMul).symm.trans (congrArg d ha)⟩
      exact (show d y.toMul ∈ b.ker from h₂ ▸ hg)
    · intro hy
      obtain ⟨x,hx⟩ := (show d y.toMul ∈ g.range from h₂.symm ▸ hy)
      refine ⟨Additive.ofMul (e.symm x),d.injective ?_⟩
      exact (w (e.symm x)).trans (by rw [e.apply_symm_apply,hx])

variable (p : ℕ) [Fact p.Prime]

/-- Both exactness statements for the named localization homomorphism from
the baseline archive; the outside terms are the projective K-groups of the
actual residue ring in degrees 124 and 123. -/
theorem originalNamedLocalizationExact :
    ∃ (transfer : Additive ((PE (Residue p)).K 124) →+ IntegerK124)
      (boundary : Additive (IntegerAwayQuillenK (p : ℤ) 124) →+ Additive ((PE (Residue p)).K 123)),
      transfer.range = (MonoidHom.toAdditive (integerQuillenAwayMap (p : ℤ) (primeInt_ne_zero p) 124)).ker ∧
      (MonoidHom.toAdditive (integerQuillenAwayMap (p : ℤ) (primeInt_ne_zero p) 124)).range = boundary.ker := by
  obtain ⟨e,d,hs⟩ := integerQuillenAwayMap_conjugate p 124
  exact transportMiddle e d _ _ _ _ hs (canonicalProjectiveIntegerK124LocalizationExact p).1
    (canonicalProjectiveIntegerK124LocalizationExact p).2

#print axioms originalNamedLocalizationExact
end
end K124.GraphLocalizationSquare
