import UnitaryExponentTriple
import UnitarySortedOrbitEnumeration

/-! The rows enumerated by the original certificate are the admissible orbits. -/

namespace K124.UnitaryPolynomial

open MvPolynomial

noncomputable section

private abbrev firstPair (p : OrbitCode) : ℕ × ℕ := (p.1.1, p.2.1)
private abbrev secondPair (p : OrbitCode) : ℕ × ℕ := (p.1.2, p.2.2)
private abbrev lastPair (m : ℕ) (p : OrbitCode) : ℕ × ℕ :=
  (m - p.1.1 - p.1.2, m - p.2.1 - p.2.2)

private abbrev AcceptedCode (r m : ℕ) := {p : OrbitCode // p ∈ acceptedOrbitCodes r m}

private theorem orderedThree (a b c : Lex (ℕ × ℕ)) :
    ([a, b, c] : List (Lex (ℕ × ℕ))).Pairwise (· ≤ ·) ↔ a ≤ b ∧ b ≤ c := by
  constructor
  · intro h
    obtain ⟨ha, hbc⟩ := List.pairwise_cons.mp h
    exact ⟨ha b (by simp), (List.pairwise_cons.mp hbc).1 c (by simp)⟩
  · rintro ⟨hab, hbc⟩
    refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, by simp⟩⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hab
      · rw [List.mem_singleton.mp hx']
        exact le_trans hab hbc
    · intro x hx
      simp only [List.mem_singleton] at hx
      simpa only [hx] using hbc

private theorem acceptedCode_iff (r m : ℕ) (p : OrbitCode) : p ∈ acceptedOrbitCodes r m ↔
    Finsupp.weight (variableWeight r) (exponentOfTriple (firstPair p) (secondPair p) (lastPair m p)) =
      ((m, m), 0) ∧
    ([toLex (firstPair p), toLex (secondPair p), toLex (lastPair m p)] :
      List (Lex (ℕ × ℕ))).Pairwise (· ≤ ·) := by
  have htest : orbitCodeAccepted r m p = true ↔
      (firstPair p).1 % r = (firstPair p).2 % r ∧
      (secondPair p).1 % r = (secondPair p).2 % r ∧
      (lastPair m p).1 % r = (lastPair m p).2 % r ∧
      toLex (firstPair p) ≤ toLex (secondPair p) ∧
      toLex (secondPair p) ≤ toLex (lastPair m p) := by
    simp [orbitCodeAccepted, Prod.Lex.toLex_le_toLex, and_assoc]
  rw [mem_acceptedOrbitCodes, exponentOfTriple_allowed_iff, orderedThree, htest]
  constructor
  · rintro ⟨hp, hq, ha, hb, hc, hab, hbc⟩
    exact ⟨⟨by dsimp; omega, by dsimp; omega, ha, hb, hc⟩, hab, hbc⟩
  · rintro ⟨⟨hp, hq, ha, hb, hc⟩, hab, hbc⟩
    exact ⟨by dsimp at hp ⊢; omega, by dsimp at hq ⊢; omega, ha, hb, hc, hab, hbc⟩

private def orbitOfCode (r m : ℕ) (p : AcceptedCode r m) : ExponentOrbit r m :=
  let e := exponentOfTriple (firstPair p.val) (secondPair p.val) (lastPair m p.val)
  ⟨exponentKey e, ⟨e, ((acceptedCode_iff r m p.val).1 p.property).1⟩, rfl⟩

private theorem orbitOfCode_key (r m : ℕ) (p : AcceptedCode r m) :
    (orbitOfCode r m p).val = ([firstPair p.val, secondPair p.val, lastPair m p.val] : List (ℕ × ℕ)) :=
  exponentKey_ofTriple _ _ _

private theorem weightOfOrbitTriple (r m : ℕ) (o : ExponentOrbit r m) (a b c : ℕ × ℕ)
    (ho : o.val = ([a, b, c] : List (ℕ × ℕ))) :
    Finsupp.weight (variableWeight r) (exponentOfTriple a b c) = ((m, m), 0) := by
  obtain ⟨d, hd⟩ := o.property
  have he : exponentKey d.val = exponentKey (exponentOfTriple a b c) :=
    hd.trans (ho.trans (exponentKey_ofTriple _ _ _).symm)
  obtain ⟨σ, hσ⟩ := (exponentKey_eq_iff _ _).1 he
  let p : diagonalBidegree ℤ r m := ⟨monomial d.val 1,
    isWeightedHomogeneous_monomial _ _ _ d.property⟩
  have hh : coeff (exponentOfTriple a b c) (coordinateRepresentation ℤ r m σ p).val ≠ 0 := by
    rw [hσ, coeff_coordinateRepresentation]
    change coeff d.val (monomial d.val (1 : ℤ)) ≠ 0
    simp [coeff_monomial]
  exact (coordinateRepresentation ℤ r m σ p).property hh

private theorem orbitOfCode_bijective (r m : ℕ) : Function.Bijective (orbitOfCode r m) := by
  constructor
  · intro p q hpq
    have he := congrArg Subtype.val hpq
    rw [orbitOfCode_key, orbitOfCode_key] at he
    have hperm := (Multiset.coe_eq_coe.mp he).map (toLex : (ℕ × ℕ) → Lex (ℕ × ℕ))
    have hp := ((acceptedCode_iff r m p.val).1 p.property).2
    have hq := ((acceptedCode_iff r m q.val).1 q.property).2
    have hl := List.Perm.eq_of_pairwise' hp hq hperm
    simp only [List.cons.injEq, toLex_inj, and_true] at hl
    have hfirstLeft := congrArg (fun x : ℕ × ℕ => x.1) hl.1
    have hsecondLeft := congrArg (fun x : ℕ × ℕ => x.1) hl.2.1
    have hfirstRight := congrArg (fun x : ℕ × ℕ => x.2) hl.1
    have hsecondRight := congrArg (fun x : ℕ × ℕ => x.2) hl.2.1
    apply Subtype.ext
    exact Prod.ext (Prod.ext hfirstLeft hsecondLeft) (Prod.ext hfirstRight hsecondRight)
  · intro o
    obtain ⟨a, b, c, hsorted, ho⟩ := exists_sortedExponentTriple r m o
    have hw := weightOfOrbitTriple r m o a b c ho
    obtain ⟨hp, hq, _⟩ := (exponentOfTriple_allowed_iff r m a b c).1 hw
    let p : OrbitCode := ((a.1, b.1), (a.2, b.2))
    have he : lastPair m p = c := by
      apply Prod.ext
      · dsimp [p]; omega
      · dsimp [p]; omega
    have hm : p ∈ acceptedOrbitCodes r m := by
      apply (acceptedCode_iff r m p).2
      rw [he]
      exact ⟨hw, hsorted⟩
    refine ⟨⟨p, hm⟩, Subtype.ext ?_⟩
    rw [orbitOfCode_key]
    change (↑([a, b, lastPair m p] : List (ℕ × ℕ)) : Multiset (ℕ × ℕ)) = o.val
    rw [he, ho]

/-- Each admissible orbit has exactly one accepted row code. -/
def acceptedCodeOrbitEquiv (r m : ℕ) : {p : OrbitCode // p ∈ acceptedOrbitCodes r m} ≃ ExponentOrbit r m :=
  Equiv.ofBijective (orbitOfCode r m) (orbitOfCode_bijective r m)

private theorem permTwo {α : Type*} (x y a b : α) :
    [x, y].Perm [a, b] ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  constructor
  · intro h
    have hx : x = a ∨ x = b := by simpa using h.mem_iff.mp (show x ∈ [x, y] by simp)
    rcases hx with hx | hx
    · subst x
      exact Or.inl ⟨rfl, by simpa using (List.Perm.cons_inv h).mem_iff.mp (by simp : y ∈ [y])⟩
    · subst x
      have hh := List.Perm.cons_inv (h.trans (List.Perm.swap b a []))
      exact Or.inr ⟨rfl, by simpa using hh.mem_iff.mp (by simp : y ∈ [y])⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact List.Perm.rfl
    · exact List.Perm.swap _ _ _

private theorem permThree {α : Type*} (x y z a b c : α) :
    [x, y, z].Perm [a, b, c] ↔
      (x = a ∧ y = b ∧ z = c) ∨ (x = a ∧ y = c ∧ z = b) ∨
      (x = b ∧ y = a ∧ z = c) ∨ (x = b ∧ y = c ∧ z = a) ∨
      (x = c ∧ y = a ∧ z = b) ∨ (x = c ∧ y = b ∧ z = a) := by
  have headSwap : [a, b, c].Perm [b, a, c] := List.Perm.swap _ _ _
  have tailSwap : [a, b, c].Perm [a, c, b] := List.Perm.cons _ (List.Perm.swap _ _ _)
  have lastFirst : [a, b, c].Perm [c, a, b] := tailSwap.trans (List.Perm.swap _ _ _)
  constructor
  · intro h
    have hx : x = a ∨ x = b ∨ x = c := by simpa using h.mem_iff.mp (show x ∈ [x, y, z] by simp)
    rcases hx with rfl | rfl | rfl
    · rcases (permTwo _ _ _ _).1 (List.Perm.cons_inv h) with h' | h'
      · exact Or.inl ⟨rfl, h'⟩
      · exact Or.inr (Or.inl ⟨rfl, h'⟩)
    · rcases (permTwo _ _ _ _).1 (List.Perm.cons_inv (h.trans headSwap)) with h' | h'
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, h'⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h'⟩)))
    · rcases (permTwo _ _ _ _).1 (List.Perm.cons_inv (h.trans lastFirst)) with h' | h'
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h'⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, h'⟩))))
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact List.Perm.rfl
    · exact tailSwap.symm
    · exact headSwap.symm
    · exact (headSwap.trans (List.Perm.cons _ (List.Perm.swap _ _ _))).symm
    · exact lastFirst.symm
    · exact (lastFirst.trans (List.Perm.cons _ (List.Perm.swap _ _ _))).symm

/-- The certificate's fixed-row test is the fixed-point condition on the orbit. -/
theorem orbitCodeExchangeFixed_iff (r m : ℕ) (p : AcceptedCode r m) :
    orbitCodeExchangeFixed m p.val = true ↔
      orbitExchange r m (acceptedCodeOrbitEquiv r m p) = acceptedCodeOrbitEquiv r m p := by
  rw [Subtype.ext_iff]
  change orbitCodeExchangeFixed m p.val = true ↔
    (orbitOfCode r m p).val.map Prod.swap = (orbitOfCode r m p).val
  rw [orbitOfCode_key, Multiset.map_coe, Multiset.coe_eq_coe]
  simp only [orbitCodeExchangeFixed, decide_eq_true_eq, List.map_cons, List.map_nil]
  exact (permThree _ _ _ _ _ _).symm

private abbrev fixedRows (r m : ℕ) := (acceptedOrbitCodes r m).filter (orbitCodeExchangeFixed m)

private def fixedCodeOrbitEquiv (r m : ℕ) : {p : OrbitCode // p ∈ fixedRows r m} ≃
    {o : ExponentOrbit r m // orbitExchange r m o = o} := by
  let e := acceptedCodeOrbitEquiv r m
  let accept (p : {p : OrbitCode // p ∈ fixedRows r m}) : AcceptedCode r m :=
    ⟨p.val, (List.mem_filter.mp p.property).1⟩
  refine {
    toFun := fun p => ⟨e (accept p),
      (orbitCodeExchangeFixed_iff r m (accept p)).1 (List.mem_filter.mp p.property).2⟩
    invFun := fun o => ⟨(e.symm o.val).val, List.mem_filter.mpr
      ⟨(e.symm o.val).property, (orbitCodeExchangeFixed_iff r m (e.symm o.val)).2 (by
        change orbitExchange r m (e (e.symm o.val)) = e (e.symm o.val)
        rw [e.apply_symm_apply]
        exact o.property)⟩⟩
    left_inv := by
      intro p
      apply Subtype.ext
      exact congrArg (fun x : AcceptedCode r m => x.val) (e.symm_apply_apply (accept p))
    right_inv := fun o => Subtype.ext (e.apply_symm_apply o.val) }

private def listedFintype {α : Type*} (l : List α) (hl : l.Nodup) : Fintype {x // x ∈ l} :=
  Fintype.ofFinset (⟨(l : Multiset α), by simpa using hl⟩ : Finset α) (fun x => by
    change x ∈ (l : Multiset α) ↔ x ∈ l
    simp)

private theorem cardListed {α : Type*} (l : List α) (hl : l.Nodup) :
    @Fintype.card {x // x ∈ l} (listedFintype l hl) = l.length :=
  Fintype.card_ofFinset _ _

/-- The two executable counts are the number of admissible orbits and of
those fixed by exchange. -/
theorem unitaryOrbitCounts_eq_cardinals (r m : ℕ) : unitaryOrbitCounts r m =
    (Fintype.card (ExponentOrbit r m),
      Fintype.card {o : ExponentOrbit r m // orbitExchange r m o = o}) := by
  rw [unitaryOrbitCounts_eq_code_lengths]
  have h1 := acceptedOrbitCodes_nodup r m
  have h2 := h1.filter (orbitCodeExchangeFixed m)
  have hnum := @Fintype.card_congr _ _ (listedFintype _ h1) _ (acceptedCodeOrbitEquiv r m)
  have hfixed := @Fintype.card_congr _ _ (listedFintype _ h2) _ (fixedCodeOrbitEquiv r m)
  exact Prod.ext ((cardListed _ h1).symm.trans hnum) ((cardListed _ h2).symm.trans hfixed)

private theorem negativeExponentOrbitCount_eq (r m : ℕ) : negativeExponentOrbitCount r m =
    ((unitaryOrbitCounts r m).1 - (unitaryOrbitCounts r m).2) / 2 := by
  rw [unitaryOrbitCounts_eq_cardinals] <;> rfl

/-- The Eisenstein negative contraction quotient has dimension 550. -/
theorem eisensteinNegativeContractionFinrank (F : Type*) [Field F] [CharZero F] :
    Module.finrank F (fixedNegative (coordinateQuotientRepresentation F 6 60)
      (exchangeQuotient F 6 60)) = 550 := by
  rw [finrankNegativeContractionQuotientByOrbits, negativeExponentOrbitCount_eq,
    negativeExponentOrbitCount_eq, show 60 + 1 = 61 by decide, eisensteinOrbits61,
    eisensteinOrbits60] <;> decide

/-- The Gaussian negative contraction quotient has dimension 1240. -/
theorem gaussianNegativeContractionFinrank (F : Type*) [Field F] [CharZero F] :
    Module.finrank F (fixedNegative (coordinateQuotientRepresentation F 4 60)
      (exchangeQuotient F 4 60)) = 1240 := by
  rw [finrankNegativeContractionQuotientByOrbits, negativeExponentOrbitCount_eq,
    negativeExponentOrbitCount_eq, show 60 + 1 = 61 by decide, gaussianOrbits61,
    gaussianOrbits60] <;> decide

#print axioms acceptedCodeOrbitEquiv
#print axioms orbitCodeExchangeFixed_iff
#print axioms unitaryOrbitCounts_eq_cardinals
#print axioms eisensteinNegativeContractionFinrank
#print axioms gaussianNegativeContractionFinrank

end

end K124.UnitaryPolynomial
