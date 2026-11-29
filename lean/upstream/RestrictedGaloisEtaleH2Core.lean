import Mathlib

/-!
# Algebraic interfaces for the restricted-Galois / etale H^2 audit

Target: Lean 4.33.1, Mathlib
  0df444a360eaa60ab8c11dca51a86af692955474.

The replay log records compilation and the axiom audits.

The theorems below are elementary algebraic interfaces, not a formalization of
etale cohomology, class field theory, or the comparison theorem itself:

* killing the right-hand obstruction and THEN the left-hand lift kills the
  middle class in a compatible exact diagram;
* eventual vanishing under forward transition maps makes a direct limit zero;
* a restriction map is injective when corestriction composed with restriction
  is multiplication by an invertible scalar.

In the arithmetic application, the three groups in the first theorem are
Pic / ell, H^2(mu_ell), and Br[ell]. The inputs about killing classes must be
proved arithmetically; they are explicit hypotheses, not additional axioms.
-/

namespace RestrictedGaloisEtaleH2Core

section TwoStage

variable {I : Type*} [Preorder I]
variable {P H B : I → Type*}
variable [∀ i, AddCommGroup (P i)]
variable [∀ i, AddCommGroup (H i)]
variable [∀ i, AddCommGroup (B i)]

/-- An exact-diagram chase which explicitly uses two successive enlargements.

Only exactness at the middle term is needed. In particular, the statement does
not assume that making the outer maps zero makes a single middle map zero.
-/
theorem kill_middle_in_two_steps
    (rP : ∀ i j, i ≤ j → P i →+ P j)
    (rH : ∀ i j, i ≤ j → H i →+ H j)
    (rB : ∀ i j, i ≤ j → B i →+ B j)
    (left : ∀ i, P i →+ H i)
    (right : ∀ i, H i →+ B i)
    (hcomp : ∀ i j k (hij : i ≤ j) (hjk : j ≤ k) (x : H i),
      rH j k hjk (rH i j hij x) = rH i k (hij.trans hjk) x)
    (hleft : ∀ i j (hij : i ≤ j) (x : P i),
      rH i j hij (left i x) = left j (rP i j hij x))
    (hright : ∀ i j (hij : i ≤ j) (x : H i),
      right j (rH i j hij x) = rB i j hij (right i x))
    (hlift : ∀ i (x : H i), right i x = 0 → ∃ y : P i, left i y = x)
    (hkillB : ∀ i (x : B i), ∃ (j : I) (hij : i ≤ j), rB i j hij x = 0)
    (hkillP : ∀ i (x : P i), ∃ (j : I) (hij : i ≤ j), rP i j hij x = 0)
    (i : I) (x : H i) :
    ∃ (k : I) (hik : i ≤ k), rH i k hik x = 0 := by
  obtain ⟨j, hij, hb⟩ := hkillB i (right i x)
  have hkernel : right j (rH i j hij x) = 0 :=
    (hright i j hij x).trans hb
  obtain ⟨y, hy⟩ := hlift j (rH i j hij x) hkernel
  obtain ⟨k, hjk, hyzero⟩ := hkillP j y
  refine ⟨k, hij.trans hjk, ?_⟩
  calc
    rH i k (hij.trans hjk) x = rH j k hjk (rH i j hij x) :=
      (hcomp i j k hij hjk x).symm
    _ = rH j k hjk (left j y) := congrArg (rH j k hjk) hy.symm
    _ = left k (rP j k hjk y) := hleft j k hjk y
    _ = left k 0 := congrArg (left k) hyzero
    _ = 0 := map_zero _

end TwoStage

section DirectLimits

variable {I : Type*} [Preorder I] [DecidableEq I]
variable [Nonempty I] [IsDirectedOrder I]
variable {A : I → Type*} [∀ i, AddCommGroup (A i)]

/-- Forward transition maps are the restriction maps in the arithmetic
application. The colimit is a direct limit, not an inverse limit. -/
theorem directLimit_eq_zero_of_eventually_zero
    (r : ∀ i j, i ≤ j → A i →+ A j)
    (hkill : ∀ i (x : A i), ∃ (j : I) (hij : i ≤ j), r i j hij x = 0)
    (z : AddCommGroup.DirectLimit A r) : z = 0 := by
  refine AddCommGroup.DirectLimit.induction_on z ?_
  intro i x
  obtain ⟨j, hij, hx⟩ := hkill i x
  calc
    AddCommGroup.DirectLimit.of A r i x =
        AddCommGroup.DirectLimit.of A r j (r i j hij x) :=
      (AddCommGroup.DirectLimit.of_f (G := A) (f := r) hij x).symm
    _ = 0 := by rw [hx, map_zero]

/-- Eventual vanishing implies that the direct limit is the zero group. -/
theorem directLimit_subsingleton_of_eventually_zero
    (r : ∀ i j, i ≤ j → A i →+ A j)
    (hkill : ∀ i (x : A i), ∃ (j : I) (hij : i ≤ j), r i j hij x = 0) :
    Subsingleton (AddCommGroup.DirectLimit A r) := by
  refine ⟨fun x y => ?_⟩
  exact (directLimit_eq_zero_of_eventually_zero r hkill x).trans
    (directLimit_eq_zero_of_eventually_zero r hkill y).symm

/-- The converse uses the genuine directed-system identities. -/
theorem eventually_zero_of_directLimit_subsingleton
    (r : ∀ i j, i ≤ j → A i →+ A j)
    [DirectedSystem A (fun i j hij => r i j hij)]
    (hzero : Subsingleton (AddCommGroup.DirectLimit A r)) :
    ∀ i (x : A i), ∃ (j : I) (hij : i ≤ j), r i j hij x = 0 := by
  intro i x
  letI : Subsingleton (AddCommGroup.DirectLimit A r) := hzero
  have hx : AddCommGroup.DirectLimit.of A r i x = 0 := Subsingleton.elim _ _
  exact AddCommGroup.DirectLimit.of.zero_exact (G := A) (f := r) i x hx

/-- Classwise killing, not a single cover annihilating the entire group,
is exactly the condition needed for vanishing of the direct limit. -/
theorem directLimit_subsingleton_iff
    (r : ∀ i j, i ≤ j → A i →+ A j)
    [DirectedSystem A (fun i j hij => r i j hij)] :
    Subsingleton (AddCommGroup.DirectLimit A r) ↔
      ∀ i (x : A i), ∃ (j : I) (hij : i ≤ j), r i j hij x = 0 := by
  constructor
  · exact eventually_zero_of_directLimit_subsingleton r
  · exact directLimit_subsingleton_of_eventually_zero r

end DirectLimits

section Transfer

variable {k : Type*} [Field k]
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]
variable [Module k A] [Module k B]

/-- This is the algebraic content of restriction injectivity for a cover whose
index is invertible in the coefficient field.

There is deliberately no statement saying that scalar zero forces restriction
itself to vanish; such a statement would be false. -/
theorem restriction_injective_of_transfer
    (res : A →ₗ[k] B) (cor : B →ₗ[k] A)
    (c : k) (hc : c ≠ 0)
    (htrace : ∀ x : A, cor (res x) = c • x) :
    Function.Injective res := by
  intro x y hxy
  have hscaled : c • x = c • y := by
    calc
      c • x = cor (res x) := (htrace x).symm
      _ = cor (res y) := congrArg cor hxy
      _ = c • y := htrace y
  have hcancel := congrArg (fun z : A => c⁻¹ • z) hscaled
  simpa [smul_smul, hc] using hcancel

end Transfer

#print axioms kill_middle_in_two_steps
#print axioms directLimit_subsingleton_iff
#print axioms restriction_injective_of_transfer

end RestrictedGaloisEtaleH2Core
