/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import OQP36

/-!
# Controls

Direct computations, not using the theorems:

* `Dc`, the matrix `[[1, 2i], [−2i, 1]]`: Hermitian and weakly positive, but `D ⊗ D` is not
  weakly positive (the event `{00, 11}` has value `1 + (2i)² + (−2i)² + 1 = −6`), and `D` is not
  positive semidefinite. Weak positivity is not preserved by composition.
* `Dpe`, the matrix `½[[0, 1], [1, 0]]` on the two histories of one two-outcome experiment: its
  entries are real and non-negative, so every tensor power is weakly positive
  (`weaklyPositive_tensorPow_of_nonneg`); it is normalised and Hermitian but not positive
  semidefinite. It is not a decoherence functional, because it does not decohere on the
  partition by the experiment's outcome. So the decoherence axiom is what excludes it: without
  that axiom the answer to Open Quantum Problem 36 would be yes.
* `Dcl`, the classical decoherence functional `diag(½, ½)` on the same framework, satisfies every
  hypothesis of `posSemidef_of_tensorPow`, so the hypotheses can be met.

The canary at the end confirms that the axiom audit catches `sorry`.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace OQP36.Control

/-- Matrices with real non-negative entries have weakly positive tensor powers. -/
theorem weaklyPositive_tensorPow_of_nonneg {Ω : Type*} {D : Matrix Ω Ω ℂ}
    (h : ∀ a b, 0 ≤ D a b) (n : ℕ) : WeaklyPositive (tensorPow D n) := fun _ =>
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.prod_nonneg fun _ _ => h _ _

/-! ### Weak positivity is not preserved by composition -/

/-- `[[1, 2i], [−2i, 1]]`. -/
def Dc : Matrix (Fin 2) (Fin 2) ℂ := !![1, 2 * Complex.I; -(2 * Complex.I), 1]

theorem Dc_isHermitian : Dc.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Dc]

theorem Dc_weaklyPositive : WeaklyPositive Dc := by
  intro A
  fin_cases A <;> simp [eventValue, Dc, Complex.nonneg_iff]

theorem Dc_tensor_not_weaklyPositive : ¬ WeaklyPositive (tensorPow Dc 2) := by
  intro h
  have := h {![0, 0], ![1, 1]}
  have hne : (![0, 0] : Fin 2 → Fin 2) ≠ ![1, 1] := by decide
  simp only [eventValue, Finset.sum_pair hne, tensorPow, Fin.prod_univ_two] at this
  simp [Dc, Complex.nonneg_iff] at this
  norm_num at this

theorem Dc_not_posSemidef : ¬ Dc.PosSemidef := by
  intro h
  have := (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg ![1, Complex.I])).1
  simp [Dc, dotProduct, mulVec, Fin.sum_univ_two] at this
  norm_num at this

/-! ### The decoherence axiom is essential -/

/-- One experiment with two outcomes. -/
abbrev Hist := History 1 (fun _ => 2)

/-- The history with outcome `0`. -/
def h0 : Hist := fun _ => 0

/-- The history with outcome `1`. -/
def h1 : Hist := fun _ => 1

theorem univ_hist : (Finset.univ : Finset Hist) = {h0, h1} := by decide

theorem h0_ne_h1 : h0 ≠ h1 := by decide

/-- `½[[0, 1], [1, 0]]`. -/
noncomputable def Dpe : Matrix Hist Hist ℂ := fun ω ω' => if ω = ω' then 0 else 1 / 2

theorem Dpe_nonneg (a b : Hist) : 0 ≤ Dpe a b := by
  unfold Dpe
  split_ifs
  · exact le_rfl
  · exact Complex.nonneg_iff.mpr ⟨by norm_num, by norm_num⟩

theorem Dpe_all_powers : ∀ n, WeaklyPositive (tensorPow Dpe n) :=
  weaklyPositive_tensorPow_of_nonneg Dpe_nonneg

theorem Dpe_isHermitian : Dpe.IsHermitian := by
  ext ω ω'
  simp only [conjTranspose_apply, Dpe]
  by_cases h : ω = ω'
  · simp [h]
  · simp [h, Ne.symm h]

theorem Dpe_normalised : eventValue Dpe Finset.univ = 1 := by
  rw [univ_hist]
  simp [eventValue, Dpe, Finset.sum_pair h0_ne_h1, h0_ne_h1, Ne.symm h0_ne_h1]
  norm_num

theorem Dpe_not_posSemidef : ¬ Dpe.PosSemidef := by
  intro h
  have := (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg
    (fun ω => if ω = h0 then 1 else -1))).1
  simp only [dotProduct, mulVec, univ_hist, Finset.sum_pair h0_ne_h1, Dpe] at this
  simp [h0_ne_h1, Ne.symm h0_ne_h1] at this
  norm_num at this

theorem Dpe_not_decoherence : ¬ IsDecoherenceFunctional Dpe := by
  intro h
  have := h.decoheres 0 0 1 (by decide)
  have hA : Finset.univ.filter (fun ω : Hist => ω 0 = 0) = {h0} := by decide
  have hB : Finset.univ.filter (fun ω : Hist => ω 0 = 1) = {h1} := by decide
  rw [hA, hB] at this
  simp [Dpe, h0_ne_h1] at this

/-! ### The hypotheses can be met -/

/-- The classical decoherence functional `diag(½, ½)`. -/
noncomputable def Dcl : Matrix Hist Hist ℂ := fun ω ω' => if ω = ω' then 1 / 2 else 0

theorem Dcl_nonneg (a b : Hist) : 0 ≤ Dcl a b := by
  unfold Dcl
  split_ifs
  · exact Complex.nonneg_iff.mpr ⟨by norm_num, by norm_num⟩
  · exact le_rfl

theorem Dcl_isDecoherenceFunctional : IsDecoherenceFunctional Dcl where
  isHermitian := by
    ext ω ω'
    simp only [conjTranspose_apply, Dcl]
    by_cases h : ω = ω'
    · simp [h]
    · simp [h, Ne.symm h]
  weaklyPositive := fun _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Dcl_nonneg _ _
  normalised := by
    rw [univ_hist]
    simp [eventValue, Dcl, Finset.sum_pair h0_ne_h1, h0_ne_h1, Ne.symm h0_ne_h1]
    norm_num
  decoheres := by
    intro x a a' haa'
    refine Finset.sum_eq_zero fun ω hω => Finset.sum_eq_zero fun ω' hω' => ?_
    simp only [Finset.mem_filter] at hω hω'
    have : ω ≠ ω' := fun h => haa' (hω.2 ▸ hω'.2 ▸ congrFun h x)
    simp [Dcl, this]

theorem Dcl_hypotheses : IsDecoherenceFunctional Dcl ∧ ∀ n, WeaklyPositive (tensorPow Dcl n) :=
  ⟨Dcl_isDecoherenceFunctional, weaklyPositive_tensorPow_of_nonneg Dcl_nonneg⟩

/-! ### The canary, last -/

/-- warning: declaration uses `sorry` -/
#guard_msgs in
theorem canary : False := sorry

end OQP36.Control

/-! ### Axioms of the controls -/

/--
info: 'OQP36.Control.Dc_tensor_not_weaklyPositive' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OQP36.Control.Dc_tensor_not_weaklyPositive

/--
info: 'OQP36.Control.Dpe_not_posSemidef' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OQP36.Control.Dpe_not_posSemidef

/--
info: 'OQP36.Control.Dpe_not_decoherence' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OQP36.Control.Dpe_not_decoherence

/--
info: 'OQP36.Control.Dcl_hypotheses' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OQP36.Control.Dcl_hypotheses

/-- info: 'OQP36.Control.canary' depends on axioms: [sorryAx] -/
#guard_msgs in
#print axioms OQP36.Control.canary
