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
* `Dnv`, on two two-outcome experiments, with histories `00, 01, 10, 11`:
  `(1/16)[[1, 0, 2, 0], [0, 7, 0, −2], [2, 0, 1, 0], [0, −2, 0, 7]]`. It is a decoherence
  functional (`Dnv_isDecoherenceFunctional`) that is not positive semidefinite
  (`Dnv_not_posSemidef`), so `oqp_36` is not vacuous: the first two of its conditions can hold
  together. Its tensor cube is not weakly positive (`Dnv_cube_not_weaklyPositive`: the event
  `{(00, 00, 01), (10, 10, 11)}` has value `−1/2048`), as `oqp_36` requires. Its tensor square is
  weakly positive (all `2¹⁶` events, checked by a script, not in Lean), so it composes with one
  copy of itself but not with two.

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

/-! ### A decoherence functional that is not strongly positive -/

/-- Two experiments with two outcomes each. -/
abbrev Hist2 := History 2 (fun _ => 2)

/-- `16 Dnv`, as an integer matrix. For histories `u = (u₀, u₁)`: the diagonal entry is `1` when
`u₁ = 0` and `7` when `u₁ = 1`; histories with the same `u₁` and different `u₀` couple with `2`
when `u₁ = 0` and `−2` when `u₁ = 1`; all other entries are `0`. -/
def Znv (u v : Hist2) : ℤ :=
  if u = v then (if u 1 = 0 then 1 else 7)
  else if u 1 = v 1 then (if u 1 = 0 then 2 else -2) else 0

/-- `(1/16)[[1, 0, 2, 0], [0, 7, 0, −2], [2, 0, 1, 0], [0, −2, 0, 7]]` on `00, 01, 10, 11`. -/
noncomputable def Dnv : Matrix Hist2 Hist2 ℂ := fun u v => (Znv u v : ℂ) / 16

/-- An integer over `16ⁿ` is non-negative in `ComplexOrder` exactly when the integer is. -/
theorem intCast_div_nonneg_iff (k : ℤ) (n : ℕ) : 0 ≤ (k : ℂ) / 16 ^ n ↔ 0 ≤ k := by
  have h : (k : ℂ) / 16 ^ n = (((k : ℝ) / 16 ^ n : ℝ) : ℂ) := by push_cast; rfl
  rw [h, Complex.zero_le_real, le_div_iff₀ (by positivity), zero_mul]
  exact_mod_cast Iff.rfl

theorem tensorPow_Dnv (n : ℕ) (u v : Fin n → Hist2) :
    tensorPow Dnv n u v = ((∏ i, Znv (u i) (v i) : ℤ) : ℂ) / 16 ^ n := by
  simp only [tensorPow, Dnv, Int.cast_prod, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

theorem eventValue_tensorPow_Dnv (n : ℕ) (A : Finset (Fin n → Hist2)) :
    eventValue (tensorPow Dnv n) A
      = ((∑ a ∈ A, ∑ b ∈ A, ∏ i, Znv (a i) (b i) : ℤ) : ℂ) / 16 ^ n := by
  simp only [eventValue, tensorPow_Dnv, Int.cast_sum, Finset.sum_div]

theorem eventValue_Dnv (A : Finset Hist2) :
    eventValue Dnv A = ((∑ a ∈ A, ∑ b ∈ A, Znv a b : ℤ) : ℂ) / 16 ^ 1 := by
  simp only [eventValue, Dnv, Int.cast_sum, Finset.sum_div, pow_one]

/-- The integer facts, each a computation on the four histories. Weak positivity: on
`{00, 10}` the entries are non-negative, and on `{01, 11}` the block `[[7, −2], [−2, 7]]` is
positive definite, so every event has a non-negative value. -/
theorem Znv_symm : ∀ u v, Znv u v = Znv v u := by decide

theorem Znv_weaklyPositive : ∀ A : Finset Hist2, 0 ≤ ∑ a ∈ A, ∑ b ∈ A, Znv a b := by decide

theorem Znv_total : ∑ a, ∑ b, Znv a b = 16 := by decide

theorem Znv_decoheres : ∀ (x : Fin 2) (a a' : Fin 2), a ≠ a' →
    ∑ ω ∈ Finset.univ.filter (fun ω : Hist2 => ω x = a),
      ∑ ω' ∈ Finset.univ.filter (fun ω' : Hist2 => ω' x = a'), Znv ω ω' = 0 := by decide

/-- `e₀₀ − e₁₀`. -/
def wnv (u : Hist2) : ℤ := if u 1 = 0 then (if u 0 = 0 then 1 else -1) else 0

theorem Znv_quadratic : ∑ u, ∑ v, wnv u * Znv u v * wnv v = -2 := by decide

theorem Dnv_isDecoherenceFunctional : IsDecoherenceFunctional Dnv where
  isHermitian := by
    ext u v
    simp only [conjTranspose_apply, Dnv, star_div₀, star_intCast, star_ofNat, Znv_symm]
  weaklyPositive A := by
    rw [eventValue_Dnv, intCast_div_nonneg_iff]
    exact Znv_weaklyPositive A
  normalised := by
    rw [eventValue_Dnv, Znv_total]
    norm_num
  decoheres x a a' h := by
    have hz := Znv_decoheres x a a' h
    simp only [Dnv, ← Finset.sum_div]
    rw [div_eq_zero_iff]
    left
    exact_mod_cast hz

theorem Dnv_not_posSemidef : ¬ Dnv.PosSemidef := by
  intro h
  have hq := h.dotProduct_mulVec_nonneg (fun u => (wnv u : ℂ))
  have key : star (fun u => (wnv u : ℂ)) ⬝ᵥ (Dnv *ᵥ fun u => (wnv u : ℂ))
      = ((∑ u, ∑ v, wnv u * Znv u v * wnv v : ℤ) : ℂ) / 16 ^ 1 := by
    simp only [dotProduct, mulVec, Pi.star_apply, star_intCast, Dnv, Int.cast_sum, Int.cast_mul,
      Finset.sum_div, Finset.mul_sum, pow_one]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    ring
  rw [key, intCast_div_nonneg_iff, Znv_quadratic] at hq
  norm_num at hq

/-- Two histories of three copies: `(00, 00, 01)` and `(10, 10, 11)`. -/
def u3 : Fin 3 → Hist2 := ![fun _ => 0, fun _ => 0, fun x => if x = 0 then 0 else 1]

def v3 : Fin 3 → Hist2 := ![fun x => if x = 0 then 1 else 0, fun x => if x = 0 then 1 else 0,
  fun _ => 1]

theorem Znv_cube : ∑ a ∈ ({u3, v3} : Finset (Fin 3 → Hist2)), ∑ b ∈ ({u3, v3} : Finset _),
    ∏ i, Znv (a i) (b i) = -2 := by decide

/-- The event `{(00, 00, 01), (10, 10, 11)}` of three copies has value `−2/16³ = −1/2048`. -/
theorem Dnv_cube_not_weaklyPositive : ¬ WeaklyPositive (tensorPow Dnv 3) := by
  intro h
  have := h {u3, v3}
  rw [eventValue_tensorPow_Dnv, intCast_div_nonneg_iff, Znv_cube] at this
  norm_num at this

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

/--
info: 'OQP36.Control.Dnv_isDecoherenceFunctional' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OQP36.Control.Dnv_isDecoherenceFunctional

/--
info: 'OQP36.Control.Dnv_not_posSemidef' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OQP36.Control.Dnv_not_posSemidef

/--
info: 'OQP36.Control.Dnv_cube_not_weaklyPositive' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms OQP36.Control.Dnv_cube_not_weaklyPositive

/-- info: 'OQP36.Control.canary' depends on axioms: [sorryAx] -/
#guard_msgs in
#print axioms OQP36.Control.canary
