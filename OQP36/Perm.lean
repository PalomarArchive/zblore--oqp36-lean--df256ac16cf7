/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import OQP36.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.GroupTheory.Perm.Sign

/-!
# Sums over pairs of permutations

For a square matrix `N` indexed by a finite type `C`, put `P(π, π') = ∏_c N(π c, π' c)` and let
`σ(X, Y) = ∑_{π ∈ X, π' ∈ Y} P(π, π')` for sets `X, Y` of permutations. With `E` the even
permutations and `O` the odd ones (Dowker–Wilkes, Lemma 9):

* `sum_sign_mul_sign`: `∑_{π, π'} ε(π) ε(π') P(π, π') = |C|! · det N`, so
  `σ(E,E) − σ(E,O) − σ(O,E) + σ(O,O) = |C|! · det N`;
* `pairSum_odd_odd`, `pairSum_odd_even`: when `|C| ≥ 2`, composing both permutations with a
  transposition is a bijection `E ≃ O` that preserves `P`, so `σ(O,O) = σ(E,E)` and
  `σ(O,E) = σ(E,O)`;
* `star_pairSum`: for Hermitian `N`, `conj σ(X,Y) = σ(Y,X)` (Dowker–Wilkes, Lemma 10).
-/

@[expose] public section

open Matrix Equiv

namespace OQP36

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- `P(π, π') = ∏_c N(π c, π' c)`. -/
def pairProd (N : Matrix C C ℂ) (π π' : Perm C) : ℂ := ∏ c, N (π c) (π' c)

/-- The even permutations. -/
def evens : Finset (Perm C) := Finset.univ.filter fun π => Perm.sign π = 1

/-- The odd permutations. -/
def odds : Finset (Perm C) := Finset.univ.filter fun π => ¬ Perm.sign π = 1

/-- `σ(X, Y) = ∑_{π ∈ X, π' ∈ Y} P(π, π')`. -/
def pairSum (N : Matrix C C ℂ) (X Y : Finset (Perm C)) : ℂ :=
  ∑ π ∈ X, ∑ π' ∈ Y, pairProd N π π'

/-- The sign of a permutation, in `ℂ`. -/
def sgn (π : Perm C) : ℂ := ((Perm.sign π : ℤ) : ℂ)

lemma sgn_mul (π ρ : Perm C) : sgn (π * ρ) = sgn π * sgn ρ := by
  simp [sgn, Perm.sign_mul]

lemma sgn_mul_self (π : Perm C) : sgn π * sgn π = 1 := by
  rw [← sgn_mul]
  simp only [sgn]
  rcases Int.units_eq_one_or (Perm.sign π) with h | h <;> simp [Perm.sign_mul, h]

lemma sgn_of_mem_evens {π : Perm C} (h : π ∈ evens) : sgn π = 1 := by
  simp only [evens, Finset.mem_filter] at h
  simp [sgn, h.2]

lemma sgn_of_mem_odds {π : Perm C} (h : π ∈ odds) : sgn π = -1 := by
  simp only [odds, Finset.mem_filter] at h
  rcases Int.units_eq_one_or (Perm.sign π) with h' | h'
  · exact absurd h' h.2
  · simp [sgn, h']

/-- `∑_{π, π'} ε(π) ε(π') ∏_c N(π c, π' c) = |C|! · det N`. -/
theorem sum_sign_mul_sign (N : Matrix C C ℂ) :
    ∑ π : Perm C, ∑ π' : Perm C, sgn π * sgn π' * pairProd N π π'
      = (Fintype.card C).factorial * N.det := by
  have hinner : ∀ π : Perm C, ∑ π' : Perm C, sgn π * sgn π' * pairProd N π π' = N.det := by
    intro π
    rw [← Equiv.sum_comp (Equiv.mulRight π)]
    have : ∀ σ : Perm C, sgn π * sgn ((Equiv.mulRight π) σ) * pairProd N π ((Equiv.mulRight π) σ)
        = sgn σ * ∏ d, N d (σ d) := by
      intro σ
      simp only [Equiv.coe_mulRight, pairProd, Perm.coe_mul, Function.comp_apply]
      rw [sgn_mul, show sgn π * (sgn σ * sgn π) = sgn σ * (sgn π * sgn π) by ring, sgn_mul_self,
        mul_one]
      congr 1
      exact Equiv.prod_comp π (fun d => N d (σ d))
    simp only [this]
    rw [← det_transpose, det_apply']
    rfl
  simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]

lemma sum_block (N : Matrix C C ℂ) (X Y : Finset (Perm C)) (u v : ℂ)
    (hX : ∀ π ∈ X, sgn π = u) (hY : ∀ π ∈ Y, sgn π = v) :
    ∑ π ∈ X, ∑ π' ∈ Y, sgn π * sgn π' * pairProd N π π' = u * v * pairSum N X Y := by
  simp only [pairSum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun π hπ => Finset.sum_congr rfl fun π' hπ' => by
    rw [hX π hπ, hY π' hπ']

/-- `σ(E,E) − σ(E,O) − σ(O,E) + σ(O,O) = |C|! · det N`. -/
theorem pairSum_split (N : Matrix C C ℂ) :
    pairSum N evens evens - pairSum N evens odds - pairSum N odds evens + pairSum N odds odds
      = (Fintype.card C).factorial * N.det := by
  rw [← sum_sign_mul_sign]
  have hsplit : ∀ f : Perm C → ℂ, ∑ π, f π = ∑ π ∈ evens, f π + ∑ π ∈ odds, f π := fun f =>
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit]
  simp only [hsplit, Finset.sum_add_distrib]
  rw [sum_block N evens evens 1 1 (fun _ h => sgn_of_mem_evens h) (fun _ h => sgn_of_mem_evens h),
    sum_block N evens odds 1 (-1) (fun _ h => sgn_of_mem_evens h) (fun _ h => sgn_of_mem_odds h),
    sum_block N odds evens (-1) 1 (fun _ h => sgn_of_mem_odds h) (fun _ h => sgn_of_mem_evens h),
    sum_block N odds odds (-1) (-1) (fun _ h => sgn_of_mem_odds h) (fun _ h => sgn_of_mem_odds h)]
  ring

omit [DecidableEq C] in
/-- For Hermitian `N`, `conj σ(X, Y) = σ(Y, X)`. -/
theorem star_pairSum {N : Matrix C C ℂ} (hN : N.IsHermitian) (X Y : Finset (Perm C)) :
    star (pairSum N X Y) = pairSum N Y X := by
  simp only [pairSum, pairProd, star_sum, star_prod]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π' _ => Finset.sum_congr rfl fun π _ =>
    Finset.prod_congr rfl fun c _ => ?_
  exact hN.apply (π' c) (π c)

/-- When `C` has at most one element there are no odd permutations. -/
theorem odds_eq_empty (h : Fintype.card C ≤ 1) : (odds : Finset (Perm C)) = ∅ := by
  have : Subsingleton C := Fintype.card_le_one_iff_subsingleton.mp h
  ext π
  simp [odds, Subsingleton.elim π 1]

/-- Composing with a transposition `τ` maps the even permutations onto the odd ones. -/
theorem odds_eq_map {a b : C} (hab : a ≠ b) :
    (odds : Finset (Perm C)) = evens.map (Equiv.mulRight (Equiv.swap a b)).toEmbedding := by
  ext π
  simp only [odds, evens, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    Equiv.coe_toEmbedding, Equiv.coe_mulRight]
  constructor
  · intro h
    refine ⟨π * Equiv.swap a b, ?_, ?_⟩
    · rw [Perm.sign_mul, Perm.sign_swap hab]
      rcases Int.units_eq_one_or (Perm.sign π) with h' | h'
      · exact absurd h' h
      · simp [h']
    · rw [mul_assoc, Equiv.swap_mul_self, mul_one]
  · rintro ⟨ρ, hρ, rfl⟩
    rw [Perm.sign_mul, Perm.sign_swap hab, hρ]
    decide

omit [DecidableEq C] in
lemma pairProd_mulRight (N : Matrix C C ℂ) (τ π π' : Perm C) :
    pairProd N (π * τ) (π' * τ) = pairProd N π π' := by
  simp only [pairProd, Perm.coe_mul, Function.comp_apply]
  exact Equiv.prod_comp τ (fun c => N (π c) (π' c))

/-- `σ(O,O) = σ(E,E)` when `|C| ≥ 2`. -/
theorem pairSum_odd_odd (N : Matrix C C ℂ) {a b : C} (hab : a ≠ b) :
    pairSum N odds odds = pairSum N evens evens := by
  simp only [pairSum, odds_eq_map hab, Finset.sum_map, Equiv.coe_toEmbedding,
    Equiv.coe_mulRight, pairProd_mulRight]

/-- `σ(O,E) = σ(E,O)` when `|C| ≥ 2`. -/
theorem pairSum_odd_even (N : Matrix C C ℂ) {a b : C} (hab : a ≠ b) :
    pairSum N odds evens = pairSum N evens odds := by
  have hE : (evens : Finset (Perm C)) = odds.map (Equiv.mulRight (Equiv.swap a b)).toEmbedding := by
    rw [odds_eq_map hab, Finset.map_map]
    ext π
    simp
  unfold pairSum
  conv_lhs => rw [odds_eq_map hab]
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [hE, Finset.sum_map]
  simp only [Equiv.coe_toEmbedding, Equiv.coe_mulRight, pairProd_mulRight]

end OQP36
