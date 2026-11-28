/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import OQP36.Defs
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Order.Minimal

/-!
# A negative principal minor

`exists_det_neg`: a Hermitian matrix that is not positive semidefinite has a principal submatrix
with negative determinant.

Take a set `C` of indices, minimal among those that support a vector `x` with `x†Nx < 0`. On `C`
the submatrix `M` has a negative eigenvalue `λᵢ`. Every other eigenvalue is positive: if `λⱼ ≤ 0`
for some `j ≠ i`, a combination `z = eᵢ + β eⱼ` of the two eigenvectors can be made to vanish at a
coordinate `c` where `eⱼ c ≠ 0`, and then `z†Mz = λᵢ + |β|² λⱼ < 0` with `z` supported on
`C \ {c}`, against minimality. So `det M = ∏ λ < 0`.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace OQP36

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- The vector on `Ω` that is `y` on `C` and `0` elsewhere. -/
def extend (C : Finset Ω) (y : C → ℂ) : Ω → ℂ :=
  fun i => if h : i ∈ C then y ⟨i, h⟩ else 0

omit [DecidableEq Ω] in
lemma sum_eq_sum_coe (C : Finset Ω) (g : Ω → ℂ) (hg : ∀ i, i ∉ C → g i = 0) :
    ∑ i, g i = ∑ i : C, g i := by
  rw [← Finset.sum_subset (Finset.subset_univ C) (fun i _ hi => hg i hi)]
  exact (Finset.sum_coe_sort C g).symm

/-- The quadratic form of `N` at `extend C y` is that of the principal submatrix at `y`. -/
lemma quad_extend (N : Matrix Ω Ω ℂ) (C : Finset Ω) (y : C → ℂ) :
    star (extend C y) ⬝ᵥ (N *ᵥ extend C y)
      = star y ⬝ᵥ (N.submatrix ((↑) : C → Ω) (↑) *ᵥ y) := by
  have hext : ∀ c : C, extend C y c = y c := fun c => by simp [extend]
  simp only [dotProduct, mulVec, Pi.star_apply, submatrix_apply]
  rw [sum_eq_sum_coe C _ (fun i hi => by simp [extend, hi])]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hext, sum_eq_sum_coe C _ (fun j hj => by simp [extend, hj])]
  simp only [hext]

/-- A Hermitian matrix that is not positive semidefinite has a principal submatrix with negative
(real) determinant. -/
theorem exists_det_neg (N : Matrix Ω Ω ℂ) (hN : N.IsHermitian) (h : ¬ N.PosSemidef) :
    ∃ (C : Finset Ω) (r : ℝ), r < 0 ∧ (N.submatrix ((↑) : C → Ω) (↑)).det = r := by
  -- `C` supports a vector with negative quadratic form
  let Neg : Finset Ω → Prop := fun C =>
    ∃ x : Ω → ℂ, (∀ i, i ∉ C → x i = 0) ∧ (star x ⬝ᵥ (N *ᵥ x)).re < 0
  have hNeg : Neg Finset.univ := by
    by_contra hn
    apply h
    refine PosSemidef.of_dotProduct_mulVec_nonneg hN fun x => ?_
    rw [Complex.nonneg_iff]
    refine ⟨?_, ?_⟩
    · by_contra hx
      exact hn ⟨x, fun i hi => absurd (Finset.mem_univ i) hi, lt_of_not_ge hx⟩
    · exact (hN.im_star_dotProduct_mulVec_self x).symm
  obtain ⟨C, hC⟩ := exists_minimal_of_wellFoundedLT Neg ⟨_, hNeg⟩
  set M : Matrix C C ℂ := N.submatrix (Subtype.val : C → Ω) Subtype.val with hMdef
  have hM : M.IsHermitian := hN.submatrix (Subtype.val : C → Ω)
  -- a vector `x` on `Ω` vanishing off `C` is `extend C (x ∘ (↑))`
  have hext_of : ∀ x : Ω → ℂ, (∀ i, i ∉ C → x i = 0) →
      extend C (fun c : C => x (c : Ω)) = x := fun x hx => by
    funext i
    by_cases hi : i ∈ C
    · simp [extend, hi]
    · simp [extend, hi, hx i hi]
  -- `M` is not positive semidefinite, so it has a negative eigenvalue
  obtain ⟨i, hi⟩ : ∃ i, hM.eigenvalues i < 0 := by
    by_contra hall
    push Not at hall
    have hpsd : M.PosSemidef := hM.posSemidef_iff_eigenvalues_nonneg.mpr fun i => hall i
    obtain ⟨x, hx0, hxneg⟩ := hC.prop
    have hq := quad_extend N C (fun c : C => x (c : Ω))
    rw [hext_of x hx0] at hq
    have := hpsd.re_dotProduct_nonneg (fun c : C => x (c : Ω))
    simp only [RCLike.re_to_complex] at this
    rw [← hq] at this
    linarith
  -- the eigenvectors, orthonormal for `star u ⬝ᵥ v`
  set e : C → C → ℂ := fun k => ⇑(hM.eigenvectorBasis k) with he
  have horth : ∀ k l, star (e k) ⬝ᵥ e l = if k = l then 1 else 0 := by
    intro k l
    have := (orthonormal_iff_ite.mp hM.eigenvectorBasis.orthonormal) k l
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at this
    exact this
  have heig : ∀ k, M *ᵥ e k = ((hM.eigenvalues k : ℝ) : ℂ) • e k := by
    intro k
    rw [he]
    simp only
    rw [hM.mulVec_eigenvectorBasis k, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    rfl
  -- every other eigenvalue is positive
  have hpos : ∀ j, j ≠ i → 0 < hM.eigenvalues j := by
    intro j hji
    by_contra hj
    push Not at hj
    obtain ⟨c, hc⟩ : ∃ c, e j c ≠ 0 := by
      by_contra hz
      push Not at hz
      have h1 := horth j j
      simp only [↓reduceIte] at h1
      have : e j = 0 := funext hz
      rw [this] at h1
      simp at h1
    set β : ℂ := -(e i c / e j c) with hβ
    set z : C → ℂ := e i + β • e j with hz
    have hzc : z c = 0 := by
      simp only [hz, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hβ]
      field_simp
      ring
    have hq : star z ⬝ᵥ (M *ᵥ z)
        = (hM.eigenvalues i : ℂ) + star β * β * (hM.eigenvalues j : ℂ) := by
      rw [hz, mulVec_add, mulVec_smul, heig, heig, star_add, star_smul]
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, horth,
        ↓reduceIte, hji, Ne.symm hji, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
      ring
    have hqre : (star z ⬝ᵥ (M *ᵥ z)).re < 0 := by
      rw [hq]
      have hβn : star β * β = (Complex.normSq β : ℂ) := Complex.normSq_eq_conj_mul_self.symm
      have hb : (star β * β).re = Complex.normSq β := by rw [hβn, Complex.ofReal_re]
      have hbi : (star β * β).im = 0 := by rw [hβn, Complex.ofReal_im]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, hb, hbi, Complex.ofReal_im,
        mul_zero, sub_zero]
      nlinarith [Complex.normSq_nonneg β]
    -- `extend C z` supports a negative vector on `C.erase c`
    have hcC : (c : Ω) ∈ C := c.2
    have hNeg' : Neg (C.erase c) := by
      refine ⟨extend C z, fun k hk => ?_, ?_⟩
      · by_cases hkC : k ∈ C
        · have hkc : k = c := by
            by_contra hne
            exact hk (Finset.mem_erase.mpr ⟨hne, hkC⟩)
          subst hkc
          simp only [extend, hkC, ↓reduceDIte]
          exact hzc
        · simp [extend, hkC]
      · rw [quad_extend]; exact hqre
    have hle := hC.2 hNeg' (Finset.erase_subset _ _)
    exact (Finset.notMem_erase (c : Ω) C) (hle hcC)
  refine ⟨C, ∏ k, hM.eigenvalues k, ?_, ?_⟩
  · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have : 0 < ∏ k ∈ Finset.univ.erase i, hM.eigenvalues k :=
      Finset.prod_pos fun k hk => hpos k (Finset.ne_of_mem_erase hk)
    exact mul_neg_of_neg_of_pos hi this
  · rw [hM.det_eq_prod_eigenvalues]
    push_cast
    rfl

end OQP36
