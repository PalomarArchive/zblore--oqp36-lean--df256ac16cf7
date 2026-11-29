/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import OQP36.Minor
public import OQP36.Perm
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Self-composition (Dowker and Wilkes, Lemma 12)

`selfComposition`: if `D` is Hermitian and every tensor power `D^{⊗n}` is weakly positive, then
`D` is positive semidefinite or every entry of `D` is real and non-negative.

F. Dowker and H. Wilkes, *AVS Quantum Science* 4, 012601 (2022), arXiv:2011.06120, Lemma 12
(also H. Wilkes, PhD thesis, Imperial College London (2019), Theorem 4), here in a streamlined
matrix form: the paper's two disjoint events are two single histories, and its case split (cases
(a) and (b), with subcases) becomes one split on the sign of `s` below.
Suppose neither holds. Then:

* the diagonal entries are real and `≥ 0` (weak positivity of `D` on single histories), so some
  off-diagonal entry `D(a, b)` is not real and non-negative, and `Re(D(a, b)^p) < 0` for some
  `p ≥ 1` (`exists_pow_re_neg`);
* some principal submatrix `N = D|_C` has `det N < 0` (`exists_det_neg`), so with
  `s = σ(E,E)` and `t = σ(E,O)` over even and odd permutations of `C`, either `s < 0` or
  `0 ≤ s < t` (`pairSum_data`);
* if `s < 0`, the event `{(π c)_c : π even}` in `|C|` copies has value `s < 0`;
* otherwise the event `{a}^p × E^q ∪ {b}^p × O^q` in `p + q|C|` copies has value
  `(D(a,a)^p + D(b,b)^p) s^q + 2 Re(D(a,b)^p) t^q`, which is negative for large `q`, since
  `(s/t)^q → 0`.

Either way some tensor power is not weakly positive.
-/

@[expose] public section

open Matrix Equiv Filter Topology
open scoped ComplexOrder

namespace OQP36

/-! ### Weak positivity, in real-part form, and its transport -/

/-- `⟨A|K|A⟩` has non-negative real part for every finite event `A`. -/
def WeaklyPositiveRe {X : Type*} (K : Matrix X X ℂ) : Prop :=
  ∀ A : Finset X, 0 ≤ (eventValue K A).re

lemma WeaklyPositive.re {X : Type*} {K : Matrix X X ℂ} (h : WeaklyPositive K) :
    WeaklyPositiveRe K := fun A => (Complex.nonneg_iff.mp (h A)).1

/-- Weak positivity transfers along a bijection of histories that carries one kernel to the
other. -/
lemma WeaklyPositiveRe.of_equiv {X Y : Type*} (e : X ≃ Y) {K : Matrix Y Y ℂ}
    {L : Matrix X X ℂ} (h : ∀ x x', L x x' = K (e x) (e x')) (hK : WeaklyPositiveRe K) :
    WeaklyPositiveRe L := by
  intro A
  have : eventValue L A = eventValue K (A.map e.toEmbedding) := by
    simp [eventValue, Finset.sum_map, h]
  rw [this]
  exact hK _

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

omit [Fintype Ω] [DecidableEq Ω] in
/-- If every `D^{⊗n}` is weakly positive, so is the tensor power of `D` over any finite index
type. -/
lemma weaklyPositiveRe_pi {D : Matrix Ω Ω ℂ} (hW : ∀ n, WeaklyPositiveRe (tensorPow D n))
    (ι : Type*) [Fintype ι] [DecidableEq ι] :
    WeaklyPositiveRe (fun u v : ι → Ω => ∏ i, D (u i) (v i)) := by
  let e := Fintype.equivFin ι
  refine WeaklyPositiveRe.of_equiv (e.arrowCongr (Equiv.refl Ω)) (fun u v => ?_)
    (hW (Fintype.card ι))
  simp only [tensorPow, Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id]
  exact (Equiv.prod_comp e.symm (fun i => D (u i) (v i))).symm

/-! ### A complex number that is not real and non-negative has a power with negative real part -/

/-- If `z` is not real and non-negative then `Re(z^p) < 0` for some `p ≥ 1` (Dowker–Wilkes,
Lemma 11). With `θ = arg z ∈ (−π, π] \ {0}`, take `p = 1` if `|θ| > π/2`, and otherwise the
first `p` with `p|θ| > π/2`; then `π/2 < p|θ| ≤ π/2 + |θ| ≤ π`. -/
theorem exists_pow_re_neg (z : ℂ) (h : ¬ (z.im = 0 ∧ 0 ≤ z.re)) :
    ∃ p : ℕ, 1 ≤ p ∧ (z ^ p).re < 0 := by
  have hz : z ≠ 0 := by
    rintro rfl
    exact h ⟨by simp, by simp⟩
  set θ := Complex.arg z with hθ
  have hθ0 : θ ≠ 0 := by
    intro h0
    exact h ⟨(Complex.arg_eq_zero_iff.mp h0).2, (Complex.arg_eq_zero_iff.mp h0).1⟩
  have hre : ∀ p : ℕ, (z ^ p).re = ‖z‖ ^ p * Real.cos (p * |θ|) := by
    intro p
    have hzexp : z = (‖z‖ : ℂ) * Complex.exp (θ * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I z).symm
    rw [hzexp, mul_pow, ← Complex.exp_nat_mul, ← Complex.ofReal_pow,
      show (p : ℂ) * (θ * Complex.I) = ((p * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Complex.norm_mul,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_norm]
    congr 1
    rw [← Real.cos_abs, abs_mul, Nat.abs_cast]
  have hφpos : 0 < |θ| := abs_pos.mpr hθ0
  have hφle : |θ| ≤ Real.pi := abs_le.mpr ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩
  have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
  by_cases hbig : Real.pi / 2 < |θ|
  · refine ⟨1, le_rfl, ?_⟩
    rw [hre]
    have : Real.cos (((1 : ℕ) : ℝ) * |θ|) < 0 := by
      rw [Nat.cast_one, one_mul]
      exact Real.cos_neg_of_pi_div_two_lt_of_lt hbig (by linarith [Real.pi_pos])
    exact mul_neg_of_pos_of_neg (pow_pos hnorm 1) this
  · push Not at hbig
    set k := ⌊(Real.pi / 2) / |θ|⌋₊ with hk
    refine ⟨k + 1, by omega, ?_⟩
    rw [hre]
    have hlt : (Real.pi / 2) / |θ| < (k + 1 : ℕ) := by
      rw [hk]; push_cast; exact Nat.lt_floor_add_one _
    have hle : (k : ℝ) ≤ (Real.pi / 2) / |θ| := Nat.floor_le (by positivity)
    have h1 : Real.pi / 2 < ((k + 1 : ℕ) : ℝ) * |θ| := by
      rwa [div_lt_iff₀ hφpos] at hlt
    have h2 : ((k + 1 : ℕ) : ℝ) * |θ| < Real.pi + Real.pi / 2 := by
      have : (k : ℝ) * |θ| ≤ Real.pi / 2 := by rwa [le_div_iff₀ hφpos] at hle
      push_cast
      nlinarith [Real.pi_pos]
    exact mul_neg_of_pos_of_neg (pow_pos hnorm _) (Real.cos_neg_of_pi_div_two_lt_of_lt h1 h2)

/-! ### The permutation data -/

/-- For Hermitian `N` with `det N < 0`: `s = σ(E,E)` is real, and either `s < 0`, or `s < t`
with `t = σ(E,O)` real and `σ(O,O) = s`, `σ(O,E) = t`. -/
theorem pairSum_data {C : Type*} [Fintype C] [DecidableEq C] {N : Matrix C C ℂ}
    (hN : N.IsHermitian) {r : ℝ} (hr : r < 0) (hdet : N.det = r) :
    ∃ s : ℝ, pairSum N evens evens = s ∧ (s < 0 ∨ ∃ t : ℝ, s < t ∧
      pairSum N odds odds = s ∧ pairSum N evens odds = t ∧ pairSum N odds evens = t) := by
  have hsplit := pairSum_split N
  rw [hdet] at hsplit
  have hfact : (0 : ℝ) < (Fintype.card C).factorial := by exact_mod_cast Nat.factorial_pos _
  by_cases hcard : Fintype.card C ≤ 1
  · have h0 := odds_eq_empty (C := C) hcard
    simp only [h0, pairSum, Finset.sum_empty, Finset.sum_const_zero, sub_zero, add_zero] at hsplit
    refine ⟨(Fintype.card C).factorial * r, ?_, Or.inl ?_⟩
    · simp only [pairSum] at hsplit ⊢
      rw [hsplit]; push_cast; ring
    · exact mul_neg_of_pos_of_neg hfact hr
  · push Not at hcard
    obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card hcard
    rw [pairSum_odd_odd N hab, pairSum_odd_even N hab] at hsplit
    -- both sums are real
    have hreal : ∀ X : Finset (Perm C), pairSum N X X = ((pairSum N X X).re : ℂ) := by
      intro X
      have h := star_pairSum hN X X
      exact (Complex.conj_eq_iff_re.mp h).symm
    have hrealEO : pairSum N evens odds = ((pairSum N evens odds).re : ℂ) := by
      have h := star_pairSum hN evens odds
      rw [pairSum_odd_even N hab] at h
      exact (Complex.conj_eq_iff_re.mp h).symm
    set s := (pairSum N evens evens).re
    set t := (pairSum N evens odds).re
    refine ⟨s, hreal evens, Or.inr ⟨t, ?_, ?_, hrealEO, ?_⟩⟩
    · have hre := congrArg Complex.re hsplit
      rw [hreal evens, hrealEO] at hre
      simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
        Complex.natCast_re, Complex.natCast_im, Complex.ofReal_im, zero_mul, sub_zero] at hre
      nlinarith
    · rw [pairSum_odd_odd N hab]; exact hreal evens
    · rw [pairSum_odd_even N hab]; exact hrealEO

/-! ### Events in tensor powers -/

/-- `π ↦ (π c)_{c ∈ C}`, a permutation of `C` as a history of `|C|` copies. -/
def permHistory (C : Finset Ω) : Perm C ↪ (C → Ω) :=
  ⟨fun π c => (π c : Ω), fun π π' h => by
    ext c
    have := congrFun h c
    exact congrArg Subtype.val (Subtype.ext this) ▸ rfl⟩

/-- The tensor power of `D` over the index set `C`. -/
def tensorOn (D : Matrix Ω Ω ℂ) (C : Finset Ω) : Matrix (C → Ω) (C → Ω) ℂ :=
  fun u v => ∏ c, D (u c) (v c)

omit [Fintype Ω] [DecidableEq Ω] in
lemma sum_permHistory (D : Matrix Ω Ω ℂ) (C : Finset Ω) (X Y : Finset (Perm C)) :
    ∑ u ∈ X.map (permHistory C), ∑ v ∈ Y.map (permHistory C), tensorOn D C u v
      = pairSum (D.submatrix (Subtype.val : C → Ω) Subtype.val) X Y := by
  simp only [Finset.sum_map, pairSum, pairProd, tensorOn, submatrix_apply]
  rfl

/-- Sums over `q`-fold products of events factor. -/
lemma sum_piFinset_pow {Y : Type*} [DecidableEq Y] (K : Matrix Y Y ℂ) (T T' : Finset Y) (q : ℕ) :
    ∑ U ∈ Fintype.piFinset (fun _ : Fin q => T), ∑ V ∈ Fintype.piFinset (fun _ : Fin q => T'),
      ∏ j, K (U j) (V j) = (∑ u ∈ T, ∑ v ∈ T', K u v) ^ q := by
  rw [← Fin.prod_const, Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [Finset.prod_univ_sum]

/-- Sums over product events of a product kernel factor. -/
lemma sum_product_mul {Y Z : Type*} (K : Matrix Y Y ℂ) (L : Matrix Z Z ℂ) (A B : Finset Y)
    (A' B' : Finset Z) :
    ∑ x ∈ A ×ˢ A', ∑ y ∈ B ×ˢ B', K x.1 y.1 * L x.2 y.2
      = (∑ x ∈ A, ∑ y ∈ B, K x y) * ∑ x ∈ A', ∑ y ∈ B', L x y := by
  simp only [Finset.sum_product]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ => ?_
  rw [Finset.sum_mul_sum]

/-! ### Dowker–Wilkes, Lemma 12 -/

/-- **Self-composition** (Dowker–Wilkes, Lemma 12, matrix form). If `D` is Hermitian and every
tensor power `D^{⊗n}` is weakly positive, then `D` is positive semidefinite or every entry of `D`
is real and non-negative. -/
theorem selfComposition (D : Matrix Ω Ω ℂ) (hD : D.IsHermitian)
    (hW : ∀ n, WeaklyPositiveRe (tensorPow D n)) :
    D.PosSemidef ∨ ∀ a b, (D a b).im = 0 ∧ 0 ≤ (D a b).re := by
  by_contra hcon
  have hnp : ¬ D.PosSemidef := fun h => hcon (Or.inl h)
  obtain ⟨a, b, hab⟩ : ∃ a b, ¬ ((D a b).im = 0 ∧ 0 ≤ (D a b).re) := by
    by_contra h'
    exact hcon (Or.inr fun a b => by_contra fun hq => h' ⟨a, b, hq⟩)
  -- the diagonal is real and non-negative
  have hdiag : ∀ x, (D x x).im = 0 ∧ 0 ≤ (D x x).re := by
    intro x
    refine ⟨?_, ?_⟩
    · have := hD.apply x x
      exact Complex.conj_eq_iff_im.mp this
    · have := hW 1 {fun _ => x}
      simpa [eventValue, tensorPow] using this
  have hne : a ≠ b := by
    rintro rfl
    exact hab (hdiag a)
  -- a principal submatrix with negative determinant, and its permutation sums
  obtain ⟨C, r, hr, hdet⟩ := exists_det_neg D hD hnp
  set N := D.submatrix (Subtype.val : C → Ω) Subtype.val with hNdef
  have hN : N.IsHermitian := hD.submatrix (Subtype.val : C → Ω)
  obtain ⟨s, hs, hst⟩ := pairSum_data hN hr hdet
  have hWC : WeaklyPositiveRe (tensorOn D C) := weaklyPositiveRe_pi hW C
  set E := evens.map (permHistory C)
  set O := odds.map (permHistory C)
  rcases hst with hneg | ⟨t, hlt, hoo, heo, hoe⟩
  · -- the even permutations alone
    have hv := hWC E
    have : eventValue (tensorOn D C) E = s := by
      rw [eventValue, sum_permHistory, ← hs]
    rw [this, Complex.ofReal_re] at hv
    linarith
  · -- `{a}^p × E^q ∪ {b}^p × O^q`
    have hs0 : 0 ≤ s := by
      by_contra h
      push Not at h
      have hv := hWC E
      have : eventValue (tensorOn D C) E = s := by
        rw [eventValue, sum_permHistory, ← hs]
      rw [this, Complex.ofReal_re] at hv
      linarith
    have ht0 : 0 < t := lt_of_le_of_lt hs0 hlt
    obtain ⟨p, hp1, hpneg⟩ := exists_pow_re_neg (D a b) hab
    set c0 := ((D a b) ^ p).re with hc0
    set x := ((D a a) ^ p).re + ((D b b) ^ p).re with hx
    have hx0 : 0 ≤ x := by
      have hreal : ∀ y, (D y y) ^ p = (((D y y).re ^ p : ℝ) : ℂ) := fun y => by
        rw [Complex.ofReal_pow]
        congr 1
        exact Complex.ext (by simp) (by simp [(hdiag y).1])
      rw [hx, hreal a, hreal b, Complex.ofReal_re, Complex.ofReal_re]
      exact add_nonneg (pow_nonneg (hdiag a).2 _) (pow_nonneg (hdiag b).2 _)
    -- choose `q` with `x s^q + 2 c0 t^q < 0`
    obtain ⟨q, hq⟩ : ∃ q : ℕ, x * s ^ q + 2 * c0 * t ^ q < 0 := by
      have hlim : Tendsto (fun q : ℕ => x * (s / t) ^ q) atTop (𝓝 (x * 0)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hs0 ht0.le)
          ((div_lt_one ht0).mpr hlt)).const_mul x
      rw [mul_zero] at hlim
      obtain ⟨q, hq⟩ := (hlim.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < -2 * c0))).exists
      refine ⟨q, ?_⟩
      have htq : 0 < t ^ q := pow_pos ht0 q
      have : x * s ^ q = x * (s / t) ^ q * t ^ q := by
        rw [div_pow, mul_assoc, div_mul_cancel₀ _ htq.ne']
      rw [this]
      nlinarith
    -- the event, in `Fin p ⊕ (Fin q × C)` copies
    let L : Matrix ((Fin p → Ω) × (Fin q → C → Ω)) ((Fin p → Ω) × (Fin q → C → Ω)) ℂ :=
      fun u v => (∏ i, D (u.1 i) (v.1 i)) * ∏ j, tensorOn D C (u.2 j) (v.2 j)
    have hWL : WeaklyPositiveRe L := by
      refine WeaklyPositiveRe.of_equiv
        (((Equiv.refl _).prodCongr (Equiv.curry _ _ _).symm).trans
          (Equiv.sumArrowEquivProdArrow _ _ _).symm) (fun u v => ?_)
        (weaklyPositiveRe_pi hW (Fin p ⊕ (Fin q × C)))
      simp only [L, tensorOn, Fintype.prod_sum_type, Fintype.prod_prod_type, Equiv.trans_apply,
        Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id,
        Equiv.sumArrowEquivProdArrow_symm_apply_inl,
        Equiv.sumArrowEquivProdArrow_symm_apply_inr, Equiv.curry_symm_apply,
        Function.uncurry_apply_pair]
    set ca : Fin p → Ω := fun _ => a
    set cb : Fin p → Ω := fun _ => b
    have hcacb : ca ≠ cb := by
      intro h
      exact hne (congrFun h ⟨0, hp1⟩)
    set SA := ({ca} : Finset (Fin p → Ω)) ×ˢ Fintype.piFinset (fun _ : Fin q => E)
    set SB := ({cb} : Finset (Fin p → Ω)) ×ˢ Fintype.piFinset (fun _ : Fin q => O)
    have hdisj : Disjoint SA SB := by
      rw [Finset.disjoint_left]
      rintro ⟨u1, u2⟩ hA hB
      simp only [SA, SB, Finset.mem_product, Finset.mem_singleton] at hA hB
      exact hcacb (hA.1.symm.trans hB.1)
    have hblock : ∀ (y z : Ω) (X Y : Finset (Perm C)),
        ∑ u ∈ ({fun _ => y} : Finset (Fin p → Ω)) ×ˢ
            Fintype.piFinset (fun _ : Fin q => X.map (permHistory C)),
          ∑ v ∈ ({fun _ => z} : Finset (Fin p → Ω)) ×ˢ
              Fintype.piFinset (fun _ : Fin q => Y.map (permHistory C)),
            L u v = D y z ^ p * pairSum N X Y ^ q := by
      intro y z X Y
      rw [sum_product_mul (fun u v : Fin p → Ω => ∏ i, D (u i) (v i))
        (fun U V : Fin q → C → Ω => ∏ j, tensorOn D C (U j) (V j)),
        sum_piFinset_pow, sum_permHistory, ← hNdef]
      simp
    have hval : eventValue L (SA ∪ SB)
        = D a a ^ p * s ^ q + D a b ^ p * t ^ q + D b a ^ p * t ^ q + D b b ^ p * s ^ q := by
      simp only [eventValue]
      rw [Finset.sum_union hdisj, Finset.sum_congr rfl fun _ _ => Finset.sum_union hdisj,
        Finset.sum_congr rfl fun _ _ => Finset.sum_union hdisj, Finset.sum_add_distrib,
        Finset.sum_add_distrib]
      rw [hblock a a, hblock a b, hblock b a, hblock b b, hs, heo, hoe, hoo]
      ring
    have hv := hWL (SA ∪ SB)
    rw [hval] at hv
    have hba : D b a = star (D a b) := (hD.apply b a).symm
    rw [hba, ← star_pow] at hv
    simp only [Complex.add_re, Complex.mul_re, ← Complex.ofReal_pow, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.star_def, Complex.conj_re] at hv
    linarith

end OQP36
