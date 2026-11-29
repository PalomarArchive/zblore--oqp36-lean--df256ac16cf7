/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import OQP36.SelfComposition

/-!
# Open Quantum Problem 36

* `eq_zero_of_ne`: a decoherence functional whose entries are all real and non-negative is
  diagonal, because it decoheres on the partition by each experiment's outcome (Boës and
  Navascués, *Phys. Rev. A* 95, 022114 (2017), end of Section III). Only the real part of the
  decoherence condition is used, so this holds under weak decoherence.
* `posSemidef_of_tensorPow_weak`: a decoherence functional with weak decoherence, all of whose
  tensor powers are weakly positive, is strongly positive. By `selfComposition` (Dowker and
  Wilkes, Lemma 12) it is strongly positive or has real, non-negative entries; in the second
  case it is diagonal with non-negative diagonal, so strongly positive too.
  `posSemidef_of_tensorPow` is the case of strong decoherence.
* `oqp_36` and `oqp_36_weak`: so there is no decoherence functional, under strong or weak
  decoherence, that is not strongly positive and yet has every tensor power weakly positive.
  Open Quantum Problem 36 has a negative answer.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace OQP36

universe u

/-- **Self-composition** (Dowker and Wilkes, Lemma 12). If `D` is Hermitian and every tensor power
`D^{⊗n}` is weakly positive, then `D` is strongly positive or all its entries are real and
non-negative. -/
theorem posSemidef_or_nonneg_of_tensorPow {Ω : Type u} [Fintype Ω] [DecidableEq Ω]
    (D : Matrix Ω Ω ℂ) (hD : D.IsHermitian) (hW : ∀ n, WeaklyPositive (tensorPow D n)) :
    D.PosSemidef ∨ ∀ a b, (D a b).im = 0 ∧ 0 ≤ (D a b).re :=
  selfComposition D hD fun n => (hW n).re

variable {m : ℕ} {d : Fin m → ℕ}

/-- Strong decoherence implies weak decoherence. -/
theorem IsDecoherenceFunctional.toWeak {D : Matrix (History m d) (History m d) ℂ}
    (hD : IsDecoherenceFunctional D) : IsWeakDecoherenceFunctional D where
  isHermitian := hD.isHermitian
  weaklyPositive := hD.weaklyPositive
  normalised := hD.normalised
  decoheres_re x a a' h := by rw [hD.decoheres x a a' h, Complex.zero_re]

/-- **Boës–Navascués.** A decoherence functional with real, non-negative entries is diagonal:
if `u ≠ v` differ at experiment `x`, then `D(u, v)` is one of the non-negative terms of
`Re ⟨A_{x, u x}|D|A_{x, v x}⟩ = 0`. Weak decoherence suffices. -/
theorem eq_zero_of_ne {D : Matrix (History m d) (History m d) ℂ}
    (hD : IsWeakDecoherenceFunctional D)
    (hpos : ∀ u v, (D u v).im = 0 ∧ 0 ≤ (D u v).re) {u v : History m d} (huv : u ≠ v) :
    D u v = 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp huv
  have hsum := hD.decoheres_re x (u x) (v x) hx
  simp only [Complex.re_sum] at hsum
  have hu : u ∈ Finset.univ.filter (fun ω : History m d => ω x = u x) := by simp
  have hv : v ∈ Finset.univ.filter (fun ω : History m d => ω x = v x) := by simp
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun ω _ =>
    Finset.sum_nonneg fun ω' _ => (hpos ω ω').2).mp hsum u hu
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun ω' _ => (hpos u ω').2).mp h1 v hv
  exact Complex.ext (by simpa using h2) (by simpa using (hpos u v).1)

/-- **A decoherence functional with weak decoherence, all of whose tensor powers are weakly
positive, is strongly positive.** -/
theorem posSemidef_of_tensorPow_weak {D : Matrix (History m d) (History m d) ℂ}
    (hD : IsWeakDecoherenceFunctional D) (hW : ∀ n, WeaklyPositive (tensorPow D n)) :
    D.PosSemidef := by
  rcases selfComposition D hD.isHermitian (fun n => (hW n).re) with h | hpos
  · exact h
  · have hdiag : D = diagonal (fun u => D u u) := by
      ext u v
      by_cases huv : u = v
      · subst huv; simp
      · rw [eq_zero_of_ne hD hpos huv, diagonal_apply_ne _ huv]
    rw [hdiag, posSemidef_diagonal_iff]
    intro u
    rw [Complex.nonneg_iff]
    exact ⟨(hpos u u).2, (hpos u u).1.symm⟩

/-- **A decoherence functional all of whose tensor powers are weakly positive is strongly
positive.** These are the decoherence functionals that compose, by the product rule, with any
number of copies of themselves. -/
theorem posSemidef_of_tensorPow {D : Matrix (History m d) (History m d) ℂ}
    (hD : IsDecoherenceFunctional D) (hW : ∀ n, WeaklyPositive (tensorPow D n)) :
    D.PosSemidef :=
  posSemidef_of_tensorPow_weak hD.toWeak hW

/-- **Open Quantum Problem 36** (negative answer). There is no joint measurement framework and
decoherence functional `D` on it such that `D` is not strongly positive (`D ≱ 0`) while
`D^{⊗n}` satisfies weak positivity for every `n`. -/
theorem oqp_36 : ¬ ∃ (m : ℕ) (d : Fin m → ℕ) (D : Matrix (History m d) (History m d) ℂ),
    IsDecoherenceFunctional D ∧ ¬ D.PosSemidef ∧ ∀ n, WeaklyPositive (tensorPow D n) := by
  rintro ⟨m, d, D, hD, hnp, hW⟩
  exact hnp (posSemidef_of_tensorPow hD hW)

/-- **Open Quantum Problem 36 under weak decoherence** (negative answer). The same holds when only
the real part of each cross term `⟨A_{x,a}|D|A_{x,a'}⟩` has to vanish, Boës and Navascués' own
decoherence axiom. -/
theorem oqp_36_weak : ¬ ∃ (m : ℕ) (d : Fin m → ℕ) (D : Matrix (History m d) (History m d) ℂ),
    IsWeakDecoherenceFunctional D ∧ ¬ D.PosSemidef ∧ ∀ n, WeaklyPositive (tensorPow D n) := by
  rintro ⟨m, d, D, hD, hnp, hW⟩
  exact hnp (posSemidef_of_tensorPow_weak hD hW)

end OQP36
