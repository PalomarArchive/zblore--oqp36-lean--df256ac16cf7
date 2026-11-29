/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Order.Minimal
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Open Quantum Problem 36: composition of decoherence functionals

Open Quantum Problems (IQOQI Vienna), Problem 36,
https://oqp.iqoqi.oeaw.ac.at/composition-of-decoherence-functionals, from P. Boës and
M. Navascués, "Composing decoherence functionals", *Phys. Rev. A* 95, 022114 (2017),
arXiv:1609.09723.

A *joint measurement framework* has experiments `x = 1, …, m`, experiment `x` having outcomes
`A_x`; a *history* is a choice of outcome for every experiment, `Ω = A_1 × ⋯ × A_m`. A
*decoherence functional* is a matrix `D` on `ℂ^Ω` (with `|A⟩ = ∑_{a ∈ A} |a⟩` for an event
`A ⊆ Ω`) that is Hermitian, weakly positive (`⟨A|D|A⟩ ≥ 0` for every event `A`), normalised
(`⟨Ω|D|Ω⟩ = 1`) and strongly decoherent on the measurable partitions; for every experiment `x` the
partition of `Ω` by the outcome of `x` is measurable, so `⟨A_{x,a}|D|A_{x,a'}⟩ = 0` for `a ≠ a'`.
Independent systems compose by the tensor product, `D₁ ⊗ D₂`. Weak positivity is not preserved
by tensor products, while strong positivity (`D ≥ 0`) is.

**The problem:** find a joint measurement framework and a decoherence functional `D` with `D ≱ 0`
such that `D^{⊗n}` is weakly positive for every `n`. The problem page also states it as: find a
set of decoherence functionals, closed under tensor products, that contains an element that is
not strongly positive. Only the first form is stated in Lean. The set form follows informally:
a tensor-closed set contains `D ⊗ D`, `D ⊗ D ⊗ D`, …, which are `D^{⊗n}` up to relabelling the
histories, and they are decoherence functionals, so weakly positive.

**Answer: there is none** (`oqp_36`), also under the weaker decoherence axiom of Boës and
Navascués, where only the real part of each cross term vanishes (`oqp_36_weak`). It follows
from two published results:

* `posSemidef_or_nonneg_of_tensorPow`: F. Dowker and H. Wilkes, *AVS Quantum Science* 4, 012601
  (2022), arXiv:2011.06120, Lemma 12, the step behind their Corollary 3 and Theorem 4 (a
  tensor-closed set of systems lies within the strongly positive or the positive-entry ones):
  if every `D^{⊗n}` is weakly positive, `D` is strongly positive or all its entries are real and
  non-negative. Their setting has no decoherence axiom;
* Boës and Navascués, end of Section III: a decoherence functional with real, non-negative
  entries is diagonal, because it decoheres on the partition by each experiment's outcome; so it is
  strongly positive.

`posSemidef_of_tensorPow` and `posSemidef_of_tensorPow_weak` combine them. A decoherence
functional can compose with finitely many copies of itself without being strongly positive
(Boës and Navascués, Lemma 2), so "all `n`" matters. The decoherence axiom is essential:
without it, the matrix `½[[0,1],[1,0]]` has real non-negative entries, so every tensor power is
weakly positive, and it is not strongly positive.

Histories are `History m d = (x : Fin m) → Fin (d x)`; `eventValue D A = ⟨A|D|A⟩`;
`tensorPow D n` is `D^{⊗n}` on `Fin n → Ω`; `PosSemidef` is Mathlib's, with the order on `ℂ`
(`ComplexOrder`). The definitions are those of `OQP36/Defs.lean`, verbatim.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace OQP36

/-- The histories of a joint measurement framework with experiments `x : Fin m`, experiment `x`
having outcomes `Fin (d x)`: a history assigns an outcome to every experiment. -/
abbrev History (m : ℕ) (d : Fin m → ℕ) : Type := (x : Fin m) → Fin (d x)

/-- `⟨A|D|A⟩` for the event `A`, with `|A⟩ = ∑_{a ∈ A} |a⟩`: the sum of the entries of `D` over
`A × A`. -/
def eventValue {Ω : Type*} (D : Matrix Ω Ω ℂ) (A : Finset Ω) : ℂ :=
  ∑ a ∈ A, ∑ b ∈ A, D a b

/-- Weak positivity: `⟨A|D|A⟩ ≥ 0` for every finite event `A` (so for every event, when there are
finitely many histories, as in all the theorems here). -/
def WeaklyPositive {Ω : Type*} (D : Matrix Ω Ω ℂ) : Prop :=
  ∀ A : Finset Ω, 0 ≤ eventValue D A

/-- The tensor power `D^{⊗n}`: the `n`-fold Kronecker power of `D`, on the histories `Fin n → Ω`
of `n` independent copies, `D^{⊗n}(u, v) = ∏ᵢ D(uᵢ, vᵢ)`. This is the product rule of
composition: for a decoherence functional `D` it is the candidate decoherence functional of the
`n` copies. It need not be one, because it need not be weakly positive; when that holds for every
`n` is what the problem asks. -/
def tensorPow {Ω : Type*} (D : Matrix Ω Ω ℂ) (n : ℕ) : Matrix (Fin n → Ω) (Fin n → Ω) ℂ :=
  fun u v => ∏ i, D (u i) (v i)

/-- A decoherence functional on a joint measurement framework, with the axioms of Open Quantum
Problem 36: Hermiticity, weak positivity, normalisation, and strong decoherence on the partition
of the histories by the outcome of each experiment `x` (for `a ≠ a'`,
`⟨A_{x,a}|D|A_{x,a'}⟩ = 0`, where `A_{x,a}` is the event that experiment `x` gives `a`). -/
structure IsDecoherenceFunctional {m : ℕ} {d : Fin m → ℕ}
    (D : Matrix (History m d) (History m d) ℂ) : Prop where
  isHermitian : D.IsHermitian
  weaklyPositive : WeaklyPositive D
  normalised : eventValue D Finset.univ = 1
  decoheres : ∀ (x : Fin m) (a a' : Fin (d x)), a ≠ a' →
    ∑ ω ∈ Finset.univ.filter (fun ω : History m d => ω x = a),
      ∑ ω' ∈ Finset.univ.filter (fun ω' : History m d => ω' x = a'), D ω ω' = 0

/-- A decoherence functional with *weak* decoherence, the decoherence axiom of Boës and Navascués
(Section II, axiom 5): as `IsDecoherenceFunctional`, but only the real part of each cross term
`⟨A_{x,a}|D|A_{x,a'}⟩`, `a ≠ a'`, has to vanish. Every decoherence functional is one. -/
structure IsWeakDecoherenceFunctional {m : ℕ} {d : Fin m → ℕ}
    (D : Matrix (History m d) (History m d) ℂ) : Prop where
  isHermitian : D.IsHermitian
  weaklyPositive : WeaklyPositive D
  normalised : eventValue D Finset.univ = 1
  decoheres_re : ∀ (x : Fin m) (a a' : Fin (d x)), a ≠ a' →
    (∑ ω ∈ Finset.univ.filter (fun ω : History m d => ω x = a),
      ∑ ω' ∈ Finset.univ.filter (fun ω' : History m d => ω' x = a'), D ω ω').re = 0

universe u

/-- **Self-composition** (Dowker and Wilkes, Lemma 12). If `D` is Hermitian and every tensor power
`D^{⊗n}` is weakly positive, then `D` is strongly positive or all its entries are real and
non-negative. -/
theorem posSemidef_or_nonneg_of_tensorPow {Ω : Type u} [Fintype Ω] [DecidableEq Ω]
    (D : Matrix Ω Ω ℂ) (hD : D.IsHermitian) (hW : ∀ n, WeaklyPositive (tensorPow D n)) :
    D.PosSemidef ∨ ∀ a b, (D a b).im = 0 ∧ 0 ≤ (D a b).re := by
  sorry

variable {m : ℕ} {d : Fin m → ℕ}

/-- **A decoherence functional all of whose tensor powers are weakly positive is strongly
positive.** These are the decoherence functionals that compose, by the product rule, with any
number of copies of themselves. -/
theorem posSemidef_of_tensorPow {D : Matrix (History m d) (History m d) ℂ}
    (hD : IsDecoherenceFunctional D) (hW : ∀ n, WeaklyPositive (tensorPow D n)) :
    D.PosSemidef := by
  sorry

/-- **A decoherence functional with weak decoherence, all of whose tensor powers are weakly
positive, is strongly positive.** -/
theorem posSemidef_of_tensorPow_weak {D : Matrix (History m d) (History m d) ℂ}
    (hD : IsWeakDecoherenceFunctional D) (hW : ∀ n, WeaklyPositive (tensorPow D n)) :
    D.PosSemidef := by
  sorry

/-- **Open Quantum Problem 36** (negative answer). There is no joint measurement framework and
decoherence functional `D` on it such that `D` is not strongly positive (`D ≱ 0`) while
`D^{⊗n}` satisfies weak positivity for every `n`. -/
theorem oqp_36 : ¬ ∃ (m : ℕ) (d : Fin m → ℕ) (D : Matrix (History m d) (History m d) ℂ),
    IsDecoherenceFunctional D ∧ ¬ D.PosSemidef ∧ ∀ n, WeaklyPositive (tensorPow D n) := by
  sorry

/-- **Open Quantum Problem 36 under weak decoherence** (negative answer). The same holds when only
the real part of each cross term `⟨A_{x,a}|D|A_{x,a'}⟩` has to vanish, Boës and Navascués' own
decoherence axiom. -/
theorem oqp_36_weak : ¬ ∃ (m : ℕ) (d : Fin m → ℕ) (D : Matrix (History m d) (History m d) ℂ),
    IsWeakDecoherenceFunctional D ∧ ¬ D.PosSemidef ∧ ∀ n, WeaklyPositive (tensorPow D n) := by
  sorry

end OQP36
