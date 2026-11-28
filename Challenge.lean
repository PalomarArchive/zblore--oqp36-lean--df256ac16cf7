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
such that `D^{⊗n}` is weakly positive for every `n` (equivalently, a set of decoherence
functionals closed under tensor products that contains an element that is not strongly
positive).

**Answer: there is none** (`oqp_36`). It follows from two published results:

* `posSemidef_or_nonneg_of_tensorPow`: F. Dowker and H. Wilkes, *AVS Quantum Science* 4, 012601
  (2022), arXiv:2011.06120, Lemma 12: if every `D^{⊗n}` is weakly positive, `D` is strongly
  positive or all its entries are real and non-negative;
* Boës and Navascués, end of Section III: a decoherence functional with real, non-negative
  entries is diagonal, because it decoheres on the partition by each experiment's outcome; so it is
  strongly positive.

`posSemidef_of_tensorPow` combines them. The decoherence axiom is essential: without it, the
matrix `½[[0,1],[1,0]]` has real non-negative entries, so every tensor power is weakly positive,
and it is not strongly positive.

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

/-- Weak positivity: `⟨A|D|A⟩ ≥ 0` for every event `A`. -/
def WeaklyPositive {Ω : Type*} (D : Matrix Ω Ω ℂ) : Prop :=
  ∀ A : Finset Ω, 0 ≤ eventValue D A

/-- The decoherence functional of `n` independent copies of a system, `D^{⊗n}`, on the histories
`Fin n → Ω` of the composite: `D^{⊗n}(u, v) = ∏ᵢ D(uᵢ, vᵢ)`. -/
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

universe u

/-- **Self-composition** (Dowker and Wilkes, Lemma 12). If `D` is Hermitian and every tensor power
`D^{⊗n}` is weakly positive, then `D` is strongly positive or all its entries are real and
non-negative. -/
theorem posSemidef_or_nonneg_of_tensorPow {Ω : Type u} [Fintype Ω] [DecidableEq Ω]
    (D : Matrix Ω Ω ℂ) (hD : D.IsHermitian) (hW : ∀ n, WeaklyPositive (tensorPow D n)) :
    D.PosSemidef ∨ ∀ a b, (D a b).im = 0 ∧ 0 ≤ (D a b).re := by
  sorry

variable {m : ℕ} {d : Fin m → ℕ}

/-- **A decoherence functional that composes with any number of copies of itself is strongly
positive.** -/
theorem posSemidef_of_tensorPow {D : Matrix (History m d) (History m d) ℂ}
    (hD : IsDecoherenceFunctional D) (hW : ∀ n, WeaklyPositive (tensorPow D n)) :
    D.PosSemidef := by
  sorry

/-- **Open Quantum Problem 36** (negative answer). There is no joint measurement framework and
decoherence functional `D` on it such that `D` is not strongly positive (`D ≱ 0`) while
`D^{⊗n}` satisfies weak positivity for every `n`. -/
theorem oqp_36 : ¬ ∃ (m : ℕ) (d : Fin m → ℕ) (D : Matrix (History m d) (History m d) ℂ),
    IsDecoherenceFunctional D ∧ ¬ D.PosSemidef ∧ ∀ n, WeaklyPositive (tensorPow D n) := by
  sorry

end OQP36
