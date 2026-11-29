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
# Definitions

Decoherence functionals on a finite joint measurement framework, as in `Challenge.lean`. The
imports are those of `Challenge.lean`, so that the statements elaborate with the same instances.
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

end OQP36
