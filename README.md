# Open Quantum Problem 36, answered in Lean

**Open Quantum Problem 36, "Composition of decoherence functionals"** ([IQOQI Vienna, Open Quantum Problems](https://oqp.iqoqi.oeaw.ac.at/composition-of-decoherence-functionals); from P. Boës and M. Navascués, "Composing decoherence functionals", *Phys. Rev. A* 95, 022114 (2017), arXiv:1609.09723) asks for a decoherence functional `D` that is not strongly positive (`D ≱ 0`) but whose tensor powers `D^{⊗n}` are all weakly positive. Equivalently: a set of decoherence functionals, closed under tensor products, that contains an element that is not strongly positive.

**There is none.** This repository proves it in Lean 4 with Mathlib (`OQP36.oqp_36`).

The answer follows from two published results that, as far as I could find, had not been put together:

1. **Dowker and Wilkes, Lemma 12.** F. Dowker and H. Wilkes, "An argument for strong positivity of the decoherence functional in the path integral approach to the foundations of quantum theory", *AVS Quantum Science* 4, 012601 (2022), arXiv:2011.06120; also H. Wilkes, PhD thesis, Imperial College London (2019), Theorem 4. If every tensor power of `D` is weakly positive, then `D` is strongly positive or all of its entries are real and non-negative.
2. **Boës and Navascués, end of Section III.** A decoherence functional whose entries are all real and non-negative is diagonal, because it must decohere on the partition by the outcome of each experiment. A diagonal decoherence functional with non-negative entries is strongly positive.

Dowker and Wilkes work without any decoherence axiom. There the positive-entry functionals are a genuine second tensor-closed set with elements that are not strongly positive, which is why their uniqueness theorem for strong positivity needs a further condition (Galois self-duality). Boës and Navascués had the diagonal argument, but not Lemma 12. The problem was still listed as open on the Open Quantum Problems site and in Formal Conjectures issue #3453 when this was written (28 November 2026).

**The new content is small: putting the two together, and checking both in Lean.** All of the mathematics is due to Boës–Navascués and Dowker–Wilkes.

## The setting

From the problem page. A *joint measurement framework* has experiments `x = 1, …, m`, experiment `x` having outcomes `A_x`. A *history* gives an outcome for every experiment, `Ω = A_1 × ⋯ × A_m`. For an event `A ⊆ Ω` put `|A⟩ = ∑_{a ∈ A} |a⟩`. A *decoherence functional* is a matrix `D` on `ℂ^Ω` that is

- Hermitian;
- weakly positive: `⟨A|D|A⟩ ≥ 0` for every event `A`;
- normalised: `⟨Ω|D|Ω⟩ = 1`;
- strongly decoherent on measurable partitions. For each experiment `x` the partition of `Ω` by the outcome of `x` is measurable, so `⟨A_{x,a}|D|A_{x,a'}⟩ = 0` for `a ≠ a'`.

Independent systems compose by the tensor product, `D₁ ⊗ D₂`. Strong positivity is `D ≥ 0`.

```lean
abbrev History (m : ℕ) (d : Fin m → ℕ) : Type := (x : Fin m) → Fin (d x)

def eventValue {Ω : Type*} (D : Matrix Ω Ω ℂ) (A : Finset Ω) : ℂ := ∑ a ∈ A, ∑ b ∈ A, D a b

def WeaklyPositive {Ω : Type*} (D : Matrix Ω Ω ℂ) : Prop := ∀ A : Finset Ω, 0 ≤ eventValue D A

def tensorPow {Ω : Type*} (D : Matrix Ω Ω ℂ) (n : ℕ) : Matrix (Fin n → Ω) (Fin n → Ω) ℂ :=
  fun u v => ∏ i, D (u i) (v i)

structure IsDecoherenceFunctional {m : ℕ} {d : Fin m → ℕ}
    (D : Matrix (History m d) (History m d) ℂ) : Prop where
  isHermitian : D.IsHermitian
  weaklyPositive : WeaklyPositive D
  normalised : eventValue D Finset.univ = 1
  decoheres : ∀ (x : Fin m) (a a' : Fin (d x)), a ≠ a' →
    ∑ ω ∈ Finset.univ.filter (fun ω : History m d => ω x = a),
      ∑ ω' ∈ Finset.univ.filter (fun ω' : History m d => ω' x = a'), D ω ω' = 0
```

The order on `ℂ` is Mathlib's (`ComplexOrder`), so `0 ≤ z` means `z` is real and non-negative. Strong positivity is Mathlib's `Matrix.PosSemidef`.

## The statements

```lean
theorem OQP36.posSemidef_or_nonneg_of_tensorPow {Ω : Type u} [Fintype Ω] [DecidableEq Ω]
    (D : Matrix Ω Ω ℂ) (hD : D.IsHermitian) (hW : ∀ n, WeaklyPositive (tensorPow D n)) :
    D.PosSemidef ∨ ∀ a b, (D a b).im = 0 ∧ 0 ≤ (D a b).re

theorem OQP36.posSemidef_of_tensorPow {D : Matrix (History m d) (History m d) ℂ}
    (hD : IsDecoherenceFunctional D) (hW : ∀ n, WeaklyPositive (tensorPow D n)) :
    D.PosSemidef

theorem OQP36.oqp_36 : ¬ ∃ (m : ℕ) (d : Fin m → ℕ) (D : Matrix (History m d) (History m d) ℂ),
    IsDecoherenceFunctional D ∧ ¬ D.PosSemidef ∧ ∀ n, WeaklyPositive (tensorPow D n)
```

- `posSemidef_or_nonneg_of_tensorPow` is Dowker and Wilkes' Lemma 12, in matrix form, for any finite set of histories. It needs no decoherence axiom.
- `posSemidef_of_tensorPow`: a decoherence functional that composes with any number of copies of itself is strongly positive.
- `oqp_36` is the problem's second formulation, answered: no such `D` exists. The first formulation follows. A tensor-closed set contains every tensor power of each of its elements, so by `posSemidef_of_tensorPow` all of its elements are strongly positive.

**The decoherence axiom is essential.** Without it the answer is yes: `½[[0, 1], [1, 0]]` has real, non-negative entries, so every tensor power is weakly positive, and it is not strongly positive (`audit/Control.lean`). The statement asks for decoherence only on the partitions by a single experiment's outcome, which the problem page says are measurable. Requiring more partitions to decohere only makes a counterexample harder to find, so this is the strongest form of the answer.

## The proof

1. **A negative principal minor** (`OQP36/Minor.lean`). A Hermitian matrix that is not positive semidefinite has a principal submatrix with negative determinant. Take a set `C` of indices that is minimal among those supporting a vector `x` with `x†Nx < 0`. On `C` the submatrix has a negative eigenvalue `λᵢ`. Every other eigenvalue is positive: if `λⱼ ≤ 0` for some `j ≠ i`, a combination `z = eᵢ + β eⱼ` of the eigenvectors vanishes at a coordinate where `eⱼ ≠ 0`, and `z†Nz = λᵢ + |β|²λⱼ < 0` on a smaller support. So `det = ∏ λ < 0`. Mathlib does not have this criterion.
2. **Permutation sums** (`OQP36/Perm.lean`; Dowker–Wilkes, Lemmas 9 and 10). For `N` on `C`, let `σ(X, Y) = ∑_{π ∈ X, π' ∈ Y} ∏_c N(πc, π'c)`, over the even (`E`) and odd (`O`) permutations of `C`. Then `σ(E,E) − σ(E,O) − σ(O,E) + σ(O,O) = |C|! det N`. A transposition exchanges `E` and `O`, so `σ(O,O) = σ(E,E)` and `σ(O,E) = σ(E,O)`. Hermiticity makes both real.
3. **Self-composition** (`OQP36/SelfComposition.lean`; Dowker–Wilkes, Lemma 12). Suppose `D` is neither strongly positive nor positive-entry.
   - Its diagonal is real and non-negative (weak positivity on single histories), so some off-diagonal `D(a, b)` is not, and `Re(D(a,b)^p) < 0` for some `p ≥ 1` (Lemma 11).
   - Step 1 gives `C` with `det N < 0`, so with `s = σ(E,E)` and `t = σ(E,O)`, either `s < 0` or `0 ≤ s < t`.
   - If `s < 0`, the event `{(πc)_c : π even}` in `|C|` copies has value `s < 0`.
   - Otherwise the event `{a}^p × E^q ∪ {b}^p × O^q` in `p + q|C|` copies has value `(D(a,a)^p + D(b,b)^p) s^q + 2 Re(D(a,b)^p) t^q`. This is negative for large `q`, since `(s/t)^q → 0`.

   In matrix form the two disjoint events of the paper can be the single histories `a` and `b`, which simplifies their argument slightly.
4. **Diagonal** (`OQP36/Main.lean`; Boës–Navascués). If all entries are real and non-negative and `u ≠ v` differ at experiment `x`, then `D(u, v)` is one of the non-negative terms of `⟨A_{x,u x}|D|A_{x,v x}⟩ = 0`, so it is `0`.

## Checks

- **Axioms.** `audit/Axioms.lean` uses `#guard_msgs` to require that the three theorems, the minor lemma and the diagonal step use only `propext`, `Classical.choice` and `Quot.sound`.
- **Controls.** `audit/Control.lean`, by direct computation:
  - `[[1, 2i], [−2i, 1]]` is Hermitian and weakly positive, but its square `D ⊗ D` is not (the event `{00, 11}` has value `−6`), and it is not positive semidefinite. Weak positivity is not preserved by composition, which is the whole issue;
  - `½[[0, 1], [1, 0]]` on one two-outcome experiment has all tensor powers weakly positive, is Hermitian and normalised, and is not positive semidefinite. It fails the decoherence axiom, so it is not a counterexample;
  - the classical `diag(½, ½)` meets every hypothesis of `posSemidef_of_tensorPow`.

  A canary at the end confirms that the axiom audit catches `sorry`.
- **CI** rebuilds the library and `Solution` with warnings as errors, runs both audits, checks `formalization.yaml`, and runs `lake comparator`.
- **Comparator.** `scripts/verify-comparator.sh` runs `lake comparator` in CI, sandboxed on Linux, checking `Challenge.lean` against the proof and replaying it through Lean's kernel, nanoda and con-ron. I have run it locally on Windows, unsandboxed (`--inadvisably-no-sandbox`, with full paths to the nanoda and con-ron binaries in a copy of `comparator.json`), on 28 November 2026. It ended "Your solution is okay!", with con-ron (34,410 declarations), nanoda and Lean's kernel all accepting the proof. An unsandboxed run is not the trusted check; Palomar's own sandboxed run is authoritative, and CI repeats it as an extra check.

## Scope

Covered: finite joint measurement frameworks, decoherence on the single-experiment partitions, the product rule of composition, both formulations of the problem.

Not covered: infinite history spaces (Dowker and Wilkes treat these; their Lemma 12 is stated for event algebras), other composition rules, Galois self-duality and the uniqueness theorem of Dowker and Wilkes, Lemma 2 of Boës and Navascués (a functional with `n` composable copies but not `n + 1`).

## Related work

- **The mathematics** is Boës–Navascués (2017) and Dowker–Wilkes (2022), with Wilkes's thesis (2019). The problem is from Boës–Navascués, whose conclusion asks whether the strongly positive set is the only maximal tensor-closed set. Dowker and Wilkes answer that question in their own setting, without decoherence, under Galois self-duality. Combined with the decoherence axiom, their Lemma 12 answers the problem as posed.
- **No earlier statement of the answer that I could find.** Checked on 28 November 2026, none of them proof that nothing else exists:
  - the problem page, which still lists it as open, and the Solved Problems page;
  - Formal Conjectures issue #3453 (opened 6 March 2026, no comments), which cites Dowker–Wilkes only as a pointer to recent progress;
  - the works citing Boës–Navascués that OpenAlex lists (two: Dowker–Wilkes, and Wilkes's thesis, both read);
  - Wilkes's thesis, searched for decoherence on partitions in the composition chapter: none.
- **No earlier formal work** on composing decoherence functionals that I could find: GitHub code search on 28 November 2026 for "decoherence functional", "DecoherenceFunctional", "quantum measure theory" and "weakly positive" in Lean, Coq and Isabelle files. The two Lean hits define a single decoherence functional and do not compose them. Formal Conjectures has no file for this problem.

## Files

- `Challenge.lean` states the three theorems, ending in `sorry`. It imports only Mathlib, and a plain `lake build` prints its three `sorry` warnings, as expected.
- `OQP36/Defs.lean`: the definitions, as in `Challenge.lean`, with the same imports.
- `OQP36/Minor.lean`, `Perm.lean`, `SelfComposition.lean`: Dowker–Wilkes, Lemma 12.
- `OQP36/Main.lean`: the Boës–Navascués step and the theorems as stated in `Challenge.lean`. `Solution.lean` re-exports them.

## Building

Lean `v4.35.0-rc3` and Mathlib `5e0c4e5239cb0a2d86d68a884bf52cfd963fce22`.

```
lake exe cache get
lake build
lake env lean audit/Axioms.lean
lake env lean audit/Control.lean
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
```

## How it was made

I drafted the Lean with Claude Code.

## Licence

Apache 2.0.
