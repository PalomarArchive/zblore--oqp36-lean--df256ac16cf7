# Open Quantum Problem 36, answered in Lean

**Open Quantum Problem 36, "Composition of decoherence functionals"** ([IQOQI Vienna, Open Quantum Problems](https://oqp.iqoqi.oeaw.ac.at/composition-of-decoherence-functionals); from P. Boës and M. Navascués, "Composing decoherence functionals", *Phys. Rev. A* 95, 022114 (2017), arXiv:1609.09723) posted by M. Navascués on 19 May 2017, asks for a decoherence functional `D` that is not strongly positive (`D ≱ 0`) but whose tensor powers `D^{⊗n}` are all weakly positive. The problem page also states it as: find a set of decoherence functionals, closed under tensor products, that contains an element that is not strongly positive.

**There is none.** This repository proves it in Lean 4 with Mathlib (`OQP36.oqp_36`), and also under Boës and Navascués' weaker decoherence axiom, where only the real part of each cross term has to vanish (`OQP36.oqp_36_weak`).

The answer follows from two published results:

1. **Dowker and Wilkes, Lemma 12.** F. Dowker and H. Wilkes, "An argument for strong positivity of the decoherence functional in the path integral approach to the foundations of quantum theory", *AVS Quantum Science* 4, 012601 (2022), arXiv:2011.06120; also H. Wilkes, PhD thesis, Imperial College London (2019), Theorem 4. If every tensor power of `D` is weakly positive, then `D` is strongly positive or all of its entries are real and non-negative. It is the step behind their Corollary 3 and Theorem 4: a tensor-closed set of systems is contained in the strongly positive ones or in the positive-entry ones.
2. **Boës and Navascués, end of Section III.** A decoherence functional whose entries are all real and non-negative is diagonal, because it must decohere on the partition by the outcome of each experiment. A diagonal decoherence functional with non-negative entries is strongly positive.

Dowker and Wilkes work without any decoherence axiom. There the positive-entry functionals are a genuine second tensor-closed set with elements that are not strongly positive, which is why their uniqueness theorem for strong positivity needs a further condition (Galois self-duality). Boës and Navascués had the diagonal argument, but not Lemma 12. So with the decoherence axiom, Theorem 4 together with the last paragraph of Boës and Navascués' Section III answers the problem; a specialist may well regard it as implicitly settled since Dowker and Wilkes. I found no place where the combination is written down against the problem's axioms, and the problem was still listed as open on the Open Quantum Problems site and in Formal Conjectures issue #3453 when this was written (28 November 2026).

**The new content is small: recording the combination explicitly against the problem's axioms, and checking it in Lean**, including a formal proof of Lemma 12 and of the negative-principal-minor criterion it needs. All of the mathematics is due to Boës–Navascués and Dowker–Wilkes.

## The setting

From the problem page. A *joint measurement framework* has experiments `x = 1, …, m`, experiment `x` having outcomes `A_x`. A *history* gives an outcome for every experiment, `Ω = A_1 × ⋯ × A_m`. For an event `A ⊆ Ω` put `|A⟩ = ∑_{a ∈ A} |a⟩`. A *decoherence functional* is a matrix `D` on `ℂ^Ω` that is

- Hermitian;
- weakly positive: `⟨A|D|A⟩ ≥ 0` for every event `A` (in Lean, every finite event, which is every event here, since there are finitely many histories);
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

`IsWeakDecoherenceFunctional` is `IsDecoherenceFunctional` with the decoherence field weakened to `(∑ … D ω ω').re = 0`, and `posSemidef_of_tensorPow_weak` and `oqp_36_weak` are the same two statements for it.

- `posSemidef_or_nonneg_of_tensorPow` is Dowker and Wilkes' Lemma 12, in a streamlined matrix form, for any finite set of histories. It needs no decoherence axiom.
- `posSemidef_of_tensorPow`: a decoherence functional all of whose tensor powers are weakly positive is strongly positive. By the product rule these are the ones that compose with any number of copies of themselves: `D^{⊗n}` keeps Hermiticity, normalisation and single-experiment decoherence, so weak positivity is the only axiom that can fail (a short calculation, not in Lean). `posSemidef_of_tensorPow_weak` is the same under weak decoherence.
- `oqp_36` is the problem in its tensor-power form, answered: no such `D` exists. `oqp_36_weak` is the same under weak decoherence. The set form follows by an informal argument that is not checked in Lean: a tensor-closed set contains `D ⊗ D`, `D ⊗ D ⊗ D`, …, which are `D^{⊗n}` after relabelling the histories, and these are decoherence functionals, so weakly positive; by `posSemidef_of_tensorPow` every element is then strongly positive.
- **"All `n`" matters.** A decoherence functional can compose with finitely many copies of itself and still not be strongly positive (Boës and Navascués, Lemma 2). The control `Dnv` is one: it is not strongly positive, its tensor square is weakly positive, and its tensor cube is not.

**The decoherence axiom is essential.** Without it the answer is yes: `½[[0, 1], [1, 0]]` has real, non-negative entries, so every tensor power is weakly positive, and it is not strongly positive (`audit/Control.lean`). The statement asks for decoherence only on the partitions by a single experiment's outcome, which the problem page says are measurable, and `oqp_36_weak` asks only for the real part of each cross term to vanish. These are the weakest decoherence hypotheses the problem page and Boës–Navascués allow; requiring more partitions to decohere only makes a counterexample harder to find.

## The proof

1. **A negative principal minor** (`OQP36/Minor.lean`). A Hermitian matrix that is not positive semidefinite has a principal submatrix with negative determinant. Take a set `C` of indices that is minimal among those supporting a vector `x` with `x†Nx < 0`. On `C` the submatrix has a negative eigenvalue `λᵢ`. Every other eigenvalue is positive: if `λⱼ ≤ 0` for some `j ≠ i`, a combination `z = eᵢ + β eⱼ` of the eigenvectors vanishes at a coordinate where `eⱼ ≠ 0`, and `z†Nz = λᵢ + |β|²λⱼ < 0` on a smaller support. So `det = ∏ λ < 0`. I found no such criterion in the pinned Mathlib (`5e0c4e5`): a search for "minor", "Sylvester" and determinants of submatrices in the files on positive (semi)definite matrices finds only `PosDef.det_pos`, the principal-minor expansion of the characteristic polynomial, and Bird's algorithm.
2. **Permutation sums** (`OQP36/Perm.lean`; Dowker–Wilkes, Lemmas 9 and 10). For `N` on `C`, let `σ(X, Y) = ∑_{π ∈ X, π' ∈ Y} ∏_c N(πc, π'c)`, over the even (`E`) and odd (`O`) permutations of `C`. Then `σ(E,E) − σ(E,O) − σ(O,E) + σ(O,O) = |C|! det N`. When `|C| ≥ 2` a transposition exchanges `E` and `O`, so `σ(O,O) = σ(E,E)` and `σ(O,E) = σ(E,O)`. Hermiticity makes both real. (When `|C| = 1`, `N` is a single negative diagonal entry, and the one-history event already has negative value.)
3. **Self-composition** (`OQP36/SelfComposition.lean`; Dowker–Wilkes, Lemma 12). Suppose `D` is neither strongly positive nor positive-entry.
   - Its diagonal is real and non-negative (weak positivity on single histories), so some off-diagonal `D(a, b)` is not, and `Re(D(a,b)^p) < 0` for some `p ≥ 1` (Lemma 11).
   - Step 1 gives `C` with `det N < 0`, so with `s = σ(E,E)` and `t = σ(E,O)`, either `s < 0` or `0 ≤ s < t`.
   - If `s < 0`, the event `{(πc)_c : π even}` in `|C|` copies has value `s < 0`.
   - Otherwise the event `{a}^p × E^q ∪ {b}^p × O^q` in `p + q|C|` copies has value `(D(a,a)^p + D(b,b)^p) s^q + 2 Re(D(a,b)^p) t^q`. This is negative for large `q`, since `(s/t)^q → 0`.

   In matrix form the two disjoint events of the paper can be the single histories `a` and `b`, and their case split (cases (a) and (b), with subcases) becomes the one split on the sign of `s` above, so this is a streamlined version of their proof.
4. **Diagonal** (`OQP36/Main.lean`; Boës–Navascués). If all entries are real and non-negative and `u ≠ v` differ at experiment `x`, then `D(u, v)` is one of the non-negative terms of `⟨A_{x,u x}|D|A_{x,v x}⟩ = 0`, so it is `0`.

## Checks

- **Axioms.** `audit/Axioms.lean` uses `#guard_msgs` to require that the five theorems, the minor lemma and the diagonal step use only `propext`, `Classical.choice` and `Quot.sound`.
- **Controls.** `audit/Control.lean`, by direct computation:
  - `[[1, 2i], [−2i, 1]]` is Hermitian and weakly positive, but its square `D ⊗ D` is not (the event `{00, 11}` has value `−6`), and it is not positive semidefinite. Weak positivity is not preserved by composition, which is the whole issue;
  - `½[[0, 1], [1, 0]]` on one two-outcome experiment has all tensor powers weakly positive, is Hermitian and normalised, and is not positive semidefinite. It fails the decoherence axiom, so it is not a counterexample;
  - the classical `diag(½, ½)` meets every hypothesis of `posSemidef_of_tensorPow`;
  - `Dnv = (1/16)[[1, 0, 2, 0], [0, 7, 0, −2], [2, 0, 1, 0], [0, −2, 0, 7]]` on two two-outcome experiments (histories `00, 01, 10, 11`) is a decoherence functional that is not positive semidefinite (`(1, 0, −1, 0)` gives `−1/8`), so the first two conditions of `oqp_36` can hold together and the theorem is not vacuous. Its tensor cube is not weakly positive: the event `{(00, 00, 01), (10, 10, 11)}` has value `−1/2048`. Each fact is an integer computation on the four histories. Its tensor square is weakly positive (all `2¹⁶` events, checked by a short exact-arithmetic script, not in Lean).

  A canary at the end confirms that the axiom audit catches `sorry`.
- **CI** rebuilds the library and `Solution` with warnings as errors, runs both audits, checks `formalization.yaml`, and runs `lake comparator`.
- **Comparator.** `scripts/verify-comparator.sh` runs `lake comparator` in CI, sandboxed on Linux, checking `Challenge.lean` against the proof and replaying it through Lean's kernel, nanoda and con-ron. I have run it locally on Windows, unsandboxed (`--inadvisably-no-sandbox`, with full paths to the nanoda and con-ron binaries in a copy of `comparator.json`), on 29 November 2026, on this version. It ended "Your solution is okay!", with con-ron (34,418 declarations), nanoda and Lean's kernel all accepting the proof. An unsandboxed run is not the trusted check; Palomar's own sandboxed run is authoritative, and CI repeats it as an extra check.

## Scope

Covered: finite joint measurement frameworks, decoherence on the single-experiment partitions (strong, and weak in `oqp_36_weak`), the product rule of composition, the tensor-power form of the problem. The set form follows informally, as above; it is not stated in Lean.

Not covered: infinite history spaces (Dowker and Wilkes treat these; their Lemma 12 is stated for event algebras), other composition rules, Galois self-duality and the uniqueness theorem of Dowker and Wilkes, Lemma 2 of Boës and Navascués for general `n` (a functional with `n` composable copies but not `n + 1`; the control `Dnv` is a case with `n = 2`, its square checked outside Lean).

## Related work

- **The mathematics** is Boës–Navascués (2017) and Dowker–Wilkes (2022), with Wilkes's thesis (2019). The problem is from Boës–Navascués, whose conclusion asks whether the strongly positive set is the only maximal tensor-closed set. Dowker and Wilkes answer that question in their own setting, without decoherence, under Galois self-duality (their Theorem 3), by way of Theorem 4. Combined with the decoherence axiom, their Lemma 12 answers the problem as posed.
- **No earlier statement of the answer that I could find.** Checked on 28 and 29 November 2026; none of these states the answer, and a search cannot show that nothing else does:
  - the problem page, which still lists it as open, and the Solved Problems page;
  - Formal Conjectures issue #3453 (opened 6 March 2026, no comments), which cites Dowker–Wilkes only as a pointer to recent progress;
  - the works citing Boës–Navascués that OpenAlex lists (query `filter=cites:W2527884284`, 29 November 2026): two, Dowker–Wilkes (Sections 2–5 read) and Wilkes's thesis (searched, below);
  - the works citing Dowker–Wilkes that OpenAlex lists (query `filter=cites:W4206300505`, 29 November 2026): six, Dowker and Sorkin, "An intrinsic causality principle in histories-based quantum theory" (*J. Phys. A* 2023); three versions of Jubb's "Interacting scalar field theory on causal sets" (2023, 2024); "Decoherence and probability" (*Philosophy of Science* 2025); and *Classical and Quantum Phase Space Mechanics* (Cambridge University Press 2026). I have not read them; an AI reviewer checked them, with INSPIRE and Semantic Scholar, on 28 November and found none stating the answer;
  - Wilkes's thesis, searched for decoherence on partitions in the composition chapter: none.
- **No earlier formal work** on composing decoherence functionals that I could find: GitHub code search on 28 and 29 November 2026 for "decoherence functional", "DecoherenceFunctional", "quantum measure theory" and "weakly positive" in Lean, Coq and Isabelle files. On 29 November the Lean hits were `jagg-ix/catept-main` (`CATEPTMain/Integration/DecoherenceFunctionalCarrier.lean`, at commit `01f70e0`, which defines a single decoherence functional on `Fin n` and does not compose them, and a worklog naming that file) and an unrelated use of "weakly positive" in `facebookresearch/atlas-lean`. Formal Conjectures has no file for this problem.

## Files

- `Challenge.lean` states the five theorems, ending in `sorry`. It imports only Mathlib, and a plain `lake build` prints its five `sorry` warnings, as expected.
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

I drafted the Lean with Claude Code. Two AI models reviewed it, and a third check compared every claim in the prose with the Lean hypotheses; see `formalization.yaml`.

## Licence

Apache 2.0.
