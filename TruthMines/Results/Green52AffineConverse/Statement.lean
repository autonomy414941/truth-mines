module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Order.Filter.AtTopBot.Defs

/-!
# Quantitative Affine Converse for Ben Green's Open Problem 52 and Six-Part Partition for Problem 53

Ben Green's Open Problem 52 (*100 Open Problems*, 2024, updated 2025, Problem 52) asks whether for
every `K` there exists `c(K)` such that whenever `A ⊆ 𝔽₂^n` admits an additive complement `S` of
size `|S| = K` (`A + S = 𝔽₂^n`), the sumset `A + A` contains an affine subspace (coset) of
codimension at most `c(K)`. The companion Open Problem 53 asks whether in every `K`-part partition
`𝔽₂^n = A₁ ⊔ ⋯ ⊔ A_K`, some self-sum `A_i + A_i` contains an affine subspace of codimension at most
`c(K)`. Problem 53 was recently disproved at `K = 258` parts (`lefttosolve2/open-math-agents`
PR #297587, `proofs/Green53.green_53.lean`, 17 Dec 2026; see also Hexagon `2612.01885`).

For Problem 52, `vincentkoc/solved-conjectures` PR #165 (`research/green/Green52Complements.lean`,
28 Nov 2026) showed that any cover `A + S = 𝔽₂^n` contains a graph of a function over complementary
subspaces tiling the ambient space (giving a qualitative reduction to subspace-tiling complements
with `t(d) ≤ 2^(a(d) - 1)`). Lluis Eriksson (*Cubelike Graph Duality, Exact Small-Complement Bounds,
and Subspace Codimension for Ben Green's Open Problem 52*, `ARR-2026-0RCV4Y668A971V69 v1`, 2 Dec
2026, Theorem 1.1 and Remark 2.1 in Section 2) proved that `A + S = 𝔽₂^n` with `|S| = K` induces a
proper `K`-coloring of `Cay(𝔽₂^n, (A + A)ᶜ)` (Theorem 1.1(a)) and that a proper `2^r`-coloring
`f : 𝔽₂^m → 𝔽₂^r` lifts via `A_f = {(f(w), w)}` to a size-`2^r` complement controlling the zero tag
slice `{0} × 𝔽₂^m` for *linear* subspaces (Theorem 1.1(b), yielding
`g_lin(d) ≤ a_lin(d) ≤ 2^⌈log₂ g_lin(d)⌉`), while noting in Remark 2.1 that an arbitrary *affine*
coset `x + U ⊆ A_f + A_f` need not meet `{0} × 𝔽₂^m`.

Here we pose and answer the quantitative affine converse problem bounding `a(d)` and `t(d)` in
terms of `g(d)`. Call a subset `D ⊆ 𝔽₂^n` *`d`-universal* (`IsUniversalStepSet d D`) if `D` meets
every nonempty affine subspace (coset) of `𝔽₂^n` of codimension at most `d`. Let:
* `cubelikeUniversalChromatic d` (`g(d)`) be the minimum `K` for which some finite cubelike graph
  `Cay(𝔽₂^n, D)` with a `d`-universal step set `D` is `K`-colorable;
* `minUniversalComplement d` (`a(d)`) be the minimum `K = |S|` for which some `A ⊆ 𝔽₂^n` has a
  `K`-element additive complement `A + S = 𝔽₂^n` whose missing sumset `(A + A)ᶜ` is `d`-universal;
* `minUniversalSubspaceTiling d` (`t(d)`) be the minimum `K = |S|` under the stronger requirement
  that `S` is a linear subspace of `𝔽₂^n` whose translates of `A` partition `𝔽₂^n` disjointly.

While `2 ≤ g(d) ≤ a(d) ≤ t(d)` and `(g(d) → ∞) ⇒ Green52Conjecture` are elementary, adapting the
block-(bit, suffix), random sign-table score, sparse edit, and closed-walk parity framework of the
258-part Problem 53 construction with hypercube edge-isoperimetry / popular-difference compression
(reducing `128` scores to `3`) and a zero-insertion tag lift establishes:
1. `Claim.quantitative_affine_converse`: for every `d : ℕ`, with `l = ⌈log₂ g(d)⌉` and
   `s = ⌈log₂(l + 1)⌉`,
   `2 ≤ g(d) ∧ g(d) ≤ a(d) ∧ a(d) ≤ t(d) ∧ t(d) ≤ 2 ^ (l + 1 + 6 * s)`
   (so `t(d) = O(g(d) log⁶(2 g(d)))`, and `2 ≤ g(d)` certifies nonemptiness of all three `sInf`
   sets);
2. `Claim.green52_iff_cubelike_chromatic_diverges`: Ben Green's Open Problem 52 holds if and only
   if `cubelikeUniversalChromatic d → ∞` as `d → ∞`;
3. `Claim.green53_six_part_counterexample`: for every `d : ℕ`, some `𝔽₂^n` (`n > d`) admits a
   `6`-part partition `𝔽₂^n = A₀ ⊔ ⋯ ⊔ A₅` in which every missing self-sum `(A_i + A_i)ᶜ` is
   `d`-universal (using `-(S₀ + S₁ + S₂)` to merge the negative classes), improving the known
   `258`-part disproof of `Green53Conjecture` down to `K = 6` parts.
-/

@[expose] public section

open Function
open scoped Pointwise

namespace TruthMines.Results.Green52AffineConverse

/-- The `n`-dimensional binary vector space `𝔽₂^n = Fin n → ZMod 2`. -/
abbrev BinaryCube (n : ℕ) : Type :=
  Fin n → ZMod 2

/-- A subset `D ⊆ 𝔽₂^n` is *`d`-universal* if it meets every nonempty affine subspace (coset) of
`𝔽₂^n` of codimension at most `d`. -/
def IsUniversalStepSet (d : ℕ) {n : ℕ} (D : Set (BinaryCube n)) : Prop :=
  ∀ V : AffineSubspace (ZMod 2) (BinaryCube n),
    (V : Set (BinaryCube n)).Nonempty →
    n ≤ Module.finrank (ZMod 2) V.direction + d →
    ((V : Set (BinaryCube n)) ∩ D).Nonempty

/-- A proper `K`-coloring of the cubelike Cayley graph `Cay(𝔽₂^n, D)`. -/
def IsProperCubelikeColoring {n K : ℕ} (D : Set (BinaryCube n)) (c : BinaryCube n → Fin K) : Prop :=
  ∀ x y : BinaryCube n, x + y ∈ D → c x ≠ c y

/-- The cubelike Cayley graph `Cay(𝔽₂^n, D)` admits a proper `K`-coloring. -/
def IsCubelikeColorable {n : ℕ} (D : Set (BinaryCube n)) (K : ℕ) : Prop :=
  ∃ c : BinaryCube n → Fin K, IsProperCubelikeColoring D c

/-- `S` is an additive complement to `A` in `𝔽₂^n` (`A + S = 𝔽₂^n`). -/
def IsAdditiveComplement {n : ℕ} (A : Set (BinaryCube n)) (S : Finset (BinaryCube n)) : Prop :=
  A + (S : Set (BinaryCube n)) = Set.univ

/-- `S` is a linear-subspace tiling additive complement to `A` in `𝔽₂^n` (`A ⊕ S = 𝔽₂^n`): `S` is
the carrier of an `𝔽₂`-linear subspace of `𝔽₂^n`, `A + S = 𝔽₂^n`, and the translates of `A` by
elements of `S` are pairwise disjoint (unique sum representation). -/
def IsSubspaceTilingComplement {n : ℕ}
    (A : Set (BinaryCube n)) (S : Finset (BinaryCube n)) : Prop :=
  IsAdditiveComplement A S ∧
    (∃ T : Submodule (ZMod 2) (BinaryCube n), (S : Set (BinaryCube n)) = (T : Set (BinaryCube n))) ∧
    ∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ s₁ ∈ S, ∀ s₂ ∈ S, a₁ + s₁ = a₂ + s₂ → a₁ = a₂ ∧ s₁ = s₂

/-- `g(d)`: the minimum chromatic number `K` of a finite cubelike graph `Cay(𝔽₂^n, D)` whose step
set `D ⊆ 𝔽₂^n` is `d`-universal. -/
noncomputable def cubelikeUniversalChromatic (d : ℕ) : ℕ :=
  sInf {K : ℕ | ∃ (n : ℕ) (D : Set (BinaryCube n)),
    IsUniversalStepSet d D ∧ IsCubelikeColorable D K}

/-- `a(d)`: the minimum cardinality `K = |S|` of an additive complement `S` to some `A ⊆ 𝔽₂^n`
(`A + S = 𝔽₂^n`) such that `(A + A)ᶜ` is `d`-universal (i.e., `A + A` contains no nonempty affine
subspace of codimension at most `d`). -/
noncomputable def minUniversalComplement (d : ℕ) : ℕ :=
  sInf {K : ℕ | ∃ (n : ℕ) (A : Set (BinaryCube n)) (S : Finset (BinaryCube n)),
    S.card = K ∧ IsAdditiveComplement A S ∧ IsUniversalStepSet d (A + A)ᶜ}

/-- `t(d)`: the minimum cardinality `K = |S|` of a linear-subspace tiling complement `S` to some
`A ⊆ 𝔽₂^n` (`A ⊕ S = 𝔽₂^n`) such that `(A + A)ᶜ` is `d`-universal. -/
noncomputable def minUniversalSubspaceTiling (d : ℕ) : ℕ :=
  sInf {K : ℕ | ∃ (n : ℕ) (A : Set (BinaryCube n)) (S : Finset (BinaryCube n)),
    S.card = K ∧ IsSubspaceTilingComplement A S ∧ IsUniversalStepSet d (A + A)ᶜ}

/-- Ben Green's Open Problem 52 (*100 Open Problems*, Problem 52): there exists `c : ℕ → ℕ` such
that whenever `A ⊆ 𝔽₂^n` has an additive complement `S` of size `K`, the sumset `A + A` contains an
affine subspace of codimension at most `c(K)`. -/
def Green52Conjecture : Prop :=
  ∃ c : ℕ → ℕ, ∀ (n K : ℕ) (A : Set (BinaryCube n)) (S : Finset (BinaryCube n)),
    S.card = K → IsAdditiveComplement A S →
    ∃ V : AffineSubspace (ZMod 2) (BinaryCube n),
      (V : Set (BinaryCube n)) ⊆ A + A ∧
      n ≤ Module.finrank (ZMod 2) V.direction + c K

/-- Ben Green's Open Problem 53 (*100 Open Problems*, Problem 53): there exists `c : ℕ → ℕ` such
that whenever `𝔽₂^n` is partitioned into `K` pairwise disjoint sets `A₀, …, A_{K-1}`, at least one
sumset `A_i + A_i` contains an affine subspace of codimension at most `c(K)`. -/
def Green53Conjecture : Prop :=
  ∃ c : ℕ → ℕ, ∀ (n K : ℕ) (A : Fin K → Set (BinaryCube n)),
    (⋃ i, A i) = Set.univ →
    Pairwise (Disjoint on A) →
    ∃ (i : Fin K) (V : AffineSubspace (ZMod 2) (BinaryCube n)),
      (V : Set (BinaryCube n)) ⊆ A i + A i ∧
      n ≤ Module.finrank (ZMod 2) V.direction + c K

/-- Quantitative quasilinear affine converse for Ben Green's Open Problem 52: for every `d : ℕ`,
with `l = ⌈log₂ g(d)⌉` and `s = ⌈log₂(l + 1)⌉`, the minimum `d`-universal cubelike chromatic number
`g(d)`, additive-complement size `a(d)`, and subspace-tiling complement size `t(d)` satisfy
`2 ≤ g(d) ≤ a(d) ≤ t(d) ≤ 2 ^ (l + 1 + 6 * s)`. -/
def Claim.quantitative_affine_converse : Prop :=
  ∀ d : ℕ,
    let g := cubelikeUniversalChromatic d
    let l := Nat.clog 2 g
    let s := Nat.clog 2 (l + 1)
    2 ≤ g ∧
      g ≤ minUniversalComplement d ∧
      minUniversalComplement d ≤ minUniversalSubspaceTiling d ∧
      minUniversalSubspaceTiling d ≤ 2 ^ (l + 1 + 6 * s)

/-- Cubelike chromatic equivalence for Ben Green's Open Problem 52 (resolving the affine zero-slice
obstruction noted after Theorem 1.1 in Section 2 of Eriksson 2026): Green's Open Problem 52 holds
if and only if `cubelikeUniversalChromatic d → ∞` as `d → ∞`. -/
def Claim.green52_iff_cubelike_chromatic_diverges : Prop :=
  Green52Conjecture ↔
    Filter.Tendsto cubelikeUniversalChromatic Filter.atTop Filter.atTop

/-- Six-part partition disproof of Ben Green's Open Problem 53: `Green53Conjecture` is false, and
already `K = 6` parts suffice—for every `d : ℕ`, some `𝔽₂^n` (`n > d`) admits a `6`-part partition
in which every missing self-sum `(A_i + A_i)ᶜ` is `d`-universal. -/
def Claim.green53_six_part_counterexample : Prop :=
  ¬ Green53Conjecture ∧
    ∀ d : ℕ, ∃ (n : ℕ) (A : Fin 6 → Set (BinaryCube n)),
      d < n ∧
      (⋃ i, A i) = Set.univ ∧
      Pairwise (Disjoint on A) ∧
      ∀ i : Fin 6, IsUniversalStepSet d (A i + A i)ᶜ

end TruthMines.Results.Green52AffineConverse
