module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.PNat.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Statement: Odd-Order and Rectangular Asymptotic Tensor Rank Bounds

Defines ordinary tensor rank of Kronecker powers (`Decomposes`, `powerRank`, `asymptoticRank`),
subset-sum imbalance and rate functions (`imbalance`, `penalty`, `rate`, `formatBits`, `formatGap`),
and states the four main upper bounds (`asymptoticRank_le`, `uniform`, `rectangular`,
`odd_expansion`).
-/

@[expose] public noncomputable section

namespace TruthMines.OddTensorRank

open Finset
open scoped Classical

/-- An expression for the `n`th Kronecker power as a sum of `r` simple tensors. -/
def Decomposes {K S : Type} [Field K] [Fintype S] {A : S → Type}
    (T : (∀ i, A i) → K) (n r : ℕ) : Prop :=
  ∃ v : Fin r → ∀ i, (Fin n → A i) → K,
    ∀ x : Fin n → ∀ i, A i,
      ∏ j, T (x j) = ∑ l, ∏ i, v l i (fun j => x j i)

/-- Ordinary tensor rank of a Kronecker power, over the original field. -/
def powerRank {K S : Type} [Field K] [Fintype S] {A : S → Type}
    (T : (∀ i, A i) → K) (n : ℕ) : ℕ :=
  sInf {r | Decomposes T n r}

/-- The infimum of normalized ranks over all positive powers. -/
def asymptoticRank {K S : Type} [Field K] [Fintype S] {A : S → Type}
    (T : (∀ i, A i) → K) : ℝ :=
  ⨅ n : ℕ+, (powerRank T n : ℝ) ^ (1 / (n : ℝ))

/-- Distance of the closest subset sum to one half, for normalized weights. -/
def imbalance {S : Type} [Fintype S] (a : S → ℝ) : ℝ :=
  univ.inf' univ_nonempty (fun s : Finset S => |1/2 - ∑ i ∈ s, a i|)

/-- An upper bound for the normalized excess over the best split. -/
def penalty (δ : ℝ) : ℝ :=
  min δ (min (9 * δ^2) ((5/2 + 176 * δ) * δ^2))

/-- The upper rate, in bits per bit of format size. -/
def rate (δ : ℝ) : ℝ := 1/2 - δ + penalty δ

/-- Total format size in bits. -/
def formatBits {S : Type} [Fintype S] (d : S → ℕ) : ℝ := ∑ i, Real.logb 2 (d i)

/-- The normalized gap of the best split of a rectangular format. -/
def formatGap {S : Type} [Fintype S] (d : S → ℕ) : ℝ :=
  imbalance (fun i => Real.logb 2 (d i) / formatBits d)

end TruthMines.OddTensorRank

namespace TruthMines.Results.OddTensorRank.Claim

open TruthMines.OddTensorRank

/-- The order bound for arbitrary odd tensors. -/
def asymptoticRank_le : Prop :=
  ∀ {K S : Type} [Field K] [Fintype S] {A : S → Type}
    [∀ i, Fintype (A i)] {m d : ℕ} (_hm : 0 < m) (_hcard : Fintype.card S = 2 * m + 1)
    (T : (∀ i, A i) → K) (_hd : 0 < d) (_size : ∀ i, Fintype.card (A i) ≤ d),
    asymptoticRank T ≤ (d : ℝ) ^ ((m : ℝ) + 27 / m)

/-- Equal-dimensional version of the universal upper bound. -/
def uniform : Prop :=
  ∀ {K : Type} [Field K] {m d : ℕ} (_hm : 0 < m) (_hd : 0 < d)
    (T : (Fin (2 * m + 1) → Fin d) → K),
    asymptoticRank (A := fun _ => Fin d) T ≤ (d : ℝ) ^ ((m : ℝ) + 27 / m)

/-- Every array, over every field, with arbitrary positive local dimension bounds and arbitrary
positive order. -/
def rectangular : Prop :=
  ∀ {K S : Type} [Field K] [Fintype S] {A : S → Type} [∀ i, Fintype (A i)] [Nonempty S]
    (T : (∀ i, A i) → K) (d : S → ℕ) (_hd : ∀ i, 0 < d i)
    (_size : ∀ i, Fintype.card (A i) ≤ d i),
    asymptoticRank T ≤ (2 : ℝ) ^ (formatBits d * rate (formatGap d))

/-- A sharper quantitative bound for odd-order tensors, over any field. -/
def odd_expansion : Prop :=
  ∀ {S : Type} [Fintype S] {m : ℕ} {K : Type} [Field K] {A : S → Type} [∀ i, Fintype (A i)]
    (_h : Fintype.card S = 2 * m + 1) (T : (∀ i, A i) → K)
    {d : ℕ} (_hd : 0 < d) (_size : ∀ i, Fintype.card (A i) ≤ d),
    asymptoticRank T ≤ (d : ℝ) ^ ((m : ℝ) + 5 / (8 * (2 * m + 1)) + 22 / (2 * m + 1) ^ 2)

end TruthMines.Results.OddTensorRank.Claim
