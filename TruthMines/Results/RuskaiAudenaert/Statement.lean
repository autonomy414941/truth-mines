module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Statements for Equal-Weight Low-Rank Channel Decompositions (Ruskai–Audenaert)

Defines Choi matrices `Choi`, partial trace `marginal`, and equal-weight low-rank mixtures
`Mixture`, together with `Claim.dyadic_decomposition` and `Claim.linear_equal_weight_bound`.
-/

@[expose] public noncomputable section

open scoped ComplexOrder

namespace TruthMines.Results.RuskaiAudenaert

abbrev Mat (ι : Type*) := Matrix ι ι ℂ

abbrev Choi (m n : ℕ) := Mat (Fin m × Fin n)

/-- Partial trace over the output space. -/
def marginal {m n : ℕ} : Choi m n →ₗ[ℝ] Mat (Fin m) where
  toFun X := Matrix.of fun i j => ∑ a : Fin n, X (i, a) (j, a)
  map_add' X Y := by ext i j; simp [Finset.sum_add_distrib]
  map_smul' t X := by ext i j; simp [Finset.smul_sum]

/-- Equal weights, with each summand itself in the normalized Choi section. -/
def Mixture {m n : ℕ} (P : Choi m n) (N : ℕ) : Prop :=
  ∃ Q : Fin N → Choi m n,
    (∀ i, (Q i).PosSemidef ∧ marginal (Q i) = 1 ∧ (Q i).rank ≤ m) ∧
    ∑ i, Q i = (N : ℝ) • P

/-! ## Claims -/

/-- For input dimension `m`, a channel of Choi rank `r` is an equal mixture of `2^k` channels
of Choi rank at most `m` whenever `r < m + 2^k`. -/
def Claim.dyadic_decomposition : Prop :=
  ∀ {m n : ℕ} {P : Choi m n},
    0 < m → P.PosSemidef → marginal P = 1 →
    ∀ k : ℕ, P.rank < m + 2 ^ k → Mixture P (2 ^ k)

/-- Every trace-preserving positive semidefinite Choi matrix admits an exact equal-weight
representation with a number of terms linear in excess rank. -/
def Claim.linear_equal_weight_bound : Prop :=
  ∀ {m n : ℕ} {P : Choi m n},
    0 < m → P.PosSemidef → marginal P = 1 →
    ∃ N : ℕ, 0 < N ∧ N ≤ max 1 (2 * (P.rank - m)) ∧ Mixture P N

end TruthMines.Results.RuskaiAudenaert
