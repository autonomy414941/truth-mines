module

public import TruthMines.Results.VandiverBernoulliGroupDeterminants.Statement

/-!
# Statement: Higher-Rank Elementary and Mixed `3`-Group Integer Determinants

Defines the sub-transfer full-tail exponent formulas and Mossinghoff–Pinner benchmarks for
`ℤ_3^n`, `ℤ_9 × ℤ_3^{n - 1}`, `ℤ_9 × ℤ_9`, and `(ℤ_9 × ℤ_9) × ℤ_3^m`, states the seven headline
theorems, and records the three open frontier questions.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ThreeGroupDeterminants

open TruthMines.VandiverBernoulliGroupDeterminants

/-- Our sub-transfer full-tail upper-bound exponent `22 * 3^{n - 3} - 1` for `S(ℤ_3^n)` (`n ≥ 4`). -/
def elemAbelian3FullTailExponent (n : ℕ) : ℕ :=
  22 * 3 ^ (n - 3) - 1

/-- Mossinghoff–Pinner's derived cyclotomic-transfer full-tail exponent `3^n - 7` for `S(ℤ_3^n)`
(`arXiv:2609.21224v1`, combining Theorem 5.1(iii) `3^{20} ℤ ⊆ S(ℤ_3^3)` with Theorem 2.3). -/
def mossinghoffPinnerElemAbelian3Exponent (n : ℕ) : ℕ :=
  3 ^ n - 7

/-- Our sub-transfer full-tail upper-bound exponent `13 * 3^{n - 2} - 1` for
`S(ℤ_9 × ℤ_3^{n - 1})` (`n ≥ 3`). -/
def zmod9ElemAbelian3FullTailExponent (n : ℕ) : ℕ :=
  13 * 3 ^ (n - 2) - 1

/-- Mossinghoff–Pinner's Theorem 3.2(iv) / Equation (13) full-tail exponent
`5 * 3^{n - 1} - 3` for `S_0(ℤ_9 × ℤ_3^{n - 1})` (`arXiv:2609.21224v1`, p. 6). -/
def mossinghoffPinnerZMod9ElemExponent (n : ℕ) : ℕ :=
  5 * 3 ^ (n - 1) - 3

/-- Our sub-transfer full-tail exponent `39 * 3^m - 1` for `S((ℤ_9 × ℤ_9) × ℤ_3^m)` (`m ≥ 0`). -/
def zmod9SqElemAbelian3FullTailExponent (m : ℕ) : ℕ :=
  39 * 3 ^ m - 1

/-- Mossinghoff–Pinner's combined Equation (14) + Theorem 2.3 full-tail exponent
`81 * 3^m - 41` for `S_0((ℤ_9 × ℤ_9) × ℤ_3^m)` (`m ≥ 0`). -/
def mossinghoffPinnerZMod9SqElemExponent (m : ℕ) : ℕ :=
  81 * 3 ^ m - 41

/-- **Rank-4 Elementary Abelian `3`-Group Full-Tail Threshold Question (`arXiv:2609.21224v1`,
Theorem 2.2(ii) & Theorem 5.1(iii))**:
Does `S(ℤ_3^4)` admit a full-tail power `3^e ℤ ⊆ S(ℤ_3^4)` with `e < 65` strictly below our
augmentation-matched sub-transfer bound `3^{65} ℤ ⊆ S(ℤ_3^4)` (`higher_rank_full_tail_prime_3` at
`n = 4`, where Mossinghoff–Pinner Theorem 2.2(ii) proves `56 ≤ e`)? -/
def Rank4ElemAbelian3FullTailImprovementQuestion : Prop :=
  ∃ e : ℕ, e < 65 ∧ ∀ k : ℤ, ((3 : ℤ) ^ e * k) ∈ groupDetSet (ElemAbelianGroup 3 4)

/-- **Order-81 Mixed `3`-Group `ℤ_9 × ℤ_3^2` Full-Tail Threshold Question (`arXiv:2609.21224v1`,
Theorem 3.1 & Theorem 3.2(iv) Equation (13))**:
Does `S(ℤ_9 × ℤ_3^2)` admit a full-tail power `3^e ℤ ⊆ S(ℤ_9 × ℤ_3^2)` with `e < 38` strictly
below our sub-transfer bound `3^{38} ℤ ⊆ S(ℤ_9 × ℤ_3^2)` (`zmod9_prod_elemAbelian3_full_tail` at
`n = 3`, between Theorem 3.1's divisibility lower bound `27` and `38`)? -/
def ZMod9ProdZ3SqFullTailImprovementQuestion : Prop :=
  ∃ e : ℕ, e < 38 ∧ ∀ k : ℤ, ((3 : ℤ) ^ e * k) ∈ groupDetSet (ZMod 9 × ElemAbelianGroup 3 2)

/-- **Homocyclic `ℤ_9 × ℤ_9` Full-Tail Exponent Question (`arXiv:2609.21224v1`, Theorem 3.3
Equation (14))**:
Does `S(ℤ_9 × ℤ_9)` admit a full-tail power `3^e ℤ ⊆ S(ℤ_9 × ℤ_9)` with `e < 38` strictly below
our quotient-pullback bound `3^{38} ℤ ⊆ S(ℤ_9 × ℤ_9)` (`zmod9_sq_full_tail`, improving Equation
(14)'s `3^{40} ℤ`, where `3^{36} ∈ S_0(ℤ_9 × ℤ_9)` and Theorem 3.3 gives `21 ≤ e`)? -/
def ZMod9SqFullTail36Question : Prop :=
  ∃ e : ℕ, e < 38 ∧ ∀ k : ℤ, ((3 : ℤ) ^ e * k) ∈ groupDetSet (ZMod 9 × ZMod 9)

end TruthMines.ThreeGroupDeterminants

namespace TruthMines.Results.ThreeGroupDeterminants.Claim

open TruthMines.ThreeGroupDeterminants TruthMines.VandiverBernoulliGroupDeterminants

/-- Higher-rank elementary abelian `3`-group full-tail theorem (`n ≥ 4`). -/
def higher_rank_full_tail_prime_3 : Prop :=
  ∀ {n : ℕ} (_hn : 4 ≤ n) (k : ℤ),
    ((3 : ℤ) ^ elemAbelian3FullTailExponent n * k) ∈ groupDetSet (ElemAbelianGroup 3 n)

/-- Strict improvement over Mossinghoff–Pinner for `ℤ_3^n` (`n ≥ 4`). -/
def elemAbelian3Exponent_lt_mossinghoffPinner : Prop :=
  ∀ {n : ℕ} (_hn : 4 ≤ n),
    elemAbelian3FullTailExponent n + (5 * 3 ^ (n - 3) - 6) =
      mossinghoffPinnerElemAbelian3Exponent n ∧
    elemAbelian3FullTailExponent n < mossinghoffPinnerElemAbelian3Exponent n

/-- Direct improvement of Mossinghoff–Pinner Theorem 3.2(iv) for `ℤ_9 × ℤ_3^{n - 1}` (`n ≥ 3`). -/
def zmod9_prod_elemAbelian3_full_tail : Prop :=
  ∀ {n : ℕ} (_hn : 3 ≤ n) (k : ℤ),
    ((3 : ℤ) ^ zmod9ElemAbelian3FullTailExponent n * k) ∈
      groupDetSet (ZMod 9 × ElemAbelianGroup 3 (n - 1))

/-- Strict improvement over Mossinghoff–Pinner for `ℤ_9 × ℤ_3^{n - 1}` (`n ≥ 3`). -/
def zmod9ElemAbelian3Exponent_lt_mossinghoffPinner : Prop :=
  ∀ {n : ℕ} (_hn : 3 ≤ n),
    zmod9ElemAbelian3FullTailExponent n + (2 * 3 ^ (n - 2) - 2) =
      mossinghoffPinnerZMod9ElemExponent n ∧
    zmod9ElemAbelian3FullTailExponent n < mossinghoffPinnerZMod9ElemExponent n

/-- Direct improvement of Mossinghoff–Pinner Equation (14) on `ℤ_9 × ℤ_9`. -/
def zmod9_sq_full_tail : Prop :=
  ∀ (k : ℤ), ((3 : ℤ) ^ 38 * k) ∈ groupDetSet (ZMod 9 × ZMod 9)

/-- All-rank full-tail theorem for `(ℤ_9 × ℤ_9) × ℤ_3^m` (`m ≥ 0`). -/
def zmod9_sq_prod_elemAbelian3_full_tail : Prop :=
  ∀ (m : ℕ) (k : ℤ),
    ((3 : ℤ) ^ zmod9SqElemAbelian3FullTailExponent m * k) ∈
      groupDetSet ((ZMod 9 × ZMod 9) × ElemAbelianGroup 3 m)

/-- Strict improvement over Mossinghoff–Pinner for `(ℤ_9 × ℤ_9) × ℤ_3^m` (`m ≥ 0`). -/
def zmod9SqElemAbelian3Exponent_lt_mossinghoffPinner : Prop :=
  ∀ (m : ℕ),
    zmod9SqElemAbelian3FullTailExponent m + (42 * 3 ^ m - 40) =
      mossinghoffPinnerZMod9SqElemExponent m ∧
    zmod9SqElemAbelian3FullTailExponent m < mossinghoffPinnerZMod9SqElemExponent m

end TruthMines.Results.ThreeGroupDeterminants.Claim
