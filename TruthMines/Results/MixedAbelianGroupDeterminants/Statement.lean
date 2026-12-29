module

public import TruthMines.Results.VandiverBernoulliGroupDeterminants.Statement

/-!
# Statement: Mixed Abelian `p`-Group Integer Determinants

States the eleven sub-Mossinghoff–Pinner full-tail theorems across rank-2, two-factor, and
higher-rank mixed abelian `p`-groups (`ℤ_{p^t} × ℤ_p`, `ℤ_{p^t} × ℤ_{p^s}`, `ℤ_{p^t} × ℤ_p^{n - 1}`)
together with the settled and open frontier questions.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.MixedAbelianGroupDeterminants

open TruthMines.VandiverBernoulliGroupDeterminants

/-- **Order-125 Mixed `5`-Group `ℤ_{25} × ℤ_5` Full-Tail Threshold Question (`arXiv:2609.21224v1`,
Theorems 3.1 & 3.2(i))**:
Does `S(ℤ_{25} × ℤ_5)` admit a full-tail power `5^e ℤ ⊆ S(ℤ_{25} × ℤ_5)` with `e < 19` strictly
below our level-1 bound `5^{19} ℤ ⊆ S(ℤ_{25} × ℤ_5)` (`zmod_pow_prod_zmod_full_tail_five` at
`t = 2`, between Theorem 3.1's divisibility lower bound `13` and `19`)? -/
def ZMod25ProdZ5FullTailImprovementQuestion : Prop :=
  ∃ e : ℕ, e < 19 ∧ ∀ k : ℤ, ((5 : ℤ) ^ e * k) ∈ groupDetSet (ZMod 25 × ZMod 5)

/-- **Order-81 Mixed `3`-Group `ℤ_{27} × ℤ_3` Full-Tail Threshold Question (`arXiv:2609.21224v1`,
Theorems 3.1 & 3.2(i))**:
Does `S(ℤ_{27} × ℤ_3)` admit a full-tail power `3^e ℤ ⊆ S(ℤ_{27} × ℤ_3)` with `e < 20` strictly
below Mossinghoff–Pinner Theorem 3.2(i)'s bound `3^{20} ℤ` at `p = 3, t = 3` (where Theorem 3.1
gives the divisibility lower bound `(t + 1) · 3 = 12 ≤ e`)? -/
def ZMod27ProdZ3FullTailImprovementQuestion : Prop :=
  ∃ e : ℕ, e < 20 ∧ ∀ k : ℤ, ((3 : ℤ) ^ e * k) ∈ groupDetSet (ZMod 27 × ZMod 3)

/-- **Asymptotic `t p + O_p(1)` Full-Tail Slope Question for `ℤ_{p^t} × ℤ_p` (`arXiv:2609.21224v1`,
Theorems 3.1 & 3.2(i))**:
For every prime `p ≥ 5`, does there exist a constant `C : ℕ` (independent of `t`) such that
`p^{t p + C} ℤ ⊆ S(ℤ_{p^t} × ℤ_p)` holds for all `t ≥ 2` (matching the leading `t p` slope of
Theorem 3.1's divisibility floor `t p + 3`, strictly below our `2 t p - p + 5` and `10 t - 1`
bounds)? -/
def LinearSlopeMixedAbelianFullTailQuestion : Prop :=
  ∀ (p : ℕ) [NeZero p], p.Prime → 5 ≤ p →
    ∃ C : ℕ, ∀ t : ℕ, 2 ≤ t → ∀ k : ℤ,
      ((p : ℤ) ^ (t * p + C) * k) ∈ groupDetSet (ZMod (p ^ t) × ZMod p)

/-- **Sharpened Order-125 `ℤ_{25} × ℤ_5` Sub-`5^{16}` Full-Tail Threshold Question
(`arXiv:2609.21224v1`, Theorems 3.1 & 3.2)**:
Does `S(ℤ_{25} × ℤ_5)` admit a full-tail power `5^e ℤ ⊆ S(ℤ_{25} × ℤ_5)` with `e < 16` strictly
below our two-level cyclotomic telescoping bound `5^{16} ℤ ⊆ S(ℤ_{25} × ℤ_5)`
(`zmod25_prod_zmod5_full_tail_sixteen`)? Externally, Mossinghoff–Pinner Theorem 3.2(ii)
(`arXiv:2609.21224v1`, proved for `p ≥ 5, t ≥ 2` and `p = 3, t ≥ 3`; not formalized here) shows
`5^{13} ∉ S_0(ℤ_{25} × ℤ_5)` (`14 ≤ e`), leaving `{14, 15, 16}` as the candidate range for the
minimal full-tail exponent. -/
def ZMod25ProdZ5BelowSixteenFullTailQuestion : Prop :=
  ∃ e : ℕ, e < 16 ∧ ∀ k : ℤ, ((5 : ℤ) ^ e * k) ∈ groupDetSet (ZMod 25 × ZMod 5)

/-- **Sharpened Order-81 `ℤ_{27} × ℤ_3` Sub-`3^{17}` Full-Tail Threshold Question
(`arXiv:2609.21224v1`, Theorems 3.1 & 3.2)**:
Does `S(ℤ_{27} × ℤ_3)` admit a full-tail power `3^e ℤ ⊆ S(ℤ_{27} × ℤ_3)` with `e < 17` strictly
below our level-2 Frobenius linearization bound `3^{17} ℤ ⊆ S(ℤ_{27} × ℤ_3)`
(`zmod27_prod_zmod3_full_tail`)? Externally, Mossinghoff–Pinner Theorem 3.2(ii)
(`arXiv:2609.21224v1`, proved for `p = 3, t ≥ 3` and `p ≥ 5, t ≥ 2`; not formalized here) shows
`3^{12} ∉ S_0(ℤ_{27} × ℤ_3)` (`13 ≤ e`), leaving `{13, 14, 15, 16, 17}` as the candidate range for
the minimal full-tail exponent. -/
def ZMod27ProdZ3BelowSeventeenFullTailQuestion : Prop :=
  ∃ e : ℕ, e < 17 ∧ ∀ k : ℤ, ((3 : ℤ) ^ e * k) ∈ groupDetSet (ZMod 27 × ZMod 3)

end TruthMines.MixedAbelianGroupDeterminants

namespace TruthMines.Results.MixedAbelianGroupDeterminants.Claim

open TruthMines.MixedAbelianGroupDeterminants TruthMines.VandiverBernoulliGroupDeterminants

/-- Settled `ℤ_{25} × ℤ_5` full-tail threshold improvement (`e = 16 < 19`). -/
def zmod25ProdZ5FullTailImprovementQuestion : Prop :=
  ZMod25ProdZ5FullTailImprovementQuestion

/-- Settled `ℤ_{27} × ℤ_3` full-tail threshold improvement (`e = 17 < 20`). -/
def zmod27ProdZ3FullTailImprovementQuestion : Prop :=
  ZMod27ProdZ3FullTailImprovementQuestion

/-- Full-tail bound for `ℤ_{3^t} × ℤ_3` (`t ≥ 3`): `3^{6 t - 1} ℤ ⊆ S(ℤ_{3^t} × ℤ_3)`. -/
def zmod_pow_prod_zmod_full_tail_three : Prop :=
  ∀ {t : ℕ} (_ht : 3 ≤ t) (k : ℤ),
    ((3 : ℤ) ^ (6 * t - 1) * k) ∈ groupDetSet (ZMod (3 ^ t) × ZMod 3)

/-- Order-81 specialization (`t = 3`): `3^{17} ℤ ⊆ S(ℤ_{27} × ℤ_3)`. -/
def zmod27_prod_zmod3_full_tail : Prop :=
  ∀ (k : ℤ), ((3 : ℤ) ^ 17 * k) ∈ groupDetSet (ZMod 27 × ZMod 3)

/-- Two-level cyclotomic telescoping full-tail bound on `ℤ_{25} × ℤ_5`: `5^{16} ℤ ⊆ S(ℤ_{25} × ℤ_5)`. -/
def zmod25_prod_zmod5_full_tail_sixteen : Prop :=
  ∀ (k : ℤ), ((5 : ℤ) ^ 16 * k) ∈ groupDetSet (ZMod 25 × ZMod 5)

/-- Full-tail bound for `ℤ_{5^t} × ℤ_5` (`t ≥ 2`): `5^{10 t - 1} ℤ ⊆ S(ℤ_{5^t} × ℤ_5)`. -/
def zmod_pow_prod_zmod_full_tail_five : Prop :=
  ∀ {t : ℕ} (_ht : 2 ≤ t) (k : ℤ),
    ((5 : ℤ) ^ (10 * t - 1) * k) ∈ groupDetSet (ZMod (5 ^ t) × ZMod 5)

/-- Full-tail bound for `ℤ_{p^t} × ℤ_p` (`p ≥ 7, t ≥ 2`). -/
def zmod_pow_prod_zmod_full_tail_ge_7 : Prop :=
  ∀ {p : ℕ} [NeZero p] (_hp : p.Prime) (_hp7 : 7 ≤ p) {t : ℕ} (_ht : 2 ≤ t) (m : ℤ),
    ((p : ℤ) ^ (2 * t * p - p + 5) * m) ∈ groupDetSet (ZMod (p ^ t) × ZMod p)

/-- Full-tail bound for `ℤ_{p^t} × ℤ_{p^s}` (`p ≥ 7, 2 ≤ s ≤ t`). -/
def zmod_pow_prod_zmod_pow_full_tail_ge_7 : Prop :=
  ∀ {p : ℕ} [NeZero p] (_hp : p.Prime) (_hp7 : 7 ≤ p)
    {t s : ℕ} (_hs : 2 ≤ s) (_hst : s ≤ t) (k : ℤ),
    ((p : ℤ) ^ higherRankTransferExponent p (2 * t * p - p + 5) (s - 1) * k) ∈
      groupDetSet (ZMod (p ^ t) × ZMod (p ^ s))

/-- Full-tail bound for `ℤ_{5^t} × ℤ_{25}` (`t ≥ 2`). -/
def zmod_pow_prod_zmod25_full_tail_five : Prop :=
  ∀ {t : ℕ} (_ht : 2 ≤ t) (k : ℤ),
    ((5 : ℤ) ^ (50 * t + 2) * k) ∈ groupDetSet (ZMod (5 ^ t) × ZMod 25) ∧
      50 * t + 2 < 2 * t * 5 ^ 2 + 2 * 2

/-- Higher-rank mixed full-tail bound (`p ≥ 7, t ≥ 2, n ≥ 3`). -/
def zmod_pow_prod_elemAbelian_full_tail_ge_7 : Prop :=
  ∀ {p : ℕ} [NeZero p] (_hp : p.Prime) (_hp7 : 7 ≤ p)
    {t n : ℕ} (_ht : 2 ≤ t) (_hn : 3 ≤ n) (k : ℤ),
    ((p : ℤ) ^ higherRankTransferExponent p (2 * t * p - p + 5) (n - 2) * k) ∈
      groupDetSet (ZMod (p ^ t) × ElemAbelianGroup p (n - 1))

/-- Higher-rank mixed full-tail bound at `p = 5` (`t ≥ 2, n ≥ 3`). -/
def zmod_pow_prod_elemAbelian_full_tail_five : Prop :=
  ∀ {t n : ℕ} (_ht : 2 ≤ t) (_hn : 3 ≤ n) (k : ℤ),
    ((5 : ℤ) ^ higherRankTransferExponent 5 (10 * t) (n - 2) * k) ∈
      groupDetSet (ZMod (5 ^ t) × ElemAbelianGroup 5 (n - 1))

end TruthMines.Results.MixedAbelianGroupDeterminants.Claim
