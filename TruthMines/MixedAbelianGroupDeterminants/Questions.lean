import TruthMines.Frontier
import TruthMines.MixedAbelianGroupDeterminants.MixedAbelianFullTailBounds

/-!
# Open Frontier Questions for Mixed Abelian `p`-Group Integer Determinants

Records the remaining sharp full-tail exponent and asymptotic slope questions for mixed abelian
`p`-groups following our improvements over Michael J. Mossinghoff and Christopher Pinner,
*The integer group determinants for `ℤ_p^n`* (`arXiv:2609.21224v1`, September 18, 2026):

* `LinearSlopeMixedAbelianFullTailQuestion`: whether for every prime `p ≥ 5` there exists a
  `t`-independent constant `C` such that `p^{t p + C} ℤ ⊆ S(ℤ_{p^t} × ℤ_p)` for all `t ≥ 2`,
  closing the asymptotic leading-slope gap in `t` between Mossinghoff–Pinner Theorem 3.1's
  divisibility floor `t p + 3` and our sub-Theorem-3.2(i) bounds `10 t - 1` (`p = 5`) and
  `2 t p - p + 5` (`p ≥ 7`).
* `ZMod25ProdZ5FullTailImprovementQuestion`: whether `S(ℤ_{25} × ℤ_5)` admits a full-tail exponent
  `e < 19` strictly below our Frobenius-linearization bound `5^{19} ℤ ⊆ S(ℤ_{25} × ℤ_5)`
  (`zmod_pow_prod_zmod_full_tail_five` at `t = 2`, which lowered Theorem 3.2(i)'s `5^{22} ℤ` to
  `5^{19} ℤ`), toward Theorem 3.1's divisibility floor `13`.
* `ZMod27ProdZ3FullTailImprovementQuestion`: whether `S(ℤ_{27} × ℤ_3)` admits a full-tail exponent
  `e < 20` strictly below Mossinghoff–Pinner Theorem 3.2(i)'s `3^{20} ℤ ⊆ S_0(ℤ_{27} × ℤ_3)` at
  `p = 3, t = 3` (where `ℤ[ω_3]ˣ` has unit rank `0` and Theorem 3.1 gives `(t + 1) · 3 = 12 ≤ e`).
-/

set_option autoImplicit false

namespace TruthMines.MixedAbelianGroupDeterminants

open TruthMines.VandiverBernoulliGroupDeterminants

/-- **Asymptotic `t p + O_p(1)` Full-Tail Slope Question for `ℤ_{p^t} × ℤ_p` (`arXiv:2609.21224v1`,
Theorems 3.1 & 3.2(i))**:
For every prime `p ≥ 5`, does there exist a constant `C : ℕ` (independent of `t`) such that
`p^{t p + C} ℤ ⊆ S(ℤ_{p^t} × ℤ_p)` holds for all `t ≥ 2` (matching the leading `t p` slope of
Theorem 3.1's divisibility floor `t p + 3`, strictly below our `2 t p - p + 5` and `10 t - 1`
bounds)? -/
@[open_question, search_keys "2609.21224" "Mossinghoff" "Pinner" "Theorem 3.2" "mixed abelian p-group" "integer group determinants"]
def LinearSlopeMixedAbelianFullTailQuestion : Prop :=
  ∀ (p : ℕ) [NeZero p], p.Prime → 5 ≤ p →
    ∃ C : ℕ, ∀ t : ℕ, 2 ≤ t → ∀ k : ℤ,
      ((p : ℤ) ^ (t * p + C) * k) ∈ groupDetSet (ZMod (p ^ t) × ZMod p)

/-- **Order-125 Mixed `5`-Group `ℤ_{25} × ℤ_5` Full-Tail Threshold Question (`arXiv:2609.21224v1`,
Theorems 3.1 & 3.2(i))**:
Does `S(ℤ_{25} × ℤ_5)` admit a full-tail power `5^e ℤ ⊆ S(ℤ_{25} × ℤ_5)` with `e < 19` strictly
below our bound `5^{19} ℤ ⊆ S(ℤ_{25} × ℤ_5)` (`zmod_pow_prod_zmod_full_tail_five` at `t = 2`,
between Theorem 3.1's divisibility lower bound `13` and `19`)? -/
@[open_question, search_keys "2609.21224" "Mossinghoff" "Pinner" "Theorem 3.2" "Z_25 x Z_5" "integer group determinants"]
def ZMod25ProdZ5FullTailImprovementQuestion : Prop :=
  ∃ e : ℕ, e < 19 ∧ ∀ k : ℤ, ((5 : ℤ) ^ e * k) ∈ groupDetSet (ZMod 25 × ZMod 5)

/-- **Order-81 Mixed `3`-Group `ℤ_{27} × ℤ_3` Full-Tail Threshold Question (`arXiv:2609.21224v1`,
Theorems 3.1 & 3.2(i))**:
Does `S(ℤ_{27} × ℤ_3)` admit a full-tail power `3^e ℤ ⊆ S(ℤ_{27} × ℤ_3)` with `e < 20` strictly
below Mossinghoff–Pinner Theorem 3.2(i)'s bound `3^{20} ℤ` at `p = 3, t = 3` (where Theorem 3.1
gives the divisibility lower bound `(t + 1) · 3 = 12 ≤ e`)? -/
@[open_question, search_keys "2609.21224" "Mossinghoff" "Pinner" "Theorem 3.2" "Z_27 x Z_3" "integer group determinants"]
def ZMod27ProdZ3FullTailImprovementQuestion : Prop :=
  ∃ e : ℕ, e < 20 ∧ ∀ k : ℤ, ((3 : ℤ) ^ e * k) ∈ groupDetSet (ZMod 27 × ZMod 3)

end TruthMines.MixedAbelianGroupDeterminants
