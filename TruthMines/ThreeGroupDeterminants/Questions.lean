import TruthMines.Frontier
import TruthMines.ThreeGroupDeterminants.HigherRankThreeGroupBounds

/-!
# Open Frontier Questions for Elementary and Mixed `3`-Group Integer Determinants

Records the remaining sharp full-tail exponent threshold questions for elementary and mixed
abelian `3`-groups following our sub-transfer improvements over Michael J. Mossinghoff and
Christopher Pinner, *The integer group determinants for `ℤ_p^n`* (`arXiv:2609.21224v1`,
September 18, 2026):

* `Rank4ElemAbelian3FullTailImprovementQuestion`: whether `S(ℤ_3^4)` admits a full-tail exponent
  strictly below our sub-transfer bound `65` (`higher_rank_full_tail_prime_3` at `n = 4`, which
  lowered Mossinghoff–Pinner's derived `74` to `65`), toward the valuation floor `56` established
  by Mossinghoff–Pinner Theorem 2.2(ii) (`3^a ‖ M(F) ⇒ a = 54` or `a ≥ 56`).
* `ZMod9ProdZ3SqFullTailImprovementQuestion`: whether `S(ℤ_9 × ℤ_3^2)` admits a full-tail exponent
  strictly below our sub-transfer bound `38` (`zmod9_prod_elemAbelian3_full_tail` at `n = 3`,
  which lowered Mossinghoff–Pinner Theorem 3.2(iv) / Equation (13)'s `42` to `38`), toward the
  divisibility lower bound `27` of Theorem 3.1.
* `ZMod9SqFullTail36Question`: whether `3^{36} ℤ ⊆ S(ℤ_9 × ℤ_9)` holds (or more generally any full
  tail strictly below `3^{38} ℤ` from `zmod9_sq_full_tail`, which lowered Equation (14)'s `3^{40} ℤ`
  to `3^{38} ℤ`, where `3^{36} ∈ S_0(ℤ_9 × ℤ_9)` is realized as an isolated point in Equation (14)
  and Theorem 3.3 gives the divisibility lower bound `3^{21}`).
-/

set_option autoImplicit false

namespace TruthMines.ThreeGroupDeterminants

open TruthMines.VandiverBernoulliGroupDeterminants

/-- **Rank-4 Elementary Abelian `3`-Group Full-Tail Threshold Question (`arXiv:2609.21224v1`,
Theorem 2.2(ii) & Theorem 5.1(iii))**:
Does `S(ℤ_3^4)` admit a full-tail power `3^e ℤ ⊆ S(ℤ_3^4)` with `e < 65` strictly below our
augmentation-matched sub-transfer bound `3^{65} ℤ ⊆ S(ℤ_3^4)` (`higher_rank_full_tail_prime_3` at
`n = 4`, where Mossinghoff–Pinner Theorem 2.2(ii) proves `56 ≤ e`)? -/
@[open_question, search_keys "2609.21224" "Mossinghoff" "Pinner" "integer group determinants" "elementary abelian 3-group"]
def Rank4ElemAbelian3FullTailImprovementQuestion : Prop :=
  ∃ e : ℕ, e < 65 ∧ ∀ k : ℤ, ((3 : ℤ) ^ e * k) ∈ groupDetSet (ElemAbelianGroup 3 4)

/-- **Order-81 Mixed `3`-Group `ℤ_9 × ℤ_3^2` Full-Tail Threshold Question (`arXiv:2609.21224v1`,
Theorem 3.1 & Theorem 3.2(iv) Equation (13))**:
Does `S(ℤ_9 × ℤ_3^2)` admit a full-tail power `3^e ℤ ⊆ S(ℤ_9 × ℤ_3^2)` with `e < 38` strictly
below our sub-transfer bound `3^{38} ℤ ⊆ S(ℤ_9 × ℤ_3^2)` (`zmod9_prod_elemAbelian3_full_tail` at
`n = 3`, between Theorem 3.1's divisibility lower bound `27` and `38`)? -/
@[open_question, search_keys "2609.21224" "Mossinghoff" "Pinner" "Theorem 3.2" "Z_9 x Z_3^2" "integer group determinants"]
def ZMod9ProdZ3SqFullTailImprovementQuestion : Prop :=
  ∃ e : ℕ, e < 38 ∧ ∀ k : ℤ, ((3 : ℤ) ^ e * k) ∈ groupDetSet (ZMod 9 × ElemAbelianGroup 3 2)

/-- **Homocyclic `ℤ_9 × ℤ_9` Full-Tail Exponent Question (`arXiv:2609.21224v1`, Theorem 3.3
Equation (14))**:
Does `S(ℤ_9 × ℤ_9)` admit a full-tail power `3^e ℤ ⊆ S(ℤ_9 × ℤ_9)` with `e < 38` strictly below
our quotient-pullback bound `3^{38} ℤ ⊆ S(ℤ_9 × ℤ_9)` (`zmod9_sq_full_tail`, improving Equation
(14)'s `3^{40} ℤ`, where `3^{36} ∈ S_0(ℤ_9 × ℤ_9)` and Theorem 3.3 gives `21 ≤ e`)? -/
@[open_question, search_keys "2609.21224" "Mossinghoff" "Pinner" "Theorem 3.3" "Z_9 x Z_9" "integer group determinants"]
def ZMod9SqFullTail36Question : Prop :=
  ∃ e : ℕ, e < 38 ∧ ∀ k : ℤ, ((3 : ℤ) ^ e * k) ∈ groupDetSet (ZMod 9 × ZMod 9)

end TruthMines.ThreeGroupDeterminants
