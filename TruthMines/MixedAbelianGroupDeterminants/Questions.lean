import TruthMines.Frontier
import TruthMines.MixedAbelianGroupDeterminants.MixedAbelianFullTailBounds

/-!
# Open and Settled Frontier Questions for Mixed Abelian `p`-Group Integer Determinants

Records the settled pre-existing full-tail threshold questions and the remaining sharp full-tail
exponent and asymptotic slope questions for mixed abelian `p`-groups following our improvements
over Michael J. Mossinghoff and Christopher Pinner, *The integer group determinants for `ℤ_p^n`*
(`arXiv:2609.21224v1`, September 18, 2026):

## Settled questions
* `ZMod25ProdZ5FullTailImprovementQuestion` (**proved** at `e = 16 < 19` by
  `zmod25ProdZ5FullTailImprovementQuestion_proved`): two-level cyclotomic telescoping on
  `ℤ_{25} × ℤ_5` establishes `5^{16} ℤ ⊆ S(ℤ_{25} × ℤ_5)` (`zmod25_prod_zmod5_full_tail_sixteen`),
  improving `zmod_pow_prod_zmod_full_tail_five` at `t = 2` (`5^{19} ℤ`) by `3` powers of `5` and
  Mossinghoff–Pinner Theorem 3.2(i) (`5^{22} ℤ`) by `6` powers of `5`.
* `ZMod27ProdZ3FullTailImprovementQuestion` (**proved** at `e = 17 < 20` by
  `zmod27ProdZ3FullTailImprovementQuestion_proved`): level-2 Frobenius linearization in `ℤ[ℤ_9]`
  (`zmod_pow_prod_zmod_full_tail_three`: `3^{6 t - 1} ℤ ⊆ S(ℤ_{3^t} × ℤ_3)` for all `t ≥ 3`)
  specializes at `t = 3` to `3^{17} ℤ ⊆ S(ℤ_{27} × ℤ_3)` (`zmod27_prod_zmod3_full_tail`), improving
  Mossinghoff–Pinner Theorem 3.2(i) (`3^{20} ℤ` at `p = 3, t = 3`) by `3` powers of `3`.

## Open frontier questions
* `LinearSlopeMixedAbelianFullTailQuestion`: whether for every prime `p ≥ 5` there exists a
  `t`-independent constant `C` such that `p^{t p + C} ℤ ⊆ S(ℤ_{p^t} × ℤ_p)` for all `t ≥ 2`,
  closing the asymptotic leading-slope gap in `t` between Mossinghoff–Pinner Theorem 3.1's
  divisibility floor `t p + 3` and our sub-Theorem-3.2(i) bounds `10 t - 1` (`p = 5`) and
  `2 t p - p + 5` (`p ≥ 7`) (with the analogous `3 t + O(1)` versus `6 t - 1` slope gap now open at
  `p = 3, t ≥ 3`).
* `ZMod25ProdZ5BelowSixteenFullTailQuestion`: whether `S(ℤ_{25} × ℤ_5)` admits a full-tail exponent
  `e < 16` strictly below `5^{16} ℤ ⊆ S(ℤ_{25} × ℤ_5)` (`zmod25_prod_zmod5_full_tail_sixteen`). In
  the external literature (`arXiv:2609.21224v1`, Theorem 3.2(ii), proved under `t ≥ 2` for `p ≥ 5`
  and `t ≥ 3` for `p = 3`; not formalized in this package), `5^{13} ∉ S_0(ℤ_{25} × ℤ_5)` implies
  `14 ≤ e`, placing the minimal full-tail exponent in `{14, 15, 16}`.
* `ZMod27ProdZ3BelowSeventeenFullTailQuestion`: whether `S(ℤ_{27} × ℤ_3)` admits a full-tail
  exponent `e < 17` strictly below `3^{17} ℤ ⊆ S(ℤ_{27} × ℤ_3)` (`zmod27_prod_zmod3_full_tail`). In
  the external literature (`arXiv:2609.21224v1`, Theorem 3.2(ii) at `p = 3, t = 3`, where `t ≥ 3`
  is required when `p = 3`; not formalized in this package), `3^{12} ∉ S_0(ℤ_{27} × ℤ_3)` implies
  `13 ≤ e`, placing the minimal full-tail exponent in `{13, 14, 15, 16, 17}`.
-/

set_option autoImplicit false

namespace TruthMines.MixedAbelianGroupDeterminants

open TruthMines.VandiverBernoulliGroupDeterminants

/-! ## Settled pre-existing frontier questions -/

/-- **Order-125 Mixed `5`-Group `ℤ_{25} × ℤ_5` Full-Tail Threshold Question (`arXiv:2609.21224v1`,
Theorems 3.1 & 3.2(i))**:
Does `S(ℤ_{25} × ℤ_5)` admit a full-tail power `5^e ℤ ⊆ S(ℤ_{25} × ℤ_5)` with `e < 19` strictly
below our level-1 bound `5^{19} ℤ ⊆ S(ℤ_{25} × ℤ_5)` (`zmod_pow_prod_zmod_full_tail_five` at
`t = 2`, between Theorem 3.1's divisibility lower bound `13` and `19`)? -/
@[open_question, search_keys "2609.21224" "Mossinghoff" "Pinner" "Theorem 3.2" "Z_25 x Z_5" "integer group determinants"]
def ZMod25ProdZ5FullTailImprovementQuestion : Prop :=
  ∃ e : ℕ, e < 19 ∧ ∀ k : ℤ, ((5 : ℤ) ^ e * k) ∈ groupDetSet (ZMod 25 × ZMod 5)

theorem zmod25ProdZ5FullTailImprovementQuestion_proved :
    ZMod25ProdZ5FullTailImprovementQuestion :=
  ⟨16, by decide, zmod25_prod_zmod5_full_tail_sixteen⟩

/-- **Order-81 Mixed `3`-Group `ℤ_{27} × ℤ_3` Full-Tail Threshold Question (`arXiv:2609.21224v1`,
Theorems 3.1 & 3.2(i))**:
Does `S(ℤ_{27} × ℤ_3)` admit a full-tail power `3^e ℤ ⊆ S(ℤ_{27} × ℤ_3)` with `e < 20` strictly
below Mossinghoff–Pinner Theorem 3.2(i)'s bound `3^{20} ℤ` at `p = 3, t = 3` (where Theorem 3.1
gives the divisibility lower bound `(t + 1) · 3 = 12 ≤ e`)? -/
@[open_question, search_keys "2609.21224" "Mossinghoff" "Pinner" "Theorem 3.2" "Z_27 x Z_3" "integer group determinants"]
def ZMod27ProdZ3FullTailImprovementQuestion : Prop :=
  ∃ e : ℕ, e < 20 ∧ ∀ k : ℤ, ((3 : ℤ) ^ e * k) ∈ groupDetSet (ZMod 27 × ZMod 3)

theorem zmod27ProdZ3FullTailImprovementQuestion_proved :
    ZMod27ProdZ3FullTailImprovementQuestion :=
  ⟨17, by decide, zmod27_prod_zmod3_full_tail⟩

/-! ## Open frontier questions -/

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

/-- **Sharpened Order-125 `ℤ_{25} × ℤ_5` Sub-`5^{16}` Full-Tail Threshold Question
(`arXiv:2609.21224v1`, Theorems 3.1 & 3.2)**:
Does `S(ℤ_{25} × ℤ_5)` admit a full-tail power `5^e ℤ ⊆ S(ℤ_{25} × ℤ_5)` with `e < 16` strictly
below our two-level cyclotomic telescoping bound `5^{16} ℤ ⊆ S(ℤ_{25} × ℤ_5)`
(`zmod25_prod_zmod5_full_tail_sixteen`)? Externally, Mossinghoff–Pinner Theorem 3.2(ii)
(`arXiv:2609.21224v1`, proved for `p ≥ 5, t ≥ 2` and `p = 3, t ≥ 3`; not formalized here) shows
`5^{13} ∉ S_0(ℤ_{25} × ℤ_5)` (`14 ≤ e`), leaving `{14, 15, 16}` as the candidate range for the
minimal full-tail exponent. -/
@[open_question, search_keys "2609.21224" "Mossinghoff" "Pinner" "Theorem 3.2" "Z_25 x Z_5" "below 5^16"]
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
@[open_question, search_keys "2609.21224" "Mossinghoff" "Pinner" "Theorem 3.2" "Z_27 x Z_3" "below 3^17"]
def ZMod27ProdZ3BelowSeventeenFullTailQuestion : Prop :=
  ∃ e : ℕ, e < 17 ∧ ∀ k : ℤ, ((3 : ℤ) ^ e * k) ∈ groupDetSet (ZMod 27 × ZMod 3)

end TruthMines.MixedAbelianGroupDeterminants
