import TruthMines.Frontier
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TruthMines.VandiverBernoulliGroupDeterminants.RaabePolynomialAndUniformBounds

/-!
# Named Questions and Frontier for Bernoulli Irregularity and Elementary Abelian Integer Group Determinants

Registers the pure-kernel coupled Raabe degree-drop refinement of Lemma 4.9 and the Section 9 open
frontier questions of Chatchawan Panraksa, *Bernoulli numbers and the integer group determinants of
`C_p × C_p`* (`arXiv:2610.15262v2`, November 2026), together with the rank-3 full-tail question of
Michael J. Mossinghoff and Christopher Pinner, *The integer group determinants for `ℤ_p^n`*
(`arXiv:2609.21224v1`, September 2026).

## Settled question
* `PanraksaCoupledRaabeThresholdRefinementTheorem` (**proved**): one-step Raabe degree-drop
  tightening `r_p ≤ ⌊(3k - s)/2⌋` (`k = ⌊(p - 3)/4⌋`, `s = |I_p ∩ {1, ..., k}|`) of Panraksa's
  Lemma 4.9 threshold `R_0 = ⌈3k/2⌉` for every prime `p ≥ 11`, improving `R_0` by at least `1`
  whenever `k` is odd (`p ≡ 1, 7 (mod 8)`, `p ≥ 17`, lowering `p + 3 + 2 R_0` by at least `2` via
  `raabe_strictly_beats_panraksa_lemma_on_odd_quarter`) or `s ≥ 1`, and yielding
  `p + 3 + 2 r(I_unit) ≤ p + 3 + 2 ⌊(3k - s)/2⌋ ≤ ⌊(7p + 3)/4⌋ - s` for every
  `I_unit ⊆ bernoulliIrregularIndices p`.

## Open frontier questions
* `KummerVandiverGroupDeterminantExponentConjecture`: whether the exact full-tail exponent of the
  genuine group determinant set `S(C_p × C_p)` equals `p + 3 + 2 r(I_p)` for every prime `p ≥ 7`
  (implied by the Kummer–Vandiver conjecture `p ∤ h_p^+`, verified for `p < 2^{31}`).
* `PanraksaLeastDivisibleDeterminantConjecture`: Panraksa (`arXiv:2610.15262v2`, §9) — whether
  `p^{e(p)}` is the least positive `p`-divisible integer group determinant of `C_p × C_p` for
  every prime `p ≥ 11`.
* `PanraksaUnboundedIrregularityThresholdQuestion`: Panraksa (`arXiv:2610.15262v2`, §9) — whether
  the Bernoulli admissibility threshold `r_p = r(I_p)` (equivalently `e(p) - p` under
  Kummer–Vandiver) is unbounded across primes `p ≥ 7`.
* `PanraksaRank3SubquadraticFullTailQuestion`: Panraksa (`arXiv:2610.15262v2`, §9) and
  Mossinghoff–Pinner (`arXiv:2609.21224v1`, Theorem 2.3 & Theorem 5.1(iii)) — whether `S(C_p^3)`
  admits a full-tail exponent strictly below the cyclotomic-transfer upper bound
  `2 p^2 + p + 3 + 2 r_p` (where `e(p) = p + 3 + 2 r^u ≤ p + 3 + 2 r_p`) for every prime `p ≥ 5`
  (settled affirmatively at `p = 3` with `20 < 24`).
-/

set_option autoImplicit false

namespace TruthMines.VandiverBernoulliGroupDeterminants

/-! ## Settled question -/

/-- One-step Raabe degree-drop refinement `r_p ≤ ⌊(3k - s)/2⌋` of Panraksa's Lemma 4.9 threshold
`R_0 = ⌈3k/2⌉` (`k = ⌊(p - 3)/4⌋`, `s = |I_p ∩ {1, ..., k}|`), lowering `p + 3 + 2 R_0` by at
least `2` for all primes `p ≥ 17` with `p ≡ 1, 7 (mod 8)` and bounding
`p + 3 + 2 r(I_unit) ≤ p + 3 + 2 ⌊(3k - s)/2⌋ ≤ ⌊(7p + 3)/4⌋ - s` for all primes `p ≥ 11`. -/
@[open_question, search_keys "2610.15262" "Panraksa" "Lemma 4.9" "Raabe" "integer group determinants" "Bernoulli numbers"]
def PanraksaCoupledRaabeThresholdRefinementTheorem : Prop :=
  (∀ (p : ℕ), p.Prime → 11 ≤ p →
    admissibleThreshold p (bernoulliIrregularIndices p) ≤
      (3 * ((p - 3) / 4) - lowerQuarterIrregularCount p) / 2 ∧
    ∀ I_unit : Finset ℕ, I_unit ⊆ bernoulliIrregularIndices p →
      p + 3 + 2 * admissibleThreshold p I_unit ≤
        p + 3 + 2 * ((3 * ((p - 3) / 4) - lowerQuarterIrregularCount p) / 2) ∧
      p + 3 + 2 * ((3 * ((p - 3) / 4) - lowerQuarterIrregularCount p) / 2) ≤
        (7 * p + 3) / 4 - lowerQuarterIrregularCount p) ∧
  (∀ (p : ℕ), p.Prime → 17 ≤ p → (p % 8 = 1 ∨ p % 8 = 7) →
    p + 3 + 2 * admissibleThreshold p (bernoulliIrregularIndices p) + 2 ≤
      p + 3 + 2 * ((3 * ((p - 3) / 4) + 1) / 2))

theorem panraksaCoupledRaabeThresholdRefinementTheorem_proved :
    PanraksaCoupledRaabeThresholdRefinementTheorem :=
  ⟨fun _ hp hp_el =>
    ⟨bernoulli_admissible_threshold_le_raabe hp hp_el,
      fun _ hsub => full_tail_exponent_le_coupled_raabe hp hp_el hsub⟩,
    fun _ hp hp_sev hmod =>
      raabe_strictly_beats_panraksa_lemma_on_odd_quarter hp hp_sev hmod⟩

/-! ## Minimal integer group determinant definitions for Section 9 open questions -/

/-- The `|G| × |G|` integer group matrix `M_G(v)_{g, h} = v(g - h)` of `v : G → ℤ`. -/
def groupMatrix {G : Type*} [AddGroup G] (v : G → ℤ) : Matrix G G ℤ :=
  fun g h => v (g - h)

/-- The integer group determinant `Θ_G(v) = det(v(g - h))_{g, h ∈ G}`. -/
def groupDet {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G] (v : G → ℤ) : ℤ :=
  (groupMatrix v).det

/-- The set `S(G) = {Θ_G(v) : v ∈ ℤ^G}` of integer group determinants of `G`. -/
def groupDetSet (G : Type*) [AddGroup G] [Fintype G] [DecidableEq G] : Set ℤ :=
  Set.range (groupDet (G := G))

/-- The rank-`n` elementary abelian `p`-group `C_p^n = (Fin n → ZMod p)`. -/
abbrev ElemAbelianGroup (p n : ℕ) : Type := Fin n → ZMod p

/-! ## Open frontier questions -/

/-- **Kummer–Vandiver Full-Tail Group Determinant Conjecture (`Panraksa Theorem A(d)`)**:
Does the exact full-tail exponent of the integer group determinant set `S(C_p × C_p)` equal
`p + 3 + 2 * r(I_p)` (governed purely by the Bernoulli irregular pairs of `p`) for every prime
`p ≥ 7`? By Panraksa's Theorem A(d), this holds whenever `p ∤ h_p^+` (Vandiver's conjecture,
verified for `p < 2^{31}` by Hart–Harvey–Ong), and unconditionally holds whenever all irregular
indices of `p` lie in the upper third `((p - 1)/3, (p - 3)/2]`. -/
@[open_question, search_keys "Kummer-Vandiver conjecture" "Vandiver's conjecture" "2610.15262" "Panraksa" "integer group determinants"]
def KummerVandiverGroupDeterminantExponentConjecture : Prop :=
  ∀ (p : ℕ) [NeZero p], p.Prime → 7 ≤ p →
    (∀ k : ℤ,
      ((p : ℤ) ^ (p + 3 + 2 * admissibleThreshold p (bernoulliIrregularIndices p)) * k) ∈
        groupDetSet (ElemAbelianGroup p 2)) ∧
    ¬ (∀ k : ℤ,
      ((p : ℤ) ^ (p + 2 + 2 * admissibleThreshold p (bernoulliIrregularIndices p)) * k) ∈
        groupDetSet (ElemAbelianGroup p 2))

/-- **Panraksa's Least Positive `p`-Divisible Determinant Question (`arXiv:2610.15262v2`, §9)**:
For every prime `p ≥ 11`, does `p^{e(p)}` (the least full-tail power of `p` in `S(C_p × C_p)`)
simultaneously equal the least positive `p`-divisible integer group determinant of `C_p × C_p`?
Verified for all `664,575` primes `11 ≤ p < 10^7` by Panraksa via Eq. (1.3). -/
@[open_question, search_keys "2610.15262" "Panraksa" "least positive p-divisible determinant" "integer group determinants" "Lind-Lehmer"]
def PanraksaLeastDivisibleDeterminantConjecture : Prop :=
  ∀ (p : ℕ) [NeZero p], p.Prime → 11 ≤ p →
    ∃ e : ℕ, 1 ≤ e ∧
      (∀ k : ℤ, ((p : ℤ) ^ e * k) ∈ groupDetSet (ElemAbelianGroup p 2)) ∧
      (∀ d ∈ groupDetSet (ElemAbelianGroup p 2), 0 < d → (p : ℤ) ∣ d → (p : ℤ) ^ e ≤ d)

/-- **Panraksa's Unbounded Bernoulli Irregularity Threshold Question (`arXiv:2610.15262v2`, §9)**:
Is the Bernoulli admissibility threshold `r_p = admissibleThreshold p (bernoulliIrregularIndices p)`
(equivalently `e(p) - p` under Vandiver's conjecture) unbounded as `p` ranges over primes `p ≥ 7`,
as predicted by Siegel's Poisson independence heuristic? -/
@[open_question, search_keys "2610.15262" "Panraksa" "admissible" "irregular primes" "Bernoulli numbers" "unbounded"]
def PanraksaUnboundedIrregularityThresholdQuestion : Prop :=
  ∀ B : ℕ, ∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧
    B < admissibleThreshold p (bernoulliIrregularIndices p)

/-- **Higher-Rank Sub-Transfer Full-Tail Question for `C_p^3` (`arXiv:2610.15262v2`, §9;
`arXiv:2609.21224v1`, Theorem 2.3 & Theorem 5.1(iii))**:
For every prime `p ≥ 5`, does `S(C_p^3)` admit a full-tail exponent strictly smaller than the
Bernoulli cyclotomic-transfer upper bound `2 p^2 + p + 3 + 2 r_p` (where Panraksa's rank-2
full-tail exponent satisfies `e(p) = p + 3 + 2 r^u ≤ p + 3 + 2 r_p`)? (At `p = 3`,
Mossinghoff–Pinner proved `e(C_3^3) ≤ 20 < 24`.) -/
@[open_question, search_keys "2609.21224" "2610.15262" "Mossinghoff" "Pinner" "Panraksa" "higher rank" "integer group determinants"]
def PanraksaRank3SubquadraticFullTailQuestion : Prop :=
  ∀ (p : ℕ) [NeZero p], p.Prime → 5 ≤ p →
    ∃ e : ℕ, e < 2 * p ^ 2 + p + 3 + 2 * admissibleThreshold p (bernoulliIrregularIndices p) ∧
      ∀ k : ℤ, ((p : ℤ) ^ e * k) ∈ groupDetSet (ElemAbelianGroup p 3)

#frontier

end TruthMines.VandiverBernoulliGroupDeterminants
