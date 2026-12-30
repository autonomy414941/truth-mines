module

public import TruthMines.Core.GroupTheory.AugmentationTransferArithmetic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.NumberTheory.Bernoulli

/-!
# Statement: Bernoulli Irregularity and Elementary Abelian Integer Group Determinants

Defines integer group matrices, group determinants, elementary abelian `p`-groups, Panraksa's
Bernoulli irregular indices and admissibility threshold, and states the coupled Raabe refinement
and higher-rank full-tail bounds together with the open Section 9 frontier questions.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.VandiverBernoulliGroupDeterminants

/-- The `|G| × |G|` integer group matrix `M_G(v)_{g, h} = v(g - h)` of `v : G → ℤ`. -/
abbrev groupMatrix {G : Type*} [AddGroup G] (v : G → ℤ) : Matrix G G ℤ :=
  Matrix.circulant v

/-- The integer group determinant `Θ_G(v) = det(v(g - h))_{g, h ∈ G}`. -/
abbrev groupDet {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G] (v : G → ℤ) : ℤ :=
  (groupMatrix v).det

/-- The set `S(G) = {Θ_G(v) : v ∈ ℤ^G}` of integer group determinants of `G`. -/
def groupDetSet (G : Type*) [AddGroup G] [Fintype G] [DecidableEq G] : Set ℤ :=
  Set.range (groupDet (G := G))

/-- The rank-`n` elementary abelian `p`-group `C_p^n = (Fin n → ZMod p)`. -/
abbrev ElemAbelianGroup (p n : ℕ) : Type := Fin n → ZMod p

/-- Inductive higher-rank full-tail exponent `E_{m+2} = p^m * e₂ + 2 * ((p^m - 1) / (p - 1))`
obtained after `m` augmentation-matched transfer steps starting from rank-2 exponent `e₂`. -/
abbrev higherRankTransferExponent (p e₂ m : ℕ) : ℕ :=
  TruthMines.Core.GroupTheory.augmentationTransferExponent p e₂ m

/-- Set of Bernoulli irregular indices `I_p = {1 ≤ i ≤ (p - 3)/2 : p ∣ num(B_{2i})}` for an
odd prime `p`. -/
def bernoulliIrregularIndices (p : ℕ) : Finset ℕ :=
  (Finset.Icc 1 ((p - 3) / 2)).filter (fun i => (p : ℤ) ∣ (_root_.bernoulli (2 * i)).num)

/-- Panraksa's admissibility predicate (`arXiv:2610.15262v2`, §1): `r ≥ 1` is admissible for
`I ⊆ {1, ..., (p - 3)/2}` iff `(2r + 1) i > r (p - 1)` for every `i ∈ I` with `r ∣ i`. -/
def IsAdmissibleExponent (p : ℕ) (I : Finset ℕ) (r : ℕ) : Prop :=
  1 ≤ r ∧ ∀ i ∈ I, r ∣ i → r * (p - 1) < (2 * r + 1) * i

instance instDecidableIsAdmissibleExponent (p : ℕ) (I : Finset ℕ) (r : ℕ) :
    Decidable (IsAdmissibleExponent p I r) := by
  unfold IsAdmissibleExponent
  infer_instance

/-- Panraksa's least admissible exponent `r(I) = min {r ≥ 1 : IsAdmissibleExponent p I r}`,
defined constructively with fallback `(p - 3) / 2 + 1` when `I` contains out-of-range indices. -/
def admissibleThreshold (p : ℕ) (I : Finset ℕ) : ℕ :=
  if h : ∃ r, r ≤ (p - 3) / 2 + 1 ∧ IsAdmissibleExponent p I r then
    Nat.find h
  else
    (p - 3) / 2 + 1

/-- Number of Bernoulli irregular indices of `p` in the lower quarter `{1, ..., (p - 3)/4}`. -/
def lowerQuarterIrregularCount (p : ℕ) : ℕ :=
  ((bernoulliIrregularIndices p).filter (fun i => i ≤ (p - 3) / 4)).card

/-- Full-tail exponent `9 * 5^{n - 2} + (5^{n - 2} - 1) / 2` for `C_5^n` (`n ≥ 3`). -/
def prime5HigherRankExponent (n : ℕ) : ℕ :=
  9 * 5 ^ (n - 2) + (5 ^ (n - 2) - 1) / 2

/-- Augmentation-matched higher-rank full-tail exponent for `C_p^n` (`p ≥ 7`, `n ≥ 3`):
`E_n(p) = p^{n - 2} (p + 3 + 2 r_p) + 2 · (p^{n - 2} - 1) / (p - 1)`. -/
def panraksaHigherRankExponent (p n : ℕ) : ℕ :=
  p ^ (n - 2) * (p + 3 + 2 * admissibleThreshold p (bernoulliIrregularIndices p)) +
    2 * ((p ^ (n - 2) - 1) / (p - 1))

/-- Prior cyclotomic-transfer higher-rank full-tail benchmark (`Mossinghoff–Pinner Theorem 2.3`
applied inductively to Panraksa's rank-2 bound `p + 3 + 2 r_p`):
`2 p^2 · (p^{n - 2} - 1) / (p - 1) + p + 3 + 2 r_p = 2 (p^{n - 1} + ⋯ + p^2) + p + 3 + 2 r_p`. -/
def cyclotomicTransferHigherRankExponent (p n : ℕ) : ℕ :=
  2 * p ^ 2 * ((p ^ (n - 2) - 1) / (p - 1)) +
    (p + 3 + 2 * admissibleThreshold p (bernoulliIrregularIndices p))

/-- One-step Raabe degree-drop refinement `r_p ≤ ⌊(3k - s)/2⌋` of Panraksa's Lemma 4.9 threshold
`R_0 = ⌈3k/2⌉` (`k = ⌊(p - 3)/4⌋`, `s = |I_p ∩ {1, ..., k}|`), lowering `p + 3 + 2 R_0` by at
least `2` for all primes `p ≥ 17` with `p ≡ 1, 7 (mod 8)` and bounding
`p + 3 + 2 r(I_unit) ≤ p + 3 + 2 ⌊(3k - s)/2⌋ ≤ ⌊(7p + 3)/4⌋ - s` for all primes `p ≥ 11`. -/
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

/-- **Higher-Rank Sub-Transfer Full-Tail Question for `C_p^3` (`arXiv:2610.15262v2`, §9;
`arXiv:2609.21224v1`, Theorem 2.3 & Theorem 5.1(iii))**:
For every prime `p ≥ 5`, does `S(C_p^3)` admit a full-tail exponent strictly smaller than the
Bernoulli cyclotomic-transfer upper bound `2 p^2 + p + 3 + 2 r_p` (where Panraksa's rank-2
full-tail exponent satisfies `e(p) = p + 3 + 2 r^u ≤ p + 3 + 2 r_p`)? (At `p = 3`,
Mossinghoff–Pinner proved `e(C_3^3) ≤ 20 < 24`.) -/
def PanraksaRank3SubquadraticFullTailQuestion : Prop :=
  ∀ (p : ℕ) [NeZero p], p.Prime → 5 ≤ p →
    ∃ e : ℕ, e < 2 * p ^ 2 + p + 3 + 2 * admissibleThreshold p (bernoulliIrregularIndices p) ∧
      ∀ k : ℤ, ((p : ℤ) ^ e * k) ∈ groupDetSet (ElemAbelianGroup p 3)

/-- **Kummer–Vandiver Full-Tail Group Determinant Conjecture (`Panraksa Theorem A(d)`)**:
Does the exact full-tail exponent of the integer group determinant set `S(C_p × C_p)` equal
`p + 3 + 2 * r(I_p)` (governed purely by the Bernoulli irregular pairs of `p`) for every prime
`p ≥ 7`? By Panraksa's Theorem A(d), this holds whenever `p ∤ h_p^+` (Vandiver's conjecture,
verified for `p < 2^{31}` by Hart–Harvey–Ong), and unconditionally holds whenever all irregular
indices of `p` lie in the upper third `((p - 1)/3, (p - 3)/2]`. -/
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
def PanraksaLeastDivisibleDeterminantConjecture : Prop :=
  ∀ (p : ℕ) [NeZero p], p.Prime → 11 ≤ p →
    ∃ e : ℕ, 1 ≤ e ∧
      (∀ k : ℤ, ((p : ℤ) ^ e * k) ∈ groupDetSet (ElemAbelianGroup p 2)) ∧
      (∀ d ∈ groupDetSet (ElemAbelianGroup p 2), 0 < d → (p : ℤ) ∣ d → (p : ℤ) ^ e ≤ d)

/-- **Panraksa's Unbounded Bernoulli Irregularity Threshold Question (`arXiv:2610.15262v2`, §9)**:
Is the Bernoulli admissibility threshold `r_p = admissibleThreshold p (bernoulliIrregularIndices p)`
(equivalently `e(p) - p` under Vandiver's conjecture) unbounded as `p` ranges over primes `p ≥ 7`,
as predicted by Siegel's Poisson independence heuristic? -/
def PanraksaUnboundedIrregularityThresholdQuestion : Prop :=
  ∀ B : ℕ, ∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧
    B < admissibleThreshold p (bernoulliIrregularIndices p)

end TruthMines.VandiverBernoulliGroupDeterminants

namespace TruthMines.Results.VandiverBernoulliGroupDeterminants.Claim

open TruthMines.VandiverBernoulliGroupDeterminants

/-- One-step Raabe degree-drop refinement of Panraksa's Lemma 4.9 threshold. -/
def panraksaCoupledRaabeThresholdRefinementTheorem : Prop :=
  PanraksaCoupledRaabeThresholdRefinementTheorem

/-- Unconditional settlement across all primes `p ≥ 5` of the rank-3 sub-transfer full-tail
question for `C_p^3`. -/
def panraksaRank3SubquadraticFullTailQuestion : Prop :=
  PanraksaRank3SubquadraticFullTailQuestion

/-- Higher-rank full-tail theorem for `C_5^n` (`n ≥ 3`). -/
def higher_rank_full_tail_prime_5 : Prop :=
  ∀ {n : ℕ} (_hn : 3 ≤ n) (k : ℤ),
    ((5 : ℤ) ^ prime5HigherRankExponent n * k) ∈ groupDetSet (ElemAbelianGroup 5 n)

/-- Universal higher-rank full-tail theorem for `C_p^n` (`p ≥ 7`, `n ≥ 3`). -/
def higher_rank_full_tail_ge_7 : Prop :=
  ∀ {p n : ℕ} [NeZero p] (_hp : p.Prime) (_hp7 : 7 ≤ p) (_hn : 3 ≤ n) (k : ℤ),
    ((p : ℤ) ^ panraksaHigherRankExponent p n * k) ∈ groupDetSet (ElemAbelianGroup p n)

/-- Strict sub-transfer improvement across all primes `p ≥ 7` and all ranks `n ≥ 3`. -/
def panraksaHigherRankExponent_lt_cyclotomicTransfer : Prop :=
  ∀ {p n : ℕ} (_hp : p.Prime) (_hp7 : 7 ≤ p) (_hn : 3 ≤ n),
    panraksaHigherRankExponent p n + (2 * p - 2) * ((p ^ (n - 2) - 1) / (p - 1)) ≤
      cyclotomicTransferHigherRankExponent p n ∧
    panraksaHigherRankExponent p n < cyclotomicTransferHigherRankExponent p n

end TruthMines.Results.VandiverBernoulliGroupDeterminants.Claim
