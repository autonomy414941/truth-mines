import TruthMines.Frontier
import TruthMines.UnionClosedProtocolCeiling.ProtocolReductionAndKernel

/-!
# Frontier Questions: Universal Ceiling of `C_3(P)` Coupling Protocols for Frankl's Conjecture

This module registers the three settled theorems of `TruthMines.UnionClosedProtocolCeiling` —
resolving the unrelaxed `C_3(P)` protocol ceiling question left open by Sadhu (*Zenodo 22225967*,
2026), sharpening Costa and Sadhu's mean-constrained product ceiling (*`arXiv:2610.02295v1`*,
Proposition 7.2) from `0.40036117239...` to the exact optimal constant
`liuCeilingConst = 0.38288525996679779...` with an exact zero-penalty finite-family converse, and
proving global analytic log-supermodularity of the parameterized Example-Five kernel across
`0 ≤ τ ≤ 1 / 2` — alongside **Frankl's Union-Closed Sets Conjecture (1979)** as the open target.
-/

set_option autoImplicit false

namespace TruthMines.UnionClosedProtocolCeiling

open Set

/-! ## Settled questions -/

/-- **Universal Multi-Arity and Unrelaxed `C_3^{fin}(P)` Protocol Ceiling Theorem.**

Resolves the unrelaxed `C_3(P)` ceiling question explicitly left open by Sadhu (*Zenodo 22225967*,
1 Sep 2026, Abstract & p. 2 Remark) and extends it simultaneously to arbitrary finite mixtures of
`k`-tuple independent union protocols across all arities `k ≥ 2`: even when replacing the rank-one
product relaxation by Liu's exact unrelaxed infimum over two-component finite `C_3^{fin}(P)`
couplings and restricting only to finitely supported probability laws of **exact mean
`P.mean = m`**, any certified threshold `1 - m` with `γ ≥ 1` satisfies
`1 - m ≤ liuCeilingConst < 38288526 / 100000000` (and strictly `1 - m < liuCeilingConst` whenever
`1 < γ`), where `3828852599 / 10000000000 < liuCeilingConst < 38288526 / 100000000`. -/
@[open_question, search_keys "2306.08824" "2609.08291" "2610.02295" "22225967" "conditionally IID coupling" "product relaxation" "union-closed sets conjecture"]
def UniversalUnrelaxedCThreeMultiArityCeiling : Prop :=
  ((3828852599 : ℝ) / 10000000000 < liuCeilingConst ∧
    liuCeilingConst < (38288526 : ℝ) / 100000000) ∧
  ∀ (arities : Finset ℕ), (∀ k ∈ arities, 2 ≤ k) →
  ∀ (wInd : ℕ → ℝ), (∀ k ∈ arities, 0 ≤ wInd k) →
  ∀ (N : ℕ) (wProt : Fin N → ℝ), (∀ j : Fin N, 0 ≤ wProt j) →
  (∑ k ∈ arities, wInd k) + (∑ j : Fin N, wProt j) = 1 →
  ∀ (Π : Fin N → BernoulliProtocol) {m γ : ℝ},
    0 < m → m < 1 → 1 ≤ γ →
    (∀ {n : ℕ} (P : FiniteProbLaw n), P.mean = m →
      ∀ (ρ : Fin N → FiniteCThreeDecomposition P),
        γ * P.expectedEntropy ≤
          (∑ k ∈ arities, wInd k * P.indepTupleEntropy k) +
            (∑ j : Fin N, wProt j * (ρ j).integral (Π j).kernel)) →
    (1 - m ≤ liuCeilingConst ∧ (1 < γ → 1 - m < liuCeilingConst))

/-- Proof of `UniversalUnrelaxedCThreeMultiArityCeiling`. -/
theorem universalUnrelaxedCThreeMultiArityCeiling_proved :
    UniversalUnrelaxedCThreeMultiArityCeiling := by
  refine ⟨liuCeilingConst_enclosure, ?_⟩
  intro arities harities wInd hwInd N wProt hwProt hsum Π m γ hm0 hm1 hγ1 hcrit
  have h := liu_c_three_multi_arity_ceiling arities harities wInd hwInd N wProt hwProt
    hsum Π hm0 hm1 hγ1 hcrit
  exact ⟨h.1.2, fun hγ_gt => (h.2 hγ_gt).2⟩

/-- **Sharp Closure of Costa–Sadhu Proposition 7.2 (`arXiv:2610.02295v1`, Section 7.2) and
Two-Sided Finite-Family Equivalence for Parameterized Example-Five Mixtures.**

Sharpens Costa and Sadhu's mean-constrained product ceiling (`1 - m < 0.40036117239...` in
Proposition 7.2) all the way down to the exact optimal constant
`liuCeilingConst = 0.38288525996679779... < 38288526 / 100000000`, and proves the exact zero-penalty
converse direction on arbitrary finite union-closed families `ℱ` (`2 ≤ ℱ.card`) for convex
combinations of independent sampling and parameterized Example-Five protocols (`0 ≤ τ j ≤ 1 / 2`). -/
@[open_question, search_keys "2610.02295" "22225967" "Costa" "Sadhu" "0.382885" "0.400361" "Proposition 7.2"]
def SharpMeanConstrainedProtocolDuality : Prop :=
  (∀ (wZero : ℝ), 0 ≤ wZero →
    ∀ (N : ℕ) (wProt : Fin N → ℝ), (∀ j : Fin N, 0 ≤ wProt j) →
    wZero + (∑ j : Fin N, wProt j) = 1 →
    ∀ (Π : Fin N → BernoulliProtocol) (ψ : Fin N → ℝ → ℝ),
      (∀ j : Fin N, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
        ψ j x * ψ j y ≤ (Π j).kernel x y) →
    ∀ {m γ : ℝ}, 0 < m → m < 1 → 1 < γ →
      (∀ {n : ℕ} (P : FiniteProbLaw n), m ≤ P.mean →
        γ * P.expectedEntropy ≤
          wZero * (∑ i : Fin n, ∑ i' : Fin n,
            P.w i * P.w i' * binEntropy (P.val i * P.val i')) +
          ∑ j : Fin N, wProt j * (∑ i : Fin n, P.w i * ψ j (P.val i)) ^ 2) →
      1 - m < liuCeilingConst ∧ 1 - m < (38288526 : ℝ) / 100000000) ∧
  (∀ (wZero : ℝ), 0 ≤ wZero →
    ∀ (N : ℕ) (wProt : Fin N → ℝ), (∀ j : Fin N, 0 ≤ wProt j) →
    wZero + (∑ j : Fin N, wProt j) = 1 →
    ∀ (τ : Fin N → ℝ), (∀ j : Fin N, 0 ≤ τ j) → (∀ j : Fin N, τ j ≤ 1 / 2) →
    ∀ {m γ : ℝ}, 0 < m → m < 1 → 1 < γ →
      (∀ {n : ℕ} (P : FiniteProbLaw n), m ≤ P.mean →
        γ * P.expectedEntropy ≤
          wZero * (∑ i : Fin n, ∑ i' : Fin n,
            P.w i * P.w i' * binEntropy (P.val i * P.val i')) +
          ∑ j : Fin N, wProt j *
            (∑ i : Fin n, P.w i *
              Real.sqrt (binEntropy (exampleFiveProb (τ j) (P.val i) (P.val i)))) ^ 2) →
    ∀ (α : Type) [DecidableEq α] (ℱ : Finset (Finset α)),
      2 ≤ ℱ.card → IsUnionClosed ℱ →
      ∃ a ∈ ℱ.biUnion id, 1 - m ≤ elemFreq ℱ a)

/-- Proof of `SharpMeanConstrainedProtocolDuality`. -/
theorem sharpMeanConstrainedProtocolDuality_proved :
    SharpMeanConstrainedProtocolDuality := by
  refine ⟨?_, ?_⟩
  · intro wZero hwZero N wProt hwProt hsum Π ψ hminor m γ hm0 hm1 hγ_gt hcrit
    exact costa_sadhu_mean_constrained_product_sharp wZero hwZero N wProt hwProt hsum
      Π ψ hminor hm0 hm1 hγ_gt hcrit
  · intro wZero hwZero N wProt hwProt hsum τ hτ0 hτhalf m γ hm0 hm1 hγ_gt hcrit α _ ℱ hcard huc
    exact (exists_freq_ge_of_mean_constrained_criterion wZero hwZero N wProt hwProt hsum
      τ hτ0 hτhalf hm0 hm1 hγ_gt hcrit hcard huc).1

/-- **Global Analytic Log-Supermodularity of the Parameterized Example-Five Entropy Kernel Across
`0 ≤ τ ≤ 1 / 2`, Including the Ceiling-Tangency Parameter `liuTangencyTau ∈ (0, 1 / 2)`.** -/
@[open_question, search_keys "2306.08824" "2610.02295" "23322347" "log-supermodular" "Example 5" "union-closed"]
def ExampleFiveKernelGlobalLogSupermodularity : Prop :=
  (0 < liuTangencyTau ∧ liuTangencyTau < 1 / 2) ∧
  ∀ {τ x y : ℝ}, 0 ≤ τ → τ ≤ 1 / 2 →
    x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 →
    binEntropy (exampleFiveProb τ x x) * binEntropy (exampleFiveProb τ y y) ≤
      (binEntropy (exampleFiveProb τ x y)) ^ 2

/-- Proof of `ExampleFiveKernelGlobalLogSupermodularity`. -/
theorem exampleFiveKernelGlobalLogSupermodularity_proved :
    ExampleFiveKernelGlobalLogSupermodularity :=
  ⟨liuTangencyTau_mem_Ioo, fun hτ0 hτhalf hx hy =>
    binEntropy_exampleFiveProb_sq_ge hτ0 hτhalf hx hy⟩

/-! ## Open questions -/

/-- **Frankl's Union-Closed Sets Conjecture (1979).**

Every finite union-closed family `ℱ` of sets with `2 ≤ ℱ.card` (equivalently, containing at least
one nonempty set) has a ground element `a ∈ ℱ.biUnion id` belonging to at least half (`1 / 2`) of
the members of `ℱ`. -/
@[open_question, search_keys "Frankl union-closed sets conjecture" "union-closed family" "2211.09055" "2306.08824" "2610.02295"]
def FranklUnionClosedSetsConjecture : Prop :=
  ∀ (α : Type) [DecidableEq α] (ℱ : Finset (Finset α)),
    2 ≤ ℱ.card → IsUnionClosed ℱ →
      ∃ a ∈ ℱ.biUnion id, (1 : ℝ) / 2 ≤ elemFreq ℱ a

end TruthMines.UnionClosedProtocolCeiling
