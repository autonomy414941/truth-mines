import TruthMines.Frontier
import TruthMines.SubspaceMultiCenterPadeBarriers.EffectiveSubspaceWeakAbc
import TruthMines.SubspaceMultiCenterPadeBarriers.SinglePointGaloisSiegelBarrier
import TruthMines.SubspaceMultiCenterPadeBarriers.MultiCenterPadeCuspBarrier
import TruthMines.SubspaceMultiCenterPadeBarriers.TowerAndStepanovCotangent
import TruthMines.SubspaceMultiCenterPadeBarriers.MultivariateIndexConcentration

/-!
# Named Questions and Frontier for Subspace, Single-Approximation Roth, and Multi-Center Padé Mechanisms

Registers the machine-checked reductions and structural obstructions for the non-geometric Diophantine
approximation block (Alpöge's December 7, 2026 statements `EffectiveSubspace.lean`, `EffectiveRoth.lean`,
and multi-center `{0, 1, ∞}` Hermite–Padé mechanisms).
-/

set_option autoImplicit false

namespace TruthMines.SubspaceMultiCenterPadeBarriers

open TruthMines.NumberFieldSubexponentialAbc
open scoped Polynomial

/-- **Uniform Number-Field Linear Weak `abc` Deduction from `EffectiveSubspaceStatement`**:
Alpöge's `EffectiveSubspaceStatement` at `n = 0` unconditionally implies the linear weak `abc` height
bound `absoluteLogHeight z ≤ singleBound 2 3 [K : ℚ] 0 * (1 + log |discr K| + [K : ℚ] * logarithmicRadical z)`
for every algebraic number field `K` and every `z ∈ K \ {0, 1}`. -/
@[open_question, search_keys "EffectiveSubspace" "Alpoge 41 statements" "weak abc" "number field"]
def EffectiveSubspaceImpliesNumberFieldLinearWeakAbc : Prop :=
  EffectiveSubspaceStatement →
    ∀ (K : Type) [Field K] [NumberField K] (z : K), z ≠ 0 → z ≠ 1 →
      absoluteLogHeight z ≤
        (singleBound 2 3 (Module.finrank ℚ K) 0 : ℝ) *
          (1 + Real.log |(NumberField.discr K : ℝ)| +
            (Module.finrank ℚ K : ℝ) * logarithmicRadical z)

theorem effectiveSubspaceImpliesNumberFieldLinearWeakAbc_proved :
    EffectiveSubspaceImpliesNumberFieldLinearWeakAbc :=
  fun hSub K _ _ _z hz0 hz1 =>
    effectiveSubspace_implies_numberField_linear_weak_abc hSub 0 K hz0 hz1

/-- **Single-Point Galois–Liouville Jet Exponent Obstruction for `EffectiveRoth`**:
Every integer polynomial jet `G ∈ ℤ[X]` of degree `≤ D_rem` vanishing to order `≥ M_rem ≥ 1` at a real
root `α` of an irreducible `f ∈ ℚ[X]` and non-vanishing at `p / q` (`q ≥ 1`) satisfies
`f.natDegree * M_rem ≤ D_rem` and `(f.natDegree : ℝ) ≤ (D_rem : ℝ) / (M_rem : ℝ)`. -/
@[open_question, search_keys "EffectiveRoth" "Galois conjugate barrier" "single approximation" "Siegel Wronskian"]
def SinglePointGaloisJetExponentBarrier : Prop :=
  ∀ (f : ℚ[X]), Irreducible f →
    ∀ (α : ℝ), Polynomial.aeval α f = 0 →
      ∀ (G : ℤ[X]) (D_rem M_rem : ℕ), 1 ≤ M_rem → G.natDegree ≤ D_rem →
        M_rem ≤ (G.map (Int.castRingHom ℝ)).rootMultiplicity α →
        ∀ (p : ℤ) (q : ℕ), 1 ≤ q →
          Polynomial.aeval ((p : ℝ) / (q : ℝ)) G ≠ 0 →
          f.natDegree * M_rem ≤ D_rem ∧ (f.natDegree : ℝ) ≤ (D_rem : ℝ) / (M_rem : ℝ)

theorem singlePointGaloisJetExponentBarrier_proved : SinglePointGaloisJetExponentBarrier :=
  fun _ hf _ hα _ _ _ hM hdeg hmult _ _ hq hne =>
    single_point_galois_jet_exponent_barrier hf hα hM hdeg hmult hq hne

/-- **Conditional Multi-Center Numerical Saddle-Point `Ω(W / log W)` Inequality**:
Under the numerical hypotheses of partitioned valuation gains (`∑ j, G j ≤ G_net`), additive
exponential row budgets (`∑ j, (α j / 4) * exp (α j * m / 3) ≤ rowRatio`), and balance inequality
`(t + G_net) / (m + 1) + c₀ * rowRatio ≤ ∑ j, α j * G j`, one has
`min (1 / 6) (c₀ / 4) * (W / Real.log W) ≤ G_net`. -/
@[open_question, search_keys "multi-center Pade" "Hermite Pade" "abc conjecture" "cusp disjointness"]
def MultiCenterHermitePadeSaddlePointBarrier : Prop :=
  ∀ (c₀ W t G_net rowRatio : ℝ), 0 < c₀ → 16 ≤ W → 0 ≤ t → 0 < G_net → W ≤ t + G_net →
    ∀ (k m : ℕ), 1 ≤ k → 1 ≤ m →
      ∀ (α G : Fin k → ℝ),
        (∀ j : Fin k, 0 < α j) → (∀ j : Fin k, α j ≤ 1) →
        (∀ j : Fin k, 0 ≤ G j) → ∑ j : Fin k, G j ≤ G_net →
        ∑ j : Fin k, (α j / 4) * Real.exp (α j * (m : ℝ) / 3) ≤ rowRatio →
        (t + G_net) / ((m : ℝ) + 1) + c₀ * rowRatio ≤ ∑ j : Fin k, α j * G j →
        min (1 / 6 : ℝ) (c₀ / 4) * (W / Real.log W) ≤ G_net

theorem multiCenterHermitePadeSaddlePointBarrier_proved :
    MultiCenterHermitePadeSaddlePointBarrier :=
  fun _ _ _ _ _ hc₀ hW ht hG hW_tot _ _ hk hm α G hα_pos hα_le1 hG_nn hG_sum hrow hcontra =>
    multicenter_hermite_pade_saddle_point_barrier hc₀ hW ht hG hW_tot hk hm α G
      hα_pos hα_le1 hG_nn hG_sum hrow hcontra

/-- **Open Frontier — Alpöge's Single-Threshold Polynomial-Exponent `EffectiveRoth` (`2026-12-07`)**:
Does `EffectiveRothStatement` (for `f : ℤ[X]` with `2 ≤ f.natDegree` and
`Irreducible (f.map (Int.castRingHom ℚ))`) hold unconditionally with single-exponential threshold
`rothExplicitThreshold f.natDegree n = 2 ^ (2^64 * (n+1)^6 * (log₂(deg(f)*(n+1)) + 2)^5)`? -/
@[open_question, search_keys "EffectiveRoth" "Alpoge 2026" "Diophantine approximation" "effective Roth theorem"]
def AlpogeEffectiveRothQuestion : Prop :=
  EffectiveRothStatement

/-- **Open Frontier — Alpöge's Base-Field Linear-`T` `EffectiveSubspace` (`2026-12-07`)**:
Does `EffectiveSubspaceStatement` hold unconditionally over every number field `K` with linear
dependence on `∑_{v ∈ T} log N(v)` and `T`-independent hyperplane height bound
`4 ^ r * (r + 1) ^ 2 * (1 + listHeight L)`? -/
@[open_question, search_keys "EffectiveSubspace" "Alpoge 2026" "Subspace Theorem" "effective Diophantine"]
def AlpogeEffectiveSubspaceQuestion : Prop :=
  EffectiveSubspaceStatement

/-- **Exact Height-6 / Height-9 Tower Lower Bounds for Alpöge's `constantZero` and Schmidt–Roth Block**:
Proves `tower 6 (k + 4) ≤ constantZero k` (`k ≥ 1`) and
`tower 9 (N * (t + 1)) ≤ kappa31 constantZero blockSize (kappa16 N q d t)` (`N ≥ 1`), together with
`G^[b] b ≤ jump G b` for monotone advancing `G`. -/
@[open_question, search_keys "FueterPolyaConjecture" "EffectiveFaltingsCosets" "height-9 tower" "Ackermann jump"]
def AlpogeSubspaceTowerNineAnatomy : Prop :=
  (∀ k : ℕ, 1 ≤ k → tower 6 (k + 4) ≤ constantZero k) ∧
  (∀ N q d t : ℕ, 1 ≤ N →
    tower 9 (N * (t + 1)) ≤ kappa31 constantZero blockSize (kappa16 N q d t)) ∧
  (∀ (G : ℕ → ℕ), Monotone G → (∀ x, x ≤ G x) → ∀ b : ℕ, G^[b] b ≤ jump G b)

theorem alpogeSubspaceTowerNineAnatomy_proved : AlpogeSubspaceTowerNineAnatomy :=
  ⟨fun _ hk => tower_six_le_constantZero hk,
   fun _ _ _ _ hN => tower_nine_le_subspace_composition hN,
   fun _ hmono hge b => iterate_self_le_jump hmono hge b⟩

/-- **Logarithmic-in-Degree Variable Threshold for Multivariate Roth–Dyson Index Concentration**:
While single-variable (`m = 1`) polynomial jets over `ℚ` require `D ≥ e * M`, across `m` variables
any `m > (2 * log e) / (1 / 2 - ϑ) ^ 2` guarantees `e * #(subthresholdBox m D ϑ) < (D + 1) ^ m`. -/
@[open_question, search_keys "EffectiveRoth" "Dyson index concentration" "polylogarithmic degree" "Siegel lemma"]
def MultivariateRothLogDegreeThreshold : Prop :=
  ∀ (e m D : ℕ), 1 ≤ e → 1 ≤ D →
    ∀ (ϑ : ℝ), 0 ≤ ϑ → ϑ < 1 / 2 →
      (2 * Real.log (e : ℝ)) / (1 / 2 - ϑ) ^ 2 < (m : ℝ) →
      (e : ℝ) * ((subthresholdBox m D ϑ).card : ℝ) < ((D : ℝ) + 1) ^ m

theorem multivariateRothLogDegreeThreshold_proved : MultivariateRothLogDegreeThreshold :=
  fun _ _ _ he hD _ hϑ0 hϑ_half hm =>
    multivariate_siegel_beats_galois_degree he hD hϑ0 hϑ_half hm

end TruthMines.SubspaceMultiCenterPadeBarriers
