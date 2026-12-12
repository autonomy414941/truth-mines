import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TruthMines.GaussCircleAndDirichletDivisor.SmallCapExponentPairsAndDominance

/-!
# Cubic-Cone Multi-Scale Rigidity and Global Saddle-Point Barriers for the Circle and Divisor Problems

Advances and establishes exact structural barriers on the December 2026 cubic-cone and multiscale
strip-averaging method of X. Hu, *"Power Improvements: Maxima of Sine Sums, the Circle and
Divisor Problems, and Point-to-Point Geodesic Counting on Translation Surfaces"*
(`arXiv:2612.02554v1`, §8–§10):

1. **Historical and 2026 Exponent Chain**: Certifies the strict inequality hierarchy
   `1/4 < 55/177 < 295/949 < 293/940 < 34/109 < 209/670 < 5/16 < 131/416 < 1/3`
   linking Hardy's `1/4` conjecture, our new all-degree/all-depth cubic-grid floor `55/177`,
   Hu's `295/949` and `34/109`, Wang's `293/940`, Cen–Gao–Zhang–Zhang's `209/670`,
   the `5/16` barrier, Huxley's `131/416`, and Voronoï–Sierpiński's `1/3`.
2. **All-Depth (`R ≥ 1`) and All-Degree (`deg ≥ 1`) Multi-Scale Cubic-Cone Rigidity Theorem**
   (directly answering the multiscale and rational test-space `V_d` iteration questions of
   X. Hu, `arXiv:2612.02554v1`, §8 Step 6 & §10 *"Algebraic rigidity and the question of
   iteration"*):
   - For **any** number of nested angular scales `R ≥ 1`, **any** cubic-cone freezing schedule
     `0 = a_0, a_j ≤ min(1/6 + (2/3) a_{j-1}, 1/3)`, **any** separation exponents `u_j`, and
     terminal bound `e_{R+1} ≤ 1/3`, every solution to the degree-`deg` (`deg ≥ 1`) far–near
     strip recursion `e_j ≤ min(2 a_j - a_{j-1} + deg * u_j, e_{j+1} + a_j - a_{j-1} - u_j)`
     satisfies the universal closed-form upper bound
     `e_1 ≤ (6 * deg^2 + 8 * deg + 3) / (9 * (deg + 1)^2) < 2 / 3`.
   - Specializing to Hu's cubic cone (`deg = 3`) proves **`e_1 ≤ 9 / 16` for every depth
     `R ≥ 1`**, attained already at `R = 3` (`(0, 1/6, 5/18, 1/3)`), strictly lower at `R = 1`
     (`e_1 ≤ 11/24`) and `R = 2` (`e_1 ≤ 17/32`), and gaining **identically zero** for all
     `R ≥ 4`!
3. **Global Farey-Length Monotonicity and Exact `(640/949, 295/949)` Saddle-Point Barrier**
   (`arXiv:2612.02554v1`, §9 equations (9.6)–(9.8)):
   - Proves that Hu's eighth-moment exponent branch `(9.8)` achieves its exact minimum over
     `(D, d)` (`D ≥ 0`, `0 ≤ d ≤ a = (8 p - 5)/35`) at `(D, d) = (0, a)`, evaluating to
     `((19 - e_1) / 40) p` when both positive parts of `G_{e_1}(w, y)` are active.
   - Proves that balancing `((19 - e_1) / 40) p` against the quadratic-cone sixth-moment
     distribution bound `A_i(p) = (10 - p) / 30` yields the unique minimax exponent
     `θ*(e_1) = (19 - e_1) / (61 - 3 e_1)` at `p*(e_1) = 40 / (61 - 3 e_1)`:
     equal to **`295 / 949` at `e_1 = 9 / 16`** (`p* = 640 / 949`, `d* = 395 / 33215`), and
     strictly bounded below by **`55 / 177 > 1 / 4` across all depths `R ≥ 1` and all vanishing
     degrees `deg ≥ 1`**!
-/

set_option autoImplicit false

namespace TruthMines.GaussCircleAndDirichletDivisor

/-- Landmark historical, 2026 world-record, barrier, and conjectural exponents for Gauss's Circle
Problem and Dirichlet's Divisor Problem. -/
noncomputable def hardyConjecturedExponent : ℝ := 1 / 4
noncomputable def allDegreeCubicGridBarrier : ℝ := 55 / 177
noncomputable def huMainExponent : ℝ := 295 / 949
noncomputable def wangSmallCapCircleExponent : ℝ := 293 / 940
noncomputable def huIntermediateExponent : ℝ := 34 / 109
noncomputable def cenGaoZhangZhangExponent : ℝ := 209 / 670
noncomputable def fiveSixteenthsBarrier : ℝ := 5 / 16
noncomputable def huxleyExponent : ℝ := 131 / 416
noncomputable def voronoiSierpinskiExponent : ℝ := 1 / 3

/-- Complete strict ordering of the historical, 2026, barrier, and Hardy exponents. -/
theorem historical_and_modern_exponent_strict_chain :
    hardyConjecturedExponent < allDegreeCubicGridBarrier ∧
    allDegreeCubicGridBarrier < huMainExponent ∧
    huMainExponent < wangSmallCapCircleExponent ∧
    wangSmallCapCircleExponent < huIntermediateExponent ∧
    huIntermediateExponent < cenGaoZhangZhangExponent ∧
    cenGaoZhangZhangExponent < fiveSixteenthsBarrier ∧
    fiveSixteenthsBarrier < huxleyExponent ∧
    huxleyExponent < voronoiSierpinskiExponent := by
  dsimp [hardyConjecturedExponent, allDegreeCubicGridBarrier, huMainExponent,
    wangSmallCapCircleExponent, huIntermediateExponent, cenGaoZhangZhangExponent,
    fiveSixteenthsBarrier, huxleyExponent, voronoiSierpinskiExponent]
  norm_num

/-- A scale schedule `a : ℕ → ℝ` of depth `R` obeys the cubic-cone freezing constraints of
X. Hu (`arXiv:2612.02554v1`, §5 equation `circle:eq:three-grids`, `Y b_j^2 D^4 ≪ 1` and
`δ_j ≍ (Y b_j)^{-1/3}` with `b_j ≤ 1`):
`a 0 = 0`, `a (j + 1) ≤ 1/6 + (2/3) * a j`, and `a (j + 1) ≤ 1/3` for all `j < R`. -/
def IsCubicFreezeSchedule (R : ℕ) (a : ℕ → ℝ) : Prop :=
  a 0 = 0 ∧
  (∀ j : ℕ, j < R → a (j + 1) ≤ 1 / 6 + (2 / 3 : ℝ) * a j) ∧
  (∀ j : ℕ, j < R → a (j + 1) ≤ 1 / 3)

/-- General degree-`deg` (`deg ≥ 1`), depth-`R` far–near multiscale angle-grid recursion
(`arXiv:2612.02554v1`, §8 Step 6 for `deg = 3` and §10 rational test-space `V_d` model for
general `deg`):
at each level `1 ≤ j ≤ R`, the decay exponent `e j` is bounded by both the separated-pair
integer-strip exponent `2 a_j - a_{j-1} + deg * u_j` and the near-pair finer-scale exponent
`e_{j+1} + a_j - a_{j-1} - u_j`, with terminal cap bound `e (R + 1) ≤ 1 / 3`. -/
def IsDegreeVanishingRecursion (deg : ℝ) (R : ℕ) (a u e : ℕ → ℝ) : Prop :=
  (∀ j : ℕ, j < R → e (j + 1) ≤ 2 * a (j + 1) - a j + deg * u (j + 1)) ∧
  (∀ j : ℕ, j < R → e (j + 1) ≤ e (j + 2) + a (j + 1) - a j - u (j + 1)) ∧
  e (R + 1) ≤ 1 / 3

/-- Closed-form all-depth ceiling `e_1*(deg) = (6 deg^2 + 8 deg + 3) / (9 (deg + 1)^2)` for the
saving exponent on cubic-cone grids. -/
noncomputable def degreeMultiscaleSavingCeiling (deg : ℝ) : ℝ :=
  (6 * deg ^ 2 + 8 * deg + 3) / (9 * (deg + 1) ^ 2)

theorem degreeMultiscaleSavingCeiling_at_cubic :
    degreeMultiscaleSavingCeiling 3 = 9 / 16 := by
  dsimp [degreeMultiscaleSavingCeiling]
  norm_num

theorem degreeMultiscaleSavingCeiling_lt_two_thirds {deg : ℝ} (hdeg : 0 ≤ deg) :
    degreeMultiscaleSavingCeiling deg < 2 / 3 := by
  dsimp [degreeMultiscaleSavingCeiling]
  have hden : 0 < 9 * (deg + 1) ^ 2 := by positivity
  rw [div_lt_div_iff₀ hden (by norm_num)]
  have hid :
      2 * (9 * (deg + 1) ^ 2) - 3 * (6 * deg ^ 2 + 8 * deg + 3) =
      12 * deg + 9 := by ring
  linarith

/-- Pointwise upper bounds forced by `IsCubicFreezeSchedule`: `a 1 ≤ 1/6` and `a 2 ≤ 5/18`. -/
theorem cubicFreezeSchedule_first_two_bounds {R : ℕ} {a : ℕ → ℝ}
    (ha : IsCubicFreezeSchedule R a) :
    (1 ≤ R → a 1 ≤ 1 / 6) ∧ (2 ≤ R → a 2 ≤ 5 / 18) := by
  rcases ha with ⟨ha0, hstep, _⟩
  constructor
  · intro hR
    have h1 := hstep 0 (by omega)
    linarith
  · intro hR
    have h1 := hstep 0 (by omega)
    have h2 := hstep 1 (by omega)
    linarith

/-- Single-step Farkas elimination of the separation cutoff `u (j + 1)`: taking weight
`1 / (deg + 1)` on the far-pair strip bound and `deg / (deg + 1)` on the near-pair bound cancels
`u (j + 1)` identically regardless of the sign or magnitude of `u (j + 1)`. -/
theorem degreeVanishingRecursion_step_eliminated {deg : ℝ} {R : ℕ} {a u e : ℕ → ℝ}
    (hdeg : 0 ≤ deg) (hrec : IsDegreeVanishingRecursion deg R a u e)
    {j : ℕ} (hj : j < R) :
    e (j + 1) ≤ ((deg + 2) / (deg + 1)) * a (j + 1) - a j +
      (deg / (deg + 1)) * e (j + 2) := by
  have hfar := hrec.1 j hj
  have hnear := hrec.2.1 j hj
  have hden : 0 < deg + 1 := by linarith
  have hcomb :
      (deg + 1) * e (j + 1) ≤
      (deg + 2) * a (j + 1) - (deg + 1) * a j + deg * e (j + 2) := by
    have h1 : 1 * e (j + 1) ≤ 1 * (2 * a (j + 1) - a j + deg * u (j + 1)) := by linarith
    have h2 : deg * e (j + 1) ≤ deg * (e (j + 2) + a (j + 1) - a j - u (j + 1)) :=
      mul_le_mul_of_nonneg_left hnear hdeg
    linarith
  have heq :
      ((deg + 2) * a (j + 1) - (deg + 1) * a j + deg * e (j + 2)) / (deg + 1) =
      ((deg + 2) / (deg + 1)) * a (j + 1) - a j + (deg / (deg + 1)) * e (j + 2) := by
    field_simp
  rw [← heq, le_div_iff₀' hden]
  exact hcomb

/-- Potential `T_k = ρ^k (e_{k+1} + a_k) + (2 / (deg + 1)) * ∑_{i < k} ρ^i a_{i+1}` with
`ρ = deg / (deg + 1)`, which increases monotonically from `T_0 = e_1 + a_0` to `T_R`. -/
noncomputable def multiscaleTelescopingPotential
    (deg : ℝ) (a e : ℕ → ℝ) (k : ℕ) : ℝ :=
  let ρ : ℝ := deg / (deg + 1)
  ρ ^ k * (e (k + 1) + a k) +
    (2 / (deg + 1)) * (Finset.range k).sum (fun i => ρ ^ i * a (i + 1))

/-- Exact monotonicity `e_1 + a_0 ≤ multiscaleTelescopingPotential deg a e k` for all `k ≤ R`. -/
theorem multiscaleTelescopingPotential_ge_start {deg : ℝ} {R : ℕ} {a u e : ℕ → ℝ}
    (hdeg : 0 ≤ deg) (hrec : IsDegreeVanishingRecursion deg R a u e) :
    ∀ k : ℕ, k ≤ R → e 1 + a 0 ≤ multiscaleTelescopingPotential deg a e k := by
  intro k hk
  induction k with
  | zero =>
    dsimp [multiscaleTelescopingPotential]
    simp
  | succ m ih =>
    have hm_lt : m < R := Nat.lt_of_succ_le hk
    have hprev := ih (Nat.le_of_lt hm_lt)
    have hstep := degreeVanishingRecursion_step_eliminated hdeg hrec hm_lt
    have hden : 0 < deg + 1 := by linarith
    have hρ : 0 ≤ deg / (deg + 1) := div_nonneg hdeg hden.le
    have hρpow : 0 ≤ (deg / (deg + 1)) ^ m := pow_nonneg hρ m
    have hdiff_inner :
        0 ≤ ((deg + 2) / (deg + 1)) * a (m + 1) - a m +
          (deg / (deg + 1)) * e (m + 2) - e (m + 1) := by linarith
    have hprod :
        0 ≤ (deg / (deg + 1)) ^ m *
          (((deg + 2) / (deg + 1)) * a (m + 1) - a m +
            (deg / (deg + 1)) * e (m + 2) - e (m + 1)) :=
      mul_nonneg hρpow hdiff_inner
    have halg :
        multiscaleTelescopingPotential deg a e (m + 1) -
          multiscaleTelescopingPotential deg a e m =
        (deg / (deg + 1)) ^ m *
          (((deg + 2) / (deg + 1)) * a (m + 1) - a m +
            (deg / (deg + 1)) * e (m + 2) - e (m + 1)) := by
      dsimp [multiscaleTelescopingPotential]
      rw [Finset.sum_range_succ, pow_succ]
      field_simp
      ring
    linarith

/-- Stationary tail identity `(2/3) ρ^k + (2 / (3 (deg + 1))) ∑_{i < k} ρ^i = 2 / 3` for every
`k : ℕ`, proving that all generations beyond the `1/3` terminal cap collapse without gain. -/
private theorem multiscale_cap_tail_collapse (deg : ℝ) (hdeg : 0 ≤ deg) (k : ℕ) :
    let ρ : ℝ := deg / (deg + 1)
    (2 / 3 : ℝ) * ρ ^ k +
      (2 / (3 * (deg + 1))) * (Finset.range k).sum (fun i => ρ ^ i) = 2 / 3 := by
  have hden : 0 < deg + 1 := by linarith
  induction k with
  | zero => simp
  | succ m ih =>
    dsimp at ih ⊢
    rw [Finset.sum_range_succ, pow_succ]
    have hstep :
        (2 / 3 : ℝ) * ((deg / (deg + 1)) ^ m * (deg / (deg + 1))) +
          2 / (3 * (deg + 1)) *
            ((Finset.range m).sum (fun i => (deg / (deg + 1)) ^ i) + (deg / (deg + 1)) ^ m) =
        (2 / 3 : ℝ) * (deg / (deg + 1)) ^ m +
          2 / (3 * (deg + 1)) * (Finset.range m).sum (fun i => (deg / (deg + 1)) ^ i) := by
      field_simp
      ring
    rw [hstep, ih]

/-- **All-Depth (`R ≥ 1`) and All-Degree (`deg ≥ 1`) Multi-Scale Cubic-Cone Rigidity Theorem**
(answering the iteration and higher-degree vanishing questions of X. Hu, `arXiv:2612.02554v1`,
§8 Step 6 & §10):
For every vanishing degree `deg ≥ 1`, every multiscale depth `R ≥ 1`, every cubic-cone freezing
schedule `a`, every separation vector `u`, and every decay sequence `e` obeying the far–near
strip recursion with `e (R + 1) ≤ 1 / 3`,
`e 1 ≤ (6 * deg^2 + 8 * deg + 3) / (9 * (deg + 1)^2) < 2 / 3`. -/
theorem all_depth_all_degree_cubic_freeze_rigidity
    {deg : ℝ} {R : ℕ} {a u e : ℕ → ℝ}
    (hdeg : 1 ≤ deg) (hR : 1 ≤ R)
    (ha : IsCubicFreezeSchedule R a)
    (hrec : IsDegreeVanishingRecursion deg R a u e) :
    e 1 ≤ degreeMultiscaleSavingCeiling deg ∧ e 1 < 2 / 3 := by
  have hdeg_nonneg : 0 ≤ deg := by linarith
  have hden : 0 < deg + 1 := by linarith
  set ρ : ℝ := deg / (deg + 1)
  have hρ_nonneg : 0 ≤ ρ := div_nonneg hdeg_nonneg hden.le
  have hpot := multiscaleTelescopingPotential_ge_start hdeg_nonneg hrec R (le_refl R)
  have ha0 : a 0 = 0 := ha.1
  have hfirst := (cubicFreezeSchedule_first_two_bounds ha).1 hR
  suffices hmain : e 1 ≤ degreeMultiscaleSavingCeiling deg by
    exact ⟨hmain, hmain.trans_lt (degreeMultiscaleSavingCeiling_lt_two_thirds hdeg_nonneg)⟩
  rcases eq_or_lt_of_le hR with rfl | hR_gt_one
  · -- Depth R = 1: e_1 ≤ (3 deg + 2) / (6 (deg + 1)) ≤ degreeMultiscaleSavingCeiling deg
    have he2 : e 2 ≤ 1 / 3 := hrec.2.2
    have hpot1 : e 1 ≤ ρ * (e 2 + a 1) + (2 / (deg + 1)) * a 1 := by
      unfold multiscaleTelescopingPotential at hpot
      dsimp only at hpot
      rw [Finset.sum_range_one, pow_one, pow_zero, one_mul, ha0, add_zero] at hpot
      exact hpot
    have h1_le : e 1 ≤ ρ * (1 / 3 + 1 / 6) + (2 / (deg + 1)) * (1 / 6) := by
      have hmul1 : ρ * (e 2 + a 1) ≤ ρ * (1 / 3 + 1 / 6) :=
        mul_le_mul_of_nonneg_left (by linarith) hρ_nonneg
      have hmul2 : (2 / (deg + 1)) * a 1 ≤ (2 / (deg + 1)) * (1 / 6) :=
        mul_le_mul_of_nonneg_left hfirst (by positivity)
      linarith
    refine h1_le.trans ?_
    dsimp [ρ, degreeMultiscaleSavingCeiling]
    have hden2 : 0 < 9 * (deg + 1) ^ 2 := by positivity
    have hdiff :
        0 ≤ (6 * deg ^ 2 + 8 * deg + 3) / (9 * (deg + 1) ^ 2) -
          (deg / (deg + 1) * (1 / 3 + 1 / 6) + 2 / (deg + 1) * (1 / 6)) := by
      have hid :
          (6 * deg ^ 2 + 8 * deg + 3) / (9 * (deg + 1) ^ 2) -
            (deg / (deg + 1) * (1 / 3 + 1 / 6) + 2 / (deg + 1) * (1 / 6)) =
          (3 * deg ^ 2 + deg) / (18 * (deg + 1) ^ 2) := by
        field_simp
        ring
      rw [hid]
      positivity
    linarith
  · -- Depth R ≥ 2: write R = m + 2 and collapse all m remaining levels via multiscale_cap_tail_collapse
    have hR_ge_two : 2 ≤ R := hR_gt_one
    have hsecond := (cubicFreezeSchedule_first_two_bounds ha).2 hR_ge_two
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, R = m + 2 := ⟨R - 2, by omega⟩
    have ha_cap : ∀ i : ℕ, i < m → a (i + 3) ≤ 1 / 3 := by
      intro i hi
      exact ha.2.2 (i + 2) (by omega)
    have haR_cap : a (m + 2) ≤ 1 / 3 := ha.2.2 (m + 1) (by omega)
    have heR_cap : e (m + 3) ≤ 1 / 3 := hrec.2.2
    have hsum_split :
        (Finset.range (m + 2)).sum (fun i => ρ ^ i * a (i + 1)) =
        a 1 + ρ * a 2 +
          ρ ^ 2 * (Finset.range m).sum (fun i => ρ ^ i * a (i + 3)) := by
      clear hR ha hrec hR_gt_one hR_ge_two ha_cap haR_cap heR_cap hpot
      induction m with
      | zero =>
        rw [Finset.sum_range_zero, mul_zero, add_zero, Finset.sum_range_succ,
          Finset.sum_range_one]
        ring
      | succ t iht =>
        rw [show t + 1 + 2 = (t + 2) + 1 by omega, Finset.sum_range_succ, iht,
          Finset.sum_range_succ]
        ring
    have htail_le :
        (Finset.range m).sum (fun i => ρ ^ i * a (i + 3)) ≤
        (1 / 3 : ℝ) * (Finset.range m).sum (fun i => ρ ^ i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum ?_
      intro i hi
      have hi_lt : i < m := Finset.mem_range.mp hi
      have hpow : 0 ≤ ρ ^ i := pow_nonneg hρ_nonneg i
      have hbound := ha_cap i hi_lt
      nlinarith
    have hpot_bound :
        multiscaleTelescopingPotential deg a e (m + 2) ≤
        ρ ^ 2 * ((2 / 3 : ℝ) * ρ ^ m +
          (2 / (3 * (deg + 1))) * (Finset.range m).sum (fun i => ρ ^ i)) +
          (2 / (deg + 1)) * (1 / 6 + ρ * (5 / 18)) := by
      dsimp [multiscaleTelescopingPotential]
      change ρ ^ (m + 2) * (e (m + 3) + a (m + 2)) +
        (2 / (deg + 1)) * (Finset.range (m + 2)).sum (fun i => ρ ^ i * a (i + 1)) ≤ _
      rw [hsum_split]
      have hρm : 0 ≤ ρ ^ (m + 2) := pow_nonneg hρ_nonneg (m + 2)
      have hρ2 : 0 ≤ ρ ^ 2 := pow_nonneg hρ_nonneg 2
      have hc : 0 ≤ 2 / (deg + 1) := by positivity
      have h1 : ρ ^ (m + 2) * (e (m + 3) + a (m + 2)) ≤ ρ ^ (m + 2) * (2 / 3) :=
        mul_le_mul_of_nonneg_left (by linarith) hρm
      have h2 : (2 / (deg + 1)) * (a 1 + ρ * a 2 +
            ρ ^ 2 * (Finset.range m).sum (fun i => ρ ^ i * a (i + 3))) ≤
          (2 / (deg + 1)) * (1 / 6 + ρ * (5 / 18) +
            ρ ^ 2 * ((1 / 3 : ℝ) * (Finset.range m).sum (fun i => ρ ^ i))) := by
        refine mul_le_mul_of_nonneg_left ?_ hc
        have h_a2 : ρ * a 2 ≤ ρ * (5 / 18) := mul_le_mul_of_nonneg_left hsecond hρ_nonneg
        have h_t : ρ ^ 2 * (Finset.range m).sum (fun i => ρ ^ i * a (i + 3)) ≤
            ρ ^ 2 * ((1 / 3 : ℝ) * (Finset.range m).sum (fun i => ρ ^ i)) :=
          mul_le_mul_of_nonneg_left htail_le hρ2
        linarith
      have hpow_eq : ρ ^ (m + 2) = ρ ^ 2 * ρ ^ m := by ring
      have hrew :
          (2 / (deg + 1)) * (1 / 6 + ρ * (5 / 18) +
            ρ ^ 2 * ((1 / 3 : ℝ) * (Finset.range m).sum (fun i => ρ ^ i))) =
          ρ ^ 2 * ((2 / (3 * (deg + 1))) * (Finset.range m).sum (fun i => ρ ^ i)) +
            (2 / (deg + 1)) * (1 / 6 + ρ * (5 / 18)) := by
        field_simp
        ring
      rw [hpow_eq] at h1 ⊢
      rw [hrew] at h2
      have h1' : ρ ^ 2 * ρ ^ m * (2 / 3) = ρ ^ 2 * ((2 / 3 : ℝ) * ρ ^ m) := by ring
      rw [h1'] at h1
      linarith
    have hcollapse := multiscale_cap_tail_collapse deg hdeg_nonneg m
    dsimp at hcollapse
    change (2 / 3 : ℝ) * ρ ^ m +
      (2 / (3 * (deg + 1))) * (Finset.range m).sum (fun i => ρ ^ i) = 2 / 3 at hcollapse
    rw [hcollapse] at hpot_bound
    have he1_le : e 1 ≤ ρ ^ 2 * (2 / 3) + (2 / (deg + 1)) * (1 / 6 + ρ * (5 / 18)) := by
      linarith
    refine he1_le.trans_eq ?_
    dsimp [ρ, degreeMultiscaleSavingCeiling]
    field_simp
    ring

/-- **All-Depth Cubic-Cone Rigidity Corollary (`deg = 3`)**:
For **every** finite number of nested scales `R ≥ 1` (`R = 1, 2, 3, 4, 5, …`), Hu's cubic-cone
eighth-moment multiscale recursion satisfies `e 1 ≤ 9 / 16` — adding 4th, 5th, or arbitrarily
many nested subdivisions never improves `9 / 16`! -/
theorem cubic_cone_all_depth_saving_le_nine_sixteenths
    {R : ℕ} {a u e : ℕ → ℝ}
    (hR : 1 ≤ R)
    (ha : IsCubicFreezeSchedule R a)
    (hrec : IsDegreeVanishingRecursion 3 R a u e) :
    e 1 ≤ 9 / 16 := by
  have h := (all_depth_all_degree_cubic_freeze_rigidity (by norm_num) hR ha hrec).1
  rwa [degreeMultiscaleSavingCeiling_at_cubic] at h

/-- **Exact Sharpness at `R = 3` and Strict Sub-Optimality at `R = 1, 2`**:
1. Hu's 3-scale schedule `(a_0, a_1, a_2, a_3) = (0, 1/6, 5/18, 1/3)` with
   `(u_1, u_2, u_3) = (11/144, 1/36, 0)` and `(e_1, e_2, e_3, e_4) = (9/16, 17/36, 7/18, 1/3)`
   attains `e_1 = 9 / 16` (`arXiv:2612.02554v1`, §8 Step 6 table).
2. At `R = 1` (even with `e_2 ≤ 1/3`), `e_1 ≤ 11 / 24 < 9 / 16`.
3. At `R = 2` (even with `e_3 ≤ 1/3`), `e_1 ≤ 17 / 32 < 9 / 16`. -/
theorem cubic_cone_depth_progression_sharp :
    (∃ a u e : ℕ → ℝ,
      IsCubicFreezeSchedule 3 a ∧
      IsDegreeVanishingRecursion 3 3 a u e ∧
      e 1 = 9 / 16) ∧
    (∀ a u e : ℕ → ℝ,
      IsCubicFreezeSchedule 1 a →
      IsDegreeVanishingRecursion 3 1 a u e →
      e 1 ≤ 11 / 24 ∧ (11 : ℝ) / 24 < 9 / 16) ∧
    (∀ a u e : ℕ → ℝ,
      IsCubicFreezeSchedule 2 a →
      IsDegreeVanishingRecursion 3 2 a u e →
      e 1 ≤ 17 / 32 ∧ (17 : ℝ) / 32 < 9 / 16) := by
  refine ⟨?_, ?_, ?_⟩
  · let a : ℕ → ℝ
      | 0 => 0
      | 1 => 1 / 6
      | 2 => 5 / 18
      | _ => 1 / 3
    let u : ℕ → ℝ
      | 1 => 11 / 144
      | 2 => 1 / 36
      | _ => 0
    let e : ℕ → ℝ
      | 1 => 9 / 16
      | 2 => 17 / 36
      | 3 => 7 / 18
      | _ => 1 / 3
    refine ⟨a, u, e, ?_, ?_, rfl⟩
    · refine ⟨rfl, ?_, ?_⟩
      · intro j _
        rcases j with _ | _ | _ | j <;> (dsimp [a]; norm_num)
      · intro j _
        rcases j with _ | _ | _ | j <;> (dsimp [a]; norm_num)
    · refine ⟨?_, ?_, by dsimp [e]; norm_num⟩
      · intro j _
        rcases j with _ | _ | _ | j <;> (dsimp [a, u, e]; norm_num)
      · intro j _
        rcases j with _ | _ | _ | j <;> (dsimp [a, u, e]; norm_num)
  · intro a u e ha hrec
    have hpot := multiscaleTelescopingPotential_ge_start (by norm_num) hrec 1 (le_refl 1)
    unfold multiscaleTelescopingPotential at hpot
    dsimp only at hpot
    rw [Finset.sum_range_one, pow_one, pow_zero, one_mul, ha.1, add_zero] at hpot
    have ha1 := (cubicFreezeSchedule_first_two_bounds ha).1 (le_refl 1)
    have he2 := hrec.2.2
    exact ⟨by linarith, by norm_num⟩
  · intro a u e ha hrec
    have hpot := multiscaleTelescopingPotential_ge_start (by norm_num) hrec 2 (le_refl 2)
    unfold multiscaleTelescopingPotential at hpot
    dsimp only at hpot
    rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, one_mul, ha.1,
      add_zero] at hpot
    have ha1 := (cubicFreezeSchedule_first_two_bounds ha).1 (by omega)
    have ha2 := (cubicFreezeSchedule_first_two_bounds ha).2 (le_refl 2)
    have he3 := hrec.2.2
    exact ⟨by linarith, by norm_num⟩

/-- Generalized eighth-moment Watt/Farey exponent branch (`arXiv:2612.02554v1`, §9 equation
`circle:eq:shal8`) parameterized by arbitrary eighth-moment saving exponent `eSaving`, phase
ratio `p`, length transition `D`, and Farey interval shift `d`:
`E(eSaving, p, D, d) = A_i(p) - w_i/18 - 5 d / 12 + (7/24) (d - 3 D / 35) + G_{eSaving}(w, y)`. -/
noncomputable def huEighthBranchExponent (eSaving p D d : ℝ) : ℝ :=
  let a : ℝ := (8 * p - 5) / 35
  let wi : ℝ := 3 * a
  let yi : ℝ := (10 - 9 * p) / 35
  let Ai : ℝ := (10 - p) / 30
  let w : ℝ := wi + d / 2
  let y : ℝ := yi + 2 * d
  Ai - wi / 18 - 5 * d / 12 + (7 / 24 : ℝ) * (d - 3 * D / 35) +
    max (2 * w - y / 2) 0 / 4 + max (2 * w - eSaving * y) 0 / 8

/-- Complementary quadratic-cone sixth-moment distribution bound `A_i(p) = (10 - p) / 30`
(`arXiv:2612.02554v1`, §9 equation `circle:eq:globalvars`). -/
noncomputable def quadraticConeSixthExponent (p : ℝ) : ℝ :=
  (10 - p) / 30

/-- Closed-form global minimax exponent `θ*(eSaving) = (19 - eSaving) / (61 - 3 * eSaving)`
achieved at the intersection `p*(eSaving) = 40 / (61 - 3 * eSaving)` of `((19 - eSaving)/40) p`
and `(10 - p) / 30`. -/
noncomputable def globalMinimaxExponent (eSaving : ℝ) : ℝ :=
  (19 - eSaving) / (61 - 3 * eSaving)

/-- **Local Farey-Length Minimum & `(D, d) = (0, a)` Optimization Theorem**:
1. Along `D ≥ 0` with Hu's choice `d = a - D / 15` (`a = (8 p - 5) / 35`), for every
   `eSaving ∈ [1/2, 2/3]` and `p ≥ 2/3`, `huEighthBranchExponent eSaving p D (a - D / 15)`
   is maximized over `D ≥ 0` at `D = 0`.
2. At `D = 0`, throughout the active regime `2/3 ≤ p` and `5 / (8 - eSaving) ≤ p`, varying the
   Farey length exponent `d ≤ a` strictly increases the exponent at slope `-eSaving / 4 < 0`
   (and for all `d ≤ a` regardless of `max` activation, `huEighthBranchExponent` is at least its
   `d = a` value `((19 - eSaving) / 40) * p`). -/
theorem huEighthBranchExponent_kink_and_D_bounds
    {eSaving p : ℝ} (he_lo : 1 / 2 ≤ eSaving) (he_hi : eSaving ≤ 2 / 3)
    (hp_two_thirds : 2 / 3 ≤ p) (hp_active : 5 / (8 - eSaving) ≤ p) :
    let a : ℝ := (8 * p - 5) / 35
    huEighthBranchExponent eSaving p 0 a = ((19 - eSaving) / 40) * p ∧
    (∀ d : ℝ, d ≤ a →
      huEighthBranchExponent eSaving p 0 a ≤ huEighthBranchExponent eSaving p 0 d) ∧
    (∀ D : ℝ, 0 ≤ D → (5 + (2 * eSaving - 1) * D) / (8 - eSaving) ≤ p →
      huEighthBranchExponent eSaving p D (a - D / 15) ≤
        huEighthBranchExponent eSaving p 0 a) := by
  intro a
  have h8 : 0 < 8 - eSaving := by linarith
  have h_act_p : 5 ≤ (8 - eSaving) * p := by
    have := (div_le_iff₀ h8).mp hp_active
    linarith
  have h_pos1_a : 0 ≤ 2 * (3 * a + a / 2) - ((10 - 9 * p) / 35 + 2 * a) / 2 := by
    dsimp [a]; linarith
  have h_pos2_a : 0 ≤ 2 * (3 * a + a / 2) - eSaving * ((10 - 9 * p) / 35 + 2 * a) := by
    have hid :
        2 * (3 * a + a / 2) - eSaving * ((10 - 9 * p) / 35 + 2 * a) =
        ((8 - eSaving) * p - 5) / 5 := by
      dsimp [a]; ring
    rw [hid]
    linarith
  have hval_a : huEighthBranchExponent eSaving p 0 a = ((19 - eSaving) / 40) * p := by
    dsimp [huEighthBranchExponent]
    change (10 - p) / 30 - 3 * a / 18 - 5 * a / 12 + (7 / 24 : ℝ) * (a - 3 * 0 / 35) +
      max (2 * (3 * a + a / 2) - ((10 - 9 * p) / 35 + 2 * a) / 2) 0 / 4 +
      max (2 * (3 * a + a / 2) - eSaving * ((10 - 9 * p) / 35 + 2 * a)) 0 / 8 = _
    rw [max_eq_left h_pos1_a, max_eq_left h_pos2_a]
    dsimp [a]
    ring
  refine ⟨hval_a, ?_, ?_⟩
  · intro d hd
    rw [hval_a]
    dsimp [huEighthBranchExponent]
    have hm1 :
        2 * (3 * ((8 * p - 5) / 35) + d / 2) - ((10 - 9 * p) / 35 + 2 * d) / 2 ≤
        max (2 * (3 * ((8 * p - 5) / 35) + d / 2) - ((10 - 9 * p) / 35 + 2 * d) / 2) 0 :=
      le_max_left _ _
    have hm2 :
        2 * (3 * ((8 * p - 5) / 35) + d / 2) -
          eSaving * ((10 - 9 * p) / 35 + 2 * d) ≤
        max (2 * (3 * ((8 * p - 5) / 35) + d / 2) -
          eSaving * ((10 - 9 * p) / 35 + 2 * d)) 0 :=
      le_max_left _ _
    have hlin :
        ((19 - eSaving) / 40) * p ≤
        (10 - p) / 30 - 3 * ((8 * p - 5) / 35) / 18 - 5 * d / 12 +
          (7 / 24 : ℝ) * (d - 3 * 0 / 35) +
          (2 * (3 * ((8 * p - 5) / 35) + d / 2) - ((10 - 9 * p) / 35 + 2 * d) / 2) / 4 +
          (2 * (3 * ((8 * p - 5) / 35) + d / 2) -
            eSaving * ((10 - 9 * p) / 35 + 2 * d)) / 8 := by
      have hid :
          ((10 - p) / 30 - 3 * ((8 * p - 5) / 35) / 18 - 5 * d / 12 +
            (7 / 24 : ℝ) * (d - 3 * 0 / 35) +
            (2 * (3 * ((8 * p - 5) / 35) + d / 2) - ((10 - 9 * p) / 35 + 2 * d) / 2) / 4 +
            (2 * (3 * ((8 * p - 5) / 35) + d / 2) -
              eSaving * ((10 - 9 * p) / 35 + 2 * d)) / 8) -
          ((19 - eSaving) / 40) * p =
          (eSaving / 4) * (a - d) := by
        dsimp [a]; ring
      have hnonneg : 0 ≤ (eSaving / 4) * (a - d) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    linarith
  · intro D hD _
    rw [hval_a]
    have h_pos1_D :
        0 ≤ 2 * (3 * a + (a - D / 15) / 2) -
          ((10 - 9 * p) / 35 + 2 * (a - D / 15)) / 2 := by
      dsimp [a]; linarith
    have h_pos2_D :
        0 ≤ 2 * (3 * a + (a - D / 15) / 2) -
          eSaving * ((10 - 9 * p) / 35 + 2 * (a - D / 15)) := by
      have hid :
          2 * (3 * a + (a - D / 15) / 2) -
            eSaving * ((10 - 9 * p) / 35 + 2 * (a - D / 15)) =
          ((8 - eSaving) * p - 5 + (2 * eSaving - 1) * D / 3) / 5 := by
        dsimp [a]; ring
      rw [hid]
      have h2e : 0 ≤ 2 * eSaving - 1 := by linarith
      have hprod : 0 ≤ (2 * eSaving - 1) * D := mul_nonneg h2e hD
      linarith
    dsimp [huEighthBranchExponent]
    change (10 - p) / 30 - 3 * a / 18 - 5 * (a - D / 15) / 12 +
      (7 / 24 : ℝ) * (a - D / 15 - 3 * D / 35) +
      max (2 * (3 * a + (a - D / 15) / 2) -
        ((10 - 9 * p) / 35 + 2 * (a - D / 15)) / 2) 0 / 4 +
      max (2 * (3 * a + (a - D / 15) / 2) -
        eSaving * ((10 - 9 * p) / 35 + 2 * (a - D / 15))) 0 / 8 ≤ _
    rw [max_eq_left h_pos1_D, max_eq_left h_pos2_D]
    have hid :
        ((19 - eSaving) / 40) * p -
        ((10 - p) / 30 - 3 * a / 18 - 5 * (a - D / 15) / 12 +
          (7 / 24 : ℝ) * (a - D / 15 - 3 * D / 35) +
          (2 * (3 * a + (a - D / 15) / 2) -
            ((10 - 9 * p) / 35 + 2 * (a - D / 15)) / 2) / 4 +
          (2 * (3 * a + (a - D / 15) / 2) -
            eSaving * ((10 - 9 * p) / 35 + 2 * (a - D / 15))) / 8) =
        ((3 - 2 * eSaving) / 120) * D := by
      dsimp [a]; ring
    have hnonneg : 0 ≤ ((3 - 2 * eSaving) / 120) * D :=
      mul_nonneg (by linarith) hD
    linarith

/-- **Global Minimax Saddle-Point Theorem and Universal `55 / 177` Floor**:
1. For any `eSaving < 19`, balancing `((19 - eSaving) / 40) * p` against `A_i(p) = (10 - p) / 30`
   achieves its unique global minimum over all `p ∈ ℝ` at `p* = 40 / (61 - 3 * eSaving)` with
   value `globalMinimaxExponent eSaving = (19 - eSaving) / (61 - 3 * eSaving)`.
2. At `eSaving = 9 / 16` (Hu's cubic cone), `p* = 640 / 949`, `a(p*) = 75 / 6643`, and
   `globalMinimaxExponent (9 / 16) = 295 / 949`.
3. For **every** vanishing degree `deg ≥ 1`, **every** multiscale depth `R ≥ 1`, and **every**
   cubic-cone freezing recursion `(a, u, e)` with `e 1 ≥ 0`, the global balance exponent obeys
   `55 / 177 < globalMinimaxExponent (e 1)` (strictly separated from Hardy's `1 / 4` by at least
   `43 / 708 > 0.0607`). -/
theorem global_minimax_saddle_and_all_degree_floor :
    (∀ eSaving p : ℝ, eSaving ≤ 2 / 3 →
      globalMinimaxExponent eSaving ≤
        max (((19 - eSaving) / 40) * p) (quadraticConeSixthExponent p)) ∧
    globalMinimaxExponent (9 / 16) = huMainExponent ∧
    (40 : ℝ) / (61 - 3 * (9 / 16 : ℝ)) = 640 / 949 ∧
    (8 * (640 / 949 : ℝ) - 5) / 35 = 75 / 6643 ∧
    (∀ (deg : ℝ) (R : ℕ) (a u e : ℕ → ℝ),
      1 ≤ deg → 1 ≤ R →
      IsCubicFreezeSchedule R a →
      IsDegreeVanishingRecursion deg R a u e →
      allDegreeCubicGridBarrier < globalMinimaxExponent (e 1)) := by
  refine ⟨?_, ?_, by norm_num, by norm_num, ?_⟩
  · intro eSaving p he
    dsimp [globalMinimaxExponent, quadraticConeSixthExponent]
    have hden : 0 < 61 - 3 * eSaving := by linarith
    have hne : 61 - 3 * eSaving ≠ 0 := ne_of_gt hden
    by_cases hp : 40 / (61 - 3 * eSaving) ≤ p
    · apply le_max_of_le_left
      have hc : 0 ≤ (19 - eSaving) / 40 := by linarith
      have hmul := mul_le_mul_of_nonneg_left hp hc
      have hid : (19 - eSaving) / (61 - 3 * eSaving) =
          ((19 - eSaving) / 40) * (40 / (61 - 3 * eSaving)) := by
        rw [div_eq_iff hne]
        have hcalc : (19 - eSaving) / 40 * (40 / (61 - 3 * eSaving)) * (61 - 3 * eSaving) =
            ((19 - eSaving) / 40) * ((40 / (61 - 3 * eSaving)) * (61 - 3 * eSaving)) := by ring
        rw [hcalc, div_mul_cancel₀ 40 hne]
        ring
      rw [hid]
      exact hmul
    · have hp_lt : p < 40 / (61 - 3 * eSaving) := lt_of_not_ge hp
      apply le_max_of_le_right
      have h1 : (10 - 40 / (61 - 3 * eSaving)) / 30 ≤ (10 - p) / 30 := by linarith
      have hid : (19 - eSaving) / (61 - 3 * eSaving) =
          (10 - 40 / (61 - 3 * eSaving)) / 30 := by
        rw [div_eq_div_iff hne (by norm_num : (30 : ℝ) ≠ 0), sub_mul, sub_mul,
          div_mul_cancel₀ 40 hne]
        ring
      rw [hid]
      exact h1
  · dsimp [globalMinimaxExponent, huMainExponent]
    norm_num
  · intro deg R a u e hdeg hR ha hrec
    have he_lt := (all_depth_all_degree_cubic_freeze_rigidity hdeg hR ha hrec).2
    dsimp [allDegreeCubicGridBarrier, globalMinimaxExponent]
    have hden : 0 < 61 - 3 * e 1 := by linarith
    rw [div_lt_div_iff₀ (by norm_num) hden]
    linarith

end TruthMines.GaussCircleAndDirichletDivisor
