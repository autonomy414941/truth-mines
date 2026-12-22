module

public import TruthMines.VacuumShrinkingEndContinuation.NormalJetExtension
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Smooth Seeley Jet Extension Across the Synchronous Tip Graph and Periodic Box Cutoff (Stage IIIa, §5A)

Implements Section 5A of **Proof II** (`Retain smoothness for maximality`):

1. **Section 5A.1 — Infinite-Lagrange Seeley Weights (`seeleyWeight`)**:
   * Constructs super-exponentially decaying weights `seeleyWeight r = seeleyHeadProd r * seeleyTailConst`
     (`|seeleyWeight r| ≤ exp 2 * (2 ^ (r * (r - 1) / 2))⁻¹`) via the `N → ∞` limit of degree-`N`
     Lagrange interpolation polynomials at nodes `2^0, 2^1, ..., 2^N`.
   * Proves `seeleyWeight_tsum_moment_eq`:
     `∑' r : ℕ, seeleyWeight r * (B * (2 : ℝ) ^ r) ^ m = if m = 0 then 1 else 0`
     for every `B : ℝ` and `m : ℕ`.
2. **Section 5A.2 — Tip Centering, Minkowski Normalization, Mollified Lipschitz Graph, and
   Implicit Regularized Distance `d(u, x)`**:
   * Orthonormalizes `H_tip` via `initSpatialTriad3 H_tip` (`Qᵀ H_tip Q = 1`), translates `(L y_tip, y_tip)`
     to `(0, 0)`, and extends the translated stopping-time graph `L_trans` via radial clamping to a
     globally bounded, globally `K`-Lipschitz function `L_glob : Vec3 → ℝ` (`K = 8 * Λ`).
   * Mollifies `L_glob` with a compactly supported `C^∞` bump `φ_moll` to obtain `M_L(d, x)` on `{d > 0}`
     with `|∂_d^m ∂_x^α M_L(d, x)| ≤ C_{m, α} * d^{1 - (m + |α|)}` (`m + |α| ≥ 1`), and solves
     `u = M_L(d, x) + (2 K_moll + 1) d` on `{u > L_glob x}` for a `C^∞` regularized distance `d(u, x)`
     satisfying `(3 K_moll + 1)⁻¹ (u - L_glob x) ≤ d(u, x) ≤ (K_moll + 1)⁻¹ (u - L_glob x)` and
     `|∂_u^m ∂_x^α d(u, x)| ≤ C'_{m, α} * d(u, x)^{1 - (m + |α|)}`.
3. **Section 5A.3 — Seeley Exterior Extension, All-Order Jet Matching Up to `(0, 0)`, and
   Near-Minkowski Periodic Box Cutoff `g_bar`**:
   * Extends the pulled-back synchronous spatial metric across `u = L_trans x` (including the tip `(0, 0)`)
     by the locally finite Seeley sum `∑' r, seeleyWeight r * F_sub(u - B 2^r d(u, x), x)`, proves uniform
     `O(u - L_trans x)` convergence of all derivatives to `patchSyncJetExt` up to `(0, 0)`, establishes
     `C^∞` smoothness across `u = L_trans x` via 3-segment lowered-height Fréchet differentiability, and
     cuts off / periodizes onto a spatial box `[-P_box, P_box]^3` uniformly within `1 / 100` of
     `minkowskiMetric4`.
-/

@[expose] public section

noncomputable section

open Filter Matrix Set Topology MeasureTheory
open scoped ContDiff ENNReal NNReal Real Topology Polynomial

namespace TruthMines.VacuumShrinkingEndContinuation

open TruthMines.VacuumTrappedSurfaces

/-! ## Section 5A.1. Infinite-Lagrange Seeley Weights and Moment Identities -/

/-- Head product `(-1)^r * ∏_{j=1}^r (2^j - 1)⁻¹` of the infinite dyadic Seeley weight. -/
def seeleyHeadProd (r : ℕ) : ℝ :=
  (-1 : ℝ) ^ r * ∏ j ∈ Finset.Icc 1 r, ((2 : ℝ) ^ j - 1)⁻¹

/-- Partial tail product `∏_{m=1}^M (1 - 2^{-m})⁻¹` (`M : ℕ`). -/
def seeleyTailPartial (M : ℕ) : ℝ :=
  ∏ m ∈ Finset.Icc 1 M, (1 - ((2 : ℝ) ^ m)⁻¹)⁻¹

/-- Convergent infinite tail product `⨆ M : ℕ, seeleyTailPartial M`. -/
def seeleyTailConst : ℝ :=
  ⨆ M : ℕ, seeleyTailPartial M

/-- Infinite dyadic Seeley weight `c_r = seeleyHeadProd r * seeleyTailConst`. -/
def seeleyWeight (r : ℕ) : ℝ :=
  seeleyHeadProd r * seeleyTailConst

lemma two_pow_sub_one_ge_prev (j : ℕ) (hj : 1 ≤ j) :
    (2 : ℝ) ^ (j - 1) ≤ (2 : ℝ) ^ j - 1 := by
  rcases Nat.exists_eq_add_of_le hj with ⟨k, rfl⟩
  simp only [Nat.add_sub_cancel_left]
  have hk : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hpow : (2 : ℝ) ^ (1 + k) = 2 * (2 : ℝ) ^ k := by rw [pow_add, pow_one]
  linarith

lemma sum_pred_Icc_eq_choose_two (r : ℕ) :
    ∑ j ∈ Finset.Icc 1 r, (j - 1) = r * (r - 1) / 2 := by
  induction r with
  | zero => simp
  | succ n ih =>
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : n + 1 ∉ Finset.Icc 1 n := by simp
      rw [hIcc, Finset.sum_insert hnotmem, ih]
      simp only [Nat.add_sub_cancel]
      rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · have h1 : 2 * k * (2 * k - 1) / 2 = k * (2 * k - 1) := by
          rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
        have h2 : (2 * k + 1) * (2 * k) / 2 = (2 * k + 1) * k := by
          have hrw : (2 * k + 1) * (2 * k) = 2 * ((2 * k + 1) * k) := by ring
          rw [hrw, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
        rw [h1, h2]
        rcases k with _ | k'
        · simp
        · have hsub : 2 * (k' + 1) - 1 = 2 * k' + 1 := by omega
          rw [hsub]; ring
      · have h1 : (2 * k + 1) * (2 * k + 1 - 1) / 2 = (2 * k + 1) * k := by
          simp only [Nat.add_sub_cancel]
          have hrw : (2 * k + 1) * (2 * k) = 2 * ((2 * k + 1) * k) := by ring
          rw [hrw, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
        have h2 : (2 * k + 1 + 1) * (2 * k + 1) / 2 = (k + 1) * (2 * k + 1) := by
          have hrw : (2 * k + 1 + 1) * (2 * k + 1) = 2 * ((k + 1) * (2 * k + 1)) := by ring
          rw [hrw, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
        rw [h1, h2]
        ring

lemma abs_seeleyHeadProd_le (r : ℕ) :
    |seeleyHeadProd r| ≤ ((2 : ℝ) ^ (r * (r - 1) / 2))⁻¹ := by
  dsimp only [seeleyHeadProd]
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hpos : ∀ j ∈ Finset.Icc 1 r, 0 < ((2 : ℝ) ^ j - 1)⁻¹ := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hge := two_pow_sub_one_ge_prev j hj1
    have hp : (0 : ℝ) < (2 : ℝ) ^ (j - 1) := pow_pos (by norm_num) _
    exact inv_pos.mpr (lt_of_lt_of_le hp hge)
  rw [abs_of_nonneg (Finset.prod_nonneg fun j hj => (hpos j hj).le)]
  calc ∏ j ∈ Finset.Icc 1 r, ((2 : ℝ) ^ j - 1)⁻¹
      ≤ ∏ j ∈ Finset.Icc 1 r, ((2 : ℝ) ^ (j - 1))⁻¹ := by
        refine Finset.prod_le_prod₀ (fun j hj => (hpos j hj).le) fun j hj => ?_
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        exact inv_anti₀ (pow_pos (by norm_num) _) (two_pow_sub_one_ge_prev j hj1)
    _ = (∏ j ∈ Finset.Icc 1 r, (2 : ℝ) ^ (j - 1))⁻¹ := Finset.prod_inv_distrib _
    _ = ((2 : ℝ) ^ (r * (r - 1) / 2))⁻¹ := by
        rw [Finset.prod_pow_eq_pow_sum, sum_pred_Icc_eq_choose_two]

lemma sum_two_mul_inv_two_pow_Icc (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, (2 : ℝ) * ((2 : ℝ) ^ m)⁻¹ = 2 - 2 * ((2 : ℝ) ^ M)⁻¹ := by
  induction M with
  | zero => simp
  | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
      rw [hIcc, Finset.sum_insert hnotmem, ih]
      have hpow : ((2 : ℝ) ^ (k + 1))⁻¹ = ((2 : ℝ) ^ k)⁻¹ * (2 : ℝ)⁻¹ := by
        rw [pow_succ, mul_inv]
      rw [hpow]
      ring

lemma seeleyTailFactor_bounds {m : ℕ} (hm : 1 ≤ m) :
    1 ≤ (1 - ((2 : ℝ) ^ m)⁻¹)⁻¹ ∧
    (1 - ((2 : ℝ) ^ m)⁻¹)⁻¹ ≤ Real.exp (2 * ((2 : ℝ) ^ m)⁻¹) := by
  have hpow_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
    rcases Nat.exists_eq_add_of_le hm with ⟨k, rfl⟩
    rw [pow_add, pow_one]
    have hk : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    linarith
  have hinv_pos : (0 : ℝ) < ((2 : ℝ) ^ m)⁻¹ := inv_pos.mpr (lt_of_lt_of_le (by norm_num) hpow_ge2)
  have hinv_le : ((2 : ℝ) ^ m)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hpow_ge2
  have hden_ge : (1 / 2 : ℝ) ≤ 1 - ((2 : ℝ) ^ m)⁻¹ := by linarith
  have hden_pos : (0 : ℝ) < 1 - ((2 : ℝ) ^ m)⁻¹ := by linarith
  have hden_le1 : 1 - ((2 : ℝ) ^ m)⁻¹ ≤ 1 := by linarith
  constructor
  · exact one_le_inv₀ hden_pos |>.mpr hden_le1
  · have hlin : (1 - ((2 : ℝ) ^ m)⁻¹)⁻¹ ≤ 1 + 2 * ((2 : ℝ) ^ m)⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ hden_pos]
      have hdiff : (1 - ((2 : ℝ) ^ m)⁻¹) * (1 + 2 * ((2 : ℝ) ^ m)⁻¹) - 1 =
          ((2 : ℝ) ^ m)⁻¹ * (1 - 2 * ((2 : ℝ) ^ m)⁻¹) := by ring
      have hnn : 0 ≤ ((2 : ℝ) ^ m)⁻¹ * (1 - 2 * ((2 : ℝ) ^ m)⁻¹) :=
        mul_nonneg hinv_pos.le (by linarith)
      linarith
    have hexp := Real.add_one_le_exp (2 * ((2 : ℝ) ^ m)⁻¹)
    linarith [hlin, hexp]

lemma seeleyTailPartial_props :
    (∀ M : ℕ, 1 ≤ seeleyTailPartial M ∧ seeleyTailPartial M ≤ Real.exp 2) ∧
    Monotone seeleyTailPartial ∧
    (1 ≤ seeleyTailConst ∧ seeleyTailConst ≤ Real.exp 2) ∧
    Filter.Tendsto seeleyTailPartial Filter.atTop (nhds seeleyTailConst) := by
  have hbd : ∀ M : ℕ, 1 ≤ seeleyTailPartial M ∧ seeleyTailPartial M ≤ Real.exp 2 := by
    intro M
    dsimp only [seeleyTailPartial]
    constructor
    · calc (1 : ℝ) = ∏ _m ∈ Finset.Icc 1 M, (1 : ℝ) := Finset.prod_const_one.symm
        _ ≤ ∏ m ∈ Finset.Icc 1 M, (1 - ((2 : ℝ) ^ m)⁻¹)⁻¹ :=
          Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun m hm =>
            (seeleyTailFactor_bounds (Finset.mem_Icc.mp hm).1).1
    · calc ∏ m ∈ Finset.Icc 1 M, (1 - ((2 : ℝ) ^ m)⁻¹)⁻¹
          ≤ ∏ m ∈ Finset.Icc 1 M, Real.exp (2 * ((2 : ℝ) ^ m)⁻¹) := by
            refine Finset.prod_le_prod₀ (fun m hm => ?_) (fun m hm =>
              (seeleyTailFactor_bounds (Finset.mem_Icc.mp hm).1).2)
            exact le_trans zero_le_one (seeleyTailFactor_bounds (Finset.mem_Icc.mp hm).1).1
        _ = Real.exp (∑ m ∈ Finset.Icc 1 M, 2 * ((2 : ℝ) ^ m)⁻¹) := (Real.exp_sum _ _).symm
        _ ≤ Real.exp 2 := by
            rw [Real.exp_le_exp, sum_two_mul_inv_two_pow_Icc]
            have hp : 0 ≤ 2 * ((2 : ℝ) ^ M)⁻¹ := by positivity
            linarith
  have hmono : Monotone seeleyTailPartial := by
    refine monotone_nat_of_le_succ fun M => ?_
    dsimp only [seeleyTailPartial]
    have hIcc : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : M + 1 ∉ Finset.Icc 1 M := by simp
    rw [hIcc, Finset.prod_insert hnotmem]
    have hf1 : 1 ≤ (1 - ((2 : ℝ) ^ (M + 1))⁻¹)⁻¹ :=
      (seeleyTailFactor_bounds (by omega)).1
    have hp_nn : 0 ≤ ∏ m ∈ Finset.Icc 1 M, (1 - ((2 : ℝ) ^ m)⁻¹)⁻¹ :=
      le_trans zero_le_one (hbd M).1
    exact le_mul_of_one_le_left hp_nn hf1
  have hbdd : BddAbove (Set.range seeleyTailPartial) := by
    refine ⟨Real.exp 2, ?_⟩
    rintro _ ⟨M, rfl⟩
    exact (hbd M).2
  have htend : Filter.Tendsto seeleyTailPartial Filter.atTop (nhds seeleyTailConst) :=
    tendsto_atTop_ciSup hmono hbdd
  have hconst_ge1 : 1 ≤ seeleyTailConst :=
    le_trans (hbd 0).1 (le_ciSup hbdd 0)
  have hconst_le : seeleyTailConst ≤ Real.exp 2 :=
    ciSup_le fun M => (hbd M).2
  exact ⟨hbd, hmono, ⟨hconst_ge1, hconst_le⟩, htend⟩

lemma abs_seeleyWeight_le (r : ℕ) :
    |seeleyWeight r| ≤ Real.exp 2 * ((2 : ℝ) ^ (r * (r - 1) / 2))⁻¹ := by
  dsimp only [seeleyWeight]
  obtain ⟨_, _, ⟨hc1, hc2⟩, _⟩ := seeleyTailPartial_props
  rw [abs_mul, abs_of_nonneg (le_trans zero_le_one hc1), mul_comm]
  exact mul_le_mul hc2 (abs_seeleyHeadProd_le r) (abs_nonneg _) (Real.exp_pos 2).le

lemma summable_inv_two_pow_quad_mul_pow (B : ℝ) (m : ℕ) :
    Summable (fun r : ℕ => Real.exp 2 * ((2 : ℝ) ^ (r * (r - 1) / 2))⁻¹ * (|B| * (2 : ℝ) ^ r) ^ m) := by
  let B1 : ℝ := max 1 |B|
  have hB1_pos : 0 < B1 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let R₀ : ℕ := 2 * m + 3
  -- Compare on `r ≥ R₀` with a constant multiple of `(1 / 2) ^ r`.
  have htail : ∀ r : ℕ, R₀ ≤ r →
      ‖Real.exp 2 * ((2 : ℝ) ^ (r * (r - 1) / 2))⁻¹ * (|B| * (2 : ℝ) ^ r) ^ m‖ ≤
        (Real.exp 2 * B1 ^ m) * ((1 / 2 : ℝ) ^ r) := by
    intro r hr
    have hnn : 0 ≤ Real.exp 2 * ((2 : ℝ) ^ (r * (r - 1) / 2))⁻¹ * (|B| * (2 : ℝ) ^ r) ^ m := by
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hquad_ge : m * r + r ≤ r * (r - 1) / 2 := by
      have hr1 : 2 * (m + 1) ≤ r - 1 := by dsimp only [R₀] at hr; omega
      have hmul : 2 * (m * r + r) ≤ r * (r - 1) := by
        calc 2 * (m * r + r) = r * (2 * (m + 1)) := by ring
          _ ≤ r * (r - 1) := Nat.mul_le_mul_left r hr1
      omega
    have hpow_B : (|B| * (2 : ℝ) ^ r) ^ m ≤ B1 ^ m * (2 : ℝ) ^ (m * r) := by
      rw [mul_pow, ← pow_mul, mul_comm r m]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg B) (le_max_right 1 |B|) m)
        (by positivity)
    have hinv_le : ((2 : ℝ) ^ (r * (r - 1) / 2))⁻¹ * (2 : ℝ) ^ (m * r) ≤ (1 / 2 : ℝ) ^ r := by
      have hp_le : (2 : ℝ) ^ (m * r + r) ≤ (2 : ℝ) ^ (r * (r - 1) / 2) :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hquad_ge
      have hi : ((2 : ℝ) ^ (r * (r - 1) / 2))⁻¹ ≤ ((2 : ℝ) ^ (m * r + r))⁻¹ :=
        inv_anti₀ (by positivity) hp_le
      calc ((2 : ℝ) ^ (r * (r - 1) / 2))⁻¹ * (2 : ℝ) ^ (m * r)
          ≤ ((2 : ℝ) ^ (m * r + r))⁻¹ * (2 : ℝ) ^ (m * r) :=
            mul_le_mul_of_nonneg_right hi (by positivity)
        _ = ((2 : ℝ) ^ r)⁻¹ := by
            rw [pow_add, mul_inv]
            have hne : (2 : ℝ) ^ (m * r) ≠ 0 := by positivity
            field_simp [hne]
        _ = (1 / 2 : ℝ) ^ r := by rw [one_div, inv_pow]
    calc Real.exp 2 * ((2 : ℝ) ^ (r * (r - 1) / 2))⁻¹ * (|B| * (2 : ℝ) ^ r) ^ m
        ≤ Real.exp 2 * ((2 : ℝ) ^ (r * (r - 1) / 2))⁻¹ * (B1 ^ m * (2 : ℝ) ^ (m * r)) :=
          mul_le_mul_of_nonneg_left hpow_B (by positivity)
      _ = (Real.exp 2 * B1 ^ m) * (((2 : ℝ) ^ (r * (r - 1) / 2))⁻¹ * (2 : ℝ) ^ (m * r)) := by ring
      _ ≤ (Real.exp 2 * B1 ^ m) * ((1 / 2 : ℝ) ^ r) :=
          mul_le_mul_of_nonneg_left hinv_le (by positivity)
  have hgeom : Summable (fun r : ℕ => (Real.exp 2 * B1 ^ m) * ((1 / 2 : ℝ) ^ r)) :=
    summable_geometric_two.mul_left (Real.exp 2 * B1 ^ m)
  rw [← summable_nat_add_iff R₀] at hgeom ⊢
  exact hgeom.of_norm_bounded fun k => htail (k + R₀) (Nat.le_add_left R₀ k)

lemma summable_abs_seeleyWeight_mul_pow (B : ℝ) (m : ℕ) :
    Summable (fun r : ℕ => |seeleyWeight r| * |B * (2 : ℝ) ^ r| ^ m) := by
  refine (summable_inv_two_pow_quad_mul_pow B m).of_norm_bounded fun r => ?_
  have hnn : 0 ≤ |seeleyWeight r| * |B * (2 : ℝ) ^ r| ^ m := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hnn, abs_mul B, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ r)]
  exact mul_le_mul_of_nonneg_right (abs_seeleyWeight_le r) (by positivity)

lemma summable_seeleyWeight_mul_pow (B : ℝ) (m : ℕ) :
    Summable (fun r : ℕ => seeleyWeight r * (B * (2 : ℝ) ^ r) ^ m) := by
  refine (summable_abs_seeleyWeight_mul_pow B m).of_norm_bounded fun r => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]

/-- Degree-`≤ N` Lagrange basis polynomial at node `2^r` (`r ∈ range (N + 1)`). -/
def lagrangeBasisPoly (N r : ℕ) : Polynomial ℝ :=
  ∏ k ∈ (Finset.range (N + 1)).erase r,
    Polynomial.C (((2 : ℝ) ^ r - (2 : ℝ) ^ k)⁻¹) * (Polynomial.X - Polynomial.C ((2 : ℝ) ^ k))

lemma two_pow_nat_ne {a b : ℕ} (hab : a ≠ b) : (2 : ℝ) ^ a ≠ (2 : ℝ) ^ b := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hlt).ne
  · exact (hab rfl).elim
  · exact (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) hgt).ne'

lemma lagrangeBasisPoly_eval_node {N r j : ℕ}
    (hr : r ∈ Finset.range (N + 1)) (hj : j ∈ Finset.range (N + 1)) :
    Polynomial.eval ((2 : ℝ) ^ j) (lagrangeBasisPoly N r) = if j = r then 1 else 0 := by
  dsimp only [lagrangeBasisPoly]
  rw [Polynomial.eval_prod]
  split_ifs with hjr
  · subst hjr
    refine Finset.prod_eq_one fun k hk => ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
    have hne : j ≠ k := (Finset.ne_of_mem_erase hk).symm
    exact inv_mul_cancel₀ (sub_ne_zero.mpr (two_pow_nat_ne hne))
  · refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hjr, hj⟩) ?_
    simp

lemma lagrangeBasisPoly_degree_le {N r : ℕ} (hr : r ∈ Finset.range (N + 1)) :
    (lagrangeBasisPoly N r).degree ≤ (N : WithBot ℕ) := by
  have hprod_deg : ∀ s : Finset ℕ,
      (∏ k ∈ s, (Polynomial.C (((2 : ℝ) ^ r - (2 : ℝ) ^ k)⁻¹) *
        (Polynomial.X - Polynomial.C ((2 : ℝ) ^ k)))).degree ≤ (s.card : WithBot ℕ) := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
        simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, Polynomial.degree_one]
        exact le_rfl
    | cons k s hks ih =>
        rw [Finset.prod_cons, Finset.card_cons]
        let F_poly : ℕ → Polynomial ℝ := fun j =>
          Polynomial.C (((2 : ℝ) ^ r - (2 : ℝ) ^ j)⁻¹) *
            (Polynomial.X - Polynomial.C ((2 : ℝ) ^ j))
        have hf_deg : (F_poly k).degree ≤ (1 : WithBot ℕ) := by
          dsimp only [F_poly]
          calc (Polynomial.C (((2 : ℝ) ^ r - (2 : ℝ) ^ k)⁻¹) *
                  (Polynomial.X - Polynomial.C ((2 : ℝ) ^ k))).degree
              ≤ (Polynomial.C (((2 : ℝ) ^ r - (2 : ℝ) ^ k)⁻¹)).degree +
                  (Polynomial.X - Polynomial.C ((2 : ℝ) ^ k)).degree :=
                Polynomial.degree_mul_le _ _
            _ ≤ (0 : WithBot ℕ) + (1 : WithBot ℕ) :=
                add_le_add Polynomial.degree_C_le (Polynomial.degree_X_sub_C_le _)
            _ = (1 : WithBot ℕ) := zero_add _
        change (F_poly k * ∏ j ∈ s, F_poly j).degree ≤ ((s.card + 1 : ℕ) : WithBot ℕ)
        calc (F_poly k * ∏ j ∈ s, F_poly j).degree
            ≤ (F_poly k).degree + (∏ j ∈ s, F_poly j).degree := Polynomial.degree_mul_le _ _
          _ ≤ (1 : WithBot ℕ) + (s.card : WithBot ℕ) := add_le_add hf_deg ih
          _ = ((s.card + 1 : ℕ) : WithBot ℕ) := by push_cast; rw [add_comm]
  have hcard : ((Finset.range (N + 1)).erase r).card = N := by
    rw [Finset.card_erase_of_mem hr, Finset.card_range, Nat.add_sub_cancel]
  simpa only [lagrangeBasisPoly, hcard] using hprod_deg ((Finset.range (N + 1)).erase r)

lemma lagrangeBasisPoly_eval_zero {N r : ℕ} (hr : r ≤ N) :
    Polynomial.eval 0 (lagrangeBasisPoly N r) =
      seeleyHeadProd r * seeleyTailPartial (N - r) := by
  dsimp only [lagrangeBasisPoly]
  rw [Polynomial.eval_prod]
  have hsplit : (Finset.range (N + 1)).erase r =
      Finset.range r ∪ Finset.Icc (r + 1) N := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.range r) (Finset.Icc (r + 1) N) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_range, Finset.mem_Icc] at hk1 hk2
    omega
  rw [hsplit, Finset.prod_union hdisj]
  congr 1
  · -- Head product `0 ≤ k < r`, reindexed via `j = r - k ∈ Icc 1 r`.
    have hbij : ∏ k ∈ Finset.range r,
        Polynomial.eval 0 (Polynomial.C (((2 : ℝ) ^ r - (2 : ℝ) ^ k)⁻¹) *
          (Polynomial.X - Polynomial.C ((2 : ℝ) ^ k))) =
        ∏ j ∈ Finset.Icc 1 r, (- (((2 : ℝ) ^ j - 1)⁻¹)) := by
      refine Finset.prod_bij (fun k _ => r - k)
        (fun k hk => by
          rw [Finset.mem_range] at hk
          rw [Finset.mem_Icc]; omega)
        (fun k₁ hk₁ k₂ hk₂ heq => by
          rw [Finset.mem_range] at hk₁ hk₂; omega)
        (fun j hj => by
          rw [Finset.mem_Icc] at hj
          exact ⟨r - j, Finset.mem_range.mpr (by omega), by omega⟩)
        (fun k hk => ?_)
      rw [Finset.mem_range] at hk
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
        zero_sub]
      have hr_eq : (2 : ℝ) ^ r = (2 : ℝ) ^ k * (2 : ℝ) ^ (r - k) := by
        rw [← pow_add, Nat.add_sub_of_le hk.le]
      have hk_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
      have hj_ne : (2 : ℝ) ^ (r - k) - 1 ≠ 0 := by
        have hgt : (1 : ℝ) < (2 : ℝ) ^ (r - k) :=
          one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (by omega)
        linarith
      have hne : (2 : ℝ) ^ r - (2 : ℝ) ^ k ≠ 0 :=
        sub_ne_zero.mpr (two_pow_nat_ne hk.ne')
      rw [inv_mul_eq_iff_eq_mul₀ hne, hr_eq]
      field_simp [hj_ne]
    rw [hbij, Finset.prod_neg]
    have hcard : (Finset.Icc 1 r).card = r := by simp
    rw [hcard]
    rfl
  · -- Tail product `r + 1 ≤ k ≤ N`, reindexed via `m = k - r ∈ Icc 1 (N - r)`.
    refine Finset.prod_bij (fun k _ => k - r)
      (fun k hk => by
        rw [Finset.mem_Icc] at hk ⊢; omega)
      (fun k₁ hk₁ k₂ hk₂ heq => by
        rw [Finset.mem_Icc] at hk₁ hk₂; omega)
      (fun m hm => by
        rw [Finset.mem_Icc] at hm
        exact ⟨r + m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun k hk => ?_)
    rw [Finset.mem_Icc] at hk
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
      zero_sub]
    have hk_eq : (2 : ℝ) ^ k = (2 : ℝ) ^ r * (2 : ℝ) ^ (k - r) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    have hr_ne : (2 : ℝ) ^ r ≠ 0 := by positivity
    have hm_ne : (2 : ℝ) ^ (k - r) ≠ 0 := by positivity
    have hgt : (1 : ℝ) < (2 : ℝ) ^ (k - r) :=
      one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (by omega)
    have hm1_ne : -1 + (2 : ℝ) ^ (k - r) ≠ 0 := by linarith
    have h1_ne : (1 : ℝ) - ((2 : ℝ) ^ (k - r))⁻¹ ≠ 0 := by
      have hinv_lt : ((2 : ℝ) ^ (k - r))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
      linarith
    have hdiff_ne : (2 : ℝ) ^ r - (2 : ℝ) ^ k ≠ 0 :=
      sub_ne_zero.mpr (two_pow_nat_ne (by omega))
    rw [inv_mul_eq_iff_eq_mul₀ hdiff_ne, hk_eq]
    field_simp [hm_ne, h1_ne, hm1_ne]
    ring

lemma finite_seeley_lagrange_moment {N m : ℕ} (hmN : m ≤ N) :
    ∑ r ∈ Finset.range (N + 1),
      (seeleyHeadProd r * seeleyTailPartial (N - r)) * ((2 : ℝ) ^ r) ^ m =
      if m = 0 then 1 else 0 := by
  let Q : Polynomial ℝ :=
    Polynomial.X ^ m -
      ∑ r ∈ Finset.range (N + 1),
        Polynomial.C (((2 : ℝ) ^ r) ^ m) * lagrangeBasisPoly N r
  have hX_deg : ∀ k : ℕ, (Polynomial.X ^ k : Polynomial ℝ).degree ≤ (k : WithBot ℕ) := by
    intro k
    induction k with
    | zero => simp [Polynomial.degree_one]
    | succ k ih =>
        rw [pow_succ]
        calc (Polynomial.X ^ k * Polynomial.X : Polynomial ℝ).degree
            ≤ (Polynomial.X ^ k : Polynomial ℝ).degree + (Polynomial.X : Polynomial ℝ).degree :=
              Polynomial.degree_mul_le _ _
          _ ≤ (k : WithBot ℕ) + (1 : WithBot ℕ) := add_le_add ih Polynomial.degree_X_le
          _ = ((k + 1 : ℕ) : WithBot ℕ) := by push_cast; rfl
  have hQ_deg : Q.degree ≤ (N : WithBot ℕ) := by
    dsimp only [Q]
    refine le_trans (Polynomial.degree_sub_le _ _) (max_le ?_ ?_)
    · exact le_trans (hX_deg m) (Nat.cast_le.mpr hmN)
    · refine le_trans (Polynomial.degree_sum_le _ _) (Finset.sup_le fun r hr => ?_)
      calc (Polynomial.C (((2 : ℝ) ^ r) ^ m) * lagrangeBasisPoly N r).degree
          ≤ (Polynomial.C (((2 : ℝ) ^ r) ^ m)).degree + (lagrangeBasisPoly N r).degree :=
            Polynomial.degree_mul_le _ _
        _ ≤ (0 : WithBot ℕ) + (N : WithBot ℕ) :=
            add_le_add Polynomial.degree_C_le (lagrangeBasisPoly_degree_le hr)
        _ = (N : WithBot ℕ) := zero_add _
  have hQ_roots : ∀ j ∈ Finset.range (N + 1), Polynomial.eval ((2 : ℝ) ^ j) Q = 0 := by
    intro j hj
    dsimp only [Q]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    have hsum : ∑ r ∈ Finset.range (N + 1),
        ((2 : ℝ) ^ r) ^ m * Polynomial.eval ((2 : ℝ) ^ j) (lagrangeBasisPoly N r) =
        ((2 : ℝ) ^ j) ^ m := by
      calc ∑ r ∈ Finset.range (N + 1),
              ((2 : ℝ) ^ r) ^ m * Polynomial.eval ((2 : ℝ) ^ j) (lagrangeBasisPoly N r)
          = ∑ r ∈ Finset.range (N + 1),
              ((2 : ℝ) ^ r) ^ m * (if j = r then 1 else 0) :=
            Finset.sum_congr rfl fun r hr => by rw [lagrangeBasisPoly_eval_node hr hj]
        _ = ((2 : ℝ) ^ j) ^ m := by
            simp only [mul_ite, mul_one, mul_zero]
            rw [Finset.sum_ite_eq (Finset.range (N + 1)) j (fun r => ((2 : ℝ) ^ r) ^ m),
              ite_eq_left_iff.mpr fun h => (h hj).elim]
    rw [hsum, sub_self]
  have hQ_zero : Q = 0 := by
    by_contra hQ_ne
    have hnat_le : Q.natDegree ≤ N := by
      rw [Polynomial.degree_eq_natDegree hQ_ne, Nat.cast_le] at hQ_deg
      exact hQ_deg
    let S : Finset ℝ := (Finset.range (N + 1)).image (fun j : ℕ => (2 : ℝ) ^ j)
    have hS_card : S.card = N + 1 := by
      dsimp only [S]
      rw [Finset.card_image_of_injective _ (fun a b hab => by
        by_contra hne; exact two_pow_nat_ne hne hab), Finset.card_range]
    have hS_sub : S ⊆ Q.roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne]
      exact hQ_roots j hj
    have hcard_le : S.card ≤ Q.natDegree :=
      le_trans (Finset.card_le_card hS_sub)
        (le_trans (Multiset.toFinset_card_le Q.roots) (Polynomial.card_roots' Q))
    omega
  have hev0 : Polynomial.eval 0 Q = 0 := by rw [hQ_zero, Polynomial.eval_zero]
  dsimp only [Q] at hev0
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C] at hev0
  have h0m : (0 : ℝ) ^ m = if m = 0 then 1 else 0 := by
    rcases m with _ | m' <;> simp
  rw [h0m, sub_eq_zero] at hev0
  rw [hev0]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.mem_range] at hr
  rw [lagrangeBasisPoly_eval_zero (by omega), mul_comm]

/-- **Infinite-Lagrange Seeley Moment Theorem (`seeleyWeight_tsum_moment_eq`)**:
For every scale factor `B : ℝ` and every integer moment `m : ℕ`,
`∑' r : ℕ, seeleyWeight r * (B * (2 : ℝ) ^ r) ^ m = if m = 0 then 1 else 0`. -/
theorem seeleyWeight_tsum_moment_eq (B : ℝ) (m : ℕ) :
    ∑' r : ℕ, seeleyWeight r * (B * (2 : ℝ) ^ r) ^ m = if m = 0 then 1 else 0 := by
  suffices hbase : ∑' r : ℕ, seeleyWeight r * ((2 : ℝ) ^ r) ^ m = if m = 0 then 1 else 0 by
    have hrew : (fun r : ℕ => seeleyWeight r * (B * (2 : ℝ) ^ r) ^ m) =
        fun r : ℕ => B ^ m * (seeleyWeight r * ((2 : ℝ) ^ r) ^ m) := by
      funext r; rw [mul_pow]; ring
    rw [hrew, tsum_mul_left, hbase]
    rcases m with _ | m' <;> simp
  obtain ⟨hbd_tail, _, _, htend_tail⟩ := seeleyTailPartial_props
  let f : ℕ → ℕ → ℝ := fun N r =>
    if r ≤ N then (seeleyHeadProd r * seeleyTailPartial (N - r)) * ((2 : ℝ) ^ r) ^ m else 0
  let g : ℕ → ℝ := fun r => seeleyWeight r * ((2 : ℝ) ^ r) ^ m
  let bound : ℕ → ℝ := fun r =>
    Real.exp 2 * ((2 : ℝ) ^ (r * (r - 1) / 2))⁻¹ * ((1 : ℝ) * (2 : ℝ) ^ r) ^ m
  have h_sum : Summable bound := by
    simpa only [bound, abs_one] using summable_inv_two_pow_quad_mul_pow 1 m
  have hab : ∀ r : ℕ, Filter.Tendsto (fun N => f N r) Filter.atTop (nhds (g r)) := by
    intro r
    have hsub : Filter.Tendsto (fun N : ℕ => N - r) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b => ⟨b + r, fun n hn => by omega⟩
    have hterm : Filter.Tendsto
        (fun N : ℕ => (seeleyHeadProd r * seeleyTailPartial (N - r)) * ((2 : ℝ) ^ r) ^ m)
        Filter.atTop (nhds (g r)) :=
      ((tendsto_const_nhds.mul (htend_tail.comp hsub)).mul tendsto_const_nhds)
    refine hterm.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop r] with N hNr
    dsimp only [f]
    exact (ite_eq_left_iff.mpr fun h => (h hNr).elim).symm
  have h_bound : ∀ᶠ N in Filter.atTop, ∀ r : ℕ, ‖f N r‖ ≤ bound r := by
    refine Filter.Eventually.of_forall fun N r => ?_
    dsimp only [f, bound]
    rw [one_mul]
    split_ifs with hrN
    · rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (le_trans zero_le_one (hbd_tail (N - r)).1),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ r) ^ m)]
      have hm1 : |seeleyHeadProd r| * seeleyTailPartial (N - r) ≤
          Real.exp 2 * ((2 : ℝ) ^ (r * (r - 1) / 2))⁻¹ := by
        rw [mul_comm]
        exact mul_le_mul (hbd_tail (N - r)).2 (abs_seeleyHeadProd_le r)
          (abs_nonneg _) (Real.exp_pos 2).le
      exact mul_le_mul_of_nonneg_right hm1 (by positivity)
    · rw [norm_zero]; positivity
  have htend_tsum : Filter.Tendsto (fun N => ∑' r : ℕ, f N r) Filter.atTop (nhds (∑' r : ℕ, g r)) :=
    tendsto_tsum_of_dominated_convergence h_sum hab h_bound
  have hev_const : (fun _ : ℕ => if m = 0 then (1 : ℝ) else 0) =ᶠ[Filter.atTop]
      (fun N : ℕ => ∑' r : ℕ, f N r) := by
    filter_upwards [Filter.eventually_ge_atTop m] with N hmN
    have hsupp : ∀ r ∉ Finset.range (N + 1), f N r = 0 := by
      intro r hr
      rw [Finset.mem_range, not_lt] at hr
      dsimp only [f]
      exact ite_eq_right_iff.mpr fun h => absurd h (by omega)
    rw [tsum_eq_sum hsupp]
    have hcongr : ∑ r ∈ Finset.range (N + 1), f N r =
        ∑ r ∈ Finset.range (N + 1),
          (seeleyHeadProd r * seeleyTailPartial (N - r)) * ((2 : ℝ) ^ r) ^ m :=
      Finset.sum_congr rfl fun r hr => by
        rw [Finset.mem_range] at hr
        dsimp only [f]
        exact ite_eq_left_iff.mpr fun h => absurd (by omega) h
    rw [hcongr, finite_seeley_lagrange_moment hmN]
  exact tendsto_nhds_unique htend_tsum (tendsto_const_nhds.congr' hev_const)

/-! ## Section 5A.2. Mollified Lipschitz Graph and Implicit Regularized Distance `d(u, x)` -/

/-! ### 5A.2a. Rescaled Bump Kernel Operator `mollKernelOp` and All-Order Scaling Bounds -/

/-- Open positive-distance half-space `{(d, x) ∈ ℝ × Vec3 | 0 < d}`. -/
def posDistHalfSpace : Set (ℝ × Vec3) :=
  {p : ℝ × Vec3 | 0 < p.1}

lemma isOpen_posDistHalfSpace : IsOpen posDistHalfSpace :=
  isOpen_lt continuous_const continuous_fst

/-- Coordinate projection `x ↦ x i` as a continuous linear map `Vec3 →L[ℝ] ℝ` (`‖proj i x‖ ≤ ‖x‖`). -/
def vec3CoordCLM (i : Fin 3) : Vec3 →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x => x i
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl }
    1
    (fun x => by
      rw [one_mul]
      exact PiLp.norm_apply_le x i)

@[simp]
lemma vec3CoordCLM_apply (i : Fin 3) (x : Vec3) : vec3CoordCLM i x = x i := rfl

lemma norm_vec3CoordCLM_le (i : Fin 3) : ‖vec3CoordCLM i‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

lemma vec3_eq_sum_basisVec3 (v : Vec3) :
    v = ∑ i : Fin 3, (v i) • basisVec3 i := by
  ext j
  have hsum_apply : (∑ i : Fin 3, (v i) • basisVec3 i) j =
      ∑ i : Fin 3, ((v i) • basisVec3 i) j :=
    map_sum (vec3CoordCLM j) (fun i : Fin 3 => (v i) • basisVec3 i) Finset.univ
  rw [hsum_apply]
  fin_cases j <;> simp [basisVec3, EuclideanSpace.single]

/-- Standard `C^∞` unit-integral bump kernel on `Vec3` supported in `ball 0 (3 / 4) ⊂ ball 0 1`. -/
def mollBump0 : ContDiffBump (0 : Vec3) :=
  ⟨1 / 4, 3 / 4, by norm_num, by norm_num⟩

/-- Normalized `C^∞` mollifier `φ_moll : Vec3 → ℝ` (`φ_moll ≥ 0`, `∫ φ_moll = 1`, `supp ⊆ ball 0 (3/4)`). -/
def mollPhi : Vec3 → ℝ :=
  mollBump0.normed volume

/-- Smooth test-kernel predicate: `C^∞` on `Vec3` and vanishing for `(3 / 4 : ℝ) ≤ ‖z‖`. -/
def IsMollTestKernel (ψ : Vec3 → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) ψ ∧ ∀ z : Vec3, (3 / 4 : ℝ) ≤ ‖z‖ → ψ z = 0

lemma isMollTestKernel_mollPhi :
    IsMollTestKernel mollPhi ∧
    (∀ z : Vec3, 0 ≤ mollPhi z) ∧
    (∫ z : Vec3, mollPhi z = 1) := by
  refine ⟨⟨mollBump0.contDiff_normed, fun z hz => ?_⟩,
    mollBump0.nonneg_normed, mollBump0.integral_normed⟩
  dsimp only [mollPhi]
  rw [ContDiffBump.normed_def, mollBump0.zero_of_le_dist (by simpa [mollBump0, dist_zero_right] using hz),
    zero_div]

lemma isMollTestKernel_fderiv_zero {ψ : Vec3 → ℝ} (hψ : IsMollTestKernel ψ)
    {z : Vec3} (hz : (3 / 4 : ℝ) ≤ ‖z‖) :
    fderiv ℝ ψ z = 0 := by
  have hgt : ∀ w : Vec3, (3 / 4 : ℝ) < ‖w‖ → fderiv ℝ ψ w = 0 := by
    intro w hw
    have hopen : IsOpen {u : Vec3 | (3 / 4 : ℝ) < ‖u‖} :=
      isOpen_lt continuous_const continuous_norm
    have hev : ψ =ᶠ[nhds w] Function.const Vec3 (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hw] with u hu
      exact hψ.2 u (le_of_lt hu)
    rw [hev.fderiv_eq, fderiv_const, Pi.zero_apply]
  have hz_ne : z ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hz; norm_num at hz
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  let seq : ℕ → Vec3 := fun k => (1 + ((k : ℝ) + 1)⁻¹) • z
  have hseq_tend : Filter.Tendsto seq Filter.atTop (nhds z) := by
    have h1 : Filter.Tendsto (fun k : ℕ => (1 : ℝ) + ((k : ℝ) + 1)⁻¹) Filter.atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    rw [add_zero] at h1
    have h2 := h1.smul_const z
    rw [one_smul] at h2
    exact h2
  have hfd_cont : Continuous (fderiv ℝ ψ) :=
    (hψ.1.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).continuous_fderiv one_ne_zero
  have hfd_tend : Filter.Tendsto (fun k => fderiv ℝ ψ (seq k)) Filter.atTop (nhds (fderiv ℝ ψ z)) :=
    (hfd_cont.tendsto z).comp hseq_tend
  have hfd_zero : ∀ k : ℕ, fderiv ℝ ψ (seq k) = 0 := by
    intro k
    apply hgt (seq k)
    dsimp only [seq]
    have hc_pos : 0 < (1 : ℝ) + ((k : ℝ) + 1)⁻¹ := by positivity
    rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
    have hgt1 : 1 < (1 : ℝ) + ((k : ℝ) + 1)⁻¹ := by
      have hi : 0 < ((k : ℝ) + 1)⁻¹ := by positivity
      linarith
    calc (3 / 4 : ℝ) ≤ 1 * ‖z‖ := by rw [one_mul]; exact hz
      _ < (1 + ((k : ℝ) + 1)⁻¹) * ‖z‖ := mul_lt_mul_of_pos_right hgt1 hz_pos
  exact tendsto_nhds_unique hfd_tend (tendsto_const_nhds.congr fun k => (hfd_zero k).symm)

/-- Spatial step kernel `(Ψ_y i ψ)(z) = ∂_{z^i} ψ(z)`. -/
def mollStepY (i : Fin 3) (ψ : Vec3 → ℝ) (z : Vec3) : ℝ :=
  fderiv ℝ ψ z (basisVec3 i)

/-- Distance step kernel `(Ψ_d n ψ)(z) = -n ψ(z) - z · ∇ψ(z)`. -/
def mollStepD (n : ℕ) (ψ : Vec3 → ℝ) (z : Vec3) : ℝ :=
  -(n : ℝ) * ψ z - fderiv ℝ ψ z z

lemma isMollTestKernel_mollStepY (i : Fin 3) {ψ : Vec3 → ℝ} (hψ : IsMollTestKernel ψ) :
    IsMollTestKernel (mollStepY i ψ) := by
  refine ⟨?_, fun z hz => ?_⟩
  · let ev_i : (Vec3 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (basisVec3 i)
    exact ev_i.contDiff.comp (hψ.1.fderiv_right (m := (⊤ : ℕ∞)) (by simp))
  · dsimp only [mollStepY]
    rw [isMollTestKernel_fderiv_zero hψ hz, _root_.zero_apply]

lemma isMollTestKernel_mollStepD (n : ℕ) {ψ : Vec3 → ℝ} (hψ : IsMollTestKernel ψ) :
    IsMollTestKernel (mollStepD n ψ) := by
  refine ⟨?_, fun z hz => ?_⟩
  · have hfd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ ψ) :=
      hψ.1.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
    have heval : ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec3 => fderiv ℝ ψ z z) :=
      hfd.clm_apply contDiff_id
    exact (contDiff_const.mul hψ.1).sub heval
  · dsimp only [mollStepD]
    rw [hψ.2 z hz, isMollTestKernel_fderiv_zero hψ hz, _root_.zero_apply]
    ring

lemma isMollTestKernel_hasCompactSupport_and_bounds {ψ : Vec3 → ℝ} (hψ : IsMollTestKernel ψ) :
    HasCompactSupport ψ ∧
    Integrable ψ volume ∧
    Integrable (fun z : Vec3 => |ψ z|) volume ∧
    ∃ M_ψ : ℝ, 0 ≤ M_ψ ∧ (∀ z : Vec3, |ψ z| ≤ M_ψ) ∧ (∀ z : Vec3, ‖fderiv ℝ ψ z‖ ≤ M_ψ) := by
  have hcs : HasCompactSupport ψ :=
    HasCompactSupport.intro (isCompact_closedBall (0 : Vec3) 1) fun z hz => by
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
      exact hψ.2 z (by linarith)
  have hint : Integrable ψ volume := hψ.1.continuous.integrable_of_hasCompactSupport hcs
  have hint_abs : Integrable (fun z : Vec3 => |ψ z|) volume := hint.norm
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : Vec3) 1).exists_bound_of_continuousOn
    hψ.1.continuous.continuousOn
  have hfd_cont : Continuous (fderiv ℝ ψ) :=
    (hψ.1.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).continuous_fderiv one_ne_zero
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall (0 : Vec3) 1).exists_bound_of_continuousOn
    hfd_cont.continuousOn
  let M_ψ : ℝ := max 0 (max M₁ M₂)
  refine ⟨hcs, hint, hint_abs, M_ψ, le_max_left _ _, fun z => ?_, fun z => ?_⟩
  · by_cases hz : z ∈ Metric.closedBall (0 : Vec3) 1
    · exact le_trans (by simpa [Real.norm_eq_abs] using hM₁ z hz)
        (le_trans (le_max_left M₁ M₂) (le_max_right 0 _))
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
      rw [hψ.2 z (by linarith), abs_zero]
      exact le_max_left _ _
  · by_cases hz : z ∈ Metric.closedBall (0 : Vec3) 1
    · exact le_trans (hM₂ z hz) (le_trans (le_max_right M₁ M₂) (le_max_right 0 _))
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
      rw [isMollTestKernel_fderiv_zero hψ (by linarith), norm_zero]
      exact le_max_left _ _

/-- Raw spatial convolution integral `∫ w : Vec3, g w * ψ (p.1⁻¹ • (p.2 - w))`. -/
def mollRawInt (ψ : Vec3 → ℝ) (g : Vec3 → ℝ) (p : ℝ × Vec3) : ℝ :=
  ∫ w : Vec3, g w * ψ (p.1⁻¹ • (p.2 - w))

/-- Rescaled kernel operator `(I_g n ψ)(d, x) = (d⁻¹)^n * ∫ w : Vec3, g w * ψ (d⁻¹ • (x - w))`. -/
def mollKernelOp (n : ℕ) (ψ : Vec3 → ℝ) (g : Vec3 → ℝ) (p : ℝ × Vec3) : ℝ :=
  (p.1⁻¹) ^ n * mollRawInt ψ g p

lemma finrank_vec3_eq_three : Module.finrank ℝ Vec3 = 3 := by
  simp [Vec3]

lemma mollKernelOp_eq_z_integral (k : ℕ) (ψ : Vec3 → ℝ) (g : Vec3 → ℝ)
    {p : ℝ × Vec3} (hp : p ∈ posDistHalfSpace) :
    mollKernelOp (3 + k) ψ g p =
      (p.1⁻¹) ^ k * ∫ z : Vec3, g (p.2 - p.1 • z) * ψ z := by
  have hd_pos : 0 < p.1 := hp
  have hd_ne : p.1 ≠ 0 := hd_pos.ne'
  dsimp only [mollKernelOp, mollRawInt]
  have hsub : ∫ w : Vec3, g w * ψ (p.1⁻¹ • (p.2 - w)) =
      ∫ u : Vec3, g (p.2 - u) * ψ (p.1⁻¹ • u) := by
    let F : Vec3 → ℝ := fun u => g (p.2 - u) * ψ (p.1⁻¹ • u)
    have h := integral_sub_left_eq_self F volume p.2
    have hcongr : (fun w : Vec3 => F (p.2 - w)) =
        (fun w : Vec3 => g w * ψ (p.1⁻¹ • (p.2 - w))) := by
      funext w
      dsimp only [F]
      rw [sub_sub_cancel]
    rwa [hcongr] at h
  have hscale : ∫ u : Vec3, g (p.2 - u) * ψ (p.1⁻¹ • u) =
      p.1 ^ 3 * ∫ z : Vec3, g (p.2 - p.1 • z) * ψ z := by
    let G : Vec3 → ℝ := fun z => g (p.2 - p.1 • z) * ψ z
    have h := MeasureTheory.Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure Vec3))
      G hd_pos.le
    rw [finrank_vec3_eq_three, smul_eq_mul] at h
    have hcongr : (fun u : Vec3 => G (p.1⁻¹ • u)) =
        (fun u : Vec3 => g (p.2 - u) * ψ (p.1⁻¹ • u)) := by
      funext u
      dsimp only [G]
      rw [smul_inv_smul₀ hd_ne]
    rwa [hcongr] at h
  rw [hsub, hscale, pow_add]
  have hd3_ne : p.1 ^ 3 ≠ 0 := pow_ne_zero 3 hd_ne
  calc ((p.1⁻¹) ^ 3 * (p.1⁻¹) ^ k) * (p.1 ^ 3 * ∫ z : Vec3, g (p.2 - p.1 • z) * ψ z)
      = ((p.1)⁻¹ ^ 3 * p.1 ^ 3) * ((p.1⁻¹) ^ k * ∫ z : Vec3, g (p.2 - p.1 • z) * ψ z) := by ring
    _ = (p.1⁻¹) ^ k * ∫ z : Vec3, g (p.2 - p.1 • z) * ψ z := by
        rw [inv_pow, inv_mul_cancel₀ hd3_ne, one_mul]

lemma integrable_moll_integrand {ψ g : Vec3 → ℝ} (hψ : IsMollTestKernel ψ)
    (hg_cont : Continuous g) {B_g : ℝ} (_hBg_nn : 0 ≤ B_g) (_hg_bd : ∀ w : Vec3, |g w| ≤ B_g)
    {p : ℝ × Vec3} (hp : p ∈ posDistHalfSpace) :
    Integrable (fun w : Vec3 => g w * ψ (p.1⁻¹ • (p.2 - w))) volume := by
  have hd_pos : 0 < p.1 := hp
  have hcont : Continuous (fun w : Vec3 => g w * ψ (p.1⁻¹ • (p.2 - w))) :=
    hg_cont.mul (hψ.1.continuous.comp ((continuous_const.sub continuous_id).const_smul p.1⁻¹))
  have hcs : HasCompactSupport (fun w : Vec3 => g w * ψ (p.1⁻¹ • (p.2 - w))) := by
    refine HasCompactSupport.intro (isCompact_closedBall p.2 p.1) fun w hw => ?_
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm, not_le] at hw
    have hnorm : (3 / 4 : ℝ) ≤ ‖p.1⁻¹ • (p.2 - w)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le)]
      have h1 : (1 : ℝ) < p.1⁻¹ * ‖p.2 - w‖ :=
        (lt_inv_mul_iff₀ hd_pos).mpr (by linarith [hw])
      linarith
    rw [hψ.2 _ hnorm, mul_zero]
  exact hcont.integrable_of_hasCompactSupport hcs

/-- Explicit Fréchet derivative CLM of `mollKernelOp n ψ g` at `p ∈ posDistHalfSpace`. -/
def mollKernelFDerivCLM (n : ℕ) (ψ g : Vec3 → ℝ) (p : ℝ × Vec3) : (ℝ × Vec3) →L[ℝ] ℝ :=
  (mollKernelOp (n + 1) (mollStepD n ψ) g p) • (ContinuousLinearMap.fst ℝ ℝ Vec3) +
    ∑ i : Fin 3,
      (mollKernelOp (n + 1) (mollStepY i ψ) g p) •
        ((vec3CoordCLM i).comp (ContinuousLinearMap.snd ℝ ℝ Vec3))

set_option maxHeartbeats 400000 in
lemma hasFDerivAt_mollKernelOp (n : ℕ) {ψ g : Vec3 → ℝ} (hψ : IsMollTestKernel ψ)
    (hg_cont : Continuous g) {B_g : ℝ} (hBg_nn : 0 ≤ B_g) (hg_bd : ∀ w : Vec3, |g w| ≤ B_g)
    {p₀ : ℝ × Vec3} (hp₀ : p₀ ∈ posDistHalfSpace) :
    HasFDerivAt (mollKernelOp n ψ g) (mollKernelFDerivCLM n ψ g p₀) p₀ := by
  have hd₀_pos : 0 < p₀.1 := hp₀
  obtain ⟨_, _, _, M_ψ, hM_nn, hψ_bd, hfd_bd⟩ := isMollTestKernel_hasCompactSupport_and_bounds hψ
  let fstL : (ℝ × Vec3) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ Vec3
  let sndL (i : Fin 3) : (ℝ × Vec3) →L[ℝ] ℝ :=
    (vec3CoordCLM i).comp (ContinuousLinearMap.snd ℝ ℝ Vec3)
  -- Differentiate `mollRawInt ψ g` under the integral sign on `s = ball p₀ (min (d₀ / 2) 1)`.
  let r_nhd : ℝ := min (p₀.1 / 2) 1
  have hr_pos : 0 < r_nhd := lt_min (half_pos hd₀_pos) zero_lt_one
  let s : Set (ℝ × Vec3) := Metric.ball p₀ r_nhd
  let c0 : (ℝ × Vec3) → Vec3 → ℝ := fun p w =>
    p.1⁻¹ * (g w * (- fderiv ℝ ψ (p.1⁻¹ • (p.2 - w)) (p.1⁻¹ • (p.2 - w))))
  let ci (i : Fin 3) : (ℝ × Vec3) → Vec3 → ℝ := fun p w =>
    p.1⁻¹ * (g w * fderiv ℝ ψ (p.1⁻¹ • (p.2 - w)) (basisVec3 i))
  let F' : (ℝ × Vec3) → Vec3 → ((ℝ × Vec3) →L[ℝ] ℝ) := fun p w =>
    (c0 p w) • fstL + ∑ i : Fin 3, (ci i p w) • sndL i
  have hs_props : ∀ p ∈ s, p₀.1 / 2 < p.1 ∧ p.1 < 2 * p₀.1 ∧ ‖p.2 - p₀.2‖ < 1 := by
    intro p hp
    have hd_lt : |p.1 - p₀.1| < p₀.1 / 2 :=
      lt_of_le_of_lt (by rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _)
        (lt_of_lt_of_le hp (min_le_left _ _))
    have hx_lt : ‖p.2 - p₀.2‖ < 1 :=
      lt_of_le_of_lt (by rw [Prod.dist_eq, ← dist_eq_norm]; exact le_max_right _ _)
        (lt_of_lt_of_le hp (min_le_right _ _))
    exact ⟨by linarith [(abs_lt.mp hd_lt).1], by linarith [(abs_lt.mp hd_lt).2], hx_lt⟩
  let R_ball : ℝ := 2 * p₀.1 + 1
  let M_const : ℝ := (2 / p₀.1) * B_g * M_ψ * (‖fstL‖ + ∑ i : Fin 3, ‖sndL i‖)
  let bound : Vec3 → ℝ := (Metric.closedBall p₀.2 R_ball).indicator (fun _ => M_const)
  have hbound_int : Integrable bound volume := by
    dsimp only [bound]
    rw [integrable_indicator_iff measurableSet_closedBall]
    exact integrableOn_const (hs := measure_closedBall_lt_top.ne)
  have h_pt_diff : ∀ w : Vec3, ∀ p ∈ s,
      HasFDerivAt (fun q : ℝ × Vec3 => g w * ψ (q.1⁻¹ • (q.2 - w))) (F' p w) p := by
    intro w p hp
    obtain ⟨hd_lo, _, _⟩ := hs_props p hp
    have hd_pos : 0 < p.1 := lt_trans (half_pos hd₀_pos) hd_lo
    have hd_ne : p.1 ≠ 0 := hd_pos.ne'
    have hinv_d : HasFDerivAt (fun q : ℝ × Vec3 => q.1⁻¹) (-(p.1 ^ 2)⁻¹ • fstL) p := by
      have h1 : HasDerivAt Inv.inv (-(p.1 ^ 2)⁻¹) p.1 := hasDerivAt_inv hd_ne
      exact h1.comp_hasFDerivAt p fstL.hasFDerivAt
    have hsub_d : HasFDerivAt (fun q : ℝ × Vec3 => q.2 - w)
        (ContinuousLinearMap.snd ℝ ℝ Vec3) p :=
      hasFDerivAt_snd.sub_const w
    have hsmul_d := hinv_d.smul hsub_d
    have hψ_diff : DifferentiableAt ℝ ψ (p.1⁻¹ • (p.2 - w)) :=
      (hψ.1.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiable one_ne_zero _
    have hcomp_d := (hψ_diff.hasFDerivAt.comp p hsmul_d).const_mul (g w)
    refine hcomp_d.congr_fderiv (ContinuousLinearMap.ext fun ⟨δd, δx⟩ => ?_)
    simp only [F', c0, ci, fstL, sndL, _root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.smulRight_apply, _root_.sum_apply,
      vec3CoordCLM_apply, smul_eq_mul]
    have hvec_eq : p.1⁻¹ • δx + (-(p.1 ^ 2)⁻¹ * δd) • (p.2 - w) =
        (- (p.1⁻¹ * δd)) • (p.1⁻¹ • (p.2 - w)) +
          ∑ i : Fin 3, (p.1⁻¹ * δx i) • basisVec3 i := by
      rw [add_comm]
      congr 1
      · rw [smul_smul]
        congr 1
        have hsq : (p.1 ^ 2)⁻¹ = p.1⁻¹ * p.1⁻¹ := by rw [sq, mul_inv]
        rw [hsq]; ring
      · conv_lhs => rw [vec3_eq_sum_basisVec3 δx]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul]
    rw [hvec_eq, map_add, map_smul, map_sum]
    have hsum_lin : ∑ i : Fin 3, (fderiv ℝ ψ (p.1⁻¹ • (p.2 - w))) ((p.1⁻¹ * δx i) • basisVec3 i) =
        ∑ i : Fin 3, (p.1⁻¹ * δx i) * fderiv ℝ ψ (p.1⁻¹ • (p.2 - w)) (basisVec3 i) :=
      Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
    rw [hsum_lin, smul_eq_mul, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ => by ring
  have hc0_int : Integrable (c0 p₀) volume := by
    have hrew : c0 p₀ = fun w =>
        p₀.1⁻¹ * (g w * ((mollStepD 0 ψ) (p₀.1⁻¹ • (p₀.2 - w)))) := by
      funext w
      dsimp only [c0, mollStepD]
      ring
    rw [hrew]
    exact (integrable_moll_integrand (isMollTestKernel_mollStepD 0 hψ) hg_cont hBg_nn hg_bd hp₀).const_mul p₀.1⁻¹
  have hci_int : ∀ i : Fin 3, Integrable (ci i p₀) volume := by
    intro i
    have hrew : ci i p₀ = fun w =>
        p₀.1⁻¹ * (g w * ((mollStepY i ψ) (p₀.1⁻¹ • (p₀.2 - w)))) := rfl
    rw [hrew]
    exact (integrable_moll_integrand (isMollTestKernel_mollStepY i hψ) hg_cont hBg_nn hg_bd hp₀).const_mul p₀.1⁻¹
  have hF'_meas : AEStronglyMeasurable (F' p₀) volume := by
    refine (hc0_int.aestronglyMeasurable.smul_const fstL).add ?_
    exact Finset.aestronglyMeasurable_sum Finset.univ fun i _ =>
      (hci_int i).aestronglyMeasurable.smul_const (sndL i)
  have hraw_fd : HasFDerivAt (mollRawInt ψ g) (∫ w : Vec3, F' p₀ w) p₀ := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (Metric.ball_mem_nhds p₀ hr_pos) ?_
      (integrable_moll_integrand hψ hg_cont hBg_nn hg_bd hp₀)
      hF'_meas ?_ hbound_int
      (Filter.Eventually.of_forall fun w p hp => h_pt_diff w p hp)
    · filter_upwards [Metric.ball_mem_nhds p₀ hr_pos] with p hp
      obtain ⟨hd_lo, _, _⟩ := hs_props p hp
      have hd_pos : 0 < p.1 := lt_trans (half_pos hd₀_pos) hd_lo
      exact (integrable_moll_integrand hψ hg_cont hBg_nn hg_bd hd_pos).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun w p hp => ?_
      obtain ⟨hd_lo, hd_up, hx_lt⟩ := hs_props p hp
      have hd_pos : 0 < p.1 := lt_trans (half_pos hd₀_pos) hd_lo
      by_cases hw : w ∈ Metric.closedBall p₀.2 R_ball
      · dsimp only [bound]
        rw [Set.indicator_of_mem hw]
        have hd_inv_le : p.1⁻¹ ≤ 2 / p₀.1 := by
          have h1 : p.1⁻¹ ≤ (p₀.1 / 2)⁻¹ := inv_anti₀ (half_pos hd₀_pos) hd_lo.le
          have h2 : (p₀.1 / 2)⁻¹ = 2 / p₀.1 := by field_simp [hd₀_pos.ne']
          rwa [h2] at h1
        have hz_case : |fderiv ℝ ψ (p.1⁻¹ • (p.2 - w)) (p.1⁻¹ • (p.2 - w))| ≤ M_ψ := by
          by_cases hzn : (3 / 4 : ℝ) ≤ ‖p.1⁻¹ • (p.2 - w)‖
          · rw [isMollTestKernel_fderiv_zero hψ hzn, _root_.zero_apply, abs_zero]
            exact hM_nn
          · push Not at hzn
            calc |fderiv ℝ ψ (p.1⁻¹ • (p.2 - w)) (p.1⁻¹ • (p.2 - w))|
                ≤ ‖fderiv ℝ ψ (p.1⁻¹ • (p.2 - w))‖ * ‖p.1⁻¹ • (p.2 - w)‖ := by
                  rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm _ _
              _ ≤ M_ψ * 1 := mul_le_mul (hfd_bd _) (by linarith) (norm_nonneg _) hM_nn
              _ = M_ψ := mul_one _
        have hbi_case : ∀ i : Fin 3, |fderiv ℝ ψ (p.1⁻¹ • (p.2 - w)) (basisVec3 i)| ≤ M_ψ := by
          intro i
          have hbn : ‖basisVec3 i‖ ≤ 1 := by
            have hsq : ‖basisVec3 i‖ ^ 2 = 1 := by
              rw [EuclideanSpace.norm_sq_eq]
              fin_cases i <;> simp [basisVec3, EuclideanSpace.single]
            nlinarith [norm_nonneg (basisVec3 i), hsq]
          calc |fderiv ℝ ψ (p.1⁻¹ • (p.2 - w)) (basisVec3 i)|
              ≤ ‖fderiv ℝ ψ (p.1⁻¹ • (p.2 - w))‖ * ‖basisVec3 i‖ := by
                rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm _ _
            _ ≤ M_ψ * 1 := mul_le_mul (hfd_bd _) hbn (norm_nonneg _) hM_nn
            _ = M_ψ := mul_one _
        have hc0_le : |c0 p w| ≤ (2 / p₀.1) * B_g * M_ψ := by
          dsimp only [c0]
          rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (inv_nonneg.mpr hd_pos.le)]
          calc p.1⁻¹ * (|g w| * |fderiv ℝ ψ (p.1⁻¹ • (p.2 - w)) (p.1⁻¹ • (p.2 - w))|)
              ≤ (2 / p₀.1) * (B_g * M_ψ) :=
                mul_le_mul hd_inv_le (mul_le_mul (hg_bd w) hz_case (abs_nonneg _) hBg_nn)
                  (by positivity) (by positivity)
            _ = (2 / p₀.1) * B_g * M_ψ := by ring
        have hci_le : ∀ i : Fin 3, |ci i p w| ≤ (2 / p₀.1) * B_g * M_ψ := by
          intro i
          dsimp only [ci]
          rw [abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hd_pos.le)]
          calc p.1⁻¹ * (|g w| * |fderiv ℝ ψ (p.1⁻¹ • (p.2 - w)) (basisVec3 i)|)
              ≤ (2 / p₀.1) * (B_g * M_ψ) :=
                mul_le_mul hd_inv_le (mul_le_mul (hg_bd w) (hbi_case i) (abs_nonneg _) hBg_nn)
                  (by positivity) (by positivity)
            _ = (2 / p₀.1) * B_g * M_ψ := by ring
        dsimp only [F', M_const]
        calc ‖c0 p w • fstL + ∑ i : Fin 3, ci i p w • sndL i‖
            ≤ ‖c0 p w • fstL‖ + ‖∑ i : Fin 3, ci i p w • sndL i‖ := norm_add_le _ _
          _ ≤ |c0 p w| * ‖fstL‖ + ∑ i : Fin 3, |ci i p w| * ‖sndL i‖ := by
              rw [norm_smul, Real.norm_eq_abs]
              refine add_le_add le_rfl (le_trans (norm_sum_le _ _) ?_)
              refine Finset.sum_le_sum fun i _ => ?_
              rw [norm_smul, Real.norm_eq_abs]
          _ ≤ ((2 / p₀.1) * B_g * M_ψ) * ‖fstL‖ +
                ∑ i : Fin 3, ((2 / p₀.1) * B_g * M_ψ) * ‖sndL i‖ :=
              add_le_add (mul_le_mul_of_nonneg_right hc0_le (norm_nonneg _))
                (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hci_le i) (norm_nonneg _))
          _ = (2 / p₀.1) * B_g * M_ψ * (‖fstL‖ + ∑ i : Fin 3, ‖sndL i‖) := by
              rw [← Finset.mul_sum]; ring
      · dsimp only [bound]
        rw [Set.indicator_of_notMem hw]
        rw [Metric.mem_closedBall, dist_comm, dist_eq_norm, not_le] at hw
        have hpw_gt : p.1 < ‖p.2 - w‖ := by
          have htri : ‖p₀.2 - w‖ ≤ ‖p₀.2 - p.2‖ + ‖p.2 - w‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          rw [norm_sub_rev p₀.2 p.2] at htri
          dsimp only [R_ball] at hw
          linarith
        have hnorm_ge : (3 / 4 : ℝ) ≤ ‖p.1⁻¹ • (p.2 - w)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le)]
          have h1 : (1 : ℝ) < p.1⁻¹ * ‖p.2 - w‖ :=
            (lt_inv_mul_iff₀ hd_pos).mpr (by linarith [hpw_gt])
          linarith
        have hfd0 : fderiv ℝ ψ (p.1⁻¹ • (p.2 - w)) = 0 := isMollTestKernel_fderiv_zero hψ hnorm_ge
        dsimp only [F', c0, ci]
        simp [hfd0]
  -- Evaluate `∫ w, F' p₀ w` into scalar components and combine with `(p.1⁻¹) ^ n`.
  have hint_F' : (∫ w : Vec3, F' p₀ w) =
      (∫ w : Vec3, c0 p₀ w) • fstL + ∑ i : Fin 3, (∫ w : Vec3, ci i p₀ w) • sndL i := by
    have hsum_int : Integrable (fun w => ∑ i : Fin 3, (ci i p₀ w) • sndL i) volume :=
      integrable_finsetSum Finset.univ fun i _ => (hci_int i).smul_const (sndL i)
    dsimp only [F']
    rw [MeasureTheory.integral_add (hc0_int.smul_const fstL) hsum_int,
      integral_smul_const,
      integral_finsetSum Finset.univ (fun i _ => (hci_int i).smul_const (sndL i))]
    congr 1
    exact Finset.sum_congr rfl fun i _ => integral_smul_const _ _
  have hpow_fd : HasFDerivAt (fun p : ℝ × Vec3 => (p.1⁻¹) ^ n)
      ((-(n : ℝ) * (p₀.1⁻¹) ^ (n + 1)) • fstL) p₀ := by
    have h1 : HasDerivAt (fun t : ℝ => (t⁻¹) ^ n) (-(n : ℝ) * (p₀.1⁻¹) ^ (n + 1)) p₀.1 := by
      have hi : HasDerivAt Inv.inv (-(p₀.1 ^ 2)⁻¹) p₀.1 := hasDerivAt_inv hd₀_pos.ne'
      rcases n with _ | k
      · simp only [pow_zero, Nat.cast_zero, neg_zero, zero_mul]
        exact hasDerivAt_const p₀.1 1
      · have hp := hi.pow (k + 1)
        refine hp.congr_deriv ?_
        simp only [Nat.add_sub_cancel]
        have hsq : (p₀.1 ^ 2)⁻¹ = p₀.1⁻¹ * p₀.1⁻¹ := by rw [sq, mul_inv]
        rw [hsq, pow_succ, pow_succ]
        push_cast; ring
    exact h1.comp_hasFDerivAt p₀ fstL.hasFDerivAt
  have hprod_fd := hpow_fd.mul hraw_fd
  refine hprod_fd.congr_fderiv ?_
  rw [hint_F']
  refine ContinuousLinearMap.ext fun ⟨δd, δx⟩ => ?_
  simp only [mollKernelFDerivCLM, _root_.add_apply,
    _root_.smul_apply, _root_.sum_apply,
    ContinuousLinearMap.comp_apply, fstL, sndL,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    vec3CoordCLM_apply, smul_eq_mul]
  -- Match the `δd` coefficient and each `δx i` coefficient.
  have hd_coeff : (-(n : ℝ) * (p₀.1⁻¹) ^ (n + 1)) * mollRawInt ψ g p₀ +
      (p₀.1⁻¹) ^ n * (∫ w : Vec3, c0 p₀ w) =
      mollKernelOp (n + 1) (mollStepD n ψ) g p₀ := by
    dsimp only [mollKernelOp, mollRawInt, c0, mollStepD]
    have hint1 : Integrable (fun w : Vec3 => g w * ψ (p₀.1⁻¹ • (p₀.2 - w))) volume :=
      integrable_moll_integrand hψ hg_cont hBg_nn hg_bd hp₀
    have hint2 : Integrable (fun w : Vec3 =>
        g w * fderiv ℝ ψ (p₀.1⁻¹ • (p₀.2 - w)) (p₀.1⁻¹ • (p₀.2 - w))) volume := by
      have h0 := integrable_moll_integrand (isMollTestKernel_mollStepD 0 hψ)
        hg_cont hBg_nn hg_bd hp₀
      have hrew : (fun w : Vec3 =>
          g w * fderiv ℝ ψ (p₀.1⁻¹ • (p₀.2 - w)) (p₀.1⁻¹ • (p₀.2 - w))) =
          fun w : Vec3 => -(g w * mollStepD 0 ψ (p₀.1⁻¹ • (p₀.2 - w))) := by
        funext w; dsimp only [mollStepD]; ring
      rw [hrew]; exact h0.neg
    have hsplit : ∫ w : Vec3,
        g w * (-(n : ℝ) * ψ (p₀.1⁻¹ • (p₀.2 - w)) -
          fderiv ℝ ψ (p₀.1⁻¹ • (p₀.2 - w)) (p₀.1⁻¹ • (p₀.2 - w))) =
        -(n : ℝ) * (∫ w : Vec3, g w * ψ (p₀.1⁻¹ • (p₀.2 - w))) -
          (∫ w : Vec3, g w * fderiv ℝ ψ (p₀.1⁻¹ • (p₀.2 - w)) (p₀.1⁻¹ • (p₀.2 - w))) := by
      have hrew : (fun w : Vec3 =>
          g w * (-(n : ℝ) * ψ (p₀.1⁻¹ • (p₀.2 - w)) -
            fderiv ℝ ψ (p₀.1⁻¹ • (p₀.2 - w)) (p₀.1⁻¹ • (p₀.2 - w)))) =
          fun w : Vec3 =>
            (-(n : ℝ)) * (g w * ψ (p₀.1⁻¹ • (p₀.2 - w))) -
              (g w * fderiv ℝ ψ (p₀.1⁻¹ • (p₀.2 - w)) (p₀.1⁻¹ • (p₀.2 - w))) := by
        funext w; ring
      rw [hrew, MeasureTheory.integral_sub (hint1.const_mul (-(n : ℝ))) hint2,
        MeasureTheory.integral_const_mul]
    have hc0_pull : ∫ w : Vec3,
        p₀.1⁻¹ * (g w * -fderiv ℝ ψ (p₀.1⁻¹ • (p₀.2 - w)) (p₀.1⁻¹ • (p₀.2 - w))) =
        -p₀.1⁻¹ * ∫ w : Vec3,
          g w * fderiv ℝ ψ (p₀.1⁻¹ • (p₀.2 - w)) (p₀.1⁻¹ • (p₀.2 - w)) := by
      have hrew : (fun w : Vec3 =>
          p₀.1⁻¹ * (g w * -fderiv ℝ ψ (p₀.1⁻¹ • (p₀.2 - w)) (p₀.1⁻¹ • (p₀.2 - w)))) =
          fun w : Vec3 =>
            (-p₀.1⁻¹) * (g w * fderiv ℝ ψ (p₀.1⁻¹ • (p₀.2 - w)) (p₀.1⁻¹ • (p₀.2 - w))) := by
        funext w; ring
      rw [hrew, MeasureTheory.integral_const_mul]
    rw [hsplit, hc0_pull, pow_succ]
    ring
  have hxi_coeff : ∀ i : Fin 3,
      (p₀.1⁻¹) ^ n * (∫ w : Vec3, ci i p₀ w) =
      mollKernelOp (n + 1) (mollStepY i ψ) g p₀ := by
    intro i
    dsimp only [mollKernelOp, mollRawInt, ci, mollStepY]
    rw [MeasureTheory.integral_const_mul, pow_succ]
    ring
  calc (p₀.1⁻¹) ^ n * ((∫ w : Vec3, c0 p₀ w) * δd +
            ∑ i : Fin 3, (∫ w : Vec3, ci i p₀ w) * δx i) +
          mollRawInt ψ g p₀ * (-(n : ℝ) * (p₀.1⁻¹) ^ (n + 1) * δd)
      = ((-(n : ℝ) * (p₀.1⁻¹) ^ (n + 1)) * mollRawInt ψ g p₀ +
          (p₀.1⁻¹) ^ n * (∫ w : Vec3, c0 p₀ w)) * δd +
          ∑ i : Fin 3, ((p₀.1⁻¹) ^ n * (∫ w : Vec3, ci i p₀ w)) * δx i := by
        rw [mul_add, Finset.mul_sum]
        have hsum_eq : ∑ i : Fin 3, (p₀.1⁻¹) ^ n * ((∫ w : Vec3, ci i p₀ w) * δx i) =
            ∑ i : Fin 3, ((p₀.1⁻¹) ^ n * (∫ w : Vec3, ci i p₀ w)) * δx i :=
          Finset.sum_congr rfl fun i _ => by ring
        rw [hsum_eq]; ring
    _ = mollKernelOp (n + 1) (mollStepD n ψ) g p₀ * δd +
          ∑ i : Fin 3, mollKernelOp (n + 1) (mollStepY i ψ) g p₀ * δx i := by
        rw [hd_coeff]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by rw [hxi_coeff i]

lemma continuousOn_mollKernelOp (n : ℕ) {ψ g : Vec3 → ℝ} (hψ : IsMollTestKernel ψ)
    (hg_cont : Continuous g) {B_g : ℝ} (hBg_nn : 0 ≤ B_g) (hg_bd : ∀ w : Vec3, |g w| ≤ B_g) :
    ContinuousOn (mollKernelOp n ψ g) posDistHalfSpace :=
  fun _ hp₀ => (hasFDerivAt_mollKernelOp n hψ hg_cont hBg_nn hg_bd hp₀).continuousAt.continuousWithinAt

lemma contDiffOn_mollKernelOp_top (n : ℕ) {ψ g : Vec3 → ℝ} (hψ : IsMollTestKernel ψ)
    (hg_cont : Continuous g) {B_g : ℝ} (hBg_nn : 0 ≤ B_g) (hg_bd : ∀ w : Vec3, |g w| ≤ B_g) :
    ContDiffOn ℝ (⊤ : ℕ∞) (mollKernelOp n ψ g) posDistHalfSpace := by
  have hall_k : ∀ (k : ℕ) (m : ℕ) (φ : Vec3 → ℝ), IsMollTestKernel φ →
      ContDiffOn ℝ (k : ℕ) (mollKernelOp m φ g) posDistHalfSpace := by
    intro k
    induction k with
    | zero =>
        intro m φ hφ
        exact contDiffOn_zero.mpr (continuousOn_mollKernelOp m hφ hg_cont hBg_nn hg_bd)
    | succ k ih =>
        intro m φ hφ
        push_cast
        rw [contDiffOn_succ_iff_fderiv_of_isOpen isOpen_posDistHalfSpace]
        refine ⟨fun p hp =>
          (hasFDerivAt_mollKernelOp m hφ hg_cont hBg_nn hg_bd hp).differentiableAt.differentiableWithinAt,
          by simp, ?_⟩
        have hfd_eq : ∀ p ∈ posDistHalfSpace,
            fderiv ℝ (mollKernelOp m φ g) p = mollKernelFDerivCLM m φ g p :=
          fun p hp => (hasFDerivAt_mollKernelOp m hφ hg_cont hBg_nn hg_bd hp).fderiv
        refine (ContDiffOn.add ?_ ?_).congr hfd_eq
        · exact (ih (m + 1) (mollStepD m φ) (isMollTestKernel_mollStepD m hφ)).smul contDiffOn_const
        · exact ContDiffOn.sum fun i _ =>
            (ih (m + 1) (mollStepY i φ) (isMollTestKernel_mollStepY i hφ)).smul contDiffOn_const
  exact contDiffOn_infty.mpr fun k => hall_k k n ψ hψ

lemma pderivS_and_pderivY3_mollKernelOp (n : ℕ) {ψ g : Vec3 → ℝ} (hψ : IsMollTestKernel ψ)
    (hg_cont : Continuous g) {B_g : ℝ} (hBg_nn : 0 ≤ B_g) (hg_bd : ∀ w : Vec3, |g w| ≤ B_g)
    {p : ℝ × Vec3} (hp : p ∈ posDistHalfSpace) :
    pderivS (mollKernelOp n ψ g) p = mollKernelOp (n + 1) (mollStepD n ψ) g p ∧
    ∀ i : Fin 3,
      pderivY3 i (mollKernelOp n ψ g) p = mollKernelOp (n + 1) (mollStepY i ψ) g p := by
  have hcd := contDiffOn_mollKernelOp_top n hψ hg_cont hBg_nn hg_bd
  have hfd_eq : fderiv ℝ (mollKernelOp n ψ g) p = mollKernelFDerivCLM n ψ g p :=
    (hasFDerivAt_mollKernelOp n hψ hg_cont hBg_nn hg_bd hp).fderiv
  constructor
  · rw [(contDiffOn_pderivS_top isOpen_posDistHalfSpace hcd).2.1 p hp, hfd_eq]
    simp [mollKernelFDerivCLM]
  · intro i
    rw [(contDiffOn_pderivY3_top isOpen_posDistHalfSpace hcd i).2.1 p hp, hfd_eq]
    simp only [mollKernelFDerivCLM, _root_.add_apply, _root_.smul_apply, _root_.sum_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      vec3CoordCLM_apply, smul_eq_mul, mul_zero, zero_add]
    fin_cases i <;> simp [basisVec3, EuclideanSpace.single]

/-- Iterated spatial test kernel `(Ψ_spatial α ψ)` applying `mollStepY` along `α`. -/
def mollIterSpatialKernel : List (Fin 3) → (Vec3 → ℝ) → (Vec3 → ℝ)
  | [], ψ => ψ
  | i :: α, ψ => mollIterSpatialKernel α (mollStepY i ψ)

/-- Iterated distance test kernel applying `mollStepD` `m` times starting at exponent `n`. -/
def mollIterTimeKernel : ℕ → ℕ → (Vec3 → ℝ) → (Vec3 → ℝ)
  | 0, _, ψ => ψ
  | m + 1, n, ψ => mollIterTimeKernel m (n + 1) (mollStepD n ψ)

/-- Combined `(m, α)` test kernel starting from `(3, mollPhi)`. -/
def mollIterKernel (m : ℕ) (α : List (Fin 3)) : Vec3 → ℝ :=
  mollIterTimeKernel m (3 + α.length) (mollIterSpatialKernel α mollPhi)

lemma isMollTestKernel_mollIterKernel (m : ℕ) (α : List (Fin 3)) :
    IsMollTestKernel (mollIterKernel m α) := by
  have hsp : ∀ (β : List (Fin 3)) (ψ : Vec3 → ℝ), IsMollTestKernel ψ →
      IsMollTestKernel (mollIterSpatialKernel β ψ) := by
    intro β
    induction β with
    | nil => intro ψ hψ; exact hψ
    | cons i β ih => intro ψ hψ; exact ih _ (isMollTestKernel_mollStepY i hψ)
  have htm : ∀ (k n : ℕ) (ψ : Vec3 → ℝ), IsMollTestKernel ψ →
      IsMollTestKernel (mollIterTimeKernel k n ψ) := by
    intro k
    induction k with
    | zero => intro _ ψ hψ; exact hψ
    | succ k ih => intro n ψ hψ; exact ih (n + 1) _ (isMollTestKernel_mollStepD n hψ)
  exact htm m (3 + α.length) _ (hsp α mollPhi isMollTestKernel_mollPhi.1)

lemma iterDeriv_mollKernelOp_eq (m : ℕ) (α : List (Fin 3))
    {g : Vec3 → ℝ} (hg_cont : Continuous g) {B_g : ℝ} (hBg_nn : 0 ≤ B_g)
    (hg_bd : ∀ w : Vec3, |g w| ≤ B_g) :
    ∀ p ∈ posDistHalfSpace,
      iterTimeDeriv m (iterSpatialDeriv3 α (mollKernelOp 3 mollPhi g)) p =
        mollKernelOp (3 + α.length + m) (mollIterKernel m α) g p := by
  have hsp : ∀ (β : List (Fin 3)) (n : ℕ) (ψ : Vec3 → ℝ), IsMollTestKernel ψ →
      ∀ p ∈ posDistHalfSpace,
        iterSpatialDeriv3 β (mollKernelOp n ψ g) p =
          mollKernelOp (n + β.length) (mollIterSpatialKernel β ψ) g p := by
    intro β
    induction β with
    | nil => intro n ψ _ p _; simp [iterSpatialDeriv3, mollIterSpatialKernel]
    | cons i β ih =>
        intro n ψ hψ p hp
        dsimp only [iterSpatialDeriv3, mollIterSpatialKernel, List.length_cons]
        rw [iterSpatialDeriv3_congr_open isOpen_posDistHalfSpace β
          (fun q hq => (pderivS_and_pderivY3_mollKernelOp n hψ hg_cont hBg_nn hg_bd hq).2 i) p hp,
          ih (n + 1) (mollStepY i ψ) (isMollTestKernel_mollStepY i hψ) p hp]
        have hn : n + 1 + β.length = n + (β.length + 1) := by omega
        rw [hn]
  have htm : ∀ (k n : ℕ) (ψ : Vec3 → ℝ), IsMollTestKernel ψ →
      ∀ p ∈ posDistHalfSpace,
        iterTimeDeriv k (mollKernelOp n ψ g) p =
          mollKernelOp (n + k) (mollIterTimeKernel k n ψ) g p := by
    intro k
    induction k with
    | zero => intro n ψ _ p _; simp [iterTimeDeriv, mollIterTimeKernel]
    | succ k ih =>
        intro n ψ hψ p hp
        dsimp only [iterTimeDeriv, mollIterTimeKernel]
        rw [iterTimeDeriv_congr_open isOpen_posDistHalfSpace k
          (fun q hq => (pderivS_and_pderivY3_mollKernelOp n hψ hg_cont hBg_nn hg_bd hq).1) p hp,
          ih (n + 1) (mollStepD n ψ) (isMollTestKernel_mollStepD n hψ) p hp]
        have hn : n + 1 + k = n + (k + 1) := by omega
        rw [hn]
  intro p hp
  rw [iterTimeDeriv_congr_open isOpen_posDistHalfSpace m
    (hsp α 3 mollPhi isMollTestKernel_mollPhi.1) p hp]
  exact htm m (3 + α.length) (mollIterSpatialKernel α mollPhi)
    (by
      have hsp_k : ∀ (β : List (Fin 3)) (ψ : Vec3 → ℝ), IsMollTestKernel ψ →
          IsMollTestKernel (mollIterSpatialKernel β ψ) := by
        intro β; induction β with
        | nil => intro ψ hψ; exact hψ
        | cons i β ih => intro ψ hψ; exact ih _ (isMollTestKernel_mollStepY i hψ)
      exact hsp_k α mollPhi isMollTestKernel_mollPhi.1) p hp

lemma integral_mollIterKernel_eq_zero {m : ℕ} {α : List (Fin 3)}
    (hpos : 1 ≤ m + α.length) :
    ∫ z : Vec3, mollIterKernel m α z = 0 := by
  let g1 : Vec3 → ℝ := fun _ => 1
  have hg1_bd : ∀ w : Vec3, |g1 w| ≤ 1 := fun _ => by simp [g1]
  have hconst1 : ∀ p ∈ posDistHalfSpace, mollKernelOp 3 mollPhi g1 p = 1 := by
    intro p hp
    have hz := mollKernelOp_eq_z_integral 0 mollPhi g1 hp
    simpa only [Nat.add_zero, pow_zero, one_mul, g1, isMollTestKernel_mollPhi.2.2] using hz
  let p₁ : ℝ × Vec3 := ((1 : ℝ), (0 : Vec3))
  have hp₁ : p₁ ∈ posDistHalfSpace := by dsimp only [p₁, posDistHalfSpace]; norm_num
  have hderiv_zero :
      iterTimeDeriv m (iterSpatialDeriv3 α (mollKernelOp 3 mollPhi g1)) p₁ = 0 := by
    have hcongr_sp := iterSpatialDeriv3_congr_open isOpen_posDistHalfSpace α hconst1
    rw [iterTimeDeriv_congr_open isOpen_posDistHalfSpace m hcongr_sp p₁ hp₁]
    rcases α with _ | ⟨i, α'⟩
    · have hm1 : 1 ≤ m := by simpa using hpos
      rcases Nat.exists_eq_add_of_le hm1 with ⟨k, rfl⟩
      dsimp only [iterSpatialDeriv3]
      rw [Nat.add_comm 1 k, iterTimeDeriv]
      have hp0 : ∀ q ∈ posDistHalfSpace, pderivS (fun _ : ℝ × Vec3 => (1 : ℝ)) q = 0 := by
        intro q _; simp [pderivS]
      rw [iterTimeDeriv_congr_open isOpen_posDistHalfSpace k hp0 p₁ hp₁]
      clear hm1 hpos
      induction k with
      | zero => rfl
      | succ k ih =>
          dsimp only [iterTimeDeriv]
          have hz0 : pderivS (fun _ : ℝ × Vec3 => (0 : ℝ)) = fun _ => 0 := by
            funext q; simp [pderivS]
          rw [hz0]; exact ih
    · dsimp only [iterSpatialDeriv3]
      have hy0 : pderivY3 i (fun _ : ℝ × Vec3 => (1 : ℝ)) = fun _ => 0 := by
        funext q; simp [pderivY3]
      rw [hy0]
      have hsp0 : ∀ β : List (Fin 3),
          iterSpatialDeriv3 β (fun _ : ℝ × Vec3 => (0 : ℝ)) = fun _ => 0 := by
        intro β; induction β with
        | nil => rfl
        | cons j β ih =>
            dsimp only [iterSpatialDeriv3]
            have hj0 : pderivY3 j (fun _ : ℝ × Vec3 => (0 : ℝ)) = fun _ => 0 := by
              funext q; simp [pderivY3]
            rw [hj0]; exact ih
      rw [hsp0 α']
      have htm0 : ∀ k : ℕ,
          iterTimeDeriv k (fun _ : ℝ × Vec3 => (0 : ℝ)) = fun _ => 0 := by
        intro k; induction k with
        | zero => rfl
        | succ k ih =>
            dsimp only [iterTimeDeriv]
            have hs0 : pderivS (fun _ : ℝ × Vec3 => (0 : ℝ)) = fun _ => 0 := by
              funext q; simp [pderivS]
            rw [hs0]; exact ih
      rw [htm0 m]
  have hval := iterDeriv_mollKernelOp_eq m α (g := g1) continuous_const zero_le_one hg1_bd p₁ hp₁
  rw [hderiv_zero] at hval
  have hz := mollKernelOp_eq_z_integral (α.length + m) (mollIterKernel m α) g1 hp₁
  have hn_eq : 3 + α.length + m = 3 + (α.length + m) := by omega
  rw [hn_eq, hz] at hval
  dsimp only [p₁, g1] at hval
  simpa using hval.symm

/-- Mollified Lipschitz graph `M_L(d, x) = (I_{L_glob} 3 φ_moll)(d, x)`. -/
def mollGraph (L_glob : Vec3 → ℝ) (p : ℝ × Vec3) : ℝ :=
  mollKernelOp 3 mollPhi L_glob p

/-- Universal `L¹` norm of the first distance kernel `mollStepD 3 mollPhi`. -/
def mollFirstDistConst : ℝ :=
  ∫ z : Vec3, |mollStepD 3 mollPhi z|

lemma mollFirstDistConst_nonneg : 0 ≤ mollFirstDistConst :=
  MeasureTheory.integral_nonneg fun _ => abs_nonneg _

theorem mollGraph_smooth_and_bounds {L_glob : Vec3 → ℝ} {B_L K : ℝ}
    (hB_nn : 0 ≤ B_L) (hK_pos : 0 < K)
    (hL_bd : ∀ x : Vec3, |L_glob x| ≤ B_L)
    (hL_lip : ∀ x₁ x₂ : Vec3, |L_glob x₁ - L_glob x₂| ≤ K * ‖x₁ - x₂‖) :
    ContDiffOn ℝ (⊤ : ℕ∞) (mollGraph L_glob) posDistHalfSpace ∧
    (∀ p ∈ posDistHalfSpace, |mollGraph L_glob p - L_glob p.2| ≤ K * p.1) ∧
    (∀ p₁ ∈ posDistHalfSpace, ∀ p₂ ∈ posDistHalfSpace, p₁.1 = p₂.1 →
      |mollGraph L_glob p₁ - mollGraph L_glob p₂| ≤ K * ‖p₁.2 - p₂.2‖) ∧
    (∀ p ∈ posDistHalfSpace, |pderivS (mollGraph L_glob) p| ≤ K * mollFirstDistConst) ∧
    (∀ (m : ℕ) (α : List (Fin 3)), 1 ≤ m + α.length →
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ p ∈ posDistHalfSpace,
          |iterTimeDeriv m (iterSpatialDeriv3 α (mollGraph L_glob)) p| ≤
            C * (p.1⁻¹) ^ (m + α.length - 1)) := by
  have hL_cont : Continuous L_glob := by
    rw [continuous_iff_continuousAt]; intro x₀
    rw [Metric.continuousAt_iff]; intro ε hε
    refine ⟨ε / K, div_pos hε hK_pos, fun x hx => ?_⟩
    rw [Real.dist_eq]; rw [dist_eq_norm] at hx
    calc |L_glob x - L_glob x₀| ≤ K * ‖x - x₀‖ := hL_lip x x₀
      _ < K * (ε / K) := mul_lt_mul_of_pos_left hx hK_pos
      _ = ε := mul_div_cancel₀ ε hK_pos.ne'
  obtain ⟨hphi_test, hphi_nn, hphi_int1⟩ := isMollTestKernel_mollPhi
  obtain ⟨_, hphi_int, _, _⟩ := isMollTestKernel_hasCompactSupport_and_bounds hphi_test
  refine ⟨contDiffOn_mollKernelOp_top 3 hphi_test hL_cont hB_nn hL_bd, ?_, ?_, ?_, ?_⟩
  · -- `|M_L(d, x) - L_glob x| ≤ K * d`.
    intro p hp
    have hd_pos : 0 < p.1 := hp
    have hz := mollKernelOp_eq_z_integral 0 mollPhi L_glob hp
    change |mollKernelOp 3 mollPhi L_glob p - L_glob p.2| ≤ K * p.1
    rw [show (3 : ℕ) = 3 + 0 from rfl, hz, pow_zero, one_mul]
    have hconst_int : L_glob p.2 = ∫ z : Vec3, L_glob p.2 * mollPhi z := by
      rw [MeasureTheory.integral_const_mul, hphi_int1, mul_one]
    have hint_Lz : Integrable (fun z : Vec3 => L_glob (p.2 - p.1 • z) * mollPhi z) volume := by
      have hc : Continuous (fun z : Vec3 => L_glob (p.2 - p.1 • z) * mollPhi z) :=
        (hL_cont.comp (continuous_const.sub (continuous_id.const_smul p.1))).mul hphi_test.1.continuous
      refine hc.integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.intro (isCompact_closedBall (0 : Vec3) 1) fun z hz => ?_
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
      rw [hphi_test.2 z (by linarith), mul_zero]
    rw [hconst_int, ← MeasureTheory.integral_sub hint_Lz (hphi_int.const_mul (L_glob p.2))]
    calc |∫ z : Vec3, (L_glob (p.2 - p.1 • z) * mollPhi z - L_glob p.2 * mollPhi z)|
        ≤ ∫ z : Vec3, |L_glob (p.2 - p.1 • z) * mollPhi z - L_glob p.2 * mollPhi z| := by
          simpa only [Real.norm_eq_abs] using
            MeasureTheory.norm_integral_le_integral_norm
              (fun z : Vec3 => L_glob (p.2 - p.1 • z) * mollPhi z - L_glob p.2 * mollPhi z)
      _ ≤ ∫ z : Vec3, (K * p.1) * mollPhi z := by
          refine MeasureTheory.integral_mono_of_nonneg
            (Filter.Eventually.of_forall fun _ => abs_nonneg _)
            (hphi_int.const_mul (K * p.1))
            (Filter.Eventually.of_forall fun z => ?_)
          dsimp only
          rw [← sub_mul, abs_mul, abs_of_nonneg (hphi_nn z)]
          by_cases hzn : (3 / 4 : ℝ) ≤ ‖z‖
          · rw [hphi_test.2 z hzn, mul_zero, mul_zero]
          · push Not at hzn
            have hlip := hL_lip (p.2 - p.1 • z) p.2
            have hdiff : (p.2 - p.1 • z) - p.2 = -(p.1 • z) := by abel
            rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg hd_pos.le] at hlip
            have hle : K * (p.1 * ‖z‖) ≤ K * p.1 := by
              calc K * (p.1 * ‖z‖) ≤ K * (p.1 * 1) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_left (by linarith) hd_pos.le) hK_pos.le
                _ = K * p.1 := by ring
            exact mul_le_mul_of_nonneg_right (le_trans hlip hle) (hphi_nn z)
      _ = K * p.1 := by rw [MeasureTheory.integral_const_mul, hphi_int1, mul_one]
  · -- Spatial `K`-Lipschitz of `M_L(d, ·)` at fixed `d > 0`.
    intro p₁ hp₁ p₂ hp₂ hd_eq
    have hz1 : mollGraph L_glob p₁ = ∫ z : Vec3, L_glob (p₁.2 - p₁.1 • z) * mollPhi z := by
      have h := mollKernelOp_eq_z_integral 0 mollPhi L_glob hp₁
      simpa only [mollGraph, Nat.add_zero, pow_zero, one_mul] using h
    have hz2 : mollGraph L_glob p₂ = ∫ z : Vec3, L_glob (p₂.2 - p₁.1 • z) * mollPhi z := by
      have h := mollKernelOp_eq_z_integral 0 mollPhi L_glob hp₂
      rw [← hd_eq] at h
      simpa only [mollGraph, Nat.add_zero, pow_zero, one_mul] using h
    rw [hz1, hz2]
    have hint_p : ∀ x : Vec3, Integrable (fun z : Vec3 => L_glob (x - p₁.1 • z) * mollPhi z) volume := by
      intro x
      have hc : Continuous (fun z : Vec3 => L_glob (x - p₁.1 • z) * mollPhi z) :=
        (hL_cont.comp (continuous_const.sub (continuous_id.const_smul p₁.1))).mul hphi_test.1.continuous
      refine hc.integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.intro (isCompact_closedBall (0 : Vec3) 1) fun z hz => ?_
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
      rw [hphi_test.2 z (by linarith), mul_zero]
    rw [← MeasureTheory.integral_sub (hint_p p₁.2) (hint_p p₂.2)]
    calc |∫ z : Vec3, (L_glob (p₁.2 - p₁.1 • z) * mollPhi z - L_glob (p₂.2 - p₁.1 • z) * mollPhi z)|
        ≤ ∫ z : Vec3, |L_glob (p₁.2 - p₁.1 • z) * mollPhi z - L_glob (p₂.2 - p₁.1 • z) * mollPhi z| := by
          simpa only [Real.norm_eq_abs] using
            MeasureTheory.norm_integral_le_integral_norm
              (fun z : Vec3 => L_glob (p₁.2 - p₁.1 • z) * mollPhi z - L_glob (p₂.2 - p₁.1 • z) * mollPhi z)
      _ ≤ ∫ z : Vec3, (K * ‖p₁.2 - p₂.2‖) * mollPhi z := by
          refine MeasureTheory.integral_mono_of_nonneg
            (Filter.Eventually.of_forall fun _ => abs_nonneg _)
            (hphi_int.const_mul (K * ‖p₁.2 - p₂.2‖))
            (Filter.Eventually.of_forall fun z => ?_)
          dsimp only
          rw [← sub_mul, abs_mul, abs_of_nonneg (hphi_nn z)]
          have hlip := hL_lip (p₁.2 - p₁.1 • z) (p₂.2 - p₁.1 • z)
          have hdiff : (p₁.2 - p₁.1 • z) - (p₂.2 - p₁.1 • z) = p₁.2 - p₂.2 := by abel
          rw [hdiff] at hlip
          exact mul_le_mul_of_nonneg_right hlip (hphi_nn z)
      _ = K * ‖p₁.2 - p₂.2‖ := by rw [MeasureTheory.integral_const_mul, hphi_int1, mul_one]
  · -- First distance derivative bound `|pderivS (mollGraph L_glob) p| ≤ K * mollFirstDistConst`.
    intro p hp
    have hd_pos : 0 < p.1 := hp
    have heq := iterDeriv_mollKernelOp_eq 1 [] hL_cont hB_nn hL_bd p hp
    dsimp only [iterTimeDeriv, iterSpatialDeriv3, List.length_nil] at heq
    change |pderivS (mollKernelOp 3 mollPhi L_glob) p| ≤ K * mollFirstDistConst
    rw [heq]
    have hz := mollKernelOp_eq_z_integral 1 (mollIterKernel 1 []) L_glob hp
    rw [show (3 + 0 + 1 : ℕ) = 3 + 1 from rfl, hz, pow_one]
    have hker_eq : mollIterKernel 1 [] = mollStepD 3 mollPhi := rfl
    have hzero := integral_mollIterKernel_eq_zero (m := 1) (α := []) (by norm_num)
    have htest1 := isMollTestKernel_mollIterKernel 1 []
    obtain ⟨_, hint1, hint1_abs, _⟩ := isMollTestKernel_hasCompactSupport_and_bounds htest1
    have hint_Lz : Integrable (fun z : Vec3 => L_glob (p.2 - p.1 • z) * mollIterKernel 1 [] z) volume := by
      have hc : Continuous (fun z : Vec3 => L_glob (p.2 - p.1 • z) * mollIterKernel 1 [] z) :=
        (hL_cont.comp (continuous_const.sub (continuous_id.const_smul p.1))).mul htest1.1.continuous
      refine hc.integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.intro (isCompact_closedBall (0 : Vec3) 1) fun z hz => ?_
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
      rw [htest1.2 z (by linarith), mul_zero]
    have hsub0 : ∫ z : Vec3, L_glob (p.2 - p.1 • z) * mollIterKernel 1 [] z =
        ∫ z : Vec3, (L_glob (p.2 - p.1 • z) - L_glob p.2) * mollIterKernel 1 [] z := by
      have hconst0 : ∫ z : Vec3, L_glob p.2 * mollIterKernel 1 [] z = 0 := by
        rw [MeasureTheory.integral_const_mul, hzero, mul_zero]
      have hrw : (fun z : Vec3 => (L_glob (p.2 - p.1 • z) - L_glob p.2) * mollIterKernel 1 [] z) =
          fun z : Vec3 => L_glob (p.2 - p.1 • z) * mollIterKernel 1 [] z -
            L_glob p.2 * mollIterKernel 1 [] z := by
        funext z; ring
      rw [hrw, MeasureTheory.integral_sub hint_Lz (hint1.const_mul (L_glob p.2)), hconst0, sub_zero]
    rw [hsub0, abs_mul, abs_of_nonneg (inv_nonneg.mpr hd_pos.le)]
    have hint_bd : |∫ z : Vec3, (L_glob (p.2 - p.1 • z) - L_glob p.2) * mollIterKernel 1 [] z| ≤
        (K * p.1) * mollFirstDistConst := by
      calc |∫ z : Vec3, (L_glob (p.2 - p.1 • z) - L_glob p.2) * mollIterKernel 1 [] z|
          ≤ ∫ z : Vec3, |(L_glob (p.2 - p.1 • z) - L_glob p.2) * mollIterKernel 1 [] z| := by
            simpa only [Real.norm_eq_abs] using
              MeasureTheory.norm_integral_le_integral_norm
                (fun z : Vec3 => (L_glob (p.2 - p.1 • z) - L_glob p.2) * mollIterKernel 1 [] z)
        _ ≤ ∫ z : Vec3, (K * p.1) * |mollIterKernel 1 [] z| := by
            refine MeasureTheory.integral_mono_of_nonneg
              (Filter.Eventually.of_forall fun _ => abs_nonneg _)
              (hint1_abs.const_mul (K * p.1))
              (Filter.Eventually.of_forall fun z => ?_)
            dsimp only
            rw [abs_mul]
            by_cases hzn : (3 / 4 : ℝ) ≤ ‖z‖
            · rw [htest1.2 z hzn, abs_zero, mul_zero, mul_zero]
            · push Not at hzn
              have hlip := hL_lip (p.2 - p.1 • z) p.2
              have hdiff : (p.2 - p.1 • z) - p.2 = -(p.1 • z) := by abel
              rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg hd_pos.le] at hlip
              have hle : K * (p.1 * ‖z‖) ≤ K * p.1 := by
                calc K * (p.1 * ‖z‖) ≤ K * (p.1 * 1) :=
                      mul_le_mul_of_nonneg_left
                        (mul_le_mul_of_nonneg_left (by linarith) hd_pos.le) hK_pos.le
                  _ = K * p.1 := by ring
              exact mul_le_mul_of_nonneg_right (le_trans hlip hle) (abs_nonneg _)
        _ = (K * p.1) * mollFirstDistConst := by
            rw [MeasureTheory.integral_const_mul, hker_eq]; rfl
    calc p.1⁻¹ * |∫ z : Vec3, (L_glob (p.2 - p.1 • z) - L_glob p.2) * mollIterKernel 1 [] z|
        ≤ p.1⁻¹ * ((K * p.1) * mollFirstDistConst) :=
          mul_le_mul_of_nonneg_left hint_bd (inv_nonneg.mpr hd_pos.le)
      _ = K * mollFirstDistConst := by
          have hne : p.1 ≠ 0 := hd_pos.ne'
          field_simp [hne]
  · -- General `(m, α)` scaling bound (`1 ≤ m + α.length`).
    intro m α hpos
    let ψ_ma := mollIterKernel m α
    have htest : IsMollTestKernel ψ_ma := isMollTestKernel_mollIterKernel m α
    obtain ⟨_, hint_ma, hint_ma_abs, _⟩ := isMollTestKernel_hasCompactSupport_and_bounds htest
    let C_ma : ℝ := K * ∫ z : Vec3, |ψ_ma z|
    have hC_nn : 0 ≤ C_ma :=
      mul_nonneg hK_pos.le (MeasureTheory.integral_nonneg fun _ => abs_nonneg _)
    refine ⟨C_ma, hC_nn, fun p hp => ?_⟩
    have hd_pos : 0 < p.1 := hp
    have heq := iterDeriv_mollKernelOp_eq m α hL_cont hB_nn hL_bd p hp
    change |iterTimeDeriv m (iterSpatialDeriv3 α (mollKernelOp 3 mollPhi L_glob)) p| ≤ _
    rw [heq]
    have hz := mollKernelOp_eq_z_integral (α.length + m) ψ_ma L_glob hp
    have hn_eq : 3 + α.length + m = 3 + (α.length + m) := by omega
    rw [hn_eq, hz]
    have hzero : ∫ z : Vec3, ψ_ma z = 0 := integral_mollIterKernel_eq_zero hpos
    have hint_Lz : Integrable (fun z : Vec3 => L_glob (p.2 - p.1 • z) * ψ_ma z) volume := by
      have hc : Continuous (fun z : Vec3 => L_glob (p.2 - p.1 • z) * ψ_ma z) :=
        (hL_cont.comp (continuous_const.sub (continuous_id.const_smul p.1))).mul htest.1.continuous
      refine hc.integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.intro (isCompact_closedBall (0 : Vec3) 1) fun z hz => ?_
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
      rw [htest.2 z (by linarith), mul_zero]
    have hsub0 : ∫ z : Vec3, L_glob (p.2 - p.1 • z) * ψ_ma z =
        ∫ z : Vec3, (L_glob (p.2 - p.1 • z) - L_glob p.2) * ψ_ma z := by
      have hconst0 : ∫ z : Vec3, L_glob p.2 * ψ_ma z = 0 := by
        rw [MeasureTheory.integral_const_mul, hzero, mul_zero]
      have hrw : (fun z : Vec3 => (L_glob (p.2 - p.1 • z) - L_glob p.2) * ψ_ma z) =
          fun z : Vec3 => L_glob (p.2 - p.1 • z) * ψ_ma z - L_glob p.2 * ψ_ma z := by
        funext z; ring
      rw [hrw, MeasureTheory.integral_sub hint_Lz (hint_ma.const_mul (L_glob p.2)), hconst0, sub_zero]
    rw [hsub0, abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hd_pos.le) _)]
    have hint_bd : |∫ z : Vec3, (L_glob (p.2 - p.1 • z) - L_glob p.2) * ψ_ma z| ≤
        p.1 * C_ma := by
      calc |∫ z : Vec3, (L_glob (p.2 - p.1 • z) - L_glob p.2) * ψ_ma z|
          ≤ ∫ z : Vec3, |(L_glob (p.2 - p.1 • z) - L_glob p.2) * ψ_ma z| := by
            simpa only [Real.norm_eq_abs] using
              MeasureTheory.norm_integral_le_integral_norm
                (fun z : Vec3 => (L_glob (p.2 - p.1 • z) - L_glob p.2) * ψ_ma z)
        _ ≤ ∫ z : Vec3, (K * p.1) * |ψ_ma z| := by
            refine MeasureTheory.integral_mono_of_nonneg
              (Filter.Eventually.of_forall fun _ => abs_nonneg _)
              (hint_ma_abs.const_mul (K * p.1))
              (Filter.Eventually.of_forall fun z => ?_)
            dsimp only
            rw [abs_mul]
            by_cases hzn : (3 / 4 : ℝ) ≤ ‖z‖
            · rw [htest.2 z hzn, abs_zero, mul_zero, mul_zero]
            · push Not at hzn
              have hlip := hL_lip (p.2 - p.1 • z) p.2
              have hdiff : (p.2 - p.1 • z) - p.2 = -(p.1 • z) := by abel
              rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg hd_pos.le] at hlip
              have hle : K * (p.1 * ‖z‖) ≤ K * p.1 := by
                calc K * (p.1 * ‖z‖) ≤ K * (p.1 * 1) :=
                      mul_le_mul_of_nonneg_left
                        (mul_le_mul_of_nonneg_left (by linarith) hd_pos.le) hK_pos.le
                  _ = K * p.1 := by ring
              exact mul_le_mul_of_nonneg_right (le_trans hlip hle) (abs_nonneg _)
        _ = p.1 * C_ma := by
            rw [MeasureTheory.integral_const_mul]; dsimp only [C_ma]; ring
    have hpow_eq : (p.1⁻¹) ^ (α.length + m) * p.1 = (p.1⁻¹) ^ (m + α.length - 1) := by
      have hk : α.length + m = (m + α.length - 1) + 1 := by omega
      rw [hk, pow_succ]
      have hne : p.1 ≠ 0 := hd_pos.ne'
      field_simp [hne]
    calc (p.1⁻¹) ^ (α.length + m) *
            |∫ z : Vec3, (L_glob (p.2 - p.1 • z) - L_glob p.2) * ψ_ma z|
        ≤ (p.1⁻¹) ^ (α.length + m) * (p.1 * C_ma) :=
          mul_le_mul_of_nonneg_left hint_bd (pow_nonneg (inv_nonneg.mpr hd_pos.le) _)
      _ = C_ma * ((p.1⁻¹) ^ (α.length + m) * p.1) := by ring
      _ = C_ma * (p.1⁻¹) ^ (m + α.length - 1) := by rw [hpow_eq]

/-! ### 5A.2b. Implicit Regularized Distance `regDist` on `{u > L_glob x}` and Tip-Centered Clamped Graph -/

/-- Effective mollifier slope `K_moll = max K (K * mollFirstDistConst)`. -/
def mollSlopeK (K : ℝ) : ℝ :=
  max K (K * mollFirstDistConst)

lemma mollSlopeK_bounds {K : ℝ} (hK : 0 < K) :
    0 < mollSlopeK K ∧ K ≤ mollSlopeK K ∧ K * mollFirstDistConst ≤ mollSlopeK K :=
  ⟨lt_of_lt_of_le hK (le_max_left _ _), le_max_left _ _, le_max_right _ _⟩

/-- Strict monotone mollified level function `Φ_m(d, x) = M_L(d, x) + (2 K_moll + 1) d`. -/
def mollLevelMap (L_glob : Vec3 → ℝ) (K : ℝ) (p : ℝ × Vec3) : ℝ :=
  mollGraph L_glob p + (2 * mollSlopeK K + 1) * p.1

/-- Exterior epigraph `{(u, x) ∈ ℝ × Vec3 | L_glob x < u}`. -/
def extEpigraph (L_glob : Vec3 → ℝ) : Set (ℝ × Vec3) :=
  {p : ℝ × Vec3 | L_glob p.2 < p.1}

lemma isOpen_extEpigraph {L_glob : Vec3 → ℝ} (hcont : Continuous L_glob) :
    IsOpen (extEpigraph L_glob) :=
  isOpen_lt (hcont.comp continuous_snd) continuous_fst

open Classical in
/-- Implicit regularized distance `d(u, x)` solving `mollLevelMap L_glob K (d, x) = u` (`d > 0`). -/
def regDist (L_glob : Vec3 → ℝ) (K : ℝ) (p : ℝ × Vec3) : ℝ :=
  if h : ∃ d : ℝ, 0 < d ∧ mollLevelMap L_glob K (d, p.2) = p.1 then Classical.choose h else 0

lemma iterSpatialDeriv3_zero (α : List (Fin 3)) :
    iterSpatialDeriv3 α (fun _ : ℝ × Vec3 => (0 : ℝ)) = fun _ => 0 := by
  induction α with
  | nil => rfl
  | cons i α ih =>
      dsimp only [iterSpatialDeriv3]
      have hy0 : pderivY3 i (fun _ : ℝ × Vec3 => (0 : ℝ)) = fun _ => 0 := by
        funext q; simp [pderivY3]
      rw [hy0]; exact ih

lemma iterTimeDeriv_zero (m : ℕ) :
    iterTimeDeriv m (fun _ : ℝ × Vec3 => (0 : ℝ)) = fun _ => 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
      dsimp only [iterTimeDeriv]
      have hs0 : pderivS (fun _ : ℝ × Vec3 => (0 : ℝ)) = fun _ => 0 := by
        funext q; simp [pderivS]
      rw [hs0]; exact ih

lemma iterDeriv_const_eq_zero {m : ℕ} {α : List (Fin 3)} (c : ℝ) (hpos : 1 ≤ m + α.length) :
    iterTimeDeriv m (iterSpatialDeriv3 α (fun _ : ℝ × Vec3 => c)) = fun _ => 0 := by
  rcases α with _ | ⟨i, α'⟩
  · have hm1 : 1 ≤ m := by simpa using hpos
    rcases Nat.exists_eq_add_of_le hm1 with ⟨k, rfl⟩
    dsimp only [iterSpatialDeriv3]
    rw [Nat.add_comm 1 k, iterTimeDeriv]
    have hs0 : pderivS (fun _ : ℝ × Vec3 => c) = fun _ => 0 := by funext q; simp [pderivS]
    rw [hs0]; exact iterTimeDeriv_zero k
  · dsimp only [iterSpatialDeriv3]
    have hy0 : pderivY3 i (fun _ : ℝ × Vec3 => c) = fun _ => 0 := by funext q; simp [pderivY3]
    rw [hy0, iterSpatialDeriv3_zero α']; exact iterTimeDeriv_zero m

lemma restSplits_and_allSplits_sum_lengths (α : List (Fin 3)) :
    (∀ x ∈ restSplits α, x.1.length + x.2.length = α.length ∧ x.2.length < α.length) ∧
    (∀ x ∈ allSplits α, x.1.length + x.2.length = α.length) := by
  have hr : ∀ β : List (Fin 3),
      ∀ x ∈ restSplits β, x.1.length + x.2.length = β.length ∧ x.2.length < β.length := by
    intro β
    induction β with
    | nil => intro x hx; cases hx
    | cons i β ih =>
        intro x hx
        simp only [restSplits, List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | ⟨y, hy, rfl | rfl⟩
        · simp [Nat.add_comm]
        · obtain ⟨h1, h2⟩ := ih y hy; simp only [List.length_cons]; omega
        · obtain ⟨h1, h2⟩ := ih y hy; simp only [List.length_cons]; omega
  refine ⟨hr α, fun x hx => ?_⟩
  simp only [allSplits, List.mem_cons] at hx
  rcases hx with rfl | hmem
  · simp
  · exact (hr α x hmem).1

/-- Proper-time Leibniz splits excluding the `(0, m)` leading term. -/
def timeRestSplits : ℕ → List (ℕ × ℕ)
  | 0 => []
  | m + 1 => (1, m) :: ((timeRestSplits m).flatMap fun x => [(x.1, x.2 + 1), (x.1 + 1, x.2)])

lemma timeRestSplits_props (m : ℕ) :
    (∀ x ∈ timeRestSplits m, x.1 + x.2 = m ∧ x.2 < m) ∧
    ∀ {O : Set (ℝ × Vec3)}, IsOpen O →
      ∀ {f g : ℝ × Vec3 → ℝ}, ContDiffOn ℝ (⊤ : ℕ∞) f O → ContDiffOn ℝ (⊤ : ℕ∞) g O →
      ∀ p ∈ O,
        iterTimeDeriv m (fun q => f q * g q) p =
          f p * iterTimeDeriv m g p +
            ((timeRestSplits m).map fun x =>
              iterTimeDeriv x.1 f p * iterTimeDeriv x.2 g p).sum := by
  have hlen : ∀ k : ℕ, ∀ x ∈ timeRestSplits k, x.1 + x.2 = k ∧ x.2 < k := by
    intro k
    induction k with
    | zero => intro x hx; simp [timeRestSplits] at hx
    | succ k ih =>
        intro x hx
        simp only [timeRestSplits, List.mem_cons, List.mem_flatMap,
          List.not_mem_nil, or_false] at hx
        rcases hx with rfl | ⟨y, hy, rfl | rfl⟩
        · exact ⟨by omega, by omega⟩
        · obtain ⟨h1, h2⟩ := ih y hy; exact ⟨by omega, by omega⟩
        · obtain ⟨h1, h2⟩ := ih y hy; exact ⟨by omega, by omega⟩
  refine ⟨hlen m, fun {O} hO {f g} hf hg => ?_⟩
  induction m generalizing f g with
  | zero =>
      intro p _
      simp [iterTimeDeriv, timeRestSplits]
  | succ m ih =>
      intro p hp
      rw [iterTimeDeriv_succ_right m,
        pderivS_congr_open hO (ih hf hg) p hp,
        pderivS_add_open hO
          (hf.mul (contDiffOn_iterTimeDeriv_top hO m hg))
          (by
            have hlist_cd : ∀ L : List (ℕ × ℕ),
                ContDiffOn ℝ (⊤ : ℕ∞)
                  (fun q => (L.map fun x => iterTimeDeriv x.1 f q * iterTimeDeriv x.2 g q).sum) O := by
              intro L; induction L with
              | nil => simp; exact contDiffOn_const
              | cons a L ihL =>
                  simp only [List.map_cons, List.sum_cons]
                  exact ((contDiffOn_iterTimeDeriv_top hO a.1 hf).mul
                    (contDiffOn_iterTimeDeriv_top hO a.2 hg)).add ihL
            exact hlist_cd (timeRestSplits m)) p hp,
        pderivS_mul_open hO hf (contDiffOn_iterTimeDeriv_top hO m hg) p hp,
        ← iterTimeDeriv_succ_right m g]
      have hlist_deriv : ∀ L : List (ℕ × ℕ),
          pderivS (fun q => (L.map fun x => iterTimeDeriv x.1 f q * iterTimeDeriv x.2 g q).sum) p =
            ((L.flatMap fun x => [(x.1, x.2 + 1), (x.1 + 1, x.2)]).map fun y =>
              iterTimeDeriv y.1 f p * iterTimeDeriv y.2 g p).sum := by
        intro L
        induction L with
        | nil => simp [pderivS]
        | cons a L ihL =>
            have ha_cd : ContDiffOn ℝ (⊤ : ℕ∞)
                (fun q => iterTimeDeriv a.1 f q * iterTimeDeriv a.2 g q) O :=
              (contDiffOn_iterTimeDeriv_top hO a.1 hf).mul (contDiffOn_iterTimeDeriv_top hO a.2 hg)
            have hL_cd : ContDiffOn ℝ (⊤ : ℕ∞)
                (fun q => (L.map fun x => iterTimeDeriv x.1 f q * iterTimeDeriv x.2 g q).sum) O := by
              clear ihL
              induction L with
              | nil => simp; exact contDiffOn_const
              | cons b L' ih' =>
                  simp only [List.map_cons, List.sum_cons]
                  exact ((contDiffOn_iterTimeDeriv_top hO b.1 hf).mul
                    (contDiffOn_iterTimeDeriv_top hO b.2 hg)).add ih'
            simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append,
              List.sum_append]
            rw [pderivS_add_open hO ha_cd hL_cd p hp, ihL,
              pderivS_mul_open hO (contDiffOn_iterTimeDeriv_top hO a.1 hf)
                (contDiffOn_iterTimeDeriv_top hO a.2 hg) p hp,
              ← iterTimeDeriv_succ_right a.1 f, ← iterTimeDeriv_succ_right a.2 g]
            simp
      rw [hlist_deriv (timeRestSplits m)]
      simp only [timeRestSplits, List.map_cons, List.sum_cons, iterTimeDeriv]
      ring

set_option maxHeartbeats 400000 in
theorem regDist_smooth_and_bounds {L_glob : Vec3 → ℝ} {B_L K : ℝ}
    (hB_nn : 0 ≤ B_L) (hK_pos : 0 < K)
    (hL_bd : ∀ x : Vec3, |L_glob x| ≤ B_L)
    (hL_lip : ∀ x₁ x₂ : Vec3, |L_glob x₁ - L_glob x₂| ≤ K * ‖x₁ - x₂‖) :
    let K_m := mollSlopeK K
    let O_ext := extEpigraph L_glob
    let d_fn := regDist L_glob K
    IsOpen O_ext ∧
    ContDiffOn ℝ (⊤ : ℕ∞) d_fn O_ext ∧
    (∀ p ∈ O_ext,
      0 < d_fn p ∧
      mollLevelMap L_glob K (d_fn p, p.2) = p.1 ∧
      (3 * K_m + 1)⁻¹ * (p.1 - L_glob p.2) ≤ d_fn p ∧
      d_fn p ≤ (K_m + 1)⁻¹ * (p.1 - L_glob p.2)) ∧
    (∀ p₁ ∈ O_ext, ∀ p₂ ∈ O_ext,
      |d_fn p₁ - d_fn p₂| ≤ |p₁.1 - p₂.1| + ‖p₁.2 - p₂.2‖) ∧
    (∀ (m : ℕ) (α : List (Fin 3)), 1 ≤ m + α.length →
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ p ∈ O_ext,
          |iterTimeDeriv m (iterSpatialDeriv3 α d_fn) p| ≤
            C * ((d_fn p)⁻¹) ^ (m + α.length - 1)) := by
  intro K_m O_ext d_fn
  obtain ⟨hKm_pos, hK_le_Km, hKd1_le_Km⟩ := mollSlopeK_bounds hK_pos
  have hL_cont : Continuous L_glob := by
    rw [continuous_iff_continuousAt]; intro x₀
    rw [Metric.continuousAt_iff]; intro ε hε
    refine ⟨ε / K, div_pos hε hK_pos, fun x hx => ?_⟩
    rw [Real.dist_eq]; rw [dist_eq_norm] at hx
    calc |L_glob x - L_glob x₀| ≤ K * ‖x - x₀‖ := hL_lip x x₀
      _ < K * (ε / K) := mul_lt_mul_of_pos_left hx hK_pos
      _ = ε := mul_div_cancel₀ ε hK_pos.ne'
  have hO_open : IsOpen O_ext := isOpen_extEpigraph hL_cont
  obtain ⟨hM_cd, hM_approx, hM_xlip, hM_d1, hM_higher⟩ :=
    mollGraph_smooth_and_bounds hB_nn hK_pos hL_bd hL_lip
  have hlevel_cd : ContDiffOn ℝ (⊤ : ℕ∞) (mollLevelMap L_glob K) posDistHalfSpace :=
    hM_cd.add (contDiffOn_const.mul contDiffOn_fst)
  -- Partial derivative `pderivS (mollLevelMap L_glob K)` and chord lower bound.
  have hlevel_d : ∀ q ∈ posDistHalfSpace,
      HasDerivAt (fun τ : ℝ => mollLevelMap L_glob K (τ, q.2))
        (pderivS (mollGraph L_glob) q + (2 * K_m + 1)) q.1 ∧
      pderivS (mollLevelMap L_glob K) q = pderivS (mollGraph L_glob) q + (2 * K_m + 1) ∧
      K_m + 1 ≤ pderivS (mollLevelMap L_glob K) q ∧
      pderivS (mollLevelMap L_glob K) q ≤ 3 * K_m + 1 := by
    intro q hq
    have hd1 := (contDiffOn_pderivS_top isOpen_posDistHalfSpace hM_cd).1 q hq
    have hd2 : HasDerivAt (fun τ : ℝ => (2 * K_m + 1) * τ) (2 * K_m + 1) q.1 := by
      have h := (hasDerivAt_id q.1).const_mul (2 * K_m + 1)
      rwa [mul_one] at h
    have hsum := hd1.add hd2
    have hpeq : pderivS (mollLevelMap L_glob K) q =
        pderivS (mollGraph L_glob) q + (2 * K_m + 1) := hsum.deriv
    have hbd1 := abs_le.mp (le_trans (hM_d1 q hq) hKd1_le_Km)
    exact ⟨hsum, hpeq, by linarith [hpeq, hbd1.1], by linarith [hpeq, hbd1.2]⟩
  have hlevel_sandwich : ∀ (d : ℝ) (x : Vec3), 0 < d →
      (K_m + 1) * d ≤ mollLevelMap L_glob K (d, x) - L_glob x ∧
      mollLevelMap L_glob K (d, x) - L_glob x ≤ (3 * K_m + 1) * d := by
    intro d x hd
    have hap := abs_le.mp (le_trans (hM_approx (d, x) hd)
      (mul_le_mul_of_nonneg_right hK_le_Km hd.le))
    dsimp only [mollLevelMap, K_m] at hap ⊢
    exact ⟨by linarith [hap.1], by linarith [hap.2]⟩
  have hlevel_chord : ∀ (x : Vec3) {d₁ d₂ : ℝ}, 0 < d₁ → 0 < d₂ →
      (K_m + 1) * |d₁ - d₂| ≤
        |mollLevelMap L_glob K (d₁, x) - mollLevelMap L_glob K (d₂, x)| := by
    intro x d₁ d₂ hd₁ hd₂
    have hmono_le : ∀ {a b : ℝ}, 0 < a → a ≤ b →
        (K_m + 1) * (b - a) ≤
          mollLevelMap L_glob K (b, x) - mollLevelMap L_glob K (a, x) := by
      intro a b ha hab
      have hcont_ab : ContinuousOn
          (fun τ : ℝ => mollLevelMap L_glob K (τ, x) - (K_m + 1) * τ) (Icc a b) :=
        (hlevel_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
          fun τ hτ => lt_of_lt_of_le ha hτ.1).sub (continuousOn_const.mul continuousOn_id)
      have hmon := monotoneOn_of_hasDerivWithinAt_nonneg
        (f' := fun τ => (pderivS (mollGraph L_glob) (τ, x) + (2 * K_m + 1)) - (K_m + 1))
        (convex_Icc a b) hcont_ab
        (fun τ hτ => by
          rw [interior_Icc] at hτ
          have hτ_pos : 0 < τ := lt_trans ha hτ.1
          have hd_l := (hlevel_d (τ, x) hτ_pos).1
          have hd_r : HasDerivAt (fun r : ℝ => (K_m + 1) * r) (K_m + 1) τ := by
            have h := (hasDerivAt_id τ).const_mul (K_m + 1)
            rwa [mul_one] at h
          exact (hd_l.sub hd_r).hasDerivWithinAt)
        (fun τ hτ => by
          rw [interior_Icc] at hτ
          have hτ_pos : 0 < τ := lt_trans ha hτ.1
          have hlo := (hlevel_d (τ, x) hτ_pos).2.2.1
          have heq := (hlevel_d (τ, x) hτ_pos).2.1
          linarith)
        ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
      linarith
    rcases le_total d₁ d₂ with h12 | h21
    · have hm := hmono_le hd₁ h12
      rw [abs_sub_comm d₁ d₂, abs_of_nonneg (sub_nonneg.mpr h12),
        abs_sub_comm (mollLevelMap L_glob K (d₁, x)),
        abs_of_nonneg (le_trans (by positivity) hm)]
      exact hm
    · have hm := hmono_le hd₂ h21
      rw [abs_of_nonneg (sub_nonneg.mpr h21),
        abs_of_nonneg (le_trans (by positivity) hm)]
      exact hm
  -- 1. Pointwise existence, uniqueness, positivity, and sandwich of `d_fn` on `O_ext`.
  have hd_props : ∀ p ∈ O_ext,
      0 < d_fn p ∧
      mollLevelMap L_glob K (d_fn p, p.2) = p.1 ∧
      (3 * K_m + 1)⁻¹ * (p.1 - L_glob p.2) ≤ d_fn p ∧
      d_fn p ≤ (K_m + 1)⁻¹ * (p.1 - L_glob p.2) := by
    intro p hp
    have hgap_pos : 0 < p.1 - L_glob p.2 := sub_pos.mpr hp
    let d_lo : ℝ := (3 * K_m + 1)⁻¹ * (p.1 - L_glob p.2)
    let d_hi : ℝ := (K_m + 1)⁻¹ * (p.1 - L_glob p.2)
    have hd_lo_pos : 0 < d_lo := by dsimp only [d_lo]; positivity
    have hd_le_hi : d_lo ≤ d_hi := by
      dsimp only [d_lo, d_hi]
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ (by positivity) (by linarith [hKm_pos])) hgap_pos.le
    have hval_lo : mollLevelMap L_glob K (d_lo, p.2) ≤ p.1 := by
      have hs := (hlevel_sandwich d_lo p.2 hd_lo_pos).2
      have hmul : (3 * K_m + 1) * d_lo = p.1 - L_glob p.2 := by
        dsimp only [d_lo]
        have hne : 3 * K_m + 1 ≠ 0 := by positivity
        field_simp [hne]
      linarith
    have hval_hi : p.1 ≤ mollLevelMap L_glob K (d_hi, p.2) := by
      have hs := (hlevel_sandwich d_hi p.2 (lt_of_lt_of_le hd_lo_pos hd_le_hi)).1
      have hmul : (K_m + 1) * d_hi = p.1 - L_glob p.2 := by
        dsimp only [d_hi]
        have hne : K_m + 1 ≠ 0 := by positivity
        field_simp [hne]
      linarith
    have hcont_seg : ContinuousOn (fun τ : ℝ => mollLevelMap L_glob K (τ, p.2)) (Icc d_lo d_hi) :=
      hlevel_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun τ hτ => lt_of_lt_of_le hd_lo_pos hτ.1
    have hivt : p.1 ∈ (fun τ : ℝ => mollLevelMap L_glob K (τ, p.2)) '' Icc d_lo d_hi :=
      intermediate_value_Icc hd_le_hi hcont_seg ⟨hval_lo, hval_hi⟩
    rcases hivt with ⟨d₀, hd₀_mem, hd₀_eq⟩
    have hex : ∃ d : ℝ, 0 < d ∧ mollLevelMap L_glob K (d, p.2) = p.1 :=
      ⟨d₀, lt_of_lt_of_le hd_lo_pos hd₀_mem.1, hd₀_eq⟩
    have hchoose_eq : d_fn p = Classical.choose hex := by
      classical
      dsimp only [d_fn, regDist]
      split_ifs
      rfl
    obtain ⟨hd_pos, hd_sol⟩ := Classical.choose_spec hex
    rw [← hchoose_eq] at hd_pos hd_sol
    have hsw := hlevel_sandwich (d_fn p) p.2 hd_pos
    rw [hd_sol] at hsw
    have hlo_b : (3 * K_m + 1)⁻¹ * (p.1 - L_glob p.2) ≤ d_fn p := by
      have hne : 0 < 3 * K_m + 1 := by positivity
      have hm := mul_le_mul_of_nonneg_left hsw.2 (inv_nonneg.mpr hne.le)
      have hrw : (3 * K_m + 1)⁻¹ * ((3 * K_m + 1) * d_fn p) = d_fn p := by
        field_simp [hne.ne']
      rwa [hrw] at hm
    have hhi_b : d_fn p ≤ (K_m + 1)⁻¹ * (p.1 - L_glob p.2) := by
      have hne : 0 < K_m + 1 := by positivity
      have hm := mul_le_mul_of_nonneg_left hsw.1 (inv_nonneg.mpr hne.le)
      have hrw : (K_m + 1)⁻¹ * ((K_m + 1) * d_fn p) = d_fn p := by
        field_simp [hne.ne']
      rwa [hrw] at hm
    exact ⟨hd_pos, hd_sol, hlo_b, hhi_b⟩
  -- 2. Global `1`-Lipschitz continuity of `d_fn` on `O_ext`.
  have hd_lip : ∀ p₁ ∈ O_ext, ∀ p₂ ∈ O_ext,
      |d_fn p₁ - d_fn p₂| ≤ |p₁.1 - p₂.1| + ‖p₁.2 - p₂.2‖ := by
    intro p₁ hp₁ p₂ hp₂
    obtain ⟨hd₁_pos, hsol₁, _, _⟩ := hd_props p₁ hp₁
    obtain ⟨hd₂_pos, hsol₂, _, _⟩ := hd_props p₂ hp₂
    have hch := hlevel_chord p₁.2 hd₁_pos hd₂_pos
    have hxl : |mollLevelMap L_glob K (d_fn p₂, p₂.2) -
        mollLevelMap L_glob K (d_fn p₂, p₁.2)| ≤ K * ‖p₂.2 - p₁.2‖ := by
      dsimp only [mollLevelMap]
      have hrw : (mollGraph L_glob (d_fn p₂, p₂.2) + (2 * K_m + 1) * d_fn p₂) -
            (mollGraph L_glob (d_fn p₂, p₁.2) + (2 * K_m + 1) * d_fn p₂) =
          mollGraph L_glob (d_fn p₂, p₂.2) - mollGraph L_glob (d_fn p₂, p₁.2) := by ring
      rw [hrw]
      exact hM_xlip (d_fn p₂, p₂.2) hd₂_pos (d_fn p₂, p₁.2) hd₂_pos rfl
    rw [norm_sub_rev p₂.2 p₁.2] at hxl
    have htri : |mollLevelMap L_glob K (d_fn p₁, p₁.2) -
        mollLevelMap L_glob K (d_fn p₂, p₁.2)| ≤ |p₁.1 - p₂.1| + K * ‖p₁.2 - p₂.2‖ := by
      have hid : mollLevelMap L_glob K (d_fn p₁, p₁.2) -
          mollLevelMap L_glob K (d_fn p₂, p₁.2) =
          (p₁.1 - p₂.1) + (mollLevelMap L_glob K (d_fn p₂, p₂.2) -
            mollLevelMap L_glob K (d_fn p₂, p₁.2)) := by
        rw [← hsol₁, ← hsol₂]; ring
      rw [hid]
      exact le_trans (abs_add_le _ _) (add_le_add le_rfl hxl)
    have hcomb : (K_m + 1) * |d_fn p₁ - d_fn p₂| ≤
        (K_m + 1) * (|p₁.1 - p₂.1| + ‖p₁.2 - p₂.2‖) := by
      calc (K_m + 1) * |d_fn p₁ - d_fn p₂|
          ≤ |p₁.1 - p₂.1| + K * ‖p₁.2 - p₂.2‖ := le_trans hch htri
        _ ≤ (K_m + 1) * (|p₁.1 - p₂.1| + ‖p₁.2 - p₂.2‖) := by
            have h1 : |p₁.1 - p₂.1| ≤ (K_m + 1) * |p₁.1 - p₂.1| :=
              le_mul_of_one_le_left (abs_nonneg _) (by linarith [hKm_pos])
            have h2 : K * ‖p₁.2 - p₂.2‖ ≤ (K_m + 1) * ‖p₁.2 - p₂.2‖ :=
              mul_le_mul_of_nonneg_right (by linarith [hK_le_Km]) (norm_nonneg _)
            linarith
    exact le_of_mul_le_mul_left hcomb (by positivity)
  have hd_cont : ContinuousOn d_fn O_ext := by
    intro p₀ hp₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε / 3, by positivity, fun p hp hdist => ?_⟩
    rw [Real.dist_eq]
    have hd1 : |p.1 - p₀.1| ≤ dist p p₀ := by
      rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _
    have hd2 : ‖p.2 - p₀.2‖ ≤ dist p p₀ := by
      rw [Prod.dist_eq, ← dist_eq_norm]; exact le_max_right _ _
    linarith [hd_lip p hp p₀ hp₀, hd1, hd2, hdist]
  -- 3. `ContDiffOn ℝ ⊤ d_fn O_ext` via `ContDiffAt.contDiffAt_implicitFunction`.
  have hd_cd : ContDiffOn ℝ (⊤ : ℕ∞) d_fn O_ext := by
    intro p₀ hp₀
    apply ContDiffAt.contDiffWithinAt
    obtain ⟨hd₀_pos, hsol₀, _, _⟩ := hd_props p₀ hp₀
    let swapL : ((ℝ × Vec3) × ℝ) →L[ℝ] (ℝ × Vec3) :=
      (ContinuousLinearMap.snd ℝ (ℝ × Vec3) ℝ).prod
        ((ContinuousLinearMap.snd ℝ ℝ Vec3).comp (ContinuousLinearMap.fst ℝ (ℝ × Vec3) ℝ))
    let uL : ((ℝ × Vec3) × ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ Vec3).comp (ContinuousLinearMap.fst ℝ (ℝ × Vec3) ℝ)
    let G_imp : (ℝ × Vec3) × ℝ → ℝ := fun v => mollLevelMap L_glob K (swapL v) - uL v
    let v₀ : (ℝ × Vec3) × ℝ := (p₀, d_fn p₀)
    have hswap_v₀ : swapL v₀ = (d_fn p₀, p₀.2) := rfl
    have hG_cd : ContDiffAt ℝ (⊤ : ℕ∞) G_imp v₀ := by
      have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun v => mollLevelMap L_glob K (swapL v)) v₀ :=
        (hlevel_cd.contDiffAt (isOpen_posDistHalfSpace.mem_nhds (by rw [hswap_v₀]; exact hd₀_pos))).comp
          v₀ swapL.contDiff.contDiffAt
      exact h1.sub uL.contDiff.contDiffAt
    let slope₀ : ℝ := pderivS (mollGraph L_glob) (d_fn p₀, p₀.2) + (2 * K_m + 1)
    have hslope₀_pos : 0 < slope₀ := by
      have hlo := (hlevel_d (d_fn p₀, p₀.2) hd₀_pos).2.2.1
      have heq := (hlevel_d (d_fn p₀, p₀.2) hd₀_pos).2.1
      dsimp only [slope₀]
      linarith
    have h1d_G : HasDerivAt (fun τ : ℝ => G_imp (p₀, τ)) slope₀ (d_fn p₀) := by
      have h := ((hlevel_d (d_fn p₀, p₀.2) hd₀_pos).1).sub_const p₀.1
      exact h
    let L_d : ℝ →L[ℝ] ℝ := fderiv ℝ G_imp v₀ ∘L ContinuousLinearMap.inr ℝ (ℝ × Vec3) ℝ
    have hLd1 : L_d 1 = slope₀ := by
      have hG_diff : DifferentiableAt ℝ G_imp v₀ :=
        (hG_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).differentiableAt one_ne_zero
      have hcurve : HasDerivAt (fun τ : ℝ => (p₀, τ)) ((0 : ℝ × Vec3), (1 : ℝ)) (d_fn p₀) :=
        (hasDerivAt_const (d_fn p₀) p₀).prodMk (hasDerivAt_id' (d_fn p₀))
      have hchain : HasDerivAt (fun τ : ℝ => G_imp (p₀, τ))
          ((fderiv ℝ G_imp v₀) (0, 1)) (d_fn p₀) :=
        show HasDerivAt (G_imp ∘ fun τ : ℝ => (p₀, τ)) _ (d_fn p₀) from
          hG_diff.hasFDerivAt.comp_hasDerivAt (d_fn p₀) hcurve
      exact hchain.unique h1d_G
    let A_lin : ℝ ≃ₗ[ℝ] ℝ :=
      { toFun := fun c => c * slope₀
        invFun := fun c => c / slope₀
        left_inv := fun c => mul_div_cancel_right₀ c hslope₀_pos.ne'
        right_inv := fun c => div_mul_cancel₀ c hslope₀_pos.ne'
        map_add' := fun c₁ c₂ => add_mul c₁ c₂ slope₀
        map_smul' := fun r c => by simp [smul_eq_mul, mul_assoc] }
    let A_cle : ℝ ≃L[ℝ] ℝ :=
      { toLinearEquiv := A_lin
        continuous_toFun := continuous_id.mul continuous_const
        continuous_invFun := continuous_id.div_const slope₀ }
    have hif₂ : L_d.IsInvertible := ⟨A_cle, by
      ext
      rw [hLd1]
      change (1 : ℝ) * slope₀ = slope₀
      ring⟩
    have hpn : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
    have hcd_imp := hG_cd.contDiffAt_implicitFunction hpn hif₂
    have hev_imp := hG_cd.eventually_apply_eq_iff_implicitFunction hpn hif₂
    have hd_cont_at : ContinuousAt d_fn p₀ := hd_cont.continuousAt (hO_open.mem_nhds hp₀)
    have hgraph_cont : ContinuousAt (fun p : ℝ × Vec3 => (p, d_fn p)) p₀ :=
      continuousAt_id.prodMk hd_cont_at
    have hev_pull := hgraph_cont.eventually hev_imp
    have hG_v₀ : G_imp v₀ = 0 := by
      change mollLevelMap L_glob K (d_fn p₀, p₀.2) - p₀.1 = 0
      linarith [hsol₀]
    have hev_eq : d_fn =ᶠ[nhds p₀] hG_cd.implicitFunction hpn hif₂ := by
      filter_upwards [hev_pull, hO_open.mem_nhds hp₀] with p hiff hp_O
      obtain ⟨hd_pos_p, hsol_p, _, _⟩ := hd_props p hp_O
      have hGp : G_imp (p, d_fn p) = G_imp v₀ := by
        rw [hG_v₀]
        change mollLevelMap L_glob K (d_fn p, p.2) - p.1 = 0
        linarith [hsol_p]
      exact (hiff.mp hGp).symm
    exact hcd_imp.congr_of_eventuallyEq hev_eq
  -- 4. First-order implicit derivative equations and all-order scaling bounds on `O_ext`.
  let D_u : ℝ × Vec3 → ℝ := pderivS d_fn
  let D_y : Fin 3 → ℝ × Vec3 → ℝ := fun i => pderivY3 i d_fn
  have hDu_cd : ContDiffOn ℝ (⊤ : ℕ∞) D_u O_ext := (contDiffOn_pderivS_top hO_open hd_cd).2.2
  have hDy_cd : ∀ i : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (D_y i) O_ext :=
    fun i => (contDiffOn_pderivY3_top hO_open hd_cd i).2.2
  let Φ_d : ℝ × Vec3 → ℝ := pderivS (mollLevelMap L_glob K)
  have hΦd_cd : ContDiffOn ℝ (⊤ : ℕ∞) Φ_d posDistHalfSpace :=
    (contDiffOn_pderivS_top isOpen_posDistHalfSpace hlevel_cd).2.2
  let map_d : ℝ × Vec3 → ℝ × Vec3 := fun p => (d_fn p, p.2)
  have hmap_d_cd : ContDiffOn ℝ (⊤ : ℕ∞) map_d O_ext := hd_cd.prodMk contDiffOn_snd
  have hmap_d_maps : Set.MapsTo map_d O_ext posDistHalfSpace :=
    fun p hp => (hd_props p hp).1
  let G_comp : ℝ × Vec3 → ℝ := fun p => Φ_d (map_d p)
  have hGcomp_cd : ContDiffOn ℝ (⊤ : ℕ∞) G_comp O_ext := hΦd_cd.comp hmap_d_cd hmap_d_maps
  have hGcomp_ge1 : ∀ p ∈ O_ext, 1 ≤ G_comp p := fun p hp => by
    have hlo := (hlevel_d (map_d p) (hmap_d_maps hp)).2.2.1
    linarith [hKm_pos, hlo]
  -- Chain-rule formulas for `pderivS (Ψ ∘ map_d)` and `pderivY3 j (Ψ ∘ map_d)` on `O_ext`.
  have hcomp_pderiv : ∀ {Ψ : ℝ × Vec3 → ℝ}, ContDiffOn ℝ (⊤ : ℕ∞) Ψ posDistHalfSpace →
      ∀ p ∈ O_ext,
        pderivS (fun q => Ψ (map_d q)) p = pderivS Ψ (map_d p) * D_u p ∧
        ∀ j : Fin 3,
          pderivY3 j (fun q => Ψ (map_d q)) p =
            pderivS Ψ (map_d p) * D_y j p + pderivY3 j Ψ (map_d p) := by
    intro Ψ hΨ p hp
    have hq_mem : map_d p ∈ posDistHalfSpace := hmap_d_maps hp
    have hΨ_diff : DifferentiableAt ℝ Ψ (map_d p) :=
      (hΨ.contDiffAt (isOpen_posDistHalfSpace.mem_nhds hq_mem)).differentiableAt (by simp)
    have hfd_s := (contDiffOn_pderivS_top isOpen_posDistHalfSpace hΨ).2.1 (map_d p) hq_mem
    constructor
    · have hcurve : HasDerivAt (fun τ : ℝ => map_d (τ, p.2)) (D_u p, (0 : Vec3)) p.1 :=
        ((contDiffOn_pderivS_top hO_open hd_cd).1 p hp).prodMk (hasDerivAt_const p.1 p.2)
      have hch : HasDerivAt (fun τ : ℝ => Ψ (map_d (τ, p.2)))
          (fderiv ℝ Ψ (map_d p) (D_u p, (0 : Vec3))) p.1 :=
        show HasDerivAt (Ψ ∘ fun τ : ℝ => map_d (τ, p.2)) _ p.1 from
          hΨ_diff.hasFDerivAt.comp_hasDerivAt p.1 hcurve
      have hlin : fderiv ℝ Ψ (map_d p) (D_u p, (0 : Vec3)) = pderivS Ψ (map_d p) * D_u p := by
        have hv : (D_u p, (0 : Vec3)) = D_u p • ((1 : ℝ), (0 : Vec3)) := by ext <;> simp
        rw [hv, map_smul, smul_eq_mul, ← hfd_s]; ring
      rw [hlin] at hch
      exact hch.deriv
    · intro j
      have hfd_j := (contDiffOn_pderivY3_top isOpen_posDistHalfSpace hΨ j).2.1 (map_d p) hq_mem
      have hcurve : HasDerivAt (fun t : ℝ => map_d (p.1, p.2 + t • basisVec3 j))
          (D_y j p, basisVec3 j) 0 := by
        have h1 := (contDiffOn_pderivY3_top hO_open hd_cd j).1 p hp
        have h2 : HasDerivAt (fun t : ℝ => p.2 + t • basisVec3 j) (basisVec3 j) 0 := by
          have h := ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec3 j)).const_add p.2
          rwa [one_smul] at h
        exact h1.prodMk h2
      have hp0_eq : map_d (p.1, p.2 + (0 : ℝ) • basisVec3 j) = map_d p := by simp [map_d]
      have hΨ_fd := hΨ_diff.hasFDerivAt
      rw [← hp0_eq] at hΨ_fd
      have hch : HasDerivAt (fun t : ℝ => Ψ (map_d (p.1, p.2 + t • basisVec3 j)))
          (fderiv ℝ Ψ (map_d p) (D_y j p, basisVec3 j)) 0 := by
        have h1 : HasDerivAt (Ψ ∘ fun t : ℝ => map_d (p.1, p.2 + t • basisVec3 j))
            (fderiv ℝ Ψ (map_d (p.1, p.2 + (0 : ℝ) • basisVec3 j)) (D_y j p, basisVec3 j)) 0 :=
          hΨ_fd.comp_hasDerivAt 0 hcurve
        rw [hp0_eq] at h1
        exact h1
      have hlin : fderiv ℝ Ψ (map_d p) (D_y j p, basisVec3 j) =
          pderivS Ψ (map_d p) * D_y j p + pderivY3 j Ψ (map_d p) := by
        have hv : (D_y j p, basisVec3 j) =
            D_y j p • ((1 : ℝ), (0 : Vec3)) + ((0 : ℝ), basisVec3 j) := by ext <;> simp
        rw [hv, map_add, map_smul, smul_eq_mul, ← hfd_s, ← hfd_j]; ring
      rw [hlin] at hch
      have hcomp_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => Ψ (map_d q)) O_ext :=
        hΨ.comp hmap_d_cd hmap_d_maps
      exact ((contDiffOn_pderivY3_top hO_open hcomp_cd j).1 p hp).unique hch
  -- Implicit relations `G_comp p * D_u p = 1` and `G_comp p * D_y j p = - pderivY3 j M_L (map_d p)`.
  have himp_eqs : ∀ p ∈ O_ext,
      G_comp p * D_u p = 1 ∧
      ∀ j : Fin 3,
        G_comp p * D_y j p = -(pderivY3 j (mollGraph L_glob) (map_d p)) := by
    intro p hp
    have hid_on : ∀ q ∈ O_ext, mollLevelMap L_glob K (map_d q) = q.1 :=
      fun q hq => (hd_props q hq).2.1
    obtain ⟨hcs, hcy⟩ := hcomp_pderiv hlevel_cd p hp
    have hlhs_s : pderivS (fun q => mollLevelMap L_glob K (map_d q)) p = 1 := by
      rw [pderivS_congr_open hO_open hid_on p hp]
      dsimp only [pderivS]
      exact deriv_id p.1
    rw [hlhs_s] at hcs
    refine ⟨hcs.symm, fun j => ?_⟩
    have hlhs_j : pderivY3 j (fun q => mollLevelMap L_glob K (map_d q)) p = 0 := by
      rw [pderivY3_congr_open hO_open j hid_on p hp]
      dsimp only [pderivY3]
      simp
    have hpj_level : pderivY3 j (mollLevelMap L_glob K) (map_d p) =
        pderivY3 j (mollGraph L_glob) (map_d p) := by
      have hq := hmap_d_maps hp
      have hconst_y : pderivY3 j (fun r : ℝ × Vec3 => (2 * K_m + 1) * r.1) (map_d p) = 0 := by
        dsimp only [pderivY3]; simp
      have hml_eq : mollLevelMap L_glob K =
          fun r : ℝ × Vec3 => mollGraph L_glob r + (2 * K_m + 1) * r.1 := rfl
      rw [hml_eq, pderivY3_add_open isOpen_posDistHalfSpace j hM_cd
        (contDiffOn_const.mul contDiffOn_fst) (map_d p) hq, hconst_y, add_zero]
    have hcy_j := hcy j
    rw [hlhs_j, hpj_level] at hcy_j
    dsimp only [G_comp, Φ_d]
    linarith
  -- Predicate `IsScaledPosDist k Ψ`: smooth on `posDistHalfSpace` with `(d⁻¹)^(k + a + |β|)` bounds.
  let IsScaledPosDist (k : ℕ) (Ψ : ℝ × Vec3 → ℝ) : Prop :=
    ContDiffOn ℝ (⊤ : ℕ∞) Ψ posDistHalfSpace ∧
    ∀ (a : ℕ) (β : List (Fin 3)),
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ q ∈ posDistHalfSpace,
          |iterTimeDeriv a (iterSpatialDeriv3 β Ψ) q| ≤ C * (q.1⁻¹) ^ (k + a + β.length)
  have hscaled_step : ∀ {k : ℕ} {Ψ : ℝ × Vec3 → ℝ}, IsScaledPosDist k Ψ →
      IsScaledPosDist (k + 1) (pderivS Ψ) ∧
      ∀ j : Fin 3, IsScaledPosDist (k + 1) (pderivY3 j Ψ) := by
    intro k Ψ ⟨hΨ_cd, hΨ_bd⟩
    refine ⟨⟨(contDiffOn_pderivS_top isOpen_posDistHalfSpace hΨ_cd).2.2, fun a β => ?_⟩,
      fun j => ⟨(contDiffOn_pderivY3_top isOpen_posDistHalfSpace hΨ_cd j).2.2, fun a β => ?_⟩⟩
    · obtain ⟨C, hC_nn, hC⟩ := hΨ_bd (a + 1) β
      refine ⟨C, hC_nn, fun q hq => ?_⟩
      have hcomm : ∀ r ∈ posDistHalfSpace,
          iterSpatialDeriv3 β (pderivS Ψ) r = pderivS (iterSpatialDeriv3 β Ψ) r :=
        fun r hr => ((pderivS_iterSpatialDeriv3_comm isOpen_posDistHalfSpace β hΨ_cd).2 r hr).symm
      rw [iterTimeDeriv_congr_open isOpen_posDistHalfSpace a hcomm q hq,
        ← iterTimeDeriv]
      have hexp : k + (a + 1) + β.length = (k + 1) + a + β.length := by omega
      rw [← hexp]
      exact hC q hq
    · obtain ⟨C, hC_nn, hC⟩ := hΨ_bd a (j :: β)
      refine ⟨C, hC_nn, fun q hq => ?_⟩
      dsimp only [iterSpatialDeriv3, List.length_cons] at hC
      have hexp : k + a + (β.length + 1) = (k + 1) + a + β.length := by omega
      rw [← hexp]
      exact hC q hq
  have hΦd_scaled : IsScaledPosDist 0 Φ_d := by
    refine ⟨hΦd_cd, fun a β => ?_⟩
    have hpeq : ∀ q ∈ posDistHalfSpace,
        Φ_d q = pderivS (mollGraph L_glob) q + (2 * K_m + 1) :=
      fun q hq => (hlevel_d q hq).2.1
    obtain ⟨C₁, hC₁_nn, hC₁⟩ := hM_higher (a + 1) β (by omega)
    refine ⟨C₁ + |2 * K_m + 1|, by positivity, fun q hq => ?_⟩
    have hd_pos : 0 < q.1 := hq
    have hcomm : ∀ r ∈ posDistHalfSpace,
        iterSpatialDeriv3 β (pderivS (mollGraph L_glob)) r =
          pderivS (iterSpatialDeriv3 β (mollGraph L_glob)) r :=
      fun r hr => ((pderivS_iterSpatialDeriv3_comm isOpen_posDistHalfSpace β hM_cd).2 r hr).symm
    have h1_eq : iterTimeDeriv a (iterSpatialDeriv3 β (pderivS (mollGraph L_glob))) q =
        iterTimeDeriv (a + 1) (iterSpatialDeriv3 β (mollGraph L_glob)) q := by
      rw [iterTimeDeriv_congr_open isOpen_posDistHalfSpace a hcomm q hq]; rfl
    rw [iterTimeDeriv_congr_open isOpen_posDistHalfSpace a
      (iterSpatialDeriv3_congr_open isOpen_posDistHalfSpace β hpeq) q hq,
      iterTimeDeriv_congr_open isOpen_posDistHalfSpace a
        (iterSpatialDeriv3_add_open isOpen_posDistHalfSpace β
          (contDiffOn_pderivS_top isOpen_posDistHalfSpace hM_cd).2.2 contDiffOn_const) q hq,
      iterTimeDeriv_add_open isOpen_posDistHalfSpace a
        (contDiffOn_iterSpatialDeriv3_top isOpen_posDistHalfSpace β
          (contDiffOn_pderivS_top isOpen_posDistHalfSpace hM_cd).2.2)
        (contDiffOn_iterSpatialDeriv3_top isOpen_posDistHalfSpace β contDiffOn_const) q hq,
      h1_eq]
    have hexp : (a + 1) + β.length - 1 = 0 + a + β.length := by omega
    have hb1 := hC₁ q hq
    rw [hexp] at hb1
    by_cases h0 : a + β.length = 0
    · have ha0 : a = 0 := by omega
      have hβ0 : β = [] := List.length_eq_zero_iff.mp (by omega)
      subst ha0 hβ0
      simp only [iterTimeDeriv, iterSpatialDeriv3, List.length_nil, Nat.add_zero, pow_zero, mul_one] at hb1 ⊢
      exact le_trans (abs_add_le _ _) (add_le_add hb1 le_rfl)
    · have hc0 : iterTimeDeriv a (iterSpatialDeriv3 β (fun _ : ℝ × Vec3 => 2 * K_m + 1)) q = 0 := by
        rw [iterDeriv_const_eq_zero (2 * K_m + 1) (by omega)]
      rw [hc0, add_zero]
      exact le_trans hb1 (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (2 * K_m + 1)])
        (pow_nonneg (inv_nonneg.mpr hd_pos.le) _))
  have hMy_scaled : ∀ j : Fin 3, IsScaledPosDist 0 (pderivY3 j (mollGraph L_glob)) := by
    intro j
    refine ⟨(contDiffOn_pderivY3_top isOpen_posDistHalfSpace hM_cd j).2.2, fun a β => ?_⟩
    obtain ⟨C, hC_nn, hC⟩ := hM_higher a (j :: β) (by simp; omega)
    refine ⟨C, hC_nn, fun q hq => ?_⟩
    dsimp only [iterSpatialDeriv3, List.length_cons] at hC
    have hexp : a + (β.length + 1) - 1 = 0 + a + β.length := by omega
    rw [hexp] at hC
    exact hC q hq
  -- Prove composition helper: given order-`≤ N` bounds on `D_u, D_y`, any `IsScaledPosDist k Ψ`
  -- satisfies order-`≤ N + 1` bounds on `Ψ ∘ map_d`.
  have hcomp_bound_of_D : ∀ (N : ℕ),
      (∀ (m : ℕ) (α : List (Fin 3)), m + α.length ≤ N →
        (∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ O_ext,
          |iterTimeDeriv m (iterSpatialDeriv3 α D_u) p| ≤ C * ((d_fn p)⁻¹) ^ (m + α.length)) ∧
        (∀ j : Fin 3, ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ O_ext,
          |iterTimeDeriv m (iterSpatialDeriv3 α (D_y j)) p| ≤ C * ((d_fn p)⁻¹) ^ (m + α.length))) →
      ∀ (n : ℕ), n ≤ N + 1 →
      ∀ (k : ℕ) {Ψ : ℝ × Vec3 → ℝ}, IsScaledPosDist k Ψ →
      ∀ (m : ℕ) (α : List (Fin 3)), m + α.length ≤ n →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ O_ext,
          |iterTimeDeriv m (iterSpatialDeriv3 α (fun q => Ψ (map_d q))) p| ≤
            C * ((d_fn p)⁻¹) ^ (k + (m + α.length)) := by
    intro N hD_N n
    induction n with
    | zero =>
        intro _ k Ψ ⟨_, hΨ_bd⟩ m α hmn
        have hm0 : m = 0 := by omega
        have hα0 : α = [] := List.length_eq_zero_iff.mp (by omega)
        subst hm0 hα0
        obtain ⟨C, hC_nn, hC⟩ := hΨ_bd 0 []
        refine ⟨C, hC_nn, fun p hp => ?_⟩
        simpa only [iterTimeDeriv, iterSpatialDeriv3, List.length_nil, Nat.add_zero] using
          hC (map_d p) (hmap_d_maps hp)
    | succ n ihn =>
        intro hnN k Ψ hΨ m α hmn
        rcases lt_or_eq_of_le hmn with hlt_n | heq_n
        · exact ihn (by omega) k hΨ m α (by omega)
        · have hn_le_N : n ≤ N := by omega
          have hΨ_cd := hΨ.1
          have hΨs_sc := (hscaled_step hΨ).1
          -- Helper bounding `(m', α')` (`m' + α'.length = n`) of `(Ψ_1 ∘ map_d) * D`.
          have hprod_n : ∀ {D : ℝ × Vec3 → ℝ}, ContDiffOn ℝ (⊤ : ℕ∞) D O_ext →
              (∀ (m₂ : ℕ) (β₂ : List (Fin 3)), m₂ + β₂.length ≤ N →
                ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ O_ext,
                  |iterTimeDeriv m₂ (iterSpatialDeriv3 β₂ D) p| ≤
                    C * ((d_fn p)⁻¹) ^ (m₂ + β₂.length)) →
              ∀ (m' : ℕ) (α' : List (Fin 3)), m' + α'.length = n →
                ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ O_ext,
                  |iterTimeDeriv m' (iterSpatialDeriv3 α'
                    (fun q => pderivS Ψ (map_d q) * D q)) p| ≤
                    C * ((d_fn p)⁻¹) ^ (k + (n + 1)) := by
            intro D hD_cd hD_bd m' α' hmn'
            let pairs : List ((ℕ × ℕ) × (List (Fin 3) × List (Fin 3))) :=
              (allSplits α').flatMap fun sp => (timeSplits m').map fun tm => (tm, sp)
            have hpair_bd : ∀ pr ∈ pairs, ∃ C_pr : ℝ, 0 ≤ C_pr ∧ ∀ p ∈ O_ext,
                |iterTimeDeriv pr.1.1 (iterSpatialDeriv3 pr.2.1 (fun q => pderivS Ψ (map_d q))) p *
                  iterTimeDeriv pr.1.2 (iterSpatialDeriv3 pr.2.2 D) p| ≤
                  C_pr * ((d_fn p)⁻¹) ^ (k + (n + 1)) := by
              intro pr hpr
              simp only [pairs, List.mem_flatMap, List.mem_map] at hpr
              rcases hpr with ⟨sp, hsp_mem, tm, htm_mem, rfl⟩
              have hsp_len : sp.1.length + sp.2.length = α'.length :=
                (restSplits_and_allSplits_sum_lengths α').2 sp hsp_mem
              have htm_sum : tm.1 + tm.2 = m' :=
                timeSplits_sum_eq m' tm htm_mem
              obtain ⟨C₁, hC₁_nn, hC₁⟩ :=
                ihn (by omega) (k + 1) hΨs_sc tm.1 sp.1 (by omega)
              obtain ⟨C₂, hC₂_nn, hC₂⟩ := hD_bd tm.2 sp.2 (by omega)
              refine ⟨C₁ * C₂, mul_nonneg hC₁_nn hC₂_nn, fun p hp => ?_⟩
              have hd_pos : 0 < d_fn p := (hd_props p hp).1
              rw [abs_mul]
              calc |iterTimeDeriv tm.1 (iterSpatialDeriv3 sp.1 (fun q => pderivS Ψ (map_d q))) p| *
                      |iterTimeDeriv tm.2 (iterSpatialDeriv3 sp.2 D) p|
                  ≤ (C₁ * ((d_fn p)⁻¹) ^ ((k + 1) + (tm.1 + sp.1.length))) *
                      (C₂ * ((d_fn p)⁻¹) ^ (tm.2 + sp.2.length)) :=
                    mul_le_mul (hC₁ p hp) (hC₂ p hp) (abs_nonneg _)
                      (mul_nonneg hC₁_nn (pow_nonneg (inv_nonneg.mpr hd_pos.le) _))
                _ = (C₁ * C₂) * ((d_fn p)⁻¹) ^ (k + (n + 1)) := by
                    have hexp : ((k + 1) + (tm.1 + sp.1.length)) + (tm.2 + sp.2.length) =
                        k + (n + 1) := by omega
                    rw [← hexp, pow_add]; ring
            obtain ⟨C_max, hCmax_nn, hCmax⟩ :=
              exists_uniform_bound_on_list pairs
                (P := fun pr b => ∀ p ∈ O_ext,
                  |iterTimeDeriv pr.1.1 (iterSpatialDeriv3 pr.2.1 (fun q => pderivS Ψ (map_d q))) p *
                    iterTimeDeriv pr.1.2 (iterSpatialDeriv3 pr.2.2 D) p| ≤
                    b * ((d_fn p)⁻¹) ^ (k + (n + 1)))
                (fun pr _ _ _ hle hP p hp => le_trans (hP p hp)
                  (mul_le_mul_of_nonneg_right hle
                    (pow_nonneg (inv_nonneg.mpr (hd_props p hp).1.le) _)))
                hpair_bd
            refine ⟨(pairs.length : ℝ) * C_max, by positivity, fun p hp => ?_⟩
            have hf1_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => pderivS Ψ (map_d q)) O_ext :=
              hΨs_sc.1.comp hmap_d_cd hmap_d_maps
            have hexpand : iterTimeDeriv m' (iterSpatialDeriv3 α'
                (fun q => pderivS Ψ (map_d q) * D q)) p =
                (pairs.map fun pr =>
                  iterTimeDeriv pr.1.1 (iterSpatialDeriv3 pr.2.1 (fun q => pderivS Ψ (map_d q))) p *
                    iterTimeDeriv pr.1.2 (iterSpatialDeriv3 pr.2.2 D) p).sum := by
              rw [iterTimeDeriv_congr_open hO_open m'
                (iterSpatialDeriv3_mul_allSplits_open hO_open α' hf1_cd hD_cd) p hp]
              have hlist_tm : ∀ L : List (List (Fin 3) × List (Fin 3)),
                  iterTimeDeriv m' (fun q => (L.map fun sp =>
                    iterSpatialDeriv3 sp.1 (fun r => pderivS Ψ (map_d r)) q *
                      iterSpatialDeriv3 sp.2 D q).sum) p =
                  ((L.flatMap fun sp => (timeSplits m').map fun tm => (tm, sp)).map fun pr =>
                    iterTimeDeriv pr.1.1 (iterSpatialDeriv3 pr.2.1 (fun r => pderivS Ψ (map_d r))) p *
                      iterTimeDeriv pr.1.2 (iterSpatialDeriv3 pr.2.2 D) p).sum := by
                intro L; induction L with
                | nil =>
                    simp only [List.map_nil, List.sum_nil, List.flatMap_nil]
                    rw [iterTimeDeriv_zero m']
                | cons sp L ihL =>
                    have hsp_cd : ContDiffOn ℝ (⊤ : ℕ∞)
                        (fun q => iterSpatialDeriv3 sp.1 (fun r => pderivS Ψ (map_d r)) q *
                          iterSpatialDeriv3 sp.2 D q) O_ext :=
                      (contDiffOn_iterSpatialDeriv3_top hO_open sp.1 hf1_cd).mul
                        (contDiffOn_iterSpatialDeriv3_top hO_open sp.2 hD_cd)
                    have hL_cd : ContDiffOn ℝ (⊤ : ℕ∞)
                        (fun q => (L.map fun x =>
                          iterSpatialDeriv3 x.1 (fun r => pderivS Ψ (map_d r)) q *
                            iterSpatialDeriv3 x.2 D q).sum) O_ext := by
                      clear ihL
                      induction L with
                      | nil => simp; exact contDiffOn_const
                      | cons b L' ih' =>
                          simp only [List.map_cons, List.sum_cons]
                          exact ((contDiffOn_iterSpatialDeriv3_top hO_open b.1 hf1_cd).mul
                            (contDiffOn_iterSpatialDeriv3_top hO_open b.2 hD_cd)).add ih'
                    simp only [List.map_cons, List.sum_cons, List.flatMap_cons,
                      List.map_append, List.sum_append]
                    rw [iterTimeDeriv_add_open hO_open m' hsp_cd hL_cd p hp, ihL,
                      iterTimeDeriv_mul_timeSplits_open hO_open m'
                        (contDiffOn_iterSpatialDeriv3_top hO_open sp.1 hf1_cd)
                        (contDiffOn_iterSpatialDeriv3_top hO_open sp.2 hD_cd) p hp,
                      List.map_map]
                    rfl
              exact hlist_tm (allSplits α')
            rw [hexpand]
            have hterm_le : ∀ pr ∈ pairs,
                |(fun pr' =>
                  iterTimeDeriv pr'.1.1 (iterSpatialDeriv3 pr'.2.1 (fun q => pderivS Ψ (map_d q))) p *
                    iterTimeDeriv pr'.1.2 (iterSpatialDeriv3 pr'.2.2 D) p) pr| ≤
                  C_max * ((d_fn p)⁻¹) ^ (k + (n + 1)) :=
              fun pr hpr => hCmax pr hpr p hp
            have hsum_le := abs_list_map_sum_le pairs _
              (mul_nonneg hCmax_nn (pow_nonneg (inv_nonneg.mpr (hd_props p hp).1.le) _)) hterm_le
            linarith [hsum_le, (by ring :
              (pairs.length : ℝ) * (C_max * ((d_fn p)⁻¹) ^ (k + (n + 1))) =
                ((pairs.length : ℝ) * C_max) * ((d_fn p)⁻¹) ^ (k + (n + 1)))]
          rw [heq_n]
          rcases α with _ | ⟨j, α'⟩
          · have hm_pos : 1 ≤ m := by simp at heq_n; omega
            rcases Nat.exists_eq_add_of_le hm_pos with ⟨m', rfl⟩
            rw [Nat.add_comm 1 m'] at heq_n ⊢
            obtain ⟨C, hC_nn, hC⟩ :=
              hprod_n hDu_cd (fun m₂ β₂ hle => (hD_N m₂ β₂ hle).1) m' [] (by simp at heq_n ⊢; omega)
            refine ⟨C, hC_nn, fun p hp => ?_⟩
            dsimp only [iterSpatialDeriv3, iterTimeDeriv]
            rw [iterTimeDeriv_congr_open hO_open m'
              (fun q hq => (hcomp_pderiv hΨ_cd q hq).1) p hp]
            exact hC p hp
          · have hmn' : m + α'.length = n := by simp at heq_n; omega
            obtain ⟨C₁, hC₁_nn, hC₁⟩ :=
              hprod_n (hDy_cd j) (fun m₂ β₂ hle => (hD_N m₂ β₂ hle).2 j) m α' hmn'
            obtain ⟨C₂, hC₂_nn, hC₂⟩ :=
              ihn (by omega) (k + 1) ((hscaled_step hΨ).2 j) m α' hmn'.le
            refine ⟨C₁ + C₂, add_nonneg hC₁_nn hC₂_nn, fun p hp => ?_⟩
            dsimp only [iterSpatialDeriv3]
            have hf1_cd : ContDiffOn ℝ (⊤ : ℕ∞)
                (fun q => pderivS Ψ (map_d q) * D_y j q) O_ext :=
              (hΨs_sc.1.comp hmap_d_cd hmap_d_maps).mul (hDy_cd j)
            have hf2_cd : ContDiffOn ℝ (⊤ : ℕ∞)
                (fun q => pderivY3 j Ψ (map_d q)) O_ext :=
              ((hscaled_step hΨ).2 j).1.comp hmap_d_cd hmap_d_maps
            rw [iterTimeDeriv_congr_open hO_open m
              (iterSpatialDeriv3_congr_open hO_open α'
                (fun q hq => (hcomp_pderiv hΨ_cd q hq).2 j)) p hp,
              iterTimeDeriv_congr_open hO_open m
                (iterSpatialDeriv3_add_open hO_open α' hf1_cd hf2_cd) p hp,
              iterTimeDeriv_add_open hO_open m
                (contDiffOn_iterSpatialDeriv3_top hO_open α' hf1_cd)
                (contDiffOn_iterSpatialDeriv3_top hO_open α' hf2_cd) p hp]
            have hb1 := hC₁ p hp
            have hb2 := hC₂ p hp
            rw [hmn'] at hb2
            have hexp : (k + 1) + n = k + (n + 1) := by omega
            rw [hexp] at hb2
            linarith [abs_add_le
              (iterTimeDeriv m (iterSpatialDeriv3 α' (fun q => pderivS Ψ (map_d q) * D_y j q)) p)
              (iterTimeDeriv m (iterSpatialDeriv3 α' (fun q => pderivY3 j Ψ (map_d q))) p),
              hb1, hb2]
  -- Top-derivative isolation lemma for `G_comp * D = R_rhs` on `O_ext`.
  have hisol_D : ∀ (N : ℕ),
      (∀ (m : ℕ) (α : List (Fin 3)), m + α.length ≤ N + 1 →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ O_ext,
          |iterTimeDeriv m (iterSpatialDeriv3 α G_comp) p| ≤ C * ((d_fn p)⁻¹) ^ (m + α.length)) →
      ∀ {D R_rhs : ℝ × Vec3 → ℝ},
        ContDiffOn ℝ (⊤ : ℕ∞) D O_ext →
        (∀ p ∈ O_ext, G_comp p * D p = R_rhs p) →
        (∀ (m₂ : ℕ) (β₂ : List (Fin 3)), m₂ + β₂.length ≤ N →
          ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ O_ext,
            |iterTimeDeriv m₂ (iterSpatialDeriv3 β₂ D) p| ≤ C * ((d_fn p)⁻¹) ^ (m₂ + β₂.length)) →
        ∀ (m : ℕ) (α : List (Fin 3)), m + α.length = N + 1 →
          (∃ C_r : ℝ, 0 ≤ C_r ∧ ∀ p ∈ O_ext,
            |iterTimeDeriv m (iterSpatialDeriv3 α R_rhs) p| ≤ C_r * ((d_fn p)⁻¹) ^ (N + 1)) →
          ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ O_ext,
            |iterTimeDeriv m (iterSpatialDeriv3 α D) p| ≤ C * ((d_fn p)⁻¹) ^ (N + 1) := by
    intro N hG_bd D R_rhs hD_cd hGD_eq hD_N m α hmn ⟨C_r, hCr_nn, hR_bd⟩
    let lowPairs : List ((ℕ × ℕ) × (List (Fin 3) × List (Fin 3))) :=
      ((timeRestSplits m).map fun tm => (tm, ([], α))) ++
        ((restSplits α).flatMap fun sp => (timeSplits m).map fun tm => (tm, sp))
    have hlow_bd : ∀ pr ∈ lowPairs, ∃ C_pr : ℝ, 0 ≤ C_pr ∧ ∀ p ∈ O_ext,
        |iterTimeDeriv pr.1.1 (iterSpatialDeriv3 pr.2.1 G_comp) p *
          iterTimeDeriv pr.1.2 (iterSpatialDeriv3 pr.2.2 D) p| ≤
          C_pr * ((d_fn p)⁻¹) ^ (N + 1) := by
      intro pr hpr
      simp only [lowPairs, List.mem_append, List.mem_map, List.mem_flatMap] at hpr
      have hsums : pr.1.1 + pr.2.1.length + (pr.1.2 + pr.2.2.length) = N + 1 ∧
          pr.1.2 + pr.2.2.length ≤ N := by
        rcases hpr with ⟨tm, htm, rfl⟩ | ⟨sp, hsp, tm, htm, rfl⟩
        · obtain ⟨h1, h2⟩ := (timeRestSplits_props m).1 tm htm
          simp only [List.length_nil]; omega
        · obtain ⟨h1, h2⟩ := (restSplits_and_allSplits_sum_lengths α).1 sp hsp
          have h3 := timeSplits_sum_eq m tm htm
          dsimp only
          omega
      obtain ⟨C₁, hC₁_nn, hC₁⟩ := hG_bd pr.1.1 pr.2.1 (by omega)
      obtain ⟨C₂, hC₂_nn, hC₂⟩ := hD_N pr.1.2 pr.2.2 hsums.2
      refine ⟨C₁ * C₂, mul_nonneg hC₁_nn hC₂_nn, fun p hp => ?_⟩
      have hd_pos : 0 < d_fn p := (hd_props p hp).1
      rw [abs_mul]
      calc |iterTimeDeriv pr.1.1 (iterSpatialDeriv3 pr.2.1 G_comp) p| *
              |iterTimeDeriv pr.1.2 (iterSpatialDeriv3 pr.2.2 D) p|
          ≤ (C₁ * ((d_fn p)⁻¹) ^ (pr.1.1 + pr.2.1.length)) *
              (C₂ * ((d_fn p)⁻¹) ^ (pr.1.2 + pr.2.2.length)) :=
            mul_le_mul (hC₁ p hp) (hC₂ p hp) (abs_nonneg _)
              (mul_nonneg hC₁_nn (pow_nonneg (inv_nonneg.mpr hd_pos.le) _))
        _ = (C₁ * C₂) * ((d_fn p)⁻¹) ^ (N + 1) := by
            rw [← hsums.1, pow_add]; ring
    obtain ⟨C_max, hCmax_nn, hCmax⟩ :=
      exists_uniform_bound_on_list lowPairs
        (P := fun pr b => ∀ p ∈ O_ext,
          |iterTimeDeriv pr.1.1 (iterSpatialDeriv3 pr.2.1 G_comp) p *
            iterTimeDeriv pr.1.2 (iterSpatialDeriv3 pr.2.2 D) p| ≤
            b * ((d_fn p)⁻¹) ^ (N + 1))
        (fun pr _ _ _ hle hP p hp => le_trans (hP p hp)
          (mul_le_mul_of_nonneg_right hle
            (pow_nonneg (inv_nonneg.mpr (hd_props p hp).1.le) _)))
        hlow_bd
    refine ⟨C_r + (lowPairs.length : ℝ) * C_max, by positivity, fun p hp => ?_⟩
    have hsplit_eq : iterTimeDeriv m (iterSpatialDeriv3 α R_rhs) p =
        G_comp p * iterTimeDeriv m (iterSpatialDeriv3 α D) p +
          (lowPairs.map fun pr =>
            iterTimeDeriv pr.1.1 (iterSpatialDeriv3 pr.2.1 G_comp) p *
              iterTimeDeriv pr.1.2 (iterSpatialDeriv3 pr.2.2 D) p).sum := by
      rw [← iterTimeDeriv_congr_open hO_open m
        (iterSpatialDeriv3_congr_open hO_open α hGD_eq) p hp,
        iterTimeDeriv_congr_open hO_open m
          (iterSpatialDeriv3_mul_restSplits_open hO_open α hGcomp_cd hD_cd) p hp]
      have hrest_cd : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun q => ((restSplits α).map fun x =>
            iterSpatialDeriv3 x.1 G_comp q * iterSpatialDeriv3 x.2 D q).sum) O_ext := by
        have hL_cd : ∀ L : List (List (Fin 3) × List (Fin 3)),
            ContDiffOn ℝ (⊤ : ℕ∞)
              (fun q => (L.map fun x =>
                iterSpatialDeriv3 x.1 G_comp q * iterSpatialDeriv3 x.2 D q).sum) O_ext := by
          intro L; induction L with
          | nil => simp; exact contDiffOn_const
          | cons b L' ih' =>
              simp only [List.map_cons, List.sum_cons]
              exact ((contDiffOn_iterSpatialDeriv3_top hO_open b.1 hGcomp_cd).mul
                (contDiffOn_iterSpatialDeriv3_top hO_open b.2 hD_cd)).add ih'
        exact hL_cd (restSplits α)
      rw [iterTimeDeriv_add_open hO_open m
        (hGcomp_cd.mul (contDiffOn_iterSpatialDeriv3_top hO_open α hD_cd)) hrest_cd p hp,
        (timeRestSplits_props m).2 hO_open hGcomp_cd
          (contDiffOn_iterSpatialDeriv3_top hO_open α hD_cd) p hp]
      have hrest_tm : ∀ L : List (List (Fin 3) × List (Fin 3)),
          iterTimeDeriv m (fun q => (L.map fun sp =>
            iterSpatialDeriv3 sp.1 G_comp q * iterSpatialDeriv3 sp.2 D q).sum) p =
          ((L.flatMap fun sp => (timeSplits m).map fun tm => (tm, sp)).map fun pr =>
            iterTimeDeriv pr.1.1 (iterSpatialDeriv3 pr.2.1 G_comp) p *
              iterTimeDeriv pr.1.2 (iterSpatialDeriv3 pr.2.2 D) p).sum := by
        intro L; induction L with
        | nil =>
            simp only [List.map_nil, List.sum_nil, List.flatMap_nil]
            rw [iterTimeDeriv_zero m]
        | cons sp L ihL =>
            have hsp_cd : ContDiffOn ℝ (⊤ : ℕ∞)
                (fun q => iterSpatialDeriv3 sp.1 G_comp q * iterSpatialDeriv3 sp.2 D q) O_ext :=
              (contDiffOn_iterSpatialDeriv3_top hO_open sp.1 hGcomp_cd).mul
                (contDiffOn_iterSpatialDeriv3_top hO_open sp.2 hD_cd)
            have hL_cd : ContDiffOn ℝ (⊤ : ℕ∞)
                (fun q => (L.map fun x =>
                  iterSpatialDeriv3 x.1 G_comp q * iterSpatialDeriv3 x.2 D q).sum) O_ext := by
              clear ihL
              induction L with
              | nil => simp; exact contDiffOn_const
              | cons b L' ih' =>
                  simp only [List.map_cons, List.sum_cons]
                  exact ((contDiffOn_iterSpatialDeriv3_top hO_open b.1 hGcomp_cd).mul
                    (contDiffOn_iterSpatialDeriv3_top hO_open b.2 hD_cd)).add ih'
            simp only [List.map_cons, List.sum_cons, List.flatMap_cons,
              List.map_append, List.sum_append]
            rw [iterTimeDeriv_add_open hO_open m hsp_cd hL_cd p hp, ihL,
              iterTimeDeriv_mul_timeSplits_open hO_open m
                (contDiffOn_iterSpatialDeriv3_top hO_open sp.1 hGcomp_cd)
                (contDiffOn_iterSpatialDeriv3_top hO_open sp.2 hD_cd) p hp,
              List.map_map]
            rfl
      rw [hrest_tm (restSplits α)]
      dsimp only [lowPairs]
      simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def,
        iterSpatialDeriv3]
      ring
    have hlow_sum_le :
        |(lowPairs.map fun pr =>
          iterTimeDeriv pr.1.1 (iterSpatialDeriv3 pr.2.1 G_comp) p *
            iterTimeDeriv pr.1.2 (iterSpatialDeriv3 pr.2.2 D) p).sum| ≤
          ((lowPairs.length : ℝ) * C_max) * ((d_fn p)⁻¹) ^ (N + 1) := by
      have h1 := abs_list_map_sum_le lowPairs _
        (mul_nonneg hCmax_nn (pow_nonneg (inv_nonneg.mpr (hd_props p hp).1.le) _))
        (fun pr hpr => hCmax pr hpr p hp)
      linarith [h1, (by ring :
        (lowPairs.length : ℝ) * (C_max * ((d_fn p)⁻¹) ^ (N + 1)) =
          ((lowPairs.length : ℝ) * C_max) * ((d_fn p)⁻¹) ^ (N + 1))]
    have hGD_top : |G_comp p * iterTimeDeriv m (iterSpatialDeriv3 α D) p| ≤
        (C_r + (lowPairs.length : ℝ) * C_max) * ((d_fn p)⁻¹) ^ (N + 1) := by
      let lowSum : ℝ := (lowPairs.map fun pr =>
        iterTimeDeriv pr.1.1 (iterSpatialDeriv3 pr.2.1 G_comp) p *
          iterTimeDeriv pr.1.2 (iterSpatialDeriv3 pr.2.2 D) p).sum
      have hrew : G_comp p * iterTimeDeriv m (iterSpatialDeriv3 α D) p =
          iterTimeDeriv m (iterSpatialDeriv3 α R_rhs) p - lowSum := by
        dsimp only [lowSum]; linarith [hsplit_eq]
      rw [hrew]
      calc |iterTimeDeriv m (iterSpatialDeriv3 α R_rhs) p - lowSum|
          ≤ |iterTimeDeriv m (iterSpatialDeriv3 α R_rhs) p| + |lowSum| := abs_sub _ _
        _ ≤ C_r * ((d_fn p)⁻¹) ^ (N + 1) +
              ((lowPairs.length : ℝ) * C_max) * ((d_fn p)⁻¹) ^ (N + 1) :=
            add_le_add (hR_bd p hp) hlow_sum_le
        _ = (C_r + (lowPairs.length : ℝ) * C_max) * ((d_fn p)⁻¹) ^ (N + 1) := by ring
    have hG1 : 1 ≤ G_comp p := hGcomp_ge1 p hp
    rw [abs_mul, abs_of_nonneg (le_trans zero_le_one hG1)] at hGD_top
    exact le_trans (le_mul_of_one_le_left (abs_nonneg _) hG1) hGD_top
  -- Inductive proof of all-order `(d⁻¹)^(m + |α|)` bounds on `D_u` and `D_y j`.
  have hD_all : ∀ (N : ℕ) (m : ℕ) (α : List (Fin 3)), m + α.length ≤ N →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ O_ext,
        |iterTimeDeriv m (iterSpatialDeriv3 α D_u) p| ≤ C * ((d_fn p)⁻¹) ^ (m + α.length)) ∧
      (∀ j : Fin 3, ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ O_ext,
        |iterTimeDeriv m (iterSpatialDeriv3 α (D_y j)) p| ≤ C * ((d_fn p)⁻¹) ^ (m + α.length)) := by
    intro N
    induction N with
    | zero =>
        intro m α hle
        have hm0 : m = 0 := by omega
        have hα0 : α = [] := List.length_eq_zero_iff.mp (by omega)
        subst hm0 hα0
        refine ⟨⟨1, zero_le_one, fun p hp => ?_⟩, fun j => ?_⟩
        · simp only [iterTimeDeriv, iterSpatialDeriv3, List.length_nil, add_zero, pow_zero, mul_one]
          have heq := (himp_eqs p hp).1
          have hG1 := hGcomp_ge1 p hp
          have habs : |G_comp p| * |D_u p| = 1 := by rw [← abs_mul, heq, abs_one]
          rw [abs_of_nonneg (le_trans zero_le_one hG1)] at habs
          nlinarith [abs_nonneg (D_u p), hG1, habs]
        · obtain ⟨C_j, hCj_nn, hCj⟩ := (hMy_scaled j).2 0 []
          refine ⟨C_j, hCj_nn, fun p hp => ?_⟩
          simp only [iterTimeDeriv, iterSpatialDeriv3, List.length_nil, add_zero, pow_zero, mul_one] at hCj ⊢
          have heq := (himp_eqs p hp).2 j
          have hG1 := hGcomp_ge1 p hp
          have habs : G_comp p * |D_y j p| ≤ C_j := by
            calc G_comp p * |D_y j p|
                = |G_comp p * D_y j p| := by
                  rw [abs_mul, abs_of_nonneg (le_trans zero_le_one hG1)]
              _ = |pderivY3 j (mollGraph L_glob) (map_d p)| := by rw [heq, abs_neg]
              _ ≤ C_j := hCj (map_d p) (hmap_d_maps hp)
          exact le_trans (le_mul_of_one_le_left (abs_nonneg _) hG1) habs
    | succ N ihN =>
        intro m α hle
        rcases lt_or_eq_of_le hle with hlt | heq_N
        · exact ihN m α (by omega)
        · have hG_N1 : ∀ (m₁ : ℕ) (β₁ : List (Fin 3)), m₁ + β₁.length ≤ N + 1 →
              ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ O_ext,
                |iterTimeDeriv m₁ (iterSpatialDeriv3 β₁ G_comp) p| ≤
                  C * ((d_fn p)⁻¹) ^ (m₁ + β₁.length) := by
            intro m₁ β₁ hle1
            obtain ⟨C, hC_nn, hC⟩ :=
              hcomp_bound_of_D N ihN (m₁ + β₁.length) hle1 0 hΦd_scaled m₁ β₁ le_rfl
            exact ⟨C, hC_nn, fun p hp => by simpa only [Nat.zero_add] using hC p hp⟩
          refine ⟨?_, fun j => ?_⟩
          · -- `D_u` at `m + α.length = N + 1 ≥ 1`: RHS is constant `1`, whose derivative is `0`.
            have hrhs0 : ∃ C_r : ℝ, 0 ≤ C_r ∧ ∀ p ∈ O_ext,
                |iterTimeDeriv m (iterSpatialDeriv3 α (fun _ : ℝ × Vec3 => (1 : ℝ))) p| ≤
                  C_r * ((d_fn p)⁻¹) ^ (N + 1) := by
              refine ⟨0, le_rfl, fun p _ => ?_⟩
              rw [zero_mul, iterDeriv_const_eq_zero 1 (by omega), abs_zero]
            obtain ⟨C, hC_nn, hC⟩ :=
              hisol_D N hG_N1 hDu_cd (fun p hp => (himp_eqs p hp).1)
                (fun m₂ β₂ hle2 => (ihN m₂ β₂ hle2).1) m α heq_N hrhs0
            simpa only [heq_N] using ⟨C, hC_nn, hC⟩
          · -- `D_y j` at `m + α.length = N + 1`: RHS is `- (pderivY3 j M_L ∘ map_d)`.
            obtain ⟨C_rhs, hCrhs_nn, hCrhs⟩ :=
              hcomp_bound_of_D N ihN (N + 1) le_rfl 0 (hMy_scaled j) m α heq_N.le
            have hrhs_neg : ∃ C_r : ℝ, 0 ≤ C_r ∧ ∀ p ∈ O_ext,
                |iterTimeDeriv m (iterSpatialDeriv3 α
                  (fun q => -(pderivY3 j (mollGraph L_glob) (map_d q)))) p| ≤
                  C_r * ((d_fn p)⁻¹) ^ (N + 1) := by
              refine ⟨C_rhs, hCrhs_nn, fun p hp => ?_⟩
              have hf_cd : ContDiffOn ℝ (⊤ : ℕ∞)
                  (fun q => pderivY3 j (mollGraph L_glob) (map_d q)) O_ext :=
                (hMy_scaled j).1.comp hmap_d_cd hmap_d_maps
              have hneg_eq : ∀ q ∈ O_ext,
                  -(pderivY3 j (mollGraph L_glob) (map_d q)) =
                    (-1 : ℝ) * pderivY3 j (mollGraph L_glob) (map_d q) :=
                fun _ _ => by ring
              have hcm_tm : ∀ (k' : ℕ) {g : ℝ × Vec3 → ℝ}, ContDiffOn ℝ (⊤ : ℕ∞) g O_ext →
                  ∀ q ∈ O_ext,
                    iterTimeDeriv k' (fun r => (-1 : ℝ) * g r) q = (-1 : ℝ) * iterTimeDeriv k' g q := by
                intro k'; induction k' with
                | zero => intro _ _ _ _; rfl
                | succ k' ih' =>
                    intro g hg q hq
                    rw [iterTimeDeriv,
                      iterTimeDeriv_congr_open hO_open k' (pderivS_const_mul_open hO_open (-1) hg) q hq,
                      ih' (contDiffOn_pderivS_top hO_open hg).2.2 q hq]; rfl
              rw [iterTimeDeriv_congr_open hO_open m
                (iterSpatialDeriv3_congr_open hO_open α hneg_eq) p hp,
                iterTimeDeriv_congr_open hO_open m
                  (iterSpatialDeriv3_const_mul_open hO_open α (-1) hf_cd) p hp,
                hcm_tm m (contDiffOn_iterSpatialDeriv3_top hO_open α hf_cd) p hp,
                abs_mul, abs_neg, abs_one, one_mul]
              have h1 := hCrhs p hp
              simpa only [Nat.zero_add, heq_N] using h1
            obtain ⟨C, hC_nn, hC⟩ :=
              hisol_D N hG_N1 (hDy_cd j) (fun p hp => (himp_eqs p hp).2 j)
                (fun m₂ β₂ hle2 => (ihN m₂ β₂ hle2).2 j) m α heq_N hrhs_neg
            simpa only [heq_N] using ⟨C, hC_nn, hC⟩
  -- Conclude `(m, α)` bounds for `d_fn` (`1 ≤ m + α.length`).
  refine ⟨hO_open, hd_cd, hd_props, hd_lip, fun m α hpos => ?_⟩
  rcases α with _ | ⟨j, α'⟩
  · have hm1 : 1 ≤ m := by simpa using hpos
    rcases Nat.exists_eq_add_of_le hm1 with ⟨m', rfl⟩
    rw [Nat.add_comm 1 m']
    obtain ⟨C, hC_nn, hC⟩ := (hD_all m' m' [] (by simp)).1
    refine ⟨C, hC_nn, fun p hp => ?_⟩
    simpa only [iterSpatialDeriv3, iterTimeDeriv, List.length_nil, Nat.add_zero,
      Nat.add_sub_cancel] using hC p hp
  · obtain ⟨C, hC_nn, hC⟩ := (hD_all (m + α'.length) m α' le_rfl).2 j
    refine ⟨C, hC_nn, fun p hp => ?_⟩
    dsimp only [iterSpatialDeriv3, List.length_cons]
    have hexp : m + (α'.length + 1) - 1 = m + α'.length := by omega
    rw [hexp]
    exact hC p hp

/-- Radial ball clamp `(r / max r ‖x‖) • x`, globally `2`-Lipschitz on `Vec3` and identity on `closedBall 0 r`. -/
def clampBall3 (r : ℝ) (x : Vec3) : Vec3 :=
  (r / max r ‖x‖) • x

lemma clampBall3_props {r : ℝ} (hr : 0 < r) :
    (∀ x ∈ Metric.closedBall (0 : Vec3) r, clampBall3 r x = x) ∧
    (∀ x : Vec3, clampBall3 r x ∈ Metric.closedBall (0 : Vec3) r) ∧
    (∀ x₁ x₂ : Vec3, ‖clampBall3 r x₁ - clampBall3 r x₂‖ ≤ 2 * ‖x₁ - x₂‖) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    dsimp only [clampBall3]
    rw [max_eq_left hx, div_self hr.ne', one_smul]
  · intro x
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp only [clampBall3]
    have hm_pos : 0 < max r ‖x‖ := lt_of_lt_of_le hr (le_max_left _ _)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hm_pos.le)]
    calc (r / max r ‖x‖) * ‖x‖
        ≤ (r / max r ‖x‖) * max r ‖x‖ :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (div_nonneg hr.le hm_pos.le)
      _ = r := div_mul_cancel₀ r hm_pos.ne'
  · intro x₁ x₂
    let m₁ : ℝ := max r ‖x₁‖
    let m₂ : ℝ := max r ‖x₂‖
    have hm₁_pos : 0 < m₁ := lt_of_lt_of_le hr (le_max_left _ _)
    have hm₂_pos : 0 < m₂ := lt_of_lt_of_le hr (le_max_left _ _)
    have hsplit : clampBall3 r x₁ - clampBall3 r x₂ =
        (r / m₁) • (x₁ - x₂) + (r / m₁ - r / m₂) • x₂ := by
      dsimp only [clampBall3, m₁, m₂]
      rw [smul_sub, sub_smul]; abel
    have h1 : ‖(r / m₁) • (x₁ - x₂)‖ ≤ ‖x₁ - x₂‖ := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hm₁_pos.le)]
      exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hm₁_pos).mpr (le_max_left _ _))
    have hmax_lip : |m₂ - m₁| ≤ ‖x₁ - x₂‖ := by
      have habs : |m₂ - m₁| ≤ |‖x₂‖ - ‖x₁‖| := by
        dsimp only [m₁, m₂]
        rcases le_total r ‖x₁‖ with h1' | h1' <;> rcases le_total r ‖x₂‖ with h2' | h2'
        · rw [max_eq_right h1', max_eq_right h2']
        · rw [max_eq_right h1', max_eq_left h2']
          rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
        · rw [max_eq_left h1', max_eq_right h2']
          rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
        · rw [max_eq_left h1', max_eq_left h2', sub_self, abs_zero]; exact abs_nonneg _
      exact le_trans habs (by rw [abs_sub_comm]; exact abs_norm_sub_norm_le x₁ x₂)
    have h2 : ‖(r / m₁ - r / m₂) • x₂‖ ≤ ‖x₁ - x₂‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have hfrac : r / m₁ - r / m₂ = (r / m₁) * ((m₂ - m₁) / m₂) := by
        field_simp [hm₁_pos.ne', hm₂_pos.ne']
      rw [hfrac, abs_mul, abs_of_nonneg (div_nonneg hr.le hm₁_pos.le),
        abs_div, abs_of_nonneg hm₂_pos.le]
      calc (r / m₁) * (|m₂ - m₁| / m₂) * ‖x₂‖
          = (r / m₁) * (‖x₂‖ / m₂) * |m₂ - m₁| := by ring
        _ ≤ 1 * 1 * |m₂ - m₁| := by
            have hd1 : r / m₁ ≤ 1 := (div_le_one hm₁_pos).mpr (le_max_left _ _)
            have hd2 : ‖x₂‖ / m₂ ≤ 1 := (div_le_one hm₂_pos).mpr (le_max_right _ _)
            have hp : (r / m₁) * (‖x₂‖ / m₂) ≤ 1 * 1 :=
              mul_le_mul hd1 hd2 (div_nonneg (norm_nonneg _) hm₂_pos.le) zero_le_one
            exact mul_le_mul_of_nonneg_right hp (abs_nonneg _)
        _ ≤ ‖x₁ - x₂‖ := by simpa only [one_mul] using hmax_lip
    rw [hsplit]
    calc ‖(r / m₁) • (x₁ - x₂) + (r / m₁ - r / m₂) • x₂‖
        ≤ ‖(r / m₁) • (x₁ - x₂)‖ + ‖(r / m₁ - r / m₂) • x₂‖ := norm_add_le _ _
      _ ≤ 2 * ‖x₁ - x₂‖ := by linarith

/-- Orthonormalizing `3 × 3` triad matrix `Q` at the tip (`Q i B = initSpatialTriad3 H_tip B i`). -/
def tipTriadMatrix3 (H_tip : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i B => initSpatialTriad3 H_tip B i

/-- Continuous linear map `x ↦ Q x` on `Vec3` induced by `tipTriadMatrix3 H_tip`. -/
def tipTriadCLM3 (H_tip : Matrix (Fin 3) (Fin 3) ℝ) : Vec3 →L[ℝ] Vec3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => (WithLp.equiv 2 (Fin 3 → ℝ)).symm ((tipTriadMatrix3 H_tip).mulVec x)
      map_add' := fun x y => by
        ext i; change ((tipTriadMatrix3 H_tip).mulVec (x + y)) i = _
        rw [Matrix.mulVec_add]; rfl
      map_smul' := fun c x => by
        ext i; change ((tipTriadMatrix3 H_tip).mulVec (c • x)) i = _
        rw [Matrix.mulVec_smul]; rfl }

@[simp]
lemma tipTriadCLM3_apply (H_tip : Matrix (Fin 3) (Fin 3) ℝ) (x : Vec3) (i : Fin 3) :
    tipTriadCLM3 H_tip x i = ((tipTriadMatrix3 H_tip).mulVec x) i := rfl

lemma tipTriadMatrix3_props {H_tip : Matrix (Fin 3) (Fin 3) ℝ} {Λ : ℝ}
    (hΛ : (2 : ℝ) ≤ Λ) (hH_pos : H_tip.PosDef)
    (hH_spec : ∀ w : Fin 3 → ℝ,
      (4 * Λ)⁻¹ * (∑ i : Fin 3, (w i) ^ 2) ≤ dotProduct w (H_tip.mulVec w) ∧
      dotProduct w (H_tip.mulVec w) ≤ 4 * Λ * (∑ i : Fin 3, (w i) ^ 2)) :
    let Q := tipTriadMatrix3 H_tip
    let Q_inv := Qᵀ * H_tip
    Qᵀ * H_tip * Q = 1 ∧
    Q_inv * Q = 1 ∧
    Q * Q_inv = 1 ∧
    ∀ x : Vec3,
      (2 * Real.sqrt Λ)⁻¹ * ‖x‖ ≤ ‖tipTriadCLM3 H_tip x‖ ∧
      ‖tipTriadCLM3 H_tip x‖ ≤ 2 * Real.sqrt Λ * ‖x‖ := by
  intro Q Q_inv
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  have horth : Qᵀ * H_tip * Q = 1 := by
    rw [Matrix.mul_assoc]
    ext A B
    have h := initSpatialTriad3_orthonormal hH_pos A B
    dsimp only [Q, tipTriadMatrix3, dotProduct, Matrix.mulVec] at h ⊢
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    exact h
  have hinv_l : Q_inv * Q = 1 := horth
  have hinv_r : Q * Q_inv = 1 := mul_eq_one_comm.mp hinv_l
  refine ⟨horth, hinv_l, hinv_r, fun x => ?_⟩
  let w : Fin 3 → ℝ := Q.mulVec x
  have hw_quad : dotProduct w (H_tip.mulVec w) = ∑ B : Fin 3, (x B) ^ 2 := by
    have h1 : dotProduct w (H_tip.mulVec w) =
        dotProduct x ((Qᵀ * H_tip * Q).mulVec x) := by
      dsimp only [w, dotProduct, Matrix.mulVec]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
      ring
    rw [h1, horth, Matrix.one_mulVec]
    dsimp only [dotProduct]
    refine Finset.sum_congr rfl fun B _ => by ring
  have hx_sq : ∑ B : Fin 3, (x B) ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun B _ => by rw [Real.norm_eq_abs, sq_abs]
  have hw_sq : ∑ i : Fin 3, (w i) ^ 2 = ‖tipTriadCLM3 H_tip x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => by
      rw [tipTriadCLM3_apply, Real.norm_eq_abs, sq_abs]
  obtain ⟨hlo, hhi⟩ := hH_spec w
  rw [hw_quad, hx_sq, hw_sq] at hlo hhi
  have hsq_sqrt : (2 * Real.sqrt Λ) ^ 2 = 4 * Λ := by
    rw [mul_pow, Real.sq_sqrt hΛ_pos.le]; norm_num
  have hsqrt_pos : 0 < 2 * Real.sqrt Λ := by positivity
  constructor
  · have hm : ((2 * Real.sqrt Λ)⁻¹ * ‖x‖) ^ 2 ≤ ‖tipTriadCLM3 H_tip x‖ ^ 2 := by
      rw [mul_pow, inv_pow, hsq_sqrt]
      have hm' := mul_le_mul_of_nonneg_left hhi (by positivity : (0 : ℝ) ≤ (4 * Λ)⁻¹)
      have hrw : (4 * Λ)⁻¹ * (4 * Λ * ‖tipTriadCLM3 H_tip x‖ ^ 2) =
          ‖tipTriadCLM3 H_tip x‖ ^ 2 := by field_simp [hΛ_pos.ne']
      rwa [hrw] at hm'
    nlinarith [norm_nonneg (tipTriadCLM3 H_tip x),
      mul_nonneg (inv_nonneg.mpr hsqrt_pos.le) (norm_nonneg x), hm]
  · have hm : ‖tipTriadCLM3 H_tip x‖ ^ 2 ≤ (2 * Real.sqrt Λ * ‖x‖) ^ 2 := by
      rw [mul_pow, hsq_sqrt]
      have hm' := mul_le_mul_of_nonneg_left hlo (by positivity : (0 : ℝ) ≤ 4 * Λ)
      have hrw : (4 * Λ) * ((4 * Λ)⁻¹ * ‖tipTriadCLM3 H_tip x‖ ^ 2) =
          ‖tipTriadCLM3 H_tip x‖ ^ 2 := by field_simp [hΛ_pos.ne']
      rwa [hrw] at hm'
    nlinarith [norm_nonneg (tipTriadCLM3 H_tip x),
      mul_nonneg hsqrt_pos.le (norm_nonneg x), hm]

/-! ## Section 5A.3. Seeley Exterior Extension, Jet Matching Across `u = L_trans x`, and Periodic Box Cutoff -/

/-! ### 5A.3a. Faà di Bruno Expansion of Shifted Terms and Uniform `O(u - L_trans x)` Jet Convergence -/

/-- Symbolic Faà di Bruno term for `∂_u^m ∂_x^α [F(u - b * d(u, x), x)]`. -/
structure SeeleyFdbTerm where
  coeff : ℝ
  q : ℕ
  d_factors : List (ℕ × List (Fin 3))
  a : ℕ
  γ : List (Fin 3)

/-- Focus splits `xs = s.1 ++ (s.2.1 :: s.2.2)` for differentiating a finite list product. -/
def listFocusSplits {X : Type*} : List X → List (List X × X × List X)
  | [] => []
  | x :: xs => ([], x, xs) :: (listFocusSplits xs).map fun s => (x :: s.1, s.2.1, s.2.2)

lemma listFocusSplits_props {X : Type*} (xs : List X) :
    ∀ s ∈ listFocusSplits xs,
      s.1 ++ (s.2.1 :: s.2.2) = xs ∧
      s.1.length + 1 + s.2.2.length = xs.length ∧
      s.2.1 ∈ xs ∧
      (∀ z ∈ s.1, z ∈ xs) ∧
      (∀ z ∈ s.2.2, z ∈ xs) := by
  induction xs with
  | nil => intro s hs; simp [listFocusSplits] at hs
  | cons x xs ih =>
      intro s hs
      simp only [listFocusSplits, List.mem_cons, List.mem_map] at hs
      rcases hs with rfl | ⟨t, ht, rfl⟩
      · refine ⟨rfl, by simp; omega, List.mem_cons_self, ?_, ?_⟩
        · intro z hz; cases hz
        · intro z hz; exact List.mem_cons_of_mem x hz
      · obtain ⟨heq, hlen, hmid, h1, h2⟩ := ih t ht
        refine ⟨by simp [heq], by simp; omega, List.mem_cons_of_mem x hmid, ?_, ?_⟩
        · intro z hz
          rcases List.mem_cons.mp hz with hz_eq | hz_rest
          · rw [hz_eq]; exact List.mem_cons_self
          · exact List.mem_cons_of_mem x (h1 z hz_rest)
        · intro z hz; exact List.mem_cons_of_mem x (h2 z hz)

lemma pderiv_list_prod_open {X : Type*} (xs : List X)
    {O : Set (ℝ × Vec3)} (hO : IsOpen O)
    {D : X → ℝ × Vec3 → ℝ} (hD : ∀ x ∈ xs, ContDiffOn ℝ (⊤ : ℕ∞) (D x) O) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p => (xs.map fun x => D x p).prod) O ∧
    (∀ p ∈ O,
      pderivS (fun q => (xs.map fun x => D x q).prod) p =
        ((listFocusSplits xs).map fun s =>
          (s.1.map fun x => D x p).prod * pderivS (D s.2.1) p *
            (s.2.2.map fun x => D x p).prod).sum) ∧
    (∀ (k : Fin 3), ∀ p ∈ O,
      pderivY3 k (fun q => (xs.map fun x => D x q).prod) p =
        ((listFocusSplits xs).map fun s =>
          (s.1.map fun x => D x p).prod * pderivY3 k (D s.2.1) p *
            (s.2.2.map fun x => D x p).prod).sum) := by
  induction xs with
  | nil =>
      refine ⟨by simp; exact contDiffOn_const, fun p _ => ?_, fun k p _ => ?_⟩
      · simp [listFocusSplits, pderivS]
      · simp [listFocusSplits, pderivY3]
  | cons x xs ih =>
      have hx_cd : ContDiffOn ℝ (⊤ : ℕ∞) (D x) O := hD x List.mem_cons_self
      obtain ⟨hxs_cd, ih_s, ih_y⟩ := ih (fun z hz => hD z (List.mem_cons_of_mem x hz))
      refine ⟨by simp only [List.map_cons, List.prod_cons]; exact hx_cd.mul hxs_cd,
        fun p hp => ?_, fun k p hp => ?_⟩
      · simp only [List.map_cons, List.prod_cons, listFocusSplits, List.sum_cons, List.map_map]
        rw [pderivS_mul_open hO hx_cd hxs_cd p hp, ih_s p hp]
        have hmul_sum : ∀ L : List (List X × X × List X),
            D x p * (L.map fun s =>
              (s.1.map fun z => D z p).prod * pderivS (D s.2.1) p *
                (s.2.2.map fun z => D z p).prod).sum =
            (L.map ((fun s : List X × X × List X =>
              (s.1.map fun z => D z p).prod * pderivS (D s.2.1) p *
                (s.2.2.map fun z => D z p).prod) ∘
              fun s => (x :: s.1, s.2.1, s.2.2))).sum := by
          intro L; induction L with
          | nil => simp
          | cons s L ihL =>
              simp only [List.map_cons, List.sum_cons, Function.comp_apply, List.prod_cons]
              rw [mul_add, ihL]; ring
        rw [hmul_sum (listFocusSplits xs)]
        simp only [List.map_nil, List.prod_nil]; ring
      · simp only [List.map_cons, List.prod_cons, listFocusSplits, List.sum_cons, List.map_map]
        rw [pderivY3_mul_open hO k hx_cd hxs_cd p hp, ih_y k p hp]
        have hmul_sum : ∀ L : List (List X × X × List X),
            D x p * (L.map fun s =>
              (s.1.map fun z => D z p).prod * pderivY3 k (D s.2.1) p *
                (s.2.2.map fun z => D z p).prod).sum =
            (L.map ((fun s : List X × X × List X =>
              (s.1.map fun z => D z p).prod * pderivY3 k (D s.2.1) p *
                (s.2.2.map fun z => D z p).prod) ∘
              fun s => (x :: s.1, s.2.1, s.2.2))).sum := by
          intro L; induction L with
          | nil => simp
          | cons s L ihL =>
              simp only [List.map_cons, List.sum_cons, Function.comp_apply, List.prod_cons]
              rw [mul_add, ihL]; ring
        rw [hmul_sum (listFocusSplits xs)]
        simp only [List.map_nil, List.prod_nil]; ring

/-- One spatial differentiation step `∂_{x^k}` on a `SeeleyFdbTerm`. -/
def fdbStepY (k : Fin 3) (t : SeeleyFdbTerm) : List SeeleyFdbTerm :=
  ⟨t.coeff, t.q, t.d_factors, t.a, t.γ ++ [k]⟩ ::
    ⟨-t.coeff, t.q + 1, (0, [k]) :: t.d_factors, t.a + 1, t.γ⟩ ::
    (listFocusSplits t.d_factors).map fun s =>
      ⟨t.coeff, t.q, s.1 ++ ((s.2.1.1, s.2.1.2 ++ [k]) :: s.2.2), t.a, t.γ⟩

/-- One time differentiation step `∂_u` on a `SeeleyFdbTerm`. -/
def fdbStepS (t : SeeleyFdbTerm) : List SeeleyFdbTerm :=
  ⟨t.coeff, t.q, t.d_factors, t.a + 1, t.γ⟩ ::
    ⟨-t.coeff, t.q + 1, (1, []) :: t.d_factors, t.a + 1, t.γ⟩ ::
    (listFocusSplits t.d_factors).map fun s =>
      ⟨t.coeff, t.q, s.1 ++ ((s.2.1.1 + 1, s.2.1.2) :: s.2.2), t.a, t.γ⟩

/-- Spatial Faà di Bruno list applying `fdbStepY` left-to-right along `α`. -/
def fdbSpatial (α : List (Fin 3)) : List SeeleyFdbTerm :=
  α.foldl (fun ts k => ts.flatMap (fdbStepY k)) [⟨1, 0, [], 0, []⟩]

/-- Full `(m, α)` Faà di Bruno list for `∂_u^m ∂_x^α [F(u - b * d(u, x), x)]`. -/
def fdbTerms : ℕ → List (Fin 3) → List SeeleyFdbTerm
  | 0, α => fdbSpatial α
  | m + 1, α => (fdbTerms m α).flatMap fdbStepS

/-- Total `(d⁻¹)`-blowup weight `∑_{(m_ℓ, β_ℓ) ∈ d_factors} (m_ℓ + |β_ℓ| - 1)` of a Faà di Bruno term. -/
def fdbDistWeight (t : SeeleyFdbTerm) : ℕ :=
  (t.d_factors.map fun f => f.1 + f.2.length - 1).sum

/-- Numerical evaluation of a `SeeleyFdbTerm` at scale `b : ℝ` and point `p : ℝ × Vec3`. -/
def evalFdbTerm (d_fn F : ℝ × Vec3 → ℝ) (b : ℝ) (t : SeeleyFdbTerm) (p : ℝ × Vec3) : ℝ :=
  t.coeff * (b ^ t.q) *
    ((t.d_factors.map fun f => iterTimeDeriv f.1 (iterSpatialDeriv3 f.2 d_fn) p).prod) *
    (iterTimeDeriv t.a (iterSpatialDeriv3 t.γ F) (p.1 - b * d_fn p, p.2))

lemma fdbTerms_invariants (m : ℕ) (α : List (Fin 3)) :
    (∃ rest : List SeeleyFdbTerm,
      fdbTerms m α = ⟨1, 0, [], m, α⟩ :: rest ∧
      ∀ t ∈ rest, 1 ≤ t.q) ∧
    ∀ t ∈ fdbTerms m α,
      t.q = t.d_factors.length ∧
      (∀ f ∈ t.d_factors, 1 ≤ f.1 + f.2.length) ∧
      t.a + t.γ.length + fdbDistWeight t = m + α.length := by
  have hfocus_wt : ∀ (fs : List (ℕ × List (Fin 3)))
      (hfs : ∀ f ∈ fs, 1 ≤ f.1 + f.2.length)
      (s : List (ℕ × List (Fin 3)) × (ℕ × List (Fin 3)) × List (ℕ × List (Fin 3)))
      (hs : s ∈ listFocusSplits fs)
      (f_new : ℕ × List (Fin 3))
      (hf_new : f_new.1 + f_new.2.length = s.2.1.1 + s.2.1.2.length + 1),
      (s.1 ++ (f_new :: s.2.2)).length = fs.length ∧
      (∀ f ∈ s.1 ++ (f_new :: s.2.2), 1 ≤ f.1 + f.2.length) ∧
      ((s.1 ++ (f_new :: s.2.2)).map fun f => f.1 + f.2.length - 1).sum =
        (fs.map fun f => f.1 + f.2.length - 1).sum + 1 := by
    intro fs hfs s hs f_new hf_new
    obtain ⟨heq, hlen, hmid, h1, h2⟩ := listFocusSplits_props fs s hs
    have hmid_pos : 1 ≤ s.2.1.1 + s.2.1.2.length := hfs s.2.1 hmid
    refine ⟨by simp; omega, ?_, ?_⟩
    · intro f hf
      simp only [List.mem_append, List.mem_cons] at hf
      rcases hf with hf1 | rfl | hf2
      · exact hfs f (h1 f hf1)
      · omega
      · exact hfs f (h2 f hf2)
    · conv_rhs => rw [← heq]
      simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
      omega
  have hstepY_inv : ∀ (k : Fin 3) {N : ℕ} {t : SeeleyFdbTerm},
      t.q = t.d_factors.length →
      (∀ f ∈ t.d_factors, 1 ≤ f.1 + f.2.length) →
      t.a + t.γ.length + fdbDistWeight t = N →
      ∀ u ∈ fdbStepY k t,
        t.q ≤ u.q ∧
        u.q = u.d_factors.length ∧
        (∀ f ∈ u.d_factors, 1 ≤ f.1 + f.2.length) ∧
        u.a + u.γ.length + fdbDistWeight u = N + 1 := by
    intro k N t hq hpos hwt u hu
    simp only [fdbStepY, List.mem_cons, List.mem_map] at hu
    rcases hu with rfl | rfl | ⟨s, hs, rfl⟩
    · refine ⟨le_rfl, hq, hpos, ?_⟩
      dsimp only [fdbDistWeight] at hwt ⊢; simp; omega
    · refine ⟨Nat.le_succ t.q, by simp [hq], ?_, ?_⟩
      · intro f hf
        rcases List.mem_cons.mp hf with hf_eq | hf_rest
        · rw [hf_eq]; simp
        · exact hpos f hf_rest
      · dsimp only [fdbDistWeight] at hwt ⊢; simp; omega
    · obtain ⟨hlen_u, hpos_u, hwt_u⟩ :=
        hfocus_wt t.d_factors hpos s hs (s.2.1.1, s.2.1.2 ++ [k]) (by simp; omega)
      refine ⟨le_rfl, by rw [hq, hlen_u], hpos_u, ?_⟩
      dsimp only [fdbDistWeight] at hwt ⊢
      rw [hwt_u]; omega
  have hstepS_inv : ∀ {N : ℕ} {t : SeeleyFdbTerm},
      t.q = t.d_factors.length →
      (∀ f ∈ t.d_factors, 1 ≤ f.1 + f.2.length) →
      t.a + t.γ.length + fdbDistWeight t = N →
      ∀ u ∈ fdbStepS t,
        t.q ≤ u.q ∧
        u.q = u.d_factors.length ∧
        (∀ f ∈ u.d_factors, 1 ≤ f.1 + f.2.length) ∧
        u.a + u.γ.length + fdbDistWeight u = N + 1 := by
    intro N t hq hpos hwt u hu
    simp only [fdbStepS, List.mem_cons, List.mem_map] at hu
    rcases hu with rfl | rfl | ⟨s, hs, rfl⟩
    · refine ⟨le_rfl, hq, hpos, ?_⟩
      dsimp only [fdbDistWeight] at hwt ⊢; omega
    · refine ⟨Nat.le_succ t.q, by simp [hq], ?_, ?_⟩
      · intro f hf
        rcases List.mem_cons.mp hf with hf_eq | hf_rest
        · rw [hf_eq]; simp
        · exact hpos f hf_rest
      · dsimp only [fdbDistWeight] at hwt ⊢; simp; omega
    · obtain ⟨hlen_u, hpos_u, hwt_u⟩ :=
        hfocus_wt t.d_factors hpos s hs (s.2.1.1 + 1, s.2.1.2) (by simp; omega)
      refine ⟨le_rfl, by rw [hq, hlen_u], hpos_u, ?_⟩
      dsimp only [fdbDistWeight] at hwt ⊢
      rw [hwt_u]; omega
  -- First prove for `m = 0` (`fdbSpatial α`) via `List.reverseRecOn α`.
  have hsp_all : ∀ β : List (Fin 3),
      (∃ rest : List SeeleyFdbTerm,
        fdbSpatial β = ⟨1, 0, [], 0, β⟩ :: rest ∧
        ∀ t ∈ rest, 1 ≤ t.q) ∧
      ∀ t ∈ fdbSpatial β,
        t.q = t.d_factors.length ∧
        (∀ f ∈ t.d_factors, 1 ≤ f.1 + f.2.length) ∧
        t.a + t.γ.length + fdbDistWeight t = β.length := by
    intro β
    induction β using List.reverseRecOn with
    | nil =>
        refine ⟨⟨[], rfl, fun t ht => by cases ht⟩, fun t ht => ?_⟩
        simp only [fdbSpatial, List.foldl_nil, List.mem_singleton] at ht
        subst ht
        refine ⟨rfl, ?_, by simp [fdbDistWeight]⟩
        intro f hf; simp at hf
    | append_singleton β k ih =>
        obtain ⟨⟨rest, hhead, hrest_q⟩, hall⟩ := ih
        have hsp_app : fdbSpatial (β ++ [k]) = (fdbSpatial β).flatMap (fdbStepY k) := by
          simp [fdbSpatial, List.foldl_append]
        refine ⟨?_, ?_⟩
        · rw [hsp_app, hhead]
          simp only [List.flatMap_cons, fdbStepY, listFocusSplits, List.map_nil]
          refine ⟨⟨-1, 1, [(0, [k])], 1, β⟩ :: rest.flatMap (fdbStepY k), rfl, ?_⟩
          intro u hu
          rcases List.mem_cons.mp hu with rfl | hu_rest
          · norm_num
          · rcases List.mem_flatMap.mp hu_rest with ⟨t, ht, hut⟩
            have ht_mem : t ∈ fdbSpatial β := by rw [hhead]; exact List.mem_cons_of_mem _ ht
            obtain ⟨hq, hpos, hwt⟩ := hall t ht_mem
            have hle := (hstepY_inv k hq hpos hwt u hut).1
            exact le_trans (hrest_q t ht) hle
        · intro u hu
          rw [hsp_app, List.mem_flatMap] at hu
          rcases hu with ⟨t, ht, hut⟩
          obtain ⟨hq, hpos, hwt⟩ := hall t ht
          obtain ⟨_, hq_u, hpos_u, hwt_u⟩ := hstepY_inv k hq hpos hwt u hut
          exact ⟨hq_u, hpos_u, by simpa using hwt_u⟩
  -- Then induct on `m : ℕ`.
  induction m with
  | zero =>
      obtain ⟨h1, h2⟩ := hsp_all α
      exact ⟨h1, fun t ht => by simpa only [Nat.zero_add] using h2 t ht⟩
  | succ m ih =>
      obtain ⟨⟨rest, hhead, hrest_q⟩, hall⟩ := ih
      dsimp only [fdbTerms]
      refine ⟨?_, ?_⟩
      · rw [hhead]
        simp only [List.flatMap_cons, fdbStepS, listFocusSplits, List.map_nil]
        refine ⟨⟨-1, 1, [(1, [])], m + 1, α⟩ :: rest.flatMap fdbStepS, rfl, ?_⟩
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu_rest
        · norm_num
        · rcases List.mem_flatMap.mp hu_rest with ⟨t, ht, hut⟩
          have ht_mem : t ∈ fdbTerms m α := by rw [hhead]; exact List.mem_cons_of_mem _ ht
          obtain ⟨hq, hpos, hwt⟩ := hall t ht_mem
          have hle := (hstepS_inv hq hpos hwt u hut).1
          exact le_trans (hrest_q t ht) hle
      · intro u hu
        rw [List.mem_flatMap] at hu
        rcases hu with ⟨t, ht, hut⟩
        obtain ⟨hq, hpos, hwt⟩ := hall t ht
        obtain ⟨_, hq_u, hpos_u, hwt_u⟩ := hstepS_inv hq hpos hwt u hut
        exact ⟨hq_u, hpos_u, by omega⟩

lemma contDiffOn_list_sum_open {X : Type*} (L : List X)
    {O : Set (ℝ × Vec3)} (_hO : IsOpen O)
    {G : X → ℝ × Vec3 → ℝ} (hG : ∀ x ∈ L, ContDiffOn ℝ (⊤ : ℕ∞) (G x) O) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p => (L.map fun x => G x p).sum) O := by
  induction L with
  | nil => simp; exact contDiffOn_const
  | cons a L ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (hG a List.mem_cons_self).add (ih fun x hx => hG x (List.mem_cons_of_mem a hx))

lemma pderiv_list_sum_open {X : Type*} (L : List X)
    {O : Set (ℝ × Vec3)} (hO : IsOpen O)
    {G : X → ℝ × Vec3 → ℝ} (hG : ∀ x ∈ L, ContDiffOn ℝ (⊤ : ℕ∞) (G x) O) :
    (∀ p ∈ O,
      pderivS (fun q => (L.map fun x => G x q).sum) p =
        (L.map fun x => pderivS (G x) p).sum) ∧
    (∀ (k : Fin 3), ∀ p ∈ O,
      pderivY3 k (fun q => (L.map fun x => G x q).sum) p =
        (L.map fun x => pderivY3 k (G x) p).sum) := by
  induction L with
  | nil =>
      refine ⟨fun p _ => ?_, fun k p _ => ?_⟩
      · simp [pderivS]
      · simp [pderivY3]
  | cons a L ih =>
      have ha_cd := hG a List.mem_cons_self
      have hL_cd := contDiffOn_list_sum_open L hO (fun x hx => hG x (List.mem_cons_of_mem a hx))
      obtain ⟨ih_s, ih_y⟩ := ih (fun x hx => hG x (List.mem_cons_of_mem a hx))
      refine ⟨fun p hp => ?_, fun k p hp => ?_⟩
      · simp only [List.map_cons, List.sum_cons]
        rw [pderivS_add_open hO ha_cd hL_cd p hp, ih_s p hp]
      · simp only [List.map_cons, List.sum_cons]
        rw [pderivY3_add_open hO k ha_cd hL_cd p hp, ih_y k p hp]

set_option maxHeartbeats 400000 in
/-- Exact Faà di Bruno expansion of `iterTimeDeriv m (iterSpatialDeriv3 α (fun p => F (p.1 - b * d_fn p, p.2)))`
on any open set `U` where `d_fn` is `C^∞` and `(p.1 - b * d_fn p, p.2) ∈ V` (`V` open, `F` `C^∞` on `V`). -/
lemma iterDeriv_seeleyShift_eq_fdbTerms {U V : Set (ℝ × Vec3)}
    (hU : IsOpen U) (hV : IsOpen V)
    {d_fn F : ℝ × Vec3 → ℝ} (hd_cd : ContDiffOn ℝ (⊤ : ℕ∞) d_fn U)
    (hF_cd : ContDiffOn ℝ (⊤ : ℕ∞) F V)
    (b : ℝ) (hmaps : ∀ p ∈ U, (p.1 - b * d_fn p, p.2) ∈ V)
    (m : ℕ) (α : List (Fin 3)) :
    ∀ p ∈ U,
      iterTimeDeriv m (iterSpatialDeriv3 α (fun q => F (q.1 - b * d_fn q, q.2))) p =
        ((fdbTerms m α).map fun t => evalFdbTerm d_fn F b t p).sum := by
  let shiftMap : ℝ × Vec3 → ℝ × Vec3 := fun q => (q.1 - b * d_fn q, q.2)
  have hshift_cd : ContDiffOn ℝ (⊤ : ℕ∞) shiftMap U :=
    (contDiffOn_fst.sub (contDiffOn_const.mul hd_cd)).prodMk contDiffOn_snd
  have hshift_maps : Set.MapsTo shiftMap U V := hmaps
  have hterm_cd : ∀ t : SeeleyFdbTerm, ContDiffOn ℝ (⊤ : ℕ∞) (evalFdbTerm d_fn F b t) U := by
    intro t
    unfold evalFdbTerm
    have hprod_cd := (pderiv_list_prod_open t.d_factors hU
      (fun f _ => contDiffOn_iterTimeDeriv_top hU f.1
        (contDiffOn_iterSpatialDeriv3_top hU f.2 hd_cd))).1
    have hF_t_cd : ContDiffOn ℝ (⊤ : ℕ∞) (iterTimeDeriv t.a (iterSpatialDeriv3 t.γ F)) V :=
      contDiffOn_iterTimeDeriv_top hV t.a (contDiffOn_iterSpatialDeriv3_top hV t.γ hF_cd)
    exact ((contDiffOn_const.mul hprod_cd).mul (hF_t_cd.comp hshift_cd hshift_maps))
  -- Chain-rule derivative of `G ∘ shiftMap` for any `ContDiffOn ℝ ⊤ G V`.
  have hshift_pderiv : ∀ {G : ℝ × Vec3 → ℝ}, ContDiffOn ℝ (⊤ : ℕ∞) G V →
      ∀ p ∈ U,
        pderivS (fun q => G (shiftMap q)) p =
          pderivS G (shiftMap p) * (1 - b * pderivS d_fn p) ∧
        ∀ k : Fin 3,
          pderivY3 k (fun q => G (shiftMap q)) p =
            pderivY3 k G (shiftMap p) - b * pderivS G (shiftMap p) * pderivY3 k d_fn p := by
    intro G hG p hp
    have hq_V : shiftMap p ∈ V := hmaps p hp
    have hG_diff : DifferentiableAt ℝ G (shiftMap p) :=
      (hG.contDiffAt (hV.mem_nhds hq_V)).differentiableAt (by simp)
    have hfd_s := (contDiffOn_pderivS_top hV hG).2.1 (shiftMap p) hq_V
    constructor
    · have hd1 : HasDerivAt (fun τ : ℝ => τ - b * d_fn (τ, p.2))
          (1 - b * pderivS d_fn p) p.1 :=
        (hasDerivAt_id p.1).sub (((contDiffOn_pderivS_top hU hd_cd).1 p hp).const_mul b)
      have hcurve : HasDerivAt (fun τ : ℝ => shiftMap (τ, p.2))
          (1 - b * pderivS d_fn p, (0 : Vec3)) p.1 :=
        hd1.prodMk (hasDerivAt_const p.1 p.2)
      have hch : HasDerivAt (fun τ : ℝ => G (shiftMap (τ, p.2)))
          (fderiv ℝ G (shiftMap p) (1 - b * pderivS d_fn p, (0 : Vec3))) p.1 :=
        show HasDerivAt (G ∘ fun τ : ℝ => shiftMap (τ, p.2)) _ p.1 from
          hG_diff.hasFDerivAt.comp_hasDerivAt p.1 hcurve
      have hlin : fderiv ℝ G (shiftMap p) (1 - b * pderivS d_fn p, (0 : Vec3)) =
          pderivS G (shiftMap p) * (1 - b * pderivS d_fn p) := by
        have hv : (1 - b * pderivS d_fn p, (0 : Vec3)) =
            (1 - b * pderivS d_fn p) • ((1 : ℝ), (0 : Vec3)) := by ext <;> simp
        rw [hv, map_smul, smul_eq_mul, ← hfd_s]; ring
      rw [hlin] at hch
      exact hch.deriv
    · intro k
      have hfd_k := (contDiffOn_pderivY3_top hV hG k).2.1 (shiftMap p) hq_V
      have hd1 : HasDerivAt (fun τ : ℝ => p.1 - b * d_fn (p.1, p.2 + τ • basisVec3 k))
          (0 - b * pderivY3 k d_fn p) 0 :=
        (hasDerivAt_const (0 : ℝ) p.1).sub
          (((contDiffOn_pderivY3_top hU hd_cd k).1 p hp).const_mul b)
      have hd2 : HasDerivAt (fun τ : ℝ => p.2 + τ • basisVec3 k) (basisVec3 k) 0 := by
        have h := ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec3 k)).const_add p.2
        rwa [one_smul] at h
      have hcurve : HasDerivAt (fun τ : ℝ => shiftMap (p.1, p.2 + τ • basisVec3 k))
          (0 - b * pderivY3 k d_fn p, basisVec3 k) 0 := hd1.prodMk hd2
      have hp0_eq : shiftMap (p.1, p.2 + (0 : ℝ) • basisVec3 k) = shiftMap p := by simp [shiftMap]
      have hG_fd := hG_diff.hasFDerivAt
      rw [← hp0_eq] at hG_fd
      have hch : HasDerivAt (fun τ : ℝ => G (shiftMap (p.1, p.2 + τ • basisVec3 k)))
          (fderiv ℝ G (shiftMap p) (0 - b * pderivY3 k d_fn p, basisVec3 k)) 0 := by
        have h1 := hG_fd.comp_hasDerivAt 0 hcurve
        rw [hp0_eq] at h1
        exact h1
      have hlin : fderiv ℝ G (shiftMap p) (0 - b * pderivY3 k d_fn p, basisVec3 k) =
          pderivY3 k G (shiftMap p) - b * pderivS G (shiftMap p) * pderivY3 k d_fn p := by
        have hv : (0 - b * pderivY3 k d_fn p, basisVec3 k) =
            (- b * pderivY3 k d_fn p) • ((1 : ℝ), (0 : Vec3)) + ((0 : ℝ), basisVec3 k) := by
          ext <;> simp
        rw [hv, map_add, map_smul, smul_eq_mul, ← hfd_s, ← hfd_k]; ring
      rw [hlin] at hch
      have hcomp_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => G (shiftMap q)) U :=
        hG.comp hshift_cd hshift_maps
      exact ((contDiffOn_pderivY3_top hU hcomp_cd k).1 p hp).unique hch
  -- Single-term step identities for `pderivY3 k (evalFdbTerm ... t)` and `pderivS (evalFdbTerm ... t)`.
  have heval_stepY : ∀ (k : Fin 3) (t : SeeleyFdbTerm), ∀ p ∈ U,
      pderivY3 k (evalFdbTerm d_fn F b t) p =
        ((fdbStepY k t).map fun u => evalFdbTerm d_fn F b u p).sum := by
    intro k t p hp
    let c_val : ℝ := t.coeff * b ^ t.q
    let P_d : ℝ × Vec3 → ℝ := fun q =>
      (t.d_factors.map fun f => iterTimeDeriv f.1 (iterSpatialDeriv3 f.2 d_fn) q).prod
    let G_t : ℝ × Vec3 → ℝ := iterTimeDeriv t.a (iterSpatialDeriv3 t.γ F)
    have hPd_pack := pderiv_list_prod_open t.d_factors hU
      (fun f _ => contDiffOn_iterTimeDeriv_top hU f.1
        (contDiffOn_iterSpatialDeriv3_top hU f.2 hd_cd))
    have hGt_cd : ContDiffOn ℝ (⊤ : ℕ∞) G_t V :=
      contDiffOn_iterTimeDeriv_top hV t.a (contDiffOn_iterSpatialDeriv3_top hV t.γ hF_cd)
    have hGs_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => G_t (shiftMap q)) U :=
      hGt_cd.comp hshift_cd hshift_maps
    have hev_eq : evalFdbTerm d_fn F b t = fun q => c_val * (P_d q * G_t (shiftMap q)) := by
      funext q; dsimp only [evalFdbTerm, c_val, P_d, G_t, shiftMap]; ring
    rw [hev_eq, pderivY3_const_mul_open hU k c_val (hPd_pack.1.mul hGs_cd) p hp,
      pderivY3_mul_open hU k hPd_pack.1 hGs_cd p hp,
      hPd_pack.2.2 k p hp, (hshift_pderiv hGt_cd p hp).2 k]
    have hq_V : shiftMap p ∈ V := hmaps p hp
    have hGt_y : pderivY3 k G_t (shiftMap p) =
        iterTimeDeriv t.a (iterSpatialDeriv3 (t.γ ++ [k]) F) (shiftMap p) := by
      have hsp_cd : ContDiffOn ℝ (⊤ : ℕ∞) (iterSpatialDeriv3 t.γ F) V :=
        contDiffOn_iterSpatialDeriv3_top hV t.γ hF_cd
      have hcomm : ∀ (r : ℕ) (g : ℝ × Vec3 → ℝ), ContDiffOn ℝ (⊤ : ℕ∞) g V →
          ∀ q ∈ V, pderivY3 k (iterTimeDeriv r g) q = iterTimeDeriv r (pderivY3 k g) q := by
        intro r; induction r with
        | zero => intro _ _ _ _; rfl
        | succ r ihr =>
            intro g hg q hq
            rw [iterTimeDeriv, ihr (pderivS g) (contDiffOn_pderivS_top hV hg).2.2 q hq,
              iterTimeDeriv]
            exact iterTimeDeriv_congr_open hV r
              (fun w hw => ((pderivS_pderivY3_comm hV hg k).2 w hw).symm) q hq
      dsimp only [G_t]
      rw [hcomm t.a _ hsp_cd (shiftMap p) hq_V, ← iterSpatialDeriv3_append_singleton t.γ k F]
    have hGt_s : pderivS G_t (shiftMap p) =
        iterTimeDeriv (t.a + 1) (iterSpatialDeriv3 t.γ F) (shiftMap p) := by
      dsimp only [G_t]; rw [iterTimeDeriv_succ_right t.a]
    rw [hGt_y, hGt_s]
    have hdf_y : ∀ f : ℕ × List (Fin 3),
        pderivY3 k (iterTimeDeriv f.1 (iterSpatialDeriv3 f.2 d_fn)) p =
          iterTimeDeriv f.1 (iterSpatialDeriv3 (f.2 ++ [k]) d_fn) p := by
      intro f
      have hsp_cd : ContDiffOn ℝ (⊤ : ℕ∞) (iterSpatialDeriv3 f.2 d_fn) U :=
        contDiffOn_iterSpatialDeriv3_top hU f.2 hd_cd
      have hcomm : ∀ (r : ℕ) (g : ℝ × Vec3 → ℝ), ContDiffOn ℝ (⊤ : ℕ∞) g U →
          ∀ q ∈ U, pderivY3 k (iterTimeDeriv r g) q = iterTimeDeriv r (pderivY3 k g) q := by
        intro r; induction r with
        | zero => intro _ _ _ _; rfl
        | succ r ihr =>
            intro g hg q hq
            rw [iterTimeDeriv, ihr (pderivS g) (contDiffOn_pderivS_top hU hg).2.2 q hq,
              iterTimeDeriv]
            exact iterTimeDeriv_congr_open hU r
              (fun w hw => ((pderivS_pderivY3_comm hU hg k).2 w hw).symm) q hq
      rw [hcomm f.1 _ hsp_cd p hp, ← iterSpatialDeriv3_append_singleton f.2 k d_fn]
    simp only [fdbStepY, List.map_cons, List.sum_cons, List.map_map]
    have hfocus_sum : ∀ L : List (List (ℕ × List (Fin 3)) × (ℕ × List (Fin 3)) × List (ℕ × List (Fin 3))),
        c_val * ((L.map fun s =>
          (s.1.map fun f => iterTimeDeriv f.1 (iterSpatialDeriv3 f.2 d_fn) p).prod *
            pderivY3 k (iterTimeDeriv s.2.1.1 (iterSpatialDeriv3 s.2.1.2 d_fn)) p *
            (s.2.2.map fun f => iterTimeDeriv f.1 (iterSpatialDeriv3 f.2 d_fn) p).prod).sum *
          G_t (shiftMap p)) =
        (L.map ((evalFdbTerm d_fn F b · p) ∘ fun s =>
          ⟨t.coeff, t.q, s.1 ++ ((s.2.1.1, s.2.1.2 ++ [k]) :: s.2.2), t.a, t.γ⟩)).sum := by
      intro L; induction L with
      | nil => simp
      | cons s L ihL =>
          simp only [List.map_cons, List.sum_cons, Function.comp_apply]
          rw [add_mul, mul_add, ihL]
          congr 1
          dsimp only [evalFdbTerm, c_val, G_t, shiftMap]
          simp only [List.map_append, List.prod_append, List.map_cons, List.prod_cons]
          rw [hdf_y s.2.1]
          ring
    have hhead_rw : c_val * (P_d p *
          (iterTimeDeriv t.a (iterSpatialDeriv3 (t.γ ++ [k]) F) (shiftMap p) -
            b * iterTimeDeriv (t.a + 1) (iterSpatialDeriv3 t.γ F) (shiftMap p) * pderivY3 k d_fn p) +
          ((listFocusSplits t.d_factors).map fun s =>
            (s.1.map fun f => iterTimeDeriv f.1 (iterSpatialDeriv3 f.2 d_fn) p).prod *
              pderivY3 k (iterTimeDeriv s.2.1.1 (iterSpatialDeriv3 s.2.1.2 d_fn)) p *
              (s.2.2.map fun f => iterTimeDeriv f.1 (iterSpatialDeriv3 f.2 d_fn) p).prod).sum *
            G_t (shiftMap p)) =
        evalFdbTerm d_fn F b ⟨t.coeff, t.q, t.d_factors, t.a, t.γ ++ [k]⟩ p +
          evalFdbTerm d_fn F b ⟨-t.coeff, t.q + 1, (0, [k]) :: t.d_factors, t.a + 1, t.γ⟩ p +
          c_val * (((listFocusSplits t.d_factors).map fun s =>
            (s.1.map fun f => iterTimeDeriv f.1 (iterSpatialDeriv3 f.2 d_fn) p).prod *
              pderivY3 k (iterTimeDeriv s.2.1.1 (iterSpatialDeriv3 s.2.1.2 d_fn)) p *
              (s.2.2.map fun f => iterTimeDeriv f.1 (iterSpatialDeriv3 f.2 d_fn) p).prod).sum *
            G_t (shiftMap p)) := by
      dsimp only [evalFdbTerm, c_val, P_d, G_t, shiftMap]
      simp only [List.map_cons, List.prod_cons, iterTimeDeriv, iterSpatialDeriv3, pow_succ]
      ring
    rw [hhead_rw, hfocus_sum (listFocusSplits t.d_factors), add_assoc]
  have heval_stepS : ∀ (t : SeeleyFdbTerm), ∀ p ∈ U,
      pderivS (evalFdbTerm d_fn F b t) p =
        ((fdbStepS t).map fun u => evalFdbTerm d_fn F b u p).sum := by
    intro t p hp
    let c_val : ℝ := t.coeff * b ^ t.q
    let P_d : ℝ × Vec3 → ℝ := fun q =>
      (t.d_factors.map fun f => iterTimeDeriv f.1 (iterSpatialDeriv3 f.2 d_fn) q).prod
    let G_t : ℝ × Vec3 → ℝ := iterTimeDeriv t.a (iterSpatialDeriv3 t.γ F)
    have hPd_pack := pderiv_list_prod_open t.d_factors hU
      (fun f _ => contDiffOn_iterTimeDeriv_top hU f.1
        (contDiffOn_iterSpatialDeriv3_top hU f.2 hd_cd))
    have hGt_cd : ContDiffOn ℝ (⊤ : ℕ∞) G_t V :=
      contDiffOn_iterTimeDeriv_top hV t.a (contDiffOn_iterSpatialDeriv3_top hV t.γ hF_cd)
    have hGs_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => G_t (shiftMap q)) U :=
      hGt_cd.comp hshift_cd hshift_maps
    have hev_eq : evalFdbTerm d_fn F b t = fun q => c_val * (P_d q * G_t (shiftMap q)) := by
      funext q; dsimp only [evalFdbTerm, c_val, P_d, G_t, shiftMap]; ring
    rw [hev_eq, pderivS_const_mul_open hU c_val (hPd_pack.1.mul hGs_cd) p hp,
      pderivS_mul_open hU hPd_pack.1 hGs_cd p hp,
      hPd_pack.2.1 p hp, (hshift_pderiv hGt_cd p hp).1]
    have hGt_s : pderivS G_t (shiftMap p) =
        iterTimeDeriv (t.a + 1) (iterSpatialDeriv3 t.γ F) (shiftMap p) := by
      dsimp only [G_t]; rw [iterTimeDeriv_succ_right t.a]
    rw [hGt_s]
    simp only [fdbStepS, List.map_cons, List.sum_cons, List.map_map]
    have hfocus_sum : ∀ L : List (List (ℕ × List (Fin 3)) × (ℕ × List (Fin 3)) × List (ℕ × List (Fin 3))),
        c_val * ((L.map fun s =>
          (s.1.map fun f => iterTimeDeriv f.1 (iterSpatialDeriv3 f.2 d_fn) p).prod *
            pderivS (iterTimeDeriv s.2.1.1 (iterSpatialDeriv3 s.2.1.2 d_fn)) p *
            (s.2.2.map fun f => iterTimeDeriv f.1 (iterSpatialDeriv3 f.2 d_fn) p).prod).sum *
          G_t (shiftMap p)) =
        (L.map ((evalFdbTerm d_fn F b · p) ∘ fun s =>
          ⟨t.coeff, t.q, s.1 ++ ((s.2.1.1 + 1, s.2.1.2) :: s.2.2), t.a, t.γ⟩)).sum := by
      intro L; induction L with
      | nil => simp
      | cons s L ihL =>
          simp only [List.map_cons, List.sum_cons, Function.comp_apply]
          rw [add_mul, mul_add, ihL]
          congr 1
          dsimp only [evalFdbTerm, c_val, G_t, shiftMap]
          simp only [List.map_append, List.prod_append, List.map_cons, List.prod_cons]
          rw [← iterTimeDeriv_succ_right s.2.1.1]
          ring
    have hhead_rw : c_val * (P_d p *
          (iterTimeDeriv (t.a + 1) (iterSpatialDeriv3 t.γ F) (shiftMap p) *
            (1 - b * pderivS d_fn p)) +
          ((listFocusSplits t.d_factors).map fun s =>
            (s.1.map fun f => iterTimeDeriv f.1 (iterSpatialDeriv3 f.2 d_fn) p).prod *
              pderivS (iterTimeDeriv s.2.1.1 (iterSpatialDeriv3 s.2.1.2 d_fn)) p *
              (s.2.2.map fun f => iterTimeDeriv f.1 (iterSpatialDeriv3 f.2 d_fn) p).prod).sum *
            G_t (shiftMap p)) =
        evalFdbTerm d_fn F b ⟨t.coeff, t.q, t.d_factors, t.a + 1, t.γ⟩ p +
          evalFdbTerm d_fn F b ⟨-t.coeff, t.q + 1, (1, []) :: t.d_factors, t.a + 1, t.γ⟩ p +
          c_val * (((listFocusSplits t.d_factors).map fun s =>
            (s.1.map fun f => iterTimeDeriv f.1 (iterSpatialDeriv3 f.2 d_fn) p).prod *
              pderivS (iterTimeDeriv s.2.1.1 (iterSpatialDeriv3 s.2.1.2 d_fn)) p *
              (s.2.2.map fun f => iterTimeDeriv f.1 (iterSpatialDeriv3 f.2 d_fn) p).prod).sum *
            G_t (shiftMap p)) := by
      dsimp only [evalFdbTerm, c_val, P_d, G_t, shiftMap]
      simp only [List.map_cons, List.prod_cons, iterTimeDeriv, iterSpatialDeriv3, pow_succ]
      ring
    rw [hhead_rw, hfocus_sum (listFocusSplits t.d_factors), add_assoc]
  -- Prove for `m = 0` by `List.reverseRecOn α`, then induct on `m : ℕ`.
  have hflat_sum : ∀ (L : List SeeleyFdbTerm) (step : SeeleyFdbTerm → List SeeleyFdbTerm)
      (p : ℝ × Vec3),
      (L.map fun t => ((step t).map fun u => evalFdbTerm d_fn F b u p).sum).sum =
        ((L.flatMap step).map fun u => evalFdbTerm d_fn F b u p).sum := by
    intro L step p
    induction L with
    | nil => simp
    | cons t L ihL => simp [List.flatMap_cons, List.map_append, List.sum_append, ihL]
  have hsp_eq : ∀ β : List (Fin 3), ∀ p ∈ U,
      iterSpatialDeriv3 β (fun q => F (q.1 - b * d_fn q, q.2)) p =
        ((fdbSpatial β).map fun t => evalFdbTerm d_fn F b t p).sum := by
    intro β
    induction β using List.reverseRecOn with
    | nil =>
        intro p _
        simp [fdbSpatial, evalFdbTerm, iterSpatialDeriv3, iterTimeDeriv]
    | append_singleton β k ih =>
        intro p hp
        rw [iterSpatialDeriv3_append_singleton,
          pderivY3_congr_open hU k ih p hp,
          (pderiv_list_sum_open (fdbSpatial β) hU (fun t _ => hterm_cd t)).2 k p hp]
        have hcongr : ((fdbSpatial β).map fun t => pderivY3 k (evalFdbTerm d_fn F b t) p).sum =
            ((fdbSpatial β).map fun t => ((fdbStepY k t).map fun u => evalFdbTerm d_fn F b u p).sum).sum := by
          congr 1
          exact List.map_congr_left fun t _ => heval_stepY k t p hp
        rw [hcongr, hflat_sum (fdbSpatial β) (fdbStepY k) p]
        simp [fdbSpatial, List.foldl_append]
  induction m with
  | zero =>
      intro p hp
      dsimp only [iterTimeDeriv, fdbTerms]
      exact hsp_eq α p hp
  | succ m ih =>
      intro p hp
      rw [iterTimeDeriv_succ_right m,
        pderivS_congr_open hU ih p hp,
        (pderiv_list_sum_open (fdbTerms m α) hU (fun t _ => hterm_cd t)).1 p hp]
      have hcongr : ((fdbTerms m α).map fun t => pderivS (evalFdbTerm d_fn F b t) p).sum =
          ((fdbTerms m α).map fun t => ((fdbStepS t).map fun u => evalFdbTerm d_fn F b u p).sum).sum := by
        congr 1
        exact List.map_congr_left fun t _ => heval_stepS t p hp
      rw [hcongr, hflat_sum (fdbTerms m α) fdbStepS p]
      rfl

/-- 1D Vertical Taylor Remainder Lemma from iterated Vertical FTC and Lipschitz top derivative. -/
lemma vertical_taylor_remainder_le {g : ℕ → ℝ → ℝ} {u₁ u_star L_lip : ℝ}
    (hL_nn : 0 ≤ L_lip)
    (hftc : ∀ (k : ℕ) (u' : ℝ), u₁ ≤ u' → u' ≤ u_star →
      IntervalIntegrable (g (k + 1)) volume u' u_star ∧
      g k u_star - g k u' = ∫ τ in u'..u_star, g (k + 1) τ)
    (W : ℕ) :
    ∀ (a : ℕ),
      (∀ τ : ℝ, u₁ ≤ τ → τ ≤ u_star →
        |g (a + W) τ - g (a + W) u_star| ≤ L_lip * (u_star - τ)) →
      ∀ u' : ℝ, u₁ ≤ u' → u' ≤ u_star →
        |g a u' - ∑ j ∈ Finset.range (W + 1),
            ((u' - u_star) ^ j / (Nat.factorial j : ℝ)) * g (a + j) u_star| ≤
          L_lip * (u_star - u') ^ (W + 1) := by
  induction W with
  | zero =>
      intro a hlip u' hu₁ hu_st
      simp at hlip ⊢
      exact hlip u' hu₁ hu_st
  | succ W ih =>
      intro a hlip u' hu₁ hu_st
      have hlip_next : ∀ τ : ℝ, u₁ ≤ τ → τ ≤ u_star →
          |g ((a + 1) + W) τ - g ((a + 1) + W) u_star| ≤ L_lip * (u_star - τ) := by
        intro τ h1 h2
        have hidx : (a + 1) + W = a + (W + 1) := by omega
        rw [hidx]; exact hlip τ h1 h2
      have hih_τ : ∀ τ ∈ Icc u' u_star,
          |g (a + 1) τ - ∑ j ∈ Finset.range (W + 1),
              ((τ - u_star) ^ j / (Nat.factorial j : ℝ)) * g ((a + 1) + j) u_star| ≤
            L_lip * (u_star - u') ^ (W + 1) := by
        intro τ hτ
        have h1 := ih (a + 1) hlip_next τ (le_trans hu₁ hτ.1) hτ.2
        have hpow_mono : (u_star - τ) ^ (W + 1) ≤ (u_star - u') ^ (W + 1) :=
          pow_le_pow_left₀ (by linarith [hτ.2]) (by linarith [hτ.1]) (W + 1)
        exact le_trans h1 (mul_le_mul_of_nonneg_left hpow_mono hL_nn)
      obtain ⟨hint_g1, hftc_a⟩ := hftc a u' hu₁ hu_st
      let f_term : ℕ → ℝ → ℝ := fun j τ =>
        ((τ - u_star) ^ j / (Nat.factorial j : ℝ)) * g ((a + 1) + j) u_star
      let P_W : ℝ → ℝ := fun τ => ∑ j ∈ Finset.range (W + 1), f_term j τ
      have hf_cont : ∀ j : ℕ, Continuous (f_term j) := fun j =>
        (((continuous_id.sub continuous_const).pow j).div_const _).mul continuous_const
      have hPW_cont : Continuous P_W :=
        continuous_finsetSum _ fun j _ => hf_cont j
      have hPW_int : IntervalIntegrable P_W volume u' u_star := hPW_cont.intervalIntegrable _ _
      have hint_PW : ∫ τ in u'..u_star, P_W τ =
          - ∑ j ∈ Finset.range (W + 1),
              ((u' - u_star) ^ (j + 1) / (Nat.factorial (j + 1) : ℝ)) *
                g (a + (j + 1)) u_star := by
        dsimp only [P_W]
        rw [intervalIntegral.integral_finsetSum (fun j _ => (hf_cont j).intervalIntegrable _ _),
          ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [f_term]
        let antideriv : ℝ → ℝ := fun τ =>
          ((τ - u_star) ^ (j + 1) / (Nat.factorial (j + 1) : ℝ)) * g ((a + 1) + j) u_star
        have hd_anti : ∀ τ ∈ Set.uIcc u' u_star,
            HasDerivAt antideriv
              (((τ - u_star) ^ j / (Nat.factorial j : ℝ)) * g ((a + 1) + j) u_star) τ := by
          intro τ _
          have hd_pow : HasDerivAt (fun r : ℝ => (r - u_star) ^ (j + 1))
              (((j + 1 : ℕ) : ℝ) * (τ - u_star) ^ j) τ := by
            exact (((hasDerivAt_id' τ).sub_const u_star).pow (j + 1)).congr_deriv (by simp)
          have hd_div := (hd_pow.div_const (Nat.factorial (j + 1) : ℝ)).mul_const
            (g ((a + 1) + j) u_star)
          refine hd_div.congr_deriv ?_
          have hfac : (Nat.factorial (j + 1) : ℝ) = ((j + 1 : ℕ) : ℝ) * (Nat.factorial j : ℝ) := by
            rw [Nat.factorial_succ]; push_cast; rfl
          have hj1_ne : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hjf_ne : (Nat.factorial j : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
          rw [hfac]
          field_simp [hj1_ne, hjf_ne]
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_anti
          ((((continuous_id.sub continuous_const).pow j).div_const _).mul
            continuous_const |>.intervalIntegrable _ _)]
        dsimp only [antideriv]
        have hidx : (a + 1) + j = a + (j + 1) := by omega
        rw [hidx, sub_self, zero_pow (by omega), zero_div, zero_mul, zero_sub]
      have hsum_split : ∑ j ∈ Finset.range (W + 2),
            ((u' - u_star) ^ j / (Nat.factorial j : ℝ)) * g (a + j) u_star =
          g a u_star + ∑ j ∈ Finset.range (W + 1),
            ((u' - u_star) ^ (j + 1) / (Nat.factorial (j + 1) : ℝ)) *
              g (a + (j + 1)) u_star := by
        rw [Finset.sum_range_succ']
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, Nat.add_zero]
        ring
      have hrem_id : g a u' - ∑ j ∈ Finset.range (W + 2),
            ((u' - u_star) ^ j / (Nat.factorial j : ℝ)) * g (a + j) u_star =
          - ∫ τ in u'..u_star, (g (a + 1) τ - P_W τ) := by
        rw [hsum_split, intervalIntegral.integral_sub hint_g1 hPW_int, hint_PW]
        linarith [hftc_a]
      rw [hrem_id, abs_neg]
      rw [intervalIntegral.integral_of_le hu_st]
      calc |∫ τ in Ioc u' u_star, (g (a + 1) τ - P_W τ)|
          ≤ ∫ τ in Ioc u' u_star, |g (a + 1) τ - P_W τ| := by
            simpa only [Real.norm_eq_abs] using
              MeasureTheory.norm_integral_le_integral_norm
                (μ := volume.restrict (Ioc u' u_star))
                (fun τ => g (a + 1) τ - P_W τ)
        _ ≤ ∫ _τ in Ioc u' u_star, L_lip * (u_star - u') ^ (W + 1) := by
            refine MeasureTheory.setIntegral_mono_on
              ((hint_g1.sub hPW_int).1.norm)
              (integrableOn_const (hs := measure_Ioc_lt_top.ne))
              measurableSet_Ioc fun τ hτ => hih_τ τ ⟨hτ.1.le, hτ.2⟩
        _ = L_lip * (u_star - u') ^ (W + 2) := by
            rw [MeasureTheory.setIntegral_const, Real.volume_real_Ioc_of_le hu_st,
              smul_eq_mul, pow_succ]
            ring

/-- Base Seeley reflection factor `B_scale K = 3 * mollSlopeK K + 3`. -/
def seeleyScaleB (K : ℝ) : ℝ :=
  3 * mollSlopeK K + 3

/-- `r`-th dyadic Seeley reflection node `b_r = (3 * mollSlopeK K + 3) * 2^r`. -/
def seeleyNode (K : ℝ) (r : ℕ) : ℝ :=
  seeleyScaleB K * (2 : ℝ) ^ r

/-- Smooth past-time cutoff `χ_past(u) = smoothTransition ((u + 2 u_cut) / u_cut)`
(`= 0` for `u ≤ -2 u_cut`, `= 1` for `u ≥ -u_cut`). -/
def pastTimeCutoff (u_cut : ℝ) (u : ℝ) : ℝ :=
  Real.smoothTransition ((u + 2 * u_cut) / u_cut)

lemma pastTimeCutoff_props {u_cut : ℝ} (hu : 0 < u_cut) :
    ContDiff ℝ (⊤ : ℕ∞) (pastTimeCutoff u_cut) ∧
    (∀ u : ℝ, 0 ≤ pastTimeCutoff u_cut u ∧ pastTimeCutoff u_cut u ≤ 1) ∧
    (∀ u : ℝ, u ≤ -2 * u_cut → pastTimeCutoff u_cut u = 0) ∧
    (∀ u : ℝ, -u_cut ≤ u → pastTimeCutoff u_cut u = 1) := by
  refine ⟨Real.smoothTransition.contDiff.comp
    ((contDiff_id.add contDiff_const).div_const u_cut),
    fun u => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun u hle => Real.smoothTransition.zero_of_nonpos ((div_nonpos_iff).mpr (Or.inr ⟨by linarith, hu.le⟩)),
    fun u hge => Real.smoothTransition.one_of_one_le ((one_le_div hu).mpr (by linarith))⟩

/-- Past-truncated subgraph function `F_cut(u, x)` vanishing identically for `u ≤ -2 u_cut`. -/
def seeleySubCut (u_cut : ℝ) (f : ℝ × Vec3 → ℝ) (p : ℝ × Vec3) : ℝ :=
  if -(5 * u_cut / 2) < p.1 then pastTimeCutoff u_cut p.1 * f p else 0

/-- Exterior Seeley series `(𝒮 f)(u, x) = ∑' r : ℕ, seeleyWeight r * seeleySubCut u_cut f (u - b_r d(u, x), x)`. -/
def seeleyExtSum (L_glob : Vec3 → ℝ) (K u_cut : ℝ) (f : ℝ × Vec3 → ℝ) (p : ℝ × Vec3) : ℝ :=
  ∑' r : ℕ,
    seeleyWeight r *
      seeleySubCut u_cut f (p.1 - seeleyNode K r * regDist L_glob K p, p.2)

set_option maxHeartbeats 600000 in
/-- Smoothness on the exterior cylinder `U_ext = {p | L_glob p.2 < p.1 ∧ p.2 ∈ ball 0 r_dom}` and
uniform linear `O(u - L_glob x)` convergence of all derivatives of `seeleyExtSum` to the subgraph
jet family `J m α (L_glob x, x)`. -/
theorem seeleyExtSum_smooth_and_jet_approx
    {L_glob : Vec3 → ℝ} {B_L K u_cut r_dom : ℝ}
    (hB_nn : 0 ≤ B_L) (hK_pos : 0 < K) (hu_cut : 0 < u_cut) (_hr_dom : 0 < r_dom)
    (hL_bd : ∀ x : Vec3, |L_glob x| ≤ B_L)
    (hL_lip : ∀ x₁ x₂ : Vec3, |L_glob x₁ - L_glob x₂| ≤ K * ‖x₁ - x₂‖)
    (hL_dom : ∀ x ∈ Metric.closedBall (0 : Vec3) r_dom, |L_glob x| ≤ u_cut / 2)
    {J : ℕ → List (Fin 3) → (ℝ × Vec3 → ℝ)}
    (hJ_open_cd : ContDiffOn ℝ (⊤ : ℕ∞) (J 0 [])
      {p : ℝ × Vec3 | -3 * u_cut < p.1 ∧ p.1 < L_glob p.2 ∧ p.2 ∈ Metric.ball (0 : Vec3) r_dom})
    (hJ_open_eq : ∀ (m : ℕ) (α : List (Fin 3)),
      ∀ p ∈ {p : ℝ × Vec3 | -3 * u_cut < p.1 ∧ p.1 < L_glob p.2 ∧ p.2 ∈ Metric.ball (0 : Vec3) r_dom},
        iterTimeDeriv m (iterSpatialDeriv3 α (J 0 [])) p = J m α p)
    (hJ_closed_bd : ∀ (m : ℕ) (α : List (Fin 3)),
      ∃ B_J L_J : ℝ, 0 ≤ B_J ∧ 0 ≤ L_J ∧
        (∀ p ∈ {p : ℝ × Vec3 | -3 * u_cut ≤ p.1 ∧ p.1 ≤ L_glob p.2 ∧
          p.2 ∈ Metric.closedBall (0 : Vec3) r_dom}, |J m α p| ≤ B_J) ∧
        (∀ p₁ ∈ {p : ℝ × Vec3 | -3 * u_cut ≤ p.1 ∧ p.1 ≤ L_glob p.2 ∧
            p.2 ∈ Metric.closedBall (0 : Vec3) r_dom},
         ∀ p₂ ∈ {p : ℝ × Vec3 | -3 * u_cut ≤ p.1 ∧ p.1 ≤ L_glob p.2 ∧
            p.2 ∈ Metric.closedBall (0 : Vec3) r_dom},
          |J m α p₁ - J m α p₂| ≤ L_J * (|p₁.1 - p₂.1| + ‖p₁.2 - p₂.2‖)))
    (hJ_vert_ftc : ∀ (m : ℕ) (α : List (Fin 3)) (x : Vec3),
      x ∈ Metric.closedBall (0 : Vec3) r_dom →
      ∀ u₁ u₂ : ℝ, -3 * u_cut ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ L_glob x →
        IntervalIntegrable (fun τ => J (m + 1) α (τ, x)) volume u₁ u₂ ∧
        J m α (u₂, x) - J m α (u₁, x) = ∫ τ in u₁..u₂, J (m + 1) α (τ, x)) :
    let U_ext : Set (ℝ × Vec3) :=
      {p : ℝ × Vec3 | L_glob p.2 < p.1 ∧ p.2 ∈ Metric.ball (0 : Vec3) r_dom}
    let f_ext := seeleyExtSum L_glob K u_cut (J 0 [])
    IsOpen U_ext ∧
    ContDiffOn ℝ (⊤ : ℕ∞) f_ext U_ext ∧
    ∀ (m : ℕ) (α : List (Fin 3)),
      ∃ C_approx : ℝ, 0 ≤ C_approx ∧
        ∀ p ∈ U_ext, p.1 - L_glob p.2 ≤ u_cut / 4 →
          |iterTimeDeriv m (iterSpatialDeriv3 α f_ext) p - J m α (L_glob p.2, p.2)| ≤
            C_approx * (p.1 - L_glob p.2) := by
  intro U_ext f_ext
  obtain ⟨hKm_pos, _, _⟩ := mollSlopeK_bounds hK_pos
  obtain ⟨hOext_open, hd_cd_ext, hd_props_ext, _, hd_higher_ext⟩ :=
    regDist_smooth_and_bounds hB_nn hK_pos hL_bd hL_lip
  let d_fn := regDist L_glob K
  let K_m := mollSlopeK K
  have hUext_sub : U_ext ⊆ extEpigraph L_glob := fun _ hp => hp.1
  have hUext_open : IsOpen U_ext :=
    hOext_open.inter (Metric.isOpen_ball.preimage continuous_snd)
  have hd_cd : ContDiffOn ℝ (⊤ : ℕ∞) d_fn U_ext := hd_cd_ext.mono hUext_sub
  have hL_cont : Continuous L_glob := by
    rw [continuous_iff_continuousAt]; intro x₀
    rw [Metric.continuousAt_iff]; intro ε hε
    refine ⟨ε / K, div_pos hε hK_pos, fun x hx => ?_⟩
    rw [Real.dist_eq]; rw [dist_eq_norm] at hx
    calc |L_glob x - L_glob x₀| ≤ K * ‖x - x₀‖ := hL_lip x x₀
      _ < K * (ε / K) := mul_lt_mul_of_pos_left hx hK_pos
      _ = ε := mul_div_cancel₀ ε hK_pos.ne'
  -- Open unbounded-below subgraph `V_sub` and smoothness / global derivative bounds of `F_sub`.
  let S_open : Set (ℝ × Vec3) :=
    {p : ℝ × Vec3 | -3 * u_cut < p.1 ∧ p.1 < L_glob p.2 ∧ p.2 ∈ Metric.ball (0 : Vec3) r_dom}
  let S_closed : Set (ℝ × Vec3) :=
    {p : ℝ × Vec3 | -3 * u_cut ≤ p.1 ∧ p.1 ≤ L_glob p.2 ∧ p.2 ∈ Metric.closedBall (0 : Vec3) r_dom}
  let V_sub : Set (ℝ × Vec3) :=
    {p : ℝ × Vec3 | p.1 < L_glob p.2 ∧ p.2 ∈ Metric.ball (0 : Vec3) r_dom}
  have hVsub_open : IsOpen V_sub :=
    (isOpen_lt continuous_fst (hL_cont.comp continuous_snd)).inter
      (Metric.isOpen_ball.preimage continuous_snd)
  have hSopen_open : IsOpen S_open :=
    (isOpen_lt continuous_const continuous_fst).inter hVsub_open
  let F_sub : ℝ × Vec3 → ℝ := seeleySubCut u_cut (J 0 [])
  obtain ⟨hχ_cd, hχ_01, hχ_zero, hχ_one⟩ := pastTimeCutoff_props hu_cut
  have hF_zero_low : ∀ p : ℝ × Vec3, p.1 ≤ -2 * u_cut → F_sub p = 0 := by
    intro p hp
    dsimp only [F_sub, seeleySubCut]
    split_ifs with hgt
    · rw [hχ_zero p.1 hp, zero_mul]
    · rfl
  have hF_cd : ContDiffOn ℝ (⊤ : ℕ∞) F_sub V_sub := by
    intro p₀ hp₀
    apply ContDiffAt.contDiffWithinAt
    by_cases hlow : p₀.1 < -2 * u_cut
    · have hopen_low : IsOpen {p : ℝ × Vec3 | p.1 < -2 * u_cut} :=
        isOpen_lt continuous_fst continuous_const
      have hev : F_sub =ᶠ[nhds p₀] fun _ => (0 : ℝ) := by
        filter_upwards [hopen_low.mem_nhds hlow] with p hp
        exact hF_zero_low p (le_of_lt hp)
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · push Not at hlow
      have hp₀_S : p₀ ∈ S_open := ⟨by linarith [hu_cut, hlow], hp₀.1, hp₀.2⟩
      have hp₀_gt : -(5 * u_cut / 2) < p₀.1 := by linarith [hu_cut, hlow]
      have hopen_hi : IsOpen (S_open ∩ {p : ℝ × Vec3 | -(5 * u_cut / 2) < p.1}) :=
        hSopen_open.inter (isOpen_lt continuous_const continuous_fst)
      have hprod_cd : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun p : ℝ × Vec3 => pastTimeCutoff u_cut p.1 * J 0 [] p) p₀ :=
        (hχ_cd.comp contDiff_fst).contDiffAt.mul
          (hJ_open_cd.contDiffAt (hSopen_open.mem_nhds hp₀_S))
      have hev : F_sub =ᶠ[nhds p₀] fun p => pastTimeCutoff u_cut p.1 * J 0 [] p := by
        filter_upwards [hopen_hi.mem_nhds ⟨hp₀_S, hp₀_gt⟩] with p hp
        dsimp only [F_sub, seeleySubCut]
        exact ite_eq_left_iff.mpr fun h => (h hp.2).elim
      exact hprod_cd.congr_of_eventuallyEq hev
  -- Top-zone agreement (`-u_cut < q.1`) and global derivative bounds of `F_sub` on `V_sub`.
  have hF_top_eq : ∀ (a : ℕ) (γ : List (Fin 3)),
      ∀ q ∈ V_sub, -u_cut < q.1 →
        iterTimeDeriv a (iterSpatialDeriv3 γ F_sub) q = J a γ q := by
    intro a γ q hq hq_gt
    let V_top : Set (ℝ × Vec3) := V_sub ∩ {r : ℝ × Vec3 | -u_cut < r.1}
    have hVtop_open : IsOpen V_top :=
      hVsub_open.inter (isOpen_lt continuous_const continuous_fst)
    have hq_top : q ∈ V_top := ⟨hq, hq_gt⟩
    have hq_S : q ∈ S_open := ⟨by linarith [hu_cut, hq_gt], hq.1, hq.2⟩
    have hfeq : ∀ r ∈ V_top, F_sub r = J 0 [] r := by
      intro r hr
      have hr_gt : -u_cut < r.1 := hr.2
      dsimp only [F_sub, seeleySubCut]
      rw [ite_eq_left_iff.mpr fun h => (h (by linarith [hu_cut, hr_gt])).elim,
        hχ_one r.1 hr_gt.le, one_mul]
    rw [iterTimeDeriv_congr_open hVtop_open a
      (iterSpatialDeriv3_congr_open hVtop_open γ hfeq) q hq_top,
      hJ_open_eq a γ q hq_S]
  have hF_deriv_bd : ∀ (a : ℕ) (γ : List (Fin 3)),
      ∃ M_F : ℝ, 0 ≤ M_F ∧
        ∀ q ∈ V_sub, |iterTimeDeriv a (iterSpatialDeriv3 γ F_sub) q| ≤ M_F := by
    intro a γ
    let χ_p : ℝ × Vec3 → ℝ := fun r => pastTimeCutoff u_cut r.1
    have hχp_cd : ContDiff ℝ (⊤ : ℕ∞) χ_p := hχ_cd.comp contDiff_fst
    have htm_bd : ∀ tm ∈ timeSplits a, ∃ C_tm : ℝ, 0 ≤ C_tm ∧
        ∀ q ∈ S_open,
          |iterTimeDeriv tm.1 χ_p q * iterTimeDeriv tm.2 (iterSpatialDeriv3 γ (J 0 [])) q| ≤
            C_tm := by
      intro tm _
      have hχ_tm_cont : Continuous (fun u : ℝ => iterTimeDeriv tm.1 χ_p (u, (0 : Vec3))) := by
        have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (iterTimeDeriv tm.1 χ_p) Set.univ :=
          contDiffOn_iterTimeDeriv_top isOpen_univ tm.1 hχp_cd.contDiffOn
        exact (contDiffOn_univ.mp h1).continuous.comp (continuous_id.prodMk continuous_const)
      obtain ⟨M_χ, hMχ⟩ := (isCompact_Icc (a := -3 * u_cut) (b := u_cut)).exists_bound_of_continuousOn
        hχ_tm_cont.continuousOn
      obtain ⟨B_J, _, hBJ_nn, _, hBJ, _⟩ := hJ_closed_bd tm.2 γ
      let C_tm : ℝ := max 0 M_χ * B_J
      refine ⟨C_tm, mul_nonneg (le_max_left _ _) hBJ_nn, fun q hq => ?_⟩
      have hχ_indep : iterTimeDeriv tm.1 χ_p q = iterTimeDeriv tm.1 χ_p (q.1, (0 : Vec3)) := by
        have hind : ∀ (k : ℕ) (u : ℝ) (x : Vec3),
            iterTimeDeriv k χ_p (u, x) = iterTimeDeriv k χ_p (u, (0 : Vec3)) := by
          intro k; induction k with
          | zero => intro _ _; rfl
          | succ k ihk =>
              intro u x
              rw [iterTimeDeriv_succ_right k]
              dsimp only [pderivS]
              have hfn : (fun τ : ℝ => iterTimeDeriv k χ_p (τ, x)) =
                  fun τ : ℝ => iterTimeDeriv k χ_p (τ, (0 : Vec3)) := by
                funext τ; exact ihk τ x
              rw [hfn]
        exact hind tm.1 q.1 q.2
      have hq_cl : q ∈ S_closed :=
        ⟨hq.1.le, hq.2.1.le, Metric.ball_subset_closedBall hq.2.2⟩
      have hq_u_up : q.1 ≤ u_cut := by
        have hLd := (abs_le.mp (hL_dom q.2 hq_cl.2.2)).2
        linarith [hq.2.1, hLd, hu_cut]
      have hχ_le : |iterTimeDeriv tm.1 χ_p q| ≤ max 0 M_χ := by
        rw [hχ_indep]
        exact le_trans (by simpa only [Real.norm_eq_abs] using hMχ q.1 ⟨hq.1.le, hq_u_up⟩)
          (le_max_right 0 M_χ)
      rw [abs_mul, hJ_open_eq tm.2 γ q hq]
      exact mul_le_mul hχ_le (hBJ q hq_cl) (abs_nonneg _) (le_max_left _ _)
    obtain ⟨C_max, hCmax_nn, hCmax⟩ :=
      exists_uniform_bound_on_list (timeSplits a)
        (P := fun tm b => ∀ q ∈ S_open,
          |iterTimeDeriv tm.1 χ_p q * iterTimeDeriv tm.2 (iterSpatialDeriv3 γ (J 0 [])) q| ≤ b)
        (fun _ _ _ _ hle hP q hq => le_trans (hP q hq) hle)
        htm_bd
    refine ⟨((timeSplits a).length : ℝ) * C_max, by positivity, fun q hq => ?_⟩
    by_cases hlow : q.1 < -2 * u_cut
    · let V_low : Set (ℝ × Vec3) := V_sub ∩ {r : ℝ × Vec3 | r.1 < -2 * u_cut}
      have hVlow_open : IsOpen V_low :=
        hVsub_open.inter (isOpen_lt continuous_fst continuous_const)
      have hfeq0 : ∀ r ∈ V_low, F_sub r = 0 := fun r hr => hF_zero_low r hr.2.le
      rw [iterTimeDeriv_congr_open hVlow_open a
        (iterSpatialDeriv3_congr_open hVlow_open γ hfeq0) q ⟨hq, hlow⟩]
      have hz0 : iterTimeDeriv a (iterSpatialDeriv3 γ (fun _ : ℝ × Vec3 => (0 : ℝ))) q = 0 := by
        rw [iterSpatialDeriv3_zero γ, iterTimeDeriv_zero a]
      rw [hz0, abs_zero]; positivity
    · push Not at hlow
      let V_hi : Set (ℝ × Vec3) := S_open ∩ {r : ℝ × Vec3 | -(5 * u_cut / 2) < r.1}
      have hVhi_open : IsOpen V_hi :=
        hSopen_open.inter (isOpen_lt continuous_const continuous_fst)
      have hq_S : q ∈ S_open := ⟨by linarith [hu_cut, hlow], hq.1, hq.2⟩
      have hq_gt : -(5 * u_cut / 2) < q.1 := by linarith [hu_cut, hlow]
      have hq_hi : q ∈ V_hi := ⟨hq_S, hq_gt⟩
      have hfeq_hi : ∀ r ∈ V_hi, F_sub r = χ_p r * J 0 [] r := by
        intro r hr
        dsimp only [F_sub, seeleySubCut, χ_p]
        exact ite_eq_left_iff.mpr fun h => (h hr.2).elim
      have hsp_pull : ∀ (β : List (Fin 3)) {g : ℝ × Vec3 → ℝ},
          ContDiffOn ℝ (⊤ : ℕ∞) g V_hi →
          ∀ r ∈ V_hi,
            iterSpatialDeriv3 β (fun w => χ_p w * g w) r = χ_p r * iterSpatialDeriv3 β g r := by
        intro β; induction β with
        | nil => intro _ _ _ _; rfl
        | cons k β ih =>
            intro g hg r hr
            dsimp only [iterSpatialDeriv3]
            have hstep : ∀ w ∈ V_hi,
                pderivY3 k (fun z => χ_p z * g z) w = χ_p w * pderivY3 k g w := by
              intro w hw
              rw [pderivY3_mul_open hVhi_open k hχp_cd.contDiffOn hg w hw]
              have hχ_yk : pderivY3 k χ_p w = 0 := by
                dsimp only [pderivY3, χ_p]; simp
              rw [hχ_yk, zero_mul, add_zero]
            rw [iterSpatialDeriv3_congr_open hVhi_open β hstep r hr]
            exact ih (contDiffOn_pderivY3_top hVhi_open hg k).2.2 r hr
      have hJ_hi_cd : ContDiffOn ℝ (⊤ : ℕ∞) (J 0 []) V_hi :=
        hJ_open_cd.mono Set.inter_subset_left
      rw [iterTimeDeriv_congr_open hVhi_open a
        (iterSpatialDeriv3_congr_open hVhi_open γ hfeq_hi) q hq_hi,
        iterTimeDeriv_congr_open hVhi_open a (hsp_pull γ hJ_hi_cd) q hq_hi,
        iterTimeDeriv_mul_timeSplits_open hVhi_open a hχp_cd.contDiffOn
          (contDiffOn_iterSpatialDeriv3_top hVhi_open γ hJ_hi_cd) q hq_hi]
      have hJ_congr : ∀ tm ∈ timeSplits a,
          iterTimeDeriv tm.2 (iterSpatialDeriv3 γ (J 0 [])) q =
            J tm.2 γ q := by
        intro tm _
        exact hJ_open_eq tm.2 γ q hq_S
      refine abs_list_map_sum_le (timeSplits a) _ hCmax_nn fun tm htm => ?_
      exact hCmax tm htm q hq_S
  -- Shifted map `(p.1 - seeleyNode K r * d_fn p, p.2) ∈ V_sub` for every `p ∈ U_ext` and `r : ℕ`.
  have hshift_in_Vsub : ∀ (r : ℕ), ∀ p ∈ U_ext,
      (p.1 - seeleyNode K r * d_fn p, p.2) ∈ V_sub ∧
      0 < L_glob p.2 - (p.1 - seeleyNode K r * d_fn p) ∧
      L_glob p.2 - (p.1 - seeleyNode K r * d_fn p) ≤ seeleyNode K r * d_fn p := by
    intro r p hp
    obtain ⟨hd_pos, _, hd_lo, _⟩ := hd_props_ext p hp.1
    have hgap_pos : 0 < p.1 - L_glob p.2 := sub_pos.mpr hp.1
    have hgap_le : p.1 - L_glob p.2 ≤ (3 * K_m + 1) * d_fn p := by
      have hne : 0 < 3 * K_m + 1 := by positivity
      have hm := mul_le_mul_of_nonneg_left hd_lo hne.le
      have hrw : (3 * K_m + 1) * ((3 * K_m + 1)⁻¹ * (p.1 - L_glob p.2)) =
          p.1 - L_glob p.2 := by field_simp [hne.ne']
      rwa [hrw] at hm
    have hnode_ge : 3 * K_m + 3 ≤ seeleyNode K r := by
      dsimp only [seeleyNode, seeleyScaleB]
      have hp2 : (1 : ℝ) ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
      have hB_pos : 0 < 3 * K_m + 3 := by dsimp only [K_m]; positivity
      calc 3 * K_m + 3 = (3 * K_m + 3) * 1 := (mul_one _).symm
        _ ≤ (3 * K_m + 3) * (2 : ℝ) ^ r := mul_le_mul_of_nonneg_left hp2 hB_pos.le
    have h2d : 2 * d_fn p ≤ L_glob p.2 - (p.1 - seeleyNode K r * d_fn p) := by
      have hm := mul_le_mul_of_nonneg_right hnode_ge hd_pos.le
      linarith [hgap_le, hm]
    refine ⟨⟨by linarith [hd_pos, h2d], hp.2⟩, by linarith [hd_pos, h2d], by linarith [hgap_pos]⟩
  -- Local finiteness neighborhood around any `p₀ ∈ U_ext`.
  have hloc_finite : ∀ p₀ ∈ U_ext,
      ∃ (W₀ : Set (ℝ × Vec3)) (R_max : ℕ),
        IsOpen W₀ ∧ p₀ ∈ W₀ ∧ W₀ ⊆ U_ext ∧
        ∀ r : ℕ, R_max ≤ r →
          ∀ q ∈ W₀,
            q.1 - seeleyNode K r * d_fn q < -2 * u_cut ∧
            F_sub (q.1 - seeleyNode K r * d_fn q, q.2) = 0 := by
    intro p₀ hp₀
    have hd₀_pos : 0 < d_fn p₀ := (hd_props_ext p₀ hp₀.1).1
    let W₀' : Set (ℝ × Vec3) :=
      U_ext ∩ ({q : ℝ × Vec3 | q.1 < p₀.1 + 1} ∩ {q : ℝ × Vec3 | d_fn p₀ / 2 < d_fn q})
    have hW₀'_open : IsOpen W₀' := by
      have h1 : IsOpen {q : ℝ × Vec3 | q.1 < p₀.1 + 1} :=
        isOpen_lt continuous_fst continuous_const
      have h2 : IsOpen (U_ext ∩ {q : ℝ × Vec3 | d_fn p₀ / 2 < d_fn q}) :=
        hd_cd.continuousOn.isOpen_inter_preimage hUext_open isOpen_Ioi
      have heq_set : W₀' =
          (U_ext ∩ {q : ℝ × Vec3 | d_fn p₀ / 2 < d_fn q}) ∩ {q : ℝ × Vec3 | q.1 < p₀.1 + 1} := by
        ext q; simp only [W₀', Set.mem_inter_iff]; tauto
      rw [heq_set]
      exact h2.inter h1
    have hp₀_W : p₀ ∈ W₀' :=
      ⟨hp₀, ⟨by change p₀.1 < p₀.1 + 1; linarith,
        by change d_fn p₀ / 2 < d_fn p₀; linarith [hd₀_pos]⟩⟩
    let B_sc : ℝ := seeleyScaleB K
    have hBsc_pos : 0 < B_sc := by dsimp only [B_sc, seeleyScaleB]; positivity
    have hden_pos : 0 < B_sc * (d_fn p₀ / 2) := mul_pos hBsc_pos (half_pos hd₀_pos)
    obtain ⟨R_max, hR_max⟩ :=
      exists_nat_ge (max 0 ((p₀.1 + 1 + 2 * u_cut + 1) / (B_sc * (d_fn p₀ / 2))))
    refine ⟨W₀', R_max, hW₀'_open, hp₀_W, Set.inter_subset_left, fun r hr q hq => ?_⟩
    have hq1 : q.1 < p₀.1 + 1 := hq.2.1
    have hq2 : d_fn p₀ / 2 < d_fn q := hq.2.2
    have hnat_le_pow : ∀ n : ℕ, (n : ℝ) ≤ (2 : ℝ) ^ n := by
      intro n; induction n with
      | zero => simp
      | succ n ihn =>
          push_cast; rw [pow_succ]
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
          linarith
    have hpow_ge : (p₀.1 + 1 + 2 * u_cut + 1) / (B_sc * (d_fn p₀ / 2)) ≤ (2 : ℝ) ^ r := by
      calc (p₀.1 + 1 + 2 * u_cut + 1) / (B_sc * (d_fn p₀ / 2))
          ≤ (R_max : ℝ) := le_trans (le_max_right _ _) hR_max
        _ ≤ (r : ℝ) := Nat.cast_le.mpr hr
        _ ≤ (2 : ℝ) ^ r := hnat_le_pow r
    have hprod_ge : p₀.1 + 1 + 2 * u_cut + 1 ≤ seeleyNode K r * d_fn q := by
      have hm1 : p₀.1 + 1 + 2 * u_cut + 1 ≤ (B_sc * (d_fn p₀ / 2)) * (2 : ℝ) ^ r :=
        (div_le_iff₀' hden_pos).mp hpow_ge
      have hm2 : (B_sc * (2 : ℝ) ^ r) * (d_fn p₀ / 2) ≤ (B_sc * (2 : ℝ) ^ r) * d_fn q :=
        mul_le_mul_of_nonneg_left hq2.le (by positivity)
      dsimp only [seeleyNode, B_sc] at hm1 hm2 ⊢
      linarith
    have hlow_q : q.1 - seeleyNode K r * d_fn q < -2 * u_cut := by
      linarith [hq1, hprod_ge]
    exact ⟨hlow_q, hF_zero_low _ hlow_q.le⟩
  -- Smoothness of `f_ext` on `U_ext` and exact Faà di Bruno series representation of all derivatives.
  have hterm_cd : ∀ r : ℕ,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p => F_sub (p.1 - seeleyNode K r * d_fn p, p.2)) U_ext := by
    intro r
    exact hF_cd.comp ((contDiffOn_fst.sub (contDiffOn_const.mul hd_cd)).prodMk contDiffOn_snd)
      fun p hp => (hshift_in_Vsub r p hp).1
  have hfext_cd : ContDiffOn ℝ (⊤ : ℕ∞) f_ext U_ext := by
    intro p₀ hp₀
    obtain ⟨W₀, R_max, hW₀_open, hp₀_W, hW₀_sub, hzero_tail⟩ := hloc_finite p₀ hp₀
    have hfin_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun q => ∑ r ∈ Finset.range R_max,
          seeleyWeight r * F_sub (q.1 - seeleyNode K r * d_fn q, q.2)) W₀ :=
      ContDiffOn.sum fun r _ => contDiffOn_const.mul ((hterm_cd r).mono hW₀_sub)
    have hfeq : ∀ q ∈ W₀,
        f_ext q = ∑ r ∈ Finset.range R_max,
          seeleyWeight r * F_sub (q.1 - seeleyNode K r * d_fn q, q.2) := by
      intro q hq
      dsimp only [f_ext, seeleyExtSum]
      refine tsum_eq_sum fun r hr => ?_
      rw [Finset.mem_range, not_lt] at hr
      change seeleyWeight r * F_sub (q.1 - seeleyNode K r * d_fn q, q.2) = 0
      rw [(hzero_tail r hr q hq).2, mul_zero]
    exact ((hfin_cd.congr hfeq).contDiffAt (hW₀_open.mem_nhds hp₀_W)).contDiffWithinAt
  have hcm_time : ∀ {O : Set (ℝ × Vec3)}, IsOpen O → ∀ (k : ℕ) (c : ℝ) {g : ℝ × Vec3 → ℝ},
      ContDiffOn ℝ (⊤ : ℕ∞) g O →
      ∀ q ∈ O, iterTimeDeriv k (fun r => c * g r) q = c * iterTimeDeriv k g q := by
    intro O hO k c
    induction k with
    | zero => intro _ _ _ _; rfl
    | succ k ih =>
        intro g hg q hq
        rw [iterTimeDeriv,
          iterTimeDeriv_congr_open hO k (pderivS_const_mul_open hO c hg) q hq,
          ih (contDiffOn_pderivS_top hO hg).2.2 q hq]
        rfl
  have hfext_deriv_eq : ∀ (m : ℕ) (α : List (Fin 3)), ∀ p₀ ∈ U_ext,
      (∀ t ∈ fdbTerms m α,
        Summable fun r : ℕ =>
          seeleyWeight r * evalFdbTerm d_fn F_sub (seeleyNode K r) t p₀) ∧
      iterTimeDeriv m (iterSpatialDeriv3 α f_ext) p₀ =
        ((fdbTerms m α).map fun t =>
          ∑' r : ℕ,
            seeleyWeight r * evalFdbTerm d_fn F_sub (seeleyNode K r) t p₀).sum := by
    intro m α p₀ hp₀
    obtain ⟨W₀, R_max, hW₀_open, hp₀_W, hW₀_sub, hzero_tail⟩ := hloc_finite p₀ hp₀
    have htail_eval0 : ∀ r : ℕ, R_max ≤ r → ∀ t : SeeleyFdbTerm,
        evalFdbTerm d_fn F_sub (seeleyNode K r) t p₀ = 0 := by
      intro r hr t
      let q₀ : ℝ × Vec3 := (p₀.1 - seeleyNode K r * d_fn p₀, p₀.2)
      let V_low : Set (ℝ × Vec3) := V_sub ∩ {q' : ℝ × Vec3 | q'.1 < -2 * u_cut}
      have hVlow_open : IsOpen V_low :=
        hVsub_open.inter (isOpen_lt continuous_fst continuous_const)
      have hq₀_low : q₀ ∈ V_low :=
        ⟨(hshift_in_Vsub r p₀ hp₀).1, (hzero_tail r hr p₀ hp₀_W).1⟩
      have hfeq0 : ∀ q' ∈ V_low, F_sub q' = 0 := fun q' hq' => hF_zero_low q' hq'.2.le
      have hF_deriv0 : iterTimeDeriv t.a (iterSpatialDeriv3 t.γ F_sub) q₀ = 0 := by
        rw [iterTimeDeriv_congr_open hVlow_open t.a
          (iterSpatialDeriv3_congr_open hVlow_open t.γ hfeq0) q₀ hq₀_low,
          iterSpatialDeriv3_zero t.γ, iterTimeDeriv_zero t.a]
      dsimp only [evalFdbTerm]
      change t.coeff * seeleyNode K r ^ t.q *
        (List.map (fun f => iterTimeDeriv f.1 (iterSpatialDeriv3 f.2 d_fn) p₀) t.d_factors).prod *
        iterTimeDeriv t.a (iterSpatialDeriv3 t.γ F_sub) q₀ = 0
      rw [hF_deriv0, mul_zero]
    have hsum_t : ∀ t ∈ fdbTerms m α,
        Summable fun r : ℕ =>
          seeleyWeight r * evalFdbTerm d_fn F_sub (seeleyNode K r) t p₀ := by
      intro t _
      refine summable_of_ne_finset_zero (s := Finset.range R_max) fun r hr => ?_
      rw [Finset.mem_range, not_lt] at hr
      rw [htail_eval0 r hr t, mul_zero]
    refine ⟨hsum_t, ?_⟩
    have hfeq : ∀ q ∈ W₀,
        f_ext q = ∑ r ∈ Finset.range R_max,
          seeleyWeight r * F_sub (q.1 - seeleyNode K r * d_fn q, q.2) := by
      intro q hq
      dsimp only [f_ext, seeleyExtSum]
      refine tsum_eq_sum fun r hr => ?_
      rw [Finset.mem_range, not_lt] at hr
      change seeleyWeight r * F_sub (q.1 - seeleyNode K r * d_fn q, q.2) = 0
      rw [(hzero_tail r hr q hq).2, mul_zero]
    rw [iterTimeDeriv_congr_open hW₀_open m
      (iterSpatialDeriv3_congr_open hW₀_open α hfeq) p₀ hp₀_W,
      iterTimeDeriv_congr_open hW₀_open m
        (iterSpatialDeriv3_finset_sum_open (Finset.range R_max) hW₀_open α
          (fun r _ => contDiffOn_const.mul ((hterm_cd r).mono hW₀_sub))) p₀ hp₀_W,
      iterTimeDeriv_finset_sum_open (Finset.range R_max) hW₀_open m
        (fun r _ => contDiffOn_iterSpatialDeriv3_top hW₀_open α
          (contDiffOn_const.mul ((hterm_cd r).mono hW₀_sub))) p₀ hp₀_W]
    have hr_each : ∀ r ∈ Finset.range R_max,
        iterTimeDeriv m (iterSpatialDeriv3 α
          (fun q => seeleyWeight r * F_sub (q.1 - seeleyNode K r * d_fn q, q.2))) p₀ =
        seeleyWeight r *
          ((fdbTerms m α).map fun t => evalFdbTerm d_fn F_sub (seeleyNode K r) t p₀).sum := by
      intro r _
      rw [iterTimeDeriv_congr_open hUext_open m
        (iterSpatialDeriv3_const_mul_open hUext_open α (seeleyWeight r) (hterm_cd r)) p₀ hp₀,
        hcm_time hUext_open m (seeleyWeight r)
          (contDiffOn_iterSpatialDeriv3_top hUext_open α (hterm_cd r)) p₀ hp₀,
        iterDeriv_seeleyShift_eq_fdbTerms hUext_open hVsub_open hd_cd hF_cd
          (seeleyNode K r) (fun p hp => (hshift_in_Vsub r p hp).1) m α p₀ hp₀]
    rw [Finset.sum_congr rfl hr_each]
    have hswap : ∀ L : List SeeleyFdbTerm,
        ∑ r ∈ Finset.range R_max,
          seeleyWeight r * (L.map fun t => evalFdbTerm d_fn F_sub (seeleyNode K r) t p₀).sum =
        (L.map fun t =>
          ∑ r ∈ Finset.range R_max,
            seeleyWeight r * evalFdbTerm d_fn F_sub (seeleyNode K r) t p₀).sum := by
      intro L; induction L with
      | nil => simp
      | cons t L ihL =>
          simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, ihL]
    rw [hswap (fdbTerms m α)]
    congr 1
    refine List.map_congr_left fun t _ => ?_
    symm
    refine tsum_eq_sum fun r hr => ?_
    rw [Finset.mem_range, not_lt] at hr
    rw [htail_eval0 r hr t, mul_zero]
  -- Assemble smoothness + per-term 1D Taylor moment cancellation and `O(p.1 - L_glob p.2)` bound.
  refine ⟨hUext_open, hfext_cd, fun m α => ?_⟩
  obtain ⟨⟨rest, hhead_eq, hrest_q⟩, hinv_all⟩ := fdbTerms_invariants m α
  -- Per-term `O(d_fn p)` remainder bound and moment evaluation on `U_ext`.
  let polyTerm (t : SeeleyFdbTerm) (p : ℝ × Vec3) (u' : ℝ) : ℝ :=
    ∑ j ∈ Finset.range (fdbDistWeight t + 1),
      ((u' - L_glob p.2) ^ j / (Nat.factorial j : ℝ)) * J (t.a + j) t.γ (L_glob p.2, p.2)
  let dProdTerm (t : SeeleyFdbTerm) (p : ℝ × Vec3) : ℝ :=
    (t.d_factors.map fun f => iterTimeDeriv f.1 (iterSpatialDeriv3 f.2 d_fn) p).prod
  have hpoly_moment : ∀ (t : SeeleyFdbTerm) (p : ℝ × Vec3),
      (Summable fun r : ℕ =>
        seeleyWeight r *
          (t.coeff * dProdTerm t p *
            (seeleyNode K r ^ t.q * polyTerm t p (p.1 - seeleyNode K r * d_fn p)))) ∧
      (1 ≤ t.q →
        ∑' r : ℕ,
          seeleyWeight r *
            (t.coeff * dProdTerm t p *
              (seeleyNode K r ^ t.q * polyTerm t p (p.1 - seeleyNode K r * d_fn p))) = 0) := by
    intro t p
    let u_st : ℝ := L_glob p.2
    let d_p : ℝ := d_fn p
    let B_sc : ℝ := seeleyScaleB K
    -- First show summability and zero-moment property for each `j` monomial `b_r^q * (u_r - u_st)^j`.
    have hmono_j : ∀ j : ℕ,
        (Summable fun r : ℕ =>
          seeleyWeight r * (seeleyNode K r ^ t.q * (p.1 - seeleyNode K r * d_p - u_st) ^ j)) ∧
        (1 ≤ t.q →
          ∑' r : ℕ,
            seeleyWeight r * (seeleyNode K r ^ t.q * (p.1 - seeleyNode K r * d_p - u_st) ^ j) = 0) := by
      intro j
      have hexp_fn :
          (fun r : ℕ =>
            seeleyWeight r * (seeleyNode K r ^ t.q * (p.1 - seeleyNode K r * d_p - u_st) ^ j)) =
          fun r : ℕ =>
            ∑ k ∈ Finset.range (j + 1),
              ((-d_p) ^ k * (p.1 - u_st) ^ (j - k) * (Nat.choose j k : ℝ)) *
                (seeleyWeight r * (B_sc * (2 : ℝ) ^ r) ^ (t.q + k)) := by
        funext r
        have hsub_eq : p.1 - seeleyNode K r * d_p - u_st =
            (-d_p) * seeleyNode K r + (p.1 - u_st) := by ring
        rw [hsub_eq, add_pow, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [seeleyNode, B_sc]
        rw [mul_pow (-d_p), pow_add]
        ring
      have hsum_k : ∀ k ∈ Finset.range (j + 1),
          Summable fun r : ℕ =>
            ((-d_p) ^ k * (p.1 - u_st) ^ (j - k) * (Nat.choose j k : ℝ)) *
              (seeleyWeight r * (B_sc * (2 : ℝ) ^ r) ^ (t.q + k)) :=
        fun k _ => (summable_seeleyWeight_mul_pow B_sc (t.q + k)).mul_left _
      have hhas : HasSum
          (fun r : ℕ =>
            seeleyWeight r * (seeleyNode K r ^ t.q * (p.1 - seeleyNode K r * d_p - u_st) ^ j))
          (∑ k ∈ Finset.range (j + 1),
            ((-d_p) ^ k * (p.1 - u_st) ^ (j - k) * (Nat.choose j k : ℝ)) *
              (if t.q + k = 0 then 1 else 0)) := by
        rw [hexp_fn]
        refine hasSum_sum fun k hk => ?_
        have hm := (hsum_k k hk).hasSum
        rwa [tsum_mul_left, seeleyWeight_tsum_moment_eq B_sc (t.q + k)] at hm
      refine ⟨hhas.summable, fun hq1 => ?_⟩
      rw [hhas.tsum_eq]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hne : t.q + k ≠ 0 := by omega
      rw [ite_eq_right_iff.mpr fun h => (hne h).elim, mul_zero]
    have hfn_poly :
        (fun r : ℕ =>
          seeleyWeight r *
            (t.coeff * dProdTerm t p *
              (seeleyNode K r ^ t.q * polyTerm t p (p.1 - seeleyNode K r * d_p)))) =
        fun r : ℕ =>
          ∑ j ∈ Finset.range (fdbDistWeight t + 1),
            ((t.coeff * dProdTerm t p * J (t.a + j) t.γ (u_st, p.2)) / (Nat.factorial j : ℝ)) *
              (seeleyWeight r *
                (seeleyNode K r ^ t.q * (p.1 - seeleyNode K r * d_p - u_st) ^ j)) := by
      funext r
      dsimp only [polyTerm, u_st]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hhas_poly : HasSum
        (fun r : ℕ =>
          seeleyWeight r *
            (t.coeff * dProdTerm t p *
              (seeleyNode K r ^ t.q * polyTerm t p (p.1 - seeleyNode K r * d_p))))
        (∑ j ∈ Finset.range (fdbDistWeight t + 1),
          ((t.coeff * dProdTerm t p * J (t.a + j) t.γ (u_st, p.2)) / (Nat.factorial j : ℝ)) *
            (∑' r : ℕ,
              seeleyWeight r *
                (seeleyNode K r ^ t.q * (p.1 - seeleyNode K r * d_p - u_st) ^ j))) := by
      rw [hfn_poly]
      exact hasSum_sum fun j _ => ((hmono_j j).1.mul_left _).hasSum.congr_fun (fun _ => rfl)
        |> fun h => by rwa [tsum_mul_left] at h
    refine ⟨hhas_poly.summable, fun hq1 => ?_⟩
    rw [hhas_poly.tsum_eq]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [(hmono_j j).2 hq1, mul_zero]
  have hhead_poly : ∀ p : ℝ × Vec3,
      ∑' r : ℕ,
        seeleyWeight r *
          ((1 : ℝ) * dProdTerm ⟨1, 0, [], m, α⟩ p *
            (seeleyNode K r ^ (0 : ℕ) *
              polyTerm ⟨1, 0, [], m, α⟩ p (p.1 - seeleyNode K r * d_fn p))) =
      J m α (L_glob p.2, p.2) := by
    intro p
    have hfn :
        (fun r : ℕ =>
          seeleyWeight r *
            ((1 : ℝ) * dProdTerm ⟨1, 0, [], m, α⟩ p *
              (seeleyNode K r ^ (0 : ℕ) *
                polyTerm ⟨1, 0, [], m, α⟩ p (p.1 - seeleyNode K r * d_fn p)))) =
        fun r : ℕ =>
          J m α (L_glob p.2, p.2) *
            (seeleyWeight r * (seeleyScaleB K * (2 : ℝ) ^ r) ^ (0 : ℕ)) := by
      funext r
      simp [dProdTerm, polyTerm, fdbDistWeight]
      ring
    rw [hfn, tsum_mul_left, seeleyWeight_tsum_moment_eq (seeleyScaleB K) 0]
    simp
  -- Uniform `O(p.1 - L_glob p.2)` bound on the Taylor remainder series for each `t ∈ fdbTerms m α`.
  have hterm_rem_bd : ∀ t ∈ fdbTerms m α,
      ∃ C_t : ℝ, 0 ≤ C_t ∧
        ∀ p ∈ U_ext,
          |∑' r : ℕ,
            seeleyWeight r *
              (evalFdbTerm d_fn F_sub (seeleyNode K r) t p -
                t.coeff * dProdTerm t p *
                  (seeleyNode K r ^ t.q * polyTerm t p (p.1 - seeleyNode K r * d_fn p)))| ≤
            C_t * (p.1 - L_glob p.2) := by
    intro t ht
    obtain ⟨_, hpos_t, _⟩ := hinv_all t ht
    let W : ℕ := fdbDistWeight t
    -- 1. Bound `|t.coeff * dProdTerm t p| ≤ C_Pd * ((d_fn p)⁻¹) ^ W` on `U_ext`.
    have hd_prod_bd : ∀ (fs : List (ℕ × List (Fin 3))),
        (∀ f ∈ fs, 1 ≤ f.1 + f.2.length) →
        ∃ C_fs : ℝ, 0 ≤ C_fs ∧
          ∀ p ∈ U_ext,
            |(fs.map fun f => iterTimeDeriv f.1 (iterSpatialDeriv3 f.2 d_fn) p).prod| ≤
              C_fs * ((d_fn p)⁻¹) ^ ((fs.map fun f => f.1 + f.2.length - 1).sum) := by
      intro fs; induction fs with
      | nil =>
          intro _
          refine ⟨1, zero_le_one, fun p _ => by simp⟩
      | cons f fs ih =>
          intro hfs
          obtain ⟨Cf, hCf_nn, hCf⟩ := hd_higher_ext f.1 f.2 (hfs f List.mem_cons_self)
          obtain ⟨Cfs, hCfs_nn, hCfs⟩ :=
            ih fun f' hf' => hfs f' (List.mem_cons_of_mem f hf')
          refine ⟨Cf * Cfs, mul_nonneg hCf_nn hCfs_nn, fun p hp => ?_⟩
          simp only [List.map_cons, List.prod_cons, List.sum_cons, abs_mul, pow_add]
          have hd_pos : 0 < d_fn p := (hd_props_ext p hp.1).1
          calc |iterTimeDeriv f.1 (iterSpatialDeriv3 f.2 d_fn) p| *
                  |(fs.map fun f' => iterTimeDeriv f'.1 (iterSpatialDeriv3 f'.2 d_fn) p).prod|
              ≤ (Cf * ((d_fn p)⁻¹) ^ (f.1 + f.2.length - 1)) *
                  (Cfs * ((d_fn p)⁻¹) ^ ((fs.map fun f' => f'.1 + f'.2.length - 1).sum)) :=
                mul_le_mul (hCf p hp.1) (hCfs p hp) (abs_nonneg _)
                  (mul_nonneg hCf_nn (by positivity))
            _ = (Cf * Cfs) *
                  (((d_fn p)⁻¹) ^ (f.1 + f.2.length - 1) *
                    ((d_fn p)⁻¹) ^ ((fs.map fun f' => f'.1 + f'.2.length - 1).sum)) := by ring
    obtain ⟨C_fs, hCfs_nn, hCfs⟩ := hd_prod_bd t.d_factors hpos_t
    let C_Pd : ℝ := |t.coeff| * C_fs
    have hCPd_nn : 0 ≤ C_Pd := mul_nonneg (abs_nonneg _) hCfs_nn
    have hCPd_bd : ∀ p ∈ U_ext, |t.coeff * dProdTerm t p| ≤ C_Pd * ((d_fn p)⁻¹) ^ W := by
      intro p hp
      rw [abs_mul]
      calc |t.coeff| * |dProdTerm t p|
          ≤ |t.coeff| * (C_fs * ((d_fn p)⁻¹) ^ W) :=
            mul_le_mul_of_nonneg_left (hCfs p hp) (abs_nonneg _)
        _ = C_Pd * ((d_fn p)⁻¹) ^ W := by dsimp only [C_Pd]; ring
    -- 2. Uniform Case 1 / Case 2 bound on `|F_sub^{(t.a, t.γ)}(u_r, p.2) - polyTerm t p u_r|`.
    obtain ⟨_, L_top, _, hLtop_nn, _, hLtop_lip⟩ := hJ_closed_bd (t.a + W) t.γ
    obtain ⟨M_F, hMF_nn, hMF⟩ := hF_deriv_bd t.a t.γ
    obtain ⟨B_j_max, hBj_nn, hBj_all⟩ :=
      exists_uniform_bound_on_finset (Finset.range (W + 1))
        (P := fun j b_val => ∀ q ∈ S_closed, |J (t.a + j) t.γ q| ≤ b_val)
        (fun _ _ _ _ hle hP q hq => le_trans (hP q hq) hle)
        (fun j _ => by
          obtain ⟨Bj, _, hBj_nn', _, hBj', _⟩ := hJ_closed_bd (t.a + j) t.γ
          exact ⟨Bj, hBj_nn', hBj'⟩)
    let C_poly_j : ℝ :=
      ∑ j ∈ Finset.range (W + 1), B_j_max * (2 / u_cut) ^ (W + 1 - j)
    let C_rem : ℝ := L_top + M_F * (2 / u_cut) ^ (W + 1) + C_poly_j
    have hCrem_nn : 0 ≤ C_rem := by
      dsimp only [C_rem, C_poly_j]
      refine add_nonneg (add_nonneg hLtop_nn (by positivity))
        (Finset.sum_nonneg fun _ _ => by positivity)
    have hrem_pt : ∀ (r : ℕ), ∀ p ∈ U_ext,
        |iterTimeDeriv t.a (iterSpatialDeriv3 t.γ F_sub)
            (p.1 - seeleyNode K r * d_fn p, p.2) -
          polyTerm t p (p.1 - seeleyNode K r * d_fn p)| ≤
          C_rem * (seeleyNode K r ^ (W + 1) * (d_fn p) ^ (W + 1)) := by
      intro r p hp
      let u_st : ℝ := L_glob p.2
      let d_p : ℝ := d_fn p
      let b_r : ℝ := seeleyNode K r
      let u_r : ℝ := p.1 - b_r * d_p
      have hd_pos : 0 < d_p := (hd_props_ext p hp.1).1
      have hbr_pos : 0 < b_r := by
        dsimp only [b_r, seeleyNode, seeleyScaleB]; positivity
      obtain ⟨hq_V, hgap_pos, hgap_le⟩ := hshift_in_Vsub r p hp
      have hp2_cl : p.2 ∈ Metric.closedBall (0 : Vec3) r_dom :=
        Metric.ball_subset_closedBall hp.2
      have hu_st_bd : |u_st| ≤ u_cut / 2 := hL_dom p.2 hp2_cl
      have hst_cl : (u_st, p.2) ∈ S_closed :=
        ⟨by linarith [(abs_le.mp hu_st_bd).1, hu_cut], le_rfl, hp2_cl⟩
      by_cases htop : -u_cut < u_r
      · -- Case 1: Near-boundary top zone `-u_cut < u_r < u_st`.
        rw [hF_top_eq t.a t.γ (u_r, p.2) hq_V htop]
        have htay :=
          vertical_taylor_remainder_le (g := fun k τ => J k t.γ (τ, p.2))
            (u₁ := -3 * u_cut) (u_star := u_st) hLtop_nn
            (fun k u' hu₁' hu_st' => hJ_vert_ftc k t.γ p.2 hp2_cl u' u_st hu₁' hu_st' le_rfl)
            W t.a
            (fun τ hτ1 hτ2 => by
              have hτ_cl : (τ, p.2) ∈ S_closed := ⟨hτ1, hτ2, hp2_cl⟩
              have hlip := hLtop_lip (τ, p.2) hτ_cl (u_st, p.2) hst_cl
              simp only [sub_self, norm_zero, add_zero] at hlip
              have habs_τ : |τ - u_st| = u_st - τ := by
                rw [abs_of_nonpos (by linarith [hτ2])]; ring
              rwa [habs_τ] at hlip)
            u_r (by linarith [htop, hu_cut]) (by linarith [hgap_pos])
        have hpow_le : (u_st - u_r) ^ (W + 1) ≤ b_r ^ (W + 1) * d_p ^ (W + 1) := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ hgap_pos.le hgap_le (W + 1)
        have hC_ge : L_top ≤ C_rem := by
          dsimp only [C_rem, C_poly_j]
          have h1 : 0 ≤ M_F * (2 / u_cut) ^ (W + 1) := by positivity
          have h2 : 0 ≤ ∑ j ∈ Finset.range (W + 1), B_j_max * (2 / u_cut) ^ (W + 1 - j) :=
            Finset.sum_nonneg fun _ _ => by positivity
          linarith
        calc |J t.a t.γ (u_r, p.2) - polyTerm t p u_r|
            ≤ L_top * (u_st - u_r) ^ (W + 1) := htay
          _ ≤ L_top * (b_r ^ (W + 1) * d_p ^ (W + 1)) :=
              mul_le_mul_of_nonneg_left hpow_le hLtop_nn
          _ ≤ C_rem * (b_r ^ (W + 1) * d_p ^ (W + 1)) :=
              mul_le_mul_of_nonneg_right hC_ge (by positivity)
      · -- Case 2: Deep interior zone `u_r ≤ -u_cut`, where `u_cut / 2 ≤ u_st - u_r ≤ b_r * d_p`.
        push Not at htop
        have hgap_lb : u_cut / 2 ≤ b_r * d_p := by
          have h1 : -u_cut / 2 ≤ u_st := by linarith [(abs_le.mp hu_st_bd).1]
          linarith [htop, h1, hgap_le]
        have hone_le : 1 ≤ (2 / u_cut) * (b_r * d_p) := by
          have hm := mul_le_mul_of_nonneg_left hgap_lb (by positivity : (0 : ℝ) ≤ 2 / u_cut)
          have hl : (2 / u_cut) * (u_cut / 2) = 1 := by field_simp [hu_cut.ne']
          rwa [hl] at hm
        have hF_part :
            |iterTimeDeriv t.a (iterSpatialDeriv3 t.γ F_sub) (u_r, p.2)| ≤
              (M_F * (2 / u_cut) ^ (W + 1)) * (b_r ^ (W + 1) * d_p ^ (W + 1)) := by
          have hp1 : (1 : ℝ) ≤ ((2 / u_cut) * (b_r * d_p)) ^ (W + 1) :=
            one_le_pow₀ hone_le
          calc |iterTimeDeriv t.a (iterSpatialDeriv3 t.γ F_sub) (u_r, p.2)|
              ≤ M_F * 1 := by rw [mul_one]; exact hMF (u_r, p.2) hq_V
            _ ≤ M_F * ((2 / u_cut) * (b_r * d_p)) ^ (W + 1) :=
                mul_le_mul_of_nonneg_left hp1 hMF_nn
            _ = (M_F * (2 / u_cut) ^ (W + 1)) * (b_r ^ (W + 1) * d_p ^ (W + 1)) := by
                rw [mul_pow, mul_pow]; ring
        have hpoly_part :
            |polyTerm t p u_r| ≤ C_poly_j * (b_r ^ (W + 1) * d_p ^ (W + 1)) := by
          dsimp only [polyTerm, C_poly_j]
          rw [Finset.sum_mul]
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j hj => ?_)
          rw [Finset.mem_range] at hj
          have hfac_ge1 : (1 : ℝ) ≤ (Nat.factorial j : ℝ) :=
            Nat.one_le_cast.mpr (Nat.factorial_pos j)
          have hdiv_le : |u_r - u_st| ^ j / (Nat.factorial j : ℝ) ≤ (b_r * d_p) ^ j := by
            have h1 : |u_r - u_st| ≤ b_r * d_p := by
              rw [abs_of_nonpos (by linarith [hgap_pos]), neg_sub]; exact hgap_le
            calc |u_r - u_st| ^ j / (Nat.factorial j : ℝ)
                ≤ |u_r - u_st| ^ j / 1 :=
                  div_le_div_of_nonneg_left (by positivity) zero_lt_one hfac_ge1
              _ = |u_r - u_st| ^ j := div_one _
              _ ≤ (b_r * d_p) ^ j := pow_le_pow_left₀ (abs_nonneg _) h1 j
          have hpad : (1 : ℝ) ≤ ((2 / u_cut) * (b_r * d_p)) ^ (W + 1 - j) :=
            one_le_pow₀ hone_le
          have hpow_j :
              (|u_r - u_st| ^ j / (Nat.factorial j : ℝ)) ≤
                (2 / u_cut) ^ (W + 1 - j) * (b_r ^ (W + 1) * d_p ^ (W + 1)) := by
            calc |u_r - u_st| ^ j / (Nat.factorial j : ℝ)
                ≤ (b_r * d_p) ^ j * 1 := by rw [mul_one]; exact hdiv_le
              _ ≤ (b_r * d_p) ^ j * ((2 / u_cut) * (b_r * d_p)) ^ (W + 1 - j) :=
                  mul_le_mul_of_nonneg_left hpad (by positivity)
              _ = (2 / u_cut) ^ (W + 1 - j) * (b_r * d_p) ^ (j + (W + 1 - j)) := by
                  rw [mul_pow, pow_add]; ring
              _ = (2 / u_cut) ^ (W + 1 - j) * (b_r ^ (W + 1) * d_p ^ (W + 1)) := by
                  have hexp : j + (W + 1 - j) = W + 1 := by omega
                  rw [hexp, mul_pow]
          have hfac_abs : |(Nat.factorial j : ℝ)| = (Nat.factorial j : ℝ) :=
            abs_of_nonneg (Nat.cast_nonneg _)
          rw [abs_mul, abs_div, abs_pow, hfac_abs]
          calc (|u_r - u_st| ^ j / (Nat.factorial j : ℝ)) * |J (t.a + j) t.γ (u_st, p.2)|
              ≤ ((2 / u_cut) ^ (W + 1 - j) * (b_r ^ (W + 1) * d_p ^ (W + 1))) * B_j_max :=
                mul_le_mul hpow_j (hBj_all j (Finset.mem_range.mpr hj) (u_st, p.2) hst_cl)
                  (abs_nonneg _) (by positivity)
            _ = B_j_max * (2 / u_cut) ^ (W + 1 - j) * (b_r ^ (W + 1) * d_p ^ (W + 1)) := by ring
        calc |iterTimeDeriv t.a (iterSpatialDeriv3 t.γ F_sub) (u_r, p.2) - polyTerm t p u_r|
            ≤ |iterTimeDeriv t.a (iterSpatialDeriv3 t.γ F_sub) (u_r, p.2)| + |polyTerm t p u_r| :=
              abs_sub _ _
          _ ≤ (M_F * (2 / u_cut) ^ (W + 1) + C_poly_j) * (b_r ^ (W + 1) * d_p ^ (W + 1)) := by
              linarith [hF_part, hpoly_part]
          _ ≤ C_rem * (b_r ^ (W + 1) * d_p ^ (W + 1)) :=
              mul_le_mul_of_nonneg_right (by dsimp only [C_rem]; linarith [hLtop_nn])
                (by positivity)
    -- 3. Sum over `r : ℕ` using cancellation `((d_fn p)⁻¹) ^ W * (d_fn p) ^ (W + 1) = d_fn p`.
    let S_wt : ℝ :=
      ∑' r : ℕ, |seeleyWeight r| * |seeleyScaleB K * (2 : ℝ) ^ r| ^ (t.q + W + 1)
    have hSwt_sum : Summable fun r : ℕ =>
        |seeleyWeight r| * |seeleyScaleB K * (2 : ℝ) ^ r| ^ (t.q + W + 1) :=
      summable_abs_seeleyWeight_mul_pow (seeleyScaleB K) (t.q + W + 1)
    have hSwt_nn : 0 ≤ S_wt := tsum_nonneg fun r => by positivity
    let C_t : ℝ := C_Pd * C_rem * S_wt * (K_m + 1)⁻¹
    refine ⟨C_t, by positivity, fun p hp => ?_⟩
    have hd_pos : 0 < d_fn p := (hd_props_ext p hp.1).1
    have hd_up : d_fn p ≤ (K_m + 1)⁻¹ * (p.1 - L_glob p.2) := (hd_props_ext p hp.1).2.2.2
    let term_fn : ℕ → ℝ := fun r =>
      seeleyWeight r *
        (evalFdbTerm d_fn F_sub (seeleyNode K r) t p -
          t.coeff * dProdTerm t p *
            (seeleyNode K r ^ t.q * polyTerm t p (p.1 - seeleyNode K r * d_fn p)))
    let dom_fn : ℕ → ℝ := fun r =>
      (C_Pd * C_rem * d_fn p) *
        (|seeleyWeight r| * |seeleyScaleB K * (2 : ℝ) ^ r| ^ (t.q + W + 1))
    have hdom_sum : Summable dom_fn := hSwt_sum.mul_left (C_Pd * C_rem * d_fn p)
    have hpt_dom : ∀ r : ℕ, ‖term_fn r‖ ≤ dom_fn r := by
      intro r
      rw [Real.norm_eq_abs]
      have hbr_nn : 0 ≤ seeleyNode K r := by
        dsimp only [seeleyNode, seeleyScaleB]; positivity
      have hfac_eq :
          term_fn r =
            seeleyWeight r *
              ((t.coeff * dProdTerm t p) *
                (seeleyNode K r ^ t.q *
                  (iterTimeDeriv t.a (iterSpatialDeriv3 t.γ F_sub)
                      (p.1 - seeleyNode K r * d_fn p, p.2) -
                    polyTerm t p (p.1 - seeleyNode K r * d_fn p)))) := by
        dsimp only [term_fn, evalFdbTerm, dProdTerm]
        ring
      have hd_cancel : ((d_fn p)⁻¹) ^ W * (d_fn p) ^ (W + 1) = d_fn p := by
        rw [pow_succ, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hd_pos.ne', one_pow, one_mul]
      have hb_pow :
          |seeleyNode K r ^ t.q| * seeleyNode K r ^ (W + 1) =
            |seeleyScaleB K * (2 : ℝ) ^ r| ^ (t.q + W + 1) := by
        rw [abs_of_nonneg (pow_nonneg hbr_nn _), ← pow_add, ← Nat.add_assoc]
        dsimp only [seeleyNode] at hbr_nn ⊢
        rw [abs_of_nonneg hbr_nn]
      rw [hfac_eq, abs_mul (seeleyWeight r), abs_mul (t.coeff * dProdTerm t p),
        abs_mul (seeleyNode K r ^ t.q)]
      calc |seeleyWeight r| *
              (|t.coeff * dProdTerm t p| *
                (|seeleyNode K r ^ t.q| *
                  |iterTimeDeriv t.a (iterSpatialDeriv3 t.γ F_sub)
                      (p.1 - seeleyNode K r * d_fn p, p.2) -
                    polyTerm t p (p.1 - seeleyNode K r * d_fn p)|))
          ≤ |seeleyWeight r| *
              ((C_Pd * ((d_fn p)⁻¹) ^ W) *
                (|seeleyNode K r ^ t.q| *
                  (C_rem * (seeleyNode K r ^ (W + 1) * (d_fn p) ^ (W + 1))))) := by
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            refine mul_le_mul (hCPd_bd p hp)
              (mul_le_mul_of_nonneg_left (hrem_pt r p hp) (abs_nonneg _))
              (by positivity) (by positivity)
        _ = (C_Pd * C_rem * (((d_fn p)⁻¹) ^ W * (d_fn p) ^ (W + 1))) *
              (|seeleyWeight r| * (|seeleyNode K r ^ t.q| * seeleyNode K r ^ (W + 1))) := by ring
        _ = dom_fn r := by
            rw [hd_cancel, hb_pow]
    have hterm_norm_sum : Summable (fun r => ‖term_fn r‖) :=
      hdom_sum.of_nonneg_of_le (fun _ => norm_nonneg _) hpt_dom
    calc |∑' r : ℕ, term_fn r|
        = ‖∑' r : ℕ, term_fn r‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' r : ℕ, ‖term_fn r‖ := norm_tsum_le_tsum_norm hterm_norm_sum
      _ ≤ ∑' r : ℕ, dom_fn r := Summable.tsum_le_tsum hpt_dom hterm_norm_sum hdom_sum
      _ = (C_Pd * C_rem * S_wt) * d_fn p := by
          dsimp only [dom_fn]
          rw [tsum_mul_left]
          dsimp only [S_wt]
          ring
      _ ≤ (C_Pd * C_rem * S_wt) * ((K_m + 1)⁻¹ * (p.1 - L_glob p.2)) :=
          mul_le_mul_of_nonneg_left hd_up (by positivity)
      _ = C_t * (p.1 - L_glob p.2) := by dsimp only [C_t]; ring
  -- Combine over all `t ∈ fdbTerms m α = ⟨1, 0, [], m, α⟩ :: rest`.
  obtain ⟨C_max_t, hCmax_t_nn, hCmax_t⟩ :=
    exists_uniform_bound_on_list (fdbTerms m α)
      (P := fun t b_val =>
        ∀ p ∈ U_ext,
          |∑' r : ℕ,
            seeleyWeight r *
              (evalFdbTerm d_fn F_sub (seeleyNode K r) t p -
                t.coeff * dProdTerm t p *
                  (seeleyNode K r ^ t.q * polyTerm t p (p.1 - seeleyNode K r * d_fn p)))| ≤
            b_val * (p.1 - L_glob p.2))
      (fun _ _ _ _ hle hP p hp =>
        le_trans (hP p hp) (mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hp.1.le)))
      hterm_rem_bd
  refine ⟨((fdbTerms m α).length : ℝ) * C_max_t, by positivity, fun p hp _ => ?_⟩
  obtain ⟨hsum_eval, hderiv_sum⟩ := hfext_deriv_eq m α p hp
  have hpoly_list_sum :
      ((fdbTerms m α).map fun t =>
        ∑' r : ℕ,
          seeleyWeight r *
            (t.coeff * dProdTerm t p *
              (seeleyNode K r ^ t.q * polyTerm t p (p.1 - seeleyNode K r * d_fn p)))).sum =
      J m α (L_glob p.2, p.2) := by
    rw [hhead_eq]
    simp only [List.map_cons, List.sum_cons]
    have hrest_zero :
        (rest.map fun t =>
          ∑' r : ℕ,
            seeleyWeight r *
              (t.coeff * dProdTerm t p *
                (seeleyNode K r ^ t.q * polyTerm t p (p.1 - seeleyNode K r * d_fn p)))).sum = 0 := by
      have hmap0 :
          (rest.map fun t =>
            ∑' r : ℕ,
              seeleyWeight r *
                (t.coeff * dProdTerm t p *
                  (seeleyNode K r ^ t.q * polyTerm t p (p.1 - seeleyNode K r * d_fn p)))) =
          rest.map fun _ => (0 : ℝ) :=
        List.map_congr_left fun t ht => (hpoly_moment t p).2 (hrest_q t ht)
      rw [hmap0]
      induction rest with
      | nil => simp
      | cons _ rest' ih => simp
    rw [hrest_zero, add_zero]
    exact hhead_poly p
  have hdiff_list :
      iterTimeDeriv m (iterSpatialDeriv3 α f_ext) p - J m α (L_glob p.2, p.2) =
        ((fdbTerms m α).map fun t =>
          ∑' r : ℕ,
            seeleyWeight r *
              (evalFdbTerm d_fn F_sub (seeleyNode K r) t p -
                t.coeff * dProdTerm t p *
                  (seeleyNode K r ^ t.q * polyTerm t p (p.1 - seeleyNode K r * d_fn p)))).sum := by
    rw [hderiv_sum, ← hpoly_list_sum]
    have hsub_list : ∀ (L : List SeeleyFdbTerm),
        (∀ t ∈ L, t ∈ fdbTerms m α) →
        (L.map fun t =>
          ∑' r : ℕ, seeleyWeight r * evalFdbTerm d_fn F_sub (seeleyNode K r) t p).sum -
        (L.map fun t =>
          ∑' r : ℕ,
            seeleyWeight r *
              (t.coeff * dProdTerm t p *
                (seeleyNode K r ^ t.q * polyTerm t p (p.1 - seeleyNode K r * d_fn p)))).sum =
        (L.map fun t =>
          ∑' r : ℕ,
            seeleyWeight r *
              (evalFdbTerm d_fn F_sub (seeleyNode K r) t p -
                t.coeff * dProdTerm t p *
                  (seeleyNode K r ^ t.q * polyTerm t p (p.1 - seeleyNode K r * d_fn p)))).sum := by
      intro L; induction L with
      | nil => intro _; simp
      | cons t L ihL =>
          intro hsub_mem
          have ht_in : t ∈ fdbTerms m α := hsub_mem t List.mem_cons_self
          simp only [List.map_cons, List.sum_cons]
          have h1 := (hsum_eval t ht_in).tsum_sub (hpoly_moment t p).1
          simp only [← mul_sub] at h1
          have hih := ihL fun t' ht' => hsub_mem t' (List.mem_cons_of_mem t ht')
          linarith [h1, hih]
    exact hsub_list (fdbTerms m α) fun _ h => h
  rw [hdiff_list]
  have hgap_nn : 0 ≤ C_max_t * (p.1 - L_glob p.2) :=
    mul_nonneg hCmax_t_nn (sub_nonneg.mpr hp.1.le)
  calc |((fdbTerms m α).map fun t =>
          ∑' r : ℕ,
            seeleyWeight r *
              (evalFdbTerm d_fn F_sub (seeleyNode K r) t p -
                t.coeff * dProdTerm t p *
                  (seeleyNode K r ^ t.q * polyTerm t p (p.1 - seeleyNode K r * d_fn p)))).sum|
      ≤ ((fdbTerms m α).length : ℝ) * (C_max_t * (p.1 - L_glob p.2)) :=
        abs_list_map_sum_le (fdbTerms m α) _ hgap_nn fun t ht => hCmax_t t ht p hp
    _ = (((fdbTerms m α).length : ℝ) * C_max_t) * (p.1 - L_glob p.2) := by ring

/-! ### 5A.3b. Two-Sided `C^∞` Gluing Across `u = L_trans x`, Box Cutoff, and Periodic Background `g_bar` -/

/-- Two-sided Seeley extension of a subgraph function `J0` across the Lipschitz graph `u = L_glob x`. -/
def seeleyFullExt (L_glob : Vec3 → ℝ) (K u_cut : ℝ)
    (J0 : ℝ × Vec3 → ℝ) (p : ℝ × Vec3) : ℝ :=
  if p.1 ≤ L_glob p.2 then J0 p else seeleyExtSum L_glob K u_cut J0 p

set_option maxHeartbeats 600000 in
/-- **All-Order `C^∞` Seeley Extension Across a Lipschitz Graph (`exists_smooth_seeley_extension_of_jet_family`)**:
Given a continuous jet family `J m α` on the closed subgraph `S_closed` satisfying `C^∞` interior
agreement on `S_open`, global Lipschitz bounds on `S_closed`, and vertical + horizontal Fundamental
Theorem of Calculus identities up to the graph `u = L_glob x`, the two-sided Seeley extension
`F_full := seeleyFullExt L_glob K u_cut (J 0 [])` is `ContDiffOn ℝ ⊤` on the open cylinder
`U_cyl = {p | -u_cut < p.1 ∧ p.2 ∈ ball 0 r_dom}` and satisfies
`iterTimeDeriv m (iterSpatialDeriv3 α F_full) p = J m α p` for every `p ∈ U_cyl` with
`p.1 ≤ L_glob p.2` (including at every boundary point `(L_glob x, x)`). -/
theorem exists_smooth_seeley_extension_of_jet_family
    {L_glob : Vec3 → ℝ} {B_L K u_cut r_dom : ℝ}
    (hB_nn : 0 ≤ B_L) (hK_pos : 0 < K) (hu_cut : 0 < u_cut) (hr_dom : 0 < r_dom)
    (hL_bd : ∀ x : Vec3, |L_glob x| ≤ B_L)
    (hL_lip : ∀ x₁ x₂ : Vec3, |L_glob x₁ - L_glob x₂| ≤ K * ‖x₁ - x₂‖)
    (hL_dom : ∀ x ∈ Metric.closedBall (0 : Vec3) r_dom, |L_glob x| ≤ u_cut / 2)
    {J : ℕ → List (Fin 3) → (ℝ × Vec3 → ℝ)}
    (hJ_open_cd : ContDiffOn ℝ (⊤ : ℕ∞) (J 0 [])
      {p : ℝ × Vec3 | -3 * u_cut < p.1 ∧ p.1 < L_glob p.2 ∧ p.2 ∈ Metric.ball (0 : Vec3) r_dom})
    (hJ_open_eq : ∀ (m : ℕ) (α : List (Fin 3)),
      ∀ p ∈ {p : ℝ × Vec3 | -3 * u_cut < p.1 ∧ p.1 < L_glob p.2 ∧ p.2 ∈ Metric.ball (0 : Vec3) r_dom},
        iterTimeDeriv m (iterSpatialDeriv3 α (J 0 [])) p = J m α p)
    (hJ_closed_bd : ∀ (m : ℕ) (α : List (Fin 3)),
      ∃ B_J L_J : ℝ, 0 ≤ B_J ∧ 0 ≤ L_J ∧
        (∀ p ∈ {p : ℝ × Vec3 | -3 * u_cut ≤ p.1 ∧ p.1 ≤ L_glob p.2 ∧
          p.2 ∈ Metric.closedBall (0 : Vec3) r_dom}, |J m α p| ≤ B_J) ∧
        (∀ p₁ ∈ {p : ℝ × Vec3 | -3 * u_cut ≤ p.1 ∧ p.1 ≤ L_glob p.2 ∧
            p.2 ∈ Metric.closedBall (0 : Vec3) r_dom},
         ∀ p₂ ∈ {p : ℝ × Vec3 | -3 * u_cut ≤ p.1 ∧ p.1 ≤ L_glob p.2 ∧
            p.2 ∈ Metric.closedBall (0 : Vec3) r_dom},
          |J m α p₁ - J m α p₂| ≤ L_J * (|p₁.1 - p₂.1| + ‖p₁.2 - p₂.2‖)))
    (hJ_vert_ftc : ∀ (m : ℕ) (α : List (Fin 3)) (x : Vec3),
      x ∈ Metric.closedBall (0 : Vec3) r_dom →
      ∀ u₁ u₂ : ℝ, -3 * u_cut ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ L_glob x →
        IntervalIntegrable (fun τ => J (m + 1) α (τ, x)) volume u₁ u₂ ∧
        J m α (u₂, x) - J m α (u₁, x) = ∫ τ in u₁..u₂, J (m + 1) α (τ, x))
    (hJ_horiz_ftc : ∀ (m : ℕ) (α : List (Fin 3)) (u : ℝ) (x₁ x₂ : Vec3),
      -3 * u_cut ≤ u →
      x₁ ∈ Metric.closedBall (0 : Vec3) r_dom →
      x₂ ∈ Metric.closedBall (0 : Vec3) r_dom →
      (∀ θ ∈ Icc (0 : ℝ) 1, u ≤ L_glob ((1 - θ) • x₁ + θ • x₂)) →
        J m α (u, x₂) - J m α (u, x₁) =
          ∫ θ in (0 : ℝ)..1,
            ∑ k : Fin 3, (x₂ k - x₁ k) * J m (α ++ [k]) (u, (1 - θ) • x₁ + θ • x₂)) :
    let U_cyl : Set (ℝ × Vec3) :=
      {p : ℝ × Vec3 | -u_cut < p.1 ∧ p.2 ∈ Metric.ball (0 : Vec3) r_dom}
    let F_full := seeleyFullExt L_glob K u_cut (J 0 [])
    IsOpen U_cyl ∧
    ContDiffOn ℝ (⊤ : ℕ∞) F_full U_cyl ∧
    (∀ p : ℝ × Vec3, p.1 ≤ L_glob p.2 → F_full p = J 0 [] p) ∧
    (∀ (m : ℕ) (α : List (Fin 3)), ∀ p ∈ U_cyl, p.1 ≤ L_glob p.2 →
      iterTimeDeriv m (iterSpatialDeriv3 α F_full) p = J m α p) := by
  intro U_cyl F_full
  have hUcyl_open : IsOpen U_cyl :=
    (isOpen_lt continuous_const continuous_fst).inter
      (Metric.isOpen_ball.preimage continuous_snd)
  obtain ⟨hUext_open, hfext_cd, hfext_approx⟩ :=
    seeleyExtSum_smooth_and_jet_approx hB_nn hK_pos hu_cut hr_dom hL_bd hL_lip hL_dom
      hJ_open_cd hJ_open_eq hJ_closed_bd hJ_vert_ftc
  let U_ext : Set (ℝ × Vec3) :=
    {p : ℝ × Vec3 | L_glob p.2 < p.1 ∧ p.2 ∈ Metric.ball (0 : Vec3) r_dom}
  let S_open : Set (ℝ × Vec3) :=
    {p : ℝ × Vec3 | -3 * u_cut < p.1 ∧ p.1 < L_glob p.2 ∧ p.2 ∈ Metric.ball (0 : Vec3) r_dom}
  let S_closed : Set (ℝ × Vec3) :=
    {p : ℝ × Vec3 | -3 * u_cut ≤ p.1 ∧ p.1 ≤ L_glob p.2 ∧ p.2 ∈ Metric.closedBall (0 : Vec3) r_dom}
  let f_ext := seeleyExtSum L_glob K u_cut (J 0 [])
  have hL_cont : Continuous L_glob := by
    rw [continuous_iff_continuousAt]; intro x₀
    rw [Metric.continuousAt_iff]; intro ε hε
    refine ⟨ε / K, div_pos hε hK_pos, fun x hx => ?_⟩
    rw [Real.dist_eq]; rw [dist_eq_norm] at hx
    calc |L_glob x - L_glob x₀| ≤ K * ‖x - x₀‖ := hL_lip x x₀
      _ < K * (ε / K) := mul_lt_mul_of_pos_left hx hK_pos
      _ = ε := mul_div_cancel₀ ε hK_pos.ne'
  have hSopen_open : IsOpen S_open :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst (hL_cont.comp continuous_snd)).inter
        (Metric.isOpen_ball.preimage continuous_snd))
  -- Two-sided extended jet family `J_ext m α`.
  let J_ext : ℕ → List (Fin 3) → (ℝ × Vec3 → ℝ) := fun m α p =>
    if p.1 ≤ L_glob p.2 then J m α p else iterTimeDeriv m (iterSpatialDeriv3 α f_ext) p
  have hJext_zero : J_ext 0 [] = F_full := by
    funext p
    dsimp only [J_ext, F_full, seeleyFullExt, iterTimeDeriv, iterSpatialDeriv3, f_ext]
  -- 1. Continuity of `J_ext m α` at every point of `U_cyl`.
  have hJext_cont_at : ∀ (m : ℕ) (α : List (Fin 3)),
      ∀ p₀ ∈ U_cyl, ContinuousAt (J_ext m α) p₀ := by
    intro m α p₀ hp₀
    rcases lt_trichotomy p₀.1 (L_glob p₀.2) with hlt | heq_g | hgt
    · have hp₀_S : p₀ ∈ S_open := ⟨by linarith [hp₀.1, hu_cut], hlt, hp₀.2⟩
      have hcd_S : ContDiffOn ℝ (⊤ : ℕ∞) (iterTimeDeriv m (iterSpatialDeriv3 α (J 0 []))) S_open :=
        contDiffOn_iterTimeDeriv_top hSopen_open m
          (contDiffOn_iterSpatialDeriv3_top hSopen_open α hJ_open_cd)
      have hev : J_ext m α =ᶠ[nhds p₀] iterTimeDeriv m (iterSpatialDeriv3 α (J 0 [])) := by
        filter_upwards [hSopen_open.mem_nhds hp₀_S] with p hp
        dsimp only [J_ext]
        rw [ite_eq_left_iff.mpr fun h => (h hp.2.1.le).elim, hJ_open_eq m α p hp]
      exact ((hcd_S.contDiffAt (hSopen_open.mem_nhds hp₀_S)).continuousAt).congr_of_eventuallyEq
        hev
    · -- Graph point `p₀.1 = L_glob p₀.2`.
      obtain ⟨_, L_J, _, hLJ_nn, _, hJ_lip⟩ := hJ_closed_bd m α
      obtain ⟨C_app, hCapp_nn, hCapp⟩ := hfext_approx m α
      have hx₀_norm : ‖p₀.2‖ < r_dom := by simpa [Metric.mem_ball, dist_zero_right] using hp₀.2
      let r_nb : ℝ := (r_dom - ‖p₀.2‖) / 2
      have hrnb_pos : 0 < r_nb := by dsimp only [r_nb]; linarith
      let δ_nb : ℝ := min r_nb (u_cut / (4 * (K + 1)))
      have hδnb_pos : 0 < δ_nb := lt_min hrnb_pos (div_pos hu_cut (by positivity))
      let C_lip : ℝ := (C_app + L_J + 1) * (K + 2)
      have hClip_pos : 0 < C_lip := by dsimp only [C_lip]; positivity
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨min δ_nb (ε / C_lip), lt_min hδnb_pos (div_pos hε hClip_pos), fun p hp_dist => ?_⟩
      have hlt_δ : dist p p₀ < δ_nb := lt_of_lt_of_le hp_dist (min_le_left _ _)
      have hlt_ε : dist p p₀ < ε / C_lip := lt_of_lt_of_le hp_dist (min_le_right _ _)
      have hd1 : |p.1 - p₀.1| ≤ dist p p₀ := by
        rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _
      have hd2 : ‖p.2 - p₀.2‖ ≤ dist p p₀ := by
        rw [Prod.dist_eq, ← dist_eq_norm]; exact le_max_right _ _
      have hp2_ball : p.2 ∈ Metric.ball (0 : Vec3) r_dom := by
        rw [Metric.mem_ball, dist_zero_right]
        have h1 : ‖p.2‖ ≤ ‖p₀.2‖ + ‖p.2 - p₀.2‖ := norm_le_insert' p.2 p₀.2
        have h2 : ‖p.2 - p₀.2‖ < r_nb :=
          lt_of_le_of_lt hd2 (lt_of_lt_of_le hlt_δ (min_le_left _ _))
        dsimp only [r_nb] at h2; linarith
      have hp2_cl : p.2 ∈ Metric.closedBall (0 : Vec3) r_dom :=
        Metric.ball_subset_closedBall hp2_ball
      have hp₀2_cl : p₀.2 ∈ Metric.closedBall (0 : Vec3) r_dom :=
        Metric.ball_subset_closedBall hp₀.2
      have hp₀_cl : p₀ ∈ S_closed := by
        have hLd := (abs_le.mp (hL_dom p₀.2 hp₀2_cl)).1
        exact ⟨by linarith [heq_g, hLd, hu_cut], heq_g.le, hp₀2_cl⟩
      have hp₀_val : J_ext m α p₀ = J m α p₀ := by
        dsimp only [J_ext]
        exact ite_eq_left_iff.mpr fun h => (h heq_g.le).elim
      have hδ_le_cut : dist p p₀ < u_cut / (4 * (K + 1)) :=
        lt_of_lt_of_le hlt_δ (min_le_right _ _)
      have hK1_dist : (K + 1) * dist p p₀ < u_cut / 4 := by
        have hm := mul_lt_mul_of_pos_left hδ_le_cut (by positivity : (0 : ℝ) < K + 1)
        have hr : (K + 1) * (u_cut / (4 * (K + 1))) = u_cut / 4 := by
          have hne : K + 1 ≠ 0 := by positivity
          field_simp [hne]
        rwa [hr] at hm
      rw [Real.dist_eq, hp₀_val]
      have hbd_dist : |J_ext m α p - J m α p₀| ≤ C_lip * dist p p₀ := by
        by_cases hle_g : p.1 ≤ L_glob p.2
        · have hp_u_lo : -3 * u_cut ≤ p.1 := by
            have hLd := (abs_le.mp (hL_dom p₀.2 hp₀2_cl)).1
            have hu_diff : |p.1 - p₀.1| < u_cut / 4 :=
              lt_of_le_of_lt hd1 (by nlinarith [hK1_dist, hK_pos, dist_nonneg (x := p) (y := p₀)])
            linarith [(abs_lt.mp hu_diff).1, heq_g, hLd, hu_cut]
          have hp_cl : p ∈ S_closed := ⟨hp_u_lo, hle_g, hp2_cl⟩
          dsimp only [J_ext]
          rw [ite_eq_left_iff.mpr fun h => (h hle_g).elim]
          calc |J m α p - J m α p₀|
              ≤ L_J * (|p.1 - p₀.1| + ‖p.2 - p₀.2‖) := hJ_lip p hp_cl p₀ hp₀_cl
            _ ≤ L_J * (2 * dist p p₀) :=
                mul_le_mul_of_nonneg_left (by linarith [hd1, hd2]) hLJ_nn
            _ ≤ C_lip * dist p p₀ := by
                calc L_J * (2 * dist p p₀) = (2 * L_J) * dist p p₀ := by ring
                  _ ≤ C_lip * dist p p₀ :=
                      mul_le_mul_of_nonneg_right
                        (by dsimp only [C_lip]; nlinarith [hCapp_nn, hLJ_nn, hK_pos]) dist_nonneg
        · push Not at hle_g
          have hp_ext : p ∈ U_ext := ⟨hle_g, hp2_ball⟩
          have hL_diff : |L_glob p.2 - p₀.1| ≤ K * dist p p₀ := by
            rw [heq_g]
            exact le_trans (hL_lip p.2 p₀.2) (mul_le_mul_of_nonneg_left hd2 hK_pos.le)
          have hgap_le_d : p.1 - L_glob p.2 ≤ (K + 1) * dist p p₀ := by
            have h1 : p.1 - L_glob p.2 ≤ |p.1 - p₀.1| + |L_glob p.2 - p₀.1| := by
              have hrw : p.1 - L_glob p.2 = (p.1 - p₀.1) - (L_glob p.2 - p₀.1) := by ring
              rw [hrw]; exact abs_sub _ _ |> le_trans (le_abs_self _)
            nlinarith [h1, hd1, hL_diff]
          have hp_foot_cl : (L_glob p.2, p.2) ∈ S_closed := by
            have hLd := (abs_le.mp (hL_dom p.2 hp2_cl)).1
            exact ⟨by linarith [hLd, hu_cut], le_rfl, hp2_cl⟩
          dsimp only [J_ext]
          rw [ite_eq_right_iff.mpr fun h => (not_le_of_gt hle_g h).elim]
          have h1 := hCapp p hp_ext (le_trans hgap_le_d hK1_dist.le)
          have h2 := hJ_lip (L_glob p.2, p.2) hp_foot_cl p₀ hp₀_cl
          have htri : |iterTimeDeriv m (iterSpatialDeriv3 α f_ext) p - J m α p₀| ≤
              |iterTimeDeriv m (iterSpatialDeriv3 α f_ext) p - J m α (L_glob p.2, p.2)| +
                |J m α (L_glob p.2, p.2) - J m α p₀| := by
            calc |iterTimeDeriv m (iterSpatialDeriv3 α f_ext) p - J m α p₀|
                = |(iterTimeDeriv m (iterSpatialDeriv3 α f_ext) p - J m α (L_glob p.2, p.2)) +
                    (J m α (L_glob p.2, p.2) - J m α p₀)| := by ring_nf
              _ ≤ _ := abs_add_le _ _
          calc |iterTimeDeriv m (iterSpatialDeriv3 α f_ext) p - J m α p₀|
              ≤ C_app * (p.1 - L_glob p.2) +
                  L_J * (|L_glob p.2 - p₀.1| + ‖p.2 - p₀.2‖) := by linarith [htri, h1, h2]
            _ ≤ C_app * ((K + 1) * dist p p₀) + L_J * ((K + 1) * dist p p₀) := by
                have ha : C_app * (p.1 - L_glob p.2) ≤ C_app * ((K + 1) * dist p p₀) :=
                  mul_le_mul_of_nonneg_left hgap_le_d hCapp_nn
                have hb : L_J * (|L_glob p.2 - p₀.1| + ‖p.2 - p₀.2‖) ≤
                    L_J * ((K + 1) * dist p p₀) :=
                  mul_le_mul_of_nonneg_left (by linarith [hL_diff, hd2]) hLJ_nn
                linarith
            _ ≤ C_lip * dist p p₀ := by
                calc C_app * ((K + 1) * dist p p₀) + L_J * ((K + 1) * dist p p₀)
                    = ((C_app + L_J) * (K + 1)) * dist p p₀ := by ring
                  _ ≤ C_lip * dist p p₀ :=
                      mul_le_mul_of_nonneg_right
                        (by dsimp only [C_lip]; nlinarith [hCapp_nn, hLJ_nn, hK_pos]) dist_nonneg
      have hlt_mul : C_lip * dist p p₀ < ε := by
        have hm := mul_lt_mul_of_pos_left hlt_ε hClip_pos
        rwa [mul_div_cancel₀ ε hClip_pos.ne'] at hm
      exact lt_of_le_of_lt hbd_dist hlt_mul
    · -- Exterior point `L_glob p₀.2 < p₀.1`.
      have hp₀_ext : p₀ ∈ U_ext := ⟨hgt, hp₀.2⟩
      have hcd_ext : ContDiffOn ℝ (⊤ : ℕ∞) (iterTimeDeriv m (iterSpatialDeriv3 α f_ext)) U_ext :=
        contDiffOn_iterTimeDeriv_top hUext_open m
          (contDiffOn_iterSpatialDeriv3_top hUext_open α hfext_cd)
      have hev : J_ext m α =ᶠ[nhds p₀] iterTimeDeriv m (iterSpatialDeriv3 α f_ext) := by
        filter_upwards [hUext_open.mem_nhds hp₀_ext] with p hp
        dsimp only [J_ext]
        exact ite_eq_right_iff.mpr fun h => (not_le_of_gt hp.1 h).elim
      exact ((hcd_ext.contDiffAt (hUext_open.mem_nhds hp₀_ext)).continuousAt).congr_of_eventuallyEq
        hev
  have hJext_cont : ∀ (m : ℕ) (α : List (Fin 3)), ContinuousOn (J_ext m α) U_cyl :=
    fun m α p hp => (hJext_cont_at m α p hp).continuousWithinAt
  -- 2. Vertical 1D Fundamental Theorem of Calculus across `u = L_glob x` on `U_cyl`.
  have hJext_vert_line_cont : ∀ (m : ℕ) (α : List (Fin 3)) (x : Vec3),
      x ∈ Metric.ball (0 : Vec3) r_dom →
      ∀ a b : ℝ, -u_cut < a → -u_cut < b →
        ContinuousOn (fun τ : ℝ => J_ext m α (τ, x)) (Set.uIcc a b) := by
    intro m α x hx a b ha hb
    refine (hJext_cont m α).comp (continuousOn_id.prodMk continuousOn_const) fun τ hτ => ?_
    refine ⟨?_, hx⟩
    have hlo : min a b ≤ τ := by
      rcases Set.mem_uIcc.mp hτ with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact le_trans (min_le_left a b) h1
      · exact le_trans (min_le_right a b) h1
    exact lt_of_lt_of_le (lt_min ha hb) hlo
  have hJext_vert_ftc : ∀ (m : ℕ) (α : List (Fin 3)) (x : Vec3),
      x ∈ Metric.ball (0 : Vec3) r_dom →
      ∀ u₁ u₂ : ℝ, -u_cut < u₁ → -u_cut < u₂ →
        J_ext m α (u₂, x) - J_ext m α (u₁, x) =
          ∫ τ in u₁..u₂, J_ext (m + 1) α (τ, x) := by
    have hvert_le : ∀ (m : ℕ) (α : List (Fin 3)) (x : Vec3),
        x ∈ Metric.ball (0 : Vec3) r_dom →
        ∀ u₁ u₂ : ℝ, -u_cut < u₁ → u₁ ≤ u₂ →
          J_ext m α (u₂, x) - J_ext m α (u₁, x) =
            ∫ τ in u₁..u₂, J_ext (m + 1) α (τ, x) := by
      intro m α x hx u₁ u₂ hu₁ hu12
      have hx_cl : x ∈ Metric.closedBall (0 : Vec3) r_dom := Metric.ball_subset_closedBall hx
      have hsub_case : ∀ a b : ℝ, -u_cut < a → a ≤ b → b ≤ L_glob x →
          J_ext m α (b, x) - J_ext m α (a, x) =
            ∫ τ in a..b, J_ext (m + 1) α (τ, x) := by
        intro a b ha hab hbL
        have ha_val : J_ext m α (a, x) = J m α (a, x) :=
          ite_eq_left_iff.mpr fun h => (h (le_trans hab hbL)).elim
        have hb_val : J_ext m α (b, x) = J m α (b, x) :=
          ite_eq_left_iff.mpr fun h => (h hbL).elim
        rw [ha_val, hb_val,
          (hJ_vert_ftc m α x hx_cl a b (by linarith [ha, hu_cut]) hab hbL).2]
        refine intervalIntegral.integral_congr fun τ hτ => ?_
        rw [Set.uIcc_of_le hab] at hτ
        symm
        exact ite_eq_left_iff.mpr fun h => (h (le_trans hτ.2 hbL)).elim
      have hext_case : ∀ a b : ℝ, -u_cut < a → a ≤ b → L_glob x ≤ a →
          J_ext m α (b, x) - J_ext m α (a, x) =
            ∫ τ in a..b, J_ext (m + 1) α (τ, x) := by
        intro a b ha hab hLa
        have hb_gt : -u_cut < b := lt_of_lt_of_le ha hab
        have hcont_m : ContinuousOn (fun τ : ℝ => J_ext m α (τ, x)) (Icc a b) := by
          simpa only [Set.uIcc_of_le hab] using hJext_vert_line_cont m α x hx a b ha hb_gt
        have hint_m1 : IntervalIntegrable (fun τ : ℝ => J_ext (m + 1) α (τ, x)) volume a b :=
          (hJext_vert_line_cont (m + 1) α x hx a b ha hb_gt).intervalIntegrable
        have hcd_m : ContDiffOn ℝ (⊤ : ℕ∞)
            (iterTimeDeriv m (iterSpatialDeriv3 α f_ext)) U_ext :=
          contDiffOn_iterTimeDeriv_top hUext_open m
            (contDiffOn_iterSpatialDeriv3_top hUext_open α hfext_cd)
        have hderiv_oo : ∀ τ ∈ Ioo a b,
            HasDerivAt (fun r : ℝ => J_ext m α (r, x)) (J_ext (m + 1) α (τ, x)) τ := by
          intro τ hτ
          have hτ_gt : L_glob x < τ := lt_of_le_of_lt hLa hτ.1
          have hhd := (contDiffOn_pderivS_top hUext_open hcd_m).1 (τ, x) ⟨hτ_gt, hx⟩
          have hval : J_ext (m + 1) α (τ, x) =
              pderivS (iterTimeDeriv m (iterSpatialDeriv3 α f_ext)) (τ, x) := by
            dsimp only [J_ext]
            rw [ite_eq_right_iff.mpr fun h => (not_le_of_gt hτ_gt h).elim,
              iterTimeDeriv_succ_right m]
          rw [hval]
          refine hhd.congr_of_eventuallyEq ?_
          filter_upwards [isOpen_Ioi.mem_nhds hτ_gt] with r hr
          dsimp only [J_ext]
          exact ite_eq_right_iff.mpr fun h => (not_le_of_gt hr h).elim
        exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont_m
          hderiv_oo hint_m1).symm
      by_cases h1 : u₂ ≤ L_glob x
      · exact hsub_case u₁ u₂ hu₁ hu12 h1
      · push Not at h1
        by_cases h2 : L_glob x ≤ u₁
        · exact hext_case u₁ u₂ hu₁ hu12 h2
        · push Not at h2
          let u_st : ℝ := L_glob x
          have hu_st_gt : -u_cut < u_st := lt_trans hu₁ h2
          have hu₂_gt : -u_cut < u₂ := lt_trans hu_st_gt h1
          have hpart1 := hsub_case u₁ u_st hu₁ h2.le le_rfl
          have hpart2 := hext_case u_st u₂ hu_st_gt h1.le le_rfl
          have hint1 : IntervalIntegrable (fun τ : ℝ => J_ext (m + 1) α (τ, x)) volume u₁ u_st :=
            (hJext_vert_line_cont (m + 1) α x hx u₁ u_st hu₁ hu_st_gt).intervalIntegrable
          have hint2 : IntervalIntegrable (fun τ : ℝ => J_ext (m + 1) α (τ, x)) volume u_st u₂ :=
            (hJext_vert_line_cont (m + 1) α x hx u_st u₂ hu_st_gt hu₂_gt).intervalIntegrable
          rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
          linarith [hpart1, hpart2]
    intro m α x hx u₁ u₂ hu₁ hu₂
    rcases le_total u₁ u₂ with h12 | h21
    · exact hvert_le m α x hx u₁ u₂ hu₁ h12
    · rw [intervalIntegral.integral_symm, ← hvert_le m α x hx u₂ u₁ hu₂ h21]; ring
  have hvert_err : ∀ (m : ℕ) (α : List (Fin 3)) (x : Vec3),
      x ∈ Metric.ball (0 : Vec3) r_dom →
      ∀ (u₁ u₂ c ε : ℝ), -u_cut < u₁ → -u_cut < u₂ →
        (∀ τ ∈ Set.uIcc u₁ u₂, |J_ext (m + 1) α (τ, x) - c| ≤ ε) →
        |(J_ext m α (u₂, x) - J_ext m α (u₁, x)) - (u₂ - u₁) * c| ≤ ε * |u₂ - u₁| := by
    intro m α x hx u₁ u₂ c ε hu₁ hu₂ hbd
    have hint : IntervalIntegrable (fun τ : ℝ => J_ext (m + 1) α (τ, x)) volume u₁ u₂ :=
      (hJext_vert_line_cont (m + 1) α x hx u₁ u₂ hu₁ hu₂).intervalIntegrable
    have hconst_int : ∫ _τ in u₁..u₂, c = (u₂ - u₁) * c := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    have hdiff_int : (J_ext m α (u₂, x) - J_ext m α (u₁, x)) - (u₂ - u₁) * c =
        ∫ τ in u₁..u₂, (J_ext (m + 1) α (τ, x) - c) := by
      rw [hJext_vert_ftc m α x hx u₁ u₂ hu₁ hu₂, ← hconst_int,
        ← intervalIntegral.integral_sub hint intervalIntegrable_const]
    rw [hdiff_int, ← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ => by
      rw [Real.norm_eq_abs]
      exact hbd τ (Set.uIoc_subset_uIcc hτ)
  -- 3. Joint Fréchet differentiability `HasFDerivAt` of `J_ext m α` at every `p₀ ∈ U_cyl`.
  let jetFDerivCLM (m : ℕ) (α : List (Fin 3)) (p : ℝ × Vec3) : (ℝ × Vec3) →L[ℝ] ℝ :=
    J_ext (m + 1) α p • ContinuousLinearMap.fst ℝ ℝ Vec3 +
      ∑ k : Fin 3,
        J_ext m (α ++ [k]) p •
          ((EuclideanSpace.proj k).comp (ContinuousLinearMap.snd ℝ ℝ Vec3))
  have hjetCLM_apply : ∀ (m : ℕ) (α : List (Fin 3)) (p : ℝ × Vec3) (v : ℝ × Vec3),
      jetFDerivCLM m α p v =
        v.1 * J_ext (m + 1) α p + ∑ k : Fin 3, v.2 k * J_ext m (α ++ [k]) p := by
    intro m α p v
    dsimp only [jetFDerivCLM]
    simp only [_root_.add_apply, _root_.smul_apply, _root_.sum_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    change J_ext (m + 1) α p * v.1 + ∑ k : Fin 3, J_ext m (α ++ [k]) p * v.2 k =
      v.1 * J_ext (m + 1) α p + ∑ k : Fin 3, v.2 k * J_ext m (α ++ [k]) p
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun k _ => by ring
  have hJext_fderiv : ∀ (m : ℕ) (α : List (Fin 3)),
      ∀ p₀ ∈ U_cyl, HasFDerivAt (J_ext m α) (jetFDerivCLM m α p₀) p₀ := by
    intro m α p₀ hp₀
    by_cases hgt : L_glob p₀.2 < p₀.1
    · -- Exterior open region `U_ext`: direct `C^∞` partial derivative identification.
      have hp₀_ext : p₀ ∈ U_ext := ⟨hgt, hp₀.2⟩
      let g := iterTimeDeriv m (iterSpatialDeriv3 α f_ext)
      have hg_cd : ContDiffOn ℝ (⊤ : ℕ∞) g U_ext :=
        contDiffOn_iterTimeDeriv_top hUext_open m
          (contDiffOn_iterSpatialDeriv3_top hUext_open α hfext_cd)
      have hg_diff : DifferentiableAt ℝ g p₀ :=
        (hg_cd.contDiffAt (hUext_open.mem_nhds hp₀_ext)).differentiableAt (by simp)
      have hev : J_ext m α =ᶠ[nhds p₀] g := by
        filter_upwards [hUext_open.mem_nhds hp₀_ext] with p hp
        dsimp only [J_ext]
        exact ite_eq_right_iff.mpr fun h => (not_le_of_gt hp.1 h).elim
      have hfd_eq : fderiv ℝ g p₀ = jetFDerivCLM m α p₀ := by
        refine ContinuousLinearMap.ext fun ⟨δu, δx⟩ => ?_
        rw [hjetCLM_apply]
        have hdecomp : (δu, δx) =
            δu • ((1 : ℝ), (0 : Vec3)) + ∑ k : Fin 3, (δx k) • ((0 : ℝ), basisVec3 k) := by
          apply Prod.ext
          · simp [Prod.fst_sum]
          · apply PiLp.ext
            intro j
            rw [Prod.snd_add, Prod.smul_snd, smul_zero, zero_add, Prod.snd_sum, piLp_sum_apply]
            simp only [Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, basisVec3_apply_eq]
            rw [Finset.sum_eq_single j]
            · simp
            · intro k _ hkj; simp [hkj.symm]
            · intro hj; exact (hj (Finset.mem_univ j)).elim
        conv_lhs => rw [hdecomp]
        rw [map_add, map_smul, map_sum]
        simp only [map_smul, smul_eq_mul]
        have hs_eq : fderiv ℝ g p₀ ((1 : ℝ), (0 : Vec3)) = J_ext (m + 1) α p₀ := by
          rw [← (contDiffOn_pderivS_top hUext_open hg_cd).2.1 p₀ hp₀_ext]
          dsimp only [J_ext, g]
          rw [ite_eq_right_iff.mpr fun h => (not_le_of_gt hgt h).elim,
            iterTimeDeriv_succ_right m]
        have hy_eq : ∀ k : Fin 3,
            fderiv ℝ g p₀ ((0 : ℝ), basisVec3 k) = J_ext m (α ++ [k]) p₀ := by
          intro k
          rw [← (contDiffOn_pderivY3_top hUext_open hg_cd k).2.1 p₀ hp₀_ext]
          dsimp only [J_ext, g]
          rw [ite_eq_right_iff.mpr fun h => (not_le_of_gt hgt h).elim,
            pderivY3_congr_open hUext_open k
              (iterTimeDeriv_iterSpatialDeriv3_comm hUext_open m α hfext_cd) p₀ hp₀_ext,
            ← iterSpatialDeriv3_append_singleton α k (iterTimeDeriv m f_ext),
            ← iterTimeDeriv_iterSpatialDeriv3_comm hUext_open m (α ++ [k]) hfext_cd p₀ hp₀_ext]
        rw [hs_eq]
        congr 1
        exact Finset.sum_congr rfl fun k _ => by rw [hy_eq k]
      rw [← hfd_eq]
      exact hg_diff.hasFDerivAt.congr_of_eventuallyEq hev
    · -- Subgraph + graph points `p₀.1 ≤ L_glob p₀.2`: 3-segment lowered-height path `(p₀ → (u_low, x₀) → (u_low, x) → p)`.
      push Not at hgt
      rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
      intro c hc
      let ε : ℝ := c / (2 * K + 5)
      have hε : 0 < ε := div_pos hc (by positivity)
      have hcont_m1 : ∀ᶠ q in nhds p₀, |J_ext (m + 1) α q - J_ext (m + 1) α p₀| < ε := by
        have h := (hJext_cont_at (m + 1) α p₀ hp₀).tendsto
        rw [Metric.tendsto_nhds] at h
        simpa only [Real.dist_eq] using h ε hε
      have hcont_yk : ∀ k : Fin 3,
          ∀ᶠ q in nhds p₀, |J_ext m (α ++ [k]) q - J_ext m (α ++ [k]) p₀| < ε := by
        intro k
        have h := (hJext_cont_at m (α ++ [k]) p₀ hp₀).tendsto
        rw [Metric.tendsto_nhds] at h
        simpa only [Real.dist_eq] using h ε hε
      have hcont_all : ∀ᶠ q in nhds p₀,
          |J_ext (m + 1) α q - J_ext (m + 1) α p₀| < ε ∧
          ∀ k : Fin 3, |J_ext m (α ++ [k]) q - J_ext m (α ++ [k]) p₀| < ε :=
        hcont_m1.and (Filter.eventually_all.mpr hcont_yk)
      rw [Metric.eventually_nhds_iff] at hcont_all ⊢
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hcont_all
      have hx₀_norm : ‖p₀.2‖ < r_dom := by simpa [Metric.mem_ball, dist_zero_right] using hp₀.2
      let r_nb : ℝ := (r_dom - ‖p₀.2‖) / 2
      have hrnb_pos : 0 < r_nb := by dsimp only [r_nb]; linarith
      let δ_u : ℝ := (p₀.1 - (-u_cut)) / (2 * (K + 1))
      have hδu_pos : 0 < δ_u := div_pos (by linarith [hp₀.1]) (by positivity)
      let δ : ℝ := min (min r_nb δ_u) (δ₁ / (K + 2))
      have hδ_pos : 0 < δ :=
        lt_min (lt_min hrnb_pos hδu_pos) (div_pos hδ₁_pos (by positivity))
      refine ⟨δ, hδ_pos, fun p hp_dist => ?_⟩
      have hd_rnb : dist p p₀ < r_nb :=
        lt_of_lt_of_le hp_dist (le_trans (min_le_left _ _) (min_le_left _ _))
      have hd_u : dist p p₀ < δ_u :=
        lt_of_lt_of_le hp_dist (le_trans (min_le_left _ _) (min_le_right _ _))
      have hd_δ1 : dist p p₀ < δ₁ / (K + 2) :=
        lt_of_lt_of_le hp_dist (min_le_right _ _)
      have hK2_lt : (K + 1) * dist p p₀ < δ₁ := by
        have hm := mul_lt_mul_of_pos_left hd_δ1 (by positivity : (0 : ℝ) < K + 2)
        have hr : (K + 2) * (δ₁ / (K + 2)) = δ₁ := by
          have hne : K + 2 ≠ 0 := by positivity
          field_simp [hne]
        rw [hr] at hm
        nlinarith [dist_nonneg (x := p) (y := p₀), hm]
      have hd1 : |p.1 - p₀.1| ≤ dist p p₀ := by
        rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _
      have hd2 : ‖p.2 - p₀.2‖ ≤ dist p p₀ := by
        rw [Prod.dist_eq, ← dist_eq_norm]; exact le_max_right _ _
      have hp2_ball : p.2 ∈ Metric.ball (0 : Vec3) r_dom := by
        rw [Metric.mem_ball, dist_zero_right]
        have h1 : ‖p.2‖ ≤ ‖p₀.2‖ + ‖p.2 - p₀.2‖ := norm_le_insert' p.2 p₀.2
        have h2 : ‖p.2 - p₀.2‖ < r_nb := lt_of_le_of_lt hd2 hd_rnb
        dsimp only [r_nb] at h2; linarith
      let u_low : ℝ := p₀.1 - K * ‖p.2 - p₀.2‖
      have hulow_le : u_low ≤ p₀.1 := by
        dsimp only [u_low]; nlinarith [hK_pos, norm_nonneg (p.2 - p₀.2)]
      have hK_dist_u : (K + 1) * dist p p₀ < (p₀.1 - (-u_cut)) / 2 := by
        have hm := mul_lt_mul_of_pos_left hd_u (by positivity : (0 : ℝ) < K + 1)
        have hr : (K + 1) * δ_u = (p₀.1 - (-u_cut)) / 2 := by
          dsimp only [δ_u]
          have hne : K + 1 ≠ 0 := by positivity
          field_simp [hne]
        rwa [hr] at hm
      have hulow_gt : -u_cut < u_low := by
        dsimp only [u_low]
        have h1 : K * ‖p.2 - p₀.2‖ ≤ (K + 1) * dist p p₀ := by
          nlinarith [hK_pos, hd2, dist_nonneg (x := p) (y := p₀)]
        linarith [hp₀.1, h1, hK_dist_u]
      have hp1_gt : -u_cut < p.1 := by
        have h1 : |p.1 - p₀.1| ≤ (K + 1) * dist p p₀ := by
          nlinarith [hK_pos, hd1, dist_nonneg (x := p) (y := p₀)]
        linarith [hp₀.1, (abs_le.mp h1).1, hK_dist_u]
      -- Estimate on vertical segment 1: `(u_low, p.2) → (p.1, p.2)`.
      have hv1 :
          |(J_ext m α p - J_ext m α (u_low, p.2)) -
              (p.1 - u_low) * J_ext (m + 1) α p₀| ≤
            ε * |p.1 - u_low| := by
        have hp_eta : J_ext m α p = J_ext m α (p.1, p.2) := rfl
        rw [hp_eta]
        refine hvert_err m α p.2 hp2_ball u_low p.1 (J_ext (m + 1) α p₀) ε hulow_gt hp1_gt
          fun τ hτ => ?_
        have hτ_diff : |τ - p₀.1| ≤ (K + 1) * dist p p₀ := by
          rcases Set.mem_uIcc.mp hτ with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have ha : -K * ‖p.2 - p₀.2‖ ≤ τ - p₀.1 := by dsimp only [u_low] at h1; linarith
            have hb : τ - p₀.1 ≤ |p.1 - p₀.1| := le_trans (by linarith [h2]) (le_abs_self _)
            rw [abs_le]
            exact ⟨by nlinarith [ha, hd2, hK_pos, dist_nonneg (x := p) (y := p₀)],
              by nlinarith [hb, hd1, hK_pos, dist_nonneg (x := p) (y := p₀)]⟩
          · have ha : -|p.1 - p₀.1| ≤ τ - p₀.1 := by
              have := neg_abs_le (p.1 - p₀.1); linarith [h1]
            have hb : τ - p₀.1 ≤ 0 := by linarith [h2, hulow_le]
            rw [abs_le]
            exact ⟨by nlinarith [ha, hd1, hK_pos, dist_nonneg (x := p) (y := p₀)],
              by nlinarith [hb, hK_pos, dist_nonneg (x := p) (y := p₀)]⟩
        have hdist_τ : dist (τ, p.2) p₀ < δ₁ := by
          rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm]
          exact max_lt (lt_of_le_of_lt hτ_diff hK2_lt)
            (lt_of_le_of_lt hd2 (by nlinarith [hK_pos, dist_nonneg (x := p) (y := p₀), hK2_lt]))
        exact (hδ₁ hdist_τ).1.le
      -- Estimate on vertical segment 3: `(p₀.1, p₀.2) → (u_low, p₀.2)`.
      have hv3 :
          |(J_ext m α (u_low, p₀.2) - J_ext m α p₀) -
              (u_low - p₀.1) * J_ext (m + 1) α p₀| ≤
            ε * |u_low - p₀.1| := by
        have hp₀_eta : J_ext m α p₀ = J_ext m α (p₀.1, p₀.2) := rfl
        rw [hp₀_eta]
        refine hvert_err m α p₀.2 hp₀.2 p₀.1 u_low (J_ext (m + 1) α p₀) ε hp₀.1 hulow_gt
          fun τ hτ => ?_
        rw [Set.uIcc_of_ge hulow_le] at hτ
        have hτ_diff : |τ - p₀.1| ≤ K * ‖p.2 - p₀.2‖ := by
          rw [abs_of_nonpos (by linarith [hτ.2])]
          dsimp only [u_low] at hτ; linarith [hτ.1]
        have hdist_τ : dist (τ, p₀.2) p₀ < δ₁ := by
          rw [Prod.dist_eq, Real.dist_eq, dist_self, max_eq_left (abs_nonneg _)]
          exact lt_of_le_of_lt hτ_diff
            (by nlinarith [hd2, dist_nonneg (x := p) (y := p₀), hK2_lt])
        exact (hδ₁ hdist_τ).1.le
      -- Estimate on horizontal segment 2 in `S_closed`: `(u_low, p₀.2) → (u_low, p.2)`.
      let x_seg : ℝ → Vec3 := fun θ => (1 - θ) • p₀.2 + θ • p.2
      have hx_seg_diff : ∀ θ : ℝ, x_seg θ - p₀.2 = θ • (p.2 - p₀.2) := by
        intro θ; ext k; dsimp only [x_seg]; simp; ring
      have hseg_below : ∀ θ ∈ Icc (0 : ℝ) 1, u_low ≤ L_glob (x_seg θ) := by
        intro θ hθ
        have hlip := hL_lip (x_seg θ) p₀.2
        rw [hx_seg_diff θ, norm_smul, Real.norm_of_nonneg hθ.1] at hlip
        have hθ_le : K * (θ * ‖p.2 - p₀.2‖) ≤ K * ‖p.2 - p₀.2‖ := by
          nlinarith [hK_pos, hθ.2, norm_nonneg (p.2 - p₀.2)]
        dsimp only [u_low]
        linarith [(abs_le.mp hlip).1, hgt, hθ_le]
      have hseg_ball : ∀ θ ∈ Icc (0 : ℝ) 1, x_seg θ ∈ Metric.ball (0 : Vec3) r_dom := by
        intro θ hθ
        rw [Metric.mem_ball, dist_zero_right]
        have h1 : ‖x_seg θ‖ ≤ ‖p₀.2‖ + ‖x_seg θ - p₀.2‖ := norm_le_insert' (x_seg θ) p₀.2
        rw [hx_seg_diff θ, norm_smul, Real.norm_of_nonneg hθ.1] at h1
        have h2 : θ * ‖p.2 - p₀.2‖ ≤ ‖p.2 - p₀.2‖ :=
          mul_le_of_le_one_left (norm_nonneg _) hθ.2
        have h3 : ‖p.2 - p₀.2‖ < r_nb := lt_of_le_of_lt hd2 hd_rnb
        dsimp only [r_nb] at h3; linarith
      have hh2 :
          |(J_ext m α (u_low, p.2) - J_ext m α (u_low, p₀.2)) -
              ∑ k : Fin 3, (p.2 k - p₀.2 k) * J_ext m (α ++ [k]) p₀| ≤
            3 * ε * ‖p.2 - p₀.2‖ := by
        have hval1 : J_ext m α (u_low, p.2) = J m α (u_low, p.2) := by
          have h := hseg_below 1 ⟨zero_le_one, le_rfl⟩
          have hx1 : x_seg 1 = p.2 := by dsimp only [x_seg]; simp
          rw [hx1] at h
          exact ite_eq_left_iff.mpr fun hc' => (hc' h).elim
        have hval0 : J_ext m α (u_low, p₀.2) = J m α (u_low, p₀.2) :=
          ite_eq_left_iff.mpr fun hc' => (hc' (le_trans hulow_le hgt)).elim
        rw [hval1, hval0,
          hJ_horiz_ftc m α u_low p₀.2 p.2 (by linarith [hulow_gt, hu_cut])
            (Metric.ball_subset_closedBall hp₀.2) (Metric.ball_subset_closedBall hp2_ball)
            hseg_below]
        have hconst_int :
            ∫ _θ in (0 : ℝ)..1,
              (∑ k : Fin 3, (p.2 k - p₀.2 k) * J_ext m (α ++ [k]) p₀) =
            ∑ k : Fin 3, (p.2 k - p₀.2 k) * J_ext m (α ++ [k]) p₀ := by
          rw [intervalIntegral.integral_const, sub_zero, one_smul]
        have hint_seg : IntervalIntegrable
            (fun θ : ℝ => ∑ k : Fin 3, (p.2 k - p₀.2 k) * J m (α ++ [k]) (u_low, x_seg θ))
            volume (0 : ℝ) 1 := by
          have hcont_seg : ContinuousOn
              (fun θ : ℝ => ∑ k : Fin 3, (p.2 k - p₀.2 k) * J_ext m (α ++ [k]) (u_low, x_seg θ))
              (Icc (0 : ℝ) 1) := by
            refine continuousOn_finset_sum_real Finset.univ fun k _ =>
              continuousOn_const.mul ((hJext_cont m (α ++ [k])).comp
                (continuousOn_const.prodMk
                  (((continuousOn_const.sub continuousOn_id).smul continuousOn_const).add
                    (continuousOn_id.smul continuousOn_const)))
                fun θ hθ => ⟨hulow_gt, hseg_ball θ hθ⟩)
          have hcongr_seg : Set.EqOn
              (fun θ : ℝ => ∑ k : Fin 3, (p.2 k - p₀.2 k) * J_ext m (α ++ [k]) (u_low, x_seg θ))
              (fun θ : ℝ => ∑ k : Fin 3, (p.2 k - p₀.2 k) * J m (α ++ [k]) (u_low, x_seg θ))
              (Icc (0 : ℝ) 1) := by
            intro θ hθ
            refine Finset.sum_congr rfl fun k _ => ?_
            congr 1
            exact ite_eq_left_iff.mpr fun hc' => (hc' (hseg_below θ hθ)).elim
          exact (hcont_seg.congr hcongr_seg.symm).intervalIntegrable_of_Icc zero_le_one
        rw [← hconst_int,
          ← intervalIntegral.integral_sub hint_seg intervalIntegrable_const,
          ← Real.norm_eq_abs]
        have hbd_int := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := (0 : ℝ)) (b := 1) (C := 3 * ε * ‖p.2 - p₀.2‖)
          (f := fun θ =>
            (∑ k : Fin 3, (p.2 k - p₀.2 k) * J m (α ++ [k]) (u_low, x_seg θ)) -
              ∑ k : Fin 3, (p.2 k - p₀.2 k) * J_ext m (α ++ [k]) p₀) fun θ hθ => by
            have hθ_icc : θ ∈ Icc (0 : ℝ) 1 := by
              rw [← Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
              exact Set.uIoc_subset_uIcc hθ
            rw [Real.norm_eq_abs, ← Finset.sum_sub_distrib]
            have hdist_θ : dist (u_low, x_seg θ) p₀ < δ₁ := by
              rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm, hx_seg_diff θ,
                norm_smul, Real.norm_of_nonneg hθ_icc.1]
              have ha : |u_low - p₀.1| ≤ (K + 1) * dist p p₀ := by
                dsimp only [u_low]
                rw [sub_sub_cancel_left, abs_neg,
                  abs_of_nonneg (mul_nonneg hK_pos.le (norm_nonneg _))]
                nlinarith [hK_pos, hd2, dist_nonneg (x := p) (y := p₀)]
              have hb : θ * ‖p.2 - p₀.2‖ ≤ (K + 1) * dist p p₀ := by
                have h1 : θ * ‖p.2 - p₀.2‖ ≤ ‖p.2 - p₀.2‖ :=
                  mul_le_of_le_one_left (norm_nonneg _) hθ_icc.2
                nlinarith [h1, hd2, hK_pos, dist_nonneg (x := p) (y := p₀)]
              exact max_lt (lt_of_le_of_lt ha hK2_lt) (lt_of_le_of_lt hb hK2_lt)
            calc |∑ k : Fin 3,
                    ((p.2 k - p₀.2 k) * J m (α ++ [k]) (u_low, x_seg θ) -
                      (p.2 k - p₀.2 k) * J_ext m (α ++ [k]) p₀)|
                ≤ ∑ k : Fin 3,
                    |(p.2 k - p₀.2 k) *
                      (J_ext m (α ++ [k]) (u_low, x_seg θ) - J_ext m (α ++ [k]) p₀)| := by
                  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k _ => ?_)
                  have hjk : J_ext m (α ++ [k]) (u_low, x_seg θ) =
                      J m (α ++ [k]) (u_low, x_seg θ) :=
                    ite_eq_left_iff.mpr fun hc' => (hc' (hseg_below θ hθ_icc)).elim
                  rw [hjk, ← mul_sub]
              _ ≤ ∑ _k : Fin 3, ‖p.2 - p₀.2‖ * ε := by
                  refine Finset.sum_le_sum fun k _ => ?_
                  rw [abs_mul]
                  have hcoord : |p.2 k - p₀.2 k| ≤ ‖p.2 - p₀.2‖ := by
                    have hsq : (p.2 k - p₀.2 k) ^ 2 ≤ ‖p.2 - p₀.2‖ ^ 2 := by
                      rw [EuclideanSpace.norm_sq_eq]
                      exact le_trans (by simp [Real.norm_eq_abs, sq_abs])
                        (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ k))
                    nlinarith [abs_nonneg (p.2 k - p₀.2 k), norm_nonneg (p.2 - p₀.2),
                      sq_abs (p.2 k - p₀.2 k), hsq]
                  exact mul_le_mul hcoord ((hδ₁ hdist_θ).2 k).le (abs_nonneg _) (norm_nonneg _)
              _ = 3 * ε * ‖p.2 - p₀.2‖ := by simp; ring
        simpa only [sub_zero, abs_one, mul_one] using hbd_int
      -- Combine the 3 segments and cancel `u_low` identically.
      rw [Real.norm_eq_abs, ← dist_eq_norm, hjetCLM_apply]
      have hsub_p : (p - p₀).1 = p.1 - p₀.1 ∧ ∀ k : Fin 3, (p - p₀).2 k = p.2 k - p₀.2 k :=
        ⟨rfl, fun _ => rfl⟩
      rw [hsub_p.1]
      have hsum_k_eq :
          ∑ k : Fin 3, (p - p₀).2 k * J_ext m (α ++ [k]) p₀ =
            ∑ k : Fin 3, (p.2 k - p₀.2 k) * J_ext m (α ++ [k]) p₀ :=
        Finset.sum_congr rfl fun k _ => by rw [hsub_p.2 k]
      rw [hsum_k_eq]
      have h3seg_id :
          J_ext m α p - J_ext m α p₀ -
              ((p.1 - p₀.1) * J_ext (m + 1) α p₀ +
                ∑ k : Fin 3, (p.2 k - p₀.2 k) * J_ext m (α ++ [k]) p₀) =
            ((J_ext m α p - J_ext m α (u_low, p.2)) -
                (p.1 - u_low) * J_ext (m + 1) α p₀) +
              ((J_ext m α (u_low, p.2) - J_ext m α (u_low, p₀.2)) -
                ∑ k : Fin 3, (p.2 k - p₀.2 k) * J_ext m (α ++ [k]) p₀) +
              ((J_ext m α (u_low, p₀.2) - J_ext m α p₀) -
                (u_low - p₀.1) * J_ext (m + 1) α p₀) := by ring
      rw [h3seg_id]
      have htri :
          |((J_ext m α p - J_ext m α (u_low, p.2)) -
                (p.1 - u_low) * J_ext (m + 1) α p₀) +
              ((J_ext m α (u_low, p.2) - J_ext m α (u_low, p₀.2)) -
                ∑ k : Fin 3, (p.2 k - p₀.2 k) * J_ext m (α ++ [k]) p₀) +
              ((J_ext m α (u_low, p₀.2) - J_ext m α p₀) -
                (u_low - p₀.1) * J_ext (m + 1) α p₀)| ≤
            ε * |p.1 - u_low| + 3 * ε * ‖p.2 - p₀.2‖ + ε * |u_low - p₀.1| := by
        refine le_trans (le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)) ?_
        linarith [hv1, hh2, hv3]
      have hulow_abs1 : |p.1 - u_low| ≤ |p.1 - p₀.1| + K * ‖p.2 - p₀.2‖ := by
        have hrw : p.1 - u_low = (p.1 - p₀.1) + K * ‖p.2 - p₀.2‖ := by
          dsimp only [u_low]; ring
        rw [hrw]
        exact le_trans (abs_add_le _ _)
          (add_le_add le_rfl (by rw [abs_of_nonneg (mul_nonneg hK_pos.le (norm_nonneg _))]))
      have hulow_abs2 : |u_low - p₀.1| = K * ‖p.2 - p₀.2‖ := by
        dsimp only [u_low]
        rw [sub_sub_cancel_left, abs_neg,
          abs_of_nonneg (mul_nonneg hK_pos.le (norm_nonneg _))]
      calc |((J_ext m α p - J_ext m α (u_low, p.2)) -
                (p.1 - u_low) * J_ext (m + 1) α p₀) +
              ((J_ext m α (u_low, p.2) - J_ext m α (u_low, p₀.2)) -
                ∑ k : Fin 3, (p.2 k - p₀.2 k) * J_ext m (α ++ [k]) p₀) +
              ((J_ext m α (u_low, p₀.2) - J_ext m α p₀) -
                (u_low - p₀.1) * J_ext (m + 1) α p₀)|
          ≤ ε * (|p.1 - p₀.1| + (2 * K + 3) * ‖p.2 - p₀.2‖) := by
            nlinarith [htri, hulow_abs1, hulow_abs2, hε]
        _ ≤ ε * ((2 * K + 4) * dist p p₀) := by
            refine mul_le_mul_of_nonneg_left ?_ hε.le
            nlinarith [hd1, hd2, hK_pos]
        _ ≤ c * dist p p₀ := by
            have h1 : ε * (2 * K + 4) ≤ c := by
              dsimp only [ε]
              have hd_pos : 0 < 2 * K + 5 := by positivity
              have hrw : c / (2 * K + 5) * (2 * K + 4) = ((2 * K + 4) / (2 * K + 5)) * c := by
                field_simp [hd_pos.ne']
              rw [hrw]
              exact mul_le_of_le_one_left hc.le ((div_le_one hd_pos).mpr (by linarith))
            nlinarith [h1, dist_nonneg (x := p) (y := p₀)]
  -- 4. Induction on `n : ℕ` for `ContDiffOn ℝ n (J_ext m α) U_cyl`, hence `ContDiffOn ℝ ⊤ F_full U_cyl`.
  have hJext_cd_nat : ∀ (n : ℕ) (m : ℕ) (α : List (Fin 3)),
      ContDiffOn ℝ (n : WithTop ℕ∞) (J_ext m α) U_cyl := by
    intro n; induction n with
    | zero =>
        intro m α
        exact contDiffOn_zero.mpr (hJext_cont m α)
    | succ n ih =>
        intro m α
        rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hUcyl_open]
        refine ⟨fun p hp => (hJext_fderiv m α p hp).differentiableAt.differentiableWithinAt,
          fun h => by simp at h, ?_⟩
        have hclm_cd : ContDiffOn ℝ (n : WithTop ℕ∞) (jetFDerivCLM m α) U_cyl :=
          ((ih (m + 1) α).smul contDiffOn_const).add
            (ContDiffOn.sum fun k _ => (ih m (α ++ [k])).smul contDiffOn_const)
        exact hclm_cd.congr fun p hp => (hJext_fderiv m α p hp).fderiv
  have hFfull_cd : ContDiffOn ℝ (⊤ : ℕ∞) F_full U_cyl := by
    rw [← hJext_zero]
    exact contDiffOn_infty.mpr fun n => hJext_cd_nat n 0 []
  -- 5. Exact derivative identification `iterTimeDeriv m (iterSpatialDeriv3 α F_full) p = J_ext m α p` on `U_cyl`.
  have hJext_pderiv : ∀ (m : ℕ) (α : List (Fin 3)), ∀ p ∈ U_cyl,
      pderivS (J_ext m α) p = J_ext (m + 1) α p ∧
      ∀ k : Fin 3, pderivY3 k (J_ext m α) p = J_ext m (α ++ [k]) p := by
    intro m α p hp
    have hcd_p : ContDiffOn ℝ (⊤ : ℕ∞) (J_ext m α) U_cyl :=
      contDiffOn_infty.mpr fun n => hJext_cd_nat n m α
    have hfd_p : fderiv ℝ (J_ext m α) p = jetFDerivCLM m α p :=
      (hJext_fderiv m α p hp).fderiv
    constructor
    · rw [(contDiffOn_pderivS_top hUcyl_open hcd_p).2.1 p hp, hfd_p, hjetCLM_apply]
      simp
    · intro k
      rw [(contDiffOn_pderivY3_top hUcyl_open hcd_p k).2.1 p hp, hfd_p, hjetCLM_apply]
      simp [basisVec3_apply_eq]
  have hFfull_deriv_eq : ∀ (m : ℕ) (α : List (Fin 3)), ∀ p ∈ U_cyl,
      iterTimeDeriv m (iterSpatialDeriv3 α F_full) p = J_ext m α p := by
    have hsp : ∀ (α : List (Fin 3)), ∀ p ∈ U_cyl,
        iterSpatialDeriv3 α F_full p = J_ext 0 α p := by
      intro α; induction α using List.reverseRecOn with
      | nil =>
          intro p _
          simp [iterSpatialDeriv3, hJext_zero]
      | append_singleton α k ih =>
          intro p hp
          rw [iterSpatialDeriv3_append_singleton,
            pderivY3_congr_open hUcyl_open k ih p hp,
            (hJext_pderiv 0 α p hp).2 k]
    intro m α
    induction m with
    | zero =>
        intro p hp
        dsimp only [iterTimeDeriv]
        exact hsp α p hp
    | succ m ih =>
        intro p hp
        rw [iterTimeDeriv_succ_right m,
          pderivS_congr_open hUcyl_open ih p hp,
          (hJext_pderiv m α p hp).1]
  refine ⟨hUcyl_open, hFfull_cd, ?_, ?_⟩
  · intro p hle
    dsimp only [F_full, seeleyFullExt]
    exact ite_eq_left_iff.mpr fun h => (h hle).elim
  · intro m α p hp hle
    rw [hFfull_deriv_eq m α p hp]
    dsimp only [J_ext]
    exact ite_eq_left_iff.mpr fun h => (h hle).elim

/-- Recursive constant-matrix chain-rule spatial jet pullback `(Q^* G)_α` for `y = y_tip + Q x`. -/
def chainSpatialJet3 (Q : Matrix (Fin 3) (Fin 3) ℝ) :
    (List (Fin 3) → (ℝ × Vec3 → ℝ)) → List (Fin 3) → (ℝ × Vec3 → ℝ)
  | G, [] => G []
  | G, k :: α => fun p => ∑ ℓ : Fin 3, Q ℓ k * chainSpatialJet3 Q (fun β => G (ℓ :: β)) α p

lemma chainSpatialJet3_append_singleton (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (G : List (Fin 3) → (ℝ × Vec3 → ℝ)) (α : List (Fin 3)) (k : Fin 3) (p : ℝ × Vec3) :
    chainSpatialJet3 Q G (α ++ [k]) p =
      ∑ ℓ : Fin 3, Q ℓ k * chainSpatialJet3 Q (fun β => G (β ++ [ℓ])) α p := by
  induction α generalizing G with
  | nil => rfl
  | cons i α ih =>
      simp only [List.cons_append, chainSpatialJet3]
      calc ∑ m : Fin 3, Q m i * chainSpatialJet3 Q (fun β => G (m :: β)) (α ++ [k]) p
          = ∑ m : Fin 3, Q m i *
              (∑ ℓ : Fin 3, Q ℓ k * chainSpatialJet3 Q (fun β => G (m :: (β ++ [ℓ]))) α p) :=
            Finset.sum_congr rfl fun m _ => by rw [ih (fun β => G (m :: β))]
        _ = ∑ ℓ : Fin 3, Q ℓ k *
              (∑ m : Fin 3, Q m i * chainSpatialJet3 Q (fun β => G ((m :: β) ++ [ℓ])) α p) := by
            simp only [Finset.mul_sum, List.cons_append]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun m _ => by ring

/-- Smooth 1D box bump `χ(z) = smoothTransition ((2r - z)/r) * smoothTransition ((2r + z)/r)`
(`= 1` on `|z| ≤ r`, `= 0` for `|z| ≥ 2r`, `0 ≤ χ ≤ 1`). -/
def boxCutoff1D (r : ℝ) (z : ℝ) : ℝ :=
  Real.smoothTransition ((2 * r - z) / r) * Real.smoothTransition ((2 * r + z) / r)

lemma boxCutoff1D_props {r : ℝ} (hr : 0 < r) :
    ContDiff ℝ (⊤ : ℕ∞) (boxCutoff1D r) ∧
    (∀ z : ℝ, 0 ≤ boxCutoff1D r z ∧ boxCutoff1D r z ≤ 1) ∧
    (∀ z : ℝ, |z| ≤ r → boxCutoff1D r z = 1) ∧
    (∀ z : ℝ, 2 * r ≤ |z| → boxCutoff1D r z = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub contDiff_id).div_const r)).mul
      (Real.smoothTransition.contDiff.comp
        ((contDiff_const.add contDiff_id).div_const r))
  · intro z
    refine ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _), ?_⟩
    dsimp only [boxCutoff1D]
    nlinarith [Real.smoothTransition.le_one ((2 * r - z) / r),
      Real.smoothTransition.nonneg ((2 * r + z) / r),
      Real.smoothTransition.le_one ((2 * r + z) / r)]
  · intro z hz
    obtain ⟨h1, h2⟩ := abs_le.mp hz
    dsimp only [boxCutoff1D]
    rw [Real.smoothTransition.one_of_one_le (x := (2 * r - z) / r) ((one_le_div hr).mpr (by linarith)),
      Real.smoothTransition.one_of_one_le (x := (2 * r + z) / r) ((one_le_div hr).mpr (by linarith)),
      mul_one]
  · intro z hz
    dsimp only [boxCutoff1D]
    rcases le_abs.mp hz with hpos | hneg
    · rw [Real.smoothTransition.zero_of_nonpos (x := (2 * r - z) / r)
        ((div_nonpos_iff).mpr (Or.inr ⟨by linarith, hr.le⟩)), zero_mul]
    · rw [Real.smoothTransition.zero_of_nonpos (x := (2 * r + z) / r)
        ((div_nonpos_iff).mpr (Or.inr ⟨by linarith, hr.le⟩)), mul_zero]

/-- Smooth 4D spacetime box cutoff `χ_u(u) * ∏_k χ_x(x_k)` on `ℝ × Vec3`. -/
def boxCutoff4 (r_u r_x : ℝ) (p : ℝ × Vec3) : ℝ :=
  boxCutoff1D r_u p.1 * ∏ k : Fin 3, boxCutoff1D r_x (p.2 k)

lemma boxCutoff4_props {r_u r_x : ℝ} (hru : 0 < r_u) (hrx : 0 < r_x) :
    ContDiff ℝ (⊤ : ℕ∞) (boxCutoff4 r_u r_x) ∧
    (∀ p : ℝ × Vec3, 0 ≤ boxCutoff4 r_u r_x p ∧ boxCutoff4 r_u r_x p ≤ 1) ∧
    (∀ p : ℝ × Vec3, |p.1| ≤ r_u → (∀ k : Fin 3, |p.2 k| ≤ r_x) → boxCutoff4 r_u r_x p = 1) ∧
    (∀ p : ℝ × Vec3, 2 * r_u ≤ |p.1| → boxCutoff4 r_u r_x p = 0) ∧
    (∀ (p : ℝ × Vec3) (k : Fin 3), 2 * r_x ≤ |p.2 k| → boxCutoff4 r_u r_x p = 0) := by
  obtain ⟨hcu, h01u, h1u, h0u⟩ := boxCutoff1D_props hru
  obtain ⟨hcx, h01x, h1x, h0x⟩ := boxCutoff1D_props hrx
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hck : ∀ k : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => boxCutoff1D r_x (p.2 k)) :=
      fun k => hcx.comp (((EuclideanSpace.proj (𝕜 := ℝ) k : Vec3 →L[ℝ] ℝ).contDiff).comp contDiff_snd)
    have hfn : boxCutoff4 r_u r_x =
        fun p : ℝ × Vec3 => boxCutoff1D r_u p.1 *
          (boxCutoff1D r_x (p.2 0) * boxCutoff1D r_x (p.2 1) * boxCutoff1D r_x (p.2 2)) := by
      funext p; dsimp only [boxCutoff4]; simp [Fin.prod_univ_three, mul_assoc]
    rw [hfn]
    exact (hcu.comp contDiff_fst).mul (((hck 0).mul (hck 1)).mul (hck 2))
  · intro p
    have hp_nn : 0 ≤ ∏ k : Fin 3, boxCutoff1D r_x (p.2 k) :=
      Finset.prod_nonneg fun k _ => (h01x (p.2 k)).1
    have hp_le1 : ∏ k : Fin 3, boxCutoff1D r_x (p.2 k) ≤ 1 := by
      rw [Fin.prod_univ_three]
      have h01_01 : boxCutoff1D r_x (p.2 0) * boxCutoff1D r_x (p.2 1) ≤ 1 := by
        nlinarith [(h01x (p.2 0)).1, (h01x (p.2 0)).2, (h01x (p.2 1)).1, (h01x (p.2 1)).2]
      have h01_nn : 0 ≤ boxCutoff1D r_x (p.2 0) * boxCutoff1D r_x (p.2 1) :=
        mul_nonneg (h01x (p.2 0)).1 (h01x (p.2 1)).1
      nlinarith [h01_01, h01_nn, (h01x (p.2 2)).1, (h01x (p.2 2)).2]
    refine ⟨mul_nonneg (h01u p.1).1 hp_nn, ?_⟩
    dsimp only [boxCutoff4]
    nlinarith [(h01u p.1).1, (h01u p.1).2, hp_nn, hp_le1]
  · intro p hu hx
    dsimp only [boxCutoff4]
    rw [h1u p.1 hu, Finset.prod_eq_one fun k _ => h1x (p.2 k) (hx k), mul_one]
  · intro p hu
    dsimp only [boxCutoff4]
    rw [h0u p.1 hu, zero_mul]
  · intro p k hk
    dsimp only [boxCutoff4]
    have hprod0 : ∏ j : Fin 3, boxCutoff1D r_x (p.2 j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) (h0x (p.2 k) hk)
    rw [hprod0, mul_zero]

/-- Centered `T`-periodic representative `z - T * ⌊(z + T / 2) / T⌋ ∈ [-T / 2, T / 2)`. -/
def modCentered (T : ℝ) (z : ℝ) : ℝ :=
  z - T * (⌊(z + T / 2) / T⌋ : ℝ)

/-- Componentwise centered `T`-periodic representative on `Vec3`. -/
def vecModCentered (T : ℝ) (x : Vec3) : Vec3 :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun k => modCentered T (x k)

@[simp]
lemma vecModCentered_apply (T : ℝ) (x : Vec3) (k : Fin 3) :
    vecModCentered T x k = modCentered T (x k) := rfl

lemma modCentered_props {T : ℝ} (hT : 0 < T) :
    (∀ z : ℝ, modCentered T (z + T) = modCentered T z) ∧
    (∀ z : ℝ, |z| < T / 2 → modCentered T z = z) := by
  refine ⟨fun z => ?_, fun z hz => ?_⟩
  · dsimp only [modCentered]
    have hdiv : (z + T + T / 2) / T = (z + T / 2) / T + 1 := by
      field_simp [hT.ne']; ring
    rw [hdiv, Int.floor_add_one]
    push_cast; ring
  · obtain ⟨h1, h2⟩ := abs_lt.mp hz
    have hfl : ⌊(z + T / 2) / T⌋ = 0 := by
      rw [Int.floor_eq_iff]
      push_cast
      refine ⟨div_nonneg (by linarith) hT.le, ?_⟩
      rw [zero_add]
      exact (div_lt_one hT).mpr (by linarith)
    dsimp only [modCentered]
    rw [hfl]; simp

/-- Smooth periodization of a compactly supported spatial box function on `ℝ × Vec3` via `vecModCentered`. -/
lemma contDiff_periodized_box_fn {r_x : ℝ} (hrx : 0 < r_x)
    {F : ℝ × Vec3 → ℝ} (hF_cd : ContDiff ℝ (⊤ : ℕ∞) F)
    (hF_supp : ∀ (p : ℝ × Vec3) (k : Fin 3), 2 * r_x ≤ |p.2 k| → F p = 0) :
    let P_box : ℝ := 4 * r_x
    let F_per : ℝ × Vec3 → ℝ := fun p => F (p.1, vecModCentered (2 * P_box) p.2)
    ContDiff ℝ (⊤ : ℕ∞) F_per ∧
    (∀ (p : ℝ × Vec3) (k : Fin 3),
      F_per (p.1, p.2 + (2 * P_box) • basisVec3 k) = F_per p) ∧
    (∀ p : ℝ × Vec3, (∀ k : Fin 3, |p.2 k| < P_box) → F_per p = F p) := by
  intro P_box F_per
  let T : ℝ := 2 * P_box
  have hT_eq : T = 8 * r_x := by dsimp only [T, P_box]; ring
  have hT_pos : 0 < T := by rw [hT_eq]; positivity
  obtain ⟨hmod_per, hmod_id⟩ := modCentered_props hT_pos
  refine ⟨?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro p₀
    by_cases h_int : ∃ (k₀ : Fin 3) (n₀ : ℤ), (p₀.2 k₀ + T / 2) / T = (n₀ : ℝ)
    · rcases h_int with ⟨k₀, n₀, hn₀⟩
      have hx₀_eq : p₀.2 k₀ + T / 2 = (n₀ : ℝ) * T := (div_eq_iff hT_pos.ne').mp hn₀
      let U₀ : Set (ℝ × Vec3) := {p : ℝ × Vec3 | |p.2 k₀ - p₀.2 k₀| < r_x}
      have hU₀_open : IsOpen U₀ :=
        isOpen_lt
          (continuous_abs.comp
            (((EuclideanSpace.proj k₀).continuous.comp continuous_snd).sub continuous_const))
          continuous_const
      have hp₀_U₀ : p₀ ∈ U₀ := by
        change |p₀.2 k₀ - p₀.2 k₀| < r_x
        rw [sub_self, abs_zero]; exact hrx
      have hev0 : F_per =ᶠ[nhds p₀] fun _ => (0 : ℝ) := by
        filter_upwards [hU₀_open.mem_nhds hp₀_U₀] with p hp
        change F (p.1, vecModCentered T p.2) = 0
        apply hF_supp _ k₀
        rw [vecModCentered_apply]
        let δ : ℝ := p.2 k₀ - p₀.2 k₀
        have hδ_lt : |δ| < r_x := hp
        obtain ⟨hδ1, hδ2⟩ := abs_lt.mp hδ_lt
        have hquot : (p.2 k₀ + T / 2) / T = (n₀ : ℝ) + δ / T := by
          have hnum : p.2 k₀ + T / 2 = (n₀ : ℝ) * T + δ := by
            dsimp only [δ]; linarith [hx₀_eq]
          rw [hnum, add_div, mul_div_cancel_right₀ _ hT_pos.ne']
        rcases le_or_gt 0 δ with hδ_nn | hδ_neg
        · have hfl : ⌊(p.2 k₀ + T / 2) / T⌋ = n₀ := by
            rw [hquot, Int.floor_eq_iff]
            refine ⟨by linarith [div_nonneg hδ_nn hT_pos.le], ?_⟩
            have hd_lt : δ / T < 1 := (div_lt_one hT_pos).mpr (by linarith [hT_eq, hrx, hδ2])
            linarith
          dsimp only [modCentered]
          rw [hfl]
          have hval : p.2 k₀ - T * (n₀ : ℝ) = δ - 4 * r_x := by
            dsimp only [δ]; linarith [hx₀_eq, hT_eq]
          rw [hval, abs_of_neg (by linarith [hδ2, hrx])]
          linarith [hδ2]
        · have hfl : ⌊(p.2 k₀ + T / 2) / T⌋ = n₀ - 1 := by
            rw [hquot, Int.floor_eq_iff]
            push_cast
            have hd_gt : -1 < δ / T := by
              rw [lt_div_iff₀ hT_pos]
              linarith [hT_eq, hrx, hδ1]
            have hd_neg : δ / T < 0 := div_neg_of_neg_of_pos hδ_neg hT_pos
            exact ⟨by linarith, by linarith⟩
          dsimp only [modCentered]
          rw [hfl]
          push_cast
          have hval : p.2 k₀ - T * ((n₀ : ℝ) - 1) = δ + 4 * r_x := by
            dsimp only [δ]; linarith [hx₀_eq, hT_eq]
          rw [hval, abs_of_pos (by linarith [hδ1, hrx])]
          linarith [hδ1]
      exact contDiffAt_const.congr_of_eventuallyEq hev0
    · push Not at h_int
      let n_vec : Fin 3 → ℤ := fun k => ⌊(p₀.2 k + T / 2) / T⌋
      have h_strict : ∀ k : Fin 3,
          ((n_vec k : ℤ) : ℝ) < (p₀.2 k + T / 2) / T ∧
          (p₀.2 k + T / 2) / T < ((n_vec k : ℤ) : ℝ) + 1 := by
        intro k
        exact ⟨lt_of_le_of_ne (Int.floor_le _) (h_int k (n_vec k)).symm,
          Int.lt_floor_add_one _⟩
      let V_k : Fin 3 → Set (ℝ × Vec3) := fun k =>
        {p : ℝ × Vec3 |
          ((n_vec k : ℤ) : ℝ) < (p.2 k + T / 2) / T ∧
          (p.2 k + T / 2) / T < ((n_vec k : ℤ) : ℝ) + 1}
      have hVk_open : ∀ k : Fin 3, IsOpen (V_k k) := fun k => by
        have hc : Continuous (fun p : ℝ × Vec3 => (p.2 k + T / 2) / T) :=
          ((((EuclideanSpace.proj k).continuous.comp continuous_snd).add continuous_const).div_const T)
        exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)
      let V_all : Set (ℝ × Vec3) := V_k 0 ∩ (V_k 1 ∩ V_k 2)
      have hVall_open : IsOpen V_all := (hVk_open 0).inter ((hVk_open 1).inter (hVk_open 2))
      have hp₀_Vall : p₀ ∈ V_all := ⟨h_strict 0, h_strict 1, h_strict 2⟩
      let c_shift : Vec3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun k => T * ((n_vec k : ℤ) : ℝ)
      have hshift_cd : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec3 => F (p.1, p.2 - c_shift)) :=
        hF_cd.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))
      have hev_shift : F_per =ᶠ[nhds p₀] fun p : ℝ × Vec3 => F (p.1, p.2 - c_shift) := by
        filter_upwards [hVall_open.mem_nhds hp₀_Vall] with p hp
        have hp_k : ∀ k : Fin 3, p ∈ V_k k := by
          intro k; fin_cases k
          · exact hp.1
          · exact hp.2.1
          · exact hp.2.2
        have hvec_eq : vecModCentered T p.2 = p.2 - c_shift := by
          ext k
          obtain ⟨h1, h2⟩ := hp_k k
          have hfl : ⌊(p.2 k + T / 2) / T⌋ = n_vec k := Int.floor_eq_iff.mpr ⟨h1.le, h2⟩
          change p.2 k - T * (⌊(p.2 k + T / 2) / T⌋ : ℝ) = p.2 k - T * ((n_vec k : ℤ) : ℝ)
          rw [hfl]
        change F (p.1, vecModCentered T p.2) = F (p.1, p.2 - c_shift)
        rw [hvec_eq]
      exact hshift_cd.contDiffAt.congr_of_eventuallyEq hev_shift
  · intro p k
    dsimp only [F_per]
    congr 1; apply Prod.ext; · rfl
    ext j
    rw [vecModCentered_apply, vecModCentered_apply]
    change modCentered T (p.2 j + T * basisVec3 k j) = modCentered T (p.2 j)
    rw [basisVec3_apply_eq]
    split_ifs with hjk
    · rw [mul_one]; exact hmod_per (p.2 j)
    · rw [mul_zero, add_zero]
  · intro p hp
    dsimp only [F_per]
    have hvec_id : vecModCentered T p.2 = p.2 := by
      ext k
      rw [vecModCentered_apply]
      exact hmod_id (p.2 k) (by dsimp only [T]; linarith [hp k])
    rw [hvec_id]

/-- Build a synchronous `4 × 4` metric `g = -dt² + h3(z)` on `SpacetimePt4`. -/
def mkSyncMetric4 (h3 : SpacetimePt4 → Matrix (Fin 3) (Fin 3) ℝ) : Sym2Field4 :=
  fun z => Matrix.of fun μ ν =>
    if _ : μ = 0 then (if ν = 0 then -1 else 0)
    else if _ : ν = 0 then 0
    else h3 z ⟨μ.val - 1, by omega⟩ ⟨ν.val - 1, by omega⟩

@[simp]
lemma mkSyncMetric4_zero_zero (h3 : SpacetimePt4 → Matrix (Fin 3) (Fin 3) ℝ) (z : SpacetimePt4) :
    mkSyncMetric4 h3 z 0 0 = -1 := rfl

@[simp]
lemma mkSyncMetric4_zero_spatial (h3 : SpacetimePt4 → Matrix (Fin 3) (Fin 3) ℝ)
    (z : SpacetimePt4) (i : Fin 3) :
    mkSyncMetric4 h3 z 0 (spatialIdx4 i) = 0 := by
  simp [mkSyncMetric4]

@[simp]
lemma mkSyncMetric4_spatial_zero (h3 : SpacetimePt4 → Matrix (Fin 3) (Fin 3) ℝ)
    (z : SpacetimePt4) (i : Fin 3) :
    mkSyncMetric4 h3 z (spatialIdx4 i) 0 = 0 := by
  simp [mkSyncMetric4]

@[simp]
lemma mkSyncMetric4_spatial_spatial (h3 : SpacetimePt4 → Matrix (Fin 3) (Fin 3) ℝ)
    (z : SpacetimePt4) (i j : Fin 3) :
    mkSyncMetric4 h3 z (spatialIdx4 i) (spatialIdx4 j) = h3 z i j := by
  dsimp only [mkSyncMetric4, spatialIdx4]
  simp

@[simp]
lemma admSpatialBlock4_mkSyncMetric4 (h3 : SpacetimePt4 → Matrix (Fin 3) (Fin 3) ℝ)
    (z : SpacetimePt4) :
    admSpatialBlock4 (mkSyncMetric4 h3) z = h3 z := by
  ext i j
  change mkSyncMetric4 h3 z (spatialIdx4 i) (spatialIdx4 j) = h3 z i j
  exact mkSyncMetric4_spatial_spatial h3 z i j

lemma mkSyncMetric4_near_minkowski_lorentzian
    {h3 : SpacetimePt4 → Matrix (Fin 3) (Fin 3) ℝ}
    (hsym3 : ∀ z : SpacetimePt4, (h3 z).IsSymm)
    (hnear : ∀ z : SpacetimePt4,
      ∑ i : Fin 3, ∑ j : Fin 3, |h3 z i j - (if i = j then 1 else 0)| ≤ 1 / 100) :
    (∀ z : SpacetimePt4,
      ∑ μ : Fin 4, ∑ ν : Fin 4,
        |mkSyncMetric4 h3 z μ ν - minkowskiMetric4 z μ ν| ≤ 1 / 100) ∧
    (∀ (z : SpacetimePt4) (w : Fin 3 → ℝ),
      (99 / 100 : ℝ) * (∑ i : Fin 3, (w i) ^ 2) ≤ dotProduct w ((h3 z).mulVec w) ∧
      dotProduct w ((h3 z).mulVec w) ≤ (101 / 100 : ℝ) * (∑ i : Fin 3, (w i) ^ 2)) ∧
    (∀ z : SpacetimePt4, (h3 z).PosDef) ∧
    IsLorentzianMetric4 (mkSyncMetric4 h3) Set.univ := by
  have hdiff4 : ∀ z : SpacetimePt4,
      ∑ μ : Fin 4, ∑ ν : Fin 4,
        |mkSyncMetric4 h3 z μ ν - minkowskiMetric4 z μ ν| =
      ∑ i : Fin 3, ∑ j : Fin 3, |h3 z i j - (if i = j then 1 else 0)| := by
    intro z
    simp only [Fin.sum_univ_four, Fin.sum_univ_three]
    have h1 : (1 : Fin 4) = spatialIdx4 0 := rfl
    have h2 : (2 : Fin 4) = spatialIdx4 1 := rfl
    have h3' : (3 : Fin 4) = spatialIdx4 2 := rfl
    rw [h1, h2, h3']
    simp [mkSyncMetric4_zero_zero, mkSyncMetric4_zero_spatial,
      mkSyncMetric4_spatial_zero, mkSyncMetric4_spatial_spatial,
      minkowskiMetric4, spatialIdx4_ne_zero,
      (spatialIdx4_ne_zero 0).symm, (spatialIdx4_ne_zero 1).symm, (spatialIdx4_ne_zero 2).symm,
      spatialIdx4_injective.eq_iff]
  have hquad_bounds : ∀ (z : SpacetimePt4) (w : Fin 3 → ℝ),
      (99 / 100 : ℝ) * (∑ i : Fin 3, (w i) ^ 2) ≤ dotProduct w ((h3 z).mulVec w) ∧
      dotProduct w ((h3 z).mulVec w) ≤ (101 / 100 : ℝ) * (∑ i : Fin 3, (w i) ^ 2) := by
    intro z w
    let S_w : ℝ := ∑ k : Fin 3, (w k) ^ 2
    have hSw_nn : 0 ≤ S_w := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hdiff_q : dotProduct w ((h3 z).mulVec w) - S_w =
        ∑ i : Fin 3, ∑ j : Fin 3,
          (w i * w j) * (h3 z i j - (if i = j then 1 else 0)) := by
      dsimp only [dotProduct, Matrix.mulVec, S_w]
      simp only [Fin.sum_univ_three]
      simp; ring
    have hij_le : ∀ i j : Fin 3, |w i * w j| ≤ S_w := by
      intro i j
      have hi : (w i) ^ 2 ≤ S_w :=
        Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      have hj : (w j) ^ 2 ≤ S_w :=
        Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      have h1 : 2 * (w i * w j) ≤ (w i) ^ 2 + (w j) ^ 2 := by
        nlinarith [sq_nonneg (w i - w j)]
      have h2 : -2 * (w i * w j) ≤ (w i) ^ 2 + (w j) ^ 2 := by
        nlinarith [sq_nonneg (w i + w j)]
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    have herr : |dotProduct w ((h3 z).mulVec w) - S_w| ≤ (1 / 100 : ℝ) * S_w := by
      rw [hdiff_q]
      calc |∑ i : Fin 3, ∑ j : Fin 3,
              (w i * w j) * (h3 z i j - (if i = j then 1 else 0))|
          ≤ ∑ i : Fin 3, ∑ j : Fin 3,
              |w i * w j| * |h3 z i j - (if i = j then 1 else 0)| := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _)
              (Finset.sum_le_sum fun i _ => ?_)
            refine le_trans (Finset.abs_sum_le_sum_abs _ _)
              (Finset.sum_le_sum fun j _ => by rw [abs_mul])
        _ ≤ ∑ i : Fin 3, ∑ j : Fin 3,
              S_w * |h3 z i j - (if i = j then 1 else 0)| := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_right (hij_le i j) (abs_nonneg _)
        _ = S_w * ∑ i : Fin 3, ∑ j : Fin 3, |h3 z i j - (if i = j then 1 else 0)| := by
            simp only [← Finset.mul_sum]
        _ ≤ S_w * (1 / 100 : ℝ) := mul_le_mul_of_nonneg_left (hnear z) hSw_nn
        _ = (1 / 100 : ℝ) * S_w := mul_comm _ _
    obtain ⟨h1, h2⟩ := abs_le.mp herr
    exact ⟨by linarith, by linarith⟩
  have hpos3 : ∀ z : SpacetimePt4, (h3 z).PosDef := by
    intro z
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    have hherm : (h3 z).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hsym3 z
    refine ⟨hherm, fun w hw => ?_⟩
    have hsum_pos : 0 < ∑ i : Fin 3, (w i) ^ 2 := by
      by_contra hnot
      have h0 : ∑ i : Fin 3, (w i) ^ 2 = 0 :=
        le_antisymm (le_of_not_gt hnot) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      apply hw; ext i
      have hi0 : (w i) ^ 2 = 0 :=
        le_antisymm
          (by rw [← h0]; exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
          (sq_nonneg _)
      exact sq_eq_zero_iff.mp hi0
    rw [star_trivial]
    exact lt_of_lt_of_le (by positivity) (hquad_bounds z w).1
  have hsym4 : ∀ z : SpacetimePt4, (mkSyncMetric4 h3 z).IsSymm := by
    intro z
    ext μ ν
    by_cases hμ : μ = 0 <;> by_cases hν : ν = 0
    · subst hμ; subst hν; rfl
    · subst hμ; simp [mkSyncMetric4, hν]
    · subst hν; simp [mkSyncMetric4, hμ]
    · dsimp only [Matrix.transpose_apply, mkSyncMetric4, Matrix.of_apply]
      simp only [hμ, hν, ↓reduceDIte]
      exact (hsym3 z).apply ⟨μ.val - 1, by omega⟩ ⟨ν.val - 1, by omega⟩
  refine ⟨fun z => by rw [hdiff4 z]; exact hnear z, hquad_bounds, hpos3, ?_⟩
  refine {
    symm := fun z _ => hsym4 z
    det_neg := fun z _ => ?_
    exists_timelike := fun z _ => ⟨Pi.single 0 1, ?_⟩
    spatial_posDef := fun z _ => ?_
  }
  · rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    have h00 : mkSyncMetric4 h3 z 0 0 = -1 := rfl
    have h01 : mkSyncMetric4 h3 z 0 1 = 0 := rfl
    have h02 : mkSyncMetric4 h3 z 0 2 = 0 := rfl
    have h03 : mkSyncMetric4 h3 z 0 3 = 0 := rfl
    rw [h00, h01, h02, h03]
    have hsub : (mkSyncMetric4 h3 z).submatrix Fin.succ (0 : Fin 4).succAbove = h3 z := by
      ext i j
      have hi : Fin.succ i = spatialIdx4 i := by fin_cases i <;> rfl
      have hj : (0 : Fin 4).succAbove j = spatialIdx4 j := by fin_cases j <;> rfl
      dsimp only [Matrix.submatrix_apply]
      rw [hi, hj]
      exact mkSyncMetric4_spatial_spatial h3 z i j
    rw [hsub]
    have hd_pos : 0 < (h3 z).det := (hpos3 z).det_pos
    norm_num; linarith [hd_pos]
  · dsimp only [dotProduct, Matrix.mulVec]
    simp [Fin.sum_univ_four, mkSyncMetric4]
  · let E : Matrix (Fin 4) (Fin 3) ℝ := Matrix.of fun μ i =>
      if μ = spatialIdx4 i then 1 else 0
    refine ⟨E, ?_⟩
    have hE_eq : Eᵀ * mkSyncMetric4 h3 z * E = h3 z := by
      ext i j
      dsimp only [E, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
      simp only [Fin.sum_univ_four]
      have h1 : (1 : Fin 4) = spatialIdx4 0 := rfl
      have h2 : (2 : Fin 4) = spatialIdx4 1 := rfl
      have h3' : (3 : Fin 4) = spatialIdx4 2 := rfl
      rw [h1, h2, h3']
      fin_cases i <;> fin_cases j <;> simp [mkSyncMetric4, spatialIdx4]
    rw [hE_eq]
    exact hpos3 z

lemma symm_matrix4_eq_of_quad {M₁ M₂ : Matrix (Fin 4) (Fin 4) ℝ}
    (hs1 : M₁.IsSymm) (hs2 : M₂.IsSymm)
    (hq : ∀ v : Fin 4 → ℝ, dotProduct v (M₁.mulVec v) = dotProduct v (M₂.mulVec v)) :
    M₁ = M₂ := by
  have hdiag : ∀ a : Fin 4, M₁ a a = M₂ a a := by
    intro a
    have h := hq (Pi.single a 1)
    dsimp only [dotProduct, Matrix.mulVec] at h
    fin_cases a <;> simp [Fin.sum_univ_four] at h <;> exact h
  ext a b
  by_cases hab : a = b
  · subst hab; exact hdiag a
  · have h := hq (Pi.single a 1 + Pi.single b 1)
    have hexp : ∀ M : Matrix (Fin 4) (Fin 4) ℝ, M.IsSymm →
        dotProduct (Pi.single a (1 : ℝ) + Pi.single b 1)
          (M.mulVec (Pi.single a 1 + Pi.single b 1)) =
        M a a + M b b + 2 * M a b := by
      intro M hs
      dsimp only [dotProduct, Matrix.mulVec]
      fin_cases a <;> fin_cases b <;> first | contradiction |
        (simp only [Fin.sum_univ_four, Pi.add_apply, Pi.single_apply]
         norm_num
         linarith [hs.apply 0 1, hs.apply 0 2, hs.apply 0 3, hs.apply 1 2, hs.apply 1 3, hs.apply 2 3])
    rw [hexp M₁ hs1, hexp M₂ hs2, hdiag a, hdiag b] at h
    linarith

/-- **Packaged Two-Sided Smooth Seeley Extension and Periodic Near-Minkowski Background Near the Tip
(`SeeleyPeriodicBackgroundData4`)**:
Centers the synchronous stopping-time tip `(L y_tip, y_tip)` at `(0, 0) ∈ SpacetimePt4`,
orthonormalizes the spatial metric there via `tipTriadMatrix3 H_tip`, extends the spatial metric
`C^∞`-smoothly across `u = L_trans x` via `seeleyFullExt`, and cuts off + periodizes onto the
spatial box `[-P_box, P_box]^3` (`P_box = 4 * r_x`) uniformly within `1 / 100` of
`minkowskiMetric4`, while agreeing identically with the pulled-back vacuum spacetime metric on
the open subgraph `U_sub_tip` covering `fullOpenCone4 a_cone`. -/
structure SeeleyPeriodicBackgroundData4 {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) (R Λ : ℝ) (Φ : SpacetimePt4 → M)
    (W : StrictlyOutflowingWindow4 dev R Λ Φ)
    (A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4) where
  y_tip : Vec3
  hy_tip : y_tip ∈ Metric.ball (0 : Vec3) A.a
  s_tip : ℝ
  hs_tip_eq : s_tip = patchStopTime R A.𝒟_open A.Z y_tip
  hs_tip_pos : 0 < s_tip
  H_tip : Matrix (Fin 3) (Fin 3) ℝ
  hH_tip_pos : H_tip.PosDef
  hH_tip_spec :
    ∀ w : Fin 3 → ℝ,
      (4 * Λ)⁻¹ * (∑ i : Fin 3, (w i) ^ 2) ≤ dotProduct w (H_tip.mulVec w) ∧
      dotProduct w (H_tip.mulVec w) ≤ 4 * Λ * (∑ i : Fin 3, (w i) ^ 2)
  r_u : ℝ
  r_x : ℝ
  P_box : ℝ
  hru_pos : 0 < r_u
  hrx_pos : 0 < r_x
  hrx_le_ru : r_x ≤ r_u
  hru_le_stip4 : r_u ≤ s_tip / 4
  hy_in_ball_a :
    ∀ x ∈ Metric.closedBall (0 : Vec3) (2 * r_x),
      y_tip + tipTriadCLM3 H_tip x ∈ Metric.ball (0 : Vec3) A.a
  hP_eq : P_box = 4 * r_x
  L_trans : Vec3 → ℝ
  hL_trans_def :
    ∀ x : Vec3,
      L_trans x = patchStopTime R A.𝒟_open A.Z (y_tip + tipTriadCLM3 H_tip x) - s_tip
  hL_trans_zero : L_trans 0 = 0
  hL_trans_lip :
    ∀ x₁ ∈ Metric.closedBall (0 : Vec3) (2 * r_x),
    ∀ x₂ ∈ Metric.closedBall (0 : Vec3) (2 * r_x),
      |L_trans x₁ - L_trans x₂| ≤ 4 * Λ * ‖x₁ - x₂‖
  hL_trans_bd :
    ∀ x ∈ Metric.closedBall (0 : Vec3) (2 * r_x), |L_trans x| ≤ r_u / 4
  g_bar : Sym2Field4
  hg_bar_cd : ∀ μ ν : Fin 4, ContDiff ℝ (⊤ : ℕ∞) (fun z : SpacetimePt4 => g_bar z μ ν)
  hg_bar_lorentz : IsLorentzianMetric4 g_bar Set.univ
  hg_bar_sync :
    ∀ z : SpacetimePt4,
      g_bar z 0 0 = -1 ∧
      ∀ i : Fin 3, g_bar z 0 (spatialIdx4 i) = 0 ∧ g_bar z (spatialIdx4 i) 0 = 0
  hg_bar_per :
    ∀ (z : SpacetimePt4) (k : Fin 3),
      g_bar (z + (2 * P_box) • basisE4 (spatialIdx4 k)) = g_bar z
  hg_bar_near_mink :
    ∀ z : SpacetimePt4,
      ∑ μ : Fin 4, ∑ ν : Fin 4, |g_bar z μ ν - minkowskiMetric4 z μ ν| ≤ 1 / 100
  hg_bar_tip : g_bar 0 = minkowskiMetric4 0
  tipToConeMap : SpacetimePt4 → SpacetimePt4
  htipToCone_def :
    ∀ z : SpacetimePt4,
      tipToConeMap z = patchPos4 A.Z (s_tip + z 0, y_tip + tipTriadCLM3 H_tip (spatialPart4 z))
  U_sub_tip : Set SpacetimePt4
  hU_sub_def :
    U_sub_tip =
      {z : SpacetimePt4 |
        -r_u < z 0 ∧ z 0 < L_trans (spatialPart4 z) ∧
        spatialPart4 z ∈ Metric.ball (0 : Vec3) r_x}
  hU_sub_open : IsOpen U_sub_tip
  htipToCone_cd : ContDiffOn ℝ (⊤ : ℕ∞) tipToConeMap U_sub_tip
  htipToCone_inj : Set.InjOn tipToConeMap U_sub_tip
  htipToCone_maps : Set.MapsTo tipToConeMap U_sub_tip (fullOpenCone4 A.a)
  htipToCone_maps_adm :
    Set.MapsTo tipToConeMap U_sub_tip (windowAdmOpen4 W.toShrinkingVacuumEndWindow4)
  htipToCone_jac_unit : ∀ z ∈ U_sub_tip, IsUnit (jacMatrix4 tipToConeMap z).det
  hg_bar_pullback_eq :
    ∀ z ∈ U_sub_tip, g_bar z = pullbackSym2Field4 (dev.pullbackMetric Φ) tipToConeMap z
  hg_bar_vacuum_sub : SatisfiesEinsteinVacuum4 g_bar U_sub_tip
  hL_off_tip_cd : ContDiffOn ℝ (⊤ : ℕ∞) L_trans (Metric.ball (0 : Vec3) r_x \ {0})
  hL_off_tip_spacelike :
    ∀ x ∈ Metric.ball (0 : Vec3) r_x \ {0}, ∀ v : Vec3, v ≠ 0 →
      (fderiv ℝ L_trans x v) ^ 2 <
        dotProduct (fun i => v i)
          ((admSpatialBlock4 g_bar (mkSpacetimePt4 (L_trans x) x)).mulVec (fun i => v i))
  htip_ray_tend0 :
    Filter.Tendsto (fun u : ℝ => tipToConeMap (mkSpacetimePt4 u 0)) (𝓝[<] 0) (nhds 0)
  hlate_cone_cov :
    ∃ a_cone : ℝ, 0 < a_cone ∧ a_cone ≤ A.a ∧ a_cone ≤ R ∧
      fullOpenCone4 a_cone ⊆ tipToConeMap '' U_sub_tip

set_option maxHeartbeats 800000 in
/-- **Existence of the Smooth Seeley Periodic Background Near the Tip
(`exists_seeley_periodic_background_near_tip`)**. -/
theorem exists_seeley_periodic_background_near_tip {M : Type*} [TopologicalSpace M]
    (dev : VacuumDevelopment4 M) {R Λ : ℝ} (hR : 0 < R) (hΛ : (2 : ℝ) ≤ Λ)
    {Φ : SpacetimePt4 → M} (W : StrictlyOutflowingWindow4 dev R Λ Φ)
    (A : NormalGeodesicAnchorData4 dev R Λ Φ W.toShrinkingVacuumEndWindow4) :
    Nonempty (SeeleyPeriodicBackgroundData4 dev R Λ Φ W A) := by
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by norm_num) hΛ
  have hsqrtΛ_pos : 0 < Real.sqrt Λ := Real.sqrt_pos.mpr hΛ_pos
  let g4 := dev.pullbackMetric Φ
  let L := patchStopTime R A.𝒟_open A.Z
  let E_inv := patchGlobalInv4 R A.a A.𝒟_open A.Z
  obtain ⟨y_tip, hy_tip, hL_tip_pos, hEinv_shrink, htip_tend0, _, hoff_tip_lat⟩ :=
    patchGlobalInv4_unique_interior_tip dev hR hΛ W A
  obtain ⟨⟨hy_lt_ρ, hρ_lt_a, _⟩, hjet_props, ⟨_, hH_pos, hH_spec⟩⟩ :=
    exists_syncMetric_all_order_continuous_jet_at_tip dev hR hΛ W A hy_tip htip_tend0 hoff_tip_lat
  obtain ⟨hL_off_cd_y, hL_off_sp_y⟩ :=
    patchStopTime_smooth_and_strict_spacelike_off_tip dev hΛ W A hoff_tip_lat
  obtain ⟨hL_lip_y, _⟩ := patchStopTime_lipschitzOn dev hΛ W A
  obtain ⟨_, _, hbij_full⟩ := patchPos4_proper_and_global_bijOn dev hR hΛ W A
  obtain ⟨hbij_inv, _, hright_inv, _, _⟩ :=
    patchGlobalInv4_smooth_and_fderiv_bounds dev hR hΛ W A
  obtain ⟨hUadm_open, _, hvac_adm, hcd_g4, _, _, _⟩ :=
    windowAdmOpen4_props dev W.toShrinkingVacuumEndWindow4
  have hZ_adm : ∀ p ∈ A.𝒟_open,
      state20Pos (A.Z p) ∈ windowAdmOpen4 W.toShrinkingVacuumEndWindow4 :=
    fun p hp => (A.hZ_star p hp).2.1
  obtain ⟨hpos_cd, _, _, _, _, _, _, hsync_cd, _⟩ :=
    patch_smoothness_and_initial dev W.toShrinkingVacuumEndWindow4 A.a
      A.h𝒟_open A.hZ_cd A.hZ_zero hZ_adm
  let ρ_mid : ℝ := (‖y_tip‖ + A.a) / 2
  let 𝒟_closed := patchClosedSubgraphMid R A.𝒟_open A.Z ρ_mid
  let H_tip : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j => patchSyncJetExt g4 A.Z i j 0 [] (L y_tip, y_tip)
  let s_tip : ℝ := L y_tip
  let Q := tipTriadMatrix3 H_tip
  let Q_clm := tipTriadCLM3 H_tip
  let Q_inv := Qᵀ * H_tip
  obtain ⟨horth_Q, hQinv_Q, hQ_Qinv, hQ_norm⟩ := tipTriadMatrix3_props hΛ hH_pos hH_spec
  -- 1. Translated stopping-time graph `L_trans` and global clamped Lipschitz graph `L_glob`.
  let u_cut : ℝ := s_tip / 4
  have hu_cut : 0 < u_cut := div_pos hL_tip_pos (by norm_num)
  let r_dom : ℝ := min ((ρ_mid - ‖y_tip‖) / (4 * Real.sqrt Λ)) (u_cut / (16 * Λ))
  have hr_dom : 0 < r_dom :=
    lt_min (div_pos (by dsimp only [ρ_mid]; linarith [hy_lt_ρ]) (by positivity))
      (div_pos hu_cut (by positivity))
  let L_trans : Vec3 → ℝ := fun x => L (y_tip + Q_clm x) - s_tip
  have hL_trans_zero : L_trans 0 = 0 := by
    dsimp only [L_trans, s_tip]
    rw [map_zero, add_zero, sub_self]
  have hy_in_ρ : ∀ x ∈ Metric.closedBall (0 : Vec3) r_dom,
      y_tip + Q_clm x ∈ Metric.closedBall (0 : Vec3) ρ_mid := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
    have h1 : ‖y_tip + Q_clm x‖ ≤ ‖y_tip‖ + ‖Q_clm x‖ := norm_add_le _ _
    have h2 : ‖Q_clm x‖ ≤ 2 * Real.sqrt Λ * r_dom :=
      le_trans (hQ_norm x).2 (mul_le_mul_of_nonneg_left hx (by positivity))
    have h3 : r_dom ≤ (ρ_mid - ‖y_tip‖) / (4 * Real.sqrt Λ) := min_le_left _ _
    have h4 : 2 * Real.sqrt Λ * ((ρ_mid - ‖y_tip‖) / (4 * Real.sqrt Λ)) =
        (ρ_mid - ‖y_tip‖) / 2 := by
      field_simp [hsqrtΛ_pos.ne']; ring
    have hm := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt Λ)
    rw [h4] at hm
    dsimp only [ρ_mid] at hm ⊢
    linarith [h1, h2, hm, hy_lt_ρ]
  have hy_in_a : ∀ x ∈ Metric.closedBall (0 : Vec3) r_dom,
      y_tip + Q_clm x ∈ Metric.closedBall (0 : Vec3) A.a := fun x hx =>
    Metric.closedBall_subset_closedBall hρ_lt_a.le (hy_in_ρ x hx)
  have hL_trans_lip_dom :
      ∀ x₁ ∈ Metric.closedBall (0 : Vec3) r_dom,
      ∀ x₂ ∈ Metric.closedBall (0 : Vec3) r_dom,
        |L_trans x₁ - L_trans x₂| ≤ 4 * Λ * ‖x₁ - x₂‖ := by
    intro x₁ hx₁ x₂ hx₂
    have heq : L_trans x₁ - L_trans x₂ = L (y_tip + Q_clm x₁) - L (y_tip + Q_clm x₂) := by
      dsimp only [L_trans]; ring
    have hy_diff : (y_tip + Q_clm x₁) - (y_tip + Q_clm x₂) = Q_clm (x₁ - x₂) := by
      rw [add_sub_add_left_eq_sub, ← map_sub]
    rw [heq]
    calc |L (y_tip + Q_clm x₁) - L (y_tip + Q_clm x₂)|
        ≤ 2 * Real.sqrt Λ * ‖(y_tip + Q_clm x₁) - (y_tip + Q_clm x₂)‖ :=
          hL_lip_y _ (hy_in_a x₁ hx₁) _ (hy_in_a x₂ hx₂)
      _ = 2 * Real.sqrt Λ * ‖Q_clm (x₁ - x₂)‖ := by rw [hy_diff]
      _ ≤ 2 * Real.sqrt Λ * (2 * Real.sqrt Λ * ‖x₁ - x₂‖) :=
          mul_le_mul_of_nonneg_left (hQ_norm (x₁ - x₂)).2 (by positivity)
      _ = 4 * Λ * ‖x₁ - x₂‖ := by
          have hsq : Real.sqrt Λ * Real.sqrt Λ = Λ := Real.mul_self_sqrt hΛ_pos.le
          calc 2 * Real.sqrt Λ * (2 * Real.sqrt Λ * ‖x₁ - x₂‖)
              = 4 * (Real.sqrt Λ * Real.sqrt Λ) * ‖x₁ - x₂‖ := by ring
            _ = 4 * Λ * ‖x₁ - x₂‖ := by rw [hsq]
  let L_glob : Vec3 → ℝ := fun x => L_trans (clampBall3 r_dom x)
  obtain ⟨hclamp_id, hclamp_mem, hclamp_lip⟩ := clampBall3_props hr_dom
  let K : ℝ := 8 * Λ
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  have hL_glob_zero : L_glob 0 = 0 := by
    dsimp only [L_glob]
    rw [hclamp_id 0 (Metric.mem_closedBall_self hr_dom.le), hL_trans_zero]
  have hL_glob_lip : ∀ x₁ x₂ : Vec3, |L_glob x₁ - L_glob x₂| ≤ K * ‖x₁ - x₂‖ := by
    intro x₁ x₂
    calc |L_trans (clampBall3 r_dom x₁) - L_trans (clampBall3 r_dom x₂)|
        ≤ 4 * Λ * ‖clampBall3 r_dom x₁ - clampBall3 r_dom x₂‖ :=
          hL_trans_lip_dom _ (hclamp_mem x₁) _ (hclamp_mem x₂)
      _ ≤ 4 * Λ * (2 * ‖x₁ - x₂‖) :=
          mul_le_mul_of_nonneg_left (hclamp_lip x₁ x₂) (by positivity)
      _ = K * ‖x₁ - x₂‖ := by dsimp only [K]; ring
  have hL_glob_bd : ∀ x : Vec3, |L_glob x| ≤ u_cut / 2 := by
    intro x
    have h0_mem : (0 : Vec3) ∈ Metric.closedBall (0 : Vec3) r_dom :=
      Metric.mem_closedBall_self hr_dom.le
    have h1 := hL_trans_lip_dom (clampBall3 r_dom x) (hclamp_mem x) 0 h0_mem
    rw [hL_trans_zero, sub_zero, sub_zero] at h1
    have h2 : ‖clampBall3 r_dom x‖ ≤ r_dom := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hclamp_mem x
    have h3 : r_dom ≤ u_cut / (16 * Λ) := min_le_right _ _
    have h4 : 4 * Λ * (u_cut / (16 * Λ)) = u_cut / 4 := by
      field_simp [hΛ_pos.ne']; ring
    have hm := mul_le_mul_of_nonneg_left (le_trans h2 h3) (by positivity : (0 : ℝ) ≤ 4 * Λ)
    rw [h4] at hm
    linarith [h1, hm, hu_cut]
  -- 2. Pullback jet family `J_trans i j m α` along `Φ_aff (u, x) = (s_tip + u, y_tip + Q_clm x)`.
  let Φ_aff : ℝ × Vec3 → ℝ × Vec3 := fun p => (s_tip + p.1, y_tip + Q_clm p.2)
  have hΦ_aff_cd : ContDiff ℝ (⊤ : ℕ∞) Φ_aff :=
    (contDiff_const.add contDiff_fst).prodMk (contDiff_const.add (Q_clm.contDiff.comp contDiff_snd))
  let S_open : Set (ℝ × Vec3) :=
    {p : ℝ × Vec3 | -3 * u_cut < p.1 ∧ p.1 < L_glob p.2 ∧ p.2 ∈ Metric.ball (0 : Vec3) r_dom}
  let S_closed : Set (ℝ × Vec3) :=
    {p : ℝ × Vec3 | -3 * u_cut ≤ p.1 ∧ p.1 ≤ L_glob p.2 ∧ p.2 ∈ Metric.closedBall (0 : Vec3) r_dom}
  have hΦ_maps_closed : Set.MapsTo Φ_aff S_closed 𝒟_closed := by
    intro p hp
    refine ⟨hy_in_ρ p.2 hp.2.2, ?_, ?_⟩
    · have hp1 : -3 * u_cut ≤ p.1 := hp.1
      dsimp only [Φ_aff, u_cut, s_tip, L] at hp1 ⊢; linarith [hp1, hL_tip_pos]
    · have hLg : L_glob p.2 = L (y_tip + Q_clm p.2) - s_tip := by
        dsimp only [L_glob, L_trans]; rw [hclamp_id p.2 hp.2.2]
      dsimp only [Φ_aff]; linarith [hp.2.1, hLg]
  have hΦ_maps_D : Set.MapsTo Φ_aff S_open A.𝒟_open := by
    intro p hp
    have hy_ρ : y_tip + Q_clm p.2 ∈ Metric.closedBall (0 : Vec3) ρ_mid :=
      hy_in_ρ p.2 (Metric.ball_subset_closedBall hp.2.2)
    have hs_pos : 0 ≤ s_tip + p.1 := by
      have hp1 : -3 * u_cut < p.1 := hp.1
      dsimp only [u_cut, s_tip, L] at hp1 ⊢; linarith [hp1, hL_tip_pos]
    have hLg : L_glob p.2 = L (y_tip + Q_clm p.2) - s_tip := by
      dsimp only [L_glob, L_trans]
      rw [hclamp_id p.2 (Metric.ball_subset_closedBall hp.2.2)]
    have hs_lt : s_tip + p.1 < L (y_tip + Q_clm p.2) := by linarith [hp.2.1, hLg]
    obtain ⟨_, hsub_props, _⟩ :=
      all_order_syncMetric_mixed_bounds_mid dev hR hΛ W A hy_tip htip_tend0 hoff_tip_lat
    exact (hsub_props (Φ_aff p) ⟨hy_ρ, hs_pos, hs_lt⟩).1
  let J_trans (i j : Fin 3) (m : ℕ) (α : List (Fin 3)) (p : ℝ × Vec3) : ℝ :=
    chainSpatialJet3 Q (fun β => patchSyncJetExt g4 A.Z i j m β) α (Φ_aff p)
  -- Chain-rule properties of `pderivS` and `pderivY3` under `Φ_aff` on any open `O ⊆ ℝ × Vec3`.
  have hΦ_pderiv : ∀ {O O' : Set (ℝ × Vec3)}, IsOpen O → IsOpen O' →
      Set.MapsTo Φ_aff O O' →
      ∀ {g : ℝ × Vec3 → ℝ}, ContDiffOn ℝ (⊤ : ℕ∞) g O' →
      ∀ p ∈ O,
        pderivS (g ∘ Φ_aff) p = pderivS g (Φ_aff p) ∧
        ∀ k : Fin 3,
          pderivY3 k (g ∘ Φ_aff) p = ∑ ℓ : Fin 3, Q ℓ k * pderivY3 ℓ g (Φ_aff p) := by
    intro O O' _ hO' hmaps g hg p hp
    have hq : Φ_aff p ∈ O' := hmaps hp
    have hg_diff : DifferentiableAt ℝ g (Φ_aff p) :=
      (hg.contDiffAt (hO'.mem_nhds hq)).differentiableAt (by simp)
    constructor
    · have hcurve : HasDerivAt (fun τ : ℝ => Φ_aff (τ, p.2)) ((1 : ℝ), (0 : Vec3)) p.1 := by
        dsimp only [Φ_aff]
        have hd1 : HasDerivAt (fun τ : ℝ => s_tip + τ) 1 p.1 :=
          (hasDerivAt_id' p.1).const_add s_tip
        exact hd1.prodMk (hasDerivAt_const p.1 (y_tip + Q_clm p.2))
      have hch : HasDerivAt (fun τ : ℝ => g (Φ_aff (τ, p.2)))
          (fderiv ℝ g (Φ_aff p) ((1 : ℝ), (0 : Vec3))) p.1 :=
        hg_diff.hasFDerivAt.comp_hasDerivAt p.1 hcurve
      rw [← (contDiffOn_pderivS_top hO' hg).2.1 (Φ_aff p) hq] at hch
      exact hch.deriv
    · intro k
      have hf_y : HasFDerivAt (fun x : Vec3 => g (p.1 |> fun u => Φ_aff (u, x)))
          ((fderiv ℝ g (Φ_aff p)).comp
            ((ContinuousLinearMap.inr ℝ ℝ Vec3).comp Q_clm)) p.2 := by
        have h1 : HasFDerivAt (fun x : Vec3 => (s_tip + p.1, y_tip + Q_clm x))
            ((ContinuousLinearMap.inr ℝ ℝ Vec3).comp Q_clm) p.2 := by
          have ha : HasFDerivAt (fun x : Vec3 => y_tip + Q_clm x) Q_clm p.2 :=
            Q_clm.hasFDerivAt.const_add y_tip
          exact (hasFDerivAt_const (s_tip + p.1) p.2).prodMk ha
        exact hg_diff.hasFDerivAt.comp p.2 h1
      dsimp only [pderivY3, Function.comp_def]
      rw [hf_y.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
      have hQv : ((0 : ℝ), Q_clm (basisVec3 k)) =
          ∑ ℓ : Fin 3, (Q ℓ k) • ((0 : ℝ), basisVec3 ℓ) := by
        apply Prod.ext
        · simp [Prod.fst_sum]
        · apply PiLp.ext
          intro j
          rw [Prod.snd_sum, piLp_sum_apply]
          simp only [Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, basisVec3_apply_eq]
          rw [Finset.sum_eq_single j]
          · simp only [↓reduceIte, mul_one]
            rw [tipTriadCLM3_apply]
            dsimp only [Matrix.mulVec, dotProduct]
            rw [Finset.sum_eq_single k]
            · simp [basisVec3_apply_eq]; rfl
            · intro m _ hmk; simp [basisVec3_apply_eq, hmk]
            · intro hk; exact (hk (Finset.mem_univ k)).elim
          · intro ℓ _ hℓj; simp [hℓj.symm]
          · intro hj; exact (hj (Finset.mem_univ j)).elim
      rw [hQv, map_sum]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [map_smul, smul_eq_mul, ← (contDiffOn_pderivY3_top hO' hg ℓ).2.1 (Φ_aff p) hq]; rfl
  have hSopen_open : IsOpen S_open := by
    have hLc : Continuous L_glob := by
      rw [continuous_iff_continuousAt]; intro x₀
      rw [Metric.continuousAt_iff]; intro ε hε
      refine ⟨ε / K, div_pos hε hK_pos, fun x hx => ?_⟩
      rw [Real.dist_eq]; rw [dist_eq_norm] at hx
      calc |L_glob x - L_glob x₀| ≤ K * ‖x - x₀‖ := hL_glob_lip x x₀
        _ < K * (ε / K) := mul_lt_mul_of_pos_left hx hK_pos
        _ = ε := mul_div_cancel₀ ε hK_pos.ne'
    exact (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst (hLc.comp continuous_snd)).inter
        (Metric.isOpen_ball.preimage continuous_snd))
  -- Verify the 5 hypotheses of `exists_smooth_seeley_extension_of_jet_family` for each `(i, j)`.
  have hH_ext_each : ∀ i j : Fin 3,
      let U_cyl : Set (ℝ × Vec3) :=
        {p : ℝ × Vec3 | -u_cut < p.1 ∧ p.2 ∈ Metric.ball (0 : Vec3) r_dom}
      let F_ij := seeleyFullExt L_glob K u_cut (J_trans i j 0 [])
      IsOpen U_cyl ∧
      ContDiffOn ℝ (⊤ : ℕ∞) F_ij U_cyl ∧
      (∀ p : ℝ × Vec3, p.1 ≤ L_glob p.2 → F_ij p = J_trans i j 0 [] p) ∧
      (∀ (m : ℕ) (α : List (Fin 3)), ∀ p ∈ U_cyl, p.1 ≤ L_glob p.2 →
        iterTimeDeriv m (iterSpatialDeriv3 α F_ij) p = J_trans i j m α p) := by
    intro i j
    have hg_sync_cd : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => patchSyncMetric3 g4 A.Z q i j) A.𝒟_open :=
      hsync_cd i j
    have hJ0_eq_S : ∀ p ∈ S_open,
        J_trans i j 0 [] p = patchSyncMetric3 g4 A.Z (Φ_aff p) i j := by
      intro p hp
      dsimp only [J_trans, chainSpatialJet3]
      rw [(hjet_props i j 0 []).1 (Φ_aff p)
        (hΦ_maps_closed ⟨hp.1.le, hp.2.1.le, Metric.ball_subset_closedBall hp.2.2⟩)
        (hΦ_maps_D hp)]
      rfl
    have hJ0_cd : ContDiffOn ℝ (⊤ : ℕ∞) (J_trans i j 0 []) S_open :=
      (hg_sync_cd.comp hΦ_aff_cd.contDiffOn hΦ_maps_D).congr hJ0_eq_S
    -- Open derivative agreement `iterTimeDeriv m (iterSpatialDeriv3 α (J_trans i j 0 [])) = J_trans i j m α` on `S_open`.
    have hchain_sp_open : ∀ (α : List (Fin 3)) {g : ℝ × Vec3 → ℝ},
        ContDiffOn ℝ (⊤ : ℕ∞) g A.𝒟_open →
        ∀ p ∈ S_open,
          iterSpatialDeriv3 α (g ∘ Φ_aff) p =
            chainSpatialJet3 Q (fun β => iterSpatialDeriv3 β g) α (Φ_aff p) := by
      intro α; induction α with
      | nil => intro _ _ _ _; rfl
      | cons k α ih =>
          intro g hg p hp
          calc iterSpatialDeriv3 (k :: α) (g ∘ Φ_aff) p
              = iterSpatialDeriv3 α (fun q => ∑ ℓ : Fin 3, Q ℓ k * ((pderivY3 ℓ g ∘ Φ_aff) q)) p :=
                iterSpatialDeriv3_congr_open hSopen_open α
                  (fun q hq => (hΦ_pderiv hSopen_open A.h𝒟_open hΦ_maps_D hg q hq).2 k) p hp
            _ = ∑ ℓ : Fin 3, iterSpatialDeriv3 α (fun q => Q ℓ k * ((pderivY3 ℓ g ∘ Φ_aff) q)) p :=
                iterSpatialDeriv3_finset_sum_open Finset.univ hSopen_open α
                  (fun ℓ _ => contDiffOn_const.mul
                    (((contDiffOn_pderivY3_top A.h𝒟_open hg ℓ).2.2).comp
                      hΦ_aff_cd.contDiffOn hΦ_maps_D)) p hp
            _ = ∑ ℓ : Fin 3, Q ℓ k *
                  chainSpatialJet3 Q (fun β => iterSpatialDeriv3 (ℓ :: β) g) α (Φ_aff p) := by
                refine Finset.sum_congr rfl fun ℓ _ => ?_
                exact (iterSpatialDeriv3_const_mul_open hSopen_open α (Q ℓ k)
                  (((contDiffOn_pderivY3_top A.h𝒟_open hg ℓ).2.2).comp
                    hΦ_aff_cd.contDiffOn hΦ_maps_D) p hp).trans
                  (congrArg (Q ℓ k * ·)
                    (ih (contDiffOn_pderivY3_top A.h𝒟_open hg ℓ).2.2 p hp))
            _ = chainSpatialJet3 Q (fun β => iterSpatialDeriv3 β g) (k :: α) (Φ_aff p) := rfl
    have hchain_tm_open : ∀ (m : ℕ) {g : ℝ × Vec3 → ℝ},
        ContDiffOn ℝ (⊤ : ℕ∞) g A.𝒟_open →
        ∀ p ∈ S_open,
          iterTimeDeriv m (g ∘ Φ_aff) p = iterTimeDeriv m g (Φ_aff p) := by
      intro m; induction m with
      | zero => intro _ _ _ _; rfl
      | succ m ih =>
          intro g hg p hp
          calc iterTimeDeriv (m + 1) (g ∘ Φ_aff) p
              = iterTimeDeriv m (pderivS g ∘ Φ_aff) p :=
                iterTimeDeriv_congr_open hSopen_open m
                  (fun q hq => (hΦ_pderiv hSopen_open A.h𝒟_open hΦ_maps_D hg q hq).1) p hp
            _ = iterTimeDeriv m (pderivS g) (Φ_aff p) :=
                ih (contDiffOn_pderivS_top A.h𝒟_open hg).2.2 p hp
            _ = iterTimeDeriv (m + 1) g (Φ_aff p) := rfl
    have hJ_open_eq : ∀ (m : ℕ) (α : List (Fin 3)),
        ∀ p ∈ S_open,
          iterTimeDeriv m (iterSpatialDeriv3 α (J_trans i j 0 [])) p = J_trans i j m α p := by
      intro m α p hp
      have h1 : iterTimeDeriv m (iterSpatialDeriv3 α (J_trans i j 0 [])) p =
          iterSpatialDeriv3 α (iterTimeDeriv m ((fun q => patchSyncMetric3 g4 A.Z q i j) ∘ Φ_aff)) p :=
        (iterTimeDeriv_congr_open hSopen_open m
          (iterSpatialDeriv3_congr_open hSopen_open α hJ0_eq_S) p hp).trans
          (iterTimeDeriv_iterSpatialDeriv3_comm hSopen_open m α
            (hg_sync_cd.comp hΦ_aff_cd.contDiffOn hΦ_maps_D) p hp)
      have h2 : iterSpatialDeriv3 α (iterTimeDeriv m ((fun q => patchSyncMetric3 g4 A.Z q i j) ∘ Φ_aff)) p =
          chainSpatialJet3 Q
            (fun β => iterSpatialDeriv3 β (iterTimeDeriv m (fun q => patchSyncMetric3 g4 A.Z q i j)))
            α (Φ_aff p) :=
        (iterSpatialDeriv3_congr_open hSopen_open α (hchain_tm_open m hg_sync_cd) p hp).trans
          (hchain_sp_open α (contDiffOn_iterTimeDeriv_top A.h𝒟_open m hg_sync_cd) p hp)
      rw [h1, h2]
      have hq_cl : Φ_aff p ∈ 𝒟_closed :=
        hΦ_maps_closed ⟨hp.1.le, hp.2.1.le, Metric.ball_subset_closedBall hp.2.2⟩
      have hq_D : Φ_aff p ∈ A.𝒟_open := hΦ_maps_D hp
      have hch_congr : ∀ (β_list : List (Fin 3))
          (G₁ G₂ : List (Fin 3) → (ℝ × Vec3 → ℝ)),
          (∀ γ : List (Fin 3), G₁ γ (Φ_aff p) = G₂ γ (Φ_aff p)) →
          chainSpatialJet3 Q G₁ β_list (Φ_aff p) = chainSpatialJet3 Q G₂ β_list (Φ_aff p) := by
        intro β_list; induction β_list with
        | nil => intro G₁ G₂ h; exact h []
        | cons k β' ih =>
            intro G₁ G₂ h
            dsimp only [chainSpatialJet3]
            exact Finset.sum_congr rfl fun ℓ _ => by
              rw [ih (fun γ => G₁ (ℓ :: γ)) (fun γ => G₂ (ℓ :: γ)) (fun γ => h (ℓ :: γ))]
      exact hch_congr α _ _ fun γ =>
        (iterTimeDeriv_iterSpatialDeriv3_comm A.h𝒟_open m γ hg_sync_cd (Φ_aff p) hq_D).symm.trans
          ((hjet_props i j m γ).1 (Φ_aff p) hq_cl hq_D).symm
    -- Closed-set uniform bound & Lipschitzness on `S_closed`.
    have hJ_closed_bd : ∀ (m : ℕ) (α : List (Fin 3)),
        ∃ B_J L_J : ℝ, 0 ≤ B_J ∧ 0 ≤ L_J ∧
          (∀ p ∈ S_closed, |J_trans i j m α p| ≤ B_J) ∧
          (∀ p₁ ∈ S_closed, ∀ p₂ ∈ S_closed,
            |J_trans i j m α p₁ - J_trans i j m α p₂| ≤
              L_J * (|p₁.1 - p₂.1| + ‖p₁.2 - p₂.2‖)) := by
      intro m α
      have hrec : ∀ (β_list : List (Fin 3))
          (G : List (Fin 3) → (ℝ × Vec3 → ℝ)),
          (∀ γ : List (Fin 3),
            ∃ Bg Lg : ℝ, 0 ≤ Bg ∧ 0 ≤ Lg ∧
              (∀ q ∈ 𝒟_closed, |G γ q| ≤ Bg) ∧
              (∀ q₁ ∈ 𝒟_closed, ∀ q₂ ∈ 𝒟_closed,
                |G γ q₁ - G γ q₂| ≤ Lg * (|q₁.1 - q₂.1| + ‖q₁.2 - q₂.2‖))) →
          ∃ B_out L_out : ℝ, 0 ≤ B_out ∧ 0 ≤ L_out ∧
            (∀ q ∈ 𝒟_closed, |chainSpatialJet3 Q G β_list q| ≤ B_out) ∧
            (∀ q₁ ∈ 𝒟_closed, ∀ q₂ ∈ 𝒟_closed,
              |chainSpatialJet3 Q G β_list q₁ - chainSpatialJet3 Q G β_list q₂| ≤
                L_out * (|q₁.1 - q₂.1| + ‖q₁.2 - q₂.2‖)) := by
        intro β_list; induction β_list with
        | nil =>
            intro G hG
            exact hG []
        | cons k β' ih =>
            intro G hG
            obtain ⟨B_max, hBm_nn, hBm⟩ :=
              exists_uniform_bound_on_finset (Finset.univ : Finset (Fin 3))
                (P := fun ℓ b_val => ∀ q ∈ 𝒟_closed,
                  |chainSpatialJet3 Q (fun γ => G (ℓ :: γ)) β' q| ≤ b_val)
                (fun _ _ _ _ hle hP q hq => le_trans (hP q hq) hle)
                (fun ℓ _ => by
                  obtain ⟨Bℓ, _, hBℓ_nn, _, hBℓ, _⟩ :=
                    ih (fun γ => G (ℓ :: γ)) (fun γ => hG (ℓ :: γ))
                  exact ⟨Bℓ, hBℓ_nn, hBℓ⟩)
            obtain ⟨L_max, hLm_nn, hLm⟩ :=
              exists_uniform_bound_on_finset (Finset.univ : Finset (Fin 3))
                (P := fun ℓ l_val => ∀ q₁ ∈ 𝒟_closed, ∀ q₂ ∈ 𝒟_closed,
                  |chainSpatialJet3 Q (fun γ => G (ℓ :: γ)) β' q₁ -
                    chainSpatialJet3 Q (fun γ => G (ℓ :: γ)) β' q₂| ≤
                    l_val * (|q₁.1 - q₂.1| + ‖q₁.2 - q₂.2‖))
                (fun _ _ _ _ hle hP q₁ hq₁ q₂ hq₂ =>
                  le_trans (hP q₁ hq₁ q₂ hq₂) (mul_le_mul_of_nonneg_right hle (by positivity)))
                (fun ℓ _ => by
                  obtain ⟨_, Lℓ, _, hLℓ_nn, _, hLℓ⟩ :=
                    ih (fun γ => G (ℓ :: γ)) (fun γ => hG (ℓ :: γ))
                  exact ⟨Lℓ, hLℓ_nn, hLℓ⟩)
            let Q_sum : ℝ := ∑ ℓ : Fin 3, |Q ℓ k|
            refine ⟨Q_sum * B_max, Q_sum * L_max,
              by dsimp only [Q_sum]; positivity,
              by dsimp only [Q_sum]; positivity,
              fun q hq => ?_, fun q₁ hq₁ q₂ hq₂ => ?_⟩
            · dsimp only [chainSpatialJet3, Q_sum]
              rw [Finset.sum_mul]
              refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun ℓ _ => ?_)
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (hBm ℓ (Finset.mem_univ _) q hq) (abs_nonneg _)
            · dsimp only [chainSpatialJet3, Q_sum]
              rw [← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_mul]
              refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun ℓ _ => ?_)
              rw [← mul_sub, abs_mul, mul_assoc]
              exact mul_le_mul_of_nonneg_left (hLm ℓ (Finset.mem_univ _) q₁ hq₁ q₂ hq₂)
                (abs_nonneg _)
      obtain ⟨B_out, L_out, hB_nn, hL_nn, hB_q, hL_q⟩ :=
        hrec α (fun γ => patchSyncJetExt g4 A.Z i j m γ) fun γ => by
          obtain ⟨Bγ, Lγ, hBγ, hLγ, h1, h2, _⟩ := (hjet_props i j m γ).2.2.1
          exact ⟨Bγ, Lγ, hBγ, hLγ, h1, h2⟩
      refine ⟨B_out, L_out * (2 * Real.sqrt Λ + 1), hB_nn, by positivity,
        fun p hp => hB_q (Φ_aff p) (hΦ_maps_closed hp),
        fun p₁ hp₁ p₂ hp₂ => ?_⟩
      have h1 := hL_q (Φ_aff p₁) (hΦ_maps_closed hp₁) (Φ_aff p₂) (hΦ_maps_closed hp₂)
      have hfst : |(Φ_aff p₁).1 - (Φ_aff p₂).1| = |p₁.1 - p₂.1| := by
        dsimp only [Φ_aff]; congr 1; ring
      have hsnd : ‖(Φ_aff p₁).2 - (Φ_aff p₂).2‖ ≤ 2 * Real.sqrt Λ * ‖p₁.2 - p₂.2‖ := by
        have heq : (Φ_aff p₁).2 - (Φ_aff p₂).2 = Q_clm (p₁.2 - p₂.2) := by
          dsimp only [Φ_aff]; rw [add_sub_add_left_eq_sub, ← map_sub]
        rw [heq]; exact (hQ_norm (p₁.2 - p₂.2)).2
      rw [hfst] at h1
      calc |J_trans i j m α p₁ - J_trans i j m α p₂|
          ≤ L_out * (|p₁.1 - p₂.1| + 2 * Real.sqrt Λ * ‖p₁.2 - p₂.2‖) :=
            le_trans h1 (mul_le_mul_of_nonneg_left (by linarith [hsnd]) hL_nn)
        _ ≤ (L_out * (2 * Real.sqrt Λ + 1)) * (|p₁.1 - p₂.1| + ‖p₁.2 - p₂.2‖) := by
            have h2s : 0 ≤ |p₁.1 - p₂.1| := abs_nonneg _
            have h2n : 0 ≤ ‖p₁.2 - p₂.2‖ := norm_nonneg _
            rw [mul_assoc L_out]
            refine mul_le_mul_of_nonneg_left ?_ hL_nn
            nlinarith [hsqrtΛ_pos, h2s, h2n]
    -- Vertical FTC on `S_closed`.
    have hJ_vert_ftc : ∀ (m : ℕ) (α : List (Fin 3)) (x : Vec3),
        x ∈ Metric.closedBall (0 : Vec3) r_dom →
        ∀ u₁ u₂ : ℝ, -3 * u_cut ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ L_glob x →
          IntervalIntegrable (fun τ => J_trans i j (m + 1) α (τ, x)) volume u₁ u₂ ∧
          J_trans i j m α (u₂, x) - J_trans i j m α (u₁, x) =
            ∫ τ in u₁..u₂, J_trans i j (m + 1) α (τ, x) := by
      intro m α x hx u₁ u₂ hu₁ hu12 hu₂
      let y := y_tip + Q_clm x
      have hy_ρ : y ∈ Metric.closedBall (0 : Vec3) ρ_mid := hy_in_ρ x hx
      have hs₁_nn : 0 ≤ s_tip + u₁ := by dsimp only [u_cut, s_tip, L] at hu₁ ⊢; linarith [hu₁, hL_tip_pos]
      have hs₂_le : s_tip + u₂ ≤ L y := by
        have hLg : L_glob x = L y - s_tip := by
          dsimp only [L_glob, L_trans, y]; rw [hclamp_id x hx]
        linarith [hu₂, hLg]
      have hrec_v : ∀ (β_list : List (Fin 3))
          (G₀ G₁ : List (Fin 3) → (ℝ × Vec3 → ℝ)),
          (∀ γ : List (Fin 3),
            IntervalIntegrable (fun τ => G₁ γ (s_tip + τ, y)) volume u₁ u₂ ∧
            G₀ γ (s_tip + u₂, y) - G₀ γ (s_tip + u₁, y) =
              ∫ τ in u₁..u₂, G₁ γ (s_tip + τ, y)) →
          IntervalIntegrable (fun τ => chainSpatialJet3 Q G₁ β_list (s_tip + τ, y)) volume u₁ u₂ ∧
          chainSpatialJet3 Q G₀ β_list (s_tip + u₂, y) -
              chainSpatialJet3 Q G₀ β_list (s_tip + u₁, y) =
            ∫ τ in u₁..u₂, chainSpatialJet3 Q G₁ β_list (s_tip + τ, y) := by
        intro β_list; induction β_list with
        | nil => intro G₀ G₁ h; exact h []
        | cons k β' ih =>
            intro G₀ G₁ h
            have hℓ_all : ∀ ℓ : Fin 3,
                IntervalIntegrable
                  (fun τ => Q ℓ k * chainSpatialJet3 Q (fun γ => G₁ (ℓ :: γ)) β' (s_tip + τ, y))
                  volume u₁ u₂ ∧
                Q ℓ k * chainSpatialJet3 Q (fun γ => G₀ (ℓ :: γ)) β' (s_tip + u₂, y) -
                  Q ℓ k * chainSpatialJet3 Q (fun γ => G₀ (ℓ :: γ)) β' (s_tip + u₁, y) =
                  ∫ τ in u₁..u₂,
                    Q ℓ k * chainSpatialJet3 Q (fun γ => G₁ (ℓ :: γ)) β' (s_tip + τ, y) := by
              intro ℓ
              obtain ⟨hi_ℓ, heq_ℓ⟩ := ih (fun γ => G₀ (ℓ :: γ)) (fun γ => G₁ (ℓ :: γ))
                (fun γ => h (ℓ :: γ))
              refine ⟨hi_ℓ.const_mul (Q ℓ k), ?_⟩
              rw [← mul_sub, heq_ℓ, ← intervalIntegral.integral_const_mul]
            refine ⟨IntervalIntegrable.sum Finset.univ fun ℓ _ => (hℓ_all ℓ).1, ?_⟩
            dsimp only [chainSpatialJet3]
            rw [← Finset.sum_sub_distrib,
              intervalIntegral.integral_finsetSum fun ℓ _ => (hℓ_all ℓ).1]
            exact Finset.sum_congr rfl fun ℓ _ => (hℓ_all ℓ).2
      refine hrec_v α (fun γ => patchSyncJetExt g4 A.Z i j m γ)
        (fun γ => patchSyncJetExt g4 A.Z i j (m + 1) γ) fun γ => ?_
      obtain ⟨_, hftc_s⟩ := (hjet_props i j m γ).2.2.2.1 y hy_ρ
        (s_tip + u₁) (s_tip + u₂) hs₁_nn (by linarith [hu12]) hs₂_le
      have hcomp := intervalIntegral.integral_comp_add_left
        (fun s => patchSyncJetExt g4 A.Z i j (m + 1) γ (s, y)) s_tip (a := u₁) (b := u₂)
      have hint_u : IntervalIntegrable
          (fun τ => patchSyncJetExt g4 A.Z i j (m + 1) γ (s_tip + τ, y)) volume u₁ u₂ := by
        obtain ⟨_, _, _, _, _, _, hcont_γ⟩ := (hjet_props i j (m + 1) γ).2.2.1
        refine (hcont_γ.comp ((continuousOn_const.add continuousOn_id).prodMk continuousOn_const)
          fun τ hτ => ⟨hy_ρ, ?_, ?_⟩).intervalIntegrable_of_Icc hu12
        · dsimp only [Pi.add_apply, id_eq]; linarith [hs₁_nn, hτ.1]
        · dsimp only [Pi.add_apply, id_eq]; linarith [hs₂_le, hτ.2]
      exact ⟨hint_u, by rw [hcomp]; exact hftc_s⟩
    -- Horizontal FTC on `S_closed`.
    have hJ_horiz_ftc : ∀ (m : ℕ) (α : List (Fin 3)) (u : ℝ) (x₁ x₂ : Vec3),
        -3 * u_cut ≤ u →
        x₁ ∈ Metric.closedBall (0 : Vec3) r_dom →
        x₂ ∈ Metric.closedBall (0 : Vec3) r_dom →
        (∀ θ ∈ Icc (0 : ℝ) 1, u ≤ L_glob ((1 - θ) • x₁ + θ • x₂)) →
          J_trans i j m α (u, x₂) - J_trans i j m α (u, x₁) =
            ∫ θ in (0 : ℝ)..1,
              ∑ k : Fin 3, (x₂ k - x₁ k) *
                J_trans i j m (α ++ [k]) (u, (1 - θ) • x₁ + θ • x₂) := by
      intro m α u x₁ x₂ hu hx₁ hx₂ hseg
      let s := s_tip + u
      have hs_nn : 0 ≤ s := by dsimp only [s, u_cut, s_tip, L] at hu ⊢; linarith [hu, hL_tip_pos]
      let y₁ := y_tip + Q_clm x₁
      let y₂ := y_tip + Q_clm x₂
      have hy₁_ρ : y₁ ∈ Metric.closedBall (0 : Vec3) ρ_mid := hy_in_ρ x₁ hx₁
      have hy₂_ρ : y₂ ∈ Metric.closedBall (0 : Vec3) ρ_mid := hy_in_ρ x₂ hx₂
      have hy_seg_eq : ∀ θ : ℝ,
          (1 - θ) • y₁ + θ • y₂ = y_tip + Q_clm ((1 - θ) • x₁ + θ • x₂) := by
        intro θ
        dsimp only [y₁, y₂]
        rw [map_add, map_smul, map_smul, smul_add, smul_add]
        have h1 : (1 - θ) • y_tip + θ • y_tip = y_tip := by
          rw [← add_smul]; ring_nf; exact one_smul ℝ y_tip
        calc (1 - θ) • y_tip + (1 - θ) • Q_clm x₁ + (θ • y_tip + θ • Q_clm x₂)
            = ((1 - θ) • y_tip + θ • y_tip) + ((1 - θ) • Q_clm x₁ + θ • Q_clm x₂) := by abel
          _ = y_tip + ((1 - θ) • Q_clm x₁ + θ • Q_clm x₂) := by rw [h1]
      have hx_seg_cl : ∀ θ ∈ Icc (0 : ℝ) 1,
          (1 - θ) • x₁ + θ • x₂ ∈ Metric.closedBall (0 : Vec3) r_dom := by
        intro θ hθ
        exact (convex_closedBall (0 : Vec3) r_dom) hx₁ hx₂ (by linarith [hθ.2]) hθ.1
          (by ring)
      have hs_seg_le : ∀ θ ∈ Icc (0 : ℝ) 1, s ≤ L ((1 - θ) • y₁ + θ • y₂) := by
        intro θ hθ
        rw [hy_seg_eq θ]
        have h1 := hseg θ hθ
        have hLg : L_glob ((1 - θ) • x₁ + θ • x₂) =
            L (y_tip + Q_clm ((1 - θ) • x₁ + θ • x₂)) - s_tip := by
          dsimp only [L_glob, L_trans]
          rw [hclamp_id _ (hx_seg_cl θ hθ)]
        dsimp only [s]; linarith [h1, hLg]
      -- Direct induction on `α` for horizontal FTC of `chainSpatialJet3 Q`.
      have hch_h : ∀ (β_list : List (Fin 3))
          (G : List (Fin 3) → (ℝ × Vec3 → ℝ)),
          (∀ γ : List (Fin 3), ContinuousOn (G γ) 𝒟_closed) →
          (∀ γ : List (Fin 3),
            G γ (s, y₂) - G γ (s, y₁) =
              ∫ θ in (0 : ℝ)..1,
                ∑ r : Fin 3, (y₂ r - y₁ r) *
                  G (γ ++ [r]) (s, (1 - θ) • y₁ + θ • y₂)) →
          (∀ r : Fin 3,
            ContinuousOn
              (fun θ : ℝ =>
                chainSpatialJet3 Q (fun γ => G (γ ++ [r])) β_list
                  (s, (1 - θ) • y₁ + θ • y₂))
              (Icc (0 : ℝ) 1)) ∧
          chainSpatialJet3 Q G β_list (s, y₂) -
              chainSpatialJet3 Q G β_list (s, y₁) =
            ∫ θ in (0 : ℝ)..1,
              ∑ r : Fin 3, (y₂ r - y₁ r) *
                chainSpatialJet3 Q (fun γ => G (γ ++ [r])) β_list
                  (s, (1 - θ) • y₁ + θ • y₂) := by
        intro β_list; induction β_list with
        | nil =>
            intro G hG_cont hG_ftc
            refine ⟨fun r => ?_, hG_ftc []⟩
            dsimp only [chainSpatialJet3]
            refine (hG_cont [r]).comp
              (continuousOn_const.prodMk
                (((continuousOn_const.sub continuousOn_id).smul continuousOn_const).add
                  (continuousOn_id.smul continuousOn_const)))
              fun θ hθ => ⟨?_, hs_nn, hs_seg_le θ hθ⟩
            rw [hy_seg_eq θ]
            exact hy_in_ρ _ (hx_seg_cl θ hθ)
        | cons k β' ih =>
            intro G hG_cont hG_ftc
            have hℓ := fun ℓ : Fin 3 =>
              ih (fun γ => G (ℓ :: γ)) (fun γ => hG_cont (ℓ :: γ))
                (fun γ => hG_ftc (ℓ :: γ))
            have hcont_r : ∀ r : Fin 3,
                ContinuousOn
                  (fun θ : ℝ =>
                    chainSpatialJet3 Q (fun γ => G (γ ++ [r])) (k :: β')
                      (s, (1 - θ) • y₁ + θ • y₂))
                  (Icc (0 : ℝ) 1) := by
              intro r
              dsimp only [chainSpatialJet3, List.cons_append]
              exact continuousOn_finset_sum_real Finset.univ fun ℓ _ =>
                continuousOn_const.mul ((hℓ ℓ).1 r)
            refine ⟨hcont_r, ?_⟩
            dsimp only [chainSpatialJet3, List.cons_append]
            rw [← Finset.sum_sub_distrib]
            have hsum_eq :
                ∑ ℓ : Fin 3,
                  (Q ℓ k * chainSpatialJet3 Q (fun β => G (ℓ :: β)) β' (s, y₂) -
                    Q ℓ k * chainSpatialJet3 Q (fun β => G (ℓ :: β)) β' (s, y₁)) =
                ∑ ℓ : Fin 3,
                  ∫ θ in (0 : ℝ)..1,
                    Q ℓ k *
                      ∑ r : Fin 3, (y₂ r - y₁ r) *
                        chainSpatialJet3 Q (fun γ => G (ℓ :: (γ ++ [r]))) β'
                          (s, (1 - θ) • y₁ + θ • y₂) := by
              refine Finset.sum_congr rfl fun ℓ _ => ?_
              rw [← mul_sub, (hℓ ℓ).2, ← intervalIntegral.integral_const_mul]
            have hint_ℓ : ∀ ℓ ∈ (Finset.univ : Finset (Fin 3)),
                IntervalIntegrable
                  (fun θ : ℝ =>
                    Q ℓ k *
                      ∑ r : Fin 3, (y₂ r - y₁ r) *
                        chainSpatialJet3 Q (fun γ => G (ℓ :: (γ ++ [r]))) β'
                          (s, (1 - θ) • y₁ + θ • y₂))
                  volume (0 : ℝ) 1 := fun ℓ _ => by
              have hc_sum : ContinuousOn
                  (fun θ : ℝ => ∑ r : Fin 3, (y₂ r - y₁ r) *
                    chainSpatialJet3 Q (fun γ => G (ℓ :: (γ ++ [r]))) β'
                      (s, (1 - θ) • y₁ + θ • y₂))
                  (Icc (0 : ℝ) 1) :=
                continuousOn_finset_sum_real Finset.univ fun r _ =>
                  (continuousOn_const : ContinuousOn (fun _ : ℝ => y₂ r - y₁ r) (Icc (0 : ℝ) 1)).mul
                    ((hℓ ℓ).1 r)
              have hc_full : ContinuousOn
                  (fun θ : ℝ => Q ℓ k * ∑ r : Fin 3, (y₂ r - y₁ r) *
                    chainSpatialJet3 Q (fun γ => G (ℓ :: (γ ++ [r]))) β'
                      (s, (1 - θ) • y₁ + θ • y₂))
                  (Icc (0 : ℝ) 1) :=
                (continuousOn_const : ContinuousOn (fun _ : ℝ => Q ℓ k) (Icc (0 : ℝ) 1)).mul hc_sum
              exact hc_full.intervalIntegrable_of_Icc zero_le_one
            rw [hsum_eq, ← intervalIntegral.integral_finsetSum hint_ℓ]
            refine intervalIntegral.integral_congr fun θ _ => ?_
            simp only [Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun ℓ _ => by ring
      obtain ⟨_, hmain_h⟩ := hch_h α (fun γ => patchSyncJetExt g4 A.Z i j m γ)
        (fun γ => (hjet_props i j m γ).2.2.1.choose_spec.choose_spec.2.2.2.2)
        (fun γ => (hjet_props i j m γ).2.2.2.2 s y₁ y₂ hs_nn hy₁_ρ hy₂_ρ hs_seg_le)
      dsimp only [J_trans, Φ_aff, s]
      change chainSpatialJet3 Q (fun β => patchSyncJetExt g4 A.Z i j m β) α (s, y₂) -
        chainSpatialJet3 Q (fun β => patchSyncJetExt g4 A.Z i j m β) α (s, y₁) = _
      rw [hmain_h]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      rw [hy_seg_eq θ]
      have hy_diff_r : ∀ r : Fin 3,
          y₂ r - y₁ r = ∑ k : Fin 3, Q r k * (x₂ k - x₁ k) := by
        intro r
        have hd : y₂ - y₁ = Q_clm (x₂ - x₁) := by
          dsimp only [y₁, y₂]; rw [add_sub_add_left_eq_sub, ← map_sub]
        have hdr : y₂ r - y₁ r = (Q_clm (x₂ - x₁)) r := congrArg (fun v : Vec3 => v r) hd
        rw [hdr, tipTriadCLM3_apply]
        dsimp only [Matrix.mulVec, dotProduct]
        exact Finset.sum_congr rfl fun k _ => rfl
      simp_rw [hy_diff_r, chainSpatialJet3_append_singleton, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun r _ => by ring
    exact exists_smooth_seeley_extension_of_jet_family
      (by positivity : (0 : ℝ) ≤ u_cut / 2) hK_pos hu_cut hr_dom
      hL_glob_bd hL_glob_lip (fun x _ => hL_glob_bd x)
      hJ0_cd hJ_open_eq hJ_closed_bd hJ_vert_ftc hJ_horiz_ftc
  -- 3. Symmetrize, conjugate by `Q` (`h_ext = Qᵀ H_sym Q`), cut off near `(0, 0)`, and periodize.
  let U_cyl : Set (ℝ × Vec3) :=
    {p : ℝ × Vec3 | -u_cut < p.1 ∧ p.2 ∈ Metric.ball (0 : Vec3) r_dom}
  have hUcyl_open : IsOpen U_cyl := (hH_ext_each 0 0).1
  let H_raw (i j : Fin 3) : ℝ × Vec3 → ℝ :=
    seeleyFullExt L_glob K u_cut (J_trans i j 0 [])
  let H_sym (i j : Fin 3) (p : ℝ × Vec3) : ℝ :=
    (H_raw i j p + H_raw j i p) / 2
  let h_ext (A_idx B_idx : Fin 3) (p : ℝ × Vec3) : ℝ :=
    ∑ i : Fin 3, ∑ j : Fin 3, Q i A_idx * H_sym i j p * Q j B_idx
  have hh_ext_cd : ∀ A_idx B_idx : Fin 3, ContDiffOn ℝ (⊤ : ℕ∞) (h_ext A_idx B_idx) U_cyl := by
    intro A_idx B_idx
    refine ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_
    have hsym_cd : ContDiffOn ℝ (⊤ : ℕ∞) (H_sym i j) U_cyl :=
      (((hH_ext_each i j).2.1.add (hH_ext_each j i).2.1).div_const 2)
    exact (contDiffOn_const.mul hsym_cd).mul contDiffOn_const
  have hh_ext_symm : ∀ (A_idx B_idx : Fin 3) (p : ℝ × Vec3),
      h_ext A_idx B_idx p = h_ext B_idx A_idx p := by
    intro A_idx B_idx p
    dsimp only [h_ext, H_sym]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have h0_in_Ucyl : ((0 : ℝ), (0 : Vec3)) ∈ U_cyl :=
    ⟨by linarith [hu_cut], Metric.mem_ball_self hr_dom⟩
  have hh_ext_tip : ∀ A_idx B_idx : Fin 3,
      h_ext A_idx B_idx ((0 : ℝ), (0 : Vec3)) = if A_idx = B_idx then 1 else 0 := by
    intro A_idx B_idx
    have hH_tip_ij : ∀ i j : Fin 3, H_sym i j ((0 : ℝ), (0 : Vec3)) = H_tip i j := by
      intro i j
      have h0_le : (0 : ℝ) ≤ L_glob 0 := by rw [hL_glob_zero]
      have hij : H_raw i j (0, 0) = H_tip i j := by
        dsimp only [H_raw]
        rw [(hH_ext_each i j).2.2.1 (0, 0) h0_le]
        dsimp only [J_trans, chainSpatialJet3, Φ_aff, H_tip, s_tip]
        simp
      have hji : H_raw j i (0, 0) = H_tip i j := by
        dsimp only [H_raw]
        rw [(hH_ext_each j i).2.2.1 (0, 0) h0_le]
        dsimp only [J_trans, chainSpatialJet3, Φ_aff, H_tip, s_tip]
        simp only [add_zero, map_zero, Matrix.of_apply]
        exact (hjet_props j i 0 []).2.1 (L y_tip, y_tip)
          ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hy_lt_ρ.le,
            hL_tip_pos.le, le_rfl⟩
      dsimp only [H_sym]; rw [hij, hji]; ring
    have hmat_entry := congrFun (congrFun horth_Q A_idx) B_idx
    dsimp only [h_ext]
    simp_rw [hH_tip_ij]
    rw [Matrix.mul_assoc] at hmat_entry
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
      Finset.mul_sum] at hmat_entry
    rw [← hmat_entry]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  -- Choose `r_u > 0` so `h_ext` is within `1 / 100` of `I` on `dist p (0, 0) < 6 * r_u`.
  have hsum_cont0 : ContinuousAt
      (fun p : ℝ × Vec3 =>
        ∑ A_idx : Fin 3, ∑ B_idx : Fin 3,
          |h_ext A_idx B_idx p - (if A_idx = B_idx then 1 else 0)|)
      ((0 : ℝ), (0 : Vec3)) := by
    refine tendsto_finsetSum _ fun A_idx _ => tendsto_finsetSum _ fun B_idx _ => ?_
    exact (((hh_ext_cd A_idx B_idx).contDiffAt
      (hUcyl_open.mem_nhds h0_in_Ucyl)).continuousAt.sub continuousAt_const).abs
  have hsum_val0 :
      (∑ A_idx : Fin 3, ∑ B_idx : Fin 3,
        |h_ext A_idx B_idx ((0 : ℝ), (0 : Vec3)) - (if A_idx = B_idx then 1 else 0)|) = 0 := by
    simp [hh_ext_tip]
  have hev_near : ∀ᶠ p in nhds ((0 : ℝ), (0 : Vec3)),
      (∑ A_idx : Fin 3, ∑ B_idx : Fin 3,
        |h_ext A_idx B_idx p - (if A_idx = B_idx then 1 else 0)|) < 1 / 100 := by
    have ht := hsum_cont0.tendsto
    rw [hsum_val0, Metric.tendsto_nhds] at ht
    filter_upwards [ht (1 / 100) (by norm_num)] with p hp
    rw [Real.dist_eq, sub_zero] at hp
    exact lt_of_le_of_lt (le_abs_self _) hp
  rw [Metric.eventually_nhds_iff] at hev_near
  obtain ⟨δ_near, hδ_near_pos, hδ_near⟩ := hev_near
  let r_u : ℝ := (min (min u_cut r_dom) δ_near) / 8
  have hru_pos : 0 < r_u :=
    div_pos (lt_min (lt_min hu_cut hr_dom) hδ_near_pos) (by norm_num)
  let r_x : ℝ := min r_u (r_u / (32 * Λ))
  have hrx_pos : 0 < r_x := lt_min hru_pos (div_pos hru_pos (by positivity))
  have hrx_le_ru : r_x ≤ r_u := min_le_left _ _
  let P_box : ℝ := 4 * r_x
  have hbox6_in_near : ∀ p : ℝ × Vec3,
      |p.1| < 3 * r_u → (∀ k : Fin 3, |p.2 k| < 3 * r_x) →
      p ∈ U_cyl ∧ dist p ((0 : ℝ), (0 : Vec3)) < δ_near := by
    intro p hu hx
    have h6ru_lt : 6 * r_u < min (min u_cut r_dom) δ_near := by
      dsimp only [r_u]
      have hm : 0 < min (min u_cut r_dom) δ_near := lt_min (lt_min hu_cut hr_dom) hδ_near_pos
      linarith
    have hx_norm : ‖p.2‖ < 6 * r_u := by
      have hsq : ‖p.2‖ ^ 2 < (6 * r_u) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hEach : ∀ k : Fin 3, ‖p.2 k‖ ^ 2 < (3 * r_u) ^ 2 := by
          intro k
          rw [Real.norm_eq_abs]
          have hk_lt : |p.2 k| < 3 * r_u := lt_of_lt_of_le (hx k) (by linarith [hrx_le_ru])
          nlinarith [abs_nonneg (p.2 k), hk_lt, hru_pos]
        simp only [Fin.sum_univ_three]
        nlinarith [hEach 0, hEach 1, hEach 2, hru_pos]
      nlinarith [norm_nonneg p.2, hru_pos, hsq]
    have hdist0 : dist p ((0 : ℝ), (0 : Vec3)) < 6 * r_u := by
      rw [Prod.dist_eq, Real.dist_eq, dist_zero_right, sub_zero]
      exact max_lt (by linarith [hu, hru_pos]) hx_norm
    refine ⟨⟨?_, ?_⟩, lt_of_lt_of_le hdist0 (le_trans h6ru_lt.le (min_le_right _ _))⟩
    · have h1 : 6 * r_u < u_cut :=
        lt_of_lt_of_le h6ru_lt (le_trans (min_le_left _ _) (min_le_left _ _))
      linarith [(abs_lt.mp hu).1, h1, hru_pos]
    · rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_lt_of_le hx_norm
        (le_trans h6ru_lt.le (le_trans (min_le_left _ _) (min_le_right _ _)))
  -- Localized box deviation `δh_loc` and periodized spatial metric `h3_per`.
  obtain ⟨hbox_cd, hbox_01, hbox_one, hbox_0u, hbox_0x⟩ := boxCutoff4_props hru_pos hrx_pos
  let W_box_open : Set (ℝ × Vec3) :=
    {p : ℝ × Vec3 | |p.1| < 3 * r_u ∧ ∀ k : Fin 3, |p.2 k| < 3 * r_x}
  have hWbox_open : IsOpen W_box_open := by
    have hu_o : IsOpen {p : ℝ × Vec3 | |p.1| < 3 * r_u} :=
      isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
    have hx_o : ∀ k : Fin 3, IsOpen {p : ℝ × Vec3 | |p.2 k| < 3 * r_x} := fun k =>
      isOpen_lt (continuous_abs.comp ((EuclideanSpace.proj k).continuous.comp continuous_snd))
        continuous_const
    have heq_W : W_box_open =
        {p : ℝ × Vec3 | |p.1| < 3 * r_u} ∩
          ({p : ℝ × Vec3 | |p.2 0| < 3 * r_x} ∩
            ({p : ℝ × Vec3 | |p.2 1| < 3 * r_x} ∩ {p : ℝ × Vec3 | |p.2 2| < 3 * r_x})) := by
      ext p
      simp only [W_box_open, Set.mem_ofPred_eq, Set.mem_inter_iff]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2 0, h2 1, h2 2⟩,
        fun ⟨h1, h0, h1', h2'⟩ => ⟨h1, fun k => by fin_cases k <;> assumption⟩⟩
    rw [heq_W]
    exact hu_o.inter ((hx_o 0).inter ((hx_o 1).inter (hx_o 2)))
  let δh_loc (A_idx B_idx : Fin 3) (p : ℝ × Vec3) : ℝ :=
    open scoped Classical in
    if p ∈ W_box_open then
      boxCutoff4 r_u r_x p * (h_ext A_idx B_idx p - (if A_idx = B_idx then 1 else 0))
    else 0
  have hδh_loc_props : ∀ A_idx B_idx : Fin 3,
      ContDiff ℝ (⊤ : ℕ∞) (δh_loc A_idx B_idx) ∧
      (∀ (p : ℝ × Vec3) (k : Fin 3), 2 * r_x ≤ |p.2 k| → δh_loc A_idx B_idx p = 0) := by
    intro A_idx B_idx
    have hsupp_x : ∀ (p : ℝ × Vec3) (k : Fin 3), 2 * r_x ≤ |p.2 k| → δh_loc A_idx B_idx p = 0 := by
      intro p k hk
      dsimp only [δh_loc]
      by_cases hp : p ∈ W_box_open
      · rw [ite_eq_left_iff.mpr fun h => (h hp).elim, hbox_0x p k hk, zero_mul]
      · exact ite_eq_right_iff.mpr fun h => (hp h).elim
    have hsupp_u : ∀ p : ℝ × Vec3, 2 * r_u ≤ |p.1| → δh_loc A_idx B_idx p = 0 := by
      intro p hu
      dsimp only [δh_loc]
      by_cases hp : p ∈ W_box_open
      · rw [ite_eq_left_iff.mpr fun h => (h hp).elim, hbox_0u p hu, zero_mul]
      · exact ite_eq_right_iff.mpr fun h => (hp h).elim
    refine ⟨contDiff_iff_contDiffAt.mpr fun p₀ => ?_, hsupp_x⟩
    by_cases hp₀_W : p₀ ∈ W_box_open
    · have hW_sub : W_box_open ⊆ U_cyl := fun p hp => (hbox6_in_near p hp.1 hp.2).1
      have hprod_cd : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun p => boxCutoff4 r_u r_x p *
            (h_ext A_idx B_idx p - (if A_idx = B_idx then 1 else 0))) W_box_open :=
        hbox_cd.contDiffOn.mul (((hh_ext_cd A_idx B_idx).mono hW_sub).sub contDiffOn_const)
      have hev : δh_loc A_idx B_idx =ᶠ[nhds p₀]
          fun p => boxCutoff4 r_u r_x p *
            (h_ext A_idx B_idx p - (if A_idx = B_idx then 1 else 0)) := by
        filter_upwards [hWbox_open.mem_nhds hp₀_W] with p hp
        dsimp only [δh_loc]
        exact ite_eq_left_iff.mpr fun h => (h hp).elim
      exact (hprod_cd.contDiffAt (hWbox_open.mem_nhds hp₀_W)).congr_of_eventuallyEq hev
    · have hnot : 3 * r_u ≤ |p₀.1| ∨ ∃ k : Fin 3, 3 * r_x ≤ |p₀.2 k| := by
        change ¬ (|p₀.1| < 3 * r_u ∧ ∀ k : Fin 3, |p₀.2 k| < 3 * r_x) at hp₀_W
        rcases not_and_or.mp hp₀_W with hu_big | hk_big
        · left; exact le_of_not_gt hu_big
        · right; push Not at hk_big; exact hk_big
      rcases hnot with hu_big | ⟨k₀, hk_big⟩
      · have ho : IsOpen {p : ℝ × Vec3 | 2 * r_u < |p.1|} :=
          isOpen_lt continuous_const (continuous_abs.comp continuous_fst)
        have hev0 : δh_loc A_idx B_idx =ᶠ[nhds p₀] fun _ => (0 : ℝ) := by
          filter_upwards [ho.mem_nhds (by change 2 * r_u < |p₀.1|; linarith [hu_big, hru_pos])]
            with p hp
          exact hsupp_u p (le_of_lt hp)
        exact contDiffAt_const.congr_of_eventuallyEq hev0
      · have ho : IsOpen {p : ℝ × Vec3 | 2 * r_x < |p.2 k₀|} :=
          isOpen_lt continuous_const
            (continuous_abs.comp ((EuclideanSpace.proj k₀).continuous.comp continuous_snd))
        have hev0 : δh_loc A_idx B_idx =ᶠ[nhds p₀] fun _ => (0 : ℝ) := by
          filter_upwards [ho.mem_nhds (by change 2 * r_x < |p₀.2 k₀|; linarith [hk_big, hrx_pos])]
            with p hp
          exact hsupp_x p k₀ (le_of_lt hp)
        exact contDiffAt_const.congr_of_eventuallyEq hev0
  let δh_per (A_idx B_idx : Fin 3) (p : ℝ × Vec3) : ℝ :=
    δh_loc A_idx B_idx (p.1, vecModCentered (2 * P_box) p.2)
  have hδh_per_props := fun A_idx B_idx : Fin 3 =>
    contDiff_periodized_box_fn hrx_pos (hδh_loc_props A_idx B_idx).1
      (hδh_loc_props A_idx B_idx).2
  let zToUX : SpacetimePt4 →L[ℝ] (ℝ × Vec3) :=
    (coordCLM4 0).prod spatialPartCLM4
  let h3_per (z : SpacetimePt4) : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun A_idx B_idx =>
      (if A_idx = B_idx then 1 else 0) + δh_per A_idx B_idx (zToUX z)
  let g_bar : Sym2Field4 := mkSyncMetric4 h3_per
  have hh3_symm : ∀ z : SpacetimePt4, (h3_per z).IsSymm := by
    intro z; ext A_idx B_idx
    dsimp only [h3_per, Matrix.transpose_apply, Matrix.of_apply, δh_per, δh_loc]
    have heq_if : (if B_idx = A_idx then (1 : ℝ) else 0) = if A_idx = B_idx then 1 else 0 := by
      by_cases h : A_idx = B_idx
      · subst h; simp
      · have h' : B_idx ≠ A_idx := fun hc => h hc.symm
        simp [h, h']
    rw [heq_if, hh_ext_symm B_idx A_idx]
  have hh3_near : ∀ z : SpacetimePt4,
      ∑ A_idx : Fin 3, ∑ B_idx : Fin 3,
        |h3_per z A_idx B_idx - (if A_idx = B_idx then 1 else 0)| ≤ 1 / 100 := by
    intro z
    have hpt : ∀ p : ℝ × Vec3,
        ∑ A_idx : Fin 3, ∑ B_idx : Fin 3, |δh_loc A_idx B_idx p| ≤ 1 / 100 := by
      intro p
      by_cases hp : p ∈ W_box_open
      · have hnear_p := (hδ_near (hbox6_in_near p hp.1 hp.2).2).le
        have hbox_le1 : |boxCutoff4 r_u r_x p| ≤ 1 := by
          rw [abs_of_nonneg (hbox_01 p).1]; exact (hbox_01 p).2
        calc ∑ A_idx : Fin 3, ∑ B_idx : Fin 3, |δh_loc A_idx B_idx p|
            = ∑ A_idx : Fin 3, ∑ B_idx : Fin 3,
                |boxCutoff4 r_u r_x p| *
                  |h_ext A_idx B_idx p - (if A_idx = B_idx then 1 else 0)| := by
              refine Finset.sum_congr rfl fun A_idx _ => Finset.sum_congr rfl fun B_idx _ => ?_
              dsimp only [δh_loc]
              rw [ite_eq_left_iff.mpr fun h => (h hp).elim, abs_mul]
          _ ≤ ∑ A_idx : Fin 3, ∑ B_idx : Fin 3,
                1 * |h_ext A_idx B_idx p - (if A_idx = B_idx then 1 else 0)| :=
              Finset.sum_le_sum fun A_idx _ => Finset.sum_le_sum fun B_idx _ =>
                mul_le_mul_of_nonneg_right hbox_le1 (abs_nonneg _)
          _ ≤ 1 / 100 := by simpa only [one_mul] using hnear_p
      · have h0 : ∀ A_idx B_idx : Fin 3, δh_loc A_idx B_idx p = 0 := fun A_idx B_idx => by
          dsimp only [δh_loc]; exact ite_eq_right_iff.mpr fun h => (hp h).elim
        simp [h0]
    have hsimp : ∀ A_idx B_idx : Fin 3,
        h3_per z A_idx B_idx - (if A_idx = B_idx then 1 else 0) =
          δh_loc A_idx B_idx ((zToUX z).1, vecModCentered (2 * P_box) (zToUX z).2) := by
      intro A_idx B_idx; dsimp only [h3_per, Matrix.of_apply, δh_per]; ring
    simp_rw [hsimp]
    exact hpt _
  obtain ⟨hg_bar_near, hh3_quad, _, hg_bar_lorentz⟩ :=
    mkSyncMetric4_near_minkowski_lorentzian hh3_symm hh3_near
  have hg_bar_cd : ∀ μ ν : Fin 4,
      ContDiff ℝ (⊤ : ℕ∞) (fun z : SpacetimePt4 => g_bar z μ ν) := by
    intro μ ν
    by_cases hμ : μ = 0 <;> by_cases hν : ν = 0
    · subst hμ; subst hν; exact contDiff_const
    · subst hμ; dsimp only [g_bar, mkSyncMetric4, Matrix.of_apply]; simp [hν]; exact contDiff_const
    · subst hν; dsimp only [g_bar, mkSyncMetric4, Matrix.of_apply]; simp [hμ]; exact contDiff_const
    · have heq : (fun z : SpacetimePt4 => g_bar z μ ν) =
          fun z => (if (⟨μ.val - 1, by omega⟩ : Fin 3) = ⟨ν.val - 1, by omega⟩ then 1 else 0) +
            δh_per ⟨μ.val - 1, by omega⟩ ⟨ν.val - 1, by omega⟩ (zToUX z) := by
        funext z
        dsimp only [g_bar, mkSyncMetric4, Matrix.of_apply, h3_per]
        simp [hμ, hν]
      rw [heq]
      exact contDiff_const.add
        ((hδh_per_props ⟨μ.val - 1, by omega⟩ ⟨ν.val - 1, by omega⟩).1.comp zToUX.contDiff)
  have hg_bar_per : ∀ (z : SpacetimePt4) (k : Fin 3),
      g_bar (z + (2 * P_box) • basisE4 (spatialIdx4 k)) = g_bar z := by
    intro z k
    have hz_ux : zToUX (z + (2 * P_box) • basisE4 (spatialIdx4 k)) =
        ((zToUX z).1, (zToUX z).2 + (2 * P_box) • basisVec3 k) := by
      apply Prod.ext
      · change (z + (2 * P_box) • basisE4 (spatialIdx4 k)) 0 = z 0
        simp [basisE4_apply, (spatialIdx4_ne_zero k).symm]
      · dsimp only [zToUX, ContinuousLinearMap.prod_apply]
        simp only [spatialPartCLM4_apply]
        ext j
        simp [spatialPart4_apply, basisE4_apply, basisVec3_apply_eq, spatialIdx4, Fin.val_inj]
    have hh3_eq : h3_per (z + (2 * P_box) • basisE4 (spatialIdx4 k)) = h3_per z := by
      ext A_idx B_idx
      dsimp only [h3_per, Matrix.of_apply]
      have hper := (hδh_per_props A_idx B_idx).2.1 (zToUX z) k
      change δh_per A_idx B_idx ((zToUX z).1, (zToUX z).2 + (2 * P_box) • basisVec3 k) =
        δh_per A_idx B_idx (zToUX z) at hper
      rw [hz_ux, hper]
    ext μ ν
    dsimp only [g_bar, mkSyncMetric4, Matrix.of_apply]
    split_ifs <;> simp [hh3_eq]
  -- Agreement `h3_per z = Matrix.of (h_ext · · (z 0, spatialPart4 z))` on `(-r_u, r_u) × ball 0 r_x`.
  have hh3_inner_eq : ∀ z : SpacetimePt4,
      |z 0| ≤ r_u → spatialPart4 z ∈ Metric.ball (0 : Vec3) r_x →
      ∀ A_idx B_idx : Fin 3,
        h3_per z A_idx B_idx = h_ext A_idx B_idx (z 0, spatialPart4 z) := by
    intro z hzu hzx A_idx B_idx
    have hcoord_le : ∀ k : Fin 3, |spatialPart4 z k| < r_x := by
      intro k
      have h1 : |spatialPart4 z k| ≤ ‖spatialPart4 z‖ := by
        have hsq : (spatialPart4 z k) ^ 2 ≤ ‖spatialPart4 z‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          exact le_trans (by simp [Real.norm_eq_abs, sq_abs])
            (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ k))
        nlinarith [abs_nonneg (spatialPart4 z k), norm_nonneg (spatialPart4 z),
          sq_abs (spatialPart4 z k), hsq]
      have h2 : ‖spatialPart4 z‖ < r_x := by simpa [Metric.mem_ball, dist_zero_right] using hzx
      exact lt_of_le_of_lt h1 h2
    have hux : zToUX z = (z 0, spatialPart4 z) := by
      apply Prod.ext
      · rfl
      · exact spatialPartCLM4_apply z
    dsimp only [h3_per, Matrix.of_apply]
    rw [hux]
    have hper_id : δh_per A_idx B_idx (z 0, spatialPart4 z) =
        δh_loc A_idx B_idx (z 0, spatialPart4 z) :=
      (hδh_per_props A_idx B_idx).2.2 (z 0, spatialPart4 z) fun k =>
        lt_trans (hcoord_le k) (by dsimp only [P_box]; linarith [hrx_pos])
    rw [hper_id]
    have hin_W : (z 0, spatialPart4 z) ∈ W_box_open :=
      ⟨lt_of_le_of_lt hzu (by linarith [hru_pos]),
        fun k => lt_trans (hcoord_le k) (by linarith [hrx_pos])⟩
    dsimp only [δh_loc]
    rw [ite_eq_left_iff.mpr fun h => (h hin_W).elim,
      hbox_one (z 0, spatialPart4 z) hzu (fun k => (hcoord_le k).le), one_mul]
    ring
  have hg_bar_tip : g_bar 0 = minkowskiMetric4 0 := by
    have hsp0 : spatialPart4 (0 : SpacetimePt4) = 0 := by ext i; simp
    have hz0 : |(0 : SpacetimePt4) 0| ≤ r_u := by simp [hru_pos.le]
    have hx0 : spatialPart4 (0 : SpacetimePt4) ∈ Metric.ball (0 : Vec3) r_x := by
      rw [hsp0]; exact Metric.mem_ball_self hrx_pos
    ext μ ν
    by_cases hμ : μ = 0 <;> by_cases hν : ν = 0
    · subst hμ; subst hν; simp [g_bar, minkowskiMetric4]
    · subst hμ; simp [g_bar, mkSyncMetric4, minkowskiMetric4, hν, Ne.symm hν]
    · subst hν; simp [g_bar, mkSyncMetric4, minkowskiMetric4, hμ]
    · obtain ⟨i, rfl⟩ : ∃ i : Fin 3, μ = spatialIdx4 i :=
        ⟨⟨μ.val - 1, by omega⟩, by ext; dsimp [spatialIdx4]; omega⟩
      obtain ⟨j, rfl⟩ : ∃ j : Fin 3, ν = spatialIdx4 j :=
        ⟨⟨ν.val - 1, by omega⟩, by ext; dsimp [spatialIdx4]; omega⟩
      have hz0_eq : (0 : SpacetimePt4) 0 = 0 := rfl
      dsimp only [g_bar]
      rw [mkSyncMetric4_spatial_spatial, hh3_inner_eq 0 hz0 hx0 i j,
        hz0_eq, hsp0, hh_ext_tip i j]
      simp [minkowskiMetric4, Matrix.diagonal_apply, spatialIdx4_injective.eq_iff]
  -- 4. Bounds on `L_trans` on `closedBall 0 (2 * r_x)`, `U_sub_tip`, and `tipToConeMap`.
  have h2rx_le_rdom : 2 * r_x ≤ r_dom := by
    have h1 : 8 * r_u ≤ r_dom := by
      dsimp only [r_u]
      have hm : min (min u_cut r_dom) δ_near ≤ r_dom :=
        le_trans (min_le_left _ _) (min_le_right _ _)
      linarith
    linarith [hrx_le_ru, hru_pos, h1]
  have hL_trans_lip_2rx :
      ∀ x₁ ∈ Metric.closedBall (0 : Vec3) (2 * r_x),
      ∀ x₂ ∈ Metric.closedBall (0 : Vec3) (2 * r_x),
        |L_trans x₁ - L_trans x₂| ≤ 4 * Λ * ‖x₁ - x₂‖ := fun x₁ hx₁ x₂ hx₂ =>
    hL_trans_lip_dom x₁ (Metric.closedBall_subset_closedBall h2rx_le_rdom hx₁)
      x₂ (Metric.closedBall_subset_closedBall h2rx_le_rdom hx₂)
  have hL_trans_bd_2rx :
      ∀ x ∈ Metric.closedBall (0 : Vec3) (2 * r_x), |L_trans x| ≤ r_u / 4 := by
    intro x hx
    have h0 : (0 : Vec3) ∈ Metric.closedBall (0 : Vec3) (2 * r_x) :=
      Metric.mem_closedBall_self (by positivity)
    have h1 := hL_trans_lip_2rx x hx 0 h0
    rw [hL_trans_zero, sub_zero, sub_zero] at h1
    have h2 : ‖x‖ ≤ 2 * r_x := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have h3 : r_x ≤ r_u / (32 * Λ) := min_le_right _ _
    have h4 : 4 * Λ * (2 * (r_u / (32 * Λ))) = r_u / 4 := by
      field_simp [hΛ_pos.ne']; ring
    have hm := mul_le_mul_of_nonneg_left
      (le_trans h2 (mul_le_mul_of_nonneg_left h3 zero_le_two))
      (by positivity : (0 : ℝ) ≤ 4 * Λ)
    rw [h4] at hm
    exact le_trans h1 hm
  let tipToConeMap : SpacetimePt4 → SpacetimePt4 :=
    fun z => patchPos4 A.Z (Φ_aff (zToUX z))
  let U_sub_tip : Set SpacetimePt4 :=
    {z : SpacetimePt4 |
      -r_u < z 0 ∧ z 0 < L_trans (spatialPart4 z) ∧
      spatialPart4 z ∈ Metric.ball (0 : Vec3) r_x}
  have hU_sub_open : IsOpen U_sub_tip := by
    have hL_cont : Continuous L_glob := by
      rw [continuous_iff_continuousAt]; intro x₀
      rw [Metric.continuousAt_iff]; intro ε hε
      refine ⟨ε / K, div_pos hε hK_pos, fun x hx => ?_⟩
      rw [Real.dist_eq]; rw [dist_eq_norm] at hx
      calc |L_glob x - L_glob x₀| ≤ K * ‖x - x₀‖ := hL_glob_lip x x₀
        _ < K * (ε / K) := mul_lt_mul_of_pos_left hx hK_pos
        _ = ε := mul_div_cancel₀ ε hK_pos.ne'
    have heq_set : U_sub_tip =
        {z : SpacetimePt4 | -r_u < z 0} ∩
          ({z : SpacetimePt4 | z 0 < L_glob (spatialPartCLM4 z)} ∩
            {z : SpacetimePt4 | spatialPartCLM4 z ∈ Metric.ball (0 : Vec3) r_x}) := by
      ext z
      change (-r_u < z 0 ∧ z 0 < L_trans (spatialPart4 z) ∧
        spatialPart4 z ∈ Metric.ball (0 : Vec3) r_x) ↔
        (-r_u < z 0 ∧ (z 0 < L_glob (spatialPartCLM4 z) ∧
          spatialPartCLM4 z ∈ Metric.ball (0 : Vec3) r_x))
      rw [spatialPartCLM4_apply]
      constructor
      · rintro ⟨h1, h2, h3⟩
        have hcl : spatialPart4 z ∈ Metric.closedBall (0 : Vec3) r_dom :=
          Metric.closedBall_subset_closedBall (by linarith [h2rx_le_rdom, hrx_pos])
            (Metric.ball_subset_closedBall h3)
        refine ⟨h1, ?_, h3⟩
        dsimp only [L_glob]; rwa [hclamp_id _ hcl]
      · rintro ⟨h1, h2, h3⟩
        have hcl : spatialPart4 z ∈ Metric.closedBall (0 : Vec3) r_dom :=
          Metric.closedBall_subset_closedBall (by linarith [h2rx_le_rdom, hrx_pos])
            (Metric.ball_subset_closedBall h3)
        refine ⟨h1, ?_, h3⟩
        dsimp only [L_glob] at h2; rwa [hclamp_id _ hcl] at h2
    rw [heq_set]
    exact (isOpen_lt continuous_const (coordCLM4 0).continuous).inter
      ((isOpen_lt (coordCLM4 0).continuous (hL_cont.comp spatialPartCLM4.continuous)).inter
        (Metric.isOpen_ball.preimage spatialPartCLM4.continuous))
  have hU_sub_in_Sopen : ∀ z ∈ U_sub_tip, zToUX z ∈ S_open := by
    intro z ⟨hz1, hz2, hz3⟩
    have hux : zToUX z = (z 0, spatialPart4 z) := Prod.ext rfl (spatialPartCLM4_apply z)
    rw [hux]
    have hru_lt : r_u < u_cut := by
      dsimp only [r_u]
      have hm : min (min u_cut r_dom) δ_near ≤ u_cut :=
        le_trans (min_le_left _ _) (min_le_left _ _)
      linarith [hu_cut, hm]
    have hrx_lt_dom : r_x ≤ r_dom := by linarith [h2rx_le_rdom, hrx_pos]
    have hx_dom : spatialPart4 z ∈ Metric.ball (0 : Vec3) r_dom :=
      Metric.ball_subset_ball hrx_lt_dom hz3
    refine ⟨by linarith [hz1, hru_lt, hu_cut], ?_, hx_dom⟩
    dsimp only [L_glob]
    rw [hclamp_id _ (Metric.ball_subset_closedBall hx_dom)]
    exact hz2
  have hU_sub_in_full : ∀ z ∈ U_sub_tip,
      Φ_aff (zToUX z) ∈ patchFullDomain R A.a A.𝒟_open A.Z := by
    intro z hz
    have hux : zToUX z = (z 0, spatialPart4 z) := Prod.ext rfl (spatialPartCLM4_apply z)
    rw [hux]
    have hx_cl : spatialPart4 z ∈ Metric.closedBall (0 : Vec3) r_dom :=
      Metric.closedBall_subset_closedBall (by linarith [h2rx_le_rdom, hrx_pos])
        (Metric.ball_subset_closedBall hz.2.2)
    have hy_a : y_tip + Q_clm (spatialPart4 z) ∈ Metric.ball (0 : Vec3) A.a := by
      have hy_ρ := hy_in_ρ (spatialPart4 z) hx_cl
      rw [Metric.mem_closedBall] at hy_ρ
      exact Metric.mem_ball.mpr (lt_of_le_of_lt hy_ρ hρ_lt_a)
    have hru_lt : r_u < s_tip / 4 := by
      dsimp only [r_u, u_cut]
      have hm : min (min (s_tip / 4) r_dom) δ_near ≤ s_tip / 4 :=
        le_trans (min_le_left _ _) (min_le_left _ _)
      linarith [hL_tip_pos, hm]
    have hs_pos : 0 < s_tip + z 0 := by linarith [hz.1, hru_lt, hL_tip_pos]
    have hs_lt : s_tip + z 0 < L (y_tip + Q_clm (spatialPart4 z)) := by
      have hz21 : z 0 < L_trans (spatialPart4 z) := hz.2.1
      dsimp only [L_trans] at hz21; linarith [hz21]
    exact ⟨hs_pos, hy_a, hs_lt⟩
  have htipToCone_cd : ContDiffOn ℝ (⊤ : ℕ∞) tipToConeMap U_sub_tip :=
    hpos_cd.comp (hΦ_aff_cd.comp zToUX.contDiff).contDiffOn fun z hz =>
      hΦ_maps_D (hU_sub_in_Sopen z hz)
  have htipToCone_maps : Set.MapsTo tipToConeMap U_sub_tip (fullOpenCone4 A.a) :=
    fun z hz => hbij_full.mapsTo (hU_sub_in_full z hz)
  have htipToCone_maps_adm :
      Set.MapsTo tipToConeMap U_sub_tip (windowAdmOpen4 W.toShrinkingVacuumEndWindow4) :=
    fun z hz => hZ_adm _ (hΦ_maps_D (hU_sub_in_Sopen z hz))
  have htipToCone_inj : Set.InjOn tipToConeMap U_sub_tip := by
    intro z₁ hz₁ z₂ hz₂ heq
    have hΦ_eq : Φ_aff (zToUX z₁) = Φ_aff (zToUX z₂) :=
      hbij_full.injOn (hU_sub_in_full z₁ hz₁) (hU_sub_in_full z₂ hz₂) heq
    have h1 : z₁ 0 = z₂ 0 := by
      have hf := congrArg Prod.fst hΦ_eq
      change s_tip + z₁ 0 = s_tip + z₂ 0 at hf
      linarith
    have h2 : Q_clm (spatialPart4 z₁) = Q_clm (spatialPart4 z₂) := by
      have hs := congrArg Prod.snd hΦ_eq
      dsimp only [Φ_aff, zToUX, ContinuousLinearMap.prod_apply] at hs
      rw [spatialPartCLM4_apply, spatialPartCLM4_apply] at hs
      exact add_left_cancel hs
    have hx_eq : spatialPart4 z₁ = spatialPart4 z₂ := by
      have hm : Q.mulVec (spatialPart4 z₁) = Q.mulVec (spatialPart4 z₂) := by
        ext i; exact congrArg (fun v : Vec3 => v i) h2
      have hmul := congrArg Q_inv.mulVec hm
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hQinv_Q,
        Matrix.one_mulVec, Matrix.one_mulVec] at hmul
      ext i; exact congrFun hmul i
    rw [← mkSpacetimePt4_eta z₁, ← mkSpacetimePt4_eta z₂, h1, hx_eq]
  -- 5. Exact pullback metric equality `g_bar z = pullbackSym2Field4 g4 tipToConeMap z` and vacuum on `U_sub_tip`.
  have hg_bar_pullback_eq :
      ∀ z ∈ U_sub_tip, g_bar z = pullbackSym2Field4 g4 tipToConeMap z := by
    intro z hz
    have hp_S : zToUX z ∈ S_open := hU_sub_in_Sopen z hz
    let p : ℝ × Vec3 := Φ_aff (zToUX z)
    have hp_D : p ∈ A.𝒟_open := hΦ_maps_D hp_S
    have hψ_diff : DifferentiableAt ℝ tipToConeMap z :=
      (htipToCone_cd.contDiffAt (hU_sub_open.mem_nhds hz)).differentiableAt (by simp)
    obtain ⟨hstrict_p, _, _, hgauss_q⟩ :=
      patchPos4_fderiv_and_gauss_quad dev W.toShrinkingVacuumEndWindow4 A hp_D
    let L_aff : SpacetimePt4 →L[ℝ] (ℝ × Vec3) :=
      (coordCLM4 0).prod (Q_clm.comp spatialPartCLM4)
    have haff_fderiv :
        HasFDerivAt (fun w : SpacetimePt4 => Φ_aff (zToUX w)) L_aff z := by
      have h1 : HasFDerivAt (fun w : SpacetimePt4 => s_tip + coordCLM4 0 w) (coordCLM4 0) z :=
        (coordCLM4 0).hasFDerivAt.const_add s_tip
      have h2 : HasFDerivAt (fun w : SpacetimePt4 => y_tip + Q_clm (spatialPartCLM4 w))
          (Q_clm.comp spatialPartCLM4) z :=
        (Q_clm.comp spatialPartCLM4).hasFDerivAt.const_add y_tip
      exact h1.prodMk h2
    have htip_fderiv :
        HasFDerivAt tipToConeMap ((fderiv ℝ (patchPos4 A.Z) p).comp L_aff) z := by
      have hc := HasFDerivAt.comp z hstrict_p.hasFDerivAt haff_fderiv
      exact hc
    have hpb_symm : (pullbackSym2Field4 g4 tipToConeMap z).IsSymm := by
      have hq_adm : tipToConeMap z ∈ windowAdmOpen4 W.toShrinkingVacuumEndWindow4 :=
        htipToCone_maps_adm hz
      have hgs : (g4 (tipToConeMap z))ᵀ = g4 (tipToConeMap z) :=
        hvac_adm.lorentzian.symm _ hq_adm
      rw [pullbackSym2Field4_eq_matrix_mul]
      change ((jacMatrix4 tipToConeMap z)ᵀ * g4 (tipToConeMap z) * jacMatrix4 tipToConeMap z)ᵀ = _
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hgs, Matrix.mul_assoc]
    have hgb_symm : (g_bar z).IsSymm := hg_bar_lorentz.symm z (Set.mem_univ z)
    refine symm_matrix4_eq_of_quad hgb_symm hpb_symm fun v => ?_
    let v_pt : SpacetimePt4 := (WithLp.equiv 2 (Fin 4 → ℝ)).symm v
    have hjac_v : (jacMatrix4 tipToConeMap z).mulVec v =
        fun μ => (fderiv ℝ (patchPos4 A.Z) p (v 0, Q_clm (spatialPart4 v_pt))) μ := by
      ext μ
      have h1 := congrArg (fun w : SpacetimePt4 => w μ) (fderiv_spacetimePt4_apply hψ_diff v_pt)
      rw [spacetimePt4_sum_apply] at h1
      have hrhs_v :
          (∑ x : Fin 4, ((∑ a : Fin 4, jacMatrix4 tipToConeMap z x a * v_pt a) • basisE4 x) μ) =
          ((jacMatrix4 tipToConeMap z).mulVec v) μ := by
        have heach : ∀ x : Fin 4,
            ((∑ a : Fin 4, jacMatrix4 tipToConeMap z x a * v_pt a) • basisE4 x) μ =
            if μ = x then ∑ a : Fin 4, jacMatrix4 tipToConeMap z x a * v_pt a else 0 := by
          intro x
          change (∑ a : Fin 4, jacMatrix4 tipToConeMap z x a * v_pt a) * basisE4 x μ = _
          rw [basisE4_apply]; split_ifs <;> ring
        simp_rw [heach]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rfl
      rw [hrhs_v] at h1
      rw [← h1, htip_fderiv.fderiv]
      have harg : L_aff v_pt = (v 0, Q_clm (spatialPart4 v_pt)) := by
        apply Prod.ext
        · rfl
        · dsimp only [L_aff, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply]
          rw [spatialPartCLM4_apply]
      rw [ContinuousLinearMap.comp_apply, harg]
    have hpb_quad :
        dotProduct v ((pullbackSym2Field4 g4 tipToConeMap z).mulVec v) =
        dotProduct ((jacMatrix4 tipToConeMap z).mulVec v)
          ((g4 (tipToConeMap z)).mulVec ((jacMatrix4 tipToConeMap z).mulVec v)) := by
      rw [pullbackSym2Field4_eq_matrix_mul]
      dsimp only [dotProduct, Matrix.mulVec]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
      ring
    rw [hpb_quad, hjac_v]
    change _ = dotProduct (fun μ => (fderiv ℝ (patchPos4 A.Z) p (v 0, Q_clm (spatialPart4 v_pt))) μ)
      ((g4 (patchPos4 A.Z p)).mulVec
        (fun μ => (fderiv ℝ (patchPos4 A.Z) p (v 0, Q_clm (spatialPart4 v_pt))) μ))
    rw [hgauss_q (v 0) (Q_clm (spatialPart4 v_pt))]
    -- Compare with `g_bar z` on `U_sub_tip` (`|z 0| ≤ r_u`, `spatialPart4 z ∈ ball 0 r_x`, `z 0 < L_trans (spatialPart4 z)`).
    have hzu_abs : |z 0| ≤ r_u := by
      have hLb := hL_trans_bd_2rx (spatialPart4 z)
        (Metric.closedBall_subset_closedBall (by linarith [hrx_pos])
          (Metric.ball_subset_closedBall hz.2.2))
      rw [abs_le]
      exact ⟨by linarith [hz.1], by linarith [hz.2.1, (abs_le.mp hLb).2, hru_pos]⟩
    have hH_sym_p : ∀ i j : Fin 3,
        H_sym i j (z 0, spatialPart4 z) = patchSyncMetric3 g4 A.Z p i j := by
      intro i j
      have hle_g : z 0 ≤ L_glob (spatialPart4 z) := by
        have hux : zToUX z = (z 0, spatialPart4 z) := Prod.ext rfl (spatialPartCLM4_apply z)
        have hs := (hU_sub_in_Sopen z hz).2.1
        rw [hux] at hs; exact hs.le
      have hp_eq : Φ_aff (z 0, spatialPart4 z) = p := by
        have hux : zToUX z = (z 0, spatialPart4 z) := Prod.ext rfl (spatialPartCLM4_apply z)
        dsimp only [p]; rw [hux]
      have hr1 : H_raw i j (z 0, spatialPart4 z) = patchSyncMetric3 g4 A.Z p i j := by
        dsimp only [H_raw]
        rw [(hH_ext_each i j).2.2.1 (z 0, spatialPart4 z) hle_g]
        dsimp only [J_trans, chainSpatialJet3]
        rw [hp_eq, (hjet_props i j 0 []).1 p
          (hΦ_maps_closed ⟨hp_S.1.le, hp_S.2.1.le, Metric.ball_subset_closedBall hp_S.2.2⟩) hp_D]
        rfl
      have hr2 : H_raw j i (z 0, spatialPart4 z) = patchSyncMetric3 g4 A.Z p i j := by
        dsimp only [H_raw]
        rw [(hH_ext_each j i).2.2.1 (z 0, spatialPart4 z) hle_g]
        dsimp only [J_trans, chainSpatialJet3]
        rw [hp_eq, (hjet_props j i 0 []).2.1 p
          (hΦ_maps_closed ⟨hp_S.1.le, hp_S.2.1.le, Metric.ball_subset_closedBall hp_S.2.2⟩),
          (hjet_props i j 0 []).1 p
          (hΦ_maps_closed ⟨hp_S.1.le, hp_S.2.1.le, Metric.ball_subset_closedBall hp_S.2.2⟩) hp_D]
        rfl
      dsimp only [H_sym]; rw [hr1, hr2]; ring
    have hh3_z : ∀ A_idx B_idx : Fin 3,
        h3_per z A_idx B_idx =
          ∑ i : Fin 3, ∑ j : Fin 3, Q i A_idx * patchSyncMetric3 g4 A.Z p i j * Q j B_idx := by
      intro A_idx B_idx
      rw [hh3_inner_eq z hzu_abs hz.2.2 A_idx B_idx]
      dsimp only [h_ext]
      simp_rw [hH_sym_p]
    have hQ_apply : ∀ (w : Vec3) (i : Fin 3), (Q_clm w) i = ∑ k : Fin 3, Q i k * w k :=
      fun w i => by dsimp only [Q_clm, Q]; rw [tipTriadCLM3_apply]; rfl
    have hsp_v : ∀ k : Fin 3, (spatialPart4 v_pt) k = v (spatialIdx4 k) := fun _ => rfl
    dsimp only [g_bar, dotProduct, Matrix.mulVec]
    simp only [Fin.sum_univ_four,
      (show (1 : Fin 4) = spatialIdx4 0 from rfl),
      (show (2 : Fin 4) = spatialIdx4 1 from rfl),
      (show (3 : Fin 4) = spatialIdx4 2 from rfl),
      mkSyncMetric4_zero_zero, mkSyncMetric4_zero_spatial,
      mkSyncMetric4_spatial_zero, mkSyncMetric4_spatial_spatial,
      hh3_z, hQ_apply, hsp_v, Fin.sum_univ_three]
    ring
  have htipToCone_jac_unit : ∀ z ∈ U_sub_tip, IsUnit (jacMatrix4 tipToConeMap z).det := by
    intro z hz
    rw [isUnit_iff_ne_zero]
    intro hdet0
    have hgb_det := congrArg Matrix.det (hg_bar_pullback_eq z hz)
    rw [pullbackSym2Field4_eq_matrix_mul, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose, hdet0, zero_mul, zero_mul] at hgb_det
    exact (hg_bar_lorentz.det_neg z (Set.mem_univ z)).ne hgb_det
  have hg_bar_vacuum_sub : SatisfiesEinsteinVacuum4 g_bar U_sub_tip := by
    have hpb_vac := satisfiesEinsteinVacuum4_pullback hUadm_open hU_sub_open
      (fun α β => (hcd_g4 α β).of_le (by simp)) hvac_adm
      (fun μ => ((coordCLM4 μ).contDiff.comp_contDiffOn htipToCone_cd).of_le (by simp))
      htipToCone_maps_adm htipToCone_jac_unit
    refine {
      lorentzian := {
        symm := fun z _ => hg_bar_lorentz.symm z (Set.mem_univ z)
        det_neg := fun z _ => hg_bar_lorentz.det_neg z (Set.mem_univ z)
        exists_timelike := fun z _ => hg_bar_lorentz.exists_timelike z (Set.mem_univ z)
        spatial_posDef := fun z _ => hg_bar_lorentz.spatial_posDef z (Set.mem_univ z)
      }
      ricci_eq_zero := fun z hz α β => ?_
    }
    have hchr_eq : christoffel4 g_bar =ᶠ[nhds z]
        christoffel4 (pullbackSym2Field4 g4 tipToConeMap) := by
      filter_upwards [hU_sub_open.mem_nhds hz] with w hw
      ext ρ' a' b'
      have hev_w : g_bar =ᶠ[nhds w] pullbackSym2Field4 g4 tipToConeMap := by
        filter_upwards [hU_sub_open.mem_nhds hw] with w' hw' using hg_bar_pullback_eq w' hw'
      dsimp only [christoffel4]
      rw [hg_bar_pullback_eq w hw]
      congr 1; refine Finset.sum_congr rfl fun σ _ => ?_
      rw [pderivE4_eq_of_eventuallyEq a' (hev_w.mono fun q hq => congrFun (congrFun hq b') σ),
        pderivE4_eq_of_eventuallyEq b' (hev_w.mono fun q hq => congrFun (congrFun hq a') σ),
        pderivE4_eq_of_eventuallyEq σ (hev_w.mono fun q hq => congrFun (congrFun hq a') b')]
    have hric_eq : ricci4 g_bar z α β = ricci4 (pullbackSym2Field4 g4 tipToConeMap) z α β := by
      dsimp only [ricci4, riemann4]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [pderivE4_eq_of_eventuallyEq μ (hchr_eq.mono fun q hq => congrFun (congrFun (congrFun hq μ) β) α),
        pderivE4_eq_of_eventuallyEq β (hchr_eq.mono fun q hq => congrFun (congrFun (congrFun hq μ) μ) α),
        hchr_eq.self_of_nhds]
    rw [hric_eq]
    exact hpb_vac.ricci_eq_zero z hz α β
  -- 6. Off-tip `C^∞` smoothness and strict spacelikeness of `L_trans` on `ball 0 r_x \ {0}`.
  have hoff_maps_Slat :
      Set.MapsTo (fun x : Vec3 => y_tip + Q_clm x)
        (Metric.ball (0 : Vec3) r_x \ {0})
        (Metric.ball (0 : Vec3) A.a \ {y_tip}) := by
    intro x ⟨hx_ball, hx_ne⟩
    have hx_cl : x ∈ Metric.closedBall (0 : Vec3) r_dom :=
      Metric.closedBall_subset_closedBall (by linarith [h2rx_le_rdom, hrx_pos])
        (Metric.ball_subset_closedBall hx_ball)
    refine ⟨Metric.mem_ball.mpr (lt_of_le_of_lt
      (by simpa [Metric.mem_closedBall] using hy_in_ρ x hx_cl) hρ_lt_a), ?_⟩
    intro hy_eq
    have hQ0 : Q_clm x = 0 := add_left_cancel (by simpa using hy_eq : y_tip + Q_clm x = y_tip + 0)
    have hnorm := (hQ_norm x).1
    rw [hQ0, norm_zero] at hnorm
    have hpos_c : 0 < (2 * Real.sqrt Λ)⁻¹ := by positivity
    have hx0 : ‖x‖ = 0 := le_antisymm (by nlinarith [norm_nonneg x, hpos_c, hnorm]) (norm_nonneg x)
    exact hx_ne (norm_eq_zero.mp hx0)
  have hL_off_tip_cd : ContDiffOn ℝ (⊤ : ℕ∞) L_trans (Metric.ball (0 : Vec3) r_x \ {0}) :=
    (hL_off_cd_y.comp (contDiff_const.add Q_clm.contDiff).contDiffOn hoff_maps_Slat).sub
      contDiffOn_const
  have hL_off_tip_spacelike :
      ∀ x ∈ Metric.ball (0 : Vec3) r_x \ {0}, ∀ v : Vec3, v ≠ 0 →
        (fderiv ℝ L_trans x v) ^ 2 <
          dotProduct (fun i => v i)
            ((admSpatialBlock4 g_bar (mkSpacetimePt4 (L_trans x) x)).mulVec (fun i => v i)) := by
    intro x hx v hv
    let y := y_tip + Q_clm x
    have hy_Slat : y ∈ Metric.ball (0 : Vec3) A.a \ {y_tip} := hoff_maps_Slat hx
    have hQv_ne : Q_clm v ≠ 0 := by
      intro h0
      have hn := (hQ_norm v).1
      rw [h0, norm_zero] at hn
      have hc : 0 < (2 * Real.sqrt Λ)⁻¹ := by positivity
      exact hv (norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg v, hc, hn]) (norm_nonneg v)))
    have hSlat_open : IsOpen (Metric.ball (0 : Vec3) A.a \ {y_tip}) :=
      Metric.isOpen_ball.sdiff isClosed_singleton
    have hL_diff_y : DifferentiableAt ℝ L y :=
      (hL_off_cd_y.contDiffAt (hSlat_open.mem_nhds hy_Slat)).differentiableAt (by simp)
    have hfd_Ltrans : HasFDerivAt L_trans ((fderiv ℝ L y).comp Q_clm) x := by
      have hc := (HasFDerivAt.comp x hL_diff_y.hasFDerivAt (Q_clm.hasFDerivAt.const_add y_tip)).sub_const s_tip
      exact hc
    rw [hfd_Ltrans.fderiv, ContinuousLinearMap.comp_apply]
    have hsp_y := hL_off_sp_y y hy_Slat (Q_clm v) hQv_ne
    -- Identify `admSpatialBlock4 g_bar (mkSpacetimePt4 (L_trans x) x)` with `Qᵀ * patchSyncMetric3 g4 A.Z (L y, y) * Q`.
    have hLu_abs : |L_trans x| ≤ r_u := by
      have h1 := hL_trans_bd_2rx x
        (Metric.closedBall_subset_closedBall (by linarith [hrx_pos])
          (Metric.ball_subset_closedBall hx.1))
      linarith [h1, hru_pos]
    have hLy_D : (L y, y) ∈ A.𝒟_open := (hoff_tip_lat y hy_Slat.1 hy_Slat.2).1
    have hx_cl : x ∈ Metric.closedBall (0 : Vec3) r_dom :=
      Metric.closedBall_subset_closedBall (by linarith [h2rx_le_rdom, hrx_pos])
        (Metric.ball_subset_closedBall hx.1)
    have hLy_pos : 0 < L y := by
      have h1 := hL_trans_bd_2rx x
        (Metric.closedBall_subset_closedBall (by linarith [hrx_pos])
          (Metric.ball_subset_closedBall hx.1))
      have hru_lt : r_u < s_tip / 4 := by
        dsimp only [r_u, u_cut]
        have hm : min (min (s_tip / 4) r_dom) δ_near ≤ s_tip / 4 :=
          le_trans (min_le_left _ _) (min_le_left _ _)
        linarith [hL_tip_pos, hm]
      dsimp only [L_trans, y] at h1
      linarith [(abs_le.mp h1).1, hru_lt, hL_tip_pos]
    have hLy_cl : (L y, y) ∈ 𝒟_closed := ⟨hy_in_ρ x hx_cl, hLy_pos.le, le_rfl⟩
    have hH_sym_bdry : ∀ i j : Fin 3,
        H_sym i j (L_trans x, x) = patchSyncMetric3 g4 A.Z (L y, y) i j := by
      intro i j
      have hle_g : L_trans x ≤ L_glob x := by
        dsimp only [L_glob]; rw [hclamp_id x hx_cl]
      have hΦ_bdry : Φ_aff (L_trans x, x) = (L y, y) := by
        dsimp only [Φ_aff, L_trans, y]; ext <;> simp
      have hr1 : H_raw i j (L_trans x, x) = patchSyncMetric3 g4 A.Z (L y, y) i j := by
        dsimp only [H_raw]
        rw [(hH_ext_each i j).2.2.1 (L_trans x, x) hle_g]
        dsimp only [J_trans, chainSpatialJet3]
        rw [hΦ_bdry, (hjet_props i j 0 []).1 (L y, y) hLy_cl hLy_D]
        rfl
      have hr2 : H_raw j i (L_trans x, x) = patchSyncMetric3 g4 A.Z (L y, y) i j := by
        dsimp only [H_raw]
        rw [(hH_ext_each j i).2.2.1 (L_trans x, x) hle_g]
        dsimp only [J_trans, chainSpatialJet3]
        rw [hΦ_bdry, (hjet_props j i 0 []).2.1 (L y, y) hLy_cl,
          (hjet_props i j 0 []).1 (L y, y) hLy_cl hLy_D]
        rfl
      dsimp only [H_sym]; rw [hr1, hr2]; ring
    dsimp only [g_bar]
    rw [admSpatialBlock4_mkSyncMetric4]
    have hquad_eq :
        dotProduct (fun i => v i)
          ((h3_per (mkSpacetimePt4 (L_trans x) x)).mulVec (fun i => v i)) =
        dotProduct (fun i => (Q_clm v) i)
          ((patchSyncMetric3 g4 A.Z (L y, y)).mulVec (fun i => (Q_clm v) i)) := by
      have hz_zero : (mkSpacetimePt4 (L_trans x) x) 0 = L_trans x := mkSpacetimePt4_zero _ _
      have hz_sp : spatialPart4 (mkSpacetimePt4 (L_trans x) x) = x :=
        spatialPart4_mkSpacetimePt4 _ _
      have hh3_b : ∀ A_idx B_idx : Fin 3,
          h3_per (mkSpacetimePt4 (L_trans x) x) A_idx B_idx =
            ∑ i : Fin 3, ∑ j : Fin 3,
              Q i A_idx * patchSyncMetric3 g4 A.Z (L y, y) i j * Q j B_idx := by
        intro A_idx B_idx
        rw [hh3_inner_eq (mkSpacetimePt4 (L_trans x) x)
          (by rw [hz_zero]; exact hLu_abs) (by rw [hz_sp]; exact hx.1) A_idx B_idx,
          hz_zero, hz_sp]
        dsimp only [h_ext]
        simp_rw [hH_sym_bdry]
      have hQ_apply : ∀ (w : Vec3) (i : Fin 3), (Q_clm w) i = ∑ k : Fin 3, Q i k * w k :=
        fun w i => by dsimp only [Q_clm, Q]; rw [tipTriadCLM3_apply]; rfl
      dsimp only [dotProduct, Matrix.mulVec]
      simp only [hh3_b, hQ_apply, Fin.sum_univ_three]
      ring
    rw [hquad_eq]
    exact hsp_y
  -- 7. Tip ray convergence `u ↑ 0` and late open cone coverage `fullOpenCone4 a_cone ⊆ tipToConeMap '' U_sub_tip`.
  have htip_ray_tend0 :
      Filter.Tendsto (fun u : ℝ => tipToConeMap (mkSpacetimePt4 u 0)) (𝓝[<] 0) (nhds 0) := by
    have hfn : (fun u : ℝ => tipToConeMap (mkSpacetimePt4 u 0)) =
        (fun s : ℝ => patchPos4 A.Z (s, y_tip)) ∘ fun u : ℝ => s_tip + u := by
      funext u
      dsimp only [tipToConeMap, Φ_aff, zToUX, Function.comp_def]
      simp only [ContinuousLinearMap.prod_apply, spatialPartCLM4_apply,
        spatialPart4_mkSpacetimePt4, map_zero, add_zero]
      change patchPos4 A.Z (s_tip + (mkSpacetimePt4 u 0) 0, y_tip) = _
      rw [mkSpacetimePt4_zero]
    rw [hfn]
    have hnhds : Filter.Tendsto (fun u : ℝ => s_tip + u) (𝓝[<] 0) (𝓝[<] s_tip) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa only [add_zero] using
          (tendsto_const_nhds.add tendsto_id :
            Filter.Tendsto (fun u : ℝ => s_tip + u) (nhds 0) (nhds (s_tip + 0))).mono_left
            nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with u (hu : u < 0)
        change s_tip + u < s_tip; linarith
    exact htip_tend0.comp hnhds
  have hlate_cone_cov :
      ∃ a_cone : ℝ, 0 < a_cone ∧ a_cone ≤ A.a ∧ a_cone ≤ R ∧
        fullOpenCone4 a_cone ⊆ tipToConeMap '' U_sub_tip := by
    let C_sh : ℝ := 15 * Λ ^ 2 * A.C_boot * R ^ ((1 : ℝ) / 10000)
    have hCsh_pos : 0 < C_sh := by
      dsimp only [C_sh]
      have hC_pos : 0 < A.C_boot := lt_of_lt_of_le zero_lt_one A.hC_boot
      have hrp : 0 < R ^ ((1 : ℝ) / 10000) := Real.rpow_pos_of_pos hR _
      positivity
    let r_min : ℝ := min r_u r_x
    have hrmin_pos : 0 < r_min := lt_min hru_pos hrx_pos
    let M_sh : ℝ := (2 * Real.sqrt Λ + 1) * C_sh
    have hMsh_pos : 0 < M_sh := by dsimp only [M_sh]; positivity
    let a_raw : ℝ := (r_min / (2 * M_sh)) ^ ((10000 : ℝ) / 9999)
    have haraw_pos : 0 < a_raw := Real.rpow_pos_of_pos (div_pos hrmin_pos (by positivity)) _
    let a_cone : ℝ := min (min A.a R) a_raw
    have hacone_pos : 0 < a_cone := lt_min (lt_min A.ha_pos hR) haraw_pos
    refine ⟨a_cone, hacone_pos,
      le_trans (min_le_left _ _) (min_le_left _ _),
      le_trans (min_le_left _ _) (min_le_right _ _), fun q hq => ?_⟩
    have hqa_le : a_cone ≤ A.a := le_trans (min_le_left _ _) (min_le_left _ _)
    have hq_Aa : q ∈ fullOpenCone4 A.a :=
      ⟨lt_of_lt_of_le (by linarith [hq.1, hqa_le]) le_rfl, hq.2.1, hq.2.2⟩
    have hEq_full : E_inv q ∈ patchFullDomain R A.a A.𝒟_open A.Z := hbij_inv.mapsTo hq_Aa
    obtain ⟨_, _, hs_q_lt⟩ := hEq_full
    let s_q : ℝ := (E_inv q).1
    let y_q : Vec3 := (E_inv q).2
    let u_q : ℝ := s_q - s_tip
    let x_q : Vec3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm (Q_inv.mulVec fun i => y_q i - y_tip i)
    have hQx_q : Q_clm x_q = y_q - y_tip := by
      ext i
      rw [tipTriadCLM3_apply]
      change (Q.mulVec (Q_inv.mulVec fun j => y_q j - y_tip j)) i = y_q i - y_tip i
      rw [Matrix.mulVec_mulVec, hQ_Qinv, Matrix.one_mulVec]
    have hsh_q := hEinv_shrink q hq_Aa
    have htau_pos : 0 < -q 0 := neg_pos.mpr hq.2.1
    have htau_lt : -q 0 < a_raw :=
      lt_of_lt_of_le (by linarith [hq.1]) (min_le_right _ _)
    have hrpow_lt : (-q 0) ^ ((9999 : ℝ) / 10000) < r_min / (2 * M_sh) := by
      calc (-q 0) ^ ((9999 : ℝ) / 10000)
          < a_raw ^ ((9999 : ℝ) / 10000) :=
            Real.rpow_lt_rpow htau_pos.le htau_lt (by norm_num)
        _ = r_min / (2 * M_sh) := by
            dsimp only [a_raw]
            rw [← Real.rpow_mul (div_nonneg hrmin_pos.le (by positivity))]
            norm_num
    have hM_prod_lt : M_sh * (-q 0) ^ ((9999 : ℝ) / 10000) < r_min := by
      have hm := mul_lt_mul_of_pos_left hrpow_lt hMsh_pos
      have hr : M_sh * (r_min / (2 * M_sh)) = r_min / 2 := by
        field_simp [hMsh_pos.ne']
      rw [hr] at hm; linarith [hrmin_pos]
    have hu_abs_lt : |u_q| < r_u := by
      have h1 : |u_q| ≤ ‖E_inv q - (s_tip, y_tip)‖ := by
        rw [← dist_eq_norm (E_inv q) (s_tip, y_tip), Prod.dist_eq, ← Real.dist_eq]
        exact le_max_left _ _
      have h2 : C_sh * (-q 0) ^ ((9999 : ℝ) / 10000) ≤ M_sh * (-q 0) ^ ((9999 : ℝ) / 10000) := by
        have hrp_nn : 0 ≤ (-q 0) ^ ((9999 : ℝ) / 10000) := Real.rpow_nonneg htau_pos.le _
        exact mul_le_mul_of_nonneg_right (by dsimp only [M_sh]; nlinarith [hsqrtΛ_pos, hCsh_pos]) hrp_nn
      exact lt_of_le_of_lt (le_trans h1 (le_trans hsh_q h2))
        (lt_of_lt_of_le hM_prod_lt (min_le_left _ _))
    have hx_norm_lt : ‖x_q‖ < r_x := by
      have h1 : ‖y_q - y_tip‖ ≤ ‖E_inv q - (s_tip, y_tip)‖ := by
        rw [← dist_eq_norm y_q y_tip, ← dist_eq_norm (E_inv q) (s_tip, y_tip), Prod.dist_eq]
        exact le_max_right _ _
      have h2 : ‖x_q‖ ≤ 2 * Real.sqrt Λ * ‖Q_clm x_q‖ := by
        have hlo := (hQ_norm x_q).1
        have hm := mul_le_mul_of_nonneg_left hlo (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt Λ)
        have hr : 2 * Real.sqrt Λ * ((2 * Real.sqrt Λ)⁻¹ * ‖x_q‖) = ‖x_q‖ := by
          field_simp [hsqrtΛ_pos.ne']
        rwa [hr] at hm
      rw [hQx_q] at h2
      have h3 : 2 * Real.sqrt Λ * (C_sh * (-q 0) ^ ((9999 : ℝ) / 10000)) ≤
          M_sh * (-q 0) ^ ((9999 : ℝ) / 10000) := by
        rw [← mul_assoc]
        have hrp_nn : 0 ≤ (-q 0) ^ ((9999 : ℝ) / 10000) := Real.rpow_nonneg htau_pos.le _
        exact mul_le_mul_of_nonneg_right (by dsimp only [M_sh]; linarith [hCsh_pos]) hrp_nn
      have h4 : ‖x_q‖ ≤ M_sh * (-q 0) ^ ((9999 : ℝ) / 10000) :=
        le_trans h2 (le_trans (mul_le_mul_of_nonneg_left (le_trans h1 hsh_q) (by positivity)) h3)
      exact lt_of_le_of_lt h4 (lt_of_lt_of_le hM_prod_lt (min_le_right _ _))
    let z_q : SpacetimePt4 := mkSpacetimePt4 u_q x_q
    refine ⟨z_q, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · rw [mkSpacetimePt4_zero]; linarith [(abs_lt.mp hu_abs_lt).1]
      · rw [mkSpacetimePt4_zero, spatialPart4_mkSpacetimePt4]
        dsimp only [L_trans, u_q]
        rw [hQx_q, add_sub_cancel]; linarith [hs_q_lt]
      · rw [spatialPart4_mkSpacetimePt4, Metric.mem_ball, dist_zero_right]
        exact hx_norm_lt
    · dsimp only [tipToConeMap, Φ_aff, zToUX, z_q]
      have hux : ((coordCLM4 0).prod spatialPartCLM4) (mkSpacetimePt4 u_q x_q) = (u_q, x_q) := by
        apply Prod.ext
        · rfl
        · rw [ContinuousLinearMap.prod_apply, spatialPartCLM4_apply, spatialPart4_mkSpacetimePt4]
      rw [hux]
      dsimp only [u_q]
      rw [hQx_q, add_sub_cancel, add_sub_cancel]
      exact hright_inv q hq_Aa
  refine ⟨{
    y_tip := y_tip
    hy_tip := hy_tip
    s_tip := s_tip
    hs_tip_eq := rfl
    hs_tip_pos := hL_tip_pos
    H_tip := H_tip
    hH_tip_pos := hH_pos
    hH_tip_spec := hH_spec
    r_u := r_u
    r_x := r_x
    P_box := P_box
    hru_pos := hru_pos
    hrx_pos := hrx_pos
    hrx_le_ru := hrx_le_ru
    hru_le_stip4 := by
      have h1 : 8 * r_u ≤ u_cut := by
        dsimp only [r_u]
        linarith [min_le_left (min u_cut r_dom) δ_near, min_le_left u_cut r_dom]
      dsimp only [u_cut] at h1
      linarith [hL_tip_pos]
    hy_in_ball_a := fun x hx =>
      Metric.closedBall_subset_ball hρ_lt_a
        (hy_in_ρ x (Metric.closedBall_subset_closedBall (by
          have h1 : 8 * r_u ≤ r_dom := by
            dsimp only [r_u]
            linarith [min_le_left (min u_cut r_dom) δ_near, min_le_right u_cut r_dom]
          linarith [hrx_le_ru, hru_pos]) hx))
    hP_eq := rfl
    L_trans := L_trans
    hL_trans_def := fun _ => rfl
    hL_trans_zero := hL_trans_zero
    hL_trans_lip := hL_trans_lip_2rx
    hL_trans_bd := hL_trans_bd_2rx
    g_bar := g_bar
    hg_bar_cd := hg_bar_cd
    hg_bar_lorentz := hg_bar_lorentz
    hg_bar_sync := fun z => ⟨rfl, fun i => ⟨mkSyncMetric4_zero_spatial _ z i,
      mkSyncMetric4_spatial_zero _ z i⟩⟩
    hg_bar_per := hg_bar_per
    hg_bar_near_mink := hg_bar_near
    hg_bar_tip := hg_bar_tip
    tipToConeMap := tipToConeMap
    htipToCone_def := fun z => by
      dsimp only [tipToConeMap, Φ_aff, zToUX]
      rw [ContinuousLinearMap.prod_apply, spatialPartCLM4_apply]
      rfl
    U_sub_tip := U_sub_tip
    hU_sub_def := rfl
    hU_sub_open := hU_sub_open
    htipToCone_cd := htipToCone_cd
    htipToCone_inj := htipToCone_inj
    htipToCone_maps := htipToCone_maps
    htipToCone_maps_adm := htipToCone_maps_adm
    htipToCone_jac_unit := htipToCone_jac_unit
    hg_bar_pullback_eq := hg_bar_pullback_eq
    hg_bar_vacuum_sub := hg_bar_vacuum_sub
    hL_off_tip_cd := hL_off_tip_cd
    hL_off_tip_spacelike := hL_off_tip_spacelike
    htip_ray_tend0 := htip_ray_tend0
    hlate_cone_cov := hlate_cone_cov
  }⟩

end TruthMines.VacuumShrinkingEndContinuation
end

