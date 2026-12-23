module

public import TruthMines.StrongCosmicCensorship.BoundaryChart
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Polarized Double-Null Curvature Obstruction to `C⁰ ∩ W^{1,p}_{loc}` Extensions (`2 < p < ∞`)

Polarized Double-Null Tidal Curvature Obstruction (`not_isFutureC0W1pLocExtendible4_of_tidalBlowUp`):
Let `(M, g, T)` be a smooth four-dimensional time-oriented Lorentzian manifold satisfying
`HasCompactCausalDiamonds4 g T` and equipped with an `IntrinsicDoubleNullTidalStructure4 g T (p / (p - 1))`
(`2 < p < ∞`, dual exponent `p / (p - 1) ∈ (1, 2)`): global double-null optical functions
`V_opt ∈ (-V_max, 0)` (with `dV_opt > 0` on future-timelike vectors, `hdV_pos_on_future`) and
`U_aff > 0` with collinear outgoing null `1`-form `w₀ = -lam_lapse dU_aff` (`hw₀_collinear`) and
positive lapse bounded above by a continuous function of `U_aff` (`0 < lam_lapse p ≤ Φ_lapse (U_aff p)`,
`hlam_pos`, `hlam_le`), future completeness along bounded-speed curves away from `{V_opt = 0}`
(`hfuture_complete`), ray-ODE bounds (`hray_ode_U`, `hray_ode_V`) controlled by
`H_opt ∈ L^1(-V_max, 0)` and `C_opt ≥ 0` (with `C_opt / U_aff^2` and `C_opt` cross-terms),
`U_aff`-band-uniform `L^{p/(p-1)}(-V_max, 0)` covariant coframe connection bounds (`hconn_band`,
`hH_conn_lq`), and a polarized 8-term semi-orthonormal lowered Riemann decomposition (`hR_decomp`,
with traceless incoming tidal block `R₁₂₁₂ = -R₁₃₁₃`, vanishing mixed polarization `R₁₂₁₃ = 0`,
`L^1(-V_max, 0)` non-principal curvature remainder `H_rem`, and a continuous nonnegative lower
envelope `R_low ≥ 0` satisfying the one-signed band lower bound `c_low_band * R_low (V_opt p) ≤ R₁₃₁₃`).
If the truncated incoming tidal curvature integral `σ ↦ ∫_{v ∈ (-δ, -σ)} R_low(v) dv` fails to lie
in `L^p(0, δ)` for every `δ ∈ (0, V_max)`, then `(M, g, T)` admits no future `C⁰ ∩ W^{1,p}_{loc}`
Lorentzian extension into any connected Hausdorff smooth four-manifold `(M_ext, g_ext)` (with no
symmetry and no field equation assumed on `(M_ext, g_ext)`, and no parallel vector or bivector
required on `(M, g)`).
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Topology MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal BigOperators Matrix

namespace TruthMines.StrongCosmicCensorship

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.ChartFrame
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.BlackHoleUniqueness
open TruthMines.BlackHoleUniqueness.ManifoldConnection
open TruthMines.BlackHoleUniqueness.ManifoldCurvature

local notation "I₄" => 𝓘(ℝ, Vec4)

/-! ## Section 1: Coframe Gram Inverse, Coframe Boost Bounds, and Intrinsic Chart Bridges -/

/-- Canonical `4 × 4` semi-orthonormal double-null Gram matrix
`J = [[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]` satisfying `J² = 1`. -/
def doubleNullGramMat4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(0 : ℝ), 1, 0, 0;
     1, 0, 0, 0;
     0, 0, 1, 0;
     0, 0, 0, 1]

lemma doubleNullGramMat4_mul_self :
    doubleNullGramMat4 * doubleNullGramMat4 = (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [doubleNullGramMat4, Matrix.mul_apply, Fin.sum_univ_four]

/-- Pure `4 × 4` matrix algebra: whenever `G = w₀ ξᵀ + ξ w₀ᵀ + e₁ e₁ᵀ + e₂ e₂ᵀ` is invertible,
the coframe rows `(w₀, ξ, e₁, e₂)` automatically satisfy `C * G⁻¹ * Cᵀ = doubleNullGramMat4`,
yielding all seven inverse-metric pairing identities of `BoostBivectorAlgebra`. -/
theorem coframe_inv_covectorPair4
    {G : Matrix (Fin 4) (Fin 4) ℝ} {w₀ ξ e₁ e₂ : Fin 4 → ℝ}
    (hG : ∀ a b : Fin 4, G a b = w₀ a * ξ b + ξ a * w₀ b + e₁ a * e₁ b + e₂ a * e₂ b)
    (hdet : G.det ≠ 0) :
    covectorPair4 G⁻¹ w₀ w₀ = 0 ∧
    covectorPair4 G⁻¹ ξ ξ = 0 ∧
    covectorPair4 G⁻¹ w₀ ξ = 1 ∧
    covectorPair4 G⁻¹ ξ e₁ = 0 ∧
    covectorPair4 G⁻¹ ξ e₂ = 0 ∧
    covectorPair4 G⁻¹ e₁ e₁ = 1 ∧
    covectorPair4 G⁻¹ e₂ e₂ = 1 ∧
    covectorPair4 G⁻¹ e₁ e₂ = 0 := by
  let C : Matrix (Fin 4) (Fin 4) ℝ :=
    !![w₀ 0, w₀ 1, w₀ 2, w₀ 3;
       ξ 0, ξ 1, ξ 2, ξ 3;
       e₁ 0, e₁ 1, e₁ 2, e₁ 3;
       e₂ 0, e₂ 1, e₂ 2, e₂ 3]
  let J : Matrix (Fin 4) (Fin 4) ℝ := doubleNullGramMat4
  have hG_eq : G = Cᵀ * J * C := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [C, J, doubleNullGramMat4, Matrix.mul_apply, Fin.sum_univ_four, hG] <;> ring
  have hG_unit : IsUnit G.det := isUnit_iff_ne_zero.mpr hdet
  have hC_ne : C.det ≠ 0 := by
    intro h0
    apply hdet
    rw [hG_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul, zero_mul]
  have hCT_unit : IsUnit Cᵀ.det := by
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr hC_ne
  have hGG : (Cᵀ * J * C) * G⁻¹ = 1 := by
    rw [← hG_eq]
    exact Matrix.mul_nonsing_inv G hG_unit
  have hJ_inv : J * C * G⁻¹ = (Cᵀ)⁻¹ := by
    calc J * C * G⁻¹
        = ((Cᵀ)⁻¹ * Cᵀ) * (J * C * G⁻¹) := by
          rw [Matrix.nonsing_inv_mul Cᵀ hCT_unit, Matrix.one_mul]
      _ = (Cᵀ)⁻¹ * ((Cᵀ * J * C) * G⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = (Cᵀ)⁻¹ := by rw [hGG, Matrix.mul_one]
  have hCGC : C * G⁻¹ * Cᵀ = J := by
    calc C * G⁻¹ * Cᵀ
        = (J * J) * C * G⁻¹ * Cᵀ := by
          rw [doubleNullGramMat4_mul_self, Matrix.one_mul]
      _ = J * (J * C * G⁻¹) * Cᵀ := by
          simp only [Matrix.mul_assoc]
      _ = J * ((Cᵀ)⁻¹ * Cᵀ) := by
          rw [hJ_inv, Matrix.mul_assoc]
      _ = J := by
          rw [Matrix.nonsing_inv_mul Cᵀ hCT_unit, Matrix.mul_one]
  have hentry : ∀ i j : Fin 4, covectorPair4 G⁻¹ (fun a => C i a) (fun b => C j b) = J i j := by
    intro i j
    have hij : (C * G⁻¹ * Cᵀ) i j = J i j := congrArg (fun M => M i j) hCGC
    rw [← hij]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, covectorPair4]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => by ring
  have hc0 : (fun a => C 0 a) = w₀ := by ext a; fin_cases a <;> rfl
  have hc1 : (fun a => C 1 a) = ξ := by ext a; fin_cases a <;> rfl
  have hc2 : (fun a => C 2 a) = e₁ := by ext a; fin_cases a <;> rfl
  have hc3 : (fun a => C 3 a) = e₂ := by ext a; fin_cases a <;> rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [hc0, J, doubleNullGramMat4] using hentry 0 0
  · simpa [hc1, J, doubleNullGramMat4] using hentry 1 1
  · simpa [hc0, hc1, J, doubleNullGramMat4] using hentry 0 1
  · simpa [hc1, hc2, J, doubleNullGramMat4] using hentry 1 2
  · simpa [hc1, hc3, J, doubleNullGramMat4] using hentry 1 3
  · simpa [hc2, J, doubleNullGramMat4] using hentry 2 2
  · simpa [hc3, J, doubleNullGramMat4] using hentry 3 3
  · simpa [hc2, hc3, J, doubleNullGramMat4] using hentry 2 3

lemma abs_le_of_sq_le4 {x c : ℝ} (hc : 0 ≤ c) (h : x ^ 2 ≤ c ^ 2) : |x| ≤ c := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hc]
  exact Real.sqrt_le_sqrt h

/-- Pointwise Euclidean component bounds on `(w₀, ξ, e₁, e₂)` and `spatialGaugeShift4` across
arbitrary boosts `q = (e₁ 0 / ξ 0)² + (e₂ 0 / ξ 0)²` on a `(1 / 500)`-nearly-Minkowski metric. -/
lemma coframe_component_bounds4
    {G : Matrix (Fin 4) (Fin 4) ℝ} {w₀ ξ e₁ e₂ : Fin 4 → ℝ}
    (hsymm : G⁻¹.IsSymm)
    (hclose : ∀ a b : Fin 4, |G⁻¹ a b - minkowskiInvMat4 a b| ≤ (1 / 500 : ℝ))
    (hG : ∀ a b : Fin 4, G a b = w₀ a * ξ b + ξ a * w₀ b + e₁ a * e₁ b + e₂ a * e₂ b)
    (hG00_lo : (-2 : ℝ) ≤ G 0 0) (hG00_hi : G 0 0 < 0)
    (hdet : G.det ≠ 0)
    {b_half b_two : ℝ} (hb_half : 0 < b_half)
    (hξ_lo : b_half ≤ ξ 0) (hξ_hi : ξ 0 ≤ b_two) :
    let q := (e₁ 0 / ξ 0) ^ 2 + (e₂ 0 / ξ 0) ^ 2
    let M_b := 1 + b_half⁻¹ + b_two
    (∀ a : Fin 4, |ξ a / ξ 0| ≤ 2) ∧
    (∀ a : Fin 4, |spatialGaugeShift4 ξ e₁ a| ≤ 2) ∧
    (∀ a : Fin 4, |spatialGaugeShift4 ξ e₂ a| ≤ 2) ∧
    (∀ a b : Fin 4, |normalizedNullBivector4 ξ e₁ a b| ≤ 3) ∧
    (∀ a b : Fin 4, |normalizedNullBivector4 ξ e₂ a b| ≤ 3) ∧
    (∀ a : Fin 4, |ξ a| ≤ 2 * M_b) ∧
    (∀ a : Fin 4, |e₁ a| ≤ 4 * M_b * (1 + q)) ∧
    (∀ a : Fin 4, |e₂ a| ≤ 4 * M_b * (1 + q)) ∧
    (∀ a : Fin 4, |w₀ a| ≤ 4 * M_b * (1 + q)) := by
  have hξ0_pos : 0 < ξ 0 := lt_of_lt_of_le hb_half hξ_lo
  have hξ0_ne : ξ 0 ≠ 0 := ne_of_gt hξ0_pos
  have hb_two_pos : 0 < b_two := lt_of_lt_of_le hξ0_pos hξ_hi
  obtain ⟨hw₀₀, hξξ, _, hξe₁, hξe₂, he₁₁, he₂₂, he₁₂⟩ := coframe_inv_covectorPair4 hG hdet
  set q := (e₁ 0 / ξ 0) ^ 2 + (e₂ 0 / ξ 0) ^ 2
  set M_b := 1 + b_half⁻¹ + b_two
  have hq_nn : 0 ≤ q := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have h1q_ge1 : (1 : ℝ) ≤ 1 + q := by linarith
  have hM_ge1 : (1 : ℝ) ≤ M_b := by
    have : 0 ≤ b_half⁻¹ + b_two := add_nonneg (inv_nonneg.mpr hb_half.le) hb_two_pos.le
    dsimp [M_b]; linarith
  have hξ_le_M : ξ 0 ≤ M_b := by
    have : 0 ≤ 1 + b_half⁻¹ := by positivity
    dsimp [M_b]; linarith
  have hinv_le_M : (ξ 0)⁻¹ ≤ M_b := by
    have h1 : (ξ 0)⁻¹ ≤ b_half⁻¹ := inv_anti₀ hb_half hξ_lo
    dsimp [M_b]; linarith
  -- 1. |ξ a / ξ 0| ≤ 2
  have hξ_norm := (null_covector_norm_bounds4 hclose hξξ).2
  have hξ_rat : ∀ a : Fin 4, |ξ a / ξ 0| ≤ 2 := by
    intro a
    have hsq_le : (ξ a) ^ 2 ≤ ∑ c : Fin 4, (ξ c) ^ 2 :=
      Finset.single_le_sum (fun c _ => sq_nonneg (ξ c)) (Finset.mem_univ a)
    have hdiv : (ξ a / ξ 0) ^ 2 ≤ 2 ^ 2 := by
      rw [div_pow, div_le_iff₀ (sq_pos_of_pos hξ0_pos)]
      linarith [sq_nonneg (ξ 0)]
    exact abs_le_of_sq_le4 two_pos.le hdiv
  -- 2. |spatialGaugeShift4 ξ e_A a| ≤ 2
  have hshift_bound : ∀ e : Fin 4 → ℝ,
      covectorPair4 G⁻¹ ξ e = 0 → covectorPair4 G⁻¹ e e = 1 →
      ∀ a : Fin 4, |spatialGaugeShift4 ξ e a| ≤ 2 := by
    intro e hξe hee a
    let ê := spatialGaugeShift4 ξ e
    have hê0 : ê 0 = 0 := spatialGaugeShift4_zero hξ0_ne
    have hG_ξê : covectorPair4 G⁻¹ ξ ê = 0 := by
      change covectorPair4 G⁻¹ ξ (fun b => e b - (e 0 / ξ 0) * ξ b) = 0
      rw [covectorPair4_sub_right, hξe, hξξ]; ring
    have hG_êê : covectorPair4 G⁻¹ ê ê = 1 := by
      change covectorPair4 G⁻¹ (fun c => e c - (e 0 / ξ 0) * ξ c) ê = 1
      rw [covectorPair4_sub_left, hG_ξê]
      change covectorPair4 G⁻¹ e (fun b => e b - (e 0 / ξ 0) * ξ b) - _ = 1
      rw [covectorPair4_sub_right, hee, covectorPair4_symm hsymm e ξ, hξe]; ring
    -- Expand covectorPair4 G⁻¹ ê ê against minkowskiInvMat4 on {ê 0 = 0}
    have hmink : covectorPair4 minkowskiInvMat4 ê ê = ∑ c : Fin 4, (ê c) ^ 2 := by
      unfold covectorPair4
      simp only [Fin.sum_univ_four, minkowskiInvMat4_apply, hê0]
      norm_num
      ring
    have hdiff : |covectorPair4 G⁻¹ ê ê - covectorPair4 minkowskiInvMat4 ê ê| ≤
        (1 / 500 : ℝ) * (∑ c : Fin 4, |ê c|) ^ 2 := by
      have h1 : covectorPair4 G⁻¹ ê ê - covectorPair4 minkowskiInvMat4 ê ê =
          ∑ c : Fin 4, ∑ d : Fin 4, (G⁻¹ c d - minkowskiInvMat4 c d) * ê c * ê d := by
        unfold covectorPair4
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun d _ => by ring
      rw [h1]
      calc |∑ c : Fin 4, ∑ d : Fin 4, (G⁻¹ c d - minkowskiInvMat4 c d) * ê c * ê d|
          ≤ ∑ c : Fin 4, ∑ d : Fin 4, |(G⁻¹ c d - minkowskiInvMat4 c d) * ê c * ê d| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun c _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ c : Fin 4, ∑ d : Fin 4, (1 / 500 : ℝ) * |ê c| * |ê d| := by
            refine Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => ?_
            rw [abs_mul, abs_mul]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hclose c d) (abs_nonneg _)) (abs_nonneg _)
        _ = (1 / 500 : ℝ) * (∑ c : Fin 4, |ê c|) ^ 2 := by
            simp only [Fin.sum_univ_four]; ring
    have hcs : (∑ c : Fin 4, |ê c|) ^ 2 ≤ 4 * ∑ c : Fin 4, (ê c) ^ 2 := by
      simp only [Fin.sum_univ_four]
      nlinarith [sq_nonneg (|ê 0| - |ê 1|), sq_nonneg (|ê 0| - |ê 2|),
        sq_nonneg (|ê 0| - |ê 3|), sq_nonneg (|ê 1| - |ê 2|),
        sq_nonneg (|ê 1| - |ê 3|), sq_nonneg (|ê 2| - |ê 3|),
        sq_abs (ê 0), sq_abs (ê 1), sq_abs (ê 2), sq_abs (ê 3)]
    rw [hG_êê, hmink] at hdiff
    have hsum_le : ∑ c : Fin 4, (ê c) ^ 2 ≤ 4 := by
      have := (abs_le.mp hdiff).1
      linarith
    have ha_sq : (ê a) ^ 2 ≤ 2 ^ 2 :=
      (Finset.single_le_sum (fun c _ => sq_nonneg (ê c)) (Finset.mem_univ a)).trans
        (by linarith [hsum_le])
    exact abs_le_of_sq_le4 two_pos.le ha_sq
  have hê₁ := hshift_bound e₁ hξe₁ he₁₁
  have hê₂ := hshift_bound e₂ hξe₂ he₂₂
  -- 3. |normalizedNullBivector4 ξ e_A a b| ≤ 3
  have hbiv := boost_invariant_null_bivector_bounds4 hsymm hclose hξ0_ne
    hξξ hξe₁ hξe₂ he₁₁ he₂₂ he₁₂
  have hŴ_le : ∀ W : Matrix (Fin 4) (Fin 4) ℝ, bivectorFrobSq4 W ≤ 41 / 10 →
      ∀ a b : Fin 4, |W a b| ≤ 3 := by
    intro W hW a b
    have h1 : (W a b) ^ 2 ≤ bivectorFrobSq4 W := by
      unfold bivectorFrobSq4
      refine (Finset.single_le_sum (fun ν _ => sq_nonneg (W a ν)) (Finset.mem_univ b)).trans ?_
      exact Finset.single_le_sum (fun μ _ => Finset.sum_nonneg fun ν _ => sq_nonneg (W μ ν))
        (Finset.mem_univ a)
    exact abs_le_of_sq_le4 (by norm_num) (h1.trans (by linarith [hW]))
  -- 4. |ξ a| ≤ 2 * M_b, |e_A a| ≤ 4 * M_b * (1 + q), |w₀ a| ≤ 4 * M_b * (1 + q)
  have hξ_abs : ∀ a : Fin 4, |ξ a| ≤ 2 * M_b := by
    intro a
    have h1 := hξ_rat a
    rw [abs_div, abs_of_pos hξ0_pos, div_le_iff₀ hξ0_pos] at h1
    linarith
  have hr₁_le : |e₁ 0 / ξ 0| ≤ 1 + q := by
    have h1 : (e₁ 0 / ξ 0) ^ 2 ≤ q := le_add_of_nonneg_right (sq_nonneg _)
    nlinarith [sq_nonneg (|e₁ 0 / ξ 0| - 1), sq_abs (e₁ 0 / ξ 0)]
  have hr₂_le : |e₂ 0 / ξ 0| ≤ 1 + q := by
    have h1 : (e₂ 0 / ξ 0) ^ 2 ≤ q := le_add_of_nonneg_left (sq_nonneg _)
    nlinarith [sq_nonneg (|e₂ 0 / ξ 0| - 1), sq_abs (e₂ 0 / ξ 0)]
  have he₁_abs : ∀ a : Fin 4, |e₁ a| ≤ 4 * M_b * (1 + q) := by
    intro a
    have hid : e₁ a = spatialGaugeShift4 ξ e₁ a + (e₁ 0 / ξ 0) * ξ a := by
      unfold spatialGaugeShift4; ring
    rw [hid]
    calc |spatialGaugeShift4 ξ e₁ a + (e₁ 0 / ξ 0) * ξ a|
        ≤ |spatialGaugeShift4 ξ e₁ a| + |e₁ 0 / ξ 0| * |ξ a| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ 2 + (1 + q) * (2 * M_b) :=
          add_le_add (hê₁ a) (mul_le_mul hr₁_le (hξ_abs a) (abs_nonneg _) (by positivity))
      _ ≤ 2 * M_b * (1 + q) + (1 + q) * (2 * M_b) := by
          have h1 : (1 : ℝ) ≤ M_b * (1 + q) := one_le_mul_of_one_le_of_one_le hM_ge1 h1q_ge1
          linarith only [h1]
      _ = 4 * M_b * (1 + q) := by ring
  have he₂_abs : ∀ a : Fin 4, |e₂ a| ≤ 4 * M_b * (1 + q) := by
    intro a
    have hid : e₂ a = spatialGaugeShift4 ξ e₂ a + (e₂ 0 / ξ 0) * ξ a := by
      unfold spatialGaugeShift4; ring
    rw [hid]
    calc |spatialGaugeShift4 ξ e₂ a + (e₂ 0 / ξ 0) * ξ a|
        ≤ |spatialGaugeShift4 ξ e₂ a| + |e₂ 0 / ξ 0| * |ξ a| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ 2 + (1 + q) * (2 * M_b) :=
          add_le_add (hê₂ a) (mul_le_mul hr₂_le (hξ_abs a) (abs_nonneg _) (by positivity))
      _ ≤ 2 * M_b * (1 + q) + (1 + q) * (2 * M_b) := by
          have h1 : (1 : ℝ) ≤ M_b * (1 + q) := one_le_mul_of_one_le_of_one_le hM_ge1 h1q_ge1
          linarith only [h1]
      _ = 4 * M_b * (1 + q) := by ring
  have hw₀_abs : ∀ a : Fin 4, |w₀ a| ≤ 4 * M_b * (1 + q) := by
    intro a
    have hmon := coframe_time_monotone_and_boost_bounds4 hG hG00_hi hξ0_pos
    have hw₀_norm := (null_covector_norm_bounds4 hclose hw₀₀).2
    have hw₀0_le : -w₀ 0 ≤ 2 * M_b * (1 + q) := by
      rw [hmon.2.2.2]
      have h1 : (-G 0 0 + (ξ 0) ^ 2 * q) / (2 * ξ 0) =
          (-G 0 0) / 2 * (ξ 0)⁻¹ + (ξ 0 / 2) * q := by
        field_simp [hξ0_ne]
      rw [h1]
      have hA : (-G 0 0) / 2 * (ξ 0)⁻¹ ≤ 1 * M_b :=
        mul_le_mul (by linarith [hG00_lo]) hinv_le_M (inv_nonneg.mpr hξ0_pos.le) zero_le_one
      have hB : (ξ 0 / 2) * q ≤ M_b * q :=
        mul_le_mul_of_nonneg_right (by linarith [hξ_le_M, hξ0_pos]) hq_nn
      have hC : 0 ≤ M_b * (1 + q) := mul_nonneg (by linarith [hM_ge1]) (by linarith [h1q_ge1])
      linarith only [hA, hB, hC]
    have ha_sq : (w₀ a) ^ 2 ≤ (2 * (-w₀ 0)) ^ 2 := by
      have hle : (w₀ a) ^ 2 ≤ ∑ c : Fin 4, (w₀ c) ^ 2 :=
        Finset.single_le_sum (fun c _ => sq_nonneg (w₀ c)) (Finset.mem_univ a)
      have hrew : (2 * (-w₀ 0)) ^ 2 = 4 * (w₀ 0) ^ 2 := by ring
      rw [hrew]
      linarith only [hle, hw₀_norm, sq_nonneg (w₀ 0)]
    have ha_le : |w₀ a| ≤ 2 * (-w₀ 0) :=
      abs_le_of_sq_le4 (by linarith [hmon.1]) ha_sq
    linarith
  exact ⟨hξ_rat, hê₁, hê₂, hŴ_le _ hbiv.2.1, hŴ_le _ hbiv.2.2.2.1,
    hξ_abs, he₁_abs, he₂_abs, hw₀_abs⟩

/-- Intrinsic bridge between `CurvatureOperator.loweredRiemann` on `(M, g)` and the coordinate
expression `loweredRiemann4 (metricInChart4 g.toPseudoRiemannianMetric cp)` in any smooth chart
`cp ∈ IsManifold.maximalAtlas I₄ ∞ M`. -/
theorem loweredRiemann_chart_eq_loweredRiemann4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    (g : PseudoRiemannianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
    (hg : g.Compatible D) (ht : D.torsion = 0)
    (cp : OpenPartialHomeomorph M Vec4) (hcp : cp ∈ IsManifold.maximalAtlas I₄ ∞ M)
    {p : M} (hp : p ∈ cp.source) (a b c d : Fin 4) :
    (loweredRiemann g D (leviCivita_contMDiffOn g D hg ht) ht p).eval
        (AtlasChart.field cp (basisVec4 a) p)
        (AtlasChart.field cp (basisVec4 b) p)
        (AtlasChart.field cp (basisVec4 c) p)
        (AtlasChart.field cp (basisVec4 d) p) =
      loweredRiemann4 (metricInChart4 g cp) (cp p) a b c d := by
  rw [loweredRiemann_eval]
  obtain ⟨B, basis_eq, repr_eq⟩ := exists_chartBasis4 cp hcp hp
  let v := curvatureTensor D (leviCivita_contMDiffOn g D hg ht) ht p
    (AtlasChart.field cp (basisVec4 a) p)
    (AtlasChart.field cp (basisVec4 b) p)
    (AtlasChart.field cp (basisVec4 c) p)
  have hv_sum : v = ∑ lam : Fin 4,
      riemann4 (metricInChart4 g cp) (cp p) lam c a b •
        AtlasChart.field cp (basisVec4 lam) p := by
    conv_lhs => rw [← B.sum_equivFun v]
    refine Finset.sum_congr rfl fun lam _ => ?_
    rw [repr_eq v lam, basis_eq lam, curvatureTensor4_chart g D hg ht cp hcp hp lam c a b]
  change g.form p v (AtlasChart.field cp (basisVec4 d) p) = _
  rw [hv_sum, map_sum, FunLike.coe_sum, Finset.sum_apply]
  unfold loweredRiemann4
  refine Finset.sum_congr rfl fun lam _ => ?_
  simp only [map_smul, smul_apply, smul_eq_mul]
  have hmetric : g.form p (AtlasChart.field cp (basisVec4 lam) p)
      (AtlasChart.field cp (basisVec4 d) p) = metricInChart4 g cp (cp p) d lam := by
    rw [g.symmetric p]
    unfold metricInChart4
    dsimp only
    rw [cp.left_inv hp]
  rw [hmetric]
  ring

/-- Intrinsic evaluation `(∇_X α)(Y)(p) = X(α(Y))(p) - α_p(D_X Y)` of the covariant derivative
of a `1`-form `α` along tangent fields `X, Y` on `(M, g)`. -/
def covDeriv1FormEval4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
    (α : (q : M) → TangentSpace I₄ q →L[ℝ] ℝ)
    (X Y : PseudoRiemannianMetric.TangentField I₄ M) (p : M) : ℝ :=
  mvfderiv I₄ (fun q => α q (Y q)) p (X p) - α p (D Y p (X p))

/-- In every maximal-atlas chart `cp ∈ IsManifold.maximalAtlas I₄ ∞ M`, the coordinate partial
derivative `pderiv4 a α̃_μ(cp p)` splits into the chart Christoffel contraction plus the intrinsic
covariant derivative `covDeriv1FormEval4 D α (∂_a) (∂_μ) p`. -/
theorem pderiv4_chart1Form_eq
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    (g : PseudoRiemannianMetric I₄ M)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
    (hg : g.Compatible D) (ht : D.torsion = 0)
    (cp : OpenPartialHomeomorph M Vec4) (hcp : cp ∈ IsManifold.maximalAtlas I₄ ∞ M)
    (α : (q : M) → TangentSpace I₄ q →L[ℝ] ℝ)
    {p : M} (hp : p ∈ cp.source) (a μ : Fin 4) :
    pderiv4 a (fun z => α (cp.symm z) (AtlasChart.field cp (basisVec4 μ) (cp.symm z))) (cp p) =
      (∑ k : Fin 4, christoffel4 (metricInChart4 g cp) (cp p) k a μ *
        α p (AtlasChart.field cp (basisVec4 k) p)) +
      covDeriv1FormEval4 D α (AtlasChart.field cp (basisVec4 a))
        (AtlasChart.field cp (basisVec4 μ)) p := by
  have hrate := AtlasChart.rate cp hcp hp
    (fun q => α q (AtlasChart.field cp (basisVec4 μ) q)) (basisVec4 a)
  have hrate' : mvfderiv I₄ (fun q => α q (AtlasChart.field cp (basisVec4 μ) q)) p
      (AtlasChart.field cp (basisVec4 a) p) =
      pderiv4 a (fun z => α (cp.symm z) (AtlasChart.field cp (basisVec4 μ) (cp.symm z))) (cp p) :=
    hrate
  rw [← hrate']
  obtain ⟨B, basis_eq, repr_eq⟩ := exists_chartBasis4 cp hcp hp
  let v := D (AtlasChart.field cp (basisVec4 μ)) p (AtlasChart.field cp (basisVec4 a) p)
  have hv_sum : v = ∑ k : Fin 4,
      christoffel4 (metricInChart4 g cp) (cp p) k a μ •
        AtlasChart.field cp (basisVec4 k) p := by
    conv_lhs => rw [← B.sum_equivFun v]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [repr_eq v k, basis_eq k, ← connectionComponent4_eq_christoffel4 g D hg ht cp hcp hp k a μ]
    rfl
  have hα_v : α p v = ∑ k : Fin 4, christoffel4 (metricInChart4 g cp) (cp p) k a μ *
      α p (AtlasChart.field cp (basisVec4 k) p) := by
    rw [hv_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => by simp only [map_smul, smul_eq_mul]
  unfold covDeriv1FormEval4
  change mvfderiv I₄ (fun q => α q (AtlasChart.field cp (basisVec4 μ) q)) p
      (AtlasChart.field cp (basisVec4 a) p) =
    (∑ k : Fin 4, christoffel4 (metricInChart4 g cp) (cp p) k a μ *
      α p (AtlasChart.field cp (basisVec4 k) p)) +
    (mvfderiv I₄ (fun q => α q (AtlasChart.field cp (basisVec4 μ) q)) p
      (AtlasChart.field cp (basisVec4 a) p) - α p v)
  rw [hα_v]
  ring

/-! ## Section 2: Boost-Damped Test Array, `C¹` / `pderiv4` Bounds, and Optical Pullback `L^{p'}` -/

/-- Smooth positive-window bump equal to `1` on `[b_min, b_max]` and `0` outside
`(b_min / 2, 2 * b_max)` for `0 < b_min ≤ b_max`. -/
def boostWindowCutoff4 (b_min b_max : ℝ) (t : ℝ) : ℝ :=
  Real.smoothTransition ((2 / b_min) * (t - b_min / 2)) *
    (1 - Real.smoothTransition ((1 / b_max) * (t - b_max)))

lemma contDiff_boostWindowCutoff4 (b_min b_max : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (boostWindowCutoff4 b_min b_max) := by
  unfold boostWindowCutoff4
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (2 / b_min) * (t - b_min / 2)) :=
    contDiff_const.mul (contDiff_id.sub contDiff_const)
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (1 / b_max) * (t - b_max)) :=
    contDiff_const.mul (contDiff_id.sub contDiff_const)
  exact (Real.smoothTransition.contDiff.comp h1).mul
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp h2))

lemma boostWindowCutoff4_mem_Icc (b_min b_max t : ℝ) :
    boostWindowCutoff4 b_min b_max t ∈ Set.Icc (0 : ℝ) 1 := by
  unfold boostWindowCutoff4
  have ha0 : 0 ≤ Real.smoothTransition ((2 / b_min) * (t - b_min / 2)) :=
    Real.smoothTransition.nonneg _
  have ha1 : Real.smoothTransition ((2 / b_min) * (t - b_min / 2)) ≤ 1 :=
    Real.smoothTransition.le_one _
  have hb0 : 0 ≤ 1 - Real.smoothTransition ((1 / b_max) * (t - b_max)) := by
    linarith [Real.smoothTransition.le_one ((1 / b_max) * (t - b_max))]
  have hb1 : 1 - Real.smoothTransition ((1 / b_max) * (t - b_max)) ≤ 1 := by
    linarith [Real.smoothTransition.nonneg ((1 / b_max) * (t - b_max))]
  exact ⟨mul_nonneg ha0 hb0, by nlinarith⟩

lemma boostWindowCutoff4_eq_one {b_min b_max t : ℝ}
    (hb_min : 0 < b_min) (hbb : b_min ≤ b_max) (ht : t ∈ Set.Icc b_min b_max) :
    boostWindowCutoff4 b_min b_max t = 1 := by
  have hb_max : 0 < b_max := lt_of_lt_of_le hb_min hbb
  unfold boostWindowCutoff4
  have h1 : 1 ≤ (2 / b_min) * (t - b_min / 2) := by
    rw [div_mul_eq_mul_div, one_le_div hb_min]; linarith [ht.1]
  have h2 : (1 / b_max) * (t - b_max) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [ht.2])
  rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.zero_of_nonpos h2]
  ring

lemma boostWindowCutoff4_eq_zero_of_le {b_min b_max t : ℝ}
    (hb_min : 0 < b_min) (ht : t ≤ b_min / 2) :
    boostWindowCutoff4 b_min b_max t = 0 := by
  unfold boostWindowCutoff4
  have h1 : (2 / b_min) * (t - b_min / 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  rw [Real.smoothTransition.zero_of_nonpos h1, zero_mul]

lemma boostWindowCutoff4_eq_zero_of_ge {b_min b_max t : ℝ}
    (hb_max : 0 < b_max) (ht : 2 * b_max ≤ t) :
    boostWindowCutoff4 b_min b_max t = 0 := by
  unfold boostWindowCutoff4
  have h1 : 1 ≤ (1 / b_max) * (t - b_max) := by
    rw [one_div_mul_eq_div, one_le_div hb_max]; linarith
  rw [Real.smoothTransition.one_of_one_le h1, sub_self, mul_zero]

lemma exists_bound_deriv_boostWindowCutoff4 (b_min b_max : ℝ) :
    ∃ C_cut : ℝ, 0 ≤ C_cut ∧ ∀ t : ℝ, |deriv (boostWindowCutoff4 b_min b_max) t| ≤ C_cut := by
  obtain ⟨M_st, hM1, hM_st⟩ := exists_bound_deriv_smoothTransition4
  refine ⟨(|2 / b_min| + |1 / b_max|) * M_st, by positivity, fun t => ?_⟩
  let g₁ : ℝ → ℝ := fun s => (2 / b_min) * (s - b_min / 2)
  let g₂ : ℝ → ℝ := fun s => (1 / b_max) * (s - b_max)
  let f₁ : ℝ → ℝ := fun s => Real.smoothTransition (g₁ s)
  let f₂ : ℝ → ℝ := fun s => 1 - Real.smoothTransition (g₂ s)
  have hg₁ : HasDerivAt g₁ (2 / b_min) t := by
    simpa only [g₁, mul_one] using
      ((hasDerivAt_id' t).sub_const (b_min / 2)).const_mul (2 / b_min)
  have hg₂ : HasDerivAt g₂ (1 / b_max) t := by
    simpa only [g₂, mul_one] using
      ((hasDerivAt_id' t).sub_const b_max).const_mul (1 / b_max)
  have hst_diff : Differentiable ℝ Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp)
  have hf₁ : HasDerivAt f₁ (deriv Real.smoothTransition (g₁ t) * (2 / b_min)) t :=
    (hst_diff (g₁ t)).hasDerivAt.comp t hg₁
  have hf₂ : HasDerivAt f₂ (-(deriv Real.smoothTransition (g₂ t) * (1 / b_max))) t := by
    have hc2 : HasDerivAt (fun s => Real.smoothTransition (g₂ s))
        (deriv Real.smoothTransition (g₂ t) * (1 / b_max)) t :=
      HasDerivAt.comp t (hst_diff (g₂ t)).hasDerivAt hg₂
    simpa only [f₂] using hc2.const_sub 1
  have hprod : HasDerivAt (boostWindowCutoff4 b_min b_max)
      (deriv Real.smoothTransition (g₁ t) * (2 / b_min) * f₂ t +
       f₁ t * (-(deriv Real.smoothTransition (g₂ t) * (1 / b_max)))) t :=
    hf₁.mul hf₂
  rw [hprod.deriv]
  have hf₁_le : |f₁ t| ≤ 1 := by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have hf₂_le : |f₂ t| ≤ 1 := by
    have h0 : 0 ≤ f₂ t := by dsimp [f₂]; linarith [Real.smoothTransition.le_one (g₂ t)]
    rw [abs_of_nonneg h0]
    dsimp [f₂]; linarith [Real.smoothTransition.nonneg (g₂ t)]
  calc |deriv Real.smoothTransition (g₁ t) * (2 / b_min) * f₂ t +
          f₁ t * -(deriv Real.smoothTransition (g₂ t) * (1 / b_max))|
      ≤ |deriv Real.smoothTransition (g₁ t) * (2 / b_min) * f₂ t| +
          |f₁ t * -(deriv Real.smoothTransition (g₂ t) * (1 / b_max))| := abs_add_le _ _
    _ = |deriv Real.smoothTransition (g₁ t)| * |2 / b_min| * |f₂ t| +
          |f₁ t| * (|deriv Real.smoothTransition (g₂ t)| * |1 / b_max|) := by
          simp only [abs_mul, abs_neg]
    _ ≤ M_st * |2 / b_min| * 1 + 1 * (M_st * |1 / b_max|) := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul (mul_le_mul_of_nonneg_right (hM_st _) (abs_nonneg _))
              hf₂_le (abs_nonneg _) (by positivity)
          · exact mul_le_mul hf₁_le
              (mul_le_mul_of_nonneg_right (hM_st _) (abs_nonneg _)) (by positivity) zero_le_one
    _ = (|2 / b_min| + |1 / b_max|) * M_st := by ring

/-- Boost-damped `(1 + q)⁻⁴` normalized incoming null bivector test array
`T_test(y)_{abcd} = χ_b(ξ(y)_0)² (1 + q(y))⁻⁴ (Ŵ₂(y)_{ab} Ŵ₂(y)_{cd} - Ŵ₁(y)_{ab} Ŵ₁(y)_{cd})`. -/
def boostDampedTestArray4
    (b_min b_max : ℝ)
    (ξ e₁ e₂ : Vec4 → Fin 4 → ℝ)
    (y : Vec4) (a b c d : Fin 4) : ℝ :=
  let χ := boostWindowCutoff4 b_min b_max (ξ y 0)
  let q := (e₁ y 0 / ξ y 0) ^ 2 + (e₂ y 0 / ξ y 0) ^ 2
  let Ŵ₁ := normalizedNullBivector4 (ξ y) (e₁ y)
  let Ŵ₂ := normalizedNullBivector4 (ξ y) (e₂ y)
  χ ^ 2 * (1 + q)⁻¹ ^ 4 * (Ŵ₂ a b * Ŵ₂ c d - Ŵ₁ a b * Ŵ₁ c d)

lemma contDiffOn_boostDampedTestArray4
    {b_min b_max : ℝ} {ξ e₁ e₂ : Vec4 → Fin 4 → ℝ} {U : Set Vec4}
    (hξ_pos : ∀ y ∈ U, 0 < ξ y 0)
    (hξ_sm : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ξ y μ) U)
    (he₁_sm : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => e₁ y μ) U)
    (he₂_sm : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => e₂ y μ) U)
    (a b c d : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun y => boostDampedTestArray4 b_min b_max ξ e₁ e₂ y a b c d) U := by
  have hξ0_ne : ∀ y ∈ U, ξ y 0 ≠ 0 := fun y hy => ne_of_gt (hξ_pos y hy)
  have hχ : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => boostWindowCutoff4 b_min b_max (ξ y 0)) U :=
    (contDiff_boostWindowCutoff4 b_min b_max).comp_contDiffOn (hξ_sm 0)
  have hr₁ : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => e₁ y 0 / ξ y 0) U :=
    (he₁_sm 0).div (hξ_sm 0) hξ0_ne
  have hr₂ : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => e₂ y 0 / ξ y 0) U :=
    (he₂_sm 0).div (hξ_sm 0) hξ0_ne
  have h1q : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => 1 + ((e₁ y 0 / ξ y 0) ^ 2 + (e₂ y 0 / ξ y 0) ^ 2)) U :=
    contDiffOn_const.add ((hr₁.pow 2).add (hr₂.pow 2))
  have h1q_ne : ∀ y ∈ U, 1 + ((e₁ y 0 / ξ y 0) ^ 2 + (e₂ y 0 / ξ y 0) ^ 2) ≠ 0 := by
    intro y _
    have : 0 ≤ (e₁ y 0 / ξ y 0) ^ 2 + (e₂ y 0 / ξ y 0) ^ 2 :=
      add_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith
  have hdamp : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => (1 + ((e₁ y 0 / ξ y 0) ^ 2 + (e₂ y 0 / ξ y 0) ^ 2))⁻¹ ^ 4) U :=
    (h1q.inv h1q_ne).pow 4
  have hŴ : ∀ (e : Vec4 → Fin 4 → ℝ),
      (∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => e y μ) U) →
      ∀ i j : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
        (fun y => normalizedNullBivector4 (ξ y) (e y) i j) U := by
    intro e he i j
    unfold normalizedNullBivector4 simpleNullBivector4
    exact ((hξ_sm 0).inv hξ0_ne).mul (((hξ_sm i).mul (he j)).sub ((he i).mul (hξ_sm j))).neg
  have hbiv : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y =>
        normalizedNullBivector4 (ξ y) (e₂ y) a b * normalizedNullBivector4 (ξ y) (e₂ y) c d -
        normalizedNullBivector4 (ξ y) (e₁ y) a b * normalizedNullBivector4 (ξ y) (e₁ y) c d) U :=
    ((hŴ e₂ he₂_sm a b).mul (hŴ e₂ he₂_sm c d)).sub
      ((hŴ e₁ he₁_sm a b).mul (hŴ e₁ he₁_sm c d))
  exact ((hχ.pow 2).mul hdamp).mul hbiv

lemma abs_sub_mul_le4 (a b c d : ℝ) : |a * b - c * d| ≤ |a| * |b| + |c| * |d| :=
  (abs_sub _ _).trans_eq (by rw [abs_mul, abs_mul])

lemma abs_add_mul_le4 (a b c d : ℝ) : |a * b + c * d| ≤ |a| * |b| + |c| * |d| :=
  (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])

lemma abs_sub_mul_right_le4 (a b c : ℝ) : |a - b * c| ≤ |a| + |b| * |c| :=
  (abs_sub _ _).trans_eq (by rw [abs_mul])

/-- Uniform `L^∞` bound `|T_test(y)_{abcd}| ≤ 20` across the entire under-graph collar. -/
lemma abs_boostDampedTestArray4_le
    {G : Vec4 → Matrix (Fin 4) (Fin 4) ℝ}
    {w₀ ξ e₁ e₂ : Vec4 → Fin 4 → ℝ}
    {U : Set Vec4} {b_min b_max : ℝ}
    (hb_min : 0 < b_min) (hbb : b_min ≤ b_max)
    (hsymm : ∀ y ∈ U, (G y)⁻¹.IsSymm)
    (hclose : ∀ y ∈ U, ∀ i j : Fin 4, |(G y)⁻¹ i j - minkowskiInvMat4 i j| ≤ 1 / 500)
    (hG : ∀ y ∈ U, ∀ i j : Fin 4,
      G y i j = w₀ y i * ξ y j + ξ y i * w₀ y j + e₁ y i * e₁ y j + e₂ y i * e₂ y j)
    (hG00_lo : ∀ y ∈ U, (-2 : ℝ) ≤ G y 0 0)
    (hG00_hi : ∀ y ∈ U, G y 0 0 < 0)
    (hdet : ∀ y ∈ U, (G y).det ≠ 0)
    {y : Vec4} (hy : y ∈ U) (a b c d : Fin 4) :
    |boostDampedTestArray4 b_min b_max ξ e₁ e₂ y a b c d| ≤ 20 := by
  have hb_max : 0 < b_max := lt_of_lt_of_le hb_min hbb
  by_cases hwin : b_min / 2 ≤ ξ y 0 ∧ ξ y 0 ≤ 2 * b_max
  · obtain ⟨_, _, _, hŴ₁, hŴ₂, _, _, _, _⟩ :=
      coframe_component_bounds4 (hsymm y hy) (hclose y hy) (hG y hy)
        (hG00_lo y hy) (hG00_hi y hy) (hdet y hy) (by positivity : 0 < b_min / 2) hwin.1 hwin.2
    unfold boostDampedTestArray4
    dsimp only
    have hχ := boostWindowCutoff4_mem_Icc b_min b_max (ξ y 0)
    have hχ2 : |(boostWindowCutoff4 b_min b_max (ξ y 0)) ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [hχ.1, hχ.2]
    have hq_nn : 0 ≤ (e₁ y 0 / ξ y 0) ^ 2 + (e₂ y 0 / ξ y 0) ^ 2 :=
      add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hdamp : |(1 + ((e₁ y 0 / ξ y 0) ^ 2 + (e₂ y 0 / ξ y 0) ^ 2))⁻¹ ^ 4| ≤ 1 := by
      have hinv0 : 0 ≤ (1 + ((e₁ y 0 / ξ y 0) ^ 2 + (e₂ y 0 / ξ y 0) ^ 2))⁻¹ :=
        inv_nonneg.mpr (by linarith)
      have hinv1 : (1 + ((e₁ y 0 / ξ y 0) ^ 2 + (e₂ y 0 / ξ y 0) ^ 2))⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith)
      rw [abs_of_nonneg (pow_nonneg hinv0 4)]
      exact pow_le_one₀ hinv0 hinv1
    have hbiv : |normalizedNullBivector4 (ξ y) (e₂ y) a b *
          normalizedNullBivector4 (ξ y) (e₂ y) c d -
        normalizedNullBivector4 (ξ y) (e₁ y) a b *
          normalizedNullBivector4 (ξ y) (e₁ y) c d| ≤ 18 := by
      calc |normalizedNullBivector4 (ξ y) (e₂ y) a b *
              normalizedNullBivector4 (ξ y) (e₂ y) c d -
            normalizedNullBivector4 (ξ y) (e₁ y) a b *
              normalizedNullBivector4 (ξ y) (e₁ y) c d|
          ≤ |normalizedNullBivector4 (ξ y) (e₂ y) a b| *
              |normalizedNullBivector4 (ξ y) (e₂ y) c d| +
            |normalizedNullBivector4 (ξ y) (e₁ y) a b| *
              |normalizedNullBivector4 (ξ y) (e₁ y) c d| := abs_sub_mul_le4 _ _ _ _
        _ ≤ 3 * 3 + 3 * 3 := add_le_add
            (mul_le_mul (hŴ₂ a b) (hŴ₂ c d) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 3))
            (mul_le_mul (hŴ₁ a b) (hŴ₁ c d) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 3))
        _ = 18 := by norm_num
    rw [abs_mul, abs_mul]
    calc |(boostWindowCutoff4 b_min b_max (ξ y 0)) ^ 2| *
          |(1 + ((e₁ y 0 / ξ y 0) ^ 2 + (e₂ y 0 / ξ y 0) ^ 2))⁻¹ ^ 4| *
          |normalizedNullBivector4 (ξ y) (e₂ y) a b *
              normalizedNullBivector4 (ξ y) (e₂ y) c d -
            normalizedNullBivector4 (ξ y) (e₁ y) a b *
              normalizedNullBivector4 (ξ y) (e₁ y) c d|
        ≤ 1 * 1 * 18 := mul_le_mul
            (mul_le_mul hχ2 hdamp (abs_nonneg _) zero_le_one)
            hbiv (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 * 1)
      _ ≤ 20 := by norm_num
  · have hχ0 : boostWindowCutoff4 b_min b_max (ξ y 0) = 0 := by
      rcases not_and_or.mp hwin with hlo | hhi
      · exact boostWindowCutoff4_eq_zero_of_le hb_min (le_of_not_ge hlo)
      · exact boostWindowCutoff4_eq_zero_of_ge hb_max (le_of_not_ge hhi)
    have hzero : boostDampedTestArray4 b_min b_max ξ e₁ e₂ y a b c d = 0 := by
      unfold boostDampedTestArray4; dsimp only; rw [hχ0]; ring
    rw [hzero, abs_zero]
    norm_num

/-- Helper linking `pderiv4 e F y` to the `1`-dimensional derivative along `t ↦ y + t • basisVec4 e`. -/
lemma hasDerivAt_ray_pderiv4 {F : Vec4 → ℝ} {y : Vec4} (hF : DifferentiableAt ℝ F y) (e : Fin 4) :
    HasDerivAt (fun t : ℝ => F (y + t • basisVec4 e)) (pderiv4 e F y) 0 := by
  have hray : HasDerivAt (fun t : ℝ => y + t • basisVec4 e) (basisVec4 e) 0 := by
    have h1 : HasDerivAt (fun _ : ℝ => y) 0 0 := hasDerivAt_const (0 : ℝ) y
    have h2 : HasDerivAt (fun t : ℝ => t • basisVec4 e) ((1 : ℝ) • basisVec4 e) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 e)
    convert h1.add h2 using 1
    simp
  have hbase : y + (0 : ℝ) • basisVec4 e = y := by simp
  have hF' : HasFDerivAt F (fderiv ℝ F y) (y + (0 : ℝ) • basisVec4 e) := by
    rw [hbase]; exact hF.hasFDerivAt
  exact hF'.comp_hasDerivAt 0 hray

set_option maxHeartbeats 400000 in
/-- Pointwise `(1 + q)⁻²`-damped bound on `pderiv4 e (boostDampedTestArray4 ...)(y)_{abcd}` on any
open collar `U`, supported inside `{y ∈ U | b_min / 2 ≤ ξ y 0 ≤ 2 * b_max}`, in terms of the sum of
raw coordinate partial derivatives `|pderiv4 e ξ|`, `|pderiv4 e e₁|`, and `|pderiv4 e e₂|`. -/
theorem abs_pderiv4_boostDampedTestArray4_le
    {G : Vec4 → Matrix (Fin 4) (Fin 4) ℝ}
    {w₀ ξ e₁ e₂ : Vec4 → Fin 4 → ℝ}
    {U : Set Vec4} (hU_open : IsOpen U)
    {b_min b_max : ℝ} (hb_min : 0 < b_min) (hbb : b_min ≤ b_max)
    (hξ_pos : ∀ y ∈ U, 0 < ξ y 0)
    (hξ_sm : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ξ y μ) U)
    (he₁_sm : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => e₁ y μ) U)
    (he₂_sm : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => e₂ y μ) U)
    (hsymm : ∀ y ∈ U, (G y)⁻¹.IsSymm)
    (hclose : ∀ y ∈ U, ∀ i j : Fin 4, |(G y)⁻¹ i j - minkowskiInvMat4 i j| ≤ 1 / 500)
    (hG : ∀ y ∈ U, ∀ i j : Fin 4,
      G y i j = w₀ y i * ξ y j + ξ y i * w₀ y j + e₁ y i * e₁ y j + e₂ y i * e₂ y j)
    (hG00_lo : ∀ y ∈ U, (-2 : ℝ) ≤ G y 0 0)
    (hG00_hi : ∀ y ∈ U, G y 0 0 < 0)
    (hdet : ∀ y ∈ U, (G y).det ≠ 0) :
    ∃ C_dT : ℝ, 0 ≤ C_dT ∧
      ∀ y ∈ U, ∀ e a b c d : Fin 4,
        let q := (e₁ y 0 / ξ y 0) ^ 2 + (e₂ y 0 / ξ y 0) ^ 2
        |pderiv4 e (fun z => boostDampedTestArray4 b_min b_max ξ e₁ e₂ z a b c d) y| ≤
          if b_min / 2 ≤ ξ y 0 ∧ ξ y 0 ≤ 2 * b_max then
            C_dT * (1 + q)⁻¹ ^ 2 *
              ((∑ μ : Fin 4, |pderiv4 e (fun z => ξ z μ) y|) +
               (∑ μ : Fin 4, |pderiv4 e (fun z => e₁ z μ) y|) +
               (∑ μ : Fin 4, |pderiv4 e (fun z => e₂ z μ) y|))
          else 0 := by
  have hb_max : 0 < b_max := lt_of_lt_of_le hb_min hbb
  obtain ⟨C_cut, hC_cut_nn, hC_cut⟩ := exists_bound_deriv_boostWindowCutoff4 b_min b_max
  let B_inv : ℝ := (b_min / 2)⁻¹
  have hB_inv_pos : 0 < B_inv := inv_pos.mpr (by positivity)
  refine ⟨36 * C_cut + 720 * B_inv + 360, by positivity, fun y hy e a b c d => ?_⟩
  have htop_ne : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  have hT_diff : DifferentiableAt ℝ
      (fun z => boostDampedTestArray4 b_min b_max ξ e₁ e₂ z a b c d) y :=
    ((contDiffOn_boostDampedTestArray4 hξ_pos hξ_sm he₁_sm he₂_sm a b c d).contDiffAt
      (hU_open.mem_nhds hy)).differentiableAt htop_ne
  -- First handle outside [b_min / 2, 2 * b_max]: notice on ξ z 0 < b_min / 2 or > 2 * b_max it vanishes on a nhd;
  -- at the boundary endpoints ξ y 0 = b_min / 2 or 2 * b_max, if-branch is TRUE!
  split_ifs with hwin
  · -- Inside [b_min / 2, 2 * b_max]!
    obtain ⟨hξ_rat, hê₁, hê₂, hŴ₁_bd, hŴ₂_bd, _, _, _, _⟩ :=
      coframe_component_bounds4 (hsymm y hy) (hclose y hy) (hG y hy)
        (hG00_lo y hy) (hG00_hi y hy) (hdet y hy) (by positivity : 0 < b_min / 2) hwin.1 hwin.2
    have hξ0_pos : 0 < ξ y 0 := hξ_pos y hy
    have hξ0_ne : ξ y 0 ≠ 0 := ne_of_gt hξ0_pos
    have hinv_le : (ξ y 0)⁻¹ ≤ B_inv := inv_anti₀ (by positivity) hwin.1
    set q := (e₁ y 0 / ξ y 0) ^ 2 + (e₂ y 0 / ξ y 0) ^ 2
    have hq_nn : 0 ≤ q := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have h1q_ge1 : (1 : ℝ) ≤ 1 + q := by linarith
    have h1q_pos : 0 < 1 + q := by linarith
    have hdamp_inv_nn : 0 ≤ (1 + q)⁻¹ := inv_nonneg.mpr h1q_pos.le
    have hdamp_inv_le1 : (1 + q)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1q_ge1
    -- Express normalizedNullBivector4 via spatialGaugeShift4 along the ray t ↦ y + t • basisVec4 e
    let z_t : ℝ → Vec4 := fun t => y + t • basisVec4 e
    have hξ_ray : ∀ μ : Fin 4, HasDerivAt (fun t => ξ (z_t t) μ)
        (pderiv4 e (fun z => ξ z μ) y) 0 := fun μ =>
      hasDerivAt_ray_pderiv4 (((hξ_sm μ).contDiffAt (hU_open.mem_nhds hy)).differentiableAt htop_ne) e
    have he₁_ray : ∀ μ : Fin 4, HasDerivAt (fun t => e₁ (z_t t) μ)
        (pderiv4 e (fun z => e₁ z μ) y) 0 := fun μ =>
      hasDerivAt_ray_pderiv4 (((he₁_sm μ).contDiffAt (hU_open.mem_nhds hy)).differentiableAt htop_ne) e
    have he₂_ray : ∀ μ : Fin 4, HasDerivAt (fun t => e₂ (z_t t) μ)
        (pderiv4 e (fun z => e₂ z μ) y) 0 := fun μ =>
      hasDerivAt_ray_pderiv4 (((he₂_sm μ).contDiffAt (hU_open.mem_nhds hy)).differentiableAt htop_ne) e
    set S_ξ := ∑ μ : Fin 4, |pderiv4 e (fun z => ξ z μ) y|
    set S_e₁ := ∑ μ : Fin 4, |pderiv4 e (fun z => e₁ z μ) y|
    set S_e₂ := ∑ μ : Fin 4, |pderiv4 e (fun z => e₂ z μ) y|
    set S_all := S_ξ + S_e₁ + S_e₂
    have hS_ξ_nn : 0 ≤ S_ξ := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hS_e₁_nn : 0 ≤ S_e₁ := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hS_e₂_nn : 0 ≤ S_e₂ := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hS_all_nn : 0 ≤ S_all := by positivity
    have hdξ_le : ∀ μ : Fin 4, |pderiv4 e (fun z => ξ z μ) y| ≤ S_ξ := fun μ =>
      Finset.single_le_sum (f := fun ν : Fin 4 => |pderiv4 e (fun z => ξ z ν) y|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ μ)
    have hde₁_le : ∀ μ : Fin 4, |pderiv4 e (fun z => e₁ z μ) y| ≤ S_e₁ := fun μ =>
      Finset.single_le_sum (f := fun ν : Fin 4 => |pderiv4 e (fun z => e₁ z ν) y|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ μ)
    have hde₂_le : ∀ μ : Fin 4, |pderiv4 e (fun z => e₂ z μ) y| ≤ S_e₂ := fun μ =>
      Finset.single_le_sum (f := fun ν : Fin 4 => |pderiv4 e (fun z => e₂ z ν) y|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ μ)
    -- 1D derivatives of χ², (1 + q)⁻⁴, and Ŵ_A i j at t = 0
    have hzb : z_t 0 = y := by simp [z_t]
    let dχ2 : ℝ := 2 * boostWindowCutoff4 b_min b_max (ξ y 0) *
      (deriv (boostWindowCutoff4 b_min b_max) (ξ y 0) * pderiv4 e (fun z => ξ z 0) y)
    have hχ2_ray : HasDerivAt (fun t => (boostWindowCutoff4 b_min b_max (ξ (z_t t) 0)) ^ 2)
        dχ2 0 := by
      have h1 : HasDerivAt (fun t => boostWindowCutoff4 b_min b_max (ξ (z_t t) 0))
          (deriv (boostWindowCutoff4 b_min b_max) (ξ y 0) * pderiv4 e (fun z => ξ z 0) y) 0 := by
        have hc : HasDerivAt (boostWindowCutoff4 b_min b_max)
            (deriv (boostWindowCutoff4 b_min b_max) (ξ y 0)) (ξ (z_t 0) 0) := by
          rw [hzb]
          exact ((contDiff_boostWindowCutoff4 b_min b_max).differentiable htop_ne (ξ y 0)).hasDerivAt
        exact HasDerivAt.comp (0 : ℝ) hc (hξ_ray 0)
      convert h1.pow 2 using 1
      rw [hzb]; dsimp [dχ2]; ring
    have hdχ2_bd : |dχ2| ≤ 2 * C_cut * S_all := by
      dsimp [dχ2]
      have hχ_bd := boostWindowCutoff4_mem_Icc b_min b_max (ξ y 0)
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hχ_bd.1]
      calc 2 * boostWindowCutoff4 b_min b_max (ξ y 0) *
            (|deriv (boostWindowCutoff4 b_min b_max) (ξ y 0)| * |pderiv4 e (fun z => ξ z 0) y|)
          ≤ (2 * 1) * (C_cut * S_ξ) :=
            mul_le_mul (by linarith [hχ_bd.2])
              (mul_le_mul (hC_cut _) (hdξ_le 0) (abs_nonneg _) hC_cut_nn)
              (by positivity) (by norm_num : (0 : ℝ) ≤ 2 * 1)
        _ ≤ 2 * C_cut * S_all := by
            have : S_ξ ≤ S_all := by dsimp [S_all]; linarith [hS_e₁_nn, hS_e₂_nn]
            have hmul := mul_le_mul_of_nonneg_left this (mul_nonneg two_pos.le hC_cut_nn)
            linarith only [hmul]
    -- Derivative of r_A(t) = e_A(z_t t) 0 / ξ(z_t t) 0
    have hr_deriv : ∀ (eA : Vec4 → Fin 4 → ℝ) (heA : ∀ μ, HasDerivAt (fun t => eA (z_t t) μ)
        (pderiv4 e (fun z => eA z μ) y) 0),
        HasDerivAt (fun t => eA (z_t t) 0 / ξ (z_t t) 0)
          ((pderiv4 e (fun z => eA z 0) y - (eA y 0 / ξ y 0) * pderiv4 e (fun z => ξ z 0) y) /
            ξ y 0) 0 := by
      intro eA heA
      have h0 : ξ (z_t 0) 0 ≠ 0 := by rw [hzb]; exact hξ0_ne
      convert (heA 0).div (hξ_ray 0) h0 using 1
      rw [hzb]
      field_simp [hξ0_ne]
    let dr₁ : ℝ := (pderiv4 e (fun z => e₁ z 0) y -
      (e₁ y 0 / ξ y 0) * pderiv4 e (fun z => ξ z 0) y) / ξ y 0
    let dr₂ : ℝ := (pderiv4 e (fun z => e₂ z 0) y -
      (e₂ y 0 / ξ y 0) * pderiv4 e (fun z => ξ z 0) y) / ξ y 0
    have hr₁_le : |e₁ y 0 / ξ y 0| ≤ 1 + q := by
      have : (e₁ y 0 / ξ y 0) ^ 2 ≤ q := le_add_of_nonneg_right (sq_nonneg _)
      nlinarith [sq_nonneg (|e₁ y 0 / ξ y 0| - 1), sq_abs (e₁ y 0 / ξ y 0)]
    have hr₂_le : |e₂ y 0 / ξ y 0| ≤ 1 + q := by
      have : (e₂ y 0 / ξ y 0) ^ 2 ≤ q := le_add_of_nonneg_left (sq_nonneg _)
      nlinarith [sq_nonneg (|e₂ y 0 / ξ y 0| - 1), sq_abs (e₂ y 0 / ξ y 0)]
    have hdr₁_bd : |dr₁| ≤ B_inv * (1 + q) * S_all := by
      dsimp [dr₁]
      rw [abs_div, abs_of_pos hξ0_pos, div_eq_mul_inv]
      calc |pderiv4 e (fun z => e₁ z 0) y - (e₁ y 0 / ξ y 0) * pderiv4 e (fun z => ξ z 0) y| * (ξ y 0)⁻¹
          ≤ (|pderiv4 e (fun z => e₁ z 0) y| + |e₁ y 0 / ξ y 0| * |pderiv4 e (fun z => ξ z 0) y|) * B_inv := by
            refine mul_le_mul ?_ hinv_le (inv_nonneg.mpr hξ0_pos.le) (by positivity)
            exact abs_sub_mul_right_le4 _ _ _
        _ ≤ (S_e₁ + (1 + q) * S_ξ) * B_inv := by
            refine mul_le_mul_of_nonneg_right
              (add_le_add (hde₁_le 0) (mul_le_mul hr₁_le (hdξ_le 0) (abs_nonneg _) (by positivity)))
              hB_inv_pos.le
        _ ≤ B_inv * (1 + q) * S_all := by
            have h1 : S_e₁ + (1 + q) * S_ξ ≤ (1 + q) * S_all := by
              have : S_e₁ ≤ (1 + q) * S_e₁ := le_mul_of_one_le_left hS_e₁_nn h1q_ge1
              have : 0 ≤ (1 + q) * S_e₂ := mul_nonneg h1q_pos.le hS_e₂_nn
              dsimp [S_all]; linarith
            have hm := mul_le_mul_of_nonneg_right h1 hB_inv_pos.le
            linarith only [hm]
    have hdr₂_bd : |dr₂| ≤ B_inv * (1 + q) * S_all := by
      dsimp [dr₂]
      rw [abs_div, abs_of_pos hξ0_pos, div_eq_mul_inv]
      calc |pderiv4 e (fun z => e₂ z 0) y - (e₂ y 0 / ξ y 0) * pderiv4 e (fun z => ξ z 0) y| * (ξ y 0)⁻¹
          ≤ (|pderiv4 e (fun z => e₂ z 0) y| + |e₂ y 0 / ξ y 0| * |pderiv4 e (fun z => ξ z 0) y|) * B_inv := by
            refine mul_le_mul ?_ hinv_le (inv_nonneg.mpr hξ0_pos.le) (by positivity)
            exact abs_sub_mul_right_le4 _ _ _
        _ ≤ (S_e₂ + (1 + q) * S_ξ) * B_inv := by
            refine mul_le_mul_of_nonneg_right
              (add_le_add (hde₂_le 0) (mul_le_mul hr₂_le (hdξ_le 0) (abs_nonneg _) (by positivity)))
              hB_inv_pos.le
        _ ≤ B_inv * (1 + q) * S_all := by
            have h1 : S_e₂ + (1 + q) * S_ξ ≤ (1 + q) * S_all := by
              have : S_e₂ ≤ (1 + q) * S_e₂ := le_mul_of_one_le_left hS_e₂_nn h1q_ge1
              have : 0 ≤ (1 + q) * S_e₁ := mul_nonneg h1q_pos.le hS_e₁_nn
              dsimp [S_all]; linarith
            have hm := mul_le_mul_of_nonneg_right h1 hB_inv_pos.le
            linarith only [hm]
    -- Derivative of (1 + q(t))⁻¹ ^ 4
    let dq : ℝ := 2 * (e₁ y 0 / ξ y 0) * dr₁ + 2 * (e₂ y 0 / ξ y 0) * dr₂
    have h1q_ray : HasDerivAt
        (fun t => 1 + ((e₁ (z_t t) 0 / ξ (z_t t) 0) ^ 2 + (e₂ (z_t t) 0 / ξ (z_t t) 0) ^ 2))
        dq 0 := by
      have h1 := (hr_deriv e₁ he₁_ray).pow 2
      have h2 := (hr_deriv e₂ he₂_ray).pow 2
      rw [hzb] at h1 h2
      simpa [dq, pow_one, mul_assoc] using (h1.add h2).const_add 1
    let ddamp : ℝ := 4 * (1 + q)⁻¹ ^ 3 * (-(dq / (1 + q) ^ 2))
    have hdamp_ray : HasDerivAt
        (fun t => (1 + ((e₁ (z_t t) 0 / ξ (z_t t) 0) ^ 2 + (e₂ (z_t t) 0 / ξ (z_t t) 0) ^ 2))⁻¹ ^ 4)
        ddamp 0 := by
      have hne : 1 + ((e₁ (z_t 0) 0 / ξ (z_t 0) 0) ^ 2 + (e₂ (z_t 0) 0 / ξ (z_t 0) 0) ^ 2) ≠ 0 := by
        rw [hzb]; exact ne_of_gt h1q_pos
      have hi := h1q_ray.inv hne
      convert hi.pow 4 using 1
      dsimp [ddamp, q, z_t]
      simp only [zero_smul, add_zero]
      ring
    have hddamp_bd : |ddamp| ≤ 16 * B_inv * (1 + q)⁻¹ ^ 3 * S_all := by
      have hdq_bd : |dq| ≤ 4 * B_inv * (1 + q) ^ 2 * S_all := by
        dsimp [dq]
        calc |2 * (e₁ y 0 / ξ y 0) * dr₁ + 2 * (e₂ y 0 / ξ y 0) * dr₂|
            ≤ 2 * |e₁ y 0 / ξ y 0| * |dr₁| + 2 * |e₂ y 0 / ξ y 0| * |dr₂| := by
              refine (abs_add_le _ _).trans_eq ?_
              simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc]
          _ ≤ 2 * (1 + q) * (B_inv * (1 + q) * S_all) +
              2 * (1 + q) * (B_inv * (1 + q) * S_all) := by
              refine add_le_add ?_ ?_
              · exact mul_le_mul (by linarith) hdr₁_bd (abs_nonneg _) (by positivity)
              · exact mul_le_mul (by linarith) hdr₂_bd (abs_nonneg _) (by positivity)
          _ = 4 * B_inv * (1 + q) ^ 2 * S_all := by ring
      dsimp [ddamp]
      rw [abs_mul, abs_mul, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_nonneg (pow_nonneg hdamp_inv_nn 3), abs_of_pos (sq_pos_of_pos h1q_pos)]
      have hdiv : |dq| / (1 + q) ^ 2 ≤ 4 * B_inv * S_all := by
        rw [div_le_iff₀ (sq_pos_of_pos h1q_pos)]
        linarith only [hdq_bd]
      have hm := mul_le_mul_of_nonneg_left hdiv (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (pow_nonneg hdamp_inv_nn 3))
      linarith only [hm]
    -- Derivative of normalizedNullBivector4 (ξ(z_t t)) (e_A(z_t t)) i j using spatialGaugeShift4!
    have hŴ_deriv : ∀ (eA : Vec4 → Fin 4 → ℝ)
        (heA : ∀ μ, HasDerivAt (fun t => eA (z_t t) μ) (pderiv4 e (fun z => eA z μ) y) 0)
        (hrA_le : |eA y 0 / ξ y 0| ≤ 1 + q)
        (hdeA_le : ∀ μ, |pderiv4 e (fun z => eA z μ) y| ≤ S_all)
        (hêA_bd : ∀ μ, |spatialGaugeShift4 (ξ y) (eA y) μ| ≤ 2)
        (i j : Fin 4),
        ∃ dW : ℝ,
          HasDerivAt (fun t => normalizedNullBivector4 (ξ (z_t t)) (eA (z_t t)) i j) dW 0 ∧
          |dW| ≤ (12 * B_inv + 24) * (1 + q) * S_all := by
      intro eA heA hrA_le hdeA_le hêA_bd i j
      -- Note normalizedNullBivector4 ξ eA i j = -((ξ i / ξ 0) * êA j - êA i * (ξ j / ξ 0))
      have hrew : ∀ t : ℝ, ξ (z_t t) 0 ≠ 0 →
          normalizedNullBivector4 (ξ (z_t t)) (eA (z_t t)) i j =
            -((ξ (z_t t) i / ξ (z_t t) 0) * spatialGaugeShift4 (ξ (z_t t)) (eA (z_t t)) j -
              spatialGaugeShift4 (ξ (z_t t)) (eA (z_t t)) i * (ξ (z_t t) j / ξ (z_t t) 0)) := by
        intro t _
        rw [← normalizedNullBivector4_spatialGaugeShift4]
        unfold normalizedNullBivector4 simpleNullBivector4
        ring
      -- Locally near t = 0, ξ (z_t t) 0 > 0 by continuity of t ↦ ξ (z_t t) 0
      have hcont0 : ContinuousAt (fun t => ξ (z_t t) 0) 0 := (hξ_ray 0).continuousAt
      have hev_ne : ∀ᶠ t in 𝓝 (0 : ℝ), ξ (z_t t) 0 ≠ 0 := by
        refine hcont0.eventually_ne ?_
        rw [hzb]; exact hξ0_ne
      -- 1D derivative of ξ̂_μ(t) = ξ(z_t t) μ / ξ(z_t t) 0
      have hξhat : ∀ μ : Fin 4, ∃ dξh : ℝ,
          HasDerivAt (fun t => ξ (z_t t) μ / ξ (z_t t) 0) dξh 0 ∧
          |dξh| ≤ 3 * B_inv * S_all := by
        intro μ
        refine ⟨(pderiv4 e (fun z => ξ z μ) y -
            (ξ y μ / ξ y 0) * pderiv4 e (fun z => ξ z 0) y) / ξ y 0, ?_, ?_⟩
        · have h0 : ξ (z_t 0) 0 ≠ 0 := by rw [hzb]; exact hξ0_ne
          convert (hξ_ray μ).div (hξ_ray 0) h0 using 1
          rw [hzb]; field_simp [hξ0_ne]
        · rw [abs_div, abs_of_pos hξ0_pos, div_eq_mul_inv]
          calc |pderiv4 e (fun z => ξ z μ) y - (ξ y μ / ξ y 0) * pderiv4 e (fun z => ξ z 0) y| * (ξ y 0)⁻¹
              ≤ (|pderiv4 e (fun z => ξ z μ) y| + |ξ y μ / ξ y 0| * |pderiv4 e (fun z => ξ z 0) y|) * B_inv := by
                refine mul_le_mul ?_ hinv_le (inv_nonneg.mpr hξ0_pos.le) (by positivity)
                exact abs_sub_mul_right_le4 _ _ _
            _ ≤ (S_ξ + 2 * S_ξ) * B_inv := by
                refine mul_le_mul_of_nonneg_right
                  (add_le_add (hdξ_le μ) (mul_le_mul (hξ_rat μ) (hdξ_le 0) (abs_nonneg _) two_pos.le))
                  hB_inv_pos.le
            _ ≤ 3 * B_inv * S_all := by
                have : S_ξ ≤ S_all := by dsimp [S_all]; linarith [hS_e₁_nn, hS_e₂_nn]
                have hm := mul_le_mul_of_nonneg_right this hB_inv_pos.le
                linarith only [hm]
      -- 1D derivative of êA_μ(t) = eA(z_t t) μ - (eA(z_t t) 0 / ξ(z_t t) 0) * ξ(z_t t) μ
      have hêA_d : ∀ μ : Fin 4, ∃ dê : ℝ,
          HasDerivAt (fun t => spatialGaugeShift4 (ξ (z_t t)) (eA (z_t t)) μ) dê 0 ∧
          |dê| ≤ 6 * (1 + q) * S_all := by
        intro μ
        let drA := (pderiv4 e (fun z => eA z 0) y -
          (eA y 0 / ξ y 0) * pderiv4 e (fun z => ξ z 0) y) / ξ y 0
        refine ⟨pderiv4 e (fun z => eA z μ) y -
          (drA * ξ y μ + (eA y 0 / ξ y 0) * pderiv4 e (fun z => ξ z μ) y), ?_, ?_⟩
        · unfold spatialGaugeShift4
          have hmul := (hr_deriv eA heA).mul (hξ_ray μ)
          rw [hzb] at hmul
          exact (heA μ).sub hmul
        · have hdrA_ξ : drA * ξ y μ = (ξ y μ / ξ y 0) *
              (pderiv4 e (fun z => eA z 0) y - (eA y 0 / ξ y 0) * pderiv4 e (fun z => ξ z 0) y) := by
            dsimp [drA]; field_simp [hξ0_ne]
          rw [hdrA_ξ]
          have h1 : |(ξ y μ / ξ y 0) *
              (pderiv4 e (fun z => eA z 0) y - (eA y 0 / ξ y 0) * pderiv4 e (fun z => ξ z 0) y)| ≤
              2 * (S_all + (1 + q) * S_ξ) := by
            rw [abs_mul]
            refine mul_le_mul (hξ_rat μ) ?_ (abs_nonneg _) two_pos.le
            calc |pderiv4 e (fun z => eA z 0) y - (eA y 0 / ξ y 0) * pderiv4 e (fun z => ξ z 0) y|
                ≤ |pderiv4 e (fun z => eA z 0) y| + |eA y 0 / ξ y 0| * |pderiv4 e (fun z => ξ z 0) y| := abs_sub_mul_right_le4 _ _ _
              _ ≤ S_all + (1 + q) * S_ξ :=
                  add_le_add (hdeA_le 0) (mul_le_mul hrA_le (hdξ_le 0) (abs_nonneg _) (by positivity))
          have h2 : |(eA y 0 / ξ y 0) * pderiv4 e (fun z => ξ z μ) y| ≤ (1 + q) * S_ξ := by
            rw [abs_mul]
            exact mul_le_mul hrA_le (hdξ_le μ) (abs_nonneg _) (by positivity)
          calc |pderiv4 e (fun z => eA z μ) y -
                ((ξ y μ / ξ y 0) * (pderiv4 e (fun z => eA z 0) y -
                  (eA y 0 / ξ y 0) * pderiv4 e (fun z => ξ z 0) y) +
                 (eA y 0 / ξ y 0) * pderiv4 e (fun z => ξ z μ) y)|
              ≤ |pderiv4 e (fun z => eA z μ) y| +
                (2 * (S_all + (1 + q) * S_ξ) + (1 + q) * S_ξ) := by
                refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
                exact (abs_add_le _ _).trans (add_le_add h1 h2)
            _ ≤ S_all + (2 * (S_all + (1 + q) * S_ξ) + (1 + q) * S_ξ) :=
                add_le_add (hdeA_le μ) le_rfl
            _ ≤ 6 * (1 + q) * S_all := by
                have hA1 : S_all ≤ (1 + q) * S_all := le_mul_of_one_le_left hS_all_nn h1q_ge1
                have hA2 : (1 + q) * S_ξ ≤ (1 + q) * S_all :=
                  mul_le_mul_of_nonneg_left (by dsimp [S_all]; linarith [hS_e₁_nn, hS_e₂_nn]) h1q_pos.le
                linarith only [hA1, hA2]
      obtain ⟨dξi, hdξi, hdξi_bd⟩ := hξhat i
      obtain ⟨dξj, hdξj, hdξj_bd⟩ := hξhat j
      obtain ⟨dêi, hdêi, hdêi_bd⟩ := hêA_d i
      obtain ⟨dêj, hdêj, hdêj_bd⟩ := hêA_d j
      let dW := -((dξi * spatialGaugeShift4 (ξ y) (eA y) j + (ξ y i / ξ y 0) * dêj) -
                  (dêi * (ξ y j / ξ y 0) + spatialGaugeShift4 (ξ y) (eA y) i * dξj))
      refine ⟨dW, ?_, ?_⟩
      · have hrhs : HasDerivAt
            (fun t => -((ξ (z_t t) i / ξ (z_t t) 0) * spatialGaugeShift4 (ξ (z_t t)) (eA (z_t t)) j -
              spatialGaugeShift4 (ξ (z_t t)) (eA (z_t t)) i * (ξ (z_t t) j / ξ (z_t t) 0)))
            dW 0 := by
          have hp1 := hdξi.mul hdêj
          have hp2 := hdêi.mul hdξj
          rw [hzb] at hp1 hp2
          exact (hp1.sub hp2).neg
        refine hrhs.congr_of_eventuallyEq ?_
        filter_upwards [hev_ne] with t ht
        exact hrew t ht
      · dsimp [dW]
        rw [abs_neg]
        have hB1q : B_inv * S_all ≤ B_inv * (1 + q) * S_all := by
          have : B_inv * S_all ≤ (1 + q) * (B_inv * S_all) :=
            le_mul_of_one_le_left (mul_nonneg hB_inv_pos.le hS_all_nn) h1q_ge1
          linarith
        have hterm1 : |dξi * spatialGaugeShift4 (ξ y) (eA y) j + (ξ y i / ξ y 0) * dêj| ≤
            (6 * B_inv + 12) * (1 + q) * S_all := by
          calc |dξi * spatialGaugeShift4 (ξ y) (eA y) j + (ξ y i / ξ y 0) * dêj|
              ≤ |dξi| * |spatialGaugeShift4 (ξ y) (eA y) j| + |ξ y i / ξ y 0| * |dêj| := abs_add_mul_le4 _ _ _ _
            _ ≤ (3 * B_inv * S_all) * 2 + 2 * (6 * (1 + q) * S_all) := add_le_add
                (mul_le_mul hdξi_bd (hêA_bd j) (abs_nonneg _) (by positivity))
                (mul_le_mul (hξ_rat i) hdêj_bd (abs_nonneg _) two_pos.le)
            _ ≤ (6 * B_inv + 12) * (1 + q) * S_all := by linarith only [hB1q]
        have hterm2 : |dêi * (ξ y j / ξ y 0) + spatialGaugeShift4 (ξ y) (eA y) i * dξj| ≤
            (6 * B_inv + 12) * (1 + q) * S_all := by
          calc |dêi * (ξ y j / ξ y 0) + spatialGaugeShift4 (ξ y) (eA y) i * dξj|
              ≤ |dêi| * |ξ y j / ξ y 0| + |spatialGaugeShift4 (ξ y) (eA y) i| * |dξj| := abs_add_mul_le4 _ _ _ _
            _ ≤ (6 * (1 + q) * S_all) * 2 + 2 * (3 * B_inv * S_all) := add_le_add
                (mul_le_mul hdêi_bd (hξ_rat j) (abs_nonneg _) (by positivity))
                (mul_le_mul (hêA_bd i) hdξj_bd (abs_nonneg _) two_pos.le)
            _ ≤ (6 * B_inv + 12) * (1 + q) * S_all := by linarith only [hB1q]
        exact (abs_sub _ _).trans ((add_le_add hterm1 hterm2).trans (by linarith))
    -- Assemble full product derivative of χ² * (1 + q)⁻⁴ * (Ŵ₂ a b * Ŵ₂ c d - Ŵ₁ a b * Ŵ₁ c d)!
    obtain ⟨dW₂ab, hdW₂ab, hdW₂ab_bd⟩ := hŴ_deriv e₂ he₂_ray hr₂_le
      (fun μ => (hde₂_le μ).trans (by dsimp [S_all]; linarith)) hê₂ a b
    obtain ⟨dW₂cd, hdW₂cd, hdW₂cd_bd⟩ := hŴ_deriv e₂ he₂_ray hr₂_le
      (fun μ => (hde₂_le μ).trans (by dsimp [S_all]; linarith)) hê₂ c d
    obtain ⟨dW₁ab, hdW₁ab, hdW₁ab_bd⟩ := hŴ_deriv e₁ he₁_ray hr₁_le
      (fun μ => (hde₁_le μ).trans (by dsimp [S_all]; linarith)) hê₁ a b
    obtain ⟨dW₁cd, hdW₁cd, hdW₁cd_bd⟩ := hŴ_deriv e₁ he₁_ray hr₁_le
      (fun μ => (hde₁_le μ).trans (by dsimp [S_all]; linarith)) hê₁ c d
    let B_val : ℝ :=
      normalizedNullBivector4 (ξ y) (e₂ y) a b * normalizedNullBivector4 (ξ y) (e₂ y) c d -
      normalizedNullBivector4 (ξ y) (e₁ y) a b * normalizedNullBivector4 (ξ y) (e₁ y) c d
    let dB : ℝ :=
      (dW₂ab * normalizedNullBivector4 (ξ y) (e₂ y) c d +
       normalizedNullBivector4 (ξ y) (e₂ y) a b * dW₂cd) -
      (dW₁ab * normalizedNullBivector4 (ξ y) (e₁ y) c d +
       normalizedNullBivector4 (ξ y) (e₁ y) a b * dW₁cd)
    have hB_ray : HasDerivAt
        (fun t =>
          normalizedNullBivector4 (ξ (z_t t)) (e₂ (z_t t)) a b *
            normalizedNullBivector4 (ξ (z_t t)) (e₂ (z_t t)) c d -
          normalizedNullBivector4 (ξ (z_t t)) (e₁ (z_t t)) a b *
            normalizedNullBivector4 (ξ (z_t t)) (e₁ (z_t t)) c d)
        dB 0 := by
      have hp₂ := hdW₂ab.mul hdW₂cd
      have hp₁ := hdW₁ab.mul hdW₁cd
      rw [hzb] at hp₂ hp₁
      exact hp₂.sub hp₁
    have hT_ray_calc : HasDerivAt
        (fun t => boostDampedTestArray4 b_min b_max ξ e₁ e₂ (z_t t) a b c d)
        ((dχ2 * (1 + q)⁻¹ ^ 4 + (boostWindowCutoff4 b_min b_max (ξ y 0)) ^ 2 * ddamp) * B_val +
         ((boostWindowCutoff4 b_min b_max (ξ y 0)) ^ 2 * (1 + q)⁻¹ ^ 4) * dB) 0 := by
      have hm1 := hχ2_ray.mul hdamp_ray
      have hm2 := hm1.mul hB_ray
      convert hm2 using 1
      · rfl
      · simp only [Pi.mul_apply, hzb]
        rfl
    have hT_ray_true := hasDerivAt_ray_pderiv4 hT_diff e
    rw [hT_ray_true.unique hT_ray_calc]
    -- Bound each piece by (1 + q)⁻¹ ^ 2 * S_all!
    have hB_val_bd : |B_val| ≤ 18 := by
      dsimp [B_val]
      calc |normalizedNullBivector4 (ξ y) (e₂ y) a b * normalizedNullBivector4 (ξ y) (e₂ y) c d -
            normalizedNullBivector4 (ξ y) (e₁ y) a b * normalizedNullBivector4 (ξ y) (e₁ y) c d|
          ≤ |normalizedNullBivector4 (ξ y) (e₂ y) a b| * |normalizedNullBivector4 (ξ y) (e₂ y) c d| +
            |normalizedNullBivector4 (ξ y) (e₁ y) a b| * |normalizedNullBivector4 (ξ y) (e₁ y) c d| := abs_sub_mul_le4 _ _ _ _
        _ ≤ 3 * 3 + 3 * 3 := add_le_add
            (mul_le_mul (hŴ₂_bd a b) (hŴ₂_bd c d) (abs_nonneg _) (by norm_num))
            (mul_le_mul (hŴ₁_bd a b) (hŴ₁_bd c d) (abs_nonneg _) (by norm_num))
        _ = 18 := by norm_num
    have hdB_bd : |dB| ≤ (144 * B_inv + 288) * (1 + q) * S_all := by
      dsimp [dB]
      have hsub1 : |dW₂ab * normalizedNullBivector4 (ξ y) (e₂ y) c d +
          normalizedNullBivector4 (ξ y) (e₂ y) a b * dW₂cd| ≤
          6 * ((12 * B_inv + 24) * (1 + q) * S_all) := by
        calc |dW₂ab * normalizedNullBivector4 (ξ y) (e₂ y) c d +
              normalizedNullBivector4 (ξ y) (e₂ y) a b * dW₂cd|
            ≤ |dW₂ab| * |normalizedNullBivector4 (ξ y) (e₂ y) c d| +
              |normalizedNullBivector4 (ξ y) (e₂ y) a b| * |dW₂cd| := abs_add_mul_le4 _ _ _ _
          _ ≤ ((12 * B_inv + 24) * (1 + q) * S_all) * 3 +
              3 * ((12 * B_inv + 24) * (1 + q) * S_all) := add_le_add
              (mul_le_mul hdW₂ab_bd (hŴ₂_bd c d) (abs_nonneg _) (by positivity))
              (mul_le_mul (hŴ₂_bd a b) hdW₂cd_bd (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 3))
          _ = 6 * ((12 * B_inv + 24) * (1 + q) * S_all) := by ring
      have hsub2 : |dW₁ab * normalizedNullBivector4 (ξ y) (e₁ y) c d +
          normalizedNullBivector4 (ξ y) (e₁ y) a b * dW₁cd| ≤
          6 * ((12 * B_inv + 24) * (1 + q) * S_all) := by
        calc |dW₁ab * normalizedNullBivector4 (ξ y) (e₁ y) c d +
              normalizedNullBivector4 (ξ y) (e₁ y) a b * dW₁cd|
            ≤ |dW₁ab| * |normalizedNullBivector4 (ξ y) (e₁ y) c d| +
              |normalizedNullBivector4 (ξ y) (e₁ y) a b| * |dW₁cd| := abs_add_mul_le4 _ _ _ _
          _ ≤ ((12 * B_inv + 24) * (1 + q) * S_all) * 3 +
              3 * ((12 * B_inv + 24) * (1 + q) * S_all) := add_le_add
              (mul_le_mul hdW₁ab_bd (hŴ₁_bd c d) (abs_nonneg _) (by positivity))
              (mul_le_mul (hŴ₁_bd a b) hdW₁cd_bd (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 3))
          _ = 6 * ((12 * B_inv + 24) * (1 + q) * S_all) := by ring
      exact (abs_sub _ _).trans ((add_le_add hsub1 hsub2).trans (by linarith))
    have hχ_bd := boostWindowCutoff4_mem_Icc b_min b_max (ξ y 0)
    have hχ2_le1 : (boostWindowCutoff4 b_min b_max (ξ y 0)) ^ 2 ≤ 1 := by
      nlinarith [hχ_bd.1, hχ_bd.2]
    have hp4_le_p2 : (1 + q)⁻¹ ^ 4 ≤ (1 + q)⁻¹ ^ 2 := by
      have hsq : (1 + q)⁻¹ ^ 2 ≤ 1 := pow_le_one₀ hdamp_inv_nn hdamp_inv_le1
      calc (1 + q)⁻¹ ^ 4 = (1 + q)⁻¹ ^ 2 * (1 + q)⁻¹ ^ 2 := by ring
        _ ≤ (1 + q)⁻¹ ^ 2 * 1 := mul_le_mul_of_nonneg_left hsq (pow_nonneg hdamp_inv_nn 2)
        _ = (1 + q)⁻¹ ^ 2 := mul_one _
    have hp3_le_p2 : (1 + q)⁻¹ ^ 3 ≤ (1 + q)⁻¹ ^ 2 := by
      calc (1 + q)⁻¹ ^ 3 = (1 + q)⁻¹ ^ 2 * (1 + q)⁻¹ := by ring
        _ ≤ (1 + q)⁻¹ ^ 2 * 1 := mul_le_mul_of_nonneg_left hdamp_inv_le1 (pow_nonneg hdamp_inv_nn 2)
        _ = (1 + q)⁻¹ ^ 2 := mul_one _
    have hp4_mul_1q : (1 + q)⁻¹ ^ 4 * (1 + q) ≤ (1 + q)⁻¹ ^ 2 := by
      have hid : (1 + q)⁻¹ ^ 4 * (1 + q) = (1 + q)⁻¹ ^ 3 := by
        field_simp [ne_of_gt h1q_pos]
      rw [hid]; exact hp3_le_p2
    have hpart1 : |(dχ2 * (1 + q)⁻¹ ^ 4 + (boostWindowCutoff4 b_min b_max (ξ y 0)) ^ 2 * ddamp) * B_val| ≤
        (36 * C_cut + 288 * B_inv) * (1 + q)⁻¹ ^ 2 * S_all := by
      rw [abs_mul]
      have ha : |dχ2 * (1 + q)⁻¹ ^ 4 + (boostWindowCutoff4 b_min b_max (ξ y 0)) ^ 2 * ddamp| ≤
          (2 * C_cut + 16 * B_inv) * (1 + q)⁻¹ ^ 2 * S_all := by
        calc |dχ2 * (1 + q)⁻¹ ^ 4 + (boostWindowCutoff4 b_min b_max (ξ y 0)) ^ 2 * ddamp|
            ≤ |dχ2| * (1 + q)⁻¹ ^ 4 + (boostWindowCutoff4 b_min b_max (ξ y 0)) ^ 2 * |ddamp| := by
              refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
              · rw [abs_mul, abs_of_nonneg (pow_nonneg hdamp_inv_nn 4)]
              · rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
          _ ≤ (2 * C_cut * S_all) * (1 + q)⁻¹ ^ 2 + 1 * (16 * B_inv * (1 + q)⁻¹ ^ 2 * S_all) := by
              refine add_le_add
                (mul_le_mul hdχ2_bd hp4_le_p2 (pow_nonneg hdamp_inv_nn 4) (by positivity))
                (mul_le_mul hχ2_le1 ?_ (abs_nonneg _) zero_le_one)
              refine hddamp_bd.trans ?_
              have : 16 * B_inv * (1 + q)⁻¹ ^ 3 * S_all ≤ 16 * B_inv * (1 + q)⁻¹ ^ 2 * S_all :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hp3_le_p2 (by positivity)) hS_all_nn
              exact this
          _ = (2 * C_cut + 16 * B_inv) * (1 + q)⁻¹ ^ 2 * S_all := by ring
      calc |dχ2 * (1 + q)⁻¹ ^ 4 + (boostWindowCutoff4 b_min b_max (ξ y 0)) ^ 2 * ddamp| * |B_val|
          ≤ ((2 * C_cut + 16 * B_inv) * (1 + q)⁻¹ ^ 2 * S_all) * 18 :=
            mul_le_mul ha hB_val_bd (abs_nonneg _) (by positivity)
        _ = (36 * C_cut + 288 * B_inv) * (1 + q)⁻¹ ^ 2 * S_all := by ring
    have hpart2 : |((boostWindowCutoff4 b_min b_max (ξ y 0)) ^ 2 * (1 + q)⁻¹ ^ 4) * dB| ≤
        (144 * B_inv + 288) * (1 + q)⁻¹ ^ 2 * S_all := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (pow_nonneg hdamp_inv_nn 4)]
      calc (boostWindowCutoff4 b_min b_max (ξ y 0)) ^ 2 * (1 + q)⁻¹ ^ 4 * |dB|
          ≤ 1 * (1 + q)⁻¹ ^ 4 * ((144 * B_inv + 288) * (1 + q) * S_all) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hχ2_le1 (pow_nonneg hdamp_inv_nn 4))
              hdB_bd (abs_nonneg _) (by positivity)
        _ = (144 * B_inv + 288) * ((1 + q)⁻¹ ^ 4 * (1 + q)) * S_all := by ring
        _ ≤ (144 * B_inv + 288) * (1 + q)⁻¹ ^ 2 * S_all :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hp4_mul_1q (by positivity)) hS_all_nn
    refine (abs_add_le _ _).trans ((add_le_add hpart1 hpart2).trans ?_)
    have hcoef : (36 * C_cut + 288 * B_inv) + (144 * B_inv + 288) ≤ 36 * C_cut + 720 * B_inv + 360 := by
      linarith [hB_inv_pos.le]
    have hfin := mul_le_mul_of_nonneg_right hcoef (mul_nonneg (pow_nonneg hdamp_inv_nn 2) hS_all_nn)
    linarith only [hfin]
  · -- Outside [b_min / 2, 2 * b_max]: either ξ y 0 < b_min / 2 or 2 * b_max < ξ y 0, open set where T_test = 0!
    have hopen_zero : ∀ᶠ z in 𝓝 y,
        boostDampedTestArray4 b_min b_max ξ e₁ e₂ z a b c d = 0 := by
      have hξ0_cont : ContinuousAt (fun z => ξ z 0) y :=
        ((hξ_sm 0).contDiffAt (hU_open.mem_nhds hy)).continuousAt
      rcases not_and_or.mp hwin with hlo | hhi
      · push Not at hlo
        filter_upwards [hξ0_cont.eventually (gt_mem_nhds hlo)] with z hz
        unfold boostDampedTestArray4
        dsimp only
        rw [boostWindowCutoff4_eq_zero_of_le hb_min hz.le]
        ring
      · push Not at hhi
        filter_upwards [hξ0_cont.eventually (lt_mem_nhds hhi)] with z hz
        unfold boostDampedTestArray4
        dsimp only
        rw [boostWindowCutoff4_eq_zero_of_ge hb_max hz.le]
        ring
    have hfderiv_zero : fderiv ℝ
        (fun z => boostDampedTestArray4 b_min b_max ξ e₁ e₂ z a b c d) y = 0 :=
      (Filter.EventuallyEq.fderiv_eq hopen_zero).trans (fderiv_const_apply 0)
    unfold pderiv4
    rw [hfderiv_zero, zero_apply, abs_zero]

/-- Exact image identity for `graphShearEquiv4` on `Ioo 0 d ×ˢ ball 0 r`. -/
lemma image_graphShearEquiv4_eq_underGraphCollar4
    {f : Vec3 → ℝ} (hf : Measurable f) (r d : ℝ) :
    graphShearEquiv4 f hf '' (Set.Ioo 0 d ×ˢ Metric.ball (0 : Vec3) r) =
      underGraphCollar4 f r d := by
  ext y
  constructor
  · rintro ⟨⟨s, y'⟩, ⟨hs, hy'⟩, rfl⟩
    rw [graphShearEquiv4_apply]
    refine ⟨?_, ?_, ?_⟩
    · simpa only [spatialProj4_joinTimeSpatial4] using Metric.mem_ball.mp hy'
    · simp only [spatialProj4_joinTimeSpatial4, joinTimeSpatial4_zero]; linarith [hs.2]
    · simp only [spatialProj4_joinTimeSpatial4, joinTimeSpatial4_zero]; linarith [hs.1]
  · rintro ⟨hy', hlo, hhi⟩
    refine ⟨(f (spatialProj4 y) - y 0, spatialProj4 y), ?_, ?_⟩
    · exact ⟨⟨by linarith, by linarith⟩, hy'⟩
    · simp only [graphShearEquiv4_apply]
      ext a
      fin_cases a <;> simp [joinTimeSpatial4, mkVec4, spatialProj4]

/-- 1D optical pullback `L^q` integrability (`1 ≤ q`): on `{y ∈ U_col | b_half ≤ ξ₀ y}` where
`ξ₀ y = pderiv4 0 V_opt y > 0`, pulling back any nonnegative measurable `H_v ∈ L^q(-V_max, 0)`
by `V_opt : U_col → (-V_max, 0)` lies in `L^q(U_col)`. -/
lemma memLp_indicator_optical_pullback4
    {f : Vec3 → ℝ} {Kf : ℝ≥0} (hf : LipschitzWith Kf f)
    {r τ₀ V_max b_half q_exp : ℝ}
    (_hr : 0 < r) (_hτ₀ : 0 < τ₀) (hb_half : 0 < b_half) (hq1 : 1 ≤ q_exp)
    {V_opt ξ₀ : Vec4 → ℝ}
    (hV_c1 : ContDiffOn ℝ 1 V_opt (underGraphCollar4 f r (2 * τ₀)))
    (hV_range : ∀ y ∈ underGraphCollar4 f r (2 * τ₀), V_opt y ∈ Set.Ioo (-V_max) 0)
    (hξ₀_cont : ContinuousOn ξ₀ (underGraphCollar4 f r (2 * τ₀)))
    (hξ₀_pos : ∀ y ∈ underGraphCollar4 f r (2 * τ₀), 0 < ξ₀ y)
    (hV_deriv : ∀ y ∈ underGraphCollar4 f r (2 * τ₀), pderiv4 0 V_opt y = ξ₀ y)
    {H_v : ℝ → ℝ} (hH_meas : Measurable H_v) (hH_nn : ∀ v : ℝ, 0 ≤ H_v v)
    (hH_lp : MemLp H_v (ENNReal.ofReal q_exp) (volume.restrict (Set.Ioo (-V_max) 0))) :
    MemLp (fun y : Vec4 => if b_half ≤ ξ₀ y then H_v (V_opt y) else 0)
      (ENNReal.ofReal q_exp) (volume.restrict (underGraphCollar4 f r (2 * τ₀))) := by
  let U_col := underGraphCollar4 f r (2 * τ₀)
  have hU_open : IsOpen U_col := isOpen_underGraphCollar4 hf.continuous r (2 * τ₀)
  have hf_meas : Measurable f := hf.continuous.measurable
  let e := graphShearEquiv4 f hf_meas
  let S := Set.Ioo (0 : ℝ) (2 * τ₀) ×ˢ Metric.ball (0 : Vec3) r
  have hS_meas : MeasurableSet S := measurableSet_Ioo.prod Metric.isOpen_ball.measurableSet
  have himg : e '' S = U_col := image_graphShearEquiv4_eq_underGraphCollar4 hf_meas r (2 * τ₀)
  have hmp : MeasurePreserving e volume volume := measurePreserving_graphShearEquiv4 f hf_meas
  have hmap_res : Measure.map e (volume.restrict S) = volume.restrict U_col := by
    rw [← himg]
    ext A hA
    rw [Measure.map_apply e.measurable hA, Measure.restrict_apply (e.measurable hA),
      Measure.restrict_apply hA]
    have hpre : e ⁻¹' A ∩ S = e ⁻¹' (A ∩ e '' S) := by ext p; simp
    rw [hpre, hmp.measure_preimage
      (hA.inter (e.measurableEmbedding.measurableSet_image.mpr hS_meas)).nullMeasurableSet]
  rw [← hmap_res, e.memLp_map_measure_iff]
  let F : ℝ × Vec3 → ℝ := fun p =>
    if b_half ≤ ξ₀ (e p) then H_v (V_opt (e p)) else 0
  change MemLp F (ENNReal.ofReal q_exp) (volume.restrict S)
  classical
  -- Measurability of F via an explicit Borel-measurable representative F_meas agreeing with F on S
  have hS_open : IsOpen S := isOpen_Ioo.prod Metric.isOpen_ball
  have he_cont : Continuous (fun p : ℝ × Vec3 => e p) := by
    have h1 : Continuous (fun p : ℝ × Vec3 => f p.2 - p.1) :=
      (hf.continuous.comp continuous_snd).sub continuous_fst
    have h2 := continuous_joinTimeSpatial4.comp (h1.prodMk continuous_snd)
    convert h2 using 1
    ext p; simp [e]
  have hmaps : Set.MapsTo e S U_col := by rw [← himg]; exact Set.mapsTo_image e S
  have hξ_S : ContinuousOn (fun p : ℝ × Vec3 => ξ₀ (e p)) S :=
    hξ₀_cont.comp he_cont.continuousOn hmaps
  have hV_S : ContinuousOn (fun p : ℝ × Vec3 => V_opt (e p)) S :=
    hV_c1.continuousOn.comp he_cont.continuousOn hmaps
  have hmeas_of_contOn_open : ∀ g : ℝ × Vec3 → ℝ, ContinuousOn g S →
      Measurable (fun p => if p ∈ S then g p else 0) := by
    intro g hg
    refine measurable_of_isOpen fun O hO => ?_
    have hopen_part : IsOpen (S ∩ g ⁻¹' O) := hg.isOpen_inter_preimage hS_open hO
    have hpre : (fun p => if p ∈ S then g p else 0) ⁻¹' O =
        (S ∩ g ⁻¹' O) ∪ (if (0 : ℝ) ∈ O then Sᶜ else ∅) := by
      ext p; by_cases hp : p ∈ S <;> by_cases h0 : (0 : ℝ) ∈ O <;> simp [hp, h0]
    rw [hpre]
    refine hopen_part.measurableSet.union ?_
    by_cases h0 : (0 : ℝ) ∈ O
    · simp only [h0, ↓reduceIte]; exact hS_open.measurableSet.compl
    · simp only [h0, ↓reduceIte]; exact MeasurableSet.empty
  let ξ_safe : ℝ × Vec3 → ℝ := fun p => if p ∈ S then ξ₀ (e p) else 0
  let V_safe : ℝ × Vec3 → ℝ := fun p => if p ∈ S then V_opt (e p) else 0
  have hξ_safe_meas : Measurable ξ_safe := hmeas_of_contOn_open _ hξ_S
  have hV_safe_meas : Measurable V_safe := hmeas_of_contOn_open _ hV_S
  let A_win : Set (ℝ × Vec3) := S ∩ {p : ℝ × Vec3 | b_half ≤ ξ_safe p}
  have hA_win_meas : MeasurableSet A_win :=
    hS_meas.inter (measurableSet_le measurable_const hξ_safe_meas)
  let F_meas : ℝ × Vec3 → ℝ := A_win.indicator (fun p => H_v (V_safe p))
  have hF_meas : Measurable F_meas := (hH_meas.comp hV_safe_meas).indicator hA_win_meas
  have hF_eq : ∀ p ∈ S, F p = F_meas p := by
    intro p hp
    dsimp [F, F_meas, A_win, ξ_safe, V_safe]
    rw [Set.indicator_apply]
    by_cases hb : b_half ≤ ξ₀ (e p)
    · have hm : p ∈ S ∩ {q : ℝ × Vec3 | b_half ≤ if q ∈ S then ξ₀ (e q) else 0} := by
        exact ⟨hp, by simp [hp, hb]⟩
      simp [hb, hm, hp]
    · have hm : p ∉ S ∩ {q : ℝ × Vec3 | b_half ≤ if q ∈ S then ξ₀ (e q) else 0} := by
        intro h; exact hb (by simpa [hp] using h.2)
      simp [hb, hm]
  suffices hF_lp : MemLp F_meas (ENNReal.ofReal q_exp) (volume.restrict S) by
    refine hF_lp.ae_eq ?_
    filter_upwards [ae_restrict_mem hS_meas] with p hp
    exact (hF_eq p hp).symm
  have hq_pos : 0 < q_exp := lt_of_lt_of_le zero_lt_one hq1
  have hq_ne0 : ENNReal.ofReal q_exp ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
  have hq_netop : ENNReal.ofReal q_exp ≠ ⊤ := ENNReal.ofReal_ne_top
  have hH_int_lt : (∫⁻ v in Set.Ioo (-V_max) 0, ENNReal.ofReal (H_v v ^ q_exp)) < ⊤ := by
    have heq := hH_lp.eLpNorm_lt_top
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hq_ne0 hq_netop hH_lp.aestronglyMeasurable,
      ENNReal.toReal_ofReal hq_pos.le] at heq
    refine lt_of_le_of_lt (lintegral_mono fun v => ?_) heq
    rw [Real.enorm_eq_ofReal (hH_nn v), ENNReal.ofReal_rpow_of_nonneg (hH_nn v) hq_pos.le]
  -- Rewrite lintegral over S = Ioo ×ˢ ball via Measure.prod_restrict and lintegral_prod
  have hprod_res : (volume.restrict S : Measure (ℝ × Vec3)) =
      (volume.restrict (Set.Ioo (0 : ℝ) (2 * τ₀))).prod
        (volume.restrict (Metric.ball (0 : Vec3) r)) := by
    symm
    exact Measure.prod_restrict (Set.Ioo (0 : ℝ) (2 * τ₀)) (Metric.ball (0 : Vec3) r)
  have hg_meas : Measurable (fun p : ℝ × Vec3 => (‖F_meas p‖ₑ) ^ q_exp) :=
    hF_meas.enorm.pow_const q_exp
  set I_H := ∫⁻ v in Set.Ioo (-V_max) 0, ENNReal.ofReal (H_v v ^ q_exp)
  have hlin : (∫⁻ p in S, (‖F_meas p‖ₑ) ^ q_exp) < ⊤ := by
    rw [hprod_res, lintegral_prod_symm _ hg_meas.aemeasurable]
    have hslice_le : ∀ y' ∈ Metric.ball (0 : Vec3) r,
        (∫⁻ s in Set.Ioo (0 : ℝ) (2 * τ₀), (‖F_meas (s, y')‖ₑ) ^ q_exp) ≤
          ENNReal.ofReal (b_half⁻¹) * I_H := by
      intro y' hy'
      let φ : ℝ → ℝ := fun s => V_opt (joinTimeSpatial4 (f y' - s) y')
      have hmem_U : ∀ s ∈ Set.Ioo (0 : ℝ) (2 * τ₀),
          joinTimeSpatial4 (f y' - s) y' ∈ U_col := by
        intro s hs
        rw [← himg]
        exact ⟨(s, y'), ⟨hs, hy'⟩, by simp [e, graphShearEquiv4_apply]⟩
      have hφ_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) (2 * τ₀),
          HasDerivAt φ (-ξ₀ (joinTimeSpatial4 (f y' - s) y')) s := by
        intro s hs
        have hdiff : DifferentiableAt ℝ V_opt (joinTimeSpatial4 (f y' - s) y') :=
          (hV_c1.differentiableOn one_ne_zero).differentiableAt
            (hU_open.mem_nhds (hmem_U s hs))
        rw [← hV_deriv _ (hmem_U s hs)]
        exact hasDerivAt_shifted_time hdiff
      have hφ_anti : StrictAntiOn φ (Set.Ioo (0 : ℝ) (2 * τ₀)) := by
        refine strictAntiOn_of_deriv_neg (convex_Ioo 0 (2 * τ₀)) ?_ ?_
        · exact fun s hs => (hφ_deriv s hs).continuousAt.continuousWithinAt
        · intro s hs
          rw [interior_Ioo] at hs
          rw [(hφ_deriv s hs).deriv]
          linarith [hξ₀_pos _ (hmem_U s hs)]
      have hφ_inj : Set.InjOn φ (Set.Ioo (0 : ℝ) (2 * τ₀)) := hφ_anti.injOn
      have hpt : ∀ s ∈ Set.Ioo (0 : ℝ) (2 * τ₀),
          (‖F_meas (s, y')‖ₑ) ^ q_exp ≤
            ENNReal.ofReal (b_half⁻¹) *
              (ENNReal.ofReal |-ξ₀ (joinTimeSpatial4 (f y' - s) y')| *
                ENNReal.ofReal (H_v (φ s) ^ q_exp)) := by
        intro s hs
        have hpS : (s, y') ∈ S := ⟨hs, hy'⟩
        have hFeq : F_meas (s, y') =
            if b_half ≤ ξ₀ (joinTimeSpatial4 (f y' - s) y') then H_v (φ s) else 0 := by
          rw [← hF_eq (s, y') hpS]
          simp only [F, φ, e, graphShearEquiv4_apply]
        rw [hFeq]
        split_ifs with hbh
        · rw [Real.enorm_eq_ofReal (hH_nn (φ s)),
            ENNReal.ofReal_rpow_of_nonneg (hH_nn (φ s)) hq_pos.le]
          have h1 : (1 : ℝ) ≤ b_half⁻¹ * |-ξ₀ (joinTimeSpatial4 (f y' - s) y')| := by
            rw [abs_neg, abs_of_pos (hξ₀_pos _ (hmem_U s hs)), inv_mul_eq_div, one_le_div hb_half]
            exact hbh
          calc ENNReal.ofReal (H_v (φ s) ^ q_exp)
              = 1 * ENNReal.ofReal (H_v (φ s) ^ q_exp) := (one_mul _).symm
            _ ≤ ENNReal.ofReal (b_half⁻¹ * |-ξ₀ (joinTimeSpatial4 (f y' - s) y')|) *
                  ENNReal.ofReal (H_v (φ s) ^ q_exp) :=
                mul_le_mul_of_nonneg_right (by simpa using ENNReal.ofReal_le_ofReal h1) zero_le
            _ = ENNReal.ofReal (b_half⁻¹) *
                  (ENNReal.ofReal |-ξ₀ (joinTimeSpatial4 (f y' - s) y')| *
                    ENNReal.ofReal (H_v (φ s) ^ q_exp)) := by
                rw [ENNReal.ofReal_mul (inv_nonneg.mpr hb_half.le), mul_assoc]
        · simp [ENNReal.zero_rpow_of_pos hq_pos]
      calc (∫⁻ s in Set.Ioo (0 : ℝ) (2 * τ₀), (‖F_meas (s, y')‖ₑ) ^ q_exp)
          ≤ ∫⁻ s in Set.Ioo (0 : ℝ) (2 * τ₀),
              ENNReal.ofReal (b_half⁻¹) *
                (ENNReal.ofReal |-ξ₀ (joinTimeSpatial4 (f y' - s) y')| *
                  ENNReal.ofReal (H_v (φ s) ^ q_exp)) :=
            setLIntegral_mono' measurableSet_Ioo hpt
        _ = ENNReal.ofReal (b_half⁻¹) *
              ∫⁻ s in Set.Ioo (0 : ℝ) (2 * τ₀),
                ENNReal.ofReal |-ξ₀ (joinTimeSpatial4 (f y' - s) y')| *
                  ENNReal.ofReal (H_v (φ s) ^ q_exp) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal (b_half⁻¹) *
              ∫⁻ v in φ '' Set.Ioo (0 : ℝ) (2 * τ₀), ENNReal.ofReal (H_v v ^ q_exp) := by
            rw [← lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
              (fun s hs => (hφ_deriv s hs).hasDerivWithinAt) hφ_inj
              (fun v => ENNReal.ofReal (H_v v ^ q_exp))]
        _ ≤ ENNReal.ofReal (b_half⁻¹) * I_H := by
            refine mul_le_mul_of_nonneg_left (lintegral_mono_set ?_) zero_le
            rintro _ ⟨s, hs, rfl⟩
            exact hV_range _ (hmem_U s hs)
    calc (∫⁻ y' in Metric.ball (0 : Vec3) r,
            ∫⁻ s in Set.Ioo (0 : ℝ) (2 * τ₀), (‖F_meas (s, y')‖ₑ) ^ q_exp)
        ≤ ∫⁻ _ in Metric.ball (0 : Vec3) r, ENNReal.ofReal (b_half⁻¹) * I_H :=
          setLIntegral_mono' Metric.isOpen_ball.measurableSet hslice_le
      _ = (ENNReal.ofReal (b_half⁻¹) * I_H) * volume (Metric.ball (0 : Vec3) r) := by
          rw [setLIntegral_const]
      _ < ⊤ := ENNReal.mul_lt_top
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hH_int_lt)
          MeasureTheory.measure_ball_lt_top
  rw [memLp_iff,
    eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hq_ne0 hq_netop hF_meas.aestronglyMeasurable,
    ENNReal.toReal_ofReal hq_pos.le]
  exact hlin


/-! ## Section 3: Intrinsic Double-Null Tidal Structure and Auxiliary Windowed Test Tensor -/

/-- Intrinsic wedge product `(α ∧ β)_p(u, v) = α_p(u) β_p(v) - α_p(v) β_p(u)` of two `1`-forms on `M`. -/
def intrinsicWedge2Form4 {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M]
    (α β : (p : M) → TangentSpace I₄ p →L[ℝ] ℝ) (p : M)
    (u v : TangentSpace I₄ p) : ℝ :=
  α p u * β p v - α p v * β p u

/-- A `1`-form `α` on `M` is smooth (`C^∞`) when pairing `α` with any vector field that is `C^∞` at
`p` yields a scalar function that is `C^∞` at `p`. -/
def IsSmooth1Form4 {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    (α : (p : M) → TangentSpace I₄ p →L[ℝ] ℝ) : Prop :=
  ∀ (X : PseudoRiemannianMetric.TangentField I₄ M) (p : M),
    ContMDiffAt I₄ (𝓘(ℝ, Vec4)).tangent ∞ (fun q => Bundle.TotalSpace.mk' Vec4 q (X q)) p →
    ContMDiffAt I₄ 𝓘(ℝ, ℝ) ∞ (fun q => α q (X q)) p

/-- Coordinate components of a smooth `1`-form `α` in any maximal-atlas chart `cp` are `C^∞` on
`cp.target`. -/
lemma contDiffOn_chart1Form4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {α : (p : M) → TangentSpace I₄ p →L[ℝ] ℝ} (hα : IsSmooth1Form4 α)
    (cp : OpenPartialHomeomorph M Vec4) (hcp : cp ∈ IsManifold.maximalAtlas I₄ ∞ M)
    (μ : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => α (cp.symm y) (AtlasChart.field cp (basisVec4 μ) (cp.symm y))) cp.target := by
  intro y hy
  have hp : cp.symm y ∈ cp.source := cp.map_target hy
  have h1 : ContMDiffAt I₄ 𝓘(ℝ, ℝ) ∞
      (fun q => α q (AtlasChart.field cp (basisVec4 μ) q)) (cp.symm y) :=
    hα (AtlasChart.field cp (basisVec4 μ)) (cp.symm y)
      (AtlasChart.field_smooth cp hcp (basisVec4 μ) hp)
  have h2 : ContMDiffAt I₄ 𝓘(ℝ, ℝ) ∞
      (fun z => α (cp.symm z) (AtlasChart.field cp (basisVec4 μ) (cp.symm z))) y :=
    h1.comp y (contMDiffAt_symm_of_mem_maximalAtlas hcp hy)
  exact h2.contDiffAt.contDiffWithinAt

/-- Coordinate pullback `y ↦ Φ (cp.symm y)` of a `C^∞` scalar `Φ : M → ℝ` is `C^∞` on `cp.target`,
and its chart differential components equal `pderiv4 μ (Φ ∘ cp.symm)` and are `C^∞` on `cp.target`. -/
lemma contDiffOn_chartScalar_and_mvfderiv4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {Φ : M → ℝ} (hΦ : ContMDiff I₄ 𝓘(ℝ, ℝ) ∞ Φ)
    (cp : OpenPartialHomeomorph M Vec4) (hcp : cp ∈ IsManifold.maximalAtlas I₄ ∞ M) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Φ (cp.symm y)) cp.target ∧
      (∀ y ∈ cp.target, ∀ μ : Fin 4,
        mvfderiv I₄ Φ (cp.symm y)
          (AtlasChart.field cp (basisVec4 μ) (cp.symm y)) =
          pderiv4 μ (fun z => Φ (cp.symm z)) y) ∧
      (∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
        (fun y => mvfderiv I₄ Φ (cp.symm y)
          (AtlasChart.field cp (basisVec4 μ) (cp.symm y))) cp.target) := by
  have hsc : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Φ (cp.symm y)) cp.target := by
    intro y hy
    exact ((hΦ.contMDiffAt.comp y (contMDiffAt_symm_of_mem_maximalAtlas hcp hy)).contDiffAt).contDiffWithinAt
  have heq : ∀ y ∈ cp.target, ∀ μ : Fin 4,
      mvfderiv I₄ Φ (cp.symm y)
        (AtlasChart.field cp (basisVec4 μ) (cp.symm y)) =
        pderiv4 μ (fun z => Φ (cp.symm z)) y := by
    intro y hy μ
    have hp : cp.symm y ∈ cp.source := cp.map_target hy
    have hr := AtlasChart.rate cp hcp hp Φ (basisVec4 μ)
    rw [cp.right_inv hy] at hr
    exact hr
  refine ⟨hsc, heq, fun μ => ?_⟩
  have hp_sm : ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 μ (fun z => Φ (cp.symm z))) cp.target := by
    unfold pderiv4
    have hfd : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (fun z => Φ (cp.symm z))) cp.target :=
      hsc.fderiv_of_isOpen cp.open_target (by simp)
    exact (ContinuousLinearMap.apply ℝ ℝ (basisVec4 μ)).contDiff.comp_contDiffOn hfd
  exact hp_sm.congr fun y hy => heq y hy μ

/-- Intrinsic double-null semi-orthonormal coframe and tidal curvature structure on a smooth
four-dimensional time-oriented Lorentzian manifold `(M, g, T)`. No coordinate system of `M`, no
Killing symmetry, and no parallel bivector are assumed. -/
structure IntrinsicDoubleNullTidalStructure4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M) (T : TimeOrientation4 g) (q_conn : ℝ) where
  V_max : ℝ
  hV_max_pos : 0 < V_max
  V_opt : M → ℝ
  U_aff : M → ℝ
  hV_smooth : ContMDiff I₄ 𝓘(ℝ, ℝ) ∞ V_opt
  hU_smooth : ContMDiff I₄ 𝓘(ℝ, ℝ) ∞ U_aff
  hV_range : ∀ p : M, V_opt p ∈ Set.Ioo (-V_max) 0
  hU_pos : ∀ p : M, 0 < U_aff p
  w₀ : (p : M) → TangentSpace I₄ p →L[ℝ] ℝ
  e₁ : (p : M) → TangentSpace I₄ p →L[ℝ] ℝ
  e₂ : (p : M) → TangentSpace I₄ p →L[ℝ] ℝ
  hw₀_smooth : IsSmooth1Form4 w₀
  he₁_smooth : IsSmooth1Form4 e₁
  he₂_smooth : IsSmooth1Form4 e₂
  hmetric_decomp : ∀ (p : M) (u v : TangentSpace I₄ p),
    g.form p u v =
      w₀ p u * (mvfderiv I₄ V_opt p v) +
      (mvfderiv I₄ V_opt p u) * w₀ p v +
      e₁ p u * e₁ p v + e₂ p u * e₂ p v
  lam_lapse : M → ℝ
  Φ_lapse : ℝ → ℝ
  hlam_pos : ∀ p : M, 0 < lam_lapse p
  hΦ_cont : Continuous Φ_lapse
  hlam_le : ∀ p : M, lam_lapse p ≤ Φ_lapse (U_aff p)
  hw₀_collinear : ∀ (p : M) (u : TangentSpace I₄ p),
    w₀ p u = -lam_lapse p * (mvfderiv I₄ U_aff p u)
  hdV_pos_on_future : ∀ (p : M) (u : TangentSpace I₄ p),
    g.form p u u < 0 → g.form p (T.vec p) u < 0 →
      0 < mvfderiv I₄ V_opt p u
  hfuture_complete :
    ∀ (τ₀ C_spd δ : ℝ), 0 < τ₀ → 0 < δ →
      ∀ σ : ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ) I₄ 1 σ (Set.Ioc 0 τ₀) →
        (∀ s ∈ Set.Ioc 0 τ₀, V_opt (σ τ₀) ≤ V_opt (σ s) ∧ V_opt (σ s) ≤ -δ) →
        (∀ s ∈ Set.Ioc 0 τ₀, U_aff (σ τ₀) ≤ U_aff (σ s) ∧ U_aff (σ s) ≤ U_aff (σ τ₀) + C_spd * τ₀) →
        (∀ s ∈ Set.Ioc 0 τ₀,
          |mvfderiv I₄ V_opt (σ s) (curveVelocity4 σ s)| +
          |mvfderiv I₄ U_aff (σ s) (curveVelocity4 σ s)| +
          |e₁ (σ s) (curveVelocity4 σ s)| +
          |e₂ (σ s) (curveVelocity4 σ s)| ≤ C_spd) →
        ∃ x_lim : M, Filter.Tendsto σ (𝓝[>] (0 : ℝ)) (𝓝 x_lim)
  H_opt : ℝ → ℝ
  C_opt : ℝ
  hH_opt_meas : Measurable H_opt
  hH_opt_nn : ∀ v : ℝ, 0 ≤ H_opt v
  hH_opt_int : Integrable H_opt (volume.restrict (Set.Ioo (-V_max) 0))
  hC_opt_nn : 0 ≤ C_opt
  hray_ode_U :
    ∀ (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _)),
      g.toPseudoRiemannianMetric.Compatible D → D.torsion = 0 →
      ∀ (X : PseudoRiemannianMetric.TangentField I₄ M) (p : M),
        MDifferentiableAt I₄ (𝓘(ℝ, Vec4)).tangent
          (fun q => Bundle.TotalSpace.mk' Vec4 q (X q)) p →
        g.form p (X p) (X p) < 0 → g.form p (T.vec p) (X p) < 0 →
        |covDeriv1FormEval4 D (mvfderiv I₄ U_aff) X X p| ≤
          (mvfderiv I₄ U_aff p (X p)) *
            (H_opt (V_opt p) * (mvfderiv I₄ V_opt p (X p)) +
             (C_opt / (U_aff p) ^ 2) * (mvfderiv I₄ U_aff p (X p)))
  hray_ode_V :
    ∀ (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _)),
      g.toPseudoRiemannianMetric.Compatible D → D.torsion = 0 →
      ∀ (X : PseudoRiemannianMetric.TangentField I₄ M) (p : M),
        MDifferentiableAt I₄ (𝓘(ℝ, Vec4)).tangent
          (fun q => Bundle.TotalSpace.mk' Vec4 q (X q)) p →
        g.form p (X p) (X p) < 0 → g.form p (T.vec p) (X p) < 0 →
        |covDeriv1FormEval4 D (mvfderiv I₄ V_opt) X X p| ≤
          (mvfderiv I₄ V_opt p (X p)) *
            (H_opt (V_opt p) * (mvfderiv I₄ V_opt p (X p)) +
             C_opt * (mvfderiv I₄ U_aff p (X p)))
  H_conn : ℝ → ℝ
  hH_conn_meas : Measurable H_conn
  hH_conn_nn : ∀ v : ℝ, 0 ≤ H_conn v
  hH_conn_lq : MemLp H_conn (ENNReal.ofReal q_conn) (volume.restrict (Set.Ioo (-V_max) 0))
  hconn_band :
    ∀ (U₁ U₂ : ℝ), 0 < U₁ → U₁ ≤ U₂ →
      ∃ C_band : ℝ, 0 ≤ C_band ∧
        ∀ (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _)),
          g.toPseudoRiemannianMetric.Compatible D → D.torsion = 0 →
          ∀ (X Y : PseudoRiemannianMetric.TangentField I₄ M) (p : M),
            MDifferentiableAt I₄ (𝓘(ℝ, Vec4)).tangent
              (fun q => Bundle.TotalSpace.mk' Vec4 q (Y q)) p →
            U_aff p ∈ Set.Icc U₁ U₂ →
            let N_frame := fun v : TangentSpace I₄ p =>
              |mvfderiv I₄ V_opt p v| + |mvfderiv I₄ U_aff p v| +
              |e₁ p v| + |e₂ p v|
            |covDeriv1FormEval4 D (mvfderiv I₄ V_opt) X Y p| +
            |covDeriv1FormEval4 D (mvfderiv I₄ U_aff) X Y p| +
            |covDeriv1FormEval4 D e₁ X Y p| +
            |covDeriv1FormEval4 D e₂ X Y p| ≤
              C_band * (1 + H_conn (V_opt p)) * N_frame (X p) * N_frame (Y p)
  R_low : ℝ → ℝ
  hR_low_cont : ContinuousOn R_low (Set.Ioo (-V_max) 0)
  hR_low_nn : ∀ v : ℝ, 0 ≤ R_low v
  H_rem : ℝ → ℝ
  hH_rem_meas : Measurable H_rem
  hH_rem_nn : ∀ v : ℝ, 0 ≤ H_rem v
  hH_rem_int : Integrable H_rem (volume.restrict (Set.Ioo (-V_max) 0))
  hR_decomp :
    ∀ (U₁ U₂ : ℝ), 0 < U₁ → U₁ ≤ U₂ →
      ∃ c_low_band C_rem_band : ℝ, 0 < c_low_band ∧ 0 ≤ C_rem_band ∧
        ∀ (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
          (hg : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0) (p : M),
          U_aff p ∈ Set.Icc U₁ U₂ →
          ∃ R₀₁₀₁ R₀₂₀₂ R₀₃₀₃ R₁₃₁₃ R₂₃₂₃ R₀₂₁₂ R₀₃₁₃ : ℝ,
            c_low_band * R_low (V_opt p) ≤ R₁₃₁₃ ∧
            |R₀₁₀₁| + |R₀₂₀₂| + |R₀₃₀₃| + |R₂₃₂₃| + |R₀₂₁₂| + |R₀₃₁₃| ≤
              C_rem_band * H_rem (V_opt p) ∧
            ∀ u₁ u₂ u₃ u₄ : TangentSpace I₄ p,
              let dV := mvfderiv I₄ V_opt
              (loweredRiemann g.toPseudoRiemannianMetric D
                  (leviCivita_contMDiffOn g.toPseudoRiemannianMetric D hg ht) ht p).eval
                  u₁ u₂ u₃ u₄ =
                R₀₁₀₁ * (intrinsicWedge2Form4 w₀ dV p u₁ u₂ *
                         intrinsicWedge2Form4 w₀ dV p u₃ u₄) +
                R₀₂₀₂ * (intrinsicWedge2Form4 w₀ e₁ p u₁ u₂ *
                         intrinsicWedge2Form4 w₀ e₁ p u₃ u₄) +
                R₀₃₀₃ * (intrinsicWedge2Form4 w₀ e₂ p u₁ u₂ *
                         intrinsicWedge2Form4 w₀ e₂ p u₃ u₄) +
                (-R₁₃₁₃) * (intrinsicWedge2Form4 dV e₁ p u₁ u₂ *
                            intrinsicWedge2Form4 dV e₁ p u₃ u₄) +
                R₁₃₁₃ * (intrinsicWedge2Form4 dV e₂ p u₁ u₂ *
                         intrinsicWedge2Form4 dV e₂ p u₃ u₄) +
                R₂₃₂₃ * (intrinsicWedge2Form4 e₁ e₂ p u₁ u₂ *
                         intrinsicWedge2Form4 e₁ e₂ p u₃ u₄) +
                R₀₂₁₂ * (intrinsicWedge2Form4 w₀ e₁ p u₁ u₂ *
                         intrinsicWedge2Form4 dV e₁ p u₃ u₄ +
                         intrinsicWedge2Form4 dV e₁ p u₁ u₂ *
                         intrinsicWedge2Form4 w₀ e₁ p u₃ u₄) +
                R₀₃₁₃ * (intrinsicWedge2Form4 w₀ e₂ p u₁ u₂ *
                         intrinsicWedge2Form4 dV e₂ p u₃ u₄ +
                         intrinsicWedge2Form4 dV e₂ p u₁ u₂ *
                         intrinsicWedge2Form4 w₀ e₂ p u₃ u₄)

/-- Every component of a `G_inv`-null covector `α` with `0 < α 0` and `(1 / 500)`-nearly-Minkowski
`G_inv` satisfies `|α k| ≤ 2 * α 0`. -/
lemma null_covector_abs_le_two_mul_zero4
    {G_inv : Matrix (Fin 4) (Fin 4) ℝ}
    (hclose : ∀ i j : Fin 4, |G_inv i j - minkowskiInvMat4 i j| ≤ 1 / 500)
    {α : Fin 4 → ℝ} (hnull : covectorPair4 G_inv α α = 0) (hα0 : 0 < α 0)
    (k : Fin 4) :
    |α k| ≤ 2 * α 0 := by
  have hnorm := (null_covector_norm_bounds4 hclose hnull).2
  apply abs_le_of_sq_le4 (by positivity)
  have hle : (α k) ^ 2 ≤ ∑ a : Fin 4, (α a) ^ 2 :=
    Finset.single_le_sum (f := fun a : Fin 4 => (α a) ^ 2)
      (fun a _ => sq_nonneg (α a)) (Finset.mem_univ k)
  nlinarith [hle, hnorm]

/-- Collinearity `w k = -lam * ζ k` (`0 < lam`) transfers nullness `covectorPair4 G_inv w w = 0` to
`covectorPair4 G_inv ζ ζ = 0`, forces `0 < ζ 0` when `G 0 0 < 0` and `0 < ξ 0`, and gives the
algebraic boost bound `(e₁ 0 / ξ 0)² + (e₂ 0 / ξ 0)² ≤ 2 * lam * ζ 0 / ξ 0`. -/
lemma collinear_null_and_boost_le4
    {G_inv : Matrix (Fin 4) (Fin 4) ℝ}
    {w ζ ξ e₁ e₂ : Fin 4 → ℝ} {lam G00 : ℝ}
    (hlam : 0 < lam)
    (hw_col : ∀ k : Fin 4, w k = -lam * ζ k)
    (hw_null : covectorPair4 G_inv w w = 0)
    (hG00_eq : G00 = 2 * w 0 * ξ 0 + (e₁ 0) ^ 2 + (e₂ 0) ^ 2)
    (hG00_neg : G00 < 0)
    (hξ0 : 0 < ξ 0) :
    covectorPair4 G_inv ζ ζ = 0 ∧
      0 < ζ 0 ∧
      (e₁ 0 / ξ 0) ^ 2 + (e₂ 0 / ξ 0) ^ 2 ≤ 2 * lam * ζ 0 / ξ 0 := by
  have hζ_null : covectorPair4 G_inv ζ ζ = 0 := by
    have hscale : covectorPair4 G_inv w w = lam ^ 2 * covectorPair4 G_inv ζ ζ := by
      unfold covectorPair4
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hw_col i, hw_col j]
      ring
    rw [hscale] at hw_null
    exact (mul_eq_zero.mp hw_null).resolve_left (pow_ne_zero 2 hlam.ne')
  have he_lt : (e₁ 0) ^ 2 + (e₂ 0) ^ 2 < 2 * lam * ζ 0 * ξ 0 := by
    have h0 : 2 * (-lam * ζ 0) * ξ 0 + (e₁ 0) ^ 2 + (e₂ 0) ^ 2 < 0 := by
      rw [← hw_col 0, ← hG00_eq]
      exact hG00_neg
    linarith
  have hprod_pos : 0 < 2 * lam * ζ 0 * ξ 0 :=
    lt_of_le_of_lt (add_nonneg (sq_nonneg _) (sq_nonneg _)) he_lt
  have hζ0 : 0 < ζ 0 := by
    by_contra hnot
    push Not at hnot
    have hle0 : 2 * lam * ζ 0 * ξ 0 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) hnot) hξ0.le
    linarith
  have hq_le : (e₁ 0 / ξ 0) ^ 2 + (e₂ 0 / ξ 0) ^ 2 ≤ 2 * lam * ζ 0 / ξ 0 := by
    rw [div_pow, div_pow, ← add_div, div_le_iff₀ (sq_pos_of_pos hξ0)]
    calc (e₁ 0) ^ 2 + (e₂ 0) ^ 2
        ≤ 2 * lam * ζ 0 * ξ 0 := he_lt.le
      _ = 2 * lam * ζ 0 / ξ 0 * (ξ 0) ^ 2 := by
          field_simp [hξ0.ne']
  exact ⟨hζ_null, hζ0, hq_le⟩

/-- Damped bound `|boostDampedTestArray4 ...| ≤ 18 * (1 + q)⁻¹ ^ 2` inside `{b_min / 2 ≤ ξ y 0 ≤ 2 * b_max}`
and `= 0` outside. -/
lemma abs_boostDampedTestArray4_damped_le
    {G : Vec4 → Matrix (Fin 4) (Fin 4) ℝ}
    {w₀ ξ e₁ e₂ : Vec4 → Fin 4 → ℝ}
    {U : Set Vec4} {b_min b_max : ℝ}
    (hb_min : 0 < b_min) (hbb : b_min ≤ b_max)
    (hsymm : ∀ y ∈ U, (G y)⁻¹.IsSymm)
    (hclose : ∀ y ∈ U, ∀ i j : Fin 4, |(G y)⁻¹ i j - minkowskiInvMat4 i j| ≤ 1 / 500)
    (hG : ∀ y ∈ U, ∀ i j : Fin 4,
      G y i j = w₀ y i * ξ y j + ξ y i * w₀ y j + e₁ y i * e₁ y j + e₂ y i * e₂ y j)
    (hG00_lo : ∀ y ∈ U, (-2 : ℝ) ≤ G y 0 0)
    (hG00_hi : ∀ y ∈ U, G y 0 0 < 0)
    (hdet : ∀ y ∈ U, (G y).det ≠ 0)
    {y : Vec4} (hy : y ∈ U) (a b c d : Fin 4) :
    let q := (e₁ y 0 / ξ y 0) ^ 2 + (e₂ y 0 / ξ y 0) ^ 2
    |boostDampedTestArray4 b_min b_max ξ e₁ e₂ y a b c d| ≤
      if b_min / 2 ≤ ξ y 0 ∧ ξ y 0 ≤ 2 * b_max then 18 * (1 + q)⁻¹ ^ 2 else 0 := by
  have hb_max : 0 < b_max := lt_of_lt_of_le hb_min hbb
  dsimp only
  split_ifs with hwin
  · obtain ⟨_, _, _, hŴ₁, hŴ₂, _, _, _, _⟩ :=
      coframe_component_bounds4 (hsymm y hy) (hclose y hy) (hG y hy)
        (hG00_lo y hy) (hG00_hi y hy) (hdet y hy) (by positivity : 0 < b_min / 2) hwin.1 hwin.2
    unfold boostDampedTestArray4
    dsimp only
    set q := (e₁ y 0 / ξ y 0) ^ 2 + (e₂ y 0 / ξ y 0) ^ 2
    have hq_nn : 0 ≤ q := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hinv0 : 0 ≤ (1 + q)⁻¹ := inv_nonneg.mpr (by linarith)
    have hinv1 : (1 + q)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hχ := boostWindowCutoff4_mem_Icc b_min b_max (ξ y 0)
    have hχ2 : |(boostWindowCutoff4 b_min b_max (ξ y 0)) ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [hχ.1, hχ.2]
    have hdamp : |(1 + q)⁻¹ ^ 4| ≤ (1 + q)⁻¹ ^ 2 := by
      rw [abs_of_nonneg (pow_nonneg hinv0 4)]
      calc (1 + q)⁻¹ ^ 4 = (1 + q)⁻¹ ^ 2 * (1 + q)⁻¹ ^ 2 := by ring
        _ ≤ (1 + q)⁻¹ ^ 2 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hinv0 hinv1) (sq_nonneg _)
        _ = (1 + q)⁻¹ ^ 2 := mul_one _
    have hbiv : |normalizedNullBivector4 (ξ y) (e₂ y) a b *
          normalizedNullBivector4 (ξ y) (e₂ y) c d -
        normalizedNullBivector4 (ξ y) (e₁ y) a b *
          normalizedNullBivector4 (ξ y) (e₁ y) c d| ≤ 18 := by
      calc |normalizedNullBivector4 (ξ y) (e₂ y) a b *
              normalizedNullBivector4 (ξ y) (e₂ y) c d -
            normalizedNullBivector4 (ξ y) (e₁ y) a b *
              normalizedNullBivector4 (ξ y) (e₁ y) c d|
          ≤ |normalizedNullBivector4 (ξ y) (e₂ y) a b| *
              |normalizedNullBivector4 (ξ y) (e₂ y) c d| +
            |normalizedNullBivector4 (ξ y) (e₁ y) a b| *
              |normalizedNullBivector4 (ξ y) (e₁ y) c d| := abs_sub_mul_le4 _ _ _ _
        _ ≤ 3 * 3 + 3 * 3 := add_le_add
            (mul_le_mul (hŴ₂ a b) (hŴ₂ c d) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 3))
            (mul_le_mul (hŴ₁ a b) (hŴ₁ c d) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 3))
        _ = 18 := by norm_num
    rw [abs_mul, abs_mul]
    calc |(boostWindowCutoff4 b_min b_max (ξ y 0)) ^ 2| * |(1 + q)⁻¹ ^ 4| *
          |normalizedNullBivector4 (ξ y) (e₂ y) a b *
              normalizedNullBivector4 (ξ y) (e₂ y) c d -
            normalizedNullBivector4 (ξ y) (e₁ y) a b *
              normalizedNullBivector4 (ξ y) (e₁ y) c d|
        ≤ (1 * (1 + q)⁻¹ ^ 2) * 18 := mul_le_mul
            (mul_le_mul hχ2 hdamp (abs_nonneg _) zero_le_one)
            hbiv (abs_nonneg _) (by positivity)
      _ = 18 * (1 + q)⁻¹ ^ 2 := by ring
  · have hχ0 : boostWindowCutoff4 b_min b_max (ξ y 0) = 0 := by
      by_cases hlo : b_min / 2 ≤ ξ y 0
      · have hhi : 2 * b_max < ξ y 0 := lt_of_not_ge fun h => hwin ⟨hlo, h⟩
        exact boostWindowCutoff4_eq_zero_of_ge hb_max hhi.le
      · push Not at hlo
        exact boostWindowCutoff4_eq_zero_of_le hb_min hlo.le
    unfold boostDampedTestArray4
    simp [hχ0]

/-- Triple-windowed boost-damped `4`-index test tensor localized simultaneously to
`ξ 0 ∈ [b_min / 2, 2 * b_max]`, `ζ 0 ∈ [ζ_min / 2, 2 * ζ_max]`, and
`U_chart ∈ [U_lo / 2, 2 * U_hi]`, while equal to `boostDampedTestArray4` on the good tube
`ξ 0 ∈ [b_min, b_max]`, `ζ 0 ∈ [ζ_min, ζ_max]`, `U_chart ∈ [U_lo, U_hi]`. -/
def auxWindowedBoostTestArray4
    (b_min b_max ζ_min ζ_max U_lo U_hi : ℝ)
    (U_chart : Vec4 → ℝ) (ζ ξ e₁ e₂ : Vec4 → Fin 4 → ℝ)
    (y : Vec4) (a b c d : Fin 4) : ℝ :=
  (boostWindowCutoff4 ζ_min ζ_max (ζ y 0)) ^ 2 *
    (boostWindowCutoff4 U_lo U_hi (U_chart y)) ^ 2 *
    boostDampedTestArray4 b_min b_max ξ e₁ e₂ y a b c d

lemma contDiffOn_auxWindowedBoostTestArray4
    {U : Set Vec4} {b_min b_max ζ_min ζ_max U_lo U_hi : ℝ}
    {U_chart : Vec4 → ℝ} {ζ ξ e₁ e₂ : Vec4 → Fin 4 → ℝ}
    (hξ_pos : ∀ y ∈ U, 0 < ξ y 0)
    (hU_sm : ContDiffOn ℝ (⊤ : ℕ∞) U_chart U)
    (hζ_sm : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ζ y μ) U)
    (hξ_sm : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ξ y μ) U)
    (he₁_sm : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => e₁ y μ) U)
    (he₂_sm : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => e₂ y μ) U)
    (a b c d : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => auxWindowedBoostTestArray4 b_min b_max ζ_min ζ_max U_lo U_hi
        U_chart ζ ξ e₁ e₂ y a b c d) U := by
  unfold auxWindowedBoostTestArray4
  have h1 : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => (boostWindowCutoff4 ζ_min ζ_max (ζ y 0)) ^ 2) U :=
    ((contDiff_boostWindowCutoff4 ζ_min ζ_max).comp_contDiffOn (hζ_sm 0)).pow 2
  have h2 : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => (boostWindowCutoff4 U_lo U_hi (U_chart y)) ^ 2) U :=
    ((contDiff_boostWindowCutoff4 U_lo U_hi).comp_contDiffOn hU_sm).pow 2
  exact (h1.mul h2).mul (contDiffOn_boostDampedTestArray4 hξ_pos hξ_sm he₁_sm he₂_sm a b c d)

lemma abs_auxWindowedBoostTestArray4_le
    {G : Vec4 → Matrix (Fin 4) (Fin 4) ℝ}
    {U_chart : Vec4 → ℝ} {w₀ ζ ξ e₁ e₂ : Vec4 → Fin 4 → ℝ}
    {U : Set Vec4} {b_min b_max ζ_min ζ_max U_lo U_hi : ℝ}
    (hb_min : 0 < b_min) (hbb : b_min ≤ b_max)
    (hsymm : ∀ y ∈ U, (G y)⁻¹.IsSymm)
    (hclose : ∀ y ∈ U, ∀ i j : Fin 4, |(G y)⁻¹ i j - minkowskiInvMat4 i j| ≤ 1 / 500)
    (hG : ∀ y ∈ U, ∀ i j : Fin 4,
      G y i j = w₀ y i * ξ y j + ξ y i * w₀ y j + e₁ y i * e₁ y j + e₂ y i * e₂ y j)
    (hG00_lo : ∀ y ∈ U, (-2 : ℝ) ≤ G y 0 0)
    (hG00_hi : ∀ y ∈ U, G y 0 0 < 0)
    (hdet : ∀ y ∈ U, (G y).det ≠ 0)
    {y : Vec4} (hy : y ∈ U) (a b c d : Fin 4) :
    |auxWindowedBoostTestArray4 b_min b_max ζ_min ζ_max U_lo U_hi
        U_chart ζ ξ e₁ e₂ y a b c d| ≤ 20 := by
  unfold auxWindowedBoostTestArray4
  have h1 := boostWindowCutoff4_mem_Icc ζ_min ζ_max (ζ y 0)
  have h2 := boostWindowCutoff4_mem_Icc U_lo U_hi (U_chart y)
  have hc1 : |(boostWindowCutoff4 ζ_min ζ_max (ζ y 0)) ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [h1.1, h1.2]
  have hc2 : |(boostWindowCutoff4 U_lo U_hi (U_chart y)) ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [h2.1, h2.2]
  have hbd := abs_boostDampedTestArray4_le hb_min hbb hsymm hclose hG hG00_lo hG00_hi hdet hy a b c d
  rw [abs_mul, abs_mul]
  calc |(boostWindowCutoff4 ζ_min ζ_max (ζ y 0)) ^ 2| *
        |(boostWindowCutoff4 U_lo U_hi (U_chart y)) ^ 2| *
        |boostDampedTestArray4 b_min b_max ξ e₁ e₂ y a b c d|
      ≤ (1 * 1) * 20 := mul_le_mul
          (mul_le_mul hc1 hc2 (abs_nonneg _) zero_le_one) hbd (abs_nonneg _) (by positivity)
    _ = 20 := by ring

/-- Pointwise partial derivative bound for `auxWindowedBoostTestArray4`, supported inside the
compactly-controlled triple window `ξ 0 ∈ [b_min / 2, 2 * b_max]`,
`ζ 0 ∈ [ζ_min / 2, 2 * ζ_max]`, `U_chart ∈ [U_lo / 2, 2 * U_hi]`. -/
theorem abs_pderiv4_auxWindowedBoostTestArray4_le
    {G : Vec4 → Matrix (Fin 4) (Fin 4) ℝ}
    {U_chart : Vec4 → ℝ} {w₀ ζ ξ e₁ e₂ : Vec4 → Fin 4 → ℝ}
    {U : Set Vec4} (hU_open : IsOpen U)
    {b_min b_max ζ_min ζ_max U_lo U_hi : ℝ}
    (hb_min : 0 < b_min) (hbb : b_min ≤ b_max)
    (hζ_min : 0 < ζ_min) (hζζ : ζ_min ≤ ζ_max)
    (hU_lo : 0 < U_lo) (hUU : U_lo ≤ U_hi)
    (hξ_pos : ∀ y ∈ U, 0 < ξ y 0)
    (hU_sm : ContDiffOn ℝ (⊤ : ℕ∞) U_chart U)
    (hU_pderiv : ∀ y ∈ U, ∀ e : Fin 4, pderiv4 e U_chart y = ζ y e)
    (hζ_sm : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ζ y μ) U)
    (hξ_sm : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => ξ y μ) U)
    (he₁_sm : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => e₁ y μ) U)
    (he₂_sm : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => e₂ y μ) U)
    (hsymm : ∀ y ∈ U, (G y)⁻¹.IsSymm)
    (hclose : ∀ y ∈ U, ∀ i j : Fin 4, |(G y)⁻¹ i j - minkowskiInvMat4 i j| ≤ 1 / 500)
    (hG : ∀ y ∈ U, ∀ i j : Fin 4,
      G y i j = w₀ y i * ξ y j + ξ y i * w₀ y j + e₁ y i * e₁ y j + e₂ y i * e₂ y j)
    (hG00_lo : ∀ y ∈ U, (-2 : ℝ) ≤ G y 0 0)
    (hG00_hi : ∀ y ∈ U, G y 0 0 < 0)
    (hdet : ∀ y ∈ U, (G y).det ≠ 0) :
    ∃ C_aux : ℝ, 0 ≤ C_aux ∧
      ∀ y ∈ U, ∀ e a b c d : Fin 4,
        let q := (e₁ y 0 / ξ y 0) ^ 2 + (e₂ y 0 / ξ y 0) ^ 2
        |pderiv4 e (fun z => auxWindowedBoostTestArray4 b_min b_max ζ_min ζ_max U_lo U_hi
            U_chart ζ ξ e₁ e₂ z a b c d) y| ≤
          if (b_min / 2 ≤ ξ y 0 ∧ ξ y 0 ≤ 2 * b_max) ∧
             (ζ_min / 2 ≤ ζ y 0 ∧ ζ y 0 ≤ 2 * ζ_max) ∧
             (U_lo / 2 ≤ U_chart y ∧ U_chart y ≤ 2 * U_hi) then
            C_aux * (|ζ y e| + (1 + q)⁻¹ ^ 2 *
              ((∑ μ : Fin 4, |pderiv4 e (fun z => ξ z μ) y|) +
               (∑ μ : Fin 4, |pderiv4 e (fun z => ζ z μ) y|) +
               (∑ μ : Fin 4, |pderiv4 e (fun z => e₁ z μ) y|) +
               (∑ μ : Fin 4, |pderiv4 e (fun z => e₂ z μ) y|)))
          else 0 := by
  have hb_max : 0 < b_max := lt_of_lt_of_le hb_min hbb
  have hζ_max : 0 < ζ_max := lt_of_lt_of_le hζ_min hζζ
  have hU_hi : 0 < U_hi := lt_of_lt_of_le hU_lo hUU
  obtain ⟨C_dT, hC_dT_nn, hC_dT⟩ := abs_pderiv4_boostDampedTestArray4_le hU_open hb_min hbb
    hξ_pos hξ_sm he₁_sm he₂_sm hsymm hclose hG hG00_lo hG00_hi hdet
  obtain ⟨C_cζ, hC_cζ_nn, hC_cζ⟩ := exists_bound_deriv_boostWindowCutoff4 ζ_min ζ_max
  obtain ⟨C_cU, hC_cU_nn, hC_cU⟩ := exists_bound_deriv_boostWindowCutoff4 U_lo U_hi
  refine ⟨36 * C_cζ + 40 * C_cU + C_dT + 1, by positivity, fun y hy e a b c d => ?_⟩
  have htop_ne : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  dsimp only
  split_ifs with hwin
  · obtain ⟨hwin_ξ, hwin_ζ, hwin_U⟩ := hwin
    set q := (e₁ y 0 / ξ y 0) ^ 2 + (e₂ y 0 / ξ y 0) ^ 2
    have hq_nn : 0 ≤ q := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hinv_nn : 0 ≤ (1 + q)⁻¹ := inv_nonneg.mpr (by linarith)
    let z_t : ℝ → Vec4 := fun t => y + t • basisVec4 e
    have hzb : z_t 0 = y := by simp [z_t]
    have hA_diff : DifferentiableAt ℝ
        (fun z => auxWindowedBoostTestArray4 b_min b_max ζ_min ζ_max U_lo U_hi
          U_chart ζ ξ e₁ e₂ z a b c d) y :=
      ((contDiffOn_auxWindowedBoostTestArray4 hξ_pos hU_sm hζ_sm hξ_sm he₁_sm he₂_sm a b c d).contDiffAt
        (hU_open.mem_nhds hy)).differentiableAt htop_ne
    have hT_diff : DifferentiableAt ℝ
        (fun z => boostDampedTestArray4 b_min b_max ξ e₁ e₂ z a b c d) y :=
      ((contDiffOn_boostDampedTestArray4 hξ_pos hξ_sm he₁_sm he₂_sm a b c d).contDiffAt
        (hU_open.mem_nhds hy)).differentiableAt htop_ne
    have hζ0_ray : HasDerivAt (fun t => ζ (z_t t) 0) (pderiv4 e (fun z => ζ z 0) y) 0 :=
      hasDerivAt_ray_pderiv4 (((hζ_sm 0).contDiffAt (hU_open.mem_nhds hy)).differentiableAt htop_ne) e
    have hU_ray : HasDerivAt (fun t => U_chart (z_t t)) (pderiv4 e U_chart y) 0 :=
      hasDerivAt_ray_pderiv4 ((hU_sm.contDiffAt (hU_open.mem_nhds hy)).differentiableAt htop_ne) e
    have hT_ray : HasDerivAt
        (fun t => boostDampedTestArray4 b_min b_max ξ e₁ e₂ (z_t t) a b c d)
        (pderiv4 e (fun z => boostDampedTestArray4 b_min b_max ξ e₁ e₂ z a b c d) y) 0 :=
      hasDerivAt_ray_pderiv4 hT_diff e
    let dχζ2 : ℝ := 2 * boostWindowCutoff4 ζ_min ζ_max (ζ y 0) *
      (deriv (boostWindowCutoff4 ζ_min ζ_max) (ζ y 0) * pderiv4 e (fun z => ζ z 0) y)
    have hχζ2_ray : HasDerivAt (fun t => (boostWindowCutoff4 ζ_min ζ_max (ζ (z_t t) 0)) ^ 2) dχζ2 0 := by
      have h1 : HasDerivAt (fun t => boostWindowCutoff4 ζ_min ζ_max (ζ (z_t t) 0))
          (deriv (boostWindowCutoff4 ζ_min ζ_max) (ζ y 0) * pderiv4 e (fun z => ζ z 0) y) 0 := by
        have hc : HasDerivAt (boostWindowCutoff4 ζ_min ζ_max)
            (deriv (boostWindowCutoff4 ζ_min ζ_max) (ζ y 0)) (ζ (z_t 0) 0) := by
          rw [hzb]
          exact ((contDiff_boostWindowCutoff4 ζ_min ζ_max).differentiable htop_ne (ζ y 0)).hasDerivAt
        exact HasDerivAt.comp (0 : ℝ) hc hζ0_ray
      convert h1.pow 2 using 1
      rw [hzb]; dsimp [dχζ2]; ring
    let dχU2 : ℝ := 2 * boostWindowCutoff4 U_lo U_hi (U_chart y) *
      (deriv (boostWindowCutoff4 U_lo U_hi) (U_chart y) * pderiv4 e U_chart y)
    have hχU2_ray : HasDerivAt (fun t => (boostWindowCutoff4 U_lo U_hi (U_chart (z_t t))) ^ 2) dχU2 0 := by
      have h1 : HasDerivAt (fun t => boostWindowCutoff4 U_lo U_hi (U_chart (z_t t)))
          (deriv (boostWindowCutoff4 U_lo U_hi) (U_chart y) * pderiv4 e U_chart y) 0 := by
        have hc : HasDerivAt (boostWindowCutoff4 U_lo U_hi)
            (deriv (boostWindowCutoff4 U_lo U_hi) (U_chart y)) (U_chart (z_t 0)) := by
          rw [hzb]
          exact ((contDiff_boostWindowCutoff4 U_lo U_hi).differentiable htop_ne (U_chart y)).hasDerivAt
        exact HasDerivAt.comp (0 : ℝ) hc hU_ray
      convert h1.pow 2 using 1
      rw [hzb]; dsimp [dχU2]; ring
    have hprod_ray : HasDerivAt
        (fun t => auxWindowedBoostTestArray4 b_min b_max ζ_min ζ_max U_lo U_hi
          U_chart ζ ξ e₁ e₂ (z_t t) a b c d)
        ((dχζ2 * (boostWindowCutoff4 U_lo U_hi (U_chart y)) ^ 2 +
          (boostWindowCutoff4 ζ_min ζ_max (ζ y 0)) ^ 2 * dχU2) *
            boostDampedTestArray4 b_min b_max ξ e₁ e₂ y a b c d +
          ((boostWindowCutoff4 ζ_min ζ_max (ζ y 0)) ^ 2 *
            (boostWindowCutoff4 U_lo U_hi (U_chart y)) ^ 2) *
            pderiv4 e (fun z => boostDampedTestArray4 b_min b_max ξ e₁ e₂ z a b c d) y) 0 := by
      have hm1 := hχζ2_ray.mul hχU2_ray
      have hm2 := hm1.mul hT_ray
      convert hm2 using 1
      · rfl
      · simp only [Pi.mul_apply, hzb]
    have hA_ray_true := hasDerivAt_ray_pderiv4 hA_diff e
    rw [hA_ray_true.unique hprod_ray]
    have hcζ_bd : boostWindowCutoff4 ζ_min ζ_max (ζ y 0) ∈ Set.Icc (0 : ℝ) 1 :=
      boostWindowCutoff4_mem_Icc _ _ _
    have hcU_bd : boostWindowCutoff4 U_lo U_hi (U_chart y) ∈ Set.Icc (0 : ℝ) 1 :=
      boostWindowCutoff4_mem_Icc _ _ _
    have hcζ2_le1 : |(boostWindowCutoff4 ζ_min ζ_max (ζ y 0)) ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [hcζ_bd.1, hcζ_bd.2]
    have hcU2_le1 : |(boostWindowCutoff4 U_lo U_hi (U_chart y)) ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [hcU_bd.1, hcU_bd.2]
    have hT_damped : |boostDampedTestArray4 b_min b_max ξ e₁ e₂ y a b c d| ≤ 18 * (1 + q)⁻¹ ^ 2 := by
      have h := abs_boostDampedTestArray4_damped_le hb_min hbb hsymm hclose hG hG00_lo hG00_hi hdet hy a b c d
      simpa [hwin_ξ] using h
    have hT_le20 : |boostDampedTestArray4 b_min b_max ξ e₁ e₂ y a b c d| ≤ 20 :=
      abs_boostDampedTestArray4_le hb_min hbb hsymm hclose hG hG00_lo hG00_hi hdet hy a b c d
    have hdT_bd : |pderiv4 e (fun z => boostDampedTestArray4 b_min b_max ξ e₁ e₂ z a b c d) y| ≤
        C_dT * (1 + q)⁻¹ ^ 2 *
          ((∑ μ : Fin 4, |pderiv4 e (fun z => ξ z μ) y|) +
           (∑ μ : Fin 4, |pderiv4 e (fun z => e₁ z μ) y|) +
           (∑ μ : Fin 4, |pderiv4 e (fun z => e₂ z μ) y|)) := by
      have h := hC_dT y hy e a b c d
      simpa [hwin_ξ] using h
    have hdζ0_le : |pderiv4 e (fun z => ζ z 0) y| ≤ ∑ μ : Fin 4, |pderiv4 e (fun z => ζ z μ) y| :=
      Finset.single_le_sum (f := fun μ : Fin 4 => |pderiv4 e (fun z => ζ z μ) y|) (fun μ _ => abs_nonneg _) (Finset.mem_univ (0 : Fin 4))
    have hdχζ2_bd : |dχζ2| ≤ 2 * C_cζ * (∑ μ : Fin 4, |pderiv4 e (fun z => ζ z μ) y|) := by
      dsimp [dχζ2]
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_nonneg hcζ_bd.1]
      calc 2 * boostWindowCutoff4 ζ_min ζ_max (ζ y 0) *
            (|deriv (boostWindowCutoff4 ζ_min ζ_max) (ζ y 0)| * |pderiv4 e (fun z => ζ z 0) y|)
          ≤ 2 * 1 * (C_cζ * (∑ μ : Fin 4, |pderiv4 e (fun z => ζ z μ) y|)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hcζ_bd.2 zero_le_two)
              (mul_le_mul (hC_cζ _) hdζ0_le (abs_nonneg _) hC_cζ_nn)
              (by positivity) (by positivity)
        _ = 2 * C_cζ * (∑ μ : Fin 4, |pderiv4 e (fun z => ζ z μ) y|) := by ring
    have hdχU2_bd : |dχU2| ≤ 2 * C_cU * |ζ y e| := by
      dsimp [dχU2]
      rw [hU_pderiv y hy e, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_nonneg hcU_bd.1]
      calc 2 * boostWindowCutoff4 U_lo U_hi (U_chart y) *
            (|deriv (boostWindowCutoff4 U_lo U_hi) (U_chart y)| * |ζ y e|)
          ≤ 2 * 1 * (C_cU * |ζ y e|) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hcU_bd.2 zero_le_two)
              (mul_le_mul_of_nonneg_right (hC_cU _) (abs_nonneg _))
              (by positivity) (by positivity)
        _ = 2 * C_cU * |ζ y e| := by ring
    set S_ξ := ∑ μ : Fin 4, |pderiv4 e (fun z => ξ z μ) y|
    set S_ζ := ∑ μ : Fin 4, |pderiv4 e (fun z => ζ z μ) y|
    set S_e₁ := ∑ μ : Fin 4, |pderiv4 e (fun z => e₁ z μ) y|
    set S_e₂ := ∑ μ : Fin 4, |pderiv4 e (fun z => e₂ z μ) y|
    have hS_ξ_nn : 0 ≤ S_ξ := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hS_ζ_nn : 0 ≤ S_ζ := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hS_e₁_nn : 0 ≤ S_e₁ := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hS_e₂_nn : 0 ≤ S_e₂ := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hp1 : |dχζ2 * (boostWindowCutoff4 U_lo U_hi (U_chart y)) ^ 2 *
        boostDampedTestArray4 b_min b_max ξ e₁ e₂ y a b c d| ≤
        36 * C_cζ * (1 + q)⁻¹ ^ 2 * S_ζ := by
      rw [abs_mul, abs_mul]
      calc |dχζ2| * |(boostWindowCutoff4 U_lo U_hi (U_chart y)) ^ 2| *
            |boostDampedTestArray4 b_min b_max ξ e₁ e₂ y a b c d|
          ≤ (2 * C_cζ * S_ζ * 1) * (18 * (1 + q)⁻¹ ^ 2) := mul_le_mul
              (mul_le_mul hdχζ2_bd hcU2_le1 (abs_nonneg _) (by positivity))
              hT_damped (abs_nonneg _) (by positivity)
        _ = 36 * C_cζ * (1 + q)⁻¹ ^ 2 * S_ζ := by ring
    have hp2 : |(boostWindowCutoff4 ζ_min ζ_max (ζ y 0)) ^ 2 * dχU2 *
        boostDampedTestArray4 b_min b_max ξ e₁ e₂ y a b c d| ≤
        40 * C_cU * |ζ y e| := by
      rw [abs_mul, abs_mul]
      calc |(boostWindowCutoff4 ζ_min ζ_max (ζ y 0)) ^ 2| * |dχU2| *
            |boostDampedTestArray4 b_min b_max ξ e₁ e₂ y a b c d|
          ≤ (1 * (2 * C_cU * |ζ y e|)) * 20 := mul_le_mul
              (mul_le_mul hcζ2_le1 hdχU2_bd (abs_nonneg _) zero_le_one)
              hT_le20 (abs_nonneg _) (by positivity)
        _ = 40 * C_cU * |ζ y e| := by ring
    have hp3 : |((boostWindowCutoff4 ζ_min ζ_max (ζ y 0)) ^ 2 *
        (boostWindowCutoff4 U_lo U_hi (U_chart y)) ^ 2) *
        pderiv4 e (fun z => boostDampedTestArray4 b_min b_max ξ e₁ e₂ z a b c d) y| ≤
        C_dT * (1 + q)⁻¹ ^ 2 * (S_ξ + S_e₁ + S_e₂) := by
      rw [abs_mul, abs_mul]
      calc |(boostWindowCutoff4 ζ_min ζ_max (ζ y 0)) ^ 2| *
            |(boostWindowCutoff4 U_lo U_hi (U_chart y)) ^ 2| *
            |pderiv4 e (fun z => boostDampedTestArray4 b_min b_max ξ e₁ e₂ z a b c d) y|
          ≤ (1 * 1) * (C_dT * (1 + q)⁻¹ ^ 2 * (S_ξ + S_e₁ + S_e₂)) := mul_le_mul
              (mul_le_mul hcζ2_le1 hcU2_le1 (abs_nonneg _) zero_le_one)
              hdT_bd (abs_nonneg _) (by positivity)
        _ = C_dT * (1 + q)⁻¹ ^ 2 * (S_ξ + S_e₁ + S_e₂) := by ring
    have htri : |((dχζ2 * (boostWindowCutoff4 U_lo U_hi (U_chart y)) ^ 2 +
        (boostWindowCutoff4 ζ_min ζ_max (ζ y 0)) ^ 2 * dχU2) *
          boostDampedTestArray4 b_min b_max ξ e₁ e₂ y a b c d +
        ((boostWindowCutoff4 ζ_min ζ_max (ζ y 0)) ^ 2 *
          (boostWindowCutoff4 U_lo U_hi (U_chart y)) ^ 2) *
          pderiv4 e (fun z => boostDampedTestArray4 b_min b_max ξ e₁ e₂ z a b c d) y)| ≤
        |dχζ2 * (boostWindowCutoff4 U_lo U_hi (U_chart y)) ^ 2 *
          boostDampedTestArray4 b_min b_max ξ e₁ e₂ y a b c d| +
        |(boostWindowCutoff4 ζ_min ζ_max (ζ y 0)) ^ 2 * dχU2 *
          boostDampedTestArray4 b_min b_max ξ e₁ e₂ y a b c d| +
        |((boostWindowCutoff4 ζ_min ζ_max (ζ y 0)) ^ 2 *
          (boostWindowCutoff4 U_lo U_hi (U_chart y)) ^ 2) *
          pderiv4 e (fun z => boostDampedTestArray4 b_min b_max ξ e₁ e₂ z a b c d) y| := by
      rw [add_mul]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have hinv2_nn : 0 ≤ (1 + q)⁻¹ ^ 2 := sq_nonneg _
    have hze_nn : 0 ≤ |ζ y e| := abs_nonneg _
    nlinarith [htri, hp1, hp2, hp3,
      mul_nonneg hC_cζ_nn hze_nn, mul_nonneg hC_dT_nn hze_nn,
      mul_nonneg (mul_nonneg hC_cζ_nn hinv2_nn) (add_nonneg (add_nonneg hS_ξ_nn hS_e₁_nn) hS_e₂_nn),
      mul_nonneg (mul_nonneg hC_cU_nn hinv2_nn) (add_nonneg (add_nonneg hS_ξ_nn hS_ζ_nn) (add_nonneg hS_e₁_nn hS_e₂_nn)),
      mul_nonneg (mul_nonneg hC_dT_nn hinv2_nn) hS_ζ_nn,
      mul_nonneg hinv2_nn (add_nonneg (add_nonneg hS_ξ_nn hS_ζ_nn) (add_nonneg hS_e₁_nn hS_e₂_nn))]
  · -- Outside the triple window: one of ξ 0, ζ 0, U_chart lies strictly outside [lo / 2, 2 * hi],
    -- so auxWindowedBoostTestArray4 vanishes on an open neighborhood of y!
    have hzero_nhd :
        (fun z => auxWindowedBoostTestArray4 b_min b_max ζ_min ζ_max U_lo U_hi
          U_chart ζ ξ e₁ e₂ z a b c d) =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
      by_cases hw1 : b_min / 2 ≤ ξ y 0 ∧ ξ y 0 ≤ 2 * b_max
      · by_cases hw2 : ζ_min / 2 ≤ ζ y 0 ∧ ζ y 0 ≤ 2 * ζ_max
        · have hw3 : ¬ (U_lo / 2 ≤ U_chart y ∧ U_chart y ≤ 2 * U_hi) := fun h3 => hwin ⟨hw1, hw2, h3⟩
          have hU_cont : ContinuousAt U_chart y :=
            (hU_sm.contDiffAt (hU_open.mem_nhds hy)).continuousAt
          by_cases hU1 : U_lo / 2 ≤ U_chart y
          · have hU2 : 2 * U_hi < U_chart y := lt_of_not_ge fun h => hw3 ⟨hU1, h⟩
            filter_upwards [hU_cont.eventually (lt_mem_nhds hU2)] with z hz
            unfold auxWindowedBoostTestArray4
            rw [boostWindowCutoff4_eq_zero_of_ge hU_hi hz.le]; ring
          · push Not at hU1
            filter_upwards [hU_cont.eventually (gt_mem_nhds hU1)] with z hz
            unfold auxWindowedBoostTestArray4
            rw [boostWindowCutoff4_eq_zero_of_le hU_lo hz.le]; ring
        · have hζ_cont : ContinuousAt (fun z => ζ z 0) y :=
            ((hζ_sm 0).contDiffAt (hU_open.mem_nhds hy)).continuousAt
          by_cases hζ1 : ζ_min / 2 ≤ ζ y 0
          · have hζ2 : 2 * ζ_max < ζ y 0 := lt_of_not_ge fun h => hw2 ⟨hζ1, h⟩
            filter_upwards [hζ_cont.eventually (lt_mem_nhds hζ2)] with z hz
            unfold auxWindowedBoostTestArray4
            rw [boostWindowCutoff4_eq_zero_of_ge hζ_max hz.le]; ring
          · push Not at hζ1
            filter_upwards [hζ_cont.eventually (gt_mem_nhds hζ1)] with z hz
            unfold auxWindowedBoostTestArray4
            rw [boostWindowCutoff4_eq_zero_of_le hζ_min hz.le]; ring
      · have hξ_cont : ContinuousAt (fun z => ξ z 0) y :=
          ((hξ_sm 0).contDiffAt (hU_open.mem_nhds hy)).continuousAt
        by_cases hξ1 : b_min / 2 ≤ ξ y 0
        · have hξ2 : 2 * b_max < ξ y 0 := lt_of_not_ge fun h => hw1 ⟨hξ1, h⟩
          filter_upwards [hξ_cont.eventually (lt_mem_nhds hξ2)] with z hz
          unfold auxWindowedBoostTestArray4 boostDampedTestArray4
          rw [boostWindowCutoff4_eq_zero_of_ge hb_max hz.le]; ring
        · push Not at hξ1
          filter_upwards [hξ_cont.eventually (gt_mem_nhds hξ1)] with z hz
          unfold auxWindowedBoostTestArray4 boostDampedTestArray4
          rw [boostWindowCutoff4_eq_zero_of_le hb_min hz.le]; ring
    have hp0 : pderiv4 e (fun z => auxWindowedBoostTestArray4 b_min b_max ζ_min ζ_max U_lo U_hi
        U_chart ζ ξ e₁ e₂ z a b c d) y = 0 := by
      unfold pderiv4
      rw [hzero_nhd.fderiv_eq]
      simp
    simp [hp0]

/-- Smooth nonnegative radial spatial cutoff `χ_sp : Vec3 → ℝ` equal to `1` on
`closedBall 0 (r / 2)`, valued in `[0, 1]`, and compactly supported inside `ball 0 r`. -/
lemma exists_radial_spatial_cutoff4 {r : ℝ} (hr : 0 < r) :
    ∃ χ_sp : Vec3 → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) χ_sp ∧
      HasCompactSupport χ_sp ∧
      tsupport χ_sp ⊆ Metric.ball (0 : Vec3) r ∧
      (∀ y' : Vec3, χ_sp y' ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ y' ∈ Metric.closedBall (0 : Vec3) (r / 2), χ_sp y' = 1) := by
  let S_sq : Vec3 → ℝ := fun y' => ∑ i : Fin 3, (y' i) ^ 2
  have hS_eq : ∀ y' : Vec3, S_sq y' = ‖y'‖ ^ 2 := by
    intro y'
    rw [EuclideanSpace.norm_sq_eq]
    simp [S_sq, Real.norm_eq_abs, sq_abs]
  let Δ : ℝ := (3 * r / 4) ^ 2 - (r / 2) ^ 2
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; nlinarith
  let χ_sp : Vec3 → ℝ := fun y' =>
    1 - Real.smoothTransition ((S_sq y' - (r / 2) ^ 2) / Δ)
  have hS_sm : ContDiff ℝ (⊤ : ℕ∞) S_sq :=
    ContDiff.sum fun i _ => by
      have hi : ContDiff ℝ (⊤ : ℕ∞) (fun y' : Vec3 => y' i) :=
        (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).contDiff
      exact hi.pow 2
  have hχ_sm : ContDiff ℝ (⊤ : ℕ∞) χ_sp :=
    contDiff_const.sub
      (Real.smoothTransition.contDiff.comp ((hS_sm.sub contDiff_const).div_const Δ))
  have hχ_Icc : ∀ y' : Vec3, χ_sp y' ∈ Set.Icc (0 : ℝ) 1 := by
    intro y'
    dsimp [χ_sp]
    have h0 := Real.smoothTransition.nonneg ((S_sq y' - (r / 2) ^ 2) / Δ)
    have h1 := Real.smoothTransition.le_one ((S_sq y' - (r / 2) ^ 2) / Δ)
    exact ⟨by linarith, by linarith⟩
  have hχ_one : ∀ y' ∈ Metric.closedBall (0 : Vec3) (r / 2), χ_sp y' = 1 := by
    intro y' hy'
    rw [Metric.mem_closedBall, dist_zero_right] at hy'
    dsimp [χ_sp]
    have hle : (S_sq y' - (r / 2) ^ 2) / Δ ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ hΔ_pos.le
      rw [hS_eq]
      nlinarith [norm_nonneg y', hy']
    rw [Real.smoothTransition.zero_of_nonpos hle]
    ring
  have hsupp_sub : Function.support χ_sp ⊆ Metric.closedBall (0 : Vec3) (3 * r / 4) := by
    intro y' hy'
    rw [Function.mem_support] at hy'
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    push Not at hgt
    have hge1 : 1 ≤ (S_sq y' - (r / 2) ^ 2) / Δ := by
      rw [one_le_div hΔ_pos, hS_eq]
      dsimp [Δ]
      nlinarith [hgt, hr]
    have hz : χ_sp y' = 0 := by
      dsimp [χ_sp]
      rw [Real.smoothTransition.one_of_one_le hge1]
      ring
    exact hy' hz
  have hts_closed : tsupport χ_sp ⊆ Metric.closedBall (0 : Vec3) (3 * r / 4) :=
    closure_minimal hsupp_sub Metric.isClosed_closedBall
  have hts_ball : tsupport χ_sp ⊆ Metric.ball (0 : Vec3) r := by
    intro y' hy'
    have hc := hts_closed hy'
    rw [Metric.mem_closedBall, dist_zero_right] at hc
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hcomp : HasCompactSupport χ_sp :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Vec3) (3 * r / 4)) hsupp_sub
  exact ⟨χ_sp, hχ_sm, hcomp, hts_ball, hχ_Icc, hχ_one⟩

/-- Elementary 1D logarithmic derivative bound on `[s, τ₀]`: if `φ > 0` has continuous derivative
`φ'` on `[s, τ₀]` (`s ≤ τ₀`) with `∫_{t ∈ (s, τ₀]} |φ'(t)| / φ(t) dt ≤ M`, then
`φ(τ₀) e^{-M} ≤ φ(s) ≤ φ(τ₀) e^M`. -/
lemma log_ratio_bounds_of_deriv_on_Icc4
    {s τ₀ M_bd : ℝ} (hs_le : s ≤ τ₀)
    {φ φ' : ℝ → ℝ}
    (hφ_pos : ∀ t ∈ Set.Icc s τ₀, 0 < φ t)
    (hφ_deriv : ∀ t ∈ Set.Icc s τ₀, HasDerivAt φ (φ' t) t)
    (hφ'_cont : ContinuousOn φ' (Set.Icc s τ₀))
    (hlog_int : (∫ t in Set.Ioc s τ₀, |φ' t| / φ t) ≤ M_bd) :
    φ τ₀ * Real.exp (-M_bd) ≤ φ s ∧ φ s ≤ φ τ₀ * Real.exp M_bd := by
  have hφ_cont : ContinuousOn φ (Set.Icc s τ₀) :=
    fun t ht => (hφ_deriv t ht).continuousAt.continuousWithinAt
  let L : ℝ → ℝ := fun t => Real.log (φ t)
  let L' : ℝ → ℝ := fun t => φ' t / φ t
  have hL_deriv : ∀ t ∈ Set.uIcc s τ₀, HasDerivAt L (L' t) t := by
    rw [Set.uIcc_of_le hs_le]
    intro t ht
    exact (hφ_deriv t ht).log (hφ_pos t ht).ne'
  have hL'_cont : ContinuousOn L' (Set.uIcc s τ₀) := by
    rw [Set.uIcc_of_le hs_le]
    exact hφ'_cont.div hφ_cont fun t ht => (hφ_pos t ht).ne'
  have hftc : (∫ t in s..τ₀, L' t) = L τ₀ - L s :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hL_deriv hL'_cont.intervalIntegrable
  rw [intervalIntegral.integral_of_le hs_le] at hftc
  have habs_L' : ∀ t ∈ Set.Ioc s τ₀, ‖L' t‖ = |φ' t| / φ t := by
    intro t ht
    have ht_Icc : t ∈ Set.Icc s τ₀ := ⟨ht.1.le, ht.2⟩
    rw [Real.norm_eq_abs]
    dsimp only [L']
    rw [abs_div, abs_of_pos (hφ_pos t ht_Icc)]
  have hdiff_le : |L τ₀ - L s| ≤ M_bd := by
    rw [← hftc, ← Real.norm_eq_abs]
    calc ‖∫ t in Set.Ioc s τ₀, L' t‖
        ≤ ∫ t in Set.Ioc s τ₀, ‖L' t‖ := norm_integral_le_integral_norm _
      _ = ∫ t in Set.Ioc s τ₀, |φ' t| / φ t :=
          setIntegral_congr_fun measurableSet_Ioc habs_L'
      _ ≤ M_bd := hlog_int
  have hbounds := abs_le.mp hdiff_le
  have hs_pos : 0 < φ s := hφ_pos s ⟨le_rfl, hs_le⟩
  have hτ_pos : 0 < φ τ₀ := hφ_pos τ₀ ⟨hs_le, le_rfl⟩
  dsimp [L] at hbounds
  refine ⟨?_, ?_⟩
  · have hexp : Real.exp (Real.log (φ τ₀) - M_bd) ≤ Real.exp (Real.log (φ s)) :=
      Real.exp_le_exp.mpr (by linarith [hbounds.2])
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hτ_pos, Real.exp_log hs_pos] at hexp
    exact hexp
  · have hexp : Real.exp (Real.log (φ s)) ≤ Real.exp (Real.log (φ τ₀) + M_bd) :=
      Real.exp_le_exp.mpr (by linarith [hbounds.1])
    rw [Real.exp_add, Real.exp_log hτ_pos, Real.exp_log hs_pos] at hexp
    exact hexp

/-- Local chart-curve smoothness and velocity formula on an open parameter interval `(a, b)`, plus
linearity of `AtlasChart.field` under negation. -/
lemma chartCurve_velocity_on_Ioo4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    (cp : OpenPartialHomeomorph M Vec4) (hcp : cp ∈ IsManifold.maximalAtlas I₄ ∞ M)
    {a b : ℝ} {α : ℝ → Vec4} (hα : ContDiff ℝ (⊤ : ℕ∞) α)
    (hα_mem : ∀ s ∈ Set.Ioo a b, α s ∈ cp.target) :
    (∀ s ∈ Set.Ioo a b, ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ (fun t => cp.symm (α t)) s) ∧
      (∀ s ∈ Set.Ioo a b,
        curveVelocity4 (fun t => cp.symm (α t)) s =
          AtlasChart.field cp (deriv α s) (cp.symm (α s))) ∧
      (∀ (p : M), p ∈ cp.source → ∀ v : Vec4,
        AtlasChart.field cp (-v) p = -AtlasChart.field cp v p) := by
  let σ : ℝ → M := fun t => cp.symm (α t)
  have hsm : ∀ s ∈ Set.Ioo a b, ContMDiffAt 𝓘(ℝ, ℝ) I₄ ∞ σ s := fun s hs =>
    (contMDiffAt_symm_of_mem_maximalAtlas hcp (hα_mem s hs)).comp s hα.contMDiff.contMDiffAt
  refine ⟨hsm, fun s hs => ?_, fun p hp v => ?_⟩
  · have hσ_src : σ s ∈ cp.source := cp.map_target (hα_mem s hs)
    obtain ⟨Jc, hJc⟩ := AtlasConnection.mvfderiv_chart_isInvertible cp hcp hσ_src
    apply Jc.injective
    change Jc.toContinuousLinearMap (curveVelocity4 σ s) =
      Jc.toContinuousLinearMap (AtlasChart.field cp (deriv α s) (σ s))
    rw [hJc]
    unfold mvfderiv
    simp only [ContinuousLinearMap.comp_apply]
    congr 1
    rw [AtlasChart.push_field cp hcp (deriv α s) hσ_src]
    have hcp_md : MDifferentiableAt I₄ I₄ cp (σ s) :=
      (contMDiffAt_of_mem_maximalAtlas hcp hσ_src).mdifferentiableAt (by simp)
    have hσ_md : MDifferentiableAt 𝓘(ℝ, ℝ) I₄ σ s :=
      (hsm s hs).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp s hcp_md hσ_md
    have h1 : mfderiv I₄ I₄ cp (σ s) (curveVelocity4 σ s) =
        mfderiv 𝓘(ℝ, ℝ) I₄ (cp ∘ σ) s (1 : ℝ) := by
      dsimp [curveVelocity4]
      rw [hcomp]
      rfl
    have hev : cp ∘ σ =ᶠ[𝓝 s] α := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
      exact cp.right_inv (hα_mem t ht)
    rw [h1, hev.mfderiv_eq, mfderiv_eq_fderiv]
    exact (hα.differentiable (by simp) s).hasFDerivAt.hasDerivAt.deriv.symm
  · obtain ⟨Jc, hJc⟩ := AtlasConnection.mvfderiv_chart_isInvertible cp hcp hp
    apply Jc.injective
    change Jc.toContinuousLinearMap (AtlasChart.field cp (-v) p) =
      Jc.toContinuousLinearMap (-AtlasChart.field cp v p)
    rw [map_neg, hJc]
    have h1 := congrArg (NormedSpace.fromTangentSpace (cp p)).toContinuousLinearMap
      (AtlasChart.push_field cp hcp (-v) hp)
    have h2 := congrArg (NormedSpace.fromTangentSpace (cp p)).toContinuousLinearMap
      (AtlasChart.push_field cp hcp v hp)
    dsimp only [mvfderiv, ContinuousLinearMap.comp_apply]
    rw [h1, h2]
    exact (NormedSpace.fromTangentSpace (cp p)).toContinuousLinearMap.map_neg _

/-- If two `4 × 4` symmetric tensor fields agree on an open set `U`, then their coordinate
Christoffel symbols agree at every `y ∈ U`. -/
lemma christoffel4_eq_of_eqOn_open {g₁ g₂ : Sym2Field4} {U : Set Vec4}
    (hU : IsOpen U) (heq : ∀ z ∈ U, g₁ z = g₂ z) {y : Vec4} (hy : y ∈ U)
    (σ μ ν : Fin 4) : christoffel4 g₁ y σ μ ν = christoffel4 g₂ y σ μ ν := by
  have hev : ∀ a b : Fin 4, (fun z => g₁ z a b) =ᶠ[𝓝 y] (fun z => g₂ z a b) := by
    intro a b
    filter_upwards [hU.mem_nhds hy] with z hz
    rw [heq z hz]
  unfold christoffel4
  rw [heq y hy]
  congr 1
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [pderiv4_eq_of_eventuallyEq (hev ν ρ) μ,
      pderiv4_eq_of_eventuallyEq (hev μ ρ) ν,
      pderiv4_eq_of_eventuallyEq (hev μ ν) ρ]

/-- If two `4 × 4` symmetric tensor fields agree on an open set `U`, then their lowered coordinate
Riemann curvature tensors agree at every `y ∈ U`. -/
lemma loweredRiemann4_eq_of_eqOn_open {g₁ g₂ : Sym2Field4} {U : Set Vec4}
    (hU : IsOpen U) (heq : ∀ z ∈ U, g₁ z = g₂ z) {y : Vec4} (hy : y ∈ U)
    (a b c d : Fin 4) : loweredRiemann4 g₁ y a b c d = loweredRiemann4 g₂ y a b c d := by
  have hev_chr : ∀ l u v : Fin 4,
      (fun z => christoffel4 g₁ z l u v) =ᶠ[𝓝 y] (fun z => christoffel4 g₂ z l u v) := by
    intro l u v
    filter_upwards [hU.mem_nhds hy] with z hz
    exact christoffel4_eq_of_eqOn_open hU heq hz l u v
  unfold loweredRiemann4
  refine Finset.sum_congr rfl fun lam _ => ?_
  rw [heq y hy]
  congr 1
  unfold riemann4
  rw [pderiv4_eq_of_eventuallyEq (hev_chr lam b c) a,
      pderiv4_eq_of_eventuallyEq (hev_chr lam a c) b]
  congr 1
  refine Finset.sum_congr rfl fun rho _ => ?_
  rw [christoffel4_eq_of_eqOn_open hU heq hy lam a rho,
      christoffel4_eq_of_eqOn_open hU heq hy rho b c,
      christoffel4_eq_of_eqOn_open hU heq hy lam b rho,
      christoffel4_eq_of_eqOn_open hU heq hy rho a c]

set_option maxHeartbeats 1200000 in
/-- **Positive-Measure Vertical Tube Theorem (`exists_positive_measure_vertical_tube4`):**
In the first-exit `2`-Lipschitz boundary graph chart `(c, f, r, τ₀)` of any proper
`C⁰ ∩ W^{1,p}_{loc}` extension (`1 ≤ p`), Tonelli's theorem on the `L¹` Christoffel symbols
combined with the intrinsic `(U_aff, V_opt)` null ray ODEs and future-horizon completeness yields a
measurable base set `E_good ⊆ closedBall 0 (r / 2)` of strictly positive `3`-dimensional Lebesgue
measure along whose vertical rays `s ↦ y(s, y') = (f(y') - s, y')` (`s ∈ (0, τ₀]`):
1. `0 < b_min ≤ ξ̃₀(y) ≤ b_max`,
2. `0 < ζ_min ≤ ζ̃₀(y) ≤ ζ_max`,
3. `0 < U_lo ≤ U_aff(cp⁻¹(y)) ≤ U_hi`,
4. `q(y) ≤ Q_max`, and
5. `V_opt(cp⁻¹(y(τ, y'))) ≥ -b_max * τ` while `V_opt(cp⁻¹(y(τ₀, y'))) ≤ -b_min * τ₀`
hold uniformly for all `y' ∈ E_good` and `s ∈ (0, τ₀]`, `τ ∈ (0, τ₀)`. -/
theorem exists_positive_measure_vertical_tube4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g} {q_conn : ℝ}
    (S_tid : IntrinsicDoubleNullTidalStructure4 g T q_conn)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext} {p : ℝ}
    (h_w1p : IsProperC0W1pLocExtension4 g p g_ext ι)
    {p_ext : M_ext} (fc : FirstExitGraphChart4 g T g_ext ι p_ext) :
    let cp := pullbackChart4 h_w1p.toC0 fc.c fc.hc_atlas fc.x_def
    ∃ (E_good : Set Vec3) (b_min b_max ζ_min ζ_max U_lo U_hi Q_max : ℝ),
      MeasurableSet E_good ∧
      E_good ⊆ Metric.closedBall (0 : Vec3) (fc.r / 2) ∧
      0 < volume E_good ∧ volume E_good < ⊤ ∧
      0 < b_min ∧ b_min ≤ b_max ∧
      0 < ζ_min ∧ ζ_min ≤ ζ_max ∧
      0 < U_lo ∧ U_lo ≤ U_hi ∧
      0 ≤ Q_max ∧
      b_min * fc.τ₀ < S_tid.V_max ∧
      (∀ y' ∈ E_good, ∀ s ∈ Set.Ioc (0 : ℝ) fc.τ₀,
        let y := joinTimeSpatial4 (fc.f y' - s) y'
        let x := cp.symm y
        let ξ₀ := mvfderiv I₄ S_tid.V_opt x (AtlasChart.field cp (basisVec4 0) x)
        let ζ₀ := mvfderiv I₄ S_tid.U_aff x (AtlasChart.field cp (basisVec4 0) x)
        let e₁₀ := S_tid.e₁ x (AtlasChart.field cp (basisVec4 0) x)
        let e₂₀ := S_tid.e₂ x (AtlasChart.field cp (basisVec4 0) x)
        b_min ≤ ξ₀ ∧ ξ₀ ≤ b_max ∧
        ζ_min ≤ ζ₀ ∧ ζ₀ ≤ ζ_max ∧
        U_lo ≤ S_tid.U_aff x ∧ S_tid.U_aff x ≤ U_hi ∧
        (e₁₀ / ξ₀) ^ 2 + (e₂₀ / ξ₀) ^ 2 ≤ Q_max) ∧
      (∀ y' ∈ E_good,
        S_tid.V_opt (cp.symm (joinTimeSpatial4 (fc.f y' - fc.τ₀) y')) ≤ -b_min * fc.τ₀ ∧
        ∀ τ ∈ Set.Ioo (0 : ℝ) fc.τ₀,
          -b_max * τ ≤ S_tid.V_opt (cp.symm (joinTimeSpatial4 (fc.f y' - τ) y'))) := by
  let c := fc.c
  let f := fc.f
  let r := fc.r
  let τ₀ := fc.τ₀
  let cp := pullbackChart4 h_w1p.toC0 c fc.hc_atlas fc.x_def
  have hcp : cp ∈ IsManifold.maximalAtlas I₄ ∞ M :=
    pullbackChart4_mem_maximalAtlas h_w1p.toC0 c fc.hc_atlas fc.x_def
  obtain ⟨D_lc, hg_lc, ht_lc⟩ := AtlasConnection.existsCompatibleTorsionFree g.toPseudoRiemannianMetric
  let U_col := underGraphCollar4 f r (2 * τ₀)
  let K_col := closedUnderGraphCollar4 f r (2 * τ₀)
  have hU_open : IsOpen U_col := isOpen_underGraphCollar4 fc.hf_lip.continuous r (2 * τ₀)
  have hUK : U_col ⊆ K_col := underGraphCollar4_subset_closed f r (2 * τ₀)
  have hK_comp : IsCompact K_col := isCompact_closedUnderGraphCollar4 fc.hf_lip.continuous r (2 * τ₀)
  have hU_ball : U_col ⊆ Metric.ball (0 : Vec4) fc.R₀ := hUK.trans fc.hK_ball
  have hU_cp : U_col ⊆ cp.target := fun y hy =>
    ⟨fc.hball_target (hU_ball hy), fc.hU_range hy⟩
  let g_chart : Sym2Field4 := cMetricInChart4 g_ext c
  have hg_eq_cp : ∀ y ∈ U_col, g_chart y = metricInChart4 g.toPseudoRiemannianMetric cp y :=
    fun y hy => cMetricInChart4_eq_metricInChart4_pullback h_w1p.toC0 c fc.hc_atlas fc.x_def (hU_cp hy)
  have hg_smooth : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => g_chart y μ ν) U_col :=
    fun μ ν => cMetricInChart4_contDiffOn_range h_w1p.toC0 c fc.hc_atlas fc.x_def hU_open hU_cp μ ν
  obtain ⟨hV_sc, hdV_pderiv, hdV_sm_cp⟩ := contDiffOn_chartScalar_and_mvfderiv4 S_tid.hV_smooth cp hcp
  obtain ⟨hU_sc, hdU_pderiv, hdU_sm_cp⟩ := contDiffOn_chartScalar_and_mvfderiv4 S_tid.hU_smooth cp hcp
  let V_ch : Vec4 → ℝ := fun y => S_tid.V_opt (cp.symm y)
  let U_ch : Vec4 → ℝ := fun y => S_tid.U_aff (cp.symm y)
  let w_ch : Vec4 → Fin 4 → ℝ := fun y μ =>
    S_tid.w₀ (cp.symm y) (AtlasChart.field cp (basisVec4 μ) (cp.symm y))
  let ξ_ch : Vec4 → Fin 4 → ℝ := fun y μ =>
    mvfderiv I₄ S_tid.V_opt (cp.symm y) (AtlasChart.field cp (basisVec4 μ) (cp.symm y))
  let ζ_ch : Vec4 → Fin 4 → ℝ := fun y μ =>
    mvfderiv I₄ S_tid.U_aff (cp.symm y) (AtlasChart.field cp (basisVec4 μ) (cp.symm y))
  let e₁_ch : Vec4 → Fin 4 → ℝ := fun y μ =>
    S_tid.e₁ (cp.symm y) (AtlasChart.field cp (basisVec4 μ) (cp.symm y))
  let e₂_ch : Vec4 → Fin 4 → ℝ := fun y μ =>
    S_tid.e₂ (cp.symm y) (AtlasChart.field cp (basisVec4 μ) (cp.symm y))
  have hG_decomp : ∀ y ∈ U_col, ∀ i j : Fin 4,
      g_chart y i j =
        w_ch y i * ξ_ch y j + ξ_ch y i * w_ch y j + e₁_ch y i * e₁_ch y j + e₂_ch y i * e₂_ch y j := by
    intro y hy i j
    rw [hg_eq_cp y hy]
    unfold metricInChart4
    exact S_tid.hmetric_decomp (cp.symm y) _ _
  have hG_inv_close : ∀ y ∈ U_col, ∀ i j : Fin 4, |(g_chart y)⁻¹ i j - minkowskiInvMat4 i j| ≤ 1 / 500 :=
    fun y hy => fc.hMinv_near y (hU_ball hy)
  have hG_det : ∀ y ∈ U_col, (g_chart y).det ≠ 0 :=
    fun y hy => fc.hM_det y (hU_ball hy)
  have hG00_bounds : ∀ y ∈ U_col, (-2 : ℝ) ≤ g_chart y 0 0 ∧ g_chart y 0 0 < 0 := by
    intro y hy
    have h0 := abs_le.mp (fc.hM_near y (hU_ball hy) 0 0)
    have hm : minkowskiInvMat4 0 0 = -1 := by simp [minkowskiInvMat4]
    exact ⟨by linarith, by linarith⟩
  have hfuture_e0 : ∀ y ∈ U_col,
      g.form (cp.symm y) (AtlasChart.field cp (basisVec4 0) (cp.symm y))
        (AtlasChart.field cp (basisVec4 0) (cp.symm y)) < 0 ∧
      g.form (cp.symm y) (T.vec (cp.symm y))
        (AtlasChart.field cp (basisVec4 0) (cp.symm y)) < 0 := by
    intro y hy
    have hy_cp : y ∈ cp.target := hU_cp hy
    have hx_src : cp.symm y ∈ cp.source := cp.map_target hy_cp
    have hιx : ι (cp.symm y) = c.symm y := pullbackChart4_symm_ι h_w1p.toC0 c fc.hc_atlas fc.x_def hy_cp
    have hc_ιx : c (ι (cp.symm y)) = y := by rw [hιx, c.right_inv hy_cp.1]
    have hι_src : ι (cp.symm y) ∈ c.source := by rw [hιx]; exact c.map_target hy_cp.1
    refine ⟨?_, ?_⟩
    · have heq : g.form (cp.symm y) (AtlasChart.field cp (basisVec4 0) (cp.symm y))
          (AtlasChart.field cp (basisVec4 0) (cp.symm y)) = g_chart y 0 0 := by
        rw [hg_eq_cp y hy]; rfl
      rw [heq]; exact (hG00_bounds y hy).2
    · have hpush := mfderiv_ι_field_pullbackChart4 h_w1p.toC0 c fc.hc_atlas fc.x_def hx_src (basisVec4 0)
      rw [← h_w1p.toC0.isometry (cp.symm y), hpush]
      exact fc.hT_collar (cp.symm y) hι_src (by rwa [hc_ιx])
  have hξ0_pos : ∀ y ∈ U_col, 0 < ξ_ch y 0 := fun y hy =>
    S_tid.hdV_pos_on_future (cp.symm y) _ (hfuture_e0 y hy).1 (hfuture_e0 y hy).2
  have hpair_all : ∀ y ∈ U_col,
      covectorPair4 (g_chart y)⁻¹ (w_ch y) (w_ch y) = 0 ∧
      covectorPair4 (g_chart y)⁻¹ (ξ_ch y) (ξ_ch y) = 0 ∧
      covectorPair4 (g_chart y)⁻¹ (ζ_ch y) (ζ_ch y) = 0 ∧
      0 < ζ_ch y 0 ∧
      (e₁_ch y 0 / ξ_ch y 0) ^ 2 + (e₂_ch y 0 / ξ_ch y 0) ^ 2 ≤
        2 * S_tid.lam_lapse (cp.symm y) * ζ_ch y 0 / ξ_ch y 0 := by
    intro y hy
    have hp7 := coframe_inv_covectorPair4 (hG_decomp y hy) (hG_det y hy)
    have hcol := collinear_null_and_boost_le4 (e₁ := e₁_ch y) (e₂ := e₂_ch y)
      (S_tid.hlam_pos (cp.symm y))
      (fun k => S_tid.hw₀_collinear (cp.symm y) _) hp7.1
      (by rw [hG_decomp y hy 0 0]; dsimp [w_ch]; ring)
      (hG00_bounds y hy).2 (hξ0_pos y hy)
    exact ⟨hp7.1, hp7.2.1, hcol.1, hcol.2.1, hcol.2.2⟩
  classical
  -- Step 1: Initial compact slice s = τ₀ over K_sp := closedBall 0 (r / 2)
  let K_sp : Set Vec3 := Metric.closedBall (0 : Vec3) (r / 2)
  have hK_sp_comp : IsCompact K_sp := isCompact_closedBall 0 (r / 2)
  have hK_sp_ne : K_sp.Nonempty := ⟨0, Metric.mem_closedBall_self (by linarith [fc.hr_pos])⟩
  let Φ_init : Vec3 → Vec4 := fun y' => joinTimeSpatial4 (f y' - τ₀) y'
  have hΦ_init_cont : Continuous Φ_init :=
    continuous_joinTimeSpatial4.comp ((fc.hf_lip.continuous.sub continuous_const).prodMk continuous_id)
  have hΦ_init_U : ∀ y' ∈ K_sp, Φ_init y' ∈ U_col := by
    intro y' hy'
    rw [Metric.mem_closedBall, dist_zero_right] at hy'
    refine ⟨?_, ?_, ?_⟩
    · simp only [Φ_init, dist_zero_right, spatialProj4_joinTimeSpatial4]
      linarith [fc.hr_pos]
    · simp only [Φ_init, spatialProj4_joinTimeSpatial4, joinTimeSpatial4_zero]
      linarith [fc.hτ₀_pos]
    · simp only [Φ_init, spatialProj4_joinTimeSpatial4, joinTimeSpatial4_zero]
      linarith [fc.hτ₀_pos]
  have hξ_init_cont : ContinuousOn (fun y' => ξ_ch (Φ_init y') 0) K_sp :=
    ((hdV_sm_cp 0).continuousOn.mono hU_cp).comp hΦ_init_cont.continuousOn hΦ_init_U
  have hζ_init_cont : ContinuousOn (fun y' => ζ_ch (Φ_init y') 0) K_sp :=
    ((hdU_sm_cp 0).continuousOn.mono hU_cp).comp hΦ_init_cont.continuousOn hΦ_init_U
  have hU_init_cont : ContinuousOn (fun y' => U_ch (Φ_init y')) K_sp :=
    (hU_sc.continuousOn.mono hU_cp).comp hΦ_init_cont.continuousOn hΦ_init_U
  obtain ⟨y_ξmin, hy_ξmin, hξ_init_min⟩ := hK_sp_comp.exists_isMinOn hK_sp_ne hξ_init_cont
  obtain ⟨y_ξmax, hy_ξmax, hξ_init_max⟩ := hK_sp_comp.exists_isMaxOn hK_sp_ne hξ_init_cont
  obtain ⟨y_ζmin, hy_ζmin, hζ_init_min⟩ := hK_sp_comp.exists_isMinOn hK_sp_ne hζ_init_cont
  obtain ⟨y_ζmax, hy_ζmax, hζ_init_max⟩ := hK_sp_comp.exists_isMaxOn hK_sp_ne hζ_init_cont
  obtain ⟨y_Umin, hy_Umin, hU_init_min⟩ := hK_sp_comp.exists_isMinOn hK_sp_ne hU_init_cont
  obtain ⟨y_Umax, hy_Umax, hU_init_max⟩ := hK_sp_comp.exists_isMaxOn hK_sp_ne hU_init_cont
  let ξ_i_lo : ℝ := ξ_ch (Φ_init y_ξmin) 0
  let ξ_i_hi : ℝ := ξ_ch (Φ_init y_ξmax) 0
  let ζ_i_lo : ℝ := ζ_ch (Φ_init y_ζmin) 0
  let ζ_i_hi : ℝ := ζ_ch (Φ_init y_ζmax) 0
  let U_lo : ℝ := U_ch (Φ_init y_Umin)
  let U_i_hi : ℝ := U_ch (Φ_init y_Umax)
  have hξ_i_lo_pos : 0 < ξ_i_lo := hξ0_pos _ (hΦ_init_U y_ξmin hy_ξmin)
  have hζ_i_lo_pos : 0 < ζ_i_lo := (hpair_all _ (hΦ_init_U y_ζmin hy_ζmin)).2.2.2.1
  have hU_lo_pos : 0 < U_lo := S_tid.hU_pos _
  have hξ_i_le : ξ_i_lo ≤ ξ_i_hi := isMinOn_iff.mp hξ_init_min y_ξmax hy_ξmax
  have hζ_i_le : ζ_i_lo ≤ ζ_i_hi := isMinOn_iff.mp hζ_init_min y_ζmax hy_ζmax
  have hU_i_le : U_lo ≤ U_i_hi := isMinOn_iff.mp hU_init_min y_Umax hy_Umax
  -- Step 2: Christoffel L¹ integrability on U_col and selection of positive-measure E_good
  obtain ⟨D_w, hD_lp_K, hD_weak⟩ := h_w1p.weak_w1p c fc.hc_atlas
  have hK_target : K_col ⊆ c.target := fc.hK_ball.trans fc.hball_target
  let : IsFiniteMeasure (volume.restrict U_col) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_of_le_of_lt (measure_mono hUK) hK_comp.measure_lt_top⟩
  have hdg_l1 : ∀ σ μ ν : Fin 4, Integrable (pderiv4 σ (fun z => g_chart z μ ν)) (volume.restrict U_col) := by
    intro σ μ ν
    have hD_U : MemLp (D_w σ μ ν) (ENNReal.ofReal p) (volume.restrict U_col) :=
      (hD_lp_K K_col hK_comp hK_target σ μ ν).mono_measure (Measure.restrict_mono hUK le_rfl)
    have hae := weakDeriv_ae_eq_pderiv4_on_open σ hU_open (hUK.trans hK_target)
      ((hg_smooth μ ν).of_le (by simp))
      (fun K hKc hKU => by
        let : IsFiniteMeasure (volume.restrict K) := ⟨by simp [hKc.measure_lt_top]⟩
        exact ((hD_lp_K K_col hK_comp hK_target σ μ ν).mono_measure
          (Measure.restrict_mono (hKU.trans hUK) le_rfl)).integrable
          (by rw [ENNReal.one_le_ofReal]; exact h_w1p.one_le_p))
      (fun φ hφ_sm hφ_supp hφ_ts => hD_weak φ hφ_sm hφ_supp hφ_ts σ μ ν)
    have hdg_lp : MemLp (pderiv4 σ (fun z => g_chart z μ ν)) (ENNReal.ofReal p)
        (volume.restrict U_col) := by
      refine (memLp_congr_ae ?_).mp hD_U
      rw [EventuallyEq, ae_restrict_iff' hU_open.measurableSet]
      exact hae
    exact hdg_lp.integrable (by rw [ENNReal.one_le_ofReal]; exact h_w1p.one_le_p)
  let G_chr : Vec4 → ℝ := fun y => ∑ k : Fin 4, |christoffel4 g_chart y k 0 0|
  have hG_chr_nn : ∀ y : Vec4, 0 ≤ G_chr y := fun y => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hG_chr_cont : ContinuousOn G_chr U_col :=
    continuousOn_finsetSum Finset.univ fun k _ =>
      (contDiffOn_christoffel4 hU_open hg_smooth hG_det k 0 0).continuousOn.abs
  have hG_chr_int : Integrable G_chr (volume.restrict U_col) := by
    have hdom : Integrable
        (fun y => (12 : ℝ) * ∑ σ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          |pderiv4 σ (fun z => g_chart z μ ν) y|) (volume.restrict U_col) :=
      (integrable_finsetSum Finset.univ fun σ _ =>
        integrable_finsetSum Finset.univ fun μ _ =>
          integrable_finsetSum Finset.univ fun ν _ => (hdg_l1 σ μ ν).norm).const_mul 12
    refine hdom.mono' (hG_chr_cont.aestronglyMeasurable hU_open.measurableSet) ?_
    filter_upwards [ae_restrict_mem hU_open.measurableSet] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (hG_chr_nn y)]
    have hinv2 : ∀ a b : Fin 4, |(g_chart y)⁻¹ a b| ≤ 2 := by
      intro a b
      have hc := fc.hMinv_near y (hU_ball hy) a b
      have hm : |minkowskiInvMat4 a b| ≤ 1 := by fin_cases a <;> fin_cases b <;> simp [minkowskiInvMat4]
      linarith [abs_sub_abs_le_abs_sub ((g_chart y)⁻¹ a b) (minkowskiInvMat4 a b)]
    calc ∑ k : Fin 4, |christoffel4 g_chart y k 0 0|
        ≤ ∑ _k : Fin 4, (3 * ∑ σ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
            |pderiv4 σ (fun z => g_chart z μ ν) y|) :=
          Finset.sum_le_sum fun k _ => abs_christoffel4_le_sum_pderiv4 hinv2 k 0 0
      _ = 12 * ∑ σ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
            |pderiv4 σ (fun z => g_chart z μ ν) y| := by simp [Finset.sum_const]; ring
  have hf_meas : Measurable f := fc.hf_lip.continuous.measurable
  let e_sh := graphShearEquiv4 f hf_meas
  let B_half : Set Vec3 := Metric.ball (0 : Vec3) (r / 2)
  let S_half : Set (ℝ × Vec3) := Set.Ioc (0 : ℝ) τ₀ ×ˢ B_half
  have hS_half_meas : MeasurableSet S_half := measurableSet_Ioc.prod Metric.isOpen_ball.measurableSet
  have hsub_half : e_sh '' S_half ⊆ U_col := by
    rintro _ ⟨⟨s, y'⟩, ⟨hs, hy'⟩, rfl⟩
    rw [Metric.mem_ball, dist_zero_right] at hy'
    refine ⟨?_, ?_, ?_⟩
    · simp [e_sh, graphShearEquiv4_apply, dist_zero_right]; linarith [fc.hr_pos]
    · simp [e_sh, graphShearEquiv4_apply]; linarith [hs.1, hs.2, fc.hτ₀_pos]
    · simp [e_sh, graphShearEquiv4_apply]; linarith [hs.1]
  have hG_pull_l1 : Integrable (G_chr ∘ e_sh) (volume.restrict S_half) := by
    rw [← memLp_one_iff_integrable]
    exact memLp_comp_graphShearEquiv4 hf_meas hS_half_meas hU_open.measurableSet hsub_half
      (memLp_one_iff_integrable.mpr hG_chr_int)
  let S_open_half : Set (ℝ × Vec3) := Set.Ioo (0 : ℝ) (3 * τ₀ / 2) ×ˢ B_half
  have hS_oh_open : IsOpen S_open_half := isOpen_Ioo.prod Metric.isOpen_ball
  have hsub_oh : ∀ p_pair ∈ S_open_half,
      joinTimeSpatial4 (f p_pair.2 - p_pair.1) p_pair.2 ∈ U_col := by
    rintro ⟨s, y'⟩ ⟨hs, hy'⟩
    rw [Metric.mem_ball, dist_zero_right] at hy'
    refine ⟨?_, ?_, ?_⟩
    · simp [dist_zero_right]; linarith [fc.hr_pos]
    · simp; linarith [hs.1, hs.2, fc.hτ₀_pos]
    · simp; linarith [hs.1]
  have hcont_oh : ContinuousOn
      (fun p_pair : ℝ × Vec3 => G_chr (joinTimeSpatial4 (f p_pair.2 - p_pair.1) p_pair.2))
      S_open_half :=
    hG_chr_cont.comp
      (continuous_joinTimeSpatial4.comp
        (((fc.hf_lip.continuous.comp continuous_snd).sub continuous_fst).prodMk continuous_snd)).continuousOn
      hsub_oh
  let G_borel : ℝ × Vec3 → ℝ≥0∞ :=
    S_open_half.indicator (fun p_pair =>
      ENNReal.ofReal (G_chr (joinTimeSpatial4 (f p_pair.2 - p_pair.1) p_pair.2)))
  have hG_borel_meas : Measurable G_borel := by
    refine measurable_of_isOpen fun O hO => ?_
    let g_real : ℝ × Vec3 → ℝ := fun p_pair =>
      G_chr (joinTimeSpatial4 (f p_pair.2 - p_pair.1) p_pair.2)
    have hg_enn : ContinuousOn (fun p_pair => ENNReal.ofReal (g_real p_pair)) S_open_half :=
      ENNReal.continuous_ofReal.comp_continuousOn hcont_oh
    have hopen_part : IsOpen (S_open_half ∩ (fun p_pair => ENNReal.ofReal (g_real p_pair)) ⁻¹' O) :=
      hg_enn.isOpen_inter_preimage hS_oh_open hO
    have hpre : G_borel ⁻¹' O =
        (S_open_half ∩ (fun p_pair => ENNReal.ofReal (g_real p_pair)) ⁻¹' O) ∪
          (if (0 : ℝ≥0∞) ∈ O then S_open_halfᶜ else ∅) := by
      ext p_pair
      by_cases hp : p_pair ∈ S_open_half <;> by_cases h0 : (0 : ℝ≥0∞) ∈ O <;>
        simp [G_borel, g_real, hp, h0]
    rw [hpre]
    refine hopen_part.measurableSet.union ?_
    by_cases h0 : (0 : ℝ≥0∞) ∈ O
    · simp only [h0, ↓reduceIte]; exact hS_oh_open.measurableSet.compl
    · simp only [h0, ↓reduceIte]; exact MeasurableSet.empty
  let I_borel : Vec3 → ℝ≥0∞ := fun y' => ∫⁻ s in Set.Ioc (0 : ℝ) τ₀, G_borel (s, y')
  have hI_borel_meas : Measurable I_borel := hG_borel_meas.lintegral_prod_left'
  have hI_borel_lt : (∫⁻ y' in B_half, I_borel y') < ⊤ := by
    dsimp [I_borel]
    rw [← lintegral_prod_symm _ hG_borel_meas.aemeasurable, Measure.prod_restrict]
    calc ∫⁻ p_pair in S_half, G_borel p_pair
        = ∫⁻ p_pair in S_half, ‖(G_chr ∘ e_sh) p_pair‖ₑ := by
          refine setLIntegral_congr_fun hS_half_meas fun p_pair hp => ?_
          rcases p_pair with ⟨s, y'⟩
          have hp_oh : (s, y') ∈ S_open_half := ⟨⟨hp.1.1, by linarith [hp.1.2, fc.hτ₀_pos]⟩, hp.2⟩
          simp [G_borel, Set.indicator_of_mem hp_oh, e_sh, graphShearEquiv4_apply,
            Real.enorm_eq_ofReal (hG_chr_nn _)]
      _ < ⊤ := hG_pull_l1.2
  have hB_pos : 0 < volume B_half :=
    Metric.measure_ball_pos volume (0 : Vec3) (half_pos fc.hr_pos)
  have hae_fin : ∀ᵐ y' ∂(volume.restrict B_half), I_borel y' < ⊤ :=
    ae_lt_top hI_borel_meas hI_borel_lt.ne
  have hfin_pos : 0 < volume (B_half ∩ {y' : Vec3 | I_borel y' < ⊤}) := by
    have hnull : volume (B_half \ {y' : Vec3 | I_borel y' < ⊤}) = 0 := by
      rw [ae_iff, Measure.restrict_apply'] at hae_fin
      · have hset : B_half \ {y' : Vec3 | I_borel y' < ⊤} =
            {a : Vec3 | ¬ I_borel a < ⊤} ∩ B_half := by
          ext a; simp [and_comm]
        rw [hset]
        simpa [lt_top_iff_ne_top] using hae_fin
      · exact Metric.isOpen_ball.measurableSet
    have hunion : B_half = (B_half ∩ {y' : Vec3 | I_borel y' < ⊤}) ∪
        (B_half \ {y' : Vec3 | I_borel y' < ⊤}) := (Set.inter_union_sdiff _ _).symm
    have hle : volume B_half ≤ volume (B_half ∩ {y' : Vec3 | I_borel y' < ⊤}) +
        volume (B_half \ {y' : Vec3 | I_borel y' < ⊤}) := by
      conv_lhs => rw [hunion]
      exact measure_union_le _ _
    rw [hnull, add_zero] at hle
    exact lt_of_lt_of_le hB_pos hle
  have hex_N : ∃ N : ℕ, 0 < volume (B_half ∩ {y' : Vec3 | I_borel y' ≤ (N : ℝ≥0∞)}) := by
    by_contra hall0
    push Not at hall0
    have hcov : B_half ∩ {y' : Vec3 | I_borel y' < ⊤} ⊆
        ⋃ N : ℕ, (B_half ∩ {y' : Vec3 | I_borel y' ≤ (N : ℝ≥0∞)}) := by
      rintro y' ⟨hyB, hy_lt⟩
      obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hy_lt.ne
      exact Set.mem_iUnion.mpr ⟨N, hyB, hN.le⟩
    have hzero : volume (⋃ N : ℕ, (B_half ∩ {y' : Vec3 | I_borel y' ≤ (N : ℝ≥0∞)})) = 0 :=
      measure_iUnion_null fun N => le_antisymm (hall0 N) zero_le
    have hle_cov : volume (B_half ∩ {y' : Vec3 | I_borel y' < ⊤}) ≤
        volume (⋃ N : ℕ, (B_half ∩ {y' : Vec3 | I_borel y' ≤ (N : ℝ≥0∞)})) :=
      measure_mono hcov
    exact hfin_pos.ne' (le_antisymm (hle_cov.trans hzero.le) zero_le)
  obtain ⟨N_chr, hN_pos⟩ := hex_N
  let E_good : Set Vec3 := B_half ∩ {y' : Vec3 | I_borel y' ≤ (N_chr : ℝ≥0∞)}
  have hE_meas : MeasurableSet E_good :=
    Metric.isOpen_ball.measurableSet.inter (measurableSet_le hI_borel_meas measurable_const)
  have hE_sub_B : E_good ⊆ B_half := Set.inter_subset_left
  have hE_sub_K : E_good ⊆ K_sp := hE_sub_B.trans Metric.ball_subset_closedBall
  have hE_fin : volume E_good < ⊤ :=
    lt_of_le_of_lt (measure_mono hE_sub_B) MeasureTheory.measure_ball_lt_top
  -- Step 3: Uniform ODE constants along all y' ∈ E_good and s ∈ (0, τ₀]
  let I_Hopt : ℝ := ∫ v in Set.Ioo (-S_tid.V_max) 0, S_tid.H_opt v
  have hI_Hopt_nn : 0 ≤ I_Hopt := setIntegral_nonneg measurableSet_Ioo fun v _ => S_tid.hH_opt_nn v
  let M_ζ : ℝ := 2 * (N_chr : ℝ) + I_Hopt + S_tid.C_opt / U_lo
  let ζ_min : ℝ := ζ_i_lo * Real.exp (-M_ζ)
  let ζ_max : ℝ := ζ_i_hi * Real.exp M_ζ
  have hζ_min_pos : 0 < ζ_min := mul_pos hζ_i_lo_pos (Real.exp_pos _)
  have hζ_le : ζ_min ≤ ζ_max := by
    dsimp [ζ_min, ζ_max]
    have hM_nn : 0 ≤ M_ζ := by
      have : 0 ≤ S_tid.C_opt / U_lo := div_nonneg S_tid.hC_opt_nn hU_lo_pos.le
      positivity
    exact mul_le_mul hζ_i_le (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
      (lt_of_lt_of_le hζ_i_lo_pos hζ_i_le).le
  have hζ_max_pos : 0 < ζ_max := lt_of_lt_of_le hζ_min_pos hζ_le
  let U_hi : ℝ := U_i_hi + ζ_max * τ₀
  have hU_le : U_lo ≤ U_hi := by
    dsimp [U_hi]; linarith [hU_i_le, mul_pos hζ_max_pos fc.hτ₀_pos]
  let M_ξ : ℝ := 2 * (N_chr : ℝ) + I_Hopt + S_tid.C_opt * ζ_max * τ₀
  let b_min : ℝ := ξ_i_lo * Real.exp (-M_ξ)
  let b_max : ℝ := ξ_i_hi * Real.exp M_ξ
  have hb_min_pos : 0 < b_min := mul_pos hξ_i_lo_pos (Real.exp_pos _)
  have hbb_le : b_min ≤ b_max := by
    dsimp [b_min, b_max]
    have hM_nn : 0 ≤ M_ξ := by
      have : 0 ≤ S_tid.C_opt * ζ_max * τ₀ :=
        mul_nonneg (mul_nonneg S_tid.hC_opt_nn hζ_max_pos.le) fc.hτ₀_pos.le
      positivity
    exact mul_le_mul hξ_i_le (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
      (lt_of_lt_of_le hξ_i_lo_pos hξ_i_le).le
  have hb_max_pos : 0 < b_max := lt_of_lt_of_le hb_min_pos hbb_le
  have hU_Icc_ne : (Set.Icc U_lo U_hi).Nonempty := Set.nonempty_Icc.mpr hU_le
  obtain ⟨u_lmax, hu_lmax, hΦ_max⟩ :=
    isCompact_Icc.exists_isMaxOn hU_Icc_ne S_tid.hΦ_cont.continuousOn
  let M_lapse : ℝ := max (S_tid.Φ_lapse u_lmax) 0
  have hM_lapse_nn : 0 ≤ M_lapse := le_max_right _ _
  let Q_max : ℝ := 2 * M_lapse * ζ_max / b_min
  have hQ_max_nn : 0 ≤ Q_max :=
    div_nonneg (mul_nonneg (mul_nonneg zero_le_two hM_lapse_nn) hζ_max_pos.le) hb_min_pos.le
  -- Prove the ray bounds for every y' ∈ E_good
  have hray_all : ∀ y' ∈ E_good,
      (∀ s ∈ Set.Ioc (0 : ℝ) τ₀,
        let y := joinTimeSpatial4 (f y' - s) y'
        b_min ≤ ξ_ch y 0 ∧ ξ_ch y 0 ≤ b_max ∧
        ζ_min ≤ ζ_ch y 0 ∧ ζ_ch y 0 ≤ ζ_max ∧
        U_lo ≤ U_ch y ∧ U_ch y ≤ U_hi ∧
        (e₁_ch y 0 / ξ_ch y 0) ^ 2 + (e₂_ch y 0 / ξ_ch y 0) ^ 2 ≤ Q_max) ∧
      (V_ch (joinTimeSpatial4 (f y' - τ₀) y') ≤ -b_min * τ₀ ∧
        ∀ τ ∈ Set.Ioo (0 : ℝ) τ₀, -b_max * τ ≤ V_ch (joinTimeSpatial4 (f y' - τ) y')) := by
    intro y' hyE
    have hyB : y' ∈ B_half := hE_sub_B hyE
    have hyK : y' ∈ K_sp := hE_sub_K hyE
    have hI_le : (∫⁻ s in Set.Ioc (0 : ℝ) τ₀,
        ENNReal.ofReal (G_chr (joinTimeSpatial4 (f y' - s) y'))) ≤ (N_chr : ℝ≥0∞) := by
      have heq : (∫⁻ s in Set.Ioc (0 : ℝ) τ₀,
          ENNReal.ofReal (G_chr (joinTimeSpatial4 (f y' - s) y'))) = I_borel y' := by
        dsimp [I_borel]
        refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
        have hp_oh : (s, y') ∈ S_open_half := ⟨⟨hs.1, by linarith [hs.2, fc.hτ₀_pos]⟩, hyB⟩
        simp [G_borel, Set.indicator_of_mem hp_oh]
      rw [heq]; exact hyE.2
    let α_ray : ℝ → Vec4 := fun t => joinTimeSpatial4 (f y' - t) y'
    have hα_ray_sm : ContDiff ℝ (⊤ : ℕ∞) α_ray := by
      have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (f y' - t, y')) :=
        (contDiff_const.sub contDiff_id).prodMk contDiff_const
      have heq_α : α_ray = fun t => joinTimeSpatialCLE4 (f y' - t, y') := by
        ext t i; rfl
      rw [heq_α]
      exact joinTimeSpatialCLE4.toContinuousLinearMap.contDiff.comp hlin
    have hmem_ray : ∀ t ∈ Set.Ioo (0 : ℝ) (2 * τ₀), α_ray t ∈ U_col := by
      intro t ht
      have hy_r : y' ∈ Metric.ball (0 : Vec3) r :=
        Metric.ball_subset_ball (by linarith [fc.hr_pos]) hyB
      rw [Metric.mem_ball, dist_zero_right] at hy_r
      refine ⟨?_, ?_, ?_⟩
      · simp [α_ray, dist_zero_right]; exact hy_r
      · simp [α_ray]; linarith [ht.2]
      · simp [α_ray]; linarith [ht.1]
    -- Integrability of G_chr along t ∈ Ioc s τ₀ with integral ≤ N_chr
    have hG_ray_cont : ContinuousOn (fun t : ℝ => G_chr (α_ray t)) (Set.Ioo (0 : ℝ) (2 * τ₀)) :=
      hG_chr_cont.comp hα_ray_sm.continuous.continuousOn hmem_ray
    have hG_ray_int : ∀ s ∈ Set.Ioc (0 : ℝ) τ₀,
        IntegrableOn (fun t : ℝ => G_chr (α_ray t)) (Set.Ioc s τ₀) volume ∧
          (∫ t in Set.Ioc s τ₀, G_chr (α_ray t)) ≤ (N_chr : ℝ) := by
      intro s hs
      have hIcc_sub : Set.Icc s τ₀ ⊆ Set.Ioo (0 : ℝ) (2 * τ₀) :=
        fun t ht => ⟨lt_of_lt_of_le hs.1 ht.1, by linarith [ht.2, fc.hτ₀_pos]⟩
      have hint_on : IntegrableOn (fun t : ℝ => G_chr (α_ray t)) (Set.Ioc s τ₀) volume :=
        ((hG_ray_cont.mono hIcc_sub).integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
      have hlin_le : (∫⁻ t in Set.Ioc s τ₀, ENNReal.ofReal (G_chr (α_ray t))) ≤ (N_chr : ℝ≥0∞) :=
        (lintegral_mono_set (Set.Ioc_subset_Ioc_left hs.1.le)).trans hI_le
      rw [← ofReal_integral_eq_lintegral_ofReal hint_on
        (Eventually.of_forall fun t => hG_chr_nn _)] at hlin_le
      have hnn : 0 ≤ ∫ t in Set.Ioc s τ₀, G_chr (α_ray t) :=
        setIntegral_nonneg measurableSet_Ioc fun t _ => hG_chr_nn _
      have hb := ENNReal.toReal_mono (ENNReal.natCast_ne_top N_chr) hlin_le
      exact ⟨hint_on, by simpa [ENNReal.toReal_ofReal hnn] using hb⟩
    -- 1D optical profiles φ_V(t), φ_U(t), φ_ξ(t), φ_ζ(t)
    let φ_V : ℝ → ℝ := fun t => V_ch (α_ray t)
    let φ_U : ℝ → ℝ := fun t => U_ch (α_ray t)
    let φ_ξ : ℝ → ℝ := fun t => ξ_ch (α_ray t) 0
    let φ_ζ : ℝ → ℝ := fun t => ζ_ch (α_ray t) 0
    have hφV_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) (2 * τ₀), HasDerivAt φ_V (-φ_ξ t) t := by
      intro t ht
      have hy_t := hmem_ray t ht
      have hdiff : DifferentiableAt ℝ V_ch (α_ray t) :=
        ((hV_sc.mono hU_cp).differentiableOn (by simp)).differentiableAt (hU_open.mem_nhds hy_t)
      have hp0 : pderiv4 0 V_ch (α_ray t) = φ_ξ t := (hdV_pderiv _ (hU_cp hy_t) 0).symm
      dsimp [φ_V, α_ray]
      rw [← hp0]
      exact hasDerivAt_shifted_time hdiff
    have hφU_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) (2 * τ₀), HasDerivAt φ_U (-φ_ζ t) t := by
      intro t ht
      have hy_t := hmem_ray t ht
      have hdiff : DifferentiableAt ℝ U_ch (α_ray t) :=
        ((hU_sc.mono hU_cp).differentiableOn (by simp)).differentiableAt (hU_open.mem_nhds hy_t)
      have hp0 : pderiv4 0 U_ch (α_ray t) = φ_ζ t := (hdU_pderiv _ (hU_cp hy_t) 0).symm
      dsimp [φ_U, α_ray]
      rw [← hp0]
      exact hasDerivAt_shifted_time hdiff
    have hφV_anti : StrictAntiOn φ_V (Set.Ioo (0 : ℝ) (2 * τ₀)) := by
      refine strictAntiOn_of_deriv_neg (convex_Ioo 0 (2 * τ₀))
        (fun t ht => (hφV_deriv t ht).continuousAt.continuousWithinAt) fun t ht => ?_
      rw [interior_Ioo] at ht
      rw [(hφV_deriv t ht).deriv]
      linarith [hξ0_pos _ (hmem_ray t ht)]
    have hφU_anti : StrictAntiOn φ_U (Set.Ioo (0 : ℝ) (2 * τ₀)) := by
      refine strictAntiOn_of_deriv_neg (convex_Ioo 0 (2 * τ₀))
        (fun t ht => (hφU_deriv t ht).continuousAt.continuousWithinAt) fun t ht => ?_
      rw [interior_Ioo] at ht
      rw [(hφU_deriv t ht).deriv]
      linarith [(hpair_all _ (hmem_ray t ht)).2.2.2.1]
    -- Borel measurability & IntegrableOn of t ↦ H_opt (φ_V t) * φ_ξ t on Ioc s τ₀
    have hmeas_on_Ioo : ∀ g_fn : ℝ → ℝ, ContinuousOn g_fn (Set.Ioo (0 : ℝ) (2 * τ₀)) →
        Measurable (fun t => if t ∈ Set.Ioo (0 : ℝ) (2 * τ₀) then g_fn t else 0) := by
      intro g_fn hg_c
      refine measurable_of_isOpen fun O hO => ?_
      have hop : IsOpen (Set.Ioo (0 : ℝ) (2 * τ₀) ∩ g_fn ⁻¹' O) :=
        hg_c.isOpen_inter_preimage isOpen_Ioo hO
      have hpre : (fun t => if t ∈ Set.Ioo (0 : ℝ) (2 * τ₀) then g_fn t else 0) ⁻¹' O =
          (Set.Ioo (0 : ℝ) (2 * τ₀) ∩ g_fn ⁻¹' O) ∪
            (if (0 : ℝ) ∈ O then (Set.Ioo (0 : ℝ) (2 * τ₀))ᶜ else ∅) := by
        ext t
        by_cases ht : t ∈ Set.Ioo (0 : ℝ) (2 * τ₀) <;> by_cases h0 : (0 : ℝ) ∈ O
        · simp only [Set.mem_preimage, ht, h0, ↓reduceIte]; exact ⟨fun h => Or.inl ⟨ht, h⟩, fun h => h.elim And.right fun hc => (hc ht).elim⟩
        · simp only [Set.mem_preimage, ht, h0, ↓reduceIte]; exact ⟨fun h => Or.inl ⟨ht, h⟩, fun h => h.elim And.right False.elim⟩
        · simp only [Set.mem_preimage, ht, h0, ↓reduceIte]; exact ⟨fun _ => Or.inr ht, fun _ => trivial⟩
        · simp only [Set.mem_preimage, ht, h0, ↓reduceIte]; exact ⟨False.elim, fun h => h.elim (fun ha => ht ha.1) id⟩
      rw [hpre]
      refine hop.measurableSet.union ?_
      by_cases h0 : (0 : ℝ) ∈ O
      · simp only [h0, ↓reduceIte]; exact isOpen_Ioo.measurableSet.compl
      · simp only [h0, ↓reduceIte]; exact MeasurableSet.empty
    have hφV_c_Ioo : ContinuousOn φ_V (Set.Ioo (0 : ℝ) (2 * τ₀)) :=
      (hV_sc.continuousOn.mono hU_cp).comp hα_ray_sm.continuous.continuousOn hmem_ray
    have hφξ_c_Ioo : ContinuousOn φ_ξ (Set.Ioo (0 : ℝ) (2 * τ₀)) :=
      ((hdV_sm_cp 0).continuousOn.mono hU_cp).comp hα_ray_sm.continuous.continuousOn hmem_ray
    have hφζ_c_Ioo : ContinuousOn φ_ζ (Set.Ioo (0 : ℝ) (2 * τ₀)) :=
      ((hdU_sm_cp 0).continuousOn.mono hU_cp).comp hα_ray_sm.continuous.continuousOn hmem_ray
    have hHopt_ray : ∀ s ∈ Set.Ioc (0 : ℝ) τ₀,
        IntegrableOn (fun t : ℝ => S_tid.H_opt (φ_V t) * φ_ξ t) (Set.Ioc s τ₀) volume ∧
          (∫ t in Set.Ioc s τ₀, S_tid.H_opt (φ_V t) * φ_ξ t) ≤ I_Hopt := by
      intro s hs
      have hsub_s : Set.Ioc s τ₀ ⊆ Set.Ioo (0 : ℝ) (2 * τ₀) :=
        fun t ht => ⟨lt_of_lt_of_le hs.1 ht.1.le, by linarith [ht.2, fc.hτ₀_pos]⟩
      let h_safe : ℝ → ℝ := fun t =>
        S_tid.H_opt (if t ∈ Set.Ioo (0 : ℝ) (2 * τ₀) then φ_V t else 0) *
          (if t ∈ Set.Ioo (0 : ℝ) (2 * τ₀) then φ_ξ t else 0)
      have hh_meas : Measurable h_safe :=
        (S_tid.hH_opt_meas.comp (hmeas_on_Ioo φ_V hφV_c_Ioo)).mul (hmeas_on_Ioo φ_ξ hφξ_c_Ioo)
      have haes : AEStronglyMeasurable (fun t : ℝ => S_tid.H_opt (φ_V t) * φ_ξ t)
          (volume.restrict (Set.Ioc s τ₀)) := by
        refine hh_meas.aestronglyMeasurable.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have ht_Ioo := hsub_s ht
        dsimp only [h_safe]
        simp only [ht_Ioo, ↓reduceIte]
      have hlin_cov :
          (∫⁻ t in Set.Ioc s τ₀, ENNReal.ofReal (S_tid.H_opt (φ_V t) * φ_ξ t)) ≤
          ∫⁻ v in Set.Ioo (-S_tid.V_max) 0, ENNReal.ofReal (S_tid.H_opt v) := by
        have hpt : ∀ t ∈ Set.Ioc s τ₀,
            ENNReal.ofReal (S_tid.H_opt (φ_V t) * φ_ξ t) =
              ENNReal.ofReal |-φ_ξ t| * ENNReal.ofReal (S_tid.H_opt (φ_V t)) := by
          intro t ht
          have hp := hξ0_pos _ (hmem_ray t (hsub_s ht))
          rw [abs_neg, abs_of_pos hp, mul_comm, ENNReal.ofReal_mul hp.le]
        rw [setLIntegral_congr_fun measurableSet_Ioc hpt,
          ← lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioc
            (fun t ht => (hφV_deriv t (hsub_s ht)).hasDerivWithinAt)
            (hφV_anti.injOn.mono hsub_s)
            (fun v => ENNReal.ofReal (S_tid.H_opt v))]
        refine lintegral_mono_set ?_
        rintro _ ⟨t, _, rfl⟩
        exact S_tid.hV_range _
      have hI_lt : (∫⁻ v in Set.Ioo (-S_tid.V_max) 0, ENNReal.ofReal (S_tid.H_opt v)) < ⊤ := by
        rw [← ofReal_integral_eq_lintegral_ofReal S_tid.hH_opt_int
          (Eventually.of_forall fun v => S_tid.hH_opt_nn v)]
        exact ENNReal.ofReal_lt_top
      have hnn_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioc s τ₀)), 0 ≤ S_tid.H_opt (φ_V t) * φ_ξ t := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact mul_nonneg (S_tid.hH_opt_nn _) (hξ0_pos _ (hmem_ray t (hsub_s ht))).le
      have hint_on : IntegrableOn (fun t : ℝ => S_tid.H_opt (φ_V t) * φ_ξ t) (Set.Ioc s τ₀) volume := by
        refine ⟨haes, ?_⟩
        change (∫⁻ t in Set.Ioc s τ₀, ‖S_tid.H_opt (φ_V t) * φ_ξ t‖ₑ) < ⊤
        have heq_n : (∫⁻ t in Set.Ioc s τ₀, ‖S_tid.H_opt (φ_V t) * φ_ξ t‖ₑ) =
            ∫⁻ t in Set.Ioc s τ₀, ENNReal.ofReal (S_tid.H_opt (φ_V t) * φ_ξ t) := by
          refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
          exact Real.enorm_eq_ofReal (mul_nonneg (S_tid.hH_opt_nn _) (hξ0_pos _ (hmem_ray t (hsub_s ht))).le)
        rw [heq_n]
        exact lt_of_le_of_lt hlin_cov hI_lt
      have hb := ENNReal.toReal_mono hI_lt.ne hlin_cov
      rw [← ofReal_integral_eq_lintegral_ofReal hint_on hnn_ae,
        ← ofReal_integral_eq_lintegral_ofReal S_tid.hH_opt_int
          (Eventually.of_forall fun v => S_tid.hH_opt_nn v),
        ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun t ht =>
          mul_nonneg (S_tid.hH_opt_nn _) (hξ0_pos _ (hmem_ray t (hsub_s ht))).le),
        ENNReal.toReal_ofReal hI_Hopt_nn] at hb
      exact ⟨hint_on, hb⟩
    -- Step 3A: Solve the ζ log-derivative ODE on [s, τ₀] for all s ∈ Ioc 0 τ₀
    let φ_ζ' : ℝ → ℝ := fun t => -pderiv4 0 (fun z => ζ_ch z 0) (α_ray t)
    have hφζ_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) (2 * τ₀), HasDerivAt φ_ζ (φ_ζ' t) t := by
      intro t ht
      have hy_t := hmem_ray t ht
      have hdiff : DifferentiableAt ℝ (fun z => ζ_ch z 0) (α_ray t) :=
        (((hdU_sm_cp 0).mono hU_cp).differentiableOn (by simp)).differentiableAt (hU_open.mem_nhds hy_t)
      exact hasDerivAt_shifted_time hdiff
    have hφζ'_cont : ContinuousOn φ_ζ' (Set.Ioo (0 : ℝ) (2 * τ₀)) := by
      have hp_c : ContinuousOn (pderiv4 0 (fun z => ζ_ch z 0)) U_col := by
        unfold pderiv4
        have hfd : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (fun z => ζ_ch z 0)) U_col :=
          ((hdU_sm_cp 0).mono hU_cp).fderiv_of_isOpen hU_open (by simp)
        exact ((ContinuousLinearMap.apply ℝ ℝ (basisVec4 0)).contDiff.comp_contDiffOn hfd).continuousOn
      exact (hp_c.comp hα_ray_sm.continuous.continuousOn hmem_ray).neg
    have hζ_bounds_ray : ∀ s ∈ Set.Ioc (0 : ℝ) τ₀, ζ_min ≤ φ_ζ s ∧ φ_ζ s ≤ ζ_max := by
      intro s hs
      have hIcc_sub : Set.Icc s τ₀ ⊆ Set.Ioo (0 : ℝ) (2 * τ₀) :=
        fun t ht => ⟨lt_of_lt_of_le hs.1 ht.1, by linarith [ht.2, fc.hτ₀_pos]⟩
      -- Bound ∫_{Ioc s τ₀} (C_opt / (φ_U t)^2) * φ_ζ t ≤ C_opt / U_lo via FTC on C_opt * (φ_U t)⁻¹
      let ψ_U : ℝ → ℝ := fun t => S_tid.C_opt * (φ_U t)⁻¹
      let ψ_U' : ℝ → ℝ := fun t => (S_tid.C_opt / (φ_U t) ^ 2) * φ_ζ t
      have hψU_deriv : ∀ t ∈ Set.uIcc s τ₀, HasDerivAt ψ_U (ψ_U' t) t := by
        rw [Set.uIcc_of_le hs.2]
        intro t ht
        have ht_Ioo := hIcc_sub ht
        have hpos_U : 0 < φ_U t := S_tid.hU_pos _
        have hd := ((hφU_deriv t ht_Ioo).inv hpos_U.ne').const_mul S_tid.C_opt
        convert hd using 1
        dsimp [ψ_U']
        field_simp [hpos_U.ne']
      have hψU'_cont : ContinuousOn ψ_U' (Set.Icc s τ₀) := by
        have hU_c : ContinuousOn φ_U (Set.Icc s τ₀) :=
          ((hU_sc.continuousOn.mono hU_cp).comp hα_ray_sm.continuous.continuousOn hmem_ray).mono hIcc_sub
        exact (continuousOn_const.div (hU_c.pow 2) fun t _ =>
          pow_ne_zero 2 (S_tid.hU_pos _).ne').mul (hφζ_c_Ioo.mono hIcc_sub)
      have hψU_int_le : (∫ t in Set.Ioc s τ₀, ψ_U' t) ≤ S_tid.C_opt / U_lo := by
        have hftc : (∫ t in s..τ₀, ψ_U' t) = ψ_U τ₀ - ψ_U s :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt hψU_deriv
            (by rwa [Set.uIcc_of_le hs.2] : ContinuousOn ψ_U' (Set.uIcc s τ₀)).intervalIntegrable
        rw [intervalIntegral.integral_of_le hs.2] at hftc
        rw [hftc]
        dsimp [ψ_U]
        have hps : 0 ≤ S_tid.C_opt * (φ_U s)⁻¹ :=
          mul_nonneg S_tid.hC_opt_nn (inv_nonneg.mpr (S_tid.hU_pos _).le)
        have hU_τ : U_lo ≤ φ_U τ₀ := isMinOn_iff.mp hU_init_min y' hyK
        have htau_le : S_tid.C_opt * (φ_U τ₀)⁻¹ ≤ S_tid.C_opt / U_lo := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (inv_anti₀ hU_lo_pos hU_τ) S_tid.hC_opt_nn
        linarith
      -- Pointwise bound on |φ_ζ' t| / φ_ζ t for t ∈ Icc s τ₀
      have hpt_ζ : ∀ t ∈ Set.Icc s τ₀,
          |φ_ζ' t| / φ_ζ t ≤ 2 * G_chr (α_ray t) + S_tid.H_opt (φ_V t) * φ_ξ t + ψ_U' t := by
        intro t ht
        have hy_t : α_ray t ∈ U_col := hmem_ray t (hIcc_sub ht)
        have hy_cp : α_ray t ∈ cp.target := hU_cp hy_t
        have hp_t : cp.symm (α_ray t) ∈ cp.source := cp.map_target hy_cp
        have hcp_pt : cp (cp.symm (α_ray t)) = α_ray t := cp.right_inv hy_cp
        have hpd := pderiv4_chart1Form_eq g.toPseudoRiemannianMetric D_lc hg_lc ht_lc cp hcp
          (mvfderiv I₄ S_tid.U_aff) hp_t 0 0
        rw [hcp_pt] at hpd
        have hchr_congr : ∀ k : Fin 4,
            christoffel4 (metricInChart4 g.toPseudoRiemannianMetric cp) (α_ray t) k 0 0 =
              christoffel4 g_chart (α_ray t) k 0 0 := fun k =>
          (christoffel4_eq_of_eqOn_open hU_open hg_eq_cp hy_t k 0 0).symm
        simp_rw [hchr_congr] at hpd
        have habs_pd : |φ_ζ' t| ≤
            |∑ k : Fin 4, christoffel4 g_chart (α_ray t) k 0 0 * ζ_ch (α_ray t) k| +
            |covDeriv1FormEval4 D_lc (mvfderiv I₄ S_tid.U_aff)
              (AtlasChart.field cp (basisVec4 0)) (AtlasChart.field cp (basisVec4 0))
              (cp.symm (α_ray t))| := by
          dsimp [φ_ζ', ζ_ch]
          rw [abs_neg, hpd]
          exact abs_add_le _ _
        have hchr_le : |∑ k : Fin 4, christoffel4 g_chart (α_ray t) k 0 0 * ζ_ch (α_ray t) k| ≤
            φ_ζ t * (2 * G_chr (α_ray t)) := by
          calc |∑ k : Fin 4, christoffel4 g_chart (α_ray t) k 0 0 * ζ_ch (α_ray t) k|
              ≤ ∑ k : Fin 4, |christoffel4 g_chart (α_ray t) k 0 0 * ζ_ch (α_ray t) k| :=
                Finset.abs_sum_le_sum_abs _ _
            _ = ∑ k : Fin 4, |christoffel4 g_chart (α_ray t) k 0 0| * |ζ_ch (α_ray t) k| := by
                refine Finset.sum_congr rfl fun k _ => abs_mul _ _
            _ ≤ ∑ k : Fin 4, |christoffel4 g_chart (α_ray t) k 0 0| * (2 * φ_ζ t) := by
                refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
                  (null_covector_abs_le_two_mul_zero4 (hG_inv_close _ hy_t)
                    (hpair_all _ hy_t).2.2.1 (hpair_all _ hy_t).2.2.2.1 k)
                  (abs_nonneg _)
            _ = φ_ζ t * (2 * G_chr (α_ray t)) := by
                rw [← Finset.sum_mul]; dsimp [G_chr]; ring
        have hcov_le : |covDeriv1FormEval4 D_lc (mvfderiv I₄ S_tid.U_aff)
            (AtlasChart.field cp (basisVec4 0)) (AtlasChart.field cp (basisVec4 0))
            (cp.symm (α_ray t))| ≤
            φ_ζ t * (S_tid.H_opt (φ_V t) * φ_ξ t + ψ_U' t) :=
          S_tid.hray_ode_U D_lc hg_lc ht_lc (AtlasChart.field cp (basisVec4 0))
            (cp.symm (α_ray t)) (AtlasChart.field_mdifferentiable cp hcp (basisVec4 0) hp_t)
            (hfuture_e0 _ hy_t).1 (hfuture_e0 _ hy_t).2
        have hζ_pos_t : 0 < φ_ζ t := (hpair_all _ hy_t).2.2.2.1
        rw [div_le_iff₀ hζ_pos_t]
        linarith
      have hLHS_int : IntegrableOn (fun t : ℝ => |φ_ζ' t| / φ_ζ t) (Set.Ioc s τ₀) volume :=
        (((hφζ'_cont.mono hIcc_sub).abs.div (hφζ_c_Ioo.mono hIcc_sub) fun t ht =>
          ((hpair_all _ (hmem_ray t (hIcc_sub ht))).2.2.2.1).ne').integrableOn_compact
          isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
      have hRHS1 : IntegrableOn (fun t : ℝ => 2 * G_chr (α_ray t)) (Set.Ioc s τ₀) volume :=
        (hG_ray_int s hs).1.const_mul 2
      have hRHS2 : IntegrableOn (fun t : ℝ => S_tid.H_opt (φ_V t) * φ_ξ t) (Set.Ioc s τ₀) volume :=
        (hHopt_ray s hs).1
      have hRHS12 : IntegrableOn (fun t : ℝ => 2 * G_chr (α_ray t) + S_tid.H_opt (φ_V t) * φ_ξ t)
          (Set.Ioc s τ₀) volume := hRHS1.add hRHS2
      have hRHS3 : IntegrableOn ψ_U' (Set.Ioc s τ₀) volume :=
        (hψU'_cont.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
      have hint_le : (∫ t in Set.Ioc s τ₀, |φ_ζ' t| / φ_ζ t) ≤ M_ζ := by
        calc (∫ t in Set.Ioc s τ₀, |φ_ζ' t| / φ_ζ t)
            ≤ ∫ t in Set.Ioc s τ₀, (2 * G_chr (α_ray t) + S_tid.H_opt (φ_V t) * φ_ξ t + ψ_U' t) :=
              setIntegral_mono_on hLHS_int (hRHS12.add hRHS3) measurableSet_Ioc
                fun t ht => hpt_ζ t ⟨ht.1.le, ht.2⟩
          _ = (∫ t in Set.Ioc s τ₀, 2 * G_chr (α_ray t)) +
              (∫ t in Set.Ioc s τ₀, S_tid.H_opt (φ_V t) * φ_ξ t) +
              (∫ t in Set.Ioc s τ₀, ψ_U' t) := by
              rw [integral_add hRHS12 hRHS3, integral_add hRHS1 hRHS2]
          _ ≤ 2 * (N_chr : ℝ) + I_Hopt + S_tid.C_opt / U_lo := by
              have h1 : (∫ t in Set.Ioc s τ₀, 2 * G_chr (α_ray t)) ≤ 2 * (N_chr : ℝ) := by
                rw [integral_const_mul]
                exact mul_le_mul_of_nonneg_left (hG_ray_int s hs).2 zero_le_two
              linarith [h1, (hHopt_ray s hs).2, hψU_int_le]
      have hlr := log_ratio_bounds_of_deriv_on_Icc4 hs.2
        (fun t ht => (hpair_all _ (hmem_ray t (hIcc_sub ht))).2.2.2.1)
        (fun t ht => hφζ_deriv t (hIcc_sub ht))
        (hφζ'_cont.mono hIcc_sub) hint_le
      have hlo_init : ζ_i_lo ≤ φ_ζ τ₀ := isMinOn_iff.mp hζ_init_min y' hyK
      have hhi_init : φ_ζ τ₀ ≤ ζ_i_hi := isMaxOn_iff.mp hζ_init_max y' hyK
      refine ⟨?_, ?_⟩
      · exact (mul_le_mul_of_nonneg_right hlo_init (Real.exp_pos _).le).trans hlr.1
      · exact hlr.2.trans (mul_le_mul_of_nonneg_right hhi_init (Real.exp_pos _).le)
    -- Step 3B: Deduce U_lo ≤ φ_U s ≤ U_hi for all s ∈ Ioc 0 τ₀
    have hU_bounds_ray : ∀ s ∈ Set.Ioc (0 : ℝ) τ₀,
        U_lo ≤ φ_U s ∧ φ_U s ≤ φ_U τ₀ + ζ_max * τ₀ ∧ φ_U s ≤ U_hi := by
      intro s hs
      have hIcc_sub : Set.Icc s τ₀ ⊆ Set.Ioo (0 : ℝ) (2 * τ₀) :=
        fun t ht => ⟨lt_of_lt_of_le hs.1 ht.1, by linarith [ht.2, fc.hτ₀_pos]⟩
      have hlo_U : U_lo ≤ φ_U s := by
        have h1 : U_lo ≤ φ_U τ₀ := isMinOn_iff.mp hU_init_min y' hyK
        have h2 : φ_U τ₀ ≤ φ_U s :=
          hφU_anti.antitoneOn (hIcc_sub ⟨le_rfl, hs.2⟩) (hIcc_sub ⟨hs.2, le_rfl⟩) hs.2
        exact h1.trans h2
      have hftc_U : (∫ t in s..τ₀, -φ_ζ t) = φ_U τ₀ - φ_U s :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (by rw [Set.uIcc_of_le hs.2]; exact fun t ht => hφU_deriv t (hIcc_sub ht))
          (by apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hs.2]; exact (hφζ_c_Ioo.mono hIcc_sub).neg)
      rw [intervalIntegral.integral_of_le hs.2] at hftc_U
      have hdiff_U : φ_U s - φ_U τ₀ ≤ ζ_max * τ₀ := by
        have hneg_eq : φ_U s - φ_U τ₀ = ∫ t in Set.Ioc s τ₀, φ_ζ t := by
          have : -(∫ t in Set.Ioc s τ₀, -φ_ζ t) = ∫ t in Set.Ioc s τ₀, φ_ζ t := by
            rw [← integral_neg]; simp
          linarith [hftc_U, this]
        rw [hneg_eq]
        have hint_ζ : IntegrableOn φ_ζ (Set.Ioc s τ₀) volume :=
          ((hφζ_c_Ioo.mono hIcc_sub).integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
        calc (∫ t in Set.Ioc s τ₀, φ_ζ t)
            ≤ ∫ _t in Set.Ioc s τ₀, ζ_max :=
              setIntegral_mono_on hint_ζ (integrableOn_const (by simp)) measurableSet_Ioc
                fun t ht => (hζ_bounds_ray t ⟨lt_of_lt_of_le hs.1 ht.1.le, ht.2⟩).2
          _ = (τ₀ - s) * ζ_max := by
              rw [setIntegral_const, Real.volume_real_Ioc_of_le hs.2, smul_eq_mul]
          _ ≤ ζ_max * τ₀ := by nlinarith [hs.1, hζ_max_pos]
      have hhi_init : φ_U τ₀ ≤ U_i_hi := isMaxOn_iff.mp hU_init_max y' hyK
      exact ⟨hlo_U, by linarith, by dsimp [U_hi]; linarith⟩
    -- Step 3C: Solve the ξ log-derivative ODE on [s, τ₀] for all s ∈ Ioc 0 τ₀
    let φ_ξ' : ℝ → ℝ := fun t => -pderiv4 0 (fun z => ξ_ch z 0) (α_ray t)
    have hφξ_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) (2 * τ₀), HasDerivAt φ_ξ (φ_ξ' t) t := by
      intro t ht
      have hy_t := hmem_ray t ht
      have hdiff : DifferentiableAt ℝ (fun z => ξ_ch z 0) (α_ray t) :=
        (((hdV_sm_cp 0).mono hU_cp).differentiableOn (by simp)).differentiableAt (hU_open.mem_nhds hy_t)
      exact hasDerivAt_shifted_time hdiff
    have hφξ'_cont : ContinuousOn φ_ξ' (Set.Ioo (0 : ℝ) (2 * τ₀)) := by
      have hp_c : ContinuousOn (pderiv4 0 (fun z => ξ_ch z 0)) U_col := by
        unfold pderiv4
        have hfd : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ (fun z => ξ_ch z 0)) U_col :=
          ((hdV_sm_cp 0).mono hU_cp).fderiv_of_isOpen hU_open (by simp)
        exact ((ContinuousLinearMap.apply ℝ ℝ (basisVec4 0)).contDiff.comp_contDiffOn hfd).continuousOn
      exact (hp_c.comp hα_ray_sm.continuous.continuousOn hmem_ray).neg
    have hξ_bounds_ray : ∀ s ∈ Set.Ioc (0 : ℝ) τ₀, b_min ≤ φ_ξ s ∧ φ_ξ s ≤ b_max := by
      intro s hs
      have hIcc_sub : Set.Icc s τ₀ ⊆ Set.Ioo (0 : ℝ) (2 * τ₀) :=
        fun t ht => ⟨lt_of_lt_of_le hs.1 ht.1, by linarith [ht.2, fc.hτ₀_pos]⟩
      have hpt_ξ : ∀ t ∈ Set.Icc s τ₀,
          |φ_ξ' t| / φ_ξ t ≤ 2 * G_chr (α_ray t) + S_tid.H_opt (φ_V t) * φ_ξ t + S_tid.C_opt * ζ_max := by
        intro t ht
        have hy_t : α_ray t ∈ U_col := hmem_ray t (hIcc_sub ht)
        have hy_cp : α_ray t ∈ cp.target := hU_cp hy_t
        have hp_t : cp.symm (α_ray t) ∈ cp.source := cp.map_target hy_cp
        have hcp_pt : cp (cp.symm (α_ray t)) = α_ray t := cp.right_inv hy_cp
        have hpd := pderiv4_chart1Form_eq g.toPseudoRiemannianMetric D_lc hg_lc ht_lc cp hcp
          (mvfderiv I₄ S_tid.V_opt) hp_t 0 0
        rw [hcp_pt] at hpd
        have hchr_congr : ∀ k : Fin 4,
            christoffel4 (metricInChart4 g.toPseudoRiemannianMetric cp) (α_ray t) k 0 0 =
              christoffel4 g_chart (α_ray t) k 0 0 := fun k =>
          (christoffel4_eq_of_eqOn_open hU_open hg_eq_cp hy_t k 0 0).symm
        simp_rw [hchr_congr] at hpd
        have habs_pd : |φ_ξ' t| ≤
            |∑ k : Fin 4, christoffel4 g_chart (α_ray t) k 0 0 * ξ_ch (α_ray t) k| +
            |covDeriv1FormEval4 D_lc (mvfderiv I₄ S_tid.V_opt)
              (AtlasChart.field cp (basisVec4 0)) (AtlasChart.field cp (basisVec4 0))
              (cp.symm (α_ray t))| := by
          dsimp [φ_ξ', ξ_ch]
          rw [abs_neg, hpd]
          exact abs_add_le _ _
        have hchr_le : |∑ k : Fin 4, christoffel4 g_chart (α_ray t) k 0 0 * ξ_ch (α_ray t) k| ≤
            φ_ξ t * (2 * G_chr (α_ray t)) := by
          calc |∑ k : Fin 4, christoffel4 g_chart (α_ray t) k 0 0 * ξ_ch (α_ray t) k|
              ≤ ∑ k : Fin 4, |christoffel4 g_chart (α_ray t) k 0 0 * ξ_ch (α_ray t) k| :=
                Finset.abs_sum_le_sum_abs _ _
            _ = ∑ k : Fin 4, |christoffel4 g_chart (α_ray t) k 0 0| * |ξ_ch (α_ray t) k| := by
                refine Finset.sum_congr rfl fun k _ => abs_mul _ _
            _ ≤ ∑ k : Fin 4, |christoffel4 g_chart (α_ray t) k 0 0| * (2 * φ_ξ t) := by
                refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
                  (null_covector_abs_le_two_mul_zero4 (hG_inv_close _ hy_t)
                    (hpair_all _ hy_t).2.1 (hξ0_pos _ hy_t) k)
                  (abs_nonneg _)
            _ = φ_ξ t * (2 * G_chr (α_ray t)) := by
                rw [← Finset.sum_mul]; dsimp [G_chr]; ring
        have hcov_le : |covDeriv1FormEval4 D_lc (mvfderiv I₄ S_tid.V_opt)
            (AtlasChart.field cp (basisVec4 0)) (AtlasChart.field cp (basisVec4 0))
            (cp.symm (α_ray t))| ≤
            φ_ξ t * (S_tid.H_opt (φ_V t) * φ_ξ t + S_tid.C_opt * φ_ζ t) :=
          S_tid.hray_ode_V D_lc hg_lc ht_lc (AtlasChart.field cp (basisVec4 0))
            (cp.symm (α_ray t)) (AtlasChart.field_mdifferentiable cp hcp (basisVec4 0) hp_t)
            (hfuture_e0 _ hy_t).1 (hfuture_e0 _ hy_t).2
        have hξ_pos_t : 0 < φ_ξ t := hξ0_pos _ hy_t
        have hζ_le_t : φ_ζ t ≤ ζ_max := (hζ_bounds_ray t ⟨lt_of_lt_of_le hs.1 ht.1, ht.2⟩).2
        have hCζ : S_tid.C_opt * φ_ζ t ≤ S_tid.C_opt * ζ_max :=
          mul_le_mul_of_nonneg_left hζ_le_t S_tid.hC_opt_nn
        rw [div_le_iff₀ hξ_pos_t]
        nlinarith [habs_pd, hchr_le, hcov_le, hCζ, hξ_pos_t]
      have hLHS_int : IntegrableOn (fun t : ℝ => |φ_ξ' t| / φ_ξ t) (Set.Ioc s τ₀) volume :=
        (((hφξ'_cont.mono hIcc_sub).abs.div (hφξ_c_Ioo.mono hIcc_sub) fun t ht =>
          (hξ0_pos _ (hmem_ray t (hIcc_sub ht))).ne').integrableOn_compact
          isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
      have hRHS1 : IntegrableOn (fun t : ℝ => 2 * G_chr (α_ray t)) (Set.Ioc s τ₀) volume :=
        (hG_ray_int s hs).1.const_mul 2
      have hRHS2 : IntegrableOn (fun t : ℝ => S_tid.H_opt (φ_V t) * φ_ξ t) (Set.Ioc s τ₀) volume :=
        (hHopt_ray s hs).1
      have hRHS12 : IntegrableOn (fun t : ℝ => 2 * G_chr (α_ray t) + S_tid.H_opt (φ_V t) * φ_ξ t)
          (Set.Ioc s τ₀) volume := hRHS1.add hRHS2
      have hRHS3 : IntegrableOn (fun _t : ℝ => S_tid.C_opt * ζ_max) (Set.Ioc s τ₀) volume :=
        integrableOn_const (by simp)
      have hint_le : (∫ t in Set.Ioc s τ₀, |φ_ξ' t| / φ_ξ t) ≤ M_ξ := by
        calc (∫ t in Set.Ioc s τ₀, |φ_ξ' t| / φ_ξ t)
            ≤ ∫ t in Set.Ioc s τ₀,
                (2 * G_chr (α_ray t) + S_tid.H_opt (φ_V t) * φ_ξ t + S_tid.C_opt * ζ_max) :=
              setIntegral_mono_on hLHS_int (hRHS12.add hRHS3) measurableSet_Ioc
                fun t ht => hpt_ξ t ⟨ht.1.le, ht.2⟩
          _ = (∫ t in Set.Ioc s τ₀, 2 * G_chr (α_ray t)) +
              (∫ t in Set.Ioc s τ₀, S_tid.H_opt (φ_V t) * φ_ξ t) +
              (∫ _t in Set.Ioc s τ₀, S_tid.C_opt * ζ_max) := by
              rw [integral_add hRHS12 hRHS3, integral_add hRHS1 hRHS2]
          _ ≤ 2 * (N_chr : ℝ) + I_Hopt + S_tid.C_opt * ζ_max * τ₀ := by
              have h1 : (∫ t in Set.Ioc s τ₀, 2 * G_chr (α_ray t)) ≤ 2 * (N_chr : ℝ) := by
                rw [integral_const_mul]
                exact mul_le_mul_of_nonneg_left (hG_ray_int s hs).2 zero_le_two
              have h3 : (∫ _t in Set.Ioc s τ₀, S_tid.C_opt * ζ_max) ≤ S_tid.C_opt * ζ_max * τ₀ := by
                rw [setIntegral_const, Real.volume_real_Ioc_of_le hs.2, smul_eq_mul]
                have hCζ_nn : 0 ≤ S_tid.C_opt * ζ_max := mul_nonneg S_tid.hC_opt_nn hζ_max_pos.le
                nlinarith [hs.1, hCζ_nn]
              linarith [h1, (hHopt_ray s hs).2, h3]
      have hlr := log_ratio_bounds_of_deriv_on_Icc4 hs.2
        (fun t ht => hξ0_pos _ (hmem_ray t (hIcc_sub ht)))
        (fun t ht => hφξ_deriv t (hIcc_sub ht))
        (hφξ'_cont.mono hIcc_sub) hint_le
      have hlo_init : ξ_i_lo ≤ φ_ξ τ₀ := isMinOn_iff.mp hξ_init_min y' hyK
      have hhi_init : φ_ξ τ₀ ≤ ξ_i_hi := isMaxOn_iff.mp hξ_init_max y' hyK
      refine ⟨?_, ?_⟩
      · exact (mul_le_mul_of_nonneg_right hlo_init (Real.exp_pos _).le).trans hlr.1
      · exact hlr.2.trans (mul_le_mul_of_nonneg_right hhi_init (Real.exp_pos _).le)
    -- Step 3D: Algebraic boost bound q ≤ Q_max on Ioc 0 τ₀
    have hq_bounds_ray : ∀ s ∈ Set.Ioc (0 : ℝ) τ₀,
        (e₁_ch (α_ray s) 0 / ξ_ch (α_ray s) 0) ^ 2 +
          (e₂_ch (α_ray s) 0 / ξ_ch (α_ray s) 0) ^ 2 ≤ Q_max := by
      intro s hs
      have hy_s : α_ray s ∈ U_col := hmem_ray s ⟨hs.1, by linarith [hs.2, fc.hτ₀_pos]⟩
      have hq0 := (hpair_all _ hy_s).2.2.2.2
      have hU_mem : U_ch (α_ray s) ∈ Set.Icc U_lo U_hi :=
        ⟨(hU_bounds_ray s hs).1, (hU_bounds_ray s hs).2.2⟩
      have hlam_le_M : S_tid.lam_lapse (cp.symm (α_ray s)) ≤ M_lapse := by
        calc S_tid.lam_lapse (cp.symm (α_ray s))
            ≤ S_tid.Φ_lapse (U_ch (α_ray s)) := S_tid.hlam_le _
          _ ≤ S_tid.Φ_lapse u_lmax := isMaxOn_iff.mp hΦ_max _ hU_mem
          _ ≤ M_lapse := le_max_left _ _
      have hξ_s := hξ_bounds_ray s hs
      have hζ_s := hζ_bounds_ray s hs
      have hξ_pos_s : 0 < ξ_ch (α_ray s) 0 := lt_of_lt_of_le hb_min_pos hξ_s.1
      calc (e₁_ch (α_ray s) 0 / ξ_ch (α_ray s) 0) ^ 2 +
            (e₂_ch (α_ray s) 0 / ξ_ch (α_ray s) 0) ^ 2
          ≤ 2 * S_tid.lam_lapse (cp.symm (α_ray s)) * ζ_ch (α_ray s) 0 / ξ_ch (α_ray s) 0 := hq0
        _ ≤ 2 * M_lapse * ζ_max / ξ_ch (α_ray s) 0 := by
            apply div_le_div_of_nonneg_right _ hξ_pos_s.le
            have hlam_nn := (S_tid.hlam_pos (cp.symm (α_ray s))).le
            have hζ_nn := (lt_of_lt_of_le hζ_min_pos hζ_s.1).le
            exact mul_le_mul (mul_le_mul_of_nonneg_left hlam_le_M zero_le_two) hζ_s.2 hζ_nn
              (mul_nonneg zero_le_two hM_lapse_nn)
        _ ≤ 2 * M_lapse * ζ_max / b_min :=
            div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg zero_le_two hM_lapse_nn) hζ_max_pos.le)
              hb_min_pos hξ_s.1
    -- Step 3E: Future-boundary limit lim_{s ↓ 0} φ_V s = 0 via hfuture_complete + hgraph_exit
    have hV_near_zero : ∀ δ : ℝ, 0 < δ → ∃ s₁ ∈ Set.Ioc (0 : ℝ) τ₀, -δ < φ_V s₁ := by
      intro δ hδ
      by_contra hle_all
      push Not at hle_all
      let σ : ℝ → M := fun s => cp.symm (α_ray s)
      obtain ⟨hσ_sm_Ioo, hσ_vel_Ioo, hfield_neg⟩ := chartCurve_velocity_on_Ioo4 cp hcp hα_ray_sm
        (fun s hs => hU_cp (hmem_ray s hs))
      have hderiv_α : ∀ s : ℝ, deriv α_ray s = -basisVec4 0 := by
        intro s
        have hpath : HasDerivAt α_ray (-basisVec4 0) s := by
          have heq : α_ray =
              fun t : ℝ => joinTimeSpatial4 (f y' - s) y' + (t - s) • (-basisVec4 0) := by
            ext t a
            dsimp only [α_ray]
            have hts : f y' - t = (f y' - s) + (s - t) := by ring
            rw [hts, joinTimeSpatial4_add_time]
            simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
            ring
          rw [heq]
          simpa [one_smul] using
            (((hasDerivAt_id s).sub_const s).smul_const (-basisVec4 0)).const_add
              (joinTimeSpatial4 (f y' - s) y')
        exact hpath.deriv
      let C_spd : ℝ := b_max + ζ_max + 2 * Real.sqrt (Q_max + 1) * b_max
      have hσ_c1 : ContMDiffOn 𝓘(ℝ, ℝ) I₄ 1 σ (Set.Ioc 0 τ₀) := fun s hs =>
        ((hσ_sm_Ioo s ⟨hs.1, by linarith [hs.2, fc.hτ₀_pos]⟩).of_le (by simp)).contMDiffWithinAt
      have hV_cond : ∀ s ∈ Set.Ioc (0 : ℝ) τ₀,
          S_tid.V_opt (σ τ₀) ≤ S_tid.V_opt (σ s) ∧ S_tid.V_opt (σ s) ≤ -δ := by
        intro s hs
        refine ⟨?_, hle_all s hs⟩
        exact hφV_anti.antitoneOn ⟨hs.1, by linarith [hs.2, fc.hτ₀_pos]⟩
          ⟨fc.hτ₀_pos, by linarith [fc.hτ₀_pos]⟩ hs.2
      have hU_cond : ∀ s ∈ Set.Ioc (0 : ℝ) τ₀,
          S_tid.U_aff (σ τ₀) ≤ S_tid.U_aff (σ s) ∧
            S_tid.U_aff (σ s) ≤ S_tid.U_aff (σ τ₀) + C_spd * τ₀ := by
        intro s hs
        refine ⟨?_, ?_⟩
        · exact hφU_anti.antitoneOn ⟨hs.1, by linarith [hs.2, fc.hτ₀_pos]⟩
            ⟨fc.hτ₀_pos, by linarith [fc.hτ₀_pos]⟩ hs.2
        · have hbU := (hU_bounds_ray s hs).2.1
          have hC_ge : ζ_max ≤ C_spd := by
            dsimp [C_spd]
            have : 0 ≤ 2 * Real.sqrt (Q_max + 1) * b_max := by positivity
            linarith [hb_max_pos]
          nlinarith [fc.hτ₀_pos, hbU, hC_ge]
      have hspd_cond : ∀ s ∈ Set.Ioc (0 : ℝ) τ₀,
          |mvfderiv I₄ S_tid.V_opt (σ s) (curveVelocity4 σ s)| +
          |mvfderiv I₄ S_tid.U_aff (σ s) (curveVelocity4 σ s)| +
          |S_tid.e₁ (σ s) (curveVelocity4 σ s)| +
          |S_tid.e₂ (σ s) (curveVelocity4 σ s)| ≤ C_spd := by
        intro s hs
        have hs_Ioo : s ∈ Set.Ioo (0 : ℝ) (2 * τ₀) := ⟨hs.1, by linarith [hs.2, fc.hτ₀_pos]⟩
        have hσ_src : σ s ∈ cp.source := cp.map_target (hU_cp (hmem_ray s hs_Ioo))
        have hvel : curveVelocity4 σ s = -AtlasChart.field cp (basisVec4 0) (σ s) := by
          rw [hσ_vel_Ioo s hs_Ioo, hderiv_α s, hfield_neg (σ s) hσ_src (basisVec4 0)]
        rw [hvel, map_neg, map_neg, map_neg, map_neg, abs_neg, abs_neg, abs_neg, abs_neg]
        have h1 : |φ_ξ s| ≤ b_max := by
          rw [abs_of_pos (lt_of_lt_of_le hb_min_pos (hξ_bounds_ray s hs).1)]
          exact (hξ_bounds_ray s hs).2
        have h2 : |φ_ζ s| ≤ ζ_max := by
          rw [abs_of_pos (lt_of_lt_of_le hζ_min_pos (hζ_bounds_ray s hs).1)]
          exact (hζ_bounds_ray s hs).2
        have hq_s := hq_bounds_ray s hs
        have hξ_pos_s : 0 < φ_ξ s := lt_of_lt_of_le hb_min_pos (hξ_bounds_ray s hs).1
        have he1_bd : |e₁_ch (α_ray s) 0| ≤ Real.sqrt (Q_max + 1) * b_max := by
          have hsq : (e₁_ch (α_ray s) 0 / φ_ξ s) ^ 2 ≤ (Real.sqrt (Q_max + 1)) ^ 2 := by
            rw [Real.sq_sqrt (by linarith [hQ_max_nn])]
            nlinarith [sq_nonneg (e₂_ch (α_ray s) 0 / φ_ξ s), hq_s]
          have hrat := abs_le_of_sq_le4 (Real.sqrt_nonneg _) hsq
          rw [abs_div, abs_of_pos hξ_pos_s, div_le_iff₀ hξ_pos_s] at hrat
          exact hrat.trans (mul_le_mul_of_nonneg_left (hξ_bounds_ray s hs).2 (Real.sqrt_nonneg _))
        have he2_bd : |e₂_ch (α_ray s) 0| ≤ Real.sqrt (Q_max + 1) * b_max := by
          have hsq : (e₂_ch (α_ray s) 0 / φ_ξ s) ^ 2 ≤ (Real.sqrt (Q_max + 1)) ^ 2 := by
            rw [Real.sq_sqrt (by linarith [hQ_max_nn])]
            nlinarith [sq_nonneg (e₁_ch (α_ray s) 0 / φ_ξ s), hq_s]
          have hrat := abs_le_of_sq_le4 (Real.sqrt_nonneg _) hsq
          rw [abs_div, abs_of_pos hξ_pos_s, div_le_iff₀ hξ_pos_s] at hrat
          exact hrat.trans (mul_le_mul_of_nonneg_left (hξ_bounds_ray s hs).2 (Real.sqrt_nonneg _))
        dsimp [C_spd, φ_ξ, φ_ζ, ξ_ch, ζ_ch, e₁_ch, e₂_ch, σ] at h1 h2 he1_bd he2_bd ⊢
        linarith
      obtain ⟨x_lim, hx_lim⟩ := S_tid.hfuture_complete τ₀ C_spd δ fc.hτ₀_pos hδ σ
        hσ_c1 hV_cond hU_cond hspd_cond
      have hι_lim : Filter.Tendsto (ι ∘ σ) (𝓝[>] (0 : ℝ)) (𝓝 (ι x_lim)) :=
        h_w1p.toC0.smooth_emb.continuous.continuousAt.tendsto.comp hx_lim
      have hy_K_r : y' ∈ Metric.closedBall (0 : Vec3) r :=
        Metric.closedBall_subset_closedBall (by linarith [fc.hr_pos]) hyK
      have hexit := fc.hgraph_exit y' hy_K_r
      have hα0_eq : α_ray 0 = joinTimeSpatial4 (f y') y' := by simp [α_ray]
      have hα0_tgt : α_ray 0 ∈ c.target := fc.hball_target (by rw [hα0_eq]; exact hexit.1)
      have hc_lim : Filter.Tendsto (fun s => c.symm (α_ray s)) (𝓝[>] (0 : ℝ))
          (𝓝 (c.symm (joinTimeSpatial4 (f y') y'))) := by
        rw [← hα0_eq]
        have hcs : ContinuousAt c.symm (α_ray 0) :=
          c.continuousOn_symm.continuousAt (c.open_target.mem_nhds hα0_tgt)
        exact (hcs.tendsto.comp hα_ray_sm.continuous.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
      have hev_eq : (ι ∘ σ) =ᶠ[𝓝[>] (0 : ℝ)] (fun s => c.symm (α_ray s)) := by
        filter_upwards [Ioo_mem_nhdsGT fc.hτ₀_pos] with s hs
        exact pullbackChart4_symm_ι h_w1p.toC0 c fc.hc_atlas fc.x_def
          (hU_cp (hmem_ray s ⟨hs.1, by linarith [hs.2, fc.hτ₀_pos]⟩))
      have heq_pt : ι x_lim = c.symm (joinTimeSpatial4 (f y') y') :=
        tendsto_nhds_unique_of_eventuallyEq hι_lim hc_lim hev_eq
      exact hexit.2 ⟨x_lim, heq_pt⟩
    -- Deduce φ_V τ₀ ≤ -b_min * τ₀ and ∀ τ ∈ Ioo 0 τ₀, -b_max * τ ≤ φ_V τ
    have hV_τ₀_le : φ_V τ₀ ≤ -b_min * τ₀ := by
      apply le_of_forall_pos_lt_add
      intro ε hε
      let s_ε : ℝ := min (τ₀ / 2) (ε / (2 * b_min))
      have hs_ε_pos : 0 < s_ε := lt_min (half_pos fc.hτ₀_pos) (div_pos hε (by positivity))
      have hs_ε_lt : s_ε < τ₀ := (min_le_left _ _).trans_lt (by linarith [fc.hτ₀_pos])
      have hs_ε_Ioo : s_ε ∈ Set.Ioo (0 : ℝ) (2 * τ₀) := ⟨hs_ε_pos, by linarith [fc.hτ₀_pos]⟩
      have hV_neg : φ_V s_ε < 0 := (S_tid.hV_range _).2
      obtain ⟨s₁, hs₁, hs₁_gt⟩ := hV_near_zero (-φ_V s_ε) (by linarith)
      rw [neg_neg] at hs₁_gt
      have hs₁_lt_ε : s₁ < s_ε := by
        by_contra hge
        push Not at hge
        have hle_V := hφV_anti.antitoneOn hs_ε_Ioo
          ⟨hs₁.1, by linarith [hs₁.2, fc.hτ₀_pos]⟩ hge
        linarith
      have hs₁_le_τ₀ : s₁ ≤ τ₀ := hs₁.2
      have hIcc_sub : Set.Icc s₁ τ₀ ⊆ Set.Ioo (0 : ℝ) (2 * τ₀) :=
        fun t ht => ⟨lt_of_lt_of_le hs₁.1 ht.1, by linarith [ht.2, fc.hτ₀_pos]⟩
      have hftc_V : (∫ t in s₁..τ₀, -φ_ξ t) = φ_V τ₀ - φ_V s₁ :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (by rw [Set.uIcc_of_le hs₁_le_τ₀]; exact fun t ht => hφV_deriv t (hIcc_sub ht))
          (by apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hs₁_le_τ₀]; exact (hφξ_c_Ioo.mono hIcc_sub).neg)
      rw [intervalIntegral.integral_of_le hs₁_le_τ₀] at hftc_V
      have hdiff_ge : b_min * (τ₀ - s₁) ≤ φ_V s₁ - φ_V τ₀ := by
        have hneg_eq : φ_V s₁ - φ_V τ₀ = ∫ t in Set.Ioc s₁ τ₀, φ_ξ t := by
          have : -(∫ t in Set.Ioc s₁ τ₀, -φ_ξ t) = ∫ t in Set.Ioc s₁ τ₀, φ_ξ t := by
            rw [← integral_neg]; simp
          linarith [hftc_V, this]
        rw [hneg_eq]
        have hint_ξ : IntegrableOn φ_ξ (Set.Ioc s₁ τ₀) volume :=
          ((hφξ_c_Ioo.mono hIcc_sub).integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
        calc b_min * (τ₀ - s₁)
            = ∫ _t in Set.Ioc s₁ τ₀, b_min := by
              rw [setIntegral_const, Real.volume_real_Ioc_of_le hs₁_le_τ₀, smul_eq_mul, mul_comm]
          _ ≤ ∫ t in Set.Ioc s₁ τ₀, φ_ξ t :=
              setIntegral_mono_on (integrableOn_const (by simp)) hint_ξ measurableSet_Ioc
                fun t ht => (hξ_bounds_ray t ⟨lt_of_lt_of_le hs₁.1 ht.1.le, ht.2⟩).1
      have hV_s₁_neg : φ_V s₁ < 0 := (S_tid.hV_range _).2
      have hs_ε_bd : b_min * s_ε ≤ ε / 2 := by
        have : s_ε ≤ ε / (2 * b_min) := min_le_right _ _
        calc b_min * s_ε ≤ b_min * (ε / (2 * b_min)) := mul_le_mul_of_nonneg_left this hb_min_pos.le
          _ = ε / 2 := by field_simp [hb_min_pos.ne']
      nlinarith [hs₁_lt_ε, hb_min_pos, hdiff_ge, hV_s₁_neg, hs_ε_bd, hε]
    have hV_τ_ge : ∀ τ ∈ Set.Ioo (0 : ℝ) τ₀, -b_max * τ ≤ φ_V τ := by
      intro τ hτ
      apply le_of_forall_pos_lt_add
      intro ε hε
      obtain ⟨s₁, hs₁, hs₁_gt⟩ := hV_near_zero (ε / 2) (half_pos hε)
      let s₂ : ℝ := min s₁ τ
      have hs₂_pos : 0 < s₂ := lt_min hs₁.1 hτ.1
      have hs₂_le_τ : s₂ ≤ τ := min_le_right _ _
      have hs₂_le_s₁ : s₂ ≤ s₁ := min_le_left _ _
      have hs₂_gt : -(ε / 2) < φ_V s₂ :=
        lt_of_lt_of_le hs₁_gt (hφV_anti.antitoneOn
          ⟨hs₂_pos, by linarith [hs₂_le_τ, hτ.2, fc.hτ₀_pos]⟩
          ⟨hs₁.1, by linarith [hs₁.2, fc.hτ₀_pos]⟩ hs₂_le_s₁)
      have hIcc_sub : Set.Icc s₂ τ ⊆ Set.Ioo (0 : ℝ) (2 * τ₀) :=
        fun t ht => ⟨lt_of_lt_of_le hs₂_pos ht.1, by linarith [ht.2, hτ.2, fc.hτ₀_pos]⟩
      have hftc_V : (∫ t in s₂..τ, -φ_ξ t) = φ_V τ - φ_V s₂ :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (by rw [Set.uIcc_of_le hs₂_le_τ]; exact fun t ht => hφV_deriv t (hIcc_sub ht))
          (by apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hs₂_le_τ]; exact (hφξ_c_Ioo.mono hIcc_sub).neg)
      rw [intervalIntegral.integral_of_le hs₂_le_τ] at hftc_V
      have hdiff_le : φ_V s₂ - φ_V τ ≤ b_max * (τ - s₂) := by
        have hneg_eq : φ_V s₂ - φ_V τ = ∫ t in Set.Ioc s₂ τ, φ_ξ t := by
          have : -(∫ t in Set.Ioc s₂ τ, -φ_ξ t) = ∫ t in Set.Ioc s₂ τ, φ_ξ t := by
            rw [← integral_neg]; simp
          linarith [hftc_V, this]
        rw [hneg_eq]
        have hint_ξ : IntegrableOn φ_ξ (Set.Ioc s₂ τ) volume :=
          ((hφξ_c_Ioo.mono hIcc_sub).integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
        calc (∫ t in Set.Ioc s₂ τ, φ_ξ t)
            ≤ ∫ _t in Set.Ioc s₂ τ, b_max :=
              setIntegral_mono_on hint_ξ (integrableOn_const (by simp)) measurableSet_Ioc
                fun t ht => (hξ_bounds_ray t ⟨lt_of_lt_of_le hs₂_pos ht.1.le, ht.2.trans hτ.2.le⟩).2
          _ = b_max * (τ - s₂) := by
              rw [setIntegral_const, Real.volume_real_Ioc_of_le hs₂_le_τ, smul_eq_mul, mul_comm]
      nlinarith [hs₂_pos, hb_max_pos, hs₂_gt, hdiff_le, hε]
    refine ⟨fun s hs => ?_, hV_τ₀_le, hV_τ_ge⟩
    exact ⟨(hξ_bounds_ray s hs).1, (hξ_bounds_ray s hs).2,
      (hζ_bounds_ray s hs).1, (hζ_bounds_ray s hs).2,
      (hU_bounds_ray s hs).1, (hU_bounds_ray s hs).2.2,
      hq_bounds_ray s hs⟩
  -- Deduce b_min * τ₀ < S_tid.V_max from any witness y'_0 ∈ E_good (since 0 < volume E_good)
  have hE_nonempty : E_good.Nonempty := nonempty_of_measure_ne_zero hN_pos.ne'
  obtain ⟨y'₀, hy'₀⟩ := hE_nonempty
  have hbτ_lt_Vmax : b_min * τ₀ < S_tid.V_max := by
    have h1 := (hray_all y'₀ hy'₀).2.1
    have h2 := (S_tid.hV_range (cp.symm (joinTimeSpatial4 (f y'₀ - τ₀) y'₀))).1
    dsimp [V_ch] at h1
    linarith
  exact ⟨E_good, b_min, b_max, ζ_min, ζ_max, U_lo, U_hi, Q_max,
    hE_meas, hE_sub_K, hN_pos, hE_fin, hb_min_pos, hbb_le, hζ_min_pos, hζ_le,
    hU_lo_pos, hU_le, hQ_max_nn, hbτ_lt_Vmax,
    fun y' hy' => (hray_all y' hy').1,
    fun y' hy' => (hray_all y' hy').2⟩

/-! ## Section 4: Main Theorem 2 — Intrinsic Curvature Obstruction to `C⁰ ∩ W^{1,p}_{loc}` Extensions -/

/-- Rescaling `L^p(0, τ₁)` to `L^p(0, b_max * τ₁)`: if a nonnegative continuous function `J` on
`(0, b_max * τ₁)` satisfies `MemLp (fun τ => J (b_max * τ)) (ofReal p) (volume.restrict (Ioo 0 τ₁))`
(`1 ≤ p`, `0 < b_max`, `0 < τ₁`), then `MemLp J (ofReal p) (volume.restrict (Ioo 0 (b_max * τ₁)))`. -/
lemma memLp_rescale_Ioo4
    {J : ℝ → ℝ} {b_max τ₁ p : ℝ}
    (hb_max : 0 < b_max) (_hτ₁ : 0 < τ₁) (hp1 : 1 ≤ p)
    (hJ_cont : ContinuousOn J (Set.Ioo 0 (b_max * τ₁)))
    (hJ_nn : ∀ σ ∈ Set.Ioo 0 (b_max * τ₁), 0 ≤ J σ)
    (hJ_pull : MemLp (fun τ : ℝ => J (b_max * τ)) (ENNReal.ofReal p)
      (volume.restrict (Set.Ioo 0 τ₁))) :
    MemLp J (ENNReal.ofReal p) (volume.restrict (Set.Ioo 0 (b_max * τ₁))) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hJ_aes : AEStronglyMeasurable J (volume.restrict (Set.Ioo 0 (b_max * τ₁))) :=
    hJ_cont.aestronglyMeasurable measurableSet_Ioo
  have hJp_aes : AEStronglyMeasurable (fun τ : ℝ => J (b_max * τ))
      (volume.restrict (Set.Ioo 0 τ₁)) := by
    refine (hJ_cont.comp (continuous_const.mul continuous_id).continuousOn ?_).aestronglyMeasurable
      measurableSet_Ioo
    intro τ hτ
    exact ⟨mul_pos hb_max hτ.1, mul_lt_mul_of_pos_left hτ.2 hb_max⟩
  have hpull_lt : (∫⁻ τ in Set.Ioo 0 τ₁, ‖J (b_max * τ)‖ₑ ^ p) < ⊤ := by
    have h := hJ_pull
    rwa [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp0 hp_top hJp_aes,
      ENNReal.toReal_ofReal hp_pos.le] at h
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp0 hp_top hJ_aes,
    ENNReal.toReal_ofReal hp_pos.le]
  let φ_lin : ℝ → ℝ := fun τ => b_max * τ
  have hφ_deriv : ∀ τ ∈ Set.Ioo 0 τ₁, HasDerivWithinAt φ_lin b_max (Set.Ioo 0 τ₁) τ :=
    fun τ _ => (by simpa using (hasDerivAt_id τ).const_mul b_max : HasDerivAt φ_lin b_max τ).hasDerivWithinAt
  have hφ_inj : Set.InjOn φ_lin (Set.Ioo 0 τ₁) := fun x _ y _ hxy =>
    mul_left_cancel₀ hb_max.ne' hxy
  have himg_eq : φ_lin '' Set.Ioo 0 τ₁ = Set.Ioo 0 (b_max * τ₁) := by
    ext σ
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      exact ⟨mul_pos hb_max hτ.1, mul_lt_mul_of_pos_left hτ.2 hb_max⟩
    · intro hσ
      refine ⟨σ / b_max, ⟨div_pos hσ.1 hb_max,
        (div_lt_iff₀ hb_max).mpr (by rw [mul_comm]; exact hσ.2)⟩, ?_⟩
      dsimp [φ_lin]; exact mul_div_cancel₀ σ hb_max.ne'
  have hcov := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hφ_deriv hφ_inj
    (fun σ => ‖J σ‖ₑ ^ p)
  rw [himg_eq] at hcov
  have hpull_eq : (∫⁻ τ in Set.Ioo 0 τ₁, ENNReal.ofReal |b_max| * ‖J (φ_lin τ)‖ₑ ^ p) =
      ENNReal.ofReal b_max * ∫⁻ τ in Set.Ioo 0 τ₁, ‖J (b_max * τ)‖ₑ ^ p := by
    rw [abs_of_pos hb_max, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have _ := hJ_nn
  rw [hcov, hpull_eq]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hpull_lt

set_option maxHeartbeats 1200000 in
/-- Conjugate-exponent `L^{p/(p-1)}(U_col)` regularity of all partial derivatives
`pderiv4 e (auxWindowedBoostTestArray4 ...)` (`2 ≤ p < ∞`, `p.HolderConjugate q_conj`). -/
lemma memLp_pderiv4_auxWindowedBoostTestArray4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g} {p q_conj : ℝ}
    (S_tid : IntrinsicDoubleNullTidalStructure4 g T q_conj)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (hp2 : 2 ≤ p) (hpq : p.HolderConjugate q_conj)
    (h_w1p : IsProperC0W1pLocExtension4 g p g_ext ι)
    {p_ext : M_ext} (fc : FirstExitGraphChart4 g T g_ext ι p_ext)
    {b_min b_max ζ_min ζ_max U_lo U_hi : ℝ}
    (hb_min : 0 < b_min) (hbb : b_min ≤ b_max)
    (hζ_min : 0 < ζ_min) (hζζ : ζ_min ≤ ζ_max)
    (hU_lo : 0 < U_lo) (hUU : U_lo ≤ U_hi) :
    let cp := pullbackChart4 h_w1p.toC0 fc.c fc.hc_atlas fc.x_def
    let U_ch : Vec4 → ℝ := fun y => S_tid.U_aff (cp.symm y)
    let ξ_ch : Vec4 → Fin 4 → ℝ := fun y μ =>
      mvfderiv I₄ S_tid.V_opt (cp.symm y) (AtlasChart.field cp (basisVec4 μ) (cp.symm y))
    let ζ_ch : Vec4 → Fin 4 → ℝ := fun y μ =>
      mvfderiv I₄ S_tid.U_aff (cp.symm y) (AtlasChart.field cp (basisVec4 μ) (cp.symm y))
    let e₁_ch : Vec4 → Fin 4 → ℝ := fun y μ =>
      S_tid.e₁ (cp.symm y) (AtlasChart.field cp (basisVec4 μ) (cp.symm y))
    let e₂_ch : Vec4 → Fin 4 → ℝ := fun y μ =>
      S_tid.e₂ (cp.symm y) (AtlasChart.field cp (basisVec4 μ) (cp.symm y))
    ∀ e a b c d : Fin 4,
      MemLp (pderiv4 e (fun y => auxWindowedBoostTestArray4 b_min b_max ζ_min ζ_max U_lo U_hi
          U_ch ζ_ch ξ_ch e₁_ch e₂_ch y a b c d))
        (ENNReal.ofReal q_conj)
        (volume.restrict (underGraphCollar4 fc.f fc.r (2 * fc.τ₀))) := by
  let c := fc.c
  let f := fc.f
  let r := fc.r
  let τ₀ := fc.τ₀
  let cp := pullbackChart4 h_w1p.toC0 c fc.hc_atlas fc.x_def
  have hcp : cp ∈ IsManifold.maximalAtlas I₄ ∞ M :=
    pullbackChart4_mem_maximalAtlas h_w1p.toC0 c fc.hc_atlas fc.x_def
  obtain ⟨D_lc, hg_lc, ht_lc⟩ := AtlasConnection.existsCompatibleTorsionFree g.toPseudoRiemannianMetric
  let U_col := underGraphCollar4 f r (2 * τ₀)
  let K_col := closedUnderGraphCollar4 f r (2 * τ₀)
  have hU_open : IsOpen U_col := isOpen_underGraphCollar4 fc.hf_lip.continuous r (2 * τ₀)
  have hUK : U_col ⊆ K_col := underGraphCollar4_subset_closed f r (2 * τ₀)
  have hK_comp : IsCompact K_col := isCompact_closedUnderGraphCollar4 fc.hf_lip.continuous r (2 * τ₀)
  have hU_ball : U_col ⊆ Metric.ball (0 : Vec4) fc.R₀ := hUK.trans fc.hK_ball
  have hU_cp : U_col ⊆ cp.target := fun y hy => ⟨fc.hball_target (hU_ball hy), fc.hU_range hy⟩
  let : IsFiniteMeasure (volume.restrict U_col) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_of_le_of_lt (measure_mono hUK) hK_comp.measure_lt_top⟩
  let g_chart : Sym2Field4 := cMetricInChart4 g_ext c
  have hg_eq_cp : ∀ y ∈ U_col, g_chart y = metricInChart4 g.toPseudoRiemannianMetric cp y :=
    fun y hy => cMetricInChart4_eq_metricInChart4_pullback h_w1p.toC0 c fc.hc_atlas fc.x_def (hU_cp hy)
  have hg_smooth : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => g_chart y μ ν) U_col :=
    fun μ ν => cMetricInChart4_contDiffOn_range h_w1p.toC0 c fc.hc_atlas fc.x_def hU_open hU_cp μ ν
  obtain ⟨hV_sc, hdV_pderiv, hdV_sm_cp⟩ := contDiffOn_chartScalar_and_mvfderiv4 S_tid.hV_smooth cp hcp
  obtain ⟨hU_sc, hdU_pderiv, hdU_sm_cp⟩ := contDiffOn_chartScalar_and_mvfderiv4 S_tid.hU_smooth cp hcp
  let V_ch : Vec4 → ℝ := fun y => S_tid.V_opt (cp.symm y)
  let U_ch : Vec4 → ℝ := fun y => S_tid.U_aff (cp.symm y)
  let w_ch : Vec4 → Fin 4 → ℝ := fun y μ =>
    S_tid.w₀ (cp.symm y) (AtlasChart.field cp (basisVec4 μ) (cp.symm y))
  let ξ_ch : Vec4 → Fin 4 → ℝ := fun y μ =>
    mvfderiv I₄ S_tid.V_opt (cp.symm y) (AtlasChart.field cp (basisVec4 μ) (cp.symm y))
  let ζ_ch : Vec4 → Fin 4 → ℝ := fun y μ =>
    mvfderiv I₄ S_tid.U_aff (cp.symm y) (AtlasChart.field cp (basisVec4 μ) (cp.symm y))
  let e₁_ch : Vec4 → Fin 4 → ℝ := fun y μ =>
    S_tid.e₁ (cp.symm y) (AtlasChart.field cp (basisVec4 μ) (cp.symm y))
  let e₂_ch : Vec4 → Fin 4 → ℝ := fun y μ =>
    S_tid.e₂ (cp.symm y) (AtlasChart.field cp (basisVec4 μ) (cp.symm y))
  have he₁_sm_cp : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => e₁_ch y μ) cp.target :=
    contDiffOn_chart1Form4 S_tid.he₁_smooth cp hcp
  have he₂_sm_cp : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => e₂_ch y μ) cp.target :=
    contDiffOn_chart1Form4 S_tid.he₂_smooth cp hcp
  have hG_decomp : ∀ y ∈ U_col, ∀ i j : Fin 4,
      g_chart y i j =
        w_ch y i * ξ_ch y j + ξ_ch y i * w_ch y j + e₁_ch y i * e₁_ch y j + e₂_ch y i * e₂_ch y j := by
    intro y hy i j; rw [hg_eq_cp y hy]; unfold metricInChart4; exact S_tid.hmetric_decomp (cp.symm y) _ _
  have hG_inv_symm : ∀ y ∈ U_col, (g_chart y)⁻¹.IsSymm := fun y _ =>
    (Matrix.IsSymm.ext fun i j => cMetricInChart4_symm g_ext c y j i).inv
  have hG_inv_close : ∀ y ∈ U_col, ∀ i j : Fin 4, |(g_chart y)⁻¹ i j - minkowskiInvMat4 i j| ≤ 1 / 500 :=
    fun y hy => fc.hMinv_near y (hU_ball hy)
  have hG_det : ∀ y ∈ U_col, (g_chart y).det ≠ 0 := fun y hy => fc.hM_det y (hU_ball hy)
  have hG00_bounds : ∀ y ∈ U_col, (-2 : ℝ) ≤ g_chart y 0 0 ∧ g_chart y 0 0 < 0 := by
    intro y hy
    have h0 := abs_le.mp (fc.hM_near y (hU_ball hy) 0 0)
    have hm : minkowskiInvMat4 0 0 = -1 := by simp [minkowskiInvMat4]
    exact ⟨by linarith, by linarith⟩
  have hfuture_e0 : ∀ y ∈ U_col,
      g.form (cp.symm y) (AtlasChart.field cp (basisVec4 0) (cp.symm y))
        (AtlasChart.field cp (basisVec4 0) (cp.symm y)) < 0 ∧
      g.form (cp.symm y) (T.vec (cp.symm y))
        (AtlasChart.field cp (basisVec4 0) (cp.symm y)) < 0 := by
    intro y hy
    have hy_cp : y ∈ cp.target := hU_cp hy
    have hx_src : cp.symm y ∈ cp.source := cp.map_target hy_cp
    have hιx : ι (cp.symm y) = c.symm y := pullbackChart4_symm_ι h_w1p.toC0 c fc.hc_atlas fc.x_def hy_cp
    have hc_ιx : c (ι (cp.symm y)) = y := by rw [hιx, c.right_inv hy_cp.1]
    have hι_src : ι (cp.symm y) ∈ c.source := by rw [hιx]; exact c.map_target hy_cp.1
    refine ⟨?_, ?_⟩
    · have heq : g.form (cp.symm y) (AtlasChart.field cp (basisVec4 0) (cp.symm y))
          (AtlasChart.field cp (basisVec4 0) (cp.symm y)) = g_chart y 0 0 := by
        rw [hg_eq_cp y hy]; rfl
      rw [heq]; exact (hG00_bounds y hy).2
    · have hpush := mfderiv_ι_field_pullbackChart4 h_w1p.toC0 c fc.hc_atlas fc.x_def hx_src (basisVec4 0)
      rw [← h_w1p.toC0.isometry (cp.symm y), hpush]
      exact fc.hT_collar (cp.symm y) hι_src (by rwa [hc_ιx])
  have hξ0_pos : ∀ y ∈ U_col, 0 < ξ_ch y 0 := fun y hy =>
    S_tid.hdV_pos_on_future (cp.symm y) _ (hfuture_e0 y hy).1 (hfuture_e0 y hy).2
  have hζ_null_pos : ∀ y ∈ U_col, covectorPair4 (g_chart y)⁻¹ (ζ_ch y) (ζ_ch y) = 0 ∧ 0 < ζ_ch y 0 := by
    intro y hy
    have hp7 := coframe_inv_covectorPair4 (hG_decomp y hy) (hG_det y hy)
    have hcol := collinear_null_and_boost_le4 (e₁ := e₁_ch y) (e₂ := e₂_ch y)
      (S_tid.hlam_pos (cp.symm y))
      (fun k => S_tid.hw₀_collinear (cp.symm y) _) hp7.1
      (by rw [hG_decomp y hy 0 0]; dsimp [w_ch]; ring) (hG00_bounds y hy).2 (hξ0_pos y hy)
    exact ⟨hcol.1, hcol.2.1⟩
  -- Conjugate exponent range: 1 < q_conj ≤ 2 ≤ p
  obtain ⟨hp_gt1, hinv_pq⟩ := Real.holderConjugate_iff.mp hpq
  have hq_pos : 0 < q_conj := by
    have hp_inv_lt : p⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_gt1
    exact inv_pos.mp (by linarith)
  have hrel_pq : q_conj + p = p * q_conj := by
    have hp_ne : p ≠ 0 := by linarith
    field_simp [hp_ne, hq_pos.ne'] at hinv_pq
    linarith
  have hq_gt1 : 1 < q_conj := by nlinarith [hp_gt1, hrel_pq]
  have hq_le2 : q_conj ≤ 2 := by nlinarith [hp2, hrel_pq]
  have hq_le_p : q_conj ≤ p := hq_le2.trans hp2
  -- Christoffel L^p(U_col) ⊆ L^{q_conj}(U_col)
  obtain ⟨D_w, hD_lp_K, hD_weak⟩ := h_w1p.weak_w1p c fc.hc_atlas
  have hK_target : K_col ⊆ c.target := fc.hK_ball.trans fc.hball_target
  have hdg_lp : ∀ σ μ ν : Fin 4,
      MemLp (pderiv4 σ (fun z => g_chart z μ ν)) (ENNReal.ofReal p) (volume.restrict U_col) := by
    intro σ μ ν
    have hD_U : MemLp (D_w σ μ ν) (ENNReal.ofReal p) (volume.restrict U_col) :=
      (hD_lp_K K_col hK_comp hK_target σ μ ν).mono_measure (Measure.restrict_mono hUK le_rfl)
    have hae := weakDeriv_ae_eq_pderiv4_on_open σ hU_open (hUK.trans hK_target)
      ((hg_smooth μ ν).of_le (by simp))
      (fun K hKc hKU => by
        let : IsFiniteMeasure (volume.restrict K) := ⟨by simp [hKc.measure_lt_top]⟩
        exact ((hD_lp_K K_col hK_comp hK_target σ μ ν).mono_measure
          (Measure.restrict_mono (hKU.trans hUK) le_rfl)).integrable
          (by rw [ENNReal.one_le_ofReal]; exact h_w1p.one_le_p))
      (fun φ hφ1 hφ2 hφ3 => hD_weak φ hφ1 hφ2 hφ3 σ μ ν)
    refine (memLp_congr_ae ?_).mp hD_U
    rw [EventuallyEq, ae_restrict_iff' hU_open.measurableSet]
    exact hae
  have hchris_lq : ∀ lam u v : Fin 4,
      MemLp (fun z => |christoffel4 g_chart z lam u v|) (ENNReal.ofReal q_conj)
        (volume.restrict U_col) := by
    intro lam u v
    have hsum_lp : MemLp
        (fun z => ∑ σ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          ‖pderiv4 σ (fun w => g_chart w μ ν) z‖)
        (ENNReal.ofReal p) (volume.restrict U_col) :=
      memLp_finsetSum Finset.univ fun σ _ =>
        memLp_finsetSum Finset.univ fun μ _ =>
          memLp_finsetSum Finset.univ fun ν _ => (hdg_lp σ μ ν).norm
    have hm : AEStronglyMeasurable (fun z => christoffel4 g_chart z lam u v) (volume.restrict U_col) :=
      (contDiffOn_christoffel4 hU_open hg_smooth hG_det lam u v).continuousOn.aestronglyMeasurable
        hU_open.measurableSet
    have hinv2 : ∀ y ∈ U_col, ∀ a b : Fin 4, |(g_chart y)⁻¹ a b| ≤ 2 := by
      intro y hy a b
      have hc := fc.hMinv_near y (hU_ball hy) a b
      have hm0 : |minkowskiInvMat4 a b| ≤ 1 := by fin_cases a <;> fin_cases b <;> simp [minkowskiInvMat4]
      linarith [abs_sub_abs_le_abs_sub ((g_chart y)⁻¹ a b) (minkowskiInvMat4 a b)]
    have hlp : MemLp (fun z => christoffel4 g_chart z lam u v) (ENNReal.ofReal p)
        (volume.restrict U_col) := by
      refine (hsum_lp.const_mul 3).mono' hm ?_
      filter_upwards [ae_restrict_mem hU_open.measurableSet] with z hz
      simpa only [Real.norm_eq_abs] using abs_christoffel4_le_sum_pderiv4 (hinv2 z hz) lam u v
    exact (hlp.mono_exponent (ENNReal.ofReal_le_ofReal hq_le_p)).norm
  -- Optical pullback of H_conn ∈ L^{q_conj}(-V_max, 0)
  have hHconn_lq : MemLp (fun y : Vec4 => if b_min / 2 ≤ ξ_ch y 0 then S_tid.H_conn (V_ch y) else 0)
      (ENNReal.ofReal q_conj) (volume.restrict U_col) := by
    have hV_c1 : ContDiffOn ℝ 1 V_ch U_col := ((hV_sc.mono hU_cp).of_le (by simp))
    have hξ0_cont : ContinuousOn (fun y => ξ_ch y 0) U_col := (hdV_sm_cp 0).continuousOn.mono hU_cp
    exact memLp_indicator_optical_pullback4 fc.hf_lip fc.hr_pos fc.hτ₀_pos
      (half_pos hb_min) hq_gt1.le hV_c1
      (fun y _ => S_tid.hV_range (cp.symm y)) hξ0_cont hξ0_pos
      (fun y hy => (hdV_pderiv y (hU_cp hy) 0).symm)
      S_tid.hH_conn_meas S_tid.hH_conn_nn S_tid.hH_conn_lq
  -- Pointwise derivative bound from abs_pderiv4_auxWindowedBoostTestArray4_le + hconn_band
  obtain ⟨C_aux, hC_aux_nn, hC_aux⟩ := abs_pderiv4_auxWindowedBoostTestArray4_le hU_open
    hb_min hbb hζ_min hζζ hU_lo hUU hξ0_pos (hU_sc.mono hU_cp)
    (fun y hy e => (hdU_pderiv y (hU_cp hy) e).symm)
    (fun μ => (hdU_sm_cp μ).mono hU_cp)
    (fun μ => (hdV_sm_cp μ).mono hU_cp)
    (fun μ => (he₁_sm_cp μ).mono hU_cp)
    (fun μ => (he₂_sm_cp μ).mono hU_cp)
    hG_inv_symm hG_inv_close hG_decomp
    (fun y hy => (hG00_bounds y hy).1) (fun y hy => (hG00_bounds y hy).2) hG_det
  have hU_band_le : U_lo / 2 ≤ 2 * U_hi := by linarith [hU_lo, hUU]
  obtain ⟨C_band, hC_band_nn, hC_band⟩ := S_tid.hconn_band (U_lo / 2) (2 * U_hi)
    (half_pos hU_lo) hU_band_le
  have hb_max_pos : 0 < b_max := lt_of_lt_of_le hb_min hbb
  let M_ξ : ℝ := 1 + (b_min / 2)⁻¹ + 2 * b_max
  have hM_ξ_pos : 0 < M_ξ := by dsimp [M_ξ]; positivity
  have hζ_max_pos : 0 < ζ_max := lt_of_lt_of_le hζ_min hζζ
  let C_N : ℝ := 10 * M_ξ + 4 * ζ_max + 1
  have hC_N_pos : 0 < C_N := by dsimp [C_N]; linarith [hM_ξ_pos, hζ_max_pos]
  dsimp only
  intro e a b c d
  let dT_fn : Vec4 → ℝ :=
    pderiv4 e (fun y => auxWindowedBoostTestArray4 b_min b_max ζ_min ζ_max U_lo U_hi
      U_ch ζ_ch ξ_ch e₁_ch e₂_ch y a b c d)
  have hdT_aes : AEStronglyMeasurable dT_fn (volume.restrict U_col) := by
    have hsm := contDiffOn_auxWindowedBoostTestArray4
      (b_min := b_min) (b_max := b_max) (ζ_min := ζ_min) (ζ_max := ζ_max)
      (U_lo := U_lo) (U_hi := U_hi) hξ0_pos (hU_sc.mono hU_cp)
      (fun μ => (hdU_sm_cp μ).mono hU_cp) (fun μ => (hdV_sm_cp μ).mono hU_cp)
      (fun μ => (he₁_sm_cp μ).mono hU_cp) (fun μ => (he₂_sm_cp μ).mono hU_cp) a b c d
    have hp_c : ContinuousOn dT_fn U_col := by
      dsimp [dT_fn]; unfold pderiv4
      have hfd : ContDiffOn ℝ (⊤ : ℕ∞)
          (fderiv ℝ fun y => auxWindowedBoostTestArray4 b_min b_max ζ_min ζ_max U_lo U_hi
            U_ch ζ_ch ξ_ch e₁_ch e₂_ch y a b c d) U_col :=
        hsm.fderiv_of_isOpen hU_open (by simp)
      exact ((ContinuousLinearMap.apply ℝ ℝ (basisVec4 e)).contDiff.comp_contDiffOn hfd).continuousOn
    exact hp_c.aestronglyMeasurable hU_open.measurableSet
  let Dom_fn : Vec4 → ℝ := fun y =>
    C_aux * ((4 * ζ_max + 4 * C_band * C_N ^ 2) +
      C_N * (∑ μ : Fin 4, ∑ k : Fin 4, |christoffel4 g_chart y k e μ|) +
      4 * C_band * C_N ^ 2 * (if b_min / 2 ≤ ξ_ch y 0 then S_tid.H_conn (V_ch y) else 0))
  have hDom_lq : MemLp Dom_fn (ENNReal.ofReal q_conj) (volume.restrict U_col) := by
    have h1 : MemLp (fun _ : Vec4 => 4 * ζ_max + 4 * C_band * C_N ^ 2)
        (ENNReal.ofReal q_conj) (volume.restrict U_col) :=
      memLp_const _
    have h2 : MemLp (fun y : Vec4 => C_N * ∑ μ : Fin 4, ∑ k : Fin 4, |christoffel4 g_chart y k e μ|)
        (ENNReal.ofReal q_conj) (volume.restrict U_col) :=
      (memLp_finsetSum Finset.univ fun μ _ =>
        memLp_finsetSum Finset.univ fun k _ => hchris_lq k e μ).const_mul C_N
    have h3 : MemLp (fun y : Vec4 =>
        4 * C_band * C_N ^ 2 * (if b_min / 2 ≤ ξ_ch y 0 then S_tid.H_conn (V_ch y) else 0))
        (ENNReal.ofReal q_conj) (volume.restrict U_col) :=
      hHconn_lq.const_mul (4 * C_band * C_N ^ 2)
    exact ((h1.add h2).add h3).const_mul C_aux
  refine hDom_lq.mono' hdT_aes ?_
  filter_upwards [ae_restrict_mem hU_open.measurableSet] with y hy
  rw [Real.norm_eq_abs]
  have haux_y := hC_aux y hy e a b c d
  dsimp only at haux_y
  have hDom_nn : 0 ≤ Dom_fn y := by
    dsimp [Dom_fn]
    have hsum_nn : 0 ≤ ∑ μ : Fin 4, ∑ k : Fin 4, |christoffel4 g_chart y k e μ| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hind_nn : 0 ≤ (if b_min / 2 ≤ ξ_ch y 0 then S_tid.H_conn (V_ch y) else 0) := by
      split_ifs <;> [exact S_tid.hH_conn_nn _; exact le_rfl]
    positivity
  split_ifs at haux_y with hwin
  · obtain ⟨hwin_ξ, hwin_ζ, hwin_U⟩ := hwin
    set q := (e₁_ch y 0 / ξ_ch y 0) ^ 2 + (e₂_ch y 0 / ξ_ch y 0) ^ 2
    have hq_nn : 0 ≤ q := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have h1q_ge1 : (1 : ℝ) ≤ 1 + q := by linarith
    have h1q_pos : 0 < 1 + q := by linarith
    obtain ⟨_, _, _, _, _, hξ_abs, he₁_abs, he₂_abs, _⟩ :=
      coframe_component_bounds4 (hG_inv_symm y hy) (hG_inv_close y hy) (hG_decomp y hy)
        (hG00_bounds y hy).1 (hG00_bounds y hy).2 (hG_det y hy) (half_pos hb_min) hwin_ξ.1 hwin_ξ.2
    have hζ_abs : ∀ k : Fin 4, |ζ_ch y k| ≤ 4 * ζ_max := by
      intro k
      have h1 := null_covector_abs_le_two_mul_zero4 (hG_inv_close y hy)
        (hζ_null_pos y hy).1 (hζ_null_pos y hy).2 k
      linarith [hwin_ζ.2]
    have hN_le : ∀ k : Fin 4,
        |ξ_ch y k| + |ζ_ch y k| + |e₁_ch y k| + |e₂_ch y k| ≤ C_N * (1 + q) := by
      intro k
      have hk1 := hξ_abs k
      have hk2 := hζ_abs k
      have hk3 := he₁_abs k
      have hk4 := he₂_abs k
      dsimp [C_N, M_ξ] at hk1 hk3 hk4 ⊢
      nlinarith [hq_nn, hM_ξ_pos, hζ_max_pos]
    have hy_cp : y ∈ cp.target := hU_cp hy
    have hp_y : cp.symm y ∈ cp.source := cp.map_target hy_cp
    have hcp_y : cp (cp.symm y) = y := cp.right_inv hy_cp
    -- Bound each μ : Fin 4 sum of 4 partial derivatives
    have hμ_bd : ∀ μ : Fin 4,
        |pderiv4 e (fun z => ξ_ch z μ) y| + |pderiv4 e (fun z => ζ_ch z μ) y| +
        |pderiv4 e (fun z => e₁_ch z μ) y| + |pderiv4 e (fun z => e₂_ch z μ) y| ≤
          C_N * (1 + q) * (∑ k : Fin 4, |christoffel4 g_chart y k e μ|) +
          C_band * (1 + S_tid.H_conn (V_ch y)) * (C_N * (1 + q)) ^ 2 := by
      intro μ
      have hpd_ξ := pderiv4_chart1Form_eq g.toPseudoRiemannianMetric D_lc hg_lc ht_lc cp hcp
        (mvfderiv I₄ S_tid.V_opt) hp_y e μ
      have hpd_ζ := pderiv4_chart1Form_eq g.toPseudoRiemannianMetric D_lc hg_lc ht_lc cp hcp
        (mvfderiv I₄ S_tid.U_aff) hp_y e μ
      have hpd_e1 := pderiv4_chart1Form_eq g.toPseudoRiemannianMetric D_lc hg_lc ht_lc cp hcp
        S_tid.e₁ hp_y e μ
      have hpd_e2 := pderiv4_chart1Form_eq g.toPseudoRiemannianMetric D_lc hg_lc ht_lc cp hcp
        S_tid.e₂ hp_y e μ
      rw [hcp_y] at hpd_ξ hpd_ζ hpd_e1 hpd_e2
      have hchr_congr : ∀ k : Fin 4,
          christoffel4 (metricInChart4 g.toPseudoRiemannianMetric cp) y k e μ =
            christoffel4 g_chart y k e μ := fun k =>
        (christoffel4_eq_of_eqOn_open hU_open hg_eq_cp hy k e μ).symm
      simp_rw [hchr_congr] at hpd_ξ hpd_ζ hpd_e1 hpd_e2
      have htri_ξ : |pderiv4 e (fun z => ξ_ch z μ) y| ≤
          (∑ k : Fin 4, |christoffel4 g_chart y k e μ| * |ξ_ch y k|) +
          |covDeriv1FormEval4 D_lc (mvfderiv I₄ S_tid.V_opt)
            (AtlasChart.field cp (basisVec4 e)) (AtlasChart.field cp (basisVec4 μ)) (cp.symm y)| := by
        dsimp [ξ_ch]; rw [hpd_ξ]
        refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun k _ => by rw [abs_mul])
      have htri_ζ : |pderiv4 e (fun z => ζ_ch z μ) y| ≤
          (∑ k : Fin 4, |christoffel4 g_chart y k e μ| * |ζ_ch y k|) +
          |covDeriv1FormEval4 D_lc (mvfderiv I₄ S_tid.U_aff)
            (AtlasChart.field cp (basisVec4 e)) (AtlasChart.field cp (basisVec4 μ)) (cp.symm y)| := by
        dsimp [ζ_ch]; rw [hpd_ζ]
        refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun k _ => by rw [abs_mul])
      have htri_e1 : |pderiv4 e (fun z => e₁_ch z μ) y| ≤
          (∑ k : Fin 4, |christoffel4 g_chart y k e μ| * |e₁_ch y k|) +
          |covDeriv1FormEval4 D_lc S_tid.e₁
            (AtlasChart.field cp (basisVec4 e)) (AtlasChart.field cp (basisVec4 μ)) (cp.symm y)| := by
        dsimp [e₁_ch]; rw [hpd_e1]
        refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun k _ => by rw [abs_mul])
      have htri_e2 : |pderiv4 e (fun z => e₂_ch z μ) y| ≤
          (∑ k : Fin 4, |christoffel4 g_chart y k e μ| * |e₂_ch y k|) +
          |covDeriv1FormEval4 D_lc S_tid.e₂
            (AtlasChart.field cp (basisVec4 e)) (AtlasChart.field cp (basisVec4 μ)) (cp.symm y)| := by
        dsimp [e₂_ch]; rw [hpd_e2]
        refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun k _ => by rw [abs_mul])
      have hchr_sum :
          (∑ k : Fin 4, |christoffel4 g_chart y k e μ| * |ξ_ch y k|) +
          (∑ k : Fin 4, |christoffel4 g_chart y k e μ| * |ζ_ch y k|) +
          (∑ k : Fin 4, |christoffel4 g_chart y k e μ| * |e₁_ch y k|) +
          (∑ k : Fin 4, |christoffel4 g_chart y k e μ| * |e₂_ch y k|) ≤
          C_N * (1 + q) * (∑ k : Fin 4, |christoffel4 g_chart y k e μ|) := by
        have hcomb :
            (∑ k : Fin 4, |christoffel4 g_chart y k e μ| * |ξ_ch y k|) +
            (∑ k : Fin 4, |christoffel4 g_chart y k e μ| * |ζ_ch y k|) +
            (∑ k : Fin 4, |christoffel4 g_chart y k e μ| * |e₁_ch y k|) +
            (∑ k : Fin 4, |christoffel4 g_chart y k e μ| * |e₂_ch y k|) =
            ∑ k : Fin 4, |christoffel4 g_chart y k e μ| *
              (|ξ_ch y k| + |ζ_ch y k| + |e₁_ch y k| + |e₂_ch y k|) := by
          simp_rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ => by ring
        rw [hcomb]
        calc ∑ k : Fin 4, |christoffel4 g_chart y k e μ| *
              (|ξ_ch y k| + |ζ_ch y k| + |e₁_ch y k| + |e₂_ch y k|)
            ≤ ∑ k : Fin 4, |christoffel4 g_chart y k e μ| * (C_N * (1 + q)) :=
              Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hN_le k) (abs_nonneg _)
          _ = C_N * (1 + q) * (∑ k : Fin 4, |christoffel4 g_chart y k e μ|) := by
              rw [← Finset.sum_mul, mul_comm]
      have hcov_sum := hC_band D_lc hg_lc ht_lc
        (AtlasChart.field cp (basisVec4 e)) (AtlasChart.field cp (basisVec4 μ)) (cp.symm y)
        (AtlasChart.field_mdifferentiable cp hcp (basisVec4 μ) hp_y) hwin_U
      dsimp only at hcov_sum
      have hcov_le :
          |covDeriv1FormEval4 D_lc (mvfderiv I₄ S_tid.V_opt)
            (AtlasChart.field cp (basisVec4 e)) (AtlasChart.field cp (basisVec4 μ)) (cp.symm y)| +
          |covDeriv1FormEval4 D_lc (mvfderiv I₄ S_tid.U_aff)
            (AtlasChart.field cp (basisVec4 e)) (AtlasChart.field cp (basisVec4 μ)) (cp.symm y)| +
          |covDeriv1FormEval4 D_lc S_tid.e₁
            (AtlasChart.field cp (basisVec4 e)) (AtlasChart.field cp (basisVec4 μ)) (cp.symm y)| +
          |covDeriv1FormEval4 D_lc S_tid.e₂
            (AtlasChart.field cp (basisVec4 e)) (AtlasChart.field cp (basisVec4 μ)) (cp.symm y)| ≤
          C_band * (1 + S_tid.H_conn (V_ch y)) * (C_N * (1 + q)) ^ 2 := by
        refine hcov_sum.trans ?_
        have h1H_nn : 0 ≤ C_band * (1 + S_tid.H_conn (V_ch y)) :=
          mul_nonneg hC_band_nn (by linarith [S_tid.hH_conn_nn (V_ch y)])
        have hNe := hN_le e
        have hNμ := hN_le μ
        have hNe_nn : 0 ≤ |ξ_ch y e| + |ζ_ch y e| + |e₁_ch y e| + |e₂_ch y e| := by positivity
        have hNμ_nn : 0 ≤ |ξ_ch y μ| + |ζ_ch y μ| + |e₁_ch y μ| + |e₂_ch y μ| := by positivity
        calc C_band * (1 + S_tid.H_conn (S_tid.V_opt (cp.symm y))) *
              (|ξ_ch y e| + |ζ_ch y e| + |e₁_ch y e| + |e₂_ch y e|) *
              (|ξ_ch y μ| + |ζ_ch y μ| + |e₁_ch y μ| + |e₂_ch y μ|)
            ≤ C_band * (1 + S_tid.H_conn (V_ch y)) * (C_N * (1 + q)) * (C_N * (1 + q)) := by
              dsimp [V_ch]
              exact mul_le_mul
                (mul_le_mul_of_nonneg_left hNe h1H_nn) hNμ hNμ_nn
                (mul_nonneg h1H_nn (by positivity))
          _ = C_band * (1 + S_tid.H_conn (V_ch y)) * (C_N * (1 + q)) ^ 2 := by ring
      linarith [htri_ξ, htri_ζ, htri_e1, htri_e2, hchr_sum, hcov_le]
    -- Sum over μ : Fin 4 and multiply by (1 + q)⁻¹ ^ 2
    have hsum_all :
        (∑ μ : Fin 4, |pderiv4 e (fun z => ξ_ch z μ) y|) +
        (∑ μ : Fin 4, |pderiv4 e (fun z => ζ_ch z μ) y|) +
        (∑ μ : Fin 4, |pderiv4 e (fun z => e₁_ch z μ) y|) +
        (∑ μ : Fin 4, |pderiv4 e (fun z => e₂_ch z μ) y|) ≤
        C_N * (1 + q) * (∑ μ : Fin 4, ∑ k : Fin 4, |christoffel4 g_chart y k e μ|) +
        4 * C_band * (1 + S_tid.H_conn (V_ch y)) * (C_N * (1 + q)) ^ 2 := by
      have hcomb :
          (∑ μ : Fin 4, |pderiv4 e (fun z => ξ_ch z μ) y|) +
          (∑ μ : Fin 4, |pderiv4 e (fun z => ζ_ch z μ) y|) +
          (∑ μ : Fin 4, |pderiv4 e (fun z => e₁_ch z μ) y|) +
          (∑ μ : Fin 4, |pderiv4 e (fun z => e₂_ch z μ) y|) =
          ∑ μ : Fin 4, (|pderiv4 e (fun z => ξ_ch z μ) y| + |pderiv4 e (fun z => ζ_ch z μ) y| +
            |pderiv4 e (fun z => e₁_ch z μ) y| + |pderiv4 e (fun z => e₂_ch z μ) y|) := by
        simp_rw [← Finset.sum_add_distrib]
      rw [hcomb]
      calc ∑ μ : Fin 4, (|pderiv4 e (fun z => ξ_ch z μ) y| + |pderiv4 e (fun z => ζ_ch z μ) y| +
              |pderiv4 e (fun z => e₁_ch z μ) y| + |pderiv4 e (fun z => e₂_ch z μ) y|)
          ≤ ∑ μ : Fin 4, (C_N * (1 + q) * (∑ k : Fin 4, |christoffel4 g_chart y k e μ|) +
              C_band * (1 + S_tid.H_conn (V_ch y)) * (C_N * (1 + q)) ^ 2) :=
            Finset.sum_le_sum fun μ _ => hμ_bd μ
        _ = C_N * (1 + q) * (∑ μ : Fin 4, ∑ k : Fin 4, |christoffel4 g_chart y k e μ|) +
            4 * C_band * (1 + S_tid.H_conn (V_ch y)) * (C_N * (1 + q)) ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const]
            simp; ring
    have hdamp_sum :
        (1 + q)⁻¹ ^ 2 *
          ((∑ μ : Fin 4, |pderiv4 e (fun z => ξ_ch z μ) y|) +
           (∑ μ : Fin 4, |pderiv4 e (fun z => ζ_ch z μ) y|) +
           (∑ μ : Fin 4, |pderiv4 e (fun z => e₁_ch z μ) y|) +
           (∑ μ : Fin 4, |pderiv4 e (fun z => e₂_ch z μ) y|)) ≤
        C_N * (∑ μ : Fin 4, ∑ k : Fin 4, |christoffel4 g_chart y k e μ|) +
        4 * C_band * C_N ^ 2 * (1 + S_tid.H_conn (V_ch y)) := by
      have h1 : (1 + q)⁻¹ ^ 2 * (1 + q) ≤ 1 := by
        have hi1 : (1 + q)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1q_ge1
        have : (1 + q)⁻¹ ^ 2 * (1 + q) = (1 + q)⁻¹ := by field_simp [h1q_pos.ne']
        rw [this]; exact hi1
      have h2 : (1 + q)⁻¹ ^ 2 * (C_N * (1 + q)) ^ 2 = C_N ^ 2 := by
        field_simp [h1q_pos.ne']
      have hchr_nn : 0 ≤ C_N * (∑ μ : Fin 4, ∑ k : Fin 4, |christoffel4 g_chart y k e μ|) :=
        mul_nonneg hC_N_pos.le (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      calc (1 + q)⁻¹ ^ 2 *
            ((∑ μ : Fin 4, |pderiv4 e (fun z => ξ_ch z μ) y|) +
             (∑ μ : Fin 4, |pderiv4 e (fun z => ζ_ch z μ) y|) +
             (∑ μ : Fin 4, |pderiv4 e (fun z => e₁_ch z μ) y|) +
             (∑ μ : Fin 4, |pderiv4 e (fun z => e₂_ch z μ) y|))
          ≤ (1 + q)⁻¹ ^ 2 *
              (C_N * (1 + q) * (∑ μ : Fin 4, ∑ k : Fin 4, |christoffel4 g_chart y k e μ|) +
               4 * C_band * (1 + S_tid.H_conn (V_ch y)) * (C_N * (1 + q)) ^ 2) :=
            mul_le_mul_of_nonneg_left hsum_all (sq_nonneg _)
        _ = ((1 + q)⁻¹ ^ 2 * (1 + q)) * (C_N * (∑ μ : Fin 4, ∑ k : Fin 4, |christoffel4 g_chart y k e μ|)) +
            4 * C_band * (1 + S_tid.H_conn (V_ch y)) * ((1 + q)⁻¹ ^ 2 * (C_N * (1 + q)) ^ 2) := by ring
        _ ≤ 1 * (C_N * (∑ μ : Fin 4, ∑ k : Fin 4, |christoffel4 g_chart y k e μ|)) +
            4 * C_band * (1 + S_tid.H_conn (V_ch y)) * C_N ^ 2 := by
            rw [h2]
            exact add_le_add (mul_le_mul_of_nonneg_right h1 hchr_nn) le_rfl
        _ = C_N * (∑ μ : Fin 4, ∑ k : Fin 4, |christoffel4 g_chart y k e μ|) +
            4 * C_band * C_N ^ 2 * (1 + S_tid.H_conn (V_ch y)) := by ring
    have hind_eq : (if b_min / 2 ≤ ξ_ch y 0 then S_tid.H_conn (V_ch y) else 0) =
        S_tid.H_conn (V_ch y) := by simp only [hwin_ξ.1, ↓reduceIte]
    dsimp [dT_fn, Dom_fn] at haux_y ⊢
    rw [hind_eq]
    have hζe_le := hζ_abs e
    nlinarith [haux_y, hC_aux_nn, hζe_le, hdamp_sum]
  · exact haux_y.trans hDom_nn

set_option maxHeartbeats 1600000 in
/-- **Polarized Double-Null Tidal Curvature Obstruction (`not_isFutureC0W1pLocExtendible4_of_tidalBlowUp`):**
Let `(M, g, T)` be a smooth four-dimensional time-oriented Lorentzian manifold with compact smooth
causal diamonds (`HasCompactCausalDiamonds4 g T`) equipped with a polarized double-null
semi-orthonormal coframe structure `S_tid : IntrinsicDoubleNullTidalStructure4 g T (p / (p - 1))`
with dual-exponent `L^{p/(p-1)}(-V_max, 0)` connection control (`2 < p < ∞`, so
`p / (p - 1) ∈ (1, 2)`). If for every small optical depth `δ ∈ (0, S_tid.V_max)` the truncated
incoming tidal curvature integral `σ ↦ ∫_{v ∈ (-δ, -σ)} S_tid.R_low(v) dv` fails to lie in
`L^p(0, δ)`, then `(M, g, T)` is **future `C⁰ ∩ W^{1,p}_{loc}`-inextendible** into any connected
Hausdorff smooth four-manifold `(M_ext, g_ext)`. -/
theorem not_isFutureC0W1pLocExtendible4_of_tidalBlowUp
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g}
    (h_diam : HasCompactCausalDiamonds4 g T) {p : ℝ}
    (S_tid : IntrinsicDoubleNullTidalStructure4 g T (p / (p - 1)))
    (hp_gt2 : 2 < p)
    (h_blowup : ∀ δ ∈ Set.Ioo (0 : ℝ) S_tid.V_max,
      ¬ MemLp (fun σ : ℝ => ∫ v in Set.Ioo (-δ) (-σ), S_tid.R_low v)
          (ENNReal.ofReal p) (volume.restrict (Set.Ioo 0 δ))) :
    ¬ IsFutureC0W1pLocExtendible4 g T p := by
  rintro ⟨M_ext, ts, hT2, cs, hMan, hConn, g_ext, ι, h_w1p, ⟨p_ext, hp_ext⟩⟩
  let : TopologicalSpace M_ext := ts
  let : ChartedSpace Vec4 M_ext := cs
  have hp2 : 2 ≤ p := hp_gt2.le
  have hp1 : 1 < p := by linarith
  let q_conj : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q_conj := Real.holderConjugate_iff.mpr ⟨hp1, by
    have hp_sub : p - 1 ≠ 0 := by linarith
    have hp_ne : p ≠ 0 := by linarith
    dsimp [q_conj]; field_simp [hp_sub, hp_ne]; ring⟩
  -- 1. Adapted (1 / 500)-nearly-Minkowski boundary chart and first-exit 2-Lipschitz graph y₀ = f(y')
  obtain ⟨fc⟩ := exists_firstExitGraphChart4 h_w1p.toC0 h_diam hp_ext
  -- 2. Positive-measure vertical tube E_good ⊆ closedBall 0 (r / 2)
  obtain ⟨E_good, b_min, b_max, ζ_min, ζ_max, U_lo, U_hi, Q_max,
      hE_meas, hE_sub_K, hE_pos, hE_fin, hb_min, hbb, hζ_min, hζζ,
      hU_lo, hUU, hQ_nn, hbτ_lt_Vmax, htube_bounds, htube_V⟩ :=
    exists_positive_measure_vertical_tube4 S_tid h_w1p fc
  let c := fc.c
  let f := fc.f
  let r := fc.r
  let τ₀ := fc.τ₀
  let cp := pullbackChart4 h_w1p.toC0 c fc.hc_atlas fc.x_def
  have hcp : cp ∈ IsManifold.maximalAtlas I₄ ∞ M :=
    pullbackChart4_mem_maximalAtlas h_w1p.toC0 c fc.hc_atlas fc.x_def
  obtain ⟨D_lc, hg_lc, ht_lc⟩ := AtlasConnection.existsCompatibleTorsionFree g.toPseudoRiemannianMetric
  let U_col := underGraphCollar4 f r (2 * τ₀)
  let K_col := closedUnderGraphCollar4 f r (2 * τ₀)
  have hU_open : IsOpen U_col := isOpen_underGraphCollar4 fc.hf_lip.continuous r (2 * τ₀)
  have hUK : U_col ⊆ K_col := underGraphCollar4_subset_closed f r (2 * τ₀)
  have hK_comp : IsCompact K_col := isCompact_closedUnderGraphCollar4 fc.hf_lip.continuous r (2 * τ₀)
  have hU_ball : U_col ⊆ Metric.ball (0 : Vec4) fc.R₀ := hUK.trans fc.hK_ball
  have hU_cp : U_col ⊆ cp.target := fun y hy => ⟨fc.hball_target (hU_ball hy), fc.hU_range hy⟩
  let g_chart : Sym2Field4 := cMetricInChart4 g_ext c
  have hg_eq_cp : ∀ y ∈ U_col, g_chart y = metricInChart4 g.toPseudoRiemannianMetric cp y :=
    fun y hy => cMetricInChart4_eq_metricInChart4_pullback h_w1p.toC0 c fc.hc_atlas fc.x_def (hU_cp hy)
  have hg_smooth : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => g_chart y μ ν) U_col :=
    fun μ ν => cMetricInChart4_contDiffOn_range h_w1p.toC0 c fc.hc_atlas fc.x_def hU_open hU_cp μ ν
  obtain ⟨hV_sc, hdV_pderiv, hdV_sm_cp⟩ := contDiffOn_chartScalar_and_mvfderiv4 S_tid.hV_smooth cp hcp
  obtain ⟨hU_sc, _, hdU_sm_cp⟩ := contDiffOn_chartScalar_and_mvfderiv4 S_tid.hU_smooth cp hcp
  let V_ch : Vec4 → ℝ := fun y => S_tid.V_opt (cp.symm y)
  let U_ch : Vec4 → ℝ := fun y => S_tid.U_aff (cp.symm y)
  let w_ch : Vec4 → Fin 4 → ℝ := fun y μ =>
    S_tid.w₀ (cp.symm y) (AtlasChart.field cp (basisVec4 μ) (cp.symm y))
  let ξ_ch : Vec4 → Fin 4 → ℝ := fun y μ =>
    mvfderiv I₄ S_tid.V_opt (cp.symm y) (AtlasChart.field cp (basisVec4 μ) (cp.symm y))
  let ζ_ch : Vec4 → Fin 4 → ℝ := fun y μ =>
    mvfderiv I₄ S_tid.U_aff (cp.symm y) (AtlasChart.field cp (basisVec4 μ) (cp.symm y))
  let e₁_ch : Vec4 → Fin 4 → ℝ := fun y μ =>
    S_tid.e₁ (cp.symm y) (AtlasChart.field cp (basisVec4 μ) (cp.symm y))
  let e₂_ch : Vec4 → Fin 4 → ℝ := fun y μ =>
    S_tid.e₂ (cp.symm y) (AtlasChart.field cp (basisVec4 μ) (cp.symm y))
  have he₁_sm_cp : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => e₁_ch y μ) cp.target :=
    contDiffOn_chart1Form4 S_tid.he₁_smooth cp hcp
  have he₂_sm_cp : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => e₂_ch y μ) cp.target :=
    contDiffOn_chart1Form4 S_tid.he₂_smooth cp hcp
  have hG_decomp : ∀ y ∈ U_col, ∀ i j : Fin 4,
      g_chart y i j =
        w_ch y i * ξ_ch y j + ξ_ch y i * w_ch y j + e₁_ch y i * e₁_ch y j + e₂_ch y i * e₂_ch y j := by
    intro y hy i j; rw [hg_eq_cp y hy]; unfold metricInChart4; exact S_tid.hmetric_decomp (cp.symm y) _ _
  have hG_inv_symm : ∀ y ∈ U_col, (g_chart y)⁻¹.IsSymm := fun y _ =>
    (Matrix.IsSymm.ext fun i j => cMetricInChart4_symm g_ext c y j i).inv
  have hG_inv_close : ∀ y ∈ U_col, ∀ i j : Fin 4, |(g_chart y)⁻¹ i j - minkowskiInvMat4 i j| ≤ 1 / 500 :=
    fun y hy => fc.hMinv_near y (hU_ball hy)
  have hG_det : ∀ y ∈ U_col, (g_chart y).det ≠ 0 := fun y hy => fc.hM_det y (hU_ball hy)
  have hG00_bounds : ∀ y ∈ U_col, (-2 : ℝ) ≤ g_chart y 0 0 ∧ g_chart y 0 0 < 0 := by
    intro y hy
    have h0 := abs_le.mp (fc.hM_near y (hU_ball hy) 0 0)
    have hm : minkowskiInvMat4 0 0 = -1 := by simp [minkowskiInvMat4]
    exact ⟨by linarith, by linarith⟩
  have hfuture_e0 : ∀ y ∈ U_col,
      g.form (cp.symm y) (AtlasChart.field cp (basisVec4 0) (cp.symm y))
        (AtlasChart.field cp (basisVec4 0) (cp.symm y)) < 0 ∧
      g.form (cp.symm y) (T.vec (cp.symm y))
        (AtlasChart.field cp (basisVec4 0) (cp.symm y)) < 0 := by
    intro y hy
    have hy_cp : y ∈ cp.target := hU_cp hy
    have hx_src : cp.symm y ∈ cp.source := cp.map_target hy_cp
    have hιx : ι (cp.symm y) = c.symm y := pullbackChart4_symm_ι h_w1p.toC0 c fc.hc_atlas fc.x_def hy_cp
    have hc_ιx : c (ι (cp.symm y)) = y := by rw [hιx, c.right_inv hy_cp.1]
    have hι_src : ι (cp.symm y) ∈ c.source := by rw [hιx]; exact c.map_target hy_cp.1
    refine ⟨?_, ?_⟩
    · have heq : g.form (cp.symm y) (AtlasChart.field cp (basisVec4 0) (cp.symm y))
          (AtlasChart.field cp (basisVec4 0) (cp.symm y)) = g_chart y 0 0 := by
        rw [hg_eq_cp y hy]; rfl
      rw [heq]; exact (hG00_bounds y hy).2
    · have hpush := mfderiv_ι_field_pullbackChart4 h_w1p.toC0 c fc.hc_atlas fc.x_def hx_src (basisVec4 0)
      rw [← h_w1p.toC0.isometry (cp.symm y), hpush]
      exact fc.hT_collar (cp.symm y) hι_src (by rwa [hc_ιx])
  have hξ0_pos : ∀ y ∈ U_col, 0 < ξ_ch y 0 := fun y hy =>
    S_tid.hdV_pos_on_future (cp.symm y) _ (hfuture_e0 y hy).1 (hfuture_e0 y hy).2
  -- 3. Apply shiftedCurvatureIntegral4_memLp to auxWindowedBoostTestArray4 and radial cutoff χ_sp
  obtain ⟨χ_sp, hχ_sm, hχ_supp, hχ_ts_ball, hχ_Icc, hχ_one_K⟩ := exists_radial_spatial_cutoff4 fc.hr_pos
  let T_test : Vec4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
    auxWindowedBoostTestArray4 b_min b_max ζ_min ζ_max U_lo U_hi U_ch ζ_ch ξ_ch e₁_ch e₂_ch
  obtain ⟨D_w, hD_lp_K, hD_weak⟩ := h_w1p.weak_w1p c fc.hc_atlas
  have hK_target : K_col ⊆ c.target := fc.hK_ball.trans fc.hball_target
  have hg_bound : ∀ y ∈ U_col, ∀ μ ν : Fin 4, |g_chart y μ ν| ≤ 2 := by
    intro y hy μ ν
    have hc := fc.hM_near y (hU_ball hy) μ ν
    have hm : |minkowskiInvMat4 μ ν| ≤ 1 := by fin_cases μ <;> fin_cases ν <;> simp [minkowskiInvMat4]
    linarith [abs_sub_abs_le_abs_sub (g_chart y μ ν) (minkowskiInvMat4 μ ν)]
  have hinv_bound : ∀ y ∈ U_col, ∀ μ ν : Fin 4, |(g_chart y)⁻¹ μ ν| ≤ 2 := by
    intro y hy μ ν
    have hc := fc.hMinv_near y (hU_ball hy) μ ν
    have hm : |minkowskiInvMat4 μ ν| ≤ 1 := by fin_cases μ <;> fin_cases ν <;> simp [minkowskiInvMat4]
    linarith [abs_sub_abs_le_abs_sub ((g_chart y)⁻¹ μ ν) (minkowskiInvMat4 μ ν)]
  have hT_c1 : ∀ a b c d : Fin 4, ContDiffOn ℝ 1 (fun y => T_test y a b c d) U_col := fun a b c d =>
    (contDiffOn_auxWindowedBoostTestArray4 hξ0_pos (hU_sc.mono hU_cp)
      (fun μ => (hdU_sm_cp μ).mono hU_cp) (fun μ => (hdV_sm_cp μ).mono hU_cp)
      (fun μ => (he₁_sm_cp μ).mono hU_cp) (fun μ => (he₂_sm_cp μ).mono hU_cp) a b c d).of_le (by simp)
  have hT_bound : ∀ y ∈ U_col, ∀ a b c d : Fin 4, |T_test y a b c d| ≤ 20 := fun y hy a b c d =>
    abs_auxWindowedBoostTestArray4_le hb_min hbb hG_inv_symm hG_inv_close hG_decomp
      (fun z hz => (hG00_bounds z hz).1) (fun z hz => (hG00_bounds z hz).2) hG_det hy a b c d
  have hdT_lq := memLp_pderiv4_auxWindowedBoostTestArray4 S_tid hp2 hpq h_w1p fc
    hb_min hbb hζ_min hζζ hU_lo hUU
  have hI_memLp : MemLp (shiftedCurvatureIntegral4 g_chart T_test f χ_sp τ₀)
      (ENNReal.ofReal p) (volume.restrict (Set.Ioo 0 τ₀)) :=
    shiftedCurvatureIntegral4_memLp fc.hr_pos fc.hτ₀_pos hp2 hpq fc.hf_lip
      hχ_sm hχ_supp hχ_ts_ball hK_target hg_smooth hg_bound hinv_bound hG_det
      (fun σ μ ν => hD_lp_K K_col hK_comp hK_target σ μ ν) hD_weak
      hT_c1 hT_bound hdT_lq
  -- 4. Pointwise curvature contraction lower bound across U_col and on the good tube E_good
  have hU_band_le : U_lo / 2 ≤ 2 * U_hi := by linarith [hU_lo, hUU]
  obtain ⟨c_low_band, C_rem_band, hc_low_pos, hC_rem_nn, hC_rem⟩ :=
    S_tid.hR_decomp (U_lo / 2) (2 * U_hi) (half_pos hU_lo) hU_band_le
  let C_rem_tot : ℝ := boostRemainderConst4 (b_min / 2) (2 * b_max) * C_rem_band
  have hC_rem_tot_nn : 0 ≤ C_rem_tot := by
    dsimp [C_rem_tot, boostRemainderConst4]
    have hb_max : 0 < b_max := lt_of_lt_of_le hb_min hbb
    positivity
  let F_rem : Vec4 → ℝ := fun y => if b_min / 2 ≤ ξ_ch y 0 then S_tid.H_rem (V_ch y) else 0
  have hF_rem_nn : ∀ y : Vec4, 0 ≤ F_rem y := by
    intro y; dsimp [F_rem]; split_ifs <;> [exact S_tid.hH_rem_nn _; exact le_rfl]
  let Φ_curv : Vec4 → ℝ := fun y =>
    ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      T_test y a b c d * loweredRiemann4 g_chart y a b c d
  have hΦ_curv_cont : ContinuousOn Φ_curv U_col := by
    refine continuousOn_finsetSum Finset.univ fun a _ =>
      continuousOn_finsetSum Finset.univ fun b _ =>
        continuousOn_finsetSum Finset.univ fun c _ =>
          continuousOn_finsetSum Finset.univ fun d _ => ?_
    have hT_c := (hT_c1 a b c d).continuousOn
    have hR_c : ContinuousOn (fun y => loweredRiemann4 g_chart y a b c d) U_col := by
      unfold loweredRiemann4
      refine continuousOn_finsetSum Finset.univ fun lam _ => (hg_smooth d lam).continuousOn.mul ?_
      unfold riemann4
      have hchr_sm := fun l u v => contDiffOn_christoffel4 hU_open hg_smooth hG_det l u v
      have hp_chr : ∀ e l u v : Fin 4,
          ContinuousOn (pderiv4 e (fun z => christoffel4 g_chart z l u v)) U_col := by
        intro e l u v; unfold pderiv4
        have hfd : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ fun z => christoffel4 g_chart z l u v) U_col :=
          (hchr_sm l u v).fderiv_of_isOpen hU_open (by simp)
        exact ((ContinuousLinearMap.apply ℝ ℝ (basisVec4 e)).contDiff.comp_contDiffOn hfd).continuousOn
      exact ((hp_chr a lam b c).sub (hp_chr b lam a c)).add
        (continuousOn_finsetSum Finset.univ fun rho _ =>
          ((hchr_sm lam a rho).continuousOn.mul (hchr_sm rho b c).continuousOn).sub
            ((hchr_sm lam b rho).continuousOn.mul (hchr_sm rho a c).continuousOn))
    exact hT_c.mul hR_c
  let c₀ : ℝ := (30 * b_min / (1 + Q_max) ^ 4) * c_low_band
  have hc₀_pos : 0 < c₀ :=
    mul_pos (div_pos (by positivity) (pow_pos (by linarith [hQ_nn]) 4)) hc_low_pos
  have hΦ_lower_all : ∀ y ∈ U_col,
      -C_rem_tot * F_rem y ≤ Φ_curv y ∧
        ((b_min ≤ ξ_ch y 0 ∧ ξ_ch y 0 ≤ b_max ∧
          ζ_min ≤ ζ_ch y 0 ∧ ζ_ch y 0 ≤ ζ_max ∧
          U_lo ≤ U_ch y ∧ U_ch y ≤ U_hi ∧
          (e₁_ch y 0 / ξ_ch y 0) ^ 2 + (e₂_ch y 0 / ξ_ch y 0) ^ 2 ≤ Q_max) →
          c₀ * (ξ_ch y 0 * S_tid.R_low (V_ch y)) - C_rem_tot * F_rem y ≤ Φ_curv y) := by
    intro y hy
    have hb_max : 0 < b_max := lt_of_lt_of_le hb_min hbb
    have hζ_max : 0 < ζ_max := lt_of_lt_of_le hζ_min hζζ
    have hU_hi : 0 < U_hi := lt_of_lt_of_le hU_lo hUU
    -- Check whether y lies in the outer support window
    by_cases hwin : (b_min / 2 ≤ ξ_ch y 0 ∧ ξ_ch y 0 ≤ 2 * b_max) ∧
                    (ζ_min / 2 ≤ ζ_ch y 0 ∧ ζ_ch y 0 ≤ 2 * ζ_max) ∧
                    (U_lo / 2 ≤ U_ch y ∧ U_ch y ≤ 2 * U_hi)
    · obtain ⟨hwin_ξ, hwin_ζ, hwin_U⟩ := hwin
      have hy_cp : y ∈ cp.target := hU_cp hy
      have hp_y : cp.symm y ∈ cp.source := cp.map_target hy_cp
      have hcp_y : cp (cp.symm y) = y := cp.right_inv hy_cp
      have hp7 := coframe_inv_covectorPair4 (hG_decomp y hy) (hG_det y hy)
      obtain ⟨R₀₁₀₁, R₀₂₀₂, R₀₃₀₃, R₁₃₁₃, R₂₃₂₃, R₀₂₁₂, R₀₃₁₃, hR_lo, hR_rem_bd, hR_eval⟩ :=
        hC_rem D_lc hg_lc ht_lc (cp.symm y) hwin_U
      have hR13_nn : 0 ≤ R₁₃₁₃ := (mul_nonneg hc_low_pos.le (S_tid.hR_low_nn _)).trans hR_lo
      have hR_mat_eq : ∀ a b c d : Fin 4,
          loweredRiemann4 g_chart y a b c d =
            R₀₁₀₁ * (wedgeBivector4 (w_ch y) (ξ_ch y) a b * wedgeBivector4 (w_ch y) (ξ_ch y) c d) +
            R₀₂₀₂ * (wedgeBivector4 (w_ch y) (e₁_ch y) a b * wedgeBivector4 (w_ch y) (e₁_ch y) c d) +
            R₀₃₀₃ * (wedgeBivector4 (w_ch y) (e₂_ch y) a b * wedgeBivector4 (w_ch y) (e₂_ch y) c d) +
            (-R₁₃₁₃) * (wedgeBivector4 (ξ_ch y) (e₁_ch y) a b * wedgeBivector4 (ξ_ch y) (e₁_ch y) c d) +
            R₁₃₁₃ * (wedgeBivector4 (ξ_ch y) (e₂_ch y) a b * wedgeBivector4 (ξ_ch y) (e₂_ch y) c d) +
            R₂₃₂₃ * (wedgeBivector4 (e₁_ch y) (e₂_ch y) a b * wedgeBivector4 (e₁_ch y) (e₂_ch y) c d) +
            R₀₂₁₂ * (wedgeBivector4 (w_ch y) (e₁_ch y) a b * wedgeBivector4 (ξ_ch y) (e₁_ch y) c d +
                     wedgeBivector4 (ξ_ch y) (e₁_ch y) a b * wedgeBivector4 (w_ch y) (e₁_ch y) c d) +
            R₀₃₁₃ * (wedgeBivector4 (w_ch y) (e₂_ch y) a b * wedgeBivector4 (ξ_ch y) (e₂_ch y) c d +
                     wedgeBivector4 (ξ_ch y) (e₂_ch y) a b * wedgeBivector4 (w_ch y) (e₂_ch y) c d) := by
        intro a b c d
        have hbr := loweredRiemann_chart_eq_loweredRiemann4 g.toPseudoRiemannianMetric
          D_lc hg_lc ht_lc cp hcp hp_y a b c d
        rw [hcp_y, ← loweredRiemann4_eq_of_eqOn_open hU_open hg_eq_cp hy a b c d] at hbr
        rw [← hbr]
        have hev := hR_eval (AtlasChart.field cp (basisVec4 a) (cp.symm y))
          (AtlasChart.field cp (basisVec4 b) (cp.symm y))
          (AtlasChart.field cp (basisVec4 c) (cp.symm y))
          (AtlasChart.field cp (basisVec4 d) (cp.symm y))
        dsimp only [intrinsicWedge2Form4, wedgeBivector4, w_ch, ξ_ch, e₁_ch, e₂_ch] at hev ⊢
        rw [hev]
        ring
      have hcore := boost_damped_orthonormal_curvature_lower4
        (hG_inv_symm y hy) (hG_inv_close y hy) (hG_decomp y hy)
        (hG00_bounds y hy).1 (hG00_bounds y hy).2 (half_pos hb_min) hwin_ξ.1 hwin_ξ.2
        hp7.1 hp7.2.1 hp7.2.2.2.1 hp7.2.2.2.2.1 hp7.2.2.2.2.2.1 hp7.2.2.2.2.2.2.1 hp7.2.2.2.2.2.2.2
        hR13_nn hR_mat_eq
      dsimp only at hcore
      let χ_tot : ℝ := (boostWindowCutoff4 ζ_min ζ_max (ζ_ch y 0)) ^ 2 *
        (boostWindowCutoff4 U_lo U_hi (U_ch y)) ^ 2 *
        (boostWindowCutoff4 b_min b_max (ξ_ch y 0)) ^ 2
      have hχ_tot_Icc : χ_tot ∈ Set.Icc (0 : ℝ) 1 := by
        dsimp [χ_tot]
        have h1 := boostWindowCutoff4_mem_Icc ζ_min ζ_max (ζ_ch y 0)
        have h2 := boostWindowCutoff4_mem_Icc U_lo U_hi (U_ch y)
        have h3 := boostWindowCutoff4_mem_Icc b_min b_max (ξ_ch y 0)
        refine ⟨by positivity, ?_⟩
        have hs1 : (boostWindowCutoff4 ζ_min ζ_max (ζ_ch y 0)) ^ 2 ≤ 1 := by nlinarith [h1.1, h1.2]
        have hs2 : (boostWindowCutoff4 U_lo U_hi (U_ch y)) ^ 2 ≤ 1 := by nlinarith [h2.1, h2.2]
        have hs3 : (boostWindowCutoff4 b_min b_max (ξ_ch y 0)) ^ 2 ≤ 1 := by nlinarith [h3.1, h3.2]
        have hs12 : (boostWindowCutoff4 ζ_min ζ_max (ζ_ch y 0)) ^ 2 *
            (boostWindowCutoff4 U_lo U_hi (U_ch y)) ^ 2 ≤ 1 := by
          nlinarith [hs1, hs2, sq_nonneg (boostWindowCutoff4 ζ_min ζ_max (ζ_ch y 0)),
            sq_nonneg (boostWindowCutoff4 U_lo U_hi (U_ch y))]
        nlinarith [hs12, hs3, sq_nonneg (boostWindowCutoff4 b_min b_max (ξ_ch y 0))]
      have hΦ_eq_χ : Φ_curv y = χ_tot *
          ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
            (1 + ((e₁_ch y 0 / ξ_ch y 0) ^ 2 + (e₂_ch y 0 / ξ_ch y 0) ^ 2))⁻¹ ^ 4 *
              (normalizedNullBivector4 (ξ_ch y) (e₂_ch y) a b *
                 normalizedNullBivector4 (ξ_ch y) (e₂_ch y) c d -
               normalizedNullBivector4 (ξ_ch y) (e₁_ch y) a b *
                 normalizedNullBivector4 (ξ_ch y) (e₁_ch y) c d) *
              loweredRiemann4 g_chart y a b c d := by
        dsimp [Φ_curv, T_test, auxWindowedBoostTestArray4, boostDampedTestArray4, χ_tot]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
      have hF_eq : F_rem y = S_tid.H_rem (V_ch y) := by dsimp [F_rem]; simp [hwin_ξ.1]
      have hb_nn : 0 ≤ boostRemainderConst4 (b_min / 2) (2 * b_max) := by
        dsimp [boostRemainderConst4]; positivity
      have hrem_le : boostRemainderConst4 (b_min / 2) (2 * b_max) *
          (|R₀₁₀₁| + |R₀₂₀₂| + |R₀₃₀₃| + |R₂₃₂₃| + |R₀₂₁₂| + |R₀₃₁₃|) ≤
          C_rem_tot * F_rem y := by
        rw [hF_eq]
        dsimp [C_rem_tot]
        calc boostRemainderConst4 (b_min / 2) (2 * b_max) *
              (|R₀₁₀₁| + |R₀₂₀₂| + |R₀₃₀₃| + |R₂₃₂₃| + |R₀₂₁₂| + |R₀₃₁₃|)
            ≤ boostRemainderConst4 (b_min / 2) (2 * b_max) * (C_rem_band * S_tid.H_rem (V_ch y)) :=
              mul_le_mul_of_nonneg_left hR_rem_bd hb_nn
          _ = (boostRemainderConst4 (b_min / 2) (2 * b_max) * C_rem_band) * S_tid.H_rem (V_ch y) := by ring
      have hmul_core := mul_le_mul_of_nonneg_left hcore hχ_tot_Icc.1
      rw [← hΦ_eq_χ] at hmul_core
      set q := (e₁_ch y 0 / ξ_ch y 0) ^ 2 + (e₂_ch y 0 / ξ_ch y 0) ^ 2
      have hq_nn : 0 ≤ q := add_nonneg (sq_nonneg _) (sq_nonneg _)
      refine ⟨?_, fun hgood => ?_⟩
      · have hprinc_nn : 0 ≤ χ_tot * (30 * (ξ_ch y 0) ^ 2 / (1 + q) ^ 4 * R₁₃₁₃) :=
          mul_nonneg hχ_tot_Icc.1 (mul_nonneg (div_nonneg (by positivity) (by positivity)) hR13_nn)
        have hrem_χ : χ_tot * (boostRemainderConst4 (b_min / 2) (2 * b_max) *
            (|R₀₁₀₁| + |R₀₂₀₂| + |R₀₃₀₃| + |R₂₃₂₃| + |R₀₂₁₂| + |R₀₃₁₃|)) ≤ C_rem_tot * F_rem y := by
          calc χ_tot * (boostRemainderConst4 (b_min / 2) (2 * b_max) *
                (|R₀₁₀₁| + |R₀₂₀₂| + |R₀₃₀₃| + |R₂₃₂₃| + |R₀₂₁₂| + |R₀₃₁₃|))
              ≤ 1 * (C_rem_tot * F_rem y) := mul_le_mul hχ_tot_Icc.2 hrem_le
                (mul_nonneg hb_nn (by positivity)) zero_le_one
            _ = C_rem_tot * F_rem y := one_mul _
        linarith [hmul_core, hprinc_nn, hrem_χ]
      · obtain ⟨hg1, hg2, hg3, hg4, hg5, hg6, hg7⟩ := hgood
        have hχ_one : χ_tot = 1 := by
          dsimp [χ_tot]
          rw [boostWindowCutoff4_eq_one hζ_min hζζ ⟨hg3, hg4⟩,
            boostWindowCutoff4_eq_one hU_lo hUU ⟨hg5, hg6⟩,
            boostWindowCutoff4_eq_one hb_min hbb ⟨hg1, hg2⟩]
          ring
        rw [hχ_one, one_mul] at hmul_core
        have hprinc_lo : c₀ * (ξ_ch y 0 * S_tid.R_low (V_ch y)) ≤
            30 * (ξ_ch y 0) ^ 2 / (1 + q) ^ 4 * R₁₃₁₃ := by
          have hξ_sq : b_min * ξ_ch y 0 ≤ (ξ_ch y 0) ^ 2 := by nlinarith [hg1, hb_min]
          have hpow_le : (1 + q) ^ 4 ≤ (1 + Q_max) ^ 4 :=
            pow_le_pow_left₀ (by linarith) (by linarith) 4
          have h1 : 30 * (b_min * ξ_ch y 0) / (1 + Q_max) ^ 4 ≤
              30 * (ξ_ch y 0) ^ 2 / (1 + q) ^ 4 := by
            have hnum : 30 * (b_min * ξ_ch y 0) ≤ 30 * (ξ_ch y 0) ^ 2 := by linarith
            exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
              (div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_le)
          calc c₀ * (ξ_ch y 0 * S_tid.R_low (V_ch y))
              = (30 * (b_min * ξ_ch y 0) / (1 + Q_max) ^ 4) *
                  (c_low_band * S_tid.R_low (V_ch y)) := by
                dsimp [c₀]; ring
            _ ≤ (30 * (ξ_ch y 0) ^ 2 / (1 + q) ^ 4) * R₁₃₁₃ :=
                mul_le_mul h1 hR_lo (mul_nonneg hc_low_pos.le (S_tid.hR_low_nn _)) (by positivity)
        linarith [hmul_core, hprinc_lo, hrem_le]
    · -- Outside the triple window: T_test y = 0, so Φ_curv y = 0!
      have hT0 : ∀ a b c d : Fin 4, T_test y a b c d = 0 := by
        intro a b c d
        dsimp [T_test, auxWindowedBoostTestArray4, boostDampedTestArray4]
        by_cases hw1 : b_min / 2 ≤ ξ_ch y 0 ∧ ξ_ch y 0 ≤ 2 * b_max
        · by_cases hw2 : ζ_min / 2 ≤ ζ_ch y 0 ∧ ζ_ch y 0 ≤ 2 * ζ_max
          · have hw3 : ¬ (U_lo / 2 ≤ U_ch y ∧ U_ch y ≤ 2 * U_hi) := fun h3 => hwin ⟨hw1, hw2, h3⟩
            by_cases hU1 : U_lo / 2 ≤ U_ch y
            · have hU2 : 2 * U_hi < U_ch y := lt_of_not_ge fun h => hw3 ⟨hU1, h⟩
              rw [boostWindowCutoff4_eq_zero_of_ge hU_hi hU2.le]; ring
            · push Not at hU1
              rw [boostWindowCutoff4_eq_zero_of_le hU_lo hU1.le]; ring
          · by_cases hζ1 : ζ_min / 2 ≤ ζ_ch y 0
            · have hζ2 : 2 * ζ_max < ζ_ch y 0 := lt_of_not_ge fun h => hw2 ⟨hζ1, h⟩
              rw [boostWindowCutoff4_eq_zero_of_ge hζ_max hζ2.le]; ring
            · push Not at hζ1
              rw [boostWindowCutoff4_eq_zero_of_le hζ_min hζ1.le]; ring
        · by_cases hξ1 : b_min / 2 ≤ ξ_ch y 0
          · have hξ2 : 2 * b_max < ξ_ch y 0 := lt_of_not_ge fun h => hw1 ⟨hξ1, h⟩
            rw [boostWindowCutoff4_eq_zero_of_ge hb_max hξ2.le]; ring
          · push Not at hξ1
            rw [boostWindowCutoff4_eq_zero_of_le hb_min hξ1.le]; ring
      have hΦ0 : Φ_curv y = 0 := by
        dsimp [Φ_curv]; simp [hT0]
      rw [hΦ0]
      refine ⟨by nlinarith [hC_rem_tot_nn, hF_rem_nn y], fun hgood => ?_⟩
      exfalso
      obtain ⟨hg1, hg2, hg3, hg4, hg5, hg6, _⟩ := hgood
      exact hwin ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  -- 5. Integrate over (τ, τ₀) × Vec3 to lower-bound shiftedCurvatureIntegral4 for τ ∈ (0, τ₁)
  have hb_max : 0 < b_max := lt_of_lt_of_le hb_min hbb
  let δ : ℝ := b_min * τ₀
  have hδ_pos : 0 < δ := mul_pos hb_min fc.hτ₀_pos
  let δ' : ℝ := δ / 2
  have hδ'_pos : 0 < δ' := half_pos hδ_pos
  have hδ'_lt_Vmax : δ' < S_tid.V_max := by dsimp [δ', δ]; linarith [hbτ_lt_Vmax]
  let τ₁ : ℝ := δ' / b_max
  have hτ₁_pos : 0 < τ₁ := div_pos hδ'_pos hb_max
  have hτ₁_lt_τ₀ : τ₁ < τ₀ := by
    dsimp [τ₁, δ', δ]
    rw [div_lt_iff₀ hb_max]
    nlinarith [hbb, fc.hτ₀_pos]
  -- Remainder F_rem ∈ L¹(U_col) → shiftedBulk-type uniform finite upper bound C_total on (0, τ₀)
  have hF_rem_l1 : Integrable F_rem (volume.restrict U_col) := by
    rw [← memLp_one_iff_integrable, ← ENNReal.ofReal_one]
    have hV_c1 : ContDiffOn ℝ 1 V_ch U_col := ((hV_sc.mono hU_cp).of_le (by simp))
    have hξ0_cont : ContinuousOn (fun y => ξ_ch y 0) U_col := (hdV_sm_cp 0).continuousOn.mono hU_cp
    exact memLp_indicator_optical_pullback4 fc.hf_lip fc.hr_pos fc.hτ₀_pos
      (half_pos hb_min) le_rfl hV_c1 (fun y _ => S_tid.hV_range (cp.symm y))
      hξ0_cont hξ0_pos (fun y hy => (hdV_pderiv y (hU_cp hy) 0).symm)
      S_tid.hH_rem_meas S_tid.hH_rem_nn
      (by rw [ENNReal.ofReal_one, memLp_one_iff_integrable]; exact S_tid.hH_rem_int)
  have hf_meas : Measurable f := fc.hf_lip.continuous.measurable
  let e_sh := graphShearEquiv4 f hf_meas
  let S_rect : Set (ℝ × Vec3) := Set.Ioo (0 : ℝ) τ₀ ×ˢ Metric.ball (0 : Vec3) r
  have hS_rect_meas : MeasurableSet S_rect := measurableSet_Ioo.prod Metric.isOpen_ball.measurableSet
  have hsub_rect : e_sh '' S_rect ⊆ U_col := by
    rintro _ ⟨⟨s, y'⟩, ⟨hs, hy'⟩, rfl⟩
    refine ⟨by simpa [e_sh, graphShearEquiv4_apply] using hy', ?_, ?_⟩
    · simp [e_sh, graphShearEquiv4_apply]; linarith [hs.1, hs.2, fc.hτ₀_pos]
    · simp [e_sh, graphShearEquiv4_apply]; linarith [hs.1]
  have hF_rect_l1 : Integrable (F_rem ∘ e_sh) (volume.restrict S_rect) := by
    rw [← memLp_one_iff_integrable]
    exact memLp_comp_graphShearEquiv4 hf_meas hS_rect_meas hU_open.measurableSet hsub_rect
      (memLp_one_iff_integrable.mpr hF_rem_l1)
  -- Lift (F_rem ∘ e_sh) to ℝ × Vec3 via indicator on S_rect so every τ-slice is a.e. integrable!
  let F_prod : ℝ × Vec3 → ℝ := S_rect.indicator (F_rem ∘ e_sh)
  have hF_prod_int : Integrable F_prod volume :=
    (integrable_indicator_iff hS_rect_meas).mpr hF_rect_l1
  let I_rem_tot : ℝ := ∫ p_pair : ℝ × Vec3, F_prod p_pair
  let C_total : ℝ := C_rem_tot * I_rem_tot
  -- Define J_trunc(σ) := ∫ v in Ioo (-δ') (-σ), S_tid.R_low v for σ ∈ (0, δ')
  let J_trunc : ℝ → ℝ := fun σ => ∫ v in Set.Ioo (-δ') (-σ), S_tid.R_low v
  have hJ_nn : ∀ σ : ℝ, 0 ≤ J_trunc σ :=
    fun σ => setIntegral_nonneg measurableSet_Ioo fun v _ => S_tid.hR_low_nn v
  have hJ_cont : ContinuousOn J_trunc (Set.Ioo 0 δ') := by
    intro σ₀ hσ₀
    let ε_s : ℝ := σ₀ / 2
    have hε_pos : 0 < ε_s := half_pos hσ₀.1
    have hIcc_in : Set.Icc (-δ') (-ε_s) ⊆ Set.Ioo (-S_tid.V_max) 0 := by
      intro v hv
      exact ⟨by linarith [hv.1, hδ'_lt_Vmax], by linarith [hv.2, hε_pos]⟩
    have hR_loc : ContinuousOn S_tid.R_low (Set.Icc (-δ') (-ε_s)) :=
      S_tid.hR_low_cont.mono hIcc_in
    have hprim_cont : ContinuousOn (fun b : ℝ => ∫ v in Set.Ioc (-δ') b, S_tid.R_low v)
        (Set.Icc (-δ') (-ε_s)) :=
      intervalIntegral.continuousOn_primitive (hR_loc.integrableOn_compact isCompact_Icc)
    have heq_all : J_trunc = fun σ : ℝ => ∫ v in Set.Ioc (-δ') (-σ), S_tid.R_low v := by
      ext σ; dsimp [J_trunc]; exact MeasureTheory.integral_Ioc_eq_integral_Ioo.symm
    have hneg_nhd : Set.Icc (-δ') (-ε_s) ∈ 𝓝 (-σ₀) :=
      Icc_mem_nhds (by linarith [hσ₀.2]) (by dsimp [ε_s]; linarith [hσ₀.1])
    have hc_at : ContinuousAt (fun σ => ∫ v in Set.Ioc (-δ') (-σ), S_tid.R_low v) σ₀ :=
      (hprim_cont.continuousAt hneg_nhd).comp continuous_neg.continuousAt
    rw [heq_all]
    exact hc_at.continuousWithinAt
  -- Lower bound shiftedCurvatureIntegral4(τ) ≥ c_pos * J_trunc(b_max * τ) - C_total for all τ ∈ (0, τ₁)
  let c_pos : ℝ := (volume E_good).toReal * c₀
  have hc_pos : 0 < c_pos :=
    mul_pos (ENNReal.toReal_pos hE_pos.ne' hE_fin.ne) hc₀_pos
  have hF_slice_ae : ∀ᵐ y' : Vec3, Integrable (fun s : ℝ => F_prod (s, y')) volume :=
    (integrable_swap_iff.mpr hF_prod_int).prod_right_ae
  have hI_rem_fub : I_rem_tot = ∫ y' : Vec3, (∫ s : ℝ, F_prod (s, y')) :=
    MeasureTheory.integral_prod_symm F_prod hF_prod_int
  have hshift_lower : ∀ τ ∈ Set.Ioo (0 : ℝ) τ₁,
      c_pos * J_trunc (b_max * τ) - C_total ≤
        shiftedCurvatureIntegral4 g_chart T_test f χ_sp τ₀ τ := by
    intro τ hτ
    have hτ_Ioo : τ ∈ Set.Ioo (0 : ℝ) τ₀ := ⟨hτ.1, hτ.2.trans hτ₁_lt_τ₀⟩
    -- Outer integrability of y' ↦ χ_sp y' * ∫_{Ioo τ τ₀} Φ_curv(y(s, y')) ds
    have hmem_ts : ∀ y' ∈ Metric.ball (0 : Vec3) r, ∀ s ∈ Set.Icc τ τ₀,
        joinTimeSpatial4 (f y' - s) y' ∈ U_col := by
      intro y' hy' s hs
      refine ⟨by simpa using hy', ?_, ?_⟩
      · simp; linarith [hs.1, hs.2, hτ_Ioo.1, fc.hτ₀_pos]
      · simp; linarith [hs.1, hτ_Ioo.1]
    have houter_Φ_int : Integrable
        (fun y' : Vec3 => χ_sp y' * ∫ s in Set.Ioo τ τ₀, Φ_curv (joinTimeSpatial4 (f y' - s) y'))
        volume := by
      let K_prod : Set (ℝ × Vec3) := Set.Icc τ τ₀ ×ˢ tsupport χ_sp
      have hK_prod_c : IsCompact K_prod := isCompact_Icc.prod hχ_supp
      have hshear_c : Continuous (fun p_pair : ℝ × Vec3 =>
          joinTimeSpatial4 (f p_pair.2 - p_pair.1) p_pair.2) :=
        continuous_joinTimeSpatial4.comp
          (((fc.hf_lip.continuous.comp continuous_snd).sub continuous_fst).prodMk continuous_snd)
      have hΦ_K : ContinuousOn
          (fun p_pair : ℝ × Vec3 => Φ_curv (joinTimeSpatial4 (f p_pair.2 - p_pair.1) p_pair.2))
          K_prod :=
        hΦ_curv_cont.comp hshear_c.continuousOn fun p_pair hp =>
          hmem_ts p_pair.2 (hχ_ts_ball hp.2) p_pair.1 hp.1
      obtain ⟨MΦ, hMΦ⟩ := hK_prod_c.exists_bound_of_continuousOn hΦ_K
      let BΦ : ℝ := max MΦ 0
      let μ_s : Measure ℝ := volume.restrict (Set.Ioo τ τ₀)
      let : IsFiniteMeasure μ_s := ⟨by simp [μ_s]⟩
      let S_open : Set (ℝ × Vec3) := Set.Ioo τ τ₀ ×ˢ Metric.ball (0 : Vec3) r
      have hS_op_m : MeasurableSet S_open := measurableSet_Ioo.prod Metric.isOpen_ball.measurableSet
      have hΦ_ind_m : AEStronglyMeasurable
          (S_open.indicator fun p_pair : ℝ × Vec3 =>
            Φ_curv (joinTimeSpatial4 (f p_pair.2 - p_pair.1) p_pair.2))
          (μ_s.prod (volume : Measure Vec3)) := by
        rw [aestronglyMeasurable_indicator_iff hS_op_m]
        exact (hΦ_curv_cont.comp hshear_c.continuousOn fun p_pair hp =>
          hmem_ts p_pair.2 hp.2 p_pair.1 ⟨hp.1.1.le, hp.1.2.le⟩).aestronglyMeasurable hS_op_m
      have hχ_m : AEStronglyMeasurable (fun p_pair : ℝ × Vec3 => χ_sp p_pair.2)
          (μ_s.prod (volume : Measure Vec3)) :=
        hχ_sm.continuous.aestronglyMeasurable.comp_quasiMeasurePreserving
          MeasureTheory.Measure.quasiMeasurePreserving_snd
      have hm_prod : AEStronglyMeasurable
          (fun p_pair : ℝ × Vec3 => χ_sp p_pair.2 *
            Φ_curv (joinTimeSpatial4 (f p_pair.2 - p_pair.1) p_pair.2))
          (μ_s.prod (volume : Measure Vec3)) := by
        refine (hχ_m.mul hΦ_ind_m).congr ?_
        have hae_s : ∀ᵐ p_pair : ℝ × Vec3 ∂(μ_s.prod (volume : Measure Vec3)),
            p_pair.1 ∈ Set.Ioo τ τ₀ :=
          (MeasureTheory.Measure.quasiMeasurePreserving_fst
            (μ := μ_s) (ν := (volume : Measure Vec3))).tendsto_ae.eventually
            (ae_restrict_mem measurableSet_Ioo)
        filter_upwards [hae_s] with p_pair hp1
        by_cases hp2 : p_pair.2 ∈ Metric.ball (0 : Vec3) r
        · have hpS : p_pair ∈ S_open := ⟨hp1, hp2⟩; simp [Set.indicator_of_mem hpS]
        · have hnot_ts : p_pair.2 ∉ tsupport χ_sp := fun h => hp2 (hχ_ts_ball h)
          simp [image_eq_zero_of_notMem_tsupport hnot_ts]
      have hdom : Integrable (fun p_pair : ℝ × Vec3 =>
          (1 : ℝ) * (tsupport χ_sp).indicator (fun _ => BΦ) p_pair.2)
          (μ_s.prod (volume : Measure Vec3)) := by
        have h1_s : Integrable (fun _ : ℝ => (1 : ℝ)) μ_s := integrable_const 1
        have h2_χ : Integrable ((tsupport χ_sp).indicator (fun _ : Vec3 => BΦ)) volume := by
          rw [integrable_indicator_iff (isClosed_tsupport χ_sp).measurableSet]
          let : IsFiniteMeasure (volume.restrict (tsupport χ_sp)) := ⟨by simp [hχ_supp.measure_lt_top]⟩
          exact integrable_const BΦ
        exact h1_s.mul_prod h2_χ
      have hint_p : Integrable
          (fun p_pair : ℝ × Vec3 => χ_sp p_pair.2 *
            Φ_curv (joinTimeSpatial4 (f p_pair.2 - p_pair.1) p_pair.2))
          (μ_s.prod (volume : Measure Vec3)) := by
        refine hdom.mono' hm_prod ?_
        have hae_s : ∀ᵐ p_pair : ℝ × Vec3 ∂(μ_s.prod (volume : Measure Vec3)),
            p_pair.1 ∈ Set.Ioo τ τ₀ :=
          (MeasureTheory.Measure.quasiMeasurePreserving_fst
            (μ := μ_s) (ν := (volume : Measure Vec3))).tendsto_ae.eventually
            (ae_restrict_mem measurableSet_Ioo)
        filter_upwards [hae_s] with p_pair hp1
        simp only [one_mul, Real.norm_eq_abs, abs_mul]
        by_cases hts : p_pair.2 ∈ tsupport χ_sp
        · rw [Set.indicator_of_mem hts]
          have hχ_le1 : |χ_sp p_pair.2| ≤ 1 := by
            rw [abs_of_nonneg (hχ_Icc p_pair.2).1]; exact (hχ_Icc p_pair.2).2
          have hΦ_le : |Φ_curv (joinTimeSpatial4 (f p_pair.2 - p_pair.1) p_pair.2)| ≤ BΦ := by
            have hb : |Φ_curv (joinTimeSpatial4 (f p_pair.2 - p_pair.1) p_pair.2)| ≤ MΦ := by
              simpa [Real.norm_eq_abs] using hMΦ p_pair ⟨⟨hp1.1.le, hp1.2.le⟩, hts⟩
            exact hb.trans (le_max_left MΦ 0)
          calc |χ_sp p_pair.2| * |Φ_curv (joinTimeSpatial4 (f p_pair.2 - p_pair.1) p_pair.2)|
              ≤ 1 * BΦ := mul_le_mul hχ_le1 hΦ_le (abs_nonneg _) zero_le_one
            _ = BΦ := one_mul _
        · simp [Set.indicator_of_notMem hts, image_eq_zero_of_notMem_tsupport hts]
      refine ((integrable_swap_iff.mpr hint_p).integral_prod_left).congr (Eventually.of_forall fun y' => ?_)
      dsimp only [Function.comp_apply, Prod.swap]
      rw [integral_const_mul]
    -- Outer integrability of y' ↦ E_good.indicator (fun _ => c₀ * J_trunc (b_max * τ)) y' - C_rem_tot * ∫ s, F_prod (s, y')
    have hE_ind_int : Integrable (E_good.indicator fun _ : Vec3 => c₀ * J_trunc (b_max * τ)) volume := by
      rw [integrable_indicator_iff hE_meas]
      let : IsFiniteMeasure (volume.restrict E_good) := ⟨by rw [Measure.restrict_apply_univ]; exact hE_fin⟩
      exact integrable_const _
    have hrem_outer_int : Integrable (fun y' : Vec3 => C_rem_tot * ∫ s : ℝ, F_prod (s, y')) volume :=
      (integrable_swap_iff.mpr hF_prod_int).integral_prod_left.const_mul C_rem_tot
    -- Pointwise a.e. lower bound in y' : Vec3
    have hae_y' : ∀ᵐ y' : Vec3,
        E_good.indicator (fun _ => c₀ * J_trunc (b_max * τ)) y' -
          C_rem_tot * (∫ s : ℝ, F_prod (s, y')) ≤
        χ_sp y' * (∫ s in Set.Ioo τ τ₀, Φ_curv (joinTimeSpatial4 (f y' - s) y')) := by
      filter_upwards [hF_slice_ae] with y' hF_y'
      have hF_y'_nn : 0 ≤ ∫ s : ℝ, F_prod (s, y') :=
        integral_nonneg fun s => Set.indicator_nonneg (fun _ _ => hF_rem_nn _) _
      by_cases hyE : y' ∈ E_good
      · -- Good ray y' ∈ E_good!
        rw [Set.indicator_of_mem hyE, hχ_one_K y' (hE_sub_K hyE), one_mul]
        have hy_ball : y' ∈ Metric.ball (0 : Vec3) r := by
          have hk := hE_sub_K hyE
          rw [Metric.mem_closedBall, dist_zero_right] at hk
          rw [Metric.mem_ball, dist_zero_right]; linarith [fc.hr_pos]
        have hpath_c : Continuous (fun s : ℝ => joinTimeSpatial4 (f y' - s) y') :=
          continuous_joinTimeSpatial4.comp ((continuous_const.sub continuous_id).prodMk continuous_const)
        have hΦ_s_int : IntegrableOn (fun s : ℝ => Φ_curv (joinTimeSpatial4 (f y' - s) y'))
            (Set.Ioo τ τ₀) volume :=
          ((hΦ_curv_cont.comp hpath_c.continuousOn fun s hs =>
            hmem_ts y' hy_ball s hs).integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
        have hF_s_int : IntegrableOn (fun s : ℝ => F_rem (joinTimeSpatial4 (f y' - s) y'))
            (Set.Ioo τ τ₀) volume := by
          have hsub_y' : IntegrableOn (fun s : ℝ => F_prod (s, y')) (Set.Ioo τ τ₀) volume :=
            hF_y'.integrableOn
          refine hsub_y'.congr_fun (fun s hs => ?_) measurableSet_Ioo
          have hpS : (s, y') ∈ S_rect := ⟨⟨lt_of_lt_of_le hτ_Ioo.1 hs.1.le, hs.2⟩, hy_ball⟩
          simp [F_prod, Set.indicator_of_mem hpS, e_sh, graphShearEquiv4_apply]
        let φ_V : ℝ → ℝ := fun s => V_ch (joinTimeSpatial4 (f y' - s) y')
        have hφV_c : ContinuousOn φ_V (Set.Icc τ τ₀) :=
          ((hV_sc.continuousOn.mono hU_cp).comp hpath_c.continuousOn
            fun s hs => hmem_ts y' hy_ball s hs)
        have hR_s_c : ContinuousOn
            (fun s : ℝ => c₀ * (ξ_ch (joinTimeSpatial4 (f y' - s) y') 0 * S_tid.R_low (φ_V s)))
            (Set.Icc τ τ₀) :=
          continuousOn_const.mul
            ((((hdV_sm_cp 0).continuousOn.mono hU_cp).comp hpath_c.continuousOn
              fun s hs => hmem_ts y' hy_ball s hs).mul
              (S_tid.hR_low_cont.comp hφV_c fun s _ => S_tid.hV_range _))
        have hR_s_int : IntegrableOn
            (fun s : ℝ => c₀ * (ξ_ch (joinTimeSpatial4 (f y' - s) y') 0 * S_tid.R_low (φ_V s)))
            (Set.Ioo τ τ₀) volume :=
          (hR_s_c.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
        have hmono_s :
            (∫ s in Set.Ioo τ τ₀, c₀ * (ξ_ch (joinTimeSpatial4 (f y' - s) y') 0 * S_tid.R_low (φ_V s))) -
            C_rem_tot * (∫ s in Set.Ioo τ τ₀, F_rem (joinTimeSpatial4 (f y' - s) y')) ≤
            ∫ s in Set.Ioo τ τ₀, Φ_curv (joinTimeSpatial4 (f y' - s) y') := by
          rw [← integral_const_mul, ← integral_sub hR_s_int (hF_s_int.const_mul C_rem_tot)]
          refine setIntegral_mono_on (hR_s_int.sub (hF_s_int.const_mul C_rem_tot)) hΦ_s_int
            measurableSet_Ioo fun s hs => ?_
          have hy_s := hmem_ts y' hy_ball s ⟨hs.1.le, hs.2.le⟩
          exact (hΦ_lower_all _ hy_s).2 (htube_bounds y' hyE s ⟨lt_of_lt_of_le hτ_Ioo.1 hs.1.le, hs.2.le⟩)
        have hF_le_full :
            (∫ s in Set.Ioo τ τ₀, F_rem (joinTimeSpatial4 (f y' - s) y')) ≤
            ∫ s : ℝ, F_prod (s, y') := by
          have heq_sub : (∫ s in Set.Ioo τ τ₀, F_rem (joinTimeSpatial4 (f y' - s) y')) =
              ∫ s in Set.Ioo τ τ₀, F_prod (s, y') := by
            refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
            have hpS : (s, y') ∈ S_rect := ⟨⟨lt_of_lt_of_le hτ_Ioo.1 hs.1.le, hs.2⟩, hy_ball⟩
            simp [F_prod, Set.indicator_of_mem hpS, e_sh, graphShearEquiv4_apply]
          rw [heq_sub]
          exact setIntegral_le_integral hF_y'
            (Eventually.of_forall fun s => Set.indicator_nonneg (fun _ _ => hF_rem_nn _) _)
        -- 1D change of variables along φ_V on Ioo τ τ₀ gives J_trunc (b_max * τ) ≤ ∫_{Ioo τ τ₀} ξ_0 * R_low(φ_V s)
        have hJ_le_ray : J_trunc (b_max * τ) ≤
            ∫ s in Set.Ioo τ τ₀, ξ_ch (joinTimeSpatial4 (f y' - s) y') 0 * S_tid.R_low (φ_V s) := by
          have hφV_d : ∀ s ∈ Set.Icc τ τ₀,
              HasDerivAt φ_V (-ξ_ch (joinTimeSpatial4 (f y' - s) y') 0) s := by
            intro s hs
            have hy_s := hmem_ts y' hy_ball s hs
            have hdiff : DifferentiableAt ℝ V_ch (joinTimeSpatial4 (f y' - s) y') :=
              ((hV_sc.mono hU_cp).differentiableOn (by simp)).differentiableAt (hU_open.mem_nhds hy_s)
            have hp0 : pderiv4 0 V_ch (joinTimeSpatial4 (f y' - s) y') =
                ξ_ch (joinTimeSpatial4 (f y' - s) y') 0 := (hdV_pderiv _ (hU_cp hy_s) 0).symm
            dsimp [φ_V]; rw [← hp0]; exact hasDerivAt_shifted_time hdiff
          have hφV_anti : StrictAntiOn φ_V (Set.Icc τ τ₀) := by
            refine strictAntiOn_of_deriv_neg (convex_Icc τ τ₀) hφV_c fun s hs => ?_
            rw [interior_Icc] at hs
            rw [(hφV_d s ⟨hs.1.le, hs.2.le⟩).deriv]
            linarith [hξ0_pos _ (hmem_ts y' hy_ball s ⟨hs.1.le, hs.2.le⟩)]
          have hIoo_in_img : Set.Ioo (-δ') (-b_max * τ) ⊆ φ_V '' Set.Ioo τ τ₀ := by
            intro v hv
            have hV_hi : -b_max * τ ≤ φ_V τ := (htube_V y' hyE).2 τ hτ_Ioo
            have hV_lo : φ_V τ₀ ≤ -δ' := by
              have h0 := (htube_V y' hyE).1
              dsimp [δ', δ]; linarith [hδ_pos, h0]
            have hv_Icc : v ∈ Set.Icc (φ_V τ₀) (φ_V τ) :=
              ⟨hV_lo.trans hv.1.le, hv.2.le.trans hV_hi⟩
            have hivt := isPreconnected_Icc.intermediate_value
              (⟨hτ_Ioo.2.le, le_rfl⟩ : τ₀ ∈ Set.Icc τ τ₀)
              (⟨le_rfl, hτ_Ioo.2.le⟩ : τ ∈ Set.Icc τ τ₀) hφV_c hv_Icc
            rcases hivt with ⟨s, hs_Icc, rfl⟩
            refine ⟨s, ⟨?_, ?_⟩, rfl⟩
            · exact lt_of_le_of_ne hs_Icc.1 fun heq => by subst heq; linarith [hv.2, hV_hi]
            · exact lt_of_le_of_ne hs_Icc.2 fun heq => by subst heq; linarith [hv.1, hV_lo]
          have hR_Ioo_int : IntegrableOn S_tid.R_low (Set.Ioo (-δ') (-b_max * τ)) volume := by
            have hIcc_in : Set.Icc (-δ') (-b_max * τ) ⊆ Set.Ioo (-S_tid.V_max) 0 := by
              intro v hv
              exact ⟨by linarith [hv.1, hδ'_lt_Vmax], by nlinarith [hv.2, hb_max, hτ.1]⟩
            exact ((S_tid.hR_low_cont.mono hIcc_in).integrableOn_compact isCompact_Icc).mono_set
              Set.Ioo_subset_Icc_self
          have hR_ray_int : IntegrableOn
              (fun s : ℝ => ξ_ch (joinTimeSpatial4 (f y' - s) y') 0 * S_tid.R_low (φ_V s))
              (Set.Ioo τ τ₀) volume := by
            have hc1 : IntegrableOn
                (fun s : ℝ => c₀⁻¹ * (c₀ * (ξ_ch (joinTimeSpatial4 (f y' - s) y') 0 * S_tid.R_low (φ_V s))))
                (Set.Ioo τ τ₀) volume := hR_s_int.const_mul c₀⁻¹
            exact IntegrableOn.congr_fun hc1
              (fun s _ => inv_mul_cancel_left₀ hc₀_pos.ne' _) measurableSet_Ioo
          have hlin_le :
              (∫⁻ v in Set.Ioo (-δ') (-b_max * τ), ENNReal.ofReal (S_tid.R_low v)) ≤
              ∫⁻ s in Set.Ioo τ τ₀,
                ENNReal.ofReal (ξ_ch (joinTimeSpatial4 (f y' - s) y') 0 * S_tid.R_low (φ_V s)) := by
            calc (∫⁻ v in Set.Ioo (-δ') (-b_max * τ), ENNReal.ofReal (S_tid.R_low v))
                ≤ ∫⁻ v in φ_V '' Set.Ioo τ τ₀, ENNReal.ofReal (S_tid.R_low v) :=
                  lintegral_mono_set hIoo_in_img
              _ = ∫⁻ s in Set.Ioo τ τ₀,
                    ENNReal.ofReal |-ξ_ch (joinTimeSpatial4 (f y' - s) y') 0| *
                      ENNReal.ofReal (S_tid.R_low (φ_V s)) := by
                  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
                    (fun s hs => (hφV_d s ⟨hs.1.le, hs.2.le⟩).hasDerivWithinAt)
                    (hφV_anti.injOn.mono Set.Ioo_subset_Icc_self)
                    (fun v => ENNReal.ofReal (S_tid.R_low v))]
              _ = ∫⁻ s in Set.Ioo τ τ₀,
                    ENNReal.ofReal (ξ_ch (joinTimeSpatial4 (f y' - s) y') 0 * S_tid.R_low (φ_V s)) := by
                  refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
                  have hp := hξ0_pos _ (hmem_ts y' hy_ball s ⟨hs.1.le, hs.2.le⟩)
                  rw [abs_neg, abs_of_pos hp, ENNReal.ofReal_mul hp.le]
          have hray_ae_nn : ∀ᵐ s ∂(volume.restrict (Set.Ioo τ τ₀)),
              0 ≤ ξ_ch (joinTimeSpatial4 (f y' - s) y') 0 * S_tid.R_low (φ_V s) := by
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
            exact mul_nonneg (hξ0_pos _ (hmem_ts y' hy_ball s ⟨hs.1.le, hs.2.le⟩)).le
              (S_tid.hR_low_nn _)
          rw [← ofReal_integral_eq_lintegral_ofReal hR_Ioo_int
              (Eventually.of_forall fun v => S_tid.hR_low_nn v),
            ← ofReal_integral_eq_lintegral_ofReal hR_ray_int hray_ae_nn] at hlin_le
          have hray_int_nn : 0 ≤ ∫ s in Set.Ioo τ τ₀,
              ξ_ch (joinTimeSpatial4 (f y' - s) y') 0 * S_tid.R_low (φ_V s) :=
            integral_nonneg_of_ae hray_ae_nn
          have hneg_eq : -(b_max * τ) = -b_max * τ := by ring
          dsimp only [J_trunc]
          rw [hneg_eq]
          exact (ENNReal.ofReal_le_ofReal_iff hray_int_nn).mp hlin_le
        rw [integral_const_mul] at hmono_s
        nlinarith [hc₀_pos, hJ_le_ray, hmono_s, hF_le_full, hC_rem_tot_nn]
      · -- General ray y' ∉ E_good!
        rw [Set.indicator_of_notMem hyE, zero_sub]
        by_cases hts : y' ∈ tsupport χ_sp
        · have hy_ball : y' ∈ Metric.ball (0 : Vec3) r := hχ_ts_ball hts
          have hpath_c : Continuous (fun s : ℝ => joinTimeSpatial4 (f y' - s) y') :=
            continuous_joinTimeSpatial4.comp
              ((continuous_const.sub continuous_id).prodMk continuous_const)
          have hΦ_s_int : IntegrableOn (fun s : ℝ => Φ_curv (joinTimeSpatial4 (f y' - s) y'))
              (Set.Ioo τ τ₀) volume :=
            ((hΦ_curv_cont.comp hpath_c.continuousOn fun s hs =>
              hmem_ts y' hy_ball s hs).integrableOn_compact isCompact_Icc).mono_set
              Set.Ioo_subset_Icc_self
          have hF_s_int : IntegrableOn (fun s : ℝ => F_rem (joinTimeSpatial4 (f y' - s) y'))
              (Set.Ioo τ τ₀) volume := by
            have hsub_y' : IntegrableOn (fun s : ℝ => F_prod (s, y')) (Set.Ioo τ τ₀) volume :=
              hF_y'.integrableOn
            refine hsub_y'.congr_fun (fun s hs => ?_) measurableSet_Ioo
            have hpS : (s, y') ∈ S_rect := ⟨⟨lt_of_lt_of_le hτ_Ioo.1 hs.1.le, hs.2⟩, hy_ball⟩
            simp [F_prod, Set.indicator_of_mem hpS, e_sh, graphShearEquiv4_apply]
          have hF_le_full :
              (∫ s in Set.Ioo τ τ₀, F_rem (joinTimeSpatial4 (f y' - s) y')) ≤
              ∫ s : ℝ, F_prod (s, y') := by
            have heq_sub : (∫ s in Set.Ioo τ τ₀, F_rem (joinTimeSpatial4 (f y' - s) y')) =
                ∫ s in Set.Ioo τ τ₀, F_prod (s, y') := by
              refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
              have hpS : (s, y') ∈ S_rect := ⟨⟨lt_of_lt_of_le hτ_Ioo.1 hs.1.le, hs.2⟩, hy_ball⟩
              simp [F_prod, Set.indicator_of_mem hpS, e_sh, graphShearEquiv4_apply]
            rw [heq_sub]
            exact setIntegral_le_integral hF_y'
              (Eventually.of_forall fun s => Set.indicator_nonneg (fun _ _ => hF_rem_nn _) _)
          have hΦ_ge_s : (-C_rem_tot) * (∫ s in Set.Ioo τ τ₀, F_rem (joinTimeSpatial4 (f y' - s) y')) ≤
              ∫ s in Set.Ioo τ τ₀, Φ_curv (joinTimeSpatial4 (f y' - s) y') := by
            rw [← integral_const_mul]
            refine setIntegral_mono_on (hF_s_int.const_mul (-C_rem_tot)) hΦ_s_int
              measurableSet_Ioo fun s hs => ?_
            exact (hΦ_lower_all _ (hmem_ts y' hy_ball s ⟨hs.1.le, hs.2.le⟩)).1
          have h1 : (-C_rem_tot) * (∫ s : ℝ, F_prod (s, y')) ≤
              ∫ s in Set.Ioo τ τ₀, Φ_curv (joinTimeSpatial4 (f y' - s) y') := by
            nlinarith [hC_rem_tot_nn, hF_le_full, hΦ_ge_s]
          have h2 := mul_le_mul_of_nonneg_left h1 (hχ_Icc y').1
          have hprod_nn : 0 ≤ C_rem_tot * (∫ s : ℝ, F_prod (s, y')) :=
            mul_nonneg hC_rem_tot_nn hF_y'_nn
          nlinarith [(hχ_Icc y').2, hprod_nn, h2]
        · rw [image_eq_zero_of_notMem_tsupport hts, zero_mul]
          nlinarith [hC_rem_tot_nn, hF_y'_nn]
    have hint_le := integral_mono_ae (hE_ind_int.sub hrem_outer_int) houter_Φ_int hae_y'
    simp only [Pi.sub_apply] at hint_le
    rw [integral_sub hE_ind_int hrem_outer_int, integral_indicator hE_meas,
      setIntegral_const, integral_const_mul, ← hI_rem_fub] at hint_le
    simp only [Measure.real, smul_eq_mul] at hint_le
    have hlhs_eq : (volume E_good).toReal * (c₀ * J_trunc (b_max * τ)) - C_rem_tot * I_rem_tot =
        c_pos * J_trunc (b_max * τ) - C_total := by
      dsimp [c_pos, C_total]; ring
    rw [hlhs_eq] at hint_le
    exact hint_le
  -- 6. Deduce MemLp J_trunc (ofReal p) (volume.restrict (Ioo 0 δ')) and contradict h_blowup
  let μ_τ₁ : Measure ℝ := volume.restrict (Set.Ioo 0 τ₁)
  let : IsFiniteMeasure μ_τ₁ := ⟨by simp [μ_τ₁]⟩
  have hI_sub : MemLp (shiftedCurvatureIntegral4 g_chart T_test f χ_sp τ₀)
      (ENNReal.ofReal p) μ_τ₁ :=
    hI_memLp.mono_measure (Measure.restrict_mono (Set.Ioo_subset_Ioo_right hτ₁_lt_τ₀.le) le_rfl)
  have hconst_lp : MemLp (fun _ : ℝ => C_total) (ENNReal.ofReal p) μ_τ₁ :=
    memLp_const C_total
  have hdom_lp : MemLp
      (fun τ : ℝ => c_pos⁻¹ * (|shiftedCurvatureIntegral4 g_chart T_test f χ_sp τ₀ τ| + |C_total|))
      (ENNReal.ofReal p) μ_τ₁ :=
    ((hI_sub.norm).add (hconst_lp.norm)).const_mul c_pos⁻¹
  have hbτ₁_eq : b_max * τ₁ = δ' := by
    dsimp [τ₁]; exact mul_div_cancel₀ δ' hb_max.ne'
  have hJp_aes : AEStronglyMeasurable (fun τ : ℝ => J_trunc (b_max * τ)) μ_τ₁ := by
    refine (hJ_cont.comp (continuous_const.mul continuous_id).continuousOn ?_).aestronglyMeasurable
      measurableSet_Ioo
    intro τ hτ
    rw [← hbτ₁_eq]
    exact ⟨mul_pos hb_max hτ.1, mul_lt_mul_of_pos_left hτ.2 hb_max⟩
  have hJ_pull : MemLp (fun τ : ℝ => J_trunc (b_max * τ)) (ENNReal.ofReal p) μ_τ₁ := by
    refine hdom_lp.mono' hJp_aes ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    rw [Real.norm_eq_abs, abs_of_nonneg (hJ_nn (b_max * τ))]
    have hlo := hshift_lower τ hτ
    have h1 : c_pos * J_trunc (b_max * τ) ≤
        |shiftedCurvatureIntegral4 g_chart T_test f χ_sp τ₀ τ| + |C_total| := by
      linarith [le_abs_self (shiftedCurvatureIntegral4 g_chart T_test f χ_sp τ₀ τ),
        le_abs_self C_total, hlo]
    calc J_trunc (b_max * τ)
        = c_pos⁻¹ * (c_pos * J_trunc (b_max * τ)) := by
          rw [inv_mul_cancel_left₀ hc_pos.ne']
      _ ≤ c_pos⁻¹ * (|shiftedCurvatureIntegral4 g_chart T_test f χ_sp τ₀ τ| + |C_total|) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc_pos.le)
  have hJ_lp : MemLp J_trunc (ENNReal.ofReal p) (volume.restrict (Set.Ioo 0 δ')) := by
    rw [← hbτ₁_eq]
    exact memLp_rescale_Ioo4 hb_max hτ₁_pos hp1.le
      (by rwa [hbτ₁_eq]) (fun σ _ => hJ_nn σ) hJ_pull
  exact h_blowup δ' ⟨hδ'_pos, hδ'_lt_Vmax⟩ hJ_lp

end TruthMines.StrongCosmicCensorship
