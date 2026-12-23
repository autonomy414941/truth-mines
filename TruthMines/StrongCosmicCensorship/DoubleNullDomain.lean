module

public import TruthMines.StrongCosmicCensorship.DoubleNullCurvatureObstruction
public import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Diagonal Double-Null Horizon Domains, Causal Diamonds, Curvature Formulas, and Reflection Extensions

Shared geometric and analytical infrastructure on the four-dimensional future horizon domain
`futureHorizonDomain4 = (-1, +∞)_u × (-1, 0)_v × ℝ²` for Main Theorems II and III:

1. Downward monotonicity of `HasWeakChartDerivativesInLpLoc4`, `IsFutureC0W1pLocExtendible4`, and
   `futureSobolevSpectrum4` (`1 ≤ p₁ ≤ p₂`).
2. Connected open horizon and two-sided reflection domains (`futureHorizonDomain4`,
   `extHorizonDomain4 V_max`), diagonal double-null Lorentzian realization (`DiagDoubleNullData4`),
   and compact smooth causal diamonds (`DiagDoubleNullData4.hasCompactCausalDiamonds`).
3. Exact coordinate Christoffel symbols, Riemann/Ricci tensors, lowered Riemann components, and a
   general constructor for `IntrinsicDoubleNullTidalStructure4` on diagonal double-null spacetimes.
4. General even-reflection `C⁰ ∩ W^{1,p}_{loc}` future extension theorem across `{w = 0}` onto
   `extHorizonDomain4 V_max` across the entire maximal `C^∞` atlas via `C^∞` regularized reflection
   `w ↦ -√(w² + ε²)` and monotone `L^p` envelope domination.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Bundle MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal BigOperators Matrix

namespace TruthMines.StrongCosmicCensorship

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.ChartFrame
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.BlackHoleUniqueness
open TruthMines.BlackHoleUniqueness.ManifoldConnection
open TruthMines.BlackHoleUniqueness.ManifoldCurvature
open TruthMines.BlackHoleUniqueness.ManifoldVacuum
open TruthMines.BlackHoleUniqueness.ManifoldKilling.OpenModel

local notation "I₄" => 𝓘(ℝ, Vec4)

/-! ## Section 1: Sobolev Spectrum Monotonicity and Open Horizon Domains -/

/-- Distributional `W^{1,p}_{loc}` chart regularity is monotone decreasing in the integrability
exponent `1 ≤ p₁ ≤ p₂` on compact sets. -/
theorem hasWeakChartDerivativesInLpLoc4_mono
    {M_ext : Type*} [TopologicalSpace M_ext] [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {p₁ p₂ : ℝ}
    (_hp₁ : 1 ≤ p₁) (hpp : p₁ ≤ p₂)
    (h : HasWeakChartDerivativesInLpLoc4 g_ext p₂) :
    HasWeakChartDerivativesInLpLoc4 g_ext p₁ := by
  intro c hc
  obtain ⟨D, hLp, hweak⟩ := h c hc
  refine ⟨D, fun K hK hKc σ μ ν => ?_, hweak⟩
  let : IsFiniteMeasure (volume.restrict K) :=
    ⟨(volume.restrict_apply_univ K).trans_lt hK.measure_lt_top⟩
  exact (hLp K hK hKc σ μ ν).mono_exponent
    (ENNReal.ofReal_le_ofReal hpp)

/-- Future `C⁰ ∩ W^{1,p}_{loc}` extendibility is downward-monotone in `p`: if `(M, g, T)` is
future `C⁰ ∩ W^{1,p₂}_{loc}`-extendible and `1 ≤ p₁ ≤ p₂`, then `(M, g, T)` is future
`C⁰ ∩ W^{1,p₁}_{loc}`-extendible. -/
theorem isFutureC0W1pLocExtendible4_mono
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g} {p₁ p₂ : ℝ}
    (hp₁ : 1 ≤ p₁) (hpp : p₁ ≤ p₂)
    (h : IsFutureC0W1pLocExtendible4 g T p₂) :
    IsFutureC0W1pLocExtendible4 g T p₁ := by
  rcases h with ⟨M_ext, ts, hT2, cs, hMan, hConn, g_ext, ι, hw2, hfb⟩
  let : TopologicalSpace M_ext := ts
  let : ChartedSpace Vec4 M_ext := cs
  exact ⟨M_ext, ts, hT2, cs, hMan, hConn, g_ext, ι,
    ⟨hp₁, hw2.toC0, hasWeakChartDerivativesInLpLoc4_mono hp₁ hpp hw2.weak_w1p⟩, hfb⟩

/-- `futureSobolevSpectrum4 g T` is downward-closed inside `[1, ∞)`. -/
theorem futureSobolevSpectrum4_downward_closed
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation4 g} {p₁ p₂ : ℝ}
    (hp₁ : 1 ≤ p₁) (hpp : p₁ ≤ p₂)
    (hp₂_mem : p₂ ∈ futureSobolevSpectrum4 g T) :
    p₁ ∈ futureSobolevSpectrum4 g T :=
  ⟨hp₁, isFutureC0W1pLocExtendible4_mono hp₁ hpp hp₂_mem.2⟩

/-- Future outgoing-complete double-null open horizon domain
`(-1, +∞)_u × (-1, 0)_v × ℝ² = {z ∈ ℝ⁴ | -1 < z₀ ∧ -1 < z₁ ∧ z₁ < 0}`. -/
def futureHorizonDomain4 : TopologicalSpace.Opens Vec4 :=
  ⟨{z : Vec4 | -1 < z 0 ∧ -1 < z 1 ∧ z 1 < 0}, by
    have c0 : Continuous fun z : Vec4 => z 0 := PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 0
    have c1 : Continuous fun z : Vec4 => z 1 := PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 1
    exact (isOpen_lt continuous_const c0).inter
      ((isOpen_lt continuous_const c1).inter (isOpen_lt c1 continuous_const))⟩

/-- Two-sided open horizon extension domain
`(-1, +∞)_u × (-V_max, V_max)_w × ℝ² = {z ∈ ℝ⁴ | -1 < z₀ ∧ -V_max < z₁ ∧ z₁ < V_max}`. -/
def extHorizonDomain4 (V_max : ℝ) : TopologicalSpace.Opens Vec4 :=
  ⟨{z : Vec4 | -1 < z 0 ∧ -V_max < z 1 ∧ z 1 < V_max}, by
    have c0 : Continuous fun z : Vec4 => z 0 := PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 0
    have c1 : Continuous fun z : Vec4 => z 1 := PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 1
    exact (isOpen_lt continuous_const c0).inter
      ((isOpen_lt continuous_const c1).inter (isOpen_lt c1 continuous_const))⟩

lemma convex_lt_band_helper {x y c : ℝ} (hx : c < x) (hy : c < y)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    c < a * x + b * y := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by linarith
    subst hb1; linarith
  · have h1 : a * c < a * x := mul_lt_mul_of_pos_left hx ha'
    have h2 : b * c ≤ b * y := mul_le_mul_of_nonneg_left hy.le hb
    calc c = (a + b) * c := by rw [hab, one_mul]
      _ = a * c + b * c := add_mul a b c
      _ < a * x + b * y := add_lt_add_of_lt_of_le h1 h2

lemma convex_gt_band_helper {x y c : ℝ} (hx : x < c) (hy : y < c)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * x + b * y < c := by
  have := convex_lt_band_helper (neg_lt_neg hx) (neg_lt_neg hy) ha hb hab
  linarith

lemma convex_futureHorizonDomain4 : Convex ℝ (futureHorizonDomain4 : Set Vec4) := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hx0, hx1, hx2⟩
  rcases hy with ⟨hy0, hy1, hy2⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa using convex_lt_band_helper hx0 hy0 ha hb hab
  · simpa using convex_lt_band_helper hx1 hy1 ha hb hab
  · simpa using convex_gt_band_helper hx2 hy2 ha hb hab

lemma convex_extHorizonDomain4 (V_max : ℝ) : Convex ℝ (extHorizonDomain4 V_max : Set Vec4) := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hx0, hx1, hx2⟩
  rcases hy with ⟨hy0, hy1, hy2⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa using convex_lt_band_helper hx0 hy0 ha hb hab
  · simpa using convex_lt_band_helper hx1 hy1 ha hb hab
  · simpa using convex_gt_band_helper hx2 hy2 ha hb hab

instance connectedSpace_futureHorizonDomain4 : ConnectedSpace futureHorizonDomain4 := by
  have hne : (futureHorizonDomain4 : Set Vec4).Nonempty :=
    ⟨mkVec4 0 (-1 / 2) 0 0, by simp [futureHorizonDomain4, mkVec4]; norm_num⟩
  exact isConnected_iff_connectedSpace.mp ⟨hne, convex_futureHorizonDomain4.isPreconnected⟩

lemma connectedSpace_extHorizonDomain4 {V_max : ℝ} (hV : 0 < V_max) :
    ConnectedSpace (extHorizonDomain4 V_max) := by
  have hne : (extHorizonDomain4 V_max : Set Vec4).Nonempty :=
    ⟨mkVec4 0 0 0 0, by simp [extHorizonDomain4, mkVec4, hV]⟩
  exact isConnected_iff_connectedSpace.mp ⟨hne, (convex_extHorizonDomain4 V_max).isPreconnected⟩

/-- Continuous bilinear form families on an open Euclidean domain `U : Opens Vec4` induce
continuous bundle sections of `TangentSpace I₄ z →L[ℝ] TangentSpace I₄ z →L[ℝ] ℝ`. -/
lemma open_continuous_bilinear4 (U : TopologicalSpace.Opens Vec4)
    {A : U → Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ} (hA : Continuous A) :
    Continuous (fun x : U => (TotalSpace.mk' (Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ) x (A x) :
      Bundle.TotalSpace (Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ)
        (fun z : U => TangentSpace I₄ z →L[ℝ] TangentSpace I₄ z →L[ℝ] ℝ))) := by
  rw [← contMDiff_zero_iff (I := I₄) (I' := (𝓘(ℝ, Vec4)).prod 𝓘(ℝ, Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ))]
  intro x
  rw [contMDiffAt_section]
  convert ((contMDiff_zero_iff (I := I₄)
      (I' := 𝓘(ℝ, Vec4 →L[ℝ] Vec4 →L[ℝ] ℝ))).mpr hA x) using 1
  funext y
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  simp [ContinuousLinearMap.inCoordinates, hom_trivializationAt_apply, open_triv_inv,
    Trivialization.linearMapAt_apply]
  split_ifs with hc
  · rfl
  · exact False.elim (hc ⟨mem_chart_source Vec4 y, Set.mem_univ _⟩)

/-- A constant tangent vector `v₀ : Vec4` on a nonempty open Euclidean domain `U : Opens Vec4`
defines a continuous tangent bundle section. -/
lemma open_continuous_const_vec4 (U : TopologicalSpace.Opens Vec4) (v₀ : Vec4) :
    Continuous (fun x : U => (TotalSpace.mk' Vec4 x v₀ :
      Bundle.TotalSpace Vec4 (TangentSpace I₄ : U → Type _))) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hsm := AtlasChart.field_smooth (chartAt Vec4 x)
    (IsManifold.chart_mem_maximalAtlas x) v₀ (mem_chart_source Vec4 x)
  have heq : (fun y : U => (TotalSpace.mk' Vec4 y
      (AtlasChart.field (chartAt Vec4 x) v₀ y) :
      Bundle.TotalSpace Vec4 (TangentSpace I₄ : U → Type _))) =
      (fun y : U => TotalSpace.mk' Vec4 y v₀) := by
    funext y
    rw [open_frame U v₀]
  rw [← heq]
  exact hsm.continuousAt

/-! ## Section 2: Diagonal Double-Null Matrices, Lorentzian Realization, and Causal Diamonds -/

/-- `4 × 4` diagonal double-null metric matrix
`g = -4 a du dv + f₁ dx² + f₂ dy²` (`g₀₁ = g₁₀ = -2 a, g₂₂ = f₁, g₃₃ = f₂`). -/
def diagDoubleNullMat4 (a f₁ f₂ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(0 : ℝ), -2 * a, 0, 0;
     -2 * a, 0, 0, 0;
     0, 0, f₁, 0;
     0, 0, 0, f₂]

/-- Explicit `4 × 4` inverse of `diagDoubleNullMat4 a f₁ f₂`. -/
def diagDoubleNullInvMat4 (a f₁ f₂ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(0 : ℝ), -(1 / (2 * a)), 0, 0;
     -(1 / (2 * a)), 0, 0, 0;
     0, 0, 1 / f₁, 0;
     0, 0, 0, 1 / f₂]

lemma diagDoubleNullMat4_isSymm (a f₁ f₂ : ℝ) :
    (diagDoubleNullMat4 a f₁ f₂).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagDoubleNullMat4]

lemma diagDoubleNullMat4_det (a f₁ f₂ : ℝ) :
    (diagDoubleNullMat4 a f₁ f₂).det = -4 * a ^ 2 * f₁ * f₂ := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [diagDoubleNullMat4, Matrix.det_fin_three, Fin.succAbove]
  ring

lemma diagDoubleNullMat4_mul_inv {a f₁ f₂ : ℝ}
    (ha : a ≠ 0) (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0) :
    diagDoubleNullMat4 a f₁ f₂ * diagDoubleNullInvMat4 a f₁ f₂ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagDoubleNullMat4, diagDoubleNullInvMat4, Matrix.mul_apply, Fin.sum_univ_four]
  · field_simp [ha]
  · field_simp [ha]
  · exact mul_inv_cancel₀ hf₁
  · exact mul_inv_cancel₀ hf₂

lemma diagDoubleNullMat4_inv {a f₁ f₂ : ℝ}
    (ha : a ≠ 0) (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0) :
    (diagDoubleNullMat4 a f₁ f₂)⁻¹ = diagDoubleNullInvMat4 a f₁ f₂ :=
  Matrix.inv_eq_right_inv (diagDoubleNullMat4_mul_inv ha hf₁ hf₂)

lemma bilinForm4_diagDoubleNullMat4 (a f₁ f₂ : ℝ) (u v : Vec4) :
    bilinForm4 (diagDoubleNullMat4 a f₁ f₂) u v =
      -2 * a * (u 0 * v 1 + u 1 * v 0) + f₁ * (u 2 * v 2) + f₂ * (u 3 * v 3) := by
  unfold bilinForm4
  simp [Fin.sum_univ_four, diagDoubleNullMat4]
  ring

lemma matrixPair4_diagDoubleNullMat4 (a f₁ f₂ : ℝ) (u v : Vec4) :
    matrixPair4 (diagDoubleNullMat4 a f₁ f₂) u v =
      -2 * a * (u 0 * v 1 + u 1 * v 0) + f₁ * (u 2 * v 2) + f₂ * (u 3 * v 3) := by
  rw [matrixPair4_eq_bilinForm4, bilinForm4_diagDoubleNullMat4]

/-- Pointwise Lorentzian index-one certificate `(-, +, +, +)` for `diagDoubleNullMat4 a f₁ f₂`
whenever `a > 0, f₁ > 0, f₂ > 0`. -/
lemma isLorentzianMatrix4_diagDoubleNull {a f₁ f₂ : ℝ}
    (ha : 0 < a) (hf₁ : 0 < f₁) (hf₂ : 0 < f₂) :
    IsLorentzianMatrix4 (diagDoubleNullMat4 a f₁ f₂) where
  isSymm := diagDoubleNullMat4_isSymm a f₁ f₂
  det_neg := by
    rw [diagDoubleNullMat4_det]
    have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
    nlinarith [mul_pos (mul_pos ha2 hf₁) hf₂]
  timelike_exists := by
    refine ⟨mkVec4 1 1 0 0, ?_⟩
    unfold quadForm4
    rw [bilinForm4_diagDoubleNullMat4]
    simp [mkVec4]
    linarith
  spacelike3_exists := by
    refine ⟨mkVec4 1 (-1) 0 0, mkVec4 0 0 1 0, mkVec4 0 0 0 1, ?_⟩
    intro c₁ c₂ c₃ hne
    unfold quadForm4
    rw [bilinForm4_diagDoubleNullMat4]
    have h0 : (c₁ • mkVec4 1 (-1) 0 0 + c₂ • mkVec4 0 0 1 0 + c₃ • mkVec4 0 0 0 1) 0 = c₁ := by
      simp [mkVec4]
    have h1 : (c₁ • mkVec4 1 (-1) 0 0 + c₂ • mkVec4 0 0 1 0 + c₃ • mkVec4 0 0 0 1) 1 = -c₁ := by
      simp [mkVec4]
    have h2 : (c₁ • mkVec4 1 (-1) 0 0 + c₂ • mkVec4 0 0 1 0 + c₃ • mkVec4 0 0 0 1) 2 = c₂ := by
      simp [mkVec4]
    have h3 : (c₁ • mkVec4 1 (-1) 0 0 + c₂ • mkVec4 0 0 1 0 + c₃ • mkVec4 0 0 0 1) 3 = c₃ := by
      simp [mkVec4]
    rw [h0, h1, h2, h3]
    have hval : -2 * a * (c₁ * -c₁ + -c₁ * c₁) + f₁ * (c₂ * c₂) + f₂ * (c₃ * c₃) =
        4 * a * c₁ ^ 2 + f₁ * c₂ ^ 2 + f₂ * c₃ ^ 2 := by ring
    rw [hval]
    have h1_nn : 0 ≤ 4 * a * c₁ ^ 2 := by positivity
    have h2_nn : 0 ≤ f₁ * c₂ ^ 2 := by positivity
    have h3_nn : 0 ≤ f₂ * c₃ ^ 2 := by positivity
    rcases hne with hc₁ | hc₂ | hc₃
    · have : 0 < 4 * a * c₁ ^ 2 := mul_pos (by positivity) (sq_pos_of_ne_zero hc₁)
      linarith
    · have : 0 < f₁ * c₂ ^ 2 := mul_pos hf₁ (sq_pos_of_ne_zero hc₂)
      linarith
    · have : 0 < f₂ * c₃ ^ 2 := mul_pos hf₂ (sq_pos_of_ne_zero hc₃)
      linarith

/-- Every future-directed timelike tangent vector `u` (`g(u, u) < 0`, `g(∂_u + ∂_v, u) < 0`) of a
diagonal double-null metric satisfies `u₀ > 0`, `u₁ > 0`, and spatial cone bounds
`u₂² ≤ (a / f₁) (u₀ + u₁)²`, `u₃² ≤ (a / f₂) (u₀ + u₁)²`. -/
lemma diagDoubleNull_future_timelike_cone {a f₁ f₂ : ℝ}
    (ha : 0 < a) (hf₁ : 0 < f₁) (hf₂ : 0 < f₂) {u : Vec4}
    (htime : matrixPair4 (diagDoubleNullMat4 a f₁ f₂) u u < 0)
    (hfut : matrixPair4 (diagDoubleNullMat4 a f₁ f₂) (mkVec4 1 1 0 0) u < 0) :
    0 < u 0 ∧ 0 < u 1 ∧
      (u 2) ^ 2 ≤ (a / f₁) * (u 0 + u 1) ^ 2 ∧
      (u 3) ^ 2 ≤ (a / f₂) * (u 0 + u 1) ^ 2 := by
  rw [matrixPair4_diagDoubleNullMat4] at htime hfut
  simp [mkVec4] at hfut
  have hsum_pos : 0 < u 0 + u 1 := by nlinarith [ha, hfut]
  have hsp_nn : 0 ≤ f₁ * (u 2 * u 2) + f₂ * (u 3 * u 3) :=
    add_nonneg (mul_nonneg hf₁.le (mul_self_nonneg _)) (mul_nonneg hf₂.le (mul_self_nonneg _))
  have hprod_pos : 0 < u 0 * u 1 := by
    have : 0 < 4 * a * (u 0 * u 1) := by nlinarith [htime, hsp_nn]
    nlinarith [ha, this]
  have hu0_pos : 0 < u 0 := by
    by_contra hle
    push Not at hle
    have hu1_pos : 0 < u 1 := by linarith
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hle hu1_pos.le]
  have hu1_pos : 0 < u 1 := by
    by_contra hle
    push Not at hle
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (by linarith : -u 0 ≤ 0) hle, hprod_pos]
  have h4uv : 4 * (u 0 * u 1) ≤ (u 0 + u 1) ^ 2 := by
    nlinarith [sq_nonneg (u 0 - u 1)]
  have h2_le : (u 2) ^ 2 ≤ (a / f₁) * (u 0 + u 1) ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hf₁]
    have : f₁ * (u 2) ^ 2 < 4 * a * (u 0 * u 1) := by
      nlinarith [htime, mul_nonneg hf₂.le (mul_self_nonneg (u 3))]
    nlinarith [ha, h4uv, this]
  have h3_le : (u 3) ^ 2 ≤ (a / f₂) * (u 0 + u 1) ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hf₂]
    have : f₂ * (u 3) ^ 2 < 4 * a * (u 0 * u 1) := by
      nlinarith [htime, mul_nonneg hf₁.le (mul_self_nonneg (u 2))]
    nlinarith [ha, h4uv, this]
  exact ⟨hu0_pos, hu1_pos, h2_le, h3_le⟩

/-- Coordinate matrix field `z ↦ diagDoubleNullMat4 (A z₀ z₁) (F₁ z₀ z₁) (F₂ z₀ z₁)`. -/
def diagDoubleNullField4 (A F₁ F₂ : ℝ → ℝ → ℝ) : Sym2Field4 := fun z =>
  diagDoubleNullMat4 (A (z 0) (z 1)) (F₁ (z 0) (z 1)) (F₂ (z 0) (z 1))

/-- Smooth positive diagonal double-null metric data on `futureHorizonDomain4 = (-1, +∞) × (-1, 0) × ℝ²`. -/
structure DiagDoubleNullData4 where
  A : ℝ → ℝ → ℝ
  F₁ : ℝ → ℝ → ℝ
  F₂ : ℝ → ℝ → ℝ
  hA_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => A p.1 p.2)
    (Set.Ioi (-1) ×ˢ Set.Ioo (-1) 0)
  hF₁_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => F₁ p.1 p.2)
    (Set.Ioi (-1) ×ˢ Set.Ioo (-1) 0)
  hF₂_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => F₂ p.1 p.2)
    (Set.Ioi (-1) ×ˢ Set.Ioo (-1) 0)
  hA_pos : ∀ u : ℝ, -1 < u → ∀ v ∈ Set.Ioo (-1 : ℝ) 0, 0 < A u v
  hF₁_pos : ∀ u : ℝ, -1 < u → ∀ v ∈ Set.Ioo (-1 : ℝ) 0, 0 < F₁ u v
  hF₂_pos : ∀ u : ℝ, -1 < u → ∀ v ∈ Set.Ioo (-1 : ℝ) 0, 0 < F₂ u v

namespace DiagDoubleNullData4

/-- Associated `Sym2Field4` on `Vec4`. -/
def field (D : DiagDoubleNullData4) : Sym2Field4 :=
  diagDoubleNullField4 D.A D.F₁ D.F₂

lemma uvProj_contDiff : ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec4 => (z 0, z 1)) :=
  ((EuclideanSpace.proj (0 : Fin 4) : Vec4 →L[ℝ] ℝ).contDiff).prodMk
    ((EuclideanSpace.proj (1 : Fin 4) : Vec4 →L[ℝ] ℝ).contDiff)

lemma mapsTo_uvProj :
    Set.MapsTo (fun z : Vec4 => (z 0, z 1)) (futureHorizonDomain4 : Set Vec4)
      (Set.Ioi (-1) ×ˢ Set.Ioo (-1) 0) :=
  fun _ hz => ⟨hz.1, hz.2.1, hz.2.2⟩

lemma smooth_A_vec4 (D : DiagDoubleNullData4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => D.A (z 0) (z 1)) (futureHorizonDomain4 : Set Vec4) :=
  D.hA_smooth.comp uvProj_contDiff.contDiffOn mapsTo_uvProj

lemma smooth_F₁_vec4 (D : DiagDoubleNullData4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => D.F₁ (z 0) (z 1)) (futureHorizonDomain4 : Set Vec4) :=
  D.hF₁_smooth.comp uvProj_contDiff.contDiffOn mapsTo_uvProj

lemma smooth_F₂_vec4 (D : DiagDoubleNullData4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => D.F₂ (z 0) (z 1)) (futureHorizonDomain4 : Set Vec4) :=
  D.hF₂_smooth.comp uvProj_contDiff.contDiffOn mapsTo_uvProj

lemma smooth_field (D : DiagDoubleNullData4) :
    ∀ i j : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => D.field z i j)
      (futureHorizonDomain4 : Set Vec4) := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [field, diagDoubleNullField4, diagDoubleNullMat4, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · exact contDiffOn_const
  · exact contDiffOn_const.mul D.smooth_A_vec4
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const.mul D.smooth_A_vec4
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact D.smooth_F₁_vec4
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact D.smooth_F₂_vec4

lemma isLorentzian (D : DiagDoubleNullData4) :
    IsLorentzianMetric4 D.field (futureHorizonDomain4 : Set Vec4) := by
  intro z hz
  exact isLorentzianMatrix4_diagDoubleNull
    (D.hA_pos (z 0) hz.1 (z 1) ⟨hz.2.1, hz.2.2⟩)
    (D.hF₁_pos (z 0) hz.1 (z 1) ⟨hz.2.1, hz.2.2⟩)
    (D.hF₂_pos (z 0) hz.1 (z 1) ⟨hz.2.1, hz.2.2⟩)

/-- Smooth intrinsic Lorentzian metric on `futureHorizonDomain4` realized by `D`. -/
def metric (D : DiagDoubleNullData4) : LorentzianMetric I₄ futureHorizonDomain4 :=
  lorentzianOfComponents futureHorizonDomain4 D.field D.smooth_field D.isLorentzian

/-- Global time orientation `T = ∂_u + ∂_v = mkVec4 1 1 0 0` on `(futureHorizonDomain4, D.metric)`. -/
def timeOrient (D : DiagDoubleNullData4) : TimeOrientation4 D.metric where
  vec _ := mkVec4 1 1 0 0
  continuous_vec := open_continuous_const_vec4 futureHorizonDomain4 (mkVec4 1 1 0 0)
  timelike x := by
    change matrixPair4 (D.field x) (mkVec4 1 1 0 0) (mkVec4 1 1 0 0) < 0
    unfold field diagDoubleNullField4
    rw [matrixPair4_diagDoubleNullMat4]
    have hA := D.hA_pos ((x : Vec4) 0) x.2.1 ((x : Vec4) 1) ⟨x.2.2.1, x.2.2.2⟩
    simp [mkVec4]
    linarith

end DiagDoubleNullData4

/-- Coordinate velocity identity for smooth curves `β : ℝ → U` in an open Euclidean domain
`U : Opens Vec4`: as a vector in `Vec4`, `curveVelocity4 β t` equals `deriv (fun s => (β s : Vec4)) t`,
and each coordinate equals `deriv (fun s => (β s : Vec4) μ) t`. -/
lemma curveVelocity4_open_eq_deriv {U : TopologicalSpace.Opens Vec4}
    {β : ℝ → U} (hβ : ContMDiff 𝓘(ℝ, ℝ) I₄ ∞ β) (t : ℝ) :
    (show Vec4 from curveVelocity4 β t) = deriv (fun s : ℝ => (β s : Vec4)) t := by
  have hsub : ContMDiff I₄ I₄ ∞ (fun z : U => (z : Vec4)) := contMDiff_subtype_val
  have hcomp := mfderiv_comp t
    (hsub.mdifferentiableAt (by decide))
    (hβ.mdifferentiable (by decide) t)
  have hid : mfderiv I₄ I₄ (fun z : U => (z : Vec4)) (β t) = ContinuousLinearMap.id ℝ Vec4 :=
    mfderiv_extChartAt_self (I := I₄) (x := β t)
  have h1 := DFunLike.congr_fun hcomp ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) t)
  rw [hid] at h1
  unfold curveVelocity4
  have h2 : ((ContinuousLinearMap.id ℝ Vec4)
      (mfderiv 𝓘(ℝ, ℝ) I₄ β t ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) t)) : Vec4) =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) ((fun z : U => (z : Vec4)) ∘ β) t
        ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) t) := h1.symm
  change (mfderiv 𝓘(ℝ, ℝ) I₄ β t ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) t) : Vec4) =
    deriv (fun s : ℝ => (β s : Vec4)) t
  calc (mfderiv 𝓘(ℝ, ℝ) I₄ β t ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) t) : Vec4)
      = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) (fun s : ℝ => (β s : Vec4)) t
          ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) t) := h2
    _ = fderiv ℝ (fun s : ℝ => (β s : Vec4)) t (1 : ℝ) := by rw [mfderiv_eq_fderiv]; rfl
    _ = deriv (fun s : ℝ => (β s : Vec4)) t := rfl

lemma curveVelocity4_open_apply {U : TopologicalSpace.Opens Vec4}
    {β : ℝ → U} (hβ : ContMDiff 𝓘(ℝ, ℝ) I₄ ∞ β) (t : ℝ) (μ : Fin 4) :
    (show Vec4 from curveVelocity4 β t) μ = deriv (fun s : ℝ => (β s : Vec4) μ) t := by
  rw [curveVelocity4_open_eq_deriv hβ t]
  have hval : ContMDiff 𝓘(ℝ, ℝ) I₄ ∞ (fun s : ℝ => (β s : Vec4)) :=
    contMDiff_subtype_val.comp hβ
  have hdiff : DifferentiableAt ℝ (fun s : ℝ => (β s : Vec4)) t :=
    (hval.contDiff.differentiable (by decide)) t
  have hcoord := (coordCLM4 μ).hasFDerivAt.comp_hasDerivAt t hdiff.hasDerivAt
  have hfn : ((coordCLM4 μ : Vec4 → ℝ) ∘ fun s : ℝ => (β s : Vec4)) =
      fun s : ℝ => (β s : Vec4) μ := by ext s; rfl
  rw [hfn, coordCLM4_apply] at hcoord
  exact hcoord.deriv.symm

namespace DiagDoubleNullData4

/-- Every smooth positive diagonal double-null metric on `futureHorizonDomain4` has compact smooth
causal diamonds (`HasCompactCausalDiamonds4 D.metric D.timeOrient`). -/
theorem hasCompactCausalDiamonds (D : DiagDoubleNullData4) :
    HasCompactCausalDiamonds4 D.metric D.timeOrient := by
  intro x₀ x₁
  let S_diam : Set futureHorizonDomain4 := {z : futureHorizonDomain4 | ∃ β : ℝ → futureHorizonDomain4,
    ContMDiff 𝓘(ℝ, ℝ) I₄ ∞ β ∧
    β 0 = x₀ ∧ β 1 = x₁ ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      D.metric.form (β t) (curveVelocity4 β t) (curveVelocity4 β t) < 0 ∧
      D.metric.form (β t) (D.timeOrient.vec (β t)) (curveVelocity4 β t) < 0) ∧
    ∃ t ∈ Set.Icc (0 : ℝ) 1, β t = z}
  change IsCompact (closure S_diam)
  by_cases huv_ord : (x₀ : Vec4) 0 ≤ (x₁ : Vec4) 0 ∧ (x₀ : Vec4) 1 ≤ (x₁ : Vec4) 1
  · rcases huv_ord with ⟨hu_ord, hv_ord⟩
    let K_uv : Set (ℝ × ℝ) :=
      Set.Icc ((x₀ : Vec4) 0) ((x₁ : Vec4) 0) ×ˢ Set.Icc ((x₀ : Vec4) 1) ((x₁ : Vec4) 1)
    have hK_uv_comp : IsCompact K_uv := isCompact_Icc.prod isCompact_Icc
    have hK_uv_ne : K_uv.Nonempty := ⟨((x₀ : Vec4) 0, (x₀ : Vec4) 1), ⟨le_rfl, hu_ord⟩, ⟨le_rfl, hv_ord⟩⟩
    have hK_uv_sub : K_uv ⊆ Set.Ioi (-1) ×ˢ Set.Ioo (-1) 0 := by
      rintro ⟨u, v⟩ ⟨hu, hv⟩
      exact ⟨lt_of_lt_of_le x₀.2.1 hu.1, lt_of_lt_of_le x₀.2.2.1 hv.1, lt_of_le_of_lt hv.2 x₁.2.2.2⟩
    let c_spd_fn : ℝ × ℝ → ℝ := fun p =>
      Real.sqrt (D.A p.1 p.2 / D.F₁ p.1 p.2) + Real.sqrt (D.A p.1 p.2 / D.F₂ p.1 p.2)
    have hc_cont : ContinuousOn c_spd_fn K_uv := by
      have hA_c := D.hA_smooth.continuousOn.mono hK_uv_sub
      have hF₁_c := D.hF₁_smooth.continuousOn.mono hK_uv_sub
      have hF₂_c := D.hF₂_smooth.continuousOn.mono hK_uv_sub
      have hF₁_ne : ∀ p ∈ K_uv, D.F₁ p.1 p.2 ≠ 0 := fun p hp =>
        (D.hF₁_pos p.1 (hK_uv_sub hp).1 p.2 (hK_uv_sub hp).2).ne'
      have hF₂_ne : ∀ p ∈ K_uv, D.F₂ p.1 p.2 ≠ 0 := fun p hp =>
        (D.hF₂_pos p.1 (hK_uv_sub hp).1 p.2 (hK_uv_sub hp).2).ne'
      exact (Real.continuous_sqrt.comp_continuousOn (hA_c.div hF₁_c hF₁_ne)).add
        (Real.continuous_sqrt.comp_continuousOn (hA_c.div hF₂_c hF₂_ne))
    obtain ⟨p_max, hp_max, hmax⟩ := hK_uv_comp.exists_isMaxOn hK_uv_ne hc_cont
    let M_sp : ℝ := c_spd_fn p_max
    have hM_sp_nn : 0 ≤ M_sp := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    let R_xy : ℝ := M_sp * (((x₁ : Vec4) 0 + (x₁ : Vec4) 1) - ((x₀ : Vec4) 0 + (x₀ : Vec4) 1))
    let B_box : Set Vec4 :=
      ((fun w : Vec4 => w 0) ⁻¹' Set.Icc ((x₀ : Vec4) 0) ((x₁ : Vec4) 0)) ∩
      (((fun w : Vec4 => w 1) ⁻¹' Set.Icc ((x₀ : Vec4) 1) ((x₁ : Vec4) 1)) ∩
       (((fun w : Vec4 => w 2) ⁻¹' Set.Icc ((x₀ : Vec4) 2 - R_xy) ((x₀ : Vec4) 2 + R_xy)) ∩
        ((fun w : Vec4 => w 3) ⁻¹' Set.Icc ((x₀ : Vec4) 3 - R_xy) ((x₀ : Vec4) 3 + R_xy))))
    have hB_sub_dom : B_box ⊆ (futureHorizonDomain4 : Set Vec4) := by
      intro w ⟨hw0, hw1, _, _⟩
      exact ⟨lt_of_lt_of_le x₀.2.1 hw0.1, lt_of_lt_of_le x₀.2.2.1 hw1.1, lt_of_le_of_lt hw1.2 x₁.2.2.2⟩
    have hB_closed : IsClosed B_box := by
      have c : ∀ i : Fin 4, Continuous fun w : Vec4 => w i :=
        fun i => PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i
      exact (isClosed_Icc.preimage (c 0)).inter
        ((isClosed_Icc.preimage (c 1)).inter
          ((isClosed_Icc.preimage (c 2)).inter (isClosed_Icc.preimage (c 3))))
    have hB_comp : IsCompact B_box := by
      let R_rad : ℝ := (|(x₀ : Vec4) 0| + |(x₁ : Vec4) 0|) +
        (|(x₀ : Vec4) 1| + |(x₁ : Vec4) 1|) +
        (|(x₀ : Vec4) 2| + |R_xy|) + (|(x₀ : Vec4) 3| + |R_xy|) + 1
      refine (isCompact_closedBall (0 : Vec4) (4 * R_rad)).of_isClosed_subset hB_closed
        fun w ⟨hw0, hw1, hw2, hw3⟩ => ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      have hR_pos : 0 < R_rad := by dsimp [R_rad]; positivity
      have hcoord : ∀ i : Fin 4, |w i| ≤ R_rad := by
        intro i
        have ha0 := abs_nonneg ((x₀ : Vec4) 0)
        have hb0 := abs_nonneg ((x₁ : Vec4) 0)
        have ha1 := abs_nonneg ((x₀ : Vec4) 1)
        have hb1 := abs_nonneg ((x₁ : Vec4) 1)
        have ha2 := abs_nonneg ((x₀ : Vec4) 2)
        have ha3 := abs_nonneg ((x₀ : Vec4) 3)
        have hr := abs_nonneg R_xy
        fin_cases i
        · dsimp [R_rad]
          rw [abs_le]; constructor <;>
            linarith [neg_abs_le ((x₀ : Vec4) 0), le_abs_self ((x₁ : Vec4) 0), hw0.1, hw0.2]
        · dsimp [R_rad]
          rw [abs_le]; constructor <;>
            linarith [neg_abs_le ((x₀ : Vec4) 1), le_abs_self ((x₁ : Vec4) 1), hw1.1, hw1.2]
        · dsimp [R_rad]
          rw [abs_le]; constructor <;>
            linarith [neg_abs_le ((x₀ : Vec4) 2), le_abs_self ((x₀ : Vec4) 2),
              neg_abs_le R_xy, le_abs_self R_xy, hw2.1, hw2.2]
        · dsimp [R_rad]
          rw [abs_le]; constructor <;>
            linarith [neg_abs_le ((x₀ : Vec4) 3), le_abs_self ((x₀ : Vec4) 3),
              neg_abs_le R_xy, le_abs_self R_xy, hw3.1, hw3.2]
      rw [EuclideanSpace.norm_eq]
      have hsq : ∑ i : Fin 4, ‖w i‖ ^ 2 ≤ (4 * R_rad) ^ 2 := by
        calc ∑ i : Fin 4, ‖w i‖ ^ 2
            ≤ ∑ _i : Fin 4, R_rad ^ 2 := Finset.sum_le_sum fun i _ => by
              rw [Real.norm_eq_abs]
              nlinarith [hcoord i, abs_nonneg (w i), hR_pos]
          _ = 4 * R_rad ^ 2 := by simp
          _ ≤ (4 * R_rad) ^ 2 := by nlinarith [sq_nonneg R_rad]
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    let K_sub : Set futureHorizonDomain4 := Subtype.val ⁻¹' B_box
    have hK_sub_comp : IsCompact K_sub := by
      have himg : K_sub = (fun w : B_box => (⟨w.1, hB_sub_dom w.2⟩ : futureHorizonDomain4)) '' Set.univ := by
        ext ⟨w, hw⟩
        simp only [K_sub, Set.mem_preimage, Set.mem_image, Set.mem_univ, true_and]
        exact ⟨fun h => ⟨⟨w, h⟩, rfl⟩, fun ⟨⟨_, h⟩, heq⟩ => by cases heq; exact h⟩
      rw [himg]
      have : CompactSpace B_box := isCompact_iff_compactSpace.mp hB_comp
      exact isCompact_univ.image (Continuous.subtype_mk continuous_subtype_val _)
    have hK_sub_closed : IsClosed K_sub := hK_sub_comp.isClosed
    have hS_sub : S_diam ⊆ K_sub := by
      rintro z ⟨β, hβ, hβ0, hβ1, hcone, t, ht, rfl⟩
      have hβ_val : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => (β s : Vec4)) :=
        (contMDiff_subtype_val.comp hβ).contDiff
      have hc_diff : ∀ μ : Fin 4, Differentiable ℝ (fun s : ℝ => (β s : Vec4) μ) := fun μ =>
        (((EuclideanSpace.proj μ : Vec4 →L[ℝ] ℝ).contDiff.comp hβ_val).differentiable (by decide))
      have hcone_s : ∀ s ∈ Set.Icc (0 : ℝ) 1,
          0 < deriv (fun r => (β r : Vec4) 0) s ∧
          0 < deriv (fun r => (β r : Vec4) 1) s ∧
          (deriv (fun r => (β r : Vec4) 2) s) ^ 2 ≤
            (D.A ((β s : Vec4) 0) ((β s : Vec4) 1) / D.F₁ ((β s : Vec4) 0) ((β s : Vec4) 1)) *
              (deriv (fun r => (β r : Vec4) 0) s + deriv (fun r => (β r : Vec4) 1) s) ^ 2 ∧
          (deriv (fun r => (β r : Vec4) 3) s) ^ 2 ≤
            (D.A ((β s : Vec4) 0) ((β s : Vec4) 1) / D.F₂ ((β s : Vec4) 0) ((β s : Vec4) 1)) *
              (deriv (fun r => (β r : Vec4) 0) s + deriv (fun r => (β r : Vec4) 1) s) ^ 2 := by
        intro s hs
        have hcs := hcone s hs
        have hp_s := (β s).2
        have h4 := diagDoubleNull_future_timelike_cone
          (D.hA_pos _ hp_s.1 _ ⟨hp_s.2.1, hp_s.2.2⟩)
          (D.hF₁_pos _ hp_s.1 _ ⟨hp_s.2.1, hp_s.2.2⟩)
          (D.hF₂_pos _ hp_s.1 _ ⟨hp_s.2.1, hp_s.2.2⟩)
          (u := show Vec4 from curveVelocity4 β s) hcs.1 hcs.2
        rw [curveVelocity4_open_apply hβ s 0, curveVelocity4_open_apply hβ s 1,
          curveVelocity4_open_apply hβ s 2, curveVelocity4_open_apply hβ s 3] at h4
        exact h4
      have hmono0 : MonotoneOn (fun r => (β r : Vec4) 0) (Set.Icc 0 1) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (hc_diff 0).continuous.continuousOn
          (hc_diff 0).differentiableOn fun s hs => (hcone_s s (interior_subset hs)).1.le
      have hmono1 : MonotoneOn (fun r => (β r : Vec4) 1) (Set.Icc 0 1) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (hc_diff 1).continuous.continuousOn
          (hc_diff 1).differentiableOn fun s hs => (hcone_s s (interior_subset hs)).2.1.le
      have h0_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1,
          (β s : Vec4) 0 ∈ Set.Icc ((x₀ : Vec4) 0) ((x₁ : Vec4) 0) := fun s hs => by
        refine ⟨?_, ?_⟩
        · simpa [hβ0] using hmono0 ⟨le_rfl, zero_le_one⟩ hs hs.1
        · simpa [hβ1] using hmono0 hs ⟨zero_le_one, le_rfl⟩ hs.2
      have h1_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1,
          (β s : Vec4) 1 ∈ Set.Icc ((x₀ : Vec4) 1) ((x₁ : Vec4) 1) := fun s hs => by
        refine ⟨?_, ?_⟩
        · simpa [hβ0] using hmono1 ⟨le_rfl, zero_le_one⟩ hs hs.1
        · simpa [hβ1] using hmono1 hs ⟨zero_le_one, le_rfl⟩ hs.2
      have hsp_bound : ∀ (μ : Fin 4), (μ = 2 ∨ μ = 3) →
          (β t : Vec4) μ ∈ Set.Icc ((x₀ : Vec4) μ - R_xy) ((x₀ : Vec4) μ + R_xy) := by
        intro μ hμ
        have hd_abs : ∀ s ∈ Set.Icc (0 : ℝ) 1,
            |deriv (fun r => (β r : Vec4) μ) s| ≤
              M_sp * (deriv (fun r => (β r : Vec4) 0) s + deriv (fun r => (β r : Vec4) 1) s) := by
          intro s hs
          have hcs := hcone_s s hs
          have hp_K : ((β s : Vec4) 0, (β s : Vec4) 1) ∈ K_uv := ⟨h0_mem s hs, h1_mem s hs⟩
          have hM_ge : c_spd_fn ((β s : Vec4) 0, (β s : Vec4) 1) ≤ M_sp := hmax hp_K
          have hsum_pos : 0 < deriv (fun r => (β r : Vec4) 0) s + deriv (fun r => (β r : Vec4) 1) s :=
            add_pos hcs.1 hcs.2.1
          rcases hμ with rfl | rfl
          · have hle_c : Real.sqrt (D.A ((β s : Vec4) 0) ((β s : Vec4) 1) /
                D.F₁ ((β s : Vec4) 0) ((β s : Vec4) 1)) ≤ M_sp :=
              (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans hM_ge
            have hsq : (deriv (fun r => (β r : Vec4) 2) s) ^ 2 ≤
                (M_sp * (deriv (fun r => (β r : Vec4) 0) s + deriv (fun r => (β r : Vec4) 1) s)) ^ 2 := by
              have hp_dom := (β s).2
              have hdiv_nn : 0 ≤ D.A ((β s : Vec4) 0) ((β s : Vec4) 1) /
                  D.F₁ ((β s : Vec4) 0) ((β s : Vec4) 1) :=
                div_nonneg (D.hA_pos _ hp_dom.1 _ ⟨hp_dom.2.1, hp_dom.2.2⟩).le
                  (D.hF₁_pos _ hp_dom.1 _ ⟨hp_dom.2.1, hp_dom.2.2⟩).le
              have h1 : D.A ((β s : Vec4) 0) ((β s : Vec4) 1) /
                  D.F₁ ((β s : Vec4) 0) ((β s : Vec4) 1) ≤ M_sp ^ 2 := by
                rw [← Real.sq_sqrt hdiv_nn]
                exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hle_c 2
              calc (deriv (fun r => (β r : Vec4) 2) s) ^ 2
                  ≤ (D.A ((β s : Vec4) 0) ((β s : Vec4) 1) /
                      D.F₁ ((β s : Vec4) 0) ((β s : Vec4) 1)) *
                      (deriv (fun r => (β r : Vec4) 0) s + deriv (fun r => (β r : Vec4) 1) s) ^ 2 :=
                    hcs.2.2.1
                _ ≤ M_sp ^ 2 *
                      (deriv (fun r => (β r : Vec4) 0) s + deriv (fun r => (β r : Vec4) 1) s) ^ 2 :=
                    mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
                _ = (M_sp * (deriv (fun r => (β r : Vec4) 0) s + deriv (fun r => (β r : Vec4) 1) s)) ^ 2 := by
                    ring
            exact abs_le_of_sq_le4 (mul_nonneg hM_sp_nn hsum_pos.le) hsq
          · have hle_c : Real.sqrt (D.A ((β s : Vec4) 0) ((β s : Vec4) 1) /
                D.F₂ ((β s : Vec4) 0) ((β s : Vec4) 1)) ≤ M_sp :=
              (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans hM_ge
            have hsq : (deriv (fun r => (β r : Vec4) 3) s) ^ 2 ≤
                (M_sp * (deriv (fun r => (β r : Vec4) 0) s + deriv (fun r => (β r : Vec4) 1) s)) ^ 2 := by
              have hp_dom := (β s).2
              have hdiv_nn : 0 ≤ D.A ((β s : Vec4) 0) ((β s : Vec4) 1) /
                  D.F₂ ((β s : Vec4) 0) ((β s : Vec4) 1) :=
                div_nonneg (D.hA_pos _ hp_dom.1 _ ⟨hp_dom.2.1, hp_dom.2.2⟩).le
                  (D.hF₂_pos _ hp_dom.1 _ ⟨hp_dom.2.1, hp_dom.2.2⟩).le
              have h1 : D.A ((β s : Vec4) 0) ((β s : Vec4) 1) /
                  D.F₂ ((β s : Vec4) 0) ((β s : Vec4) 1) ≤ M_sp ^ 2 := by
                rw [← Real.sq_sqrt hdiv_nn]
                exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hle_c 2
              calc (deriv (fun r => (β r : Vec4) 3) s) ^ 2
                  ≤ (D.A ((β s : Vec4) 0) ((β s : Vec4) 1) /
                      D.F₂ ((β s : Vec4) 0) ((β s : Vec4) 1)) *
                      (deriv (fun r => (β r : Vec4) 0) s + deriv (fun r => (β r : Vec4) 1) s) ^ 2 :=
                    hcs.2.2.2
                _ ≤ M_sp ^ 2 *
                      (deriv (fun r => (β r : Vec4) 0) s + deriv (fun r => (β r : Vec4) 1) s) ^ 2 :=
                    mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
                _ = (M_sp * (deriv (fun r => (β r : Vec4) 0) s + deriv (fun r => (β r : Vec4) 1) s)) ^ 2 := by
                    ring
            exact abs_le_of_sq_le4 (mul_nonneg hM_sp_nn hsum_pos.le) hsq
        let Φ_plus : ℝ → ℝ := fun r =>
          (β r : Vec4) μ + M_sp * ((β r : Vec4) 0 + (β r : Vec4) 1)
        let Φ_minus : ℝ → ℝ := fun r =>
          M_sp * ((β r : Vec4) 0 + (β r : Vec4) 1) - (β r : Vec4) μ
        have hΦp_diff : Differentiable ℝ Φ_plus :=
          (hc_diff μ).add (((hc_diff 0).add (hc_diff 1)).const_mul M_sp)
        have hΦm_diff : Differentiable ℝ Φ_minus :=
          (((hc_diff 0).add (hc_diff 1)).const_mul M_sp).sub (hc_diff μ)
        have hΦp_mono : MonotoneOn Φ_plus (Set.Icc 0 1) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hΦp_diff.continuous.continuousOn
            hΦp_diff.differentiableOn fun s hs => ?_
          have hd : HasDerivAt Φ_plus
              (deriv (fun r => (β r : Vec4) μ) s +
                M_sp * (deriv (fun r => (β r : Vec4) 0) s + deriv (fun r => (β r : Vec4) 1) s)) s :=
            (hc_diff μ s).hasDerivAt.add (((hc_diff 0 s).hasDerivAt.add (hc_diff 1 s).hasDerivAt).const_mul M_sp)
          rw [hd.deriv]
          linarith [(abs_le.mp (hd_abs s (interior_subset hs))).1]
        have hΦm_mono : MonotoneOn Φ_minus (Set.Icc 0 1) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hΦm_diff.continuous.continuousOn
            hΦm_diff.differentiableOn fun s hs => ?_
          have hd : HasDerivAt Φ_minus
              (M_sp * (deriv (fun r => (β r : Vec4) 0) s + deriv (fun r => (β r : Vec4) 1) s) -
                deriv (fun r => (β r : Vec4) μ) s) s :=
            (((hc_diff 0 s).hasDerivAt.add (hc_diff 1 s).hasDerivAt).const_mul M_sp).sub (hc_diff μ s).hasDerivAt
          rw [hd.deriv]
          linarith [(abs_le.mp (hd_abs s (interior_subset hs))).2]
        have hlo_t := hΦp_mono ⟨le_rfl, zero_le_one⟩ ht ht.1
        have hlo_m := hΦm_mono ⟨le_rfl, zero_le_one⟩ ht ht.1
        have hsum_t_le : (β t : Vec4) 0 + (β t : Vec4) 1 ≤ (x₁ : Vec4) 0 + (x₁ : Vec4) 1 :=
          add_le_add (h0_mem t ht).2 (h1_mem t ht).2
        have hmul_le : M_sp * ((β t : Vec4) 0 + (β t : Vec4) 1 - ((x₀ : Vec4) 0 + (x₀ : Vec4) 1)) ≤ R_xy :=
          mul_le_mul_of_nonneg_left (by linarith) hM_sp_nn
        dsimp [Φ_plus, Φ_minus] at hlo_t hlo_m
        rw [hβ0] at hlo_t hlo_m
        exact ⟨by linarith, by linarith⟩
      exact ⟨h0_mem t ht, h1_mem t ht, hsp_bound 2 (Or.inl rfl), hsp_bound 3 (Or.inr rfl)⟩
    exact hK_sub_comp.of_isClosed_subset isClosed_closure (closure_minimal hS_sub hK_sub_closed)
  · have hempty : S_diam = ∅ := by
      ext z
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨β, hβ, hβ0, hβ1, hcone, _⟩
      have hβ_val : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => (β s : Vec4)) :=
        (contMDiff_subtype_val.comp hβ).contDiff
      have hc0 : Differentiable ℝ (fun s : ℝ => (β s : Vec4) 0) :=
        (((EuclideanSpace.proj (0 : Fin 4) : Vec4 →L[ℝ] ℝ).contDiff.comp hβ_val).differentiable (by decide))
      have hc1 : Differentiable ℝ (fun s : ℝ => (β s : Vec4) 1) :=
        (((EuclideanSpace.proj (1 : Fin 4) : Vec4 →L[ℝ] ℝ).contDiff.comp hβ_val).differentiable (by decide))
      have hcone_s : ∀ s ∈ Set.Icc (0 : ℝ) 1,
          0 < deriv (fun r => (β r : Vec4) 0) s ∧ 0 < deriv (fun r => (β r : Vec4) 1) s := by
        intro s hs
        have hcs := hcone s hs
        have hp_s := (β s).2
        have h4 := diagDoubleNull_future_timelike_cone
          (D.hA_pos _ hp_s.1 _ ⟨hp_s.2.1, hp_s.2.2⟩)
          (D.hF₁_pos _ hp_s.1 _ ⟨hp_s.2.1, hp_s.2.2⟩)
          (D.hF₂_pos _ hp_s.1 _ ⟨hp_s.2.1, hp_s.2.2⟩)
          (u := show Vec4 from curveVelocity4 β s) hcs.1 hcs.2
        rw [curveVelocity4_open_apply hβ s 0, curveVelocity4_open_apply hβ s 1] at h4
        exact ⟨h4.1, h4.2.1⟩
      have hm0_fn : MonotoneOn (fun r => (β r : Vec4) 0) (Set.Icc 0 1) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hc0.continuous.continuousOn
          hc0.differentiableOn fun s hs => (hcone_s s (interior_subset hs)).1.le
      have hm1_fn : MonotoneOn (fun r => (β r : Vec4) 1) (Set.Icc 0 1) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hc1.continuous.continuousOn
          hc1.differentiableOn fun s hs => (hcone_s s (interior_subset hs)).2.le
      have hm0 := hm0_fn ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
      have hm1 := hm1_fn ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
      dsimp only at hm0 hm1
      rw [hβ0, hβ1] at hm0 hm1
      exact huv_ord ⟨hm0, hm1⟩
    rw [hempty, closure_empty]
    exact isCompact_empty

end DiagDoubleNullData4

/-! ## Section 3: Exponential Double-Null Curvature, Vacuum Equations, and Tidal Structure -/

/-- `pderiv4` chain rule for `Real.exp ∘ f` on `Vec4`. -/
lemma pderiv4_exp {f : Vec4 → ℝ} {x : Vec4} (hf : DifferentiableAt ℝ f x) (μ : Fin 4) :
    pderiv4 μ (fun z => Real.exp (f z)) x = Real.exp (f x) * pderiv4 μ f x := by
  apply pderiv4_eq_of_hasDerivAt hf.exp
  have h0 : x + (0 : ℝ) • basisVec4 μ = x := by simp
  have hf' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • basisVec4 μ) := by
    rw [h0]; exact hf.hasFDerivAt
  have hray : HasDerivAt (fun t : ℝ => f (x + t • basisVec4 μ)) (pderiv4 μ f x) 0 :=
    hf'.comp_hasDerivAt 0 (hasDerivAt_shift_basisVec4 x μ 0)
  have hexp := hray.exp
  rw [h0] at hexp
  exact hexp

/-- 1D coordinate partial derivative bridge for `(u, v)`-dependent functions `z ↦ φ (z 0) (z 1)`. -/
lemma pderiv4_uv_apply {φ : ℝ → ℝ → ℝ} {z : Vec4}
    (hφ : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => φ p.1 p.2) (z 0, z 1)) :
    pderiv4 0 (fun w : Vec4 => φ (w 0) (w 1)) z = deriv (fun u : ℝ => φ u (z 1)) (z 0) ∧
    pderiv4 1 (fun w : Vec4 => φ (w 0) (w 1)) z = deriv (fun v : ℝ => φ (z 0) v) (z 1) ∧
    pderiv4 2 (fun w : Vec4 => φ (w 0) (w 1)) z = 0 ∧
    pderiv4 3 (fun w : Vec4 => φ (w 0) (w 1)) z = 0 ∧
    pderiv4 2 (pderiv4 0 (fun w : Vec4 => φ (w 0) (w 1))) z = 0 ∧
    pderiv4 3 (pderiv4 0 (fun w : Vec4 => φ (w 0) (w 1))) z = 0 ∧
    pderiv4 2 (pderiv4 1 (fun w : Vec4 => φ (w 0) (w 1))) z = 0 ∧
    pderiv4 3 (pderiv4 1 (fun w : Vec4 => φ (w 0) (w 1))) z = 0 := by
  let Φ : Vec4 → ℝ := fun w => φ (w 0) (w 1)
  have hΦ_cd2 : ContDiffAt ℝ 2 Φ z :=
    hφ.comp z (DiagDoubleNullData4.uvProj_contDiff.contDiffAt.of_le (by simp))
  have hΦ_diff : DifferentiableAt ℝ Φ z := hΦ_cd2.differentiableAt (by decide)
  have hin : DifferentiableAt ℝ (fun p : ℝ × ℝ => φ p.1 p.2) (z 0, z 1) :=
    hφ.differentiableAt (by decide)
  have hp0 : pderiv4 0 Φ z = deriv (fun u : ℝ => φ u (z 1)) (z 0) := by
    have h1d : DifferentiableAt ℝ (fun u : ℝ => φ u (z 1)) (z 0) := by
      change DifferentiableAt ℝ ((fun p : ℝ × ℝ => φ p.1 p.2) ∘ fun u : ℝ => (u, z 1)) (z 0)
      exact hin.comp (z 0) (differentiableAt_id.prodMk (differentiableAt_const (z 1)))
    apply pderiv4_eq_of_hasDerivAt hΦ_diff
    have hshift : (fun t : ℝ => Φ (z + t • basisVec4 0)) = fun t : ℝ => φ (z 0 + t) (z 1) := by
      ext t; simp [Φ, basisVec4_apply]
    rw [hshift]
    let g0 : ℝ → ℝ := fun t => z 0 + t
    have hg0 : HasDerivAt g0 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (z 0)
    have hf0 : HasDerivAt (fun u : ℝ => φ u (z 1))
        (deriv (fun u : ℝ => φ u (z 1)) (z 0)) (g0 0) := by
      dsimp only [g0]; rw [add_zero]; exact h1d.hasDerivAt
    have hc0 := hf0.comp (0 : ℝ) hg0
    have hfn0 : ((fun u : ℝ => φ u (z 1)) ∘ g0) = fun t : ℝ => φ (z 0 + t) (z 1) := rfl
    rw [hfn0, mul_one] at hc0
    exact hc0
  have hp1 : pderiv4 1 Φ z = deriv (fun v : ℝ => φ (z 0) v) (z 1) := by
    have h1d : DifferentiableAt ℝ (fun v : ℝ => φ (z 0) v) (z 1) := by
      change DifferentiableAt ℝ ((fun p : ℝ × ℝ => φ p.1 p.2) ∘ fun v : ℝ => (z 0, v)) (z 1)
      exact hin.comp (z 1) ((differentiableAt_const (z 0)).prodMk differentiableAt_id)
    apply pderiv4_eq_of_hasDerivAt hΦ_diff
    have hshift : (fun t : ℝ => Φ (z + t • basisVec4 1)) = fun t : ℝ => φ (z 0) (z 1 + t) := by
      ext t; simp [Φ, basisVec4_apply]
    rw [hshift]
    let g1 : ℝ → ℝ := fun t => z 1 + t
    have hg1 : HasDerivAt g1 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (z 1)
    have hf1 : HasDerivAt (fun v : ℝ => φ (z 0) v)
        (deriv (fun v : ℝ => φ (z 0) v) (z 1)) (g1 0) := by
      dsimp only [g1]; rw [add_zero]; exact h1d.hasDerivAt
    have hc1 := hf1.comp (0 : ℝ) hg1
    have hfn1 : ((fun v : ℝ => φ (z 0) v) ∘ g1) = fun t : ℝ => φ (z 0) (z 1 + t) := rfl
    rw [hfn1, mul_one] at hc1
    exact hc1
  have hp2_all : ∀ᶠ w in 𝓝 z, pderiv4 2 Φ w = 0 := by
    filter_upwards [hΦ_cd2.eventually (by simp)] with w hw
    exact pderiv4_eq_zero_of_indep (hw.differentiableAt (by decide)) fun t => by
      simp [Φ, basisVec4_apply]
  have hp3_all : ∀ᶠ w in 𝓝 z, pderiv4 3 Φ w = 0 := by
    filter_upwards [hΦ_cd2.eventually (by simp)] with w hw
    exact pderiv4_eq_zero_of_indep (hw.differentiableAt (by decide)) fun t => by
      simp [Φ, basisVec4_apply]
  refine ⟨hp0, hp1, hp2_all.self_of_nhds, hp3_all.self_of_nhds, ?_, ?_, ?_, ?_⟩
  · rw [pderiv4_comm 2 0 hΦ_cd2, pderiv4_eq_of_eventuallyEq hp2_all 0, pderiv4_const]
  · rw [pderiv4_comm 3 0 hΦ_cd2, pderiv4_eq_of_eventuallyEq hp3_all 0, pderiv4_const]
  · rw [pderiv4_comm 2 1 hΦ_cd2, pderiv4_eq_of_eventuallyEq hp2_all 1, pderiv4_const]
  · rw [pderiv4_comm 3 1 hΦ_cd2, pderiv4_eq_of_eventuallyEq hp3_all 1, pderiv4_const]

/-- Smooth diagonal double-null data in exponential log-metric form:
`g = -4 e^{2 η(u, v)} du dv + e^{2 f₁(u, v)} dx² + e^{2 f₂(u, v)} dy²` on `futureHorizonDomain4`. -/
structure ExpDiagDoubleNullData4 where
  η : ℝ → ℝ → ℝ
  f₁ : ℝ → ℝ → ℝ
  f₂ : ℝ → ℝ → ℝ
  hη_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => η p.1 p.2)
    (Set.Ioi (-1) ×ˢ Set.Ioo (-1) 0)
  hf₁_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => f₁ p.1 p.2)
    (Set.Ioi (-1) ×ˢ Set.Ioo (-1) 0)
  hf₂_smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => f₂ p.1 p.2)
    (Set.Ioi (-1) ×ˢ Set.Ioo (-1) 0)

namespace ExpDiagDoubleNullData4

lemma isOpen_uvDomain : IsOpen (Set.Ioi (-1 : ℝ) ×ˢ Set.Ioo (-1 : ℝ) 0) :=
  isOpen_Ioi.prod isOpen_Ioo

/-- Lifted `Vec4 → ℝ` scalar fields `η(z₀, z₁), f₁(z₀, z₁), f₂(z₀, z₁)`. -/
def η4 (E : ExpDiagDoubleNullData4) (z : Vec4) : ℝ := E.η (z 0) (z 1)
def f₁4 (E : ExpDiagDoubleNullData4) (z : Vec4) : ℝ := E.f₁ (z 0) (z 1)
def f₂4 (E : ExpDiagDoubleNullData4) (z : Vec4) : ℝ := E.f₂ (z 0) (z 1)

lemma smooth_η4 (E : ExpDiagDoubleNullData4) :
    ContDiffOn ℝ (⊤ : ℕ∞) E.η4 (futureHorizonDomain4 : Set Vec4) :=
  E.hη_smooth.comp DiagDoubleNullData4.uvProj_contDiff.contDiffOn
    DiagDoubleNullData4.mapsTo_uvProj

lemma smooth_f₁4 (E : ExpDiagDoubleNullData4) :
    ContDiffOn ℝ (⊤ : ℕ∞) E.f₁4 (futureHorizonDomain4 : Set Vec4) :=
  E.hf₁_smooth.comp DiagDoubleNullData4.uvProj_contDiff.contDiffOn
    DiagDoubleNullData4.mapsTo_uvProj

lemma smooth_f₂4 (E : ExpDiagDoubleNullData4) :
    ContDiffOn ℝ (⊤ : ℕ∞) E.f₂4 (futureHorizonDomain4 : Set Vec4) :=
  E.hf₂_smooth.comp DiagDoubleNullData4.uvProj_contDiff.contDiffOn
    DiagDoubleNullData4.mapsTo_uvProj

/-- Associated positive `DiagDoubleNullData4` with `A = e^{2η}, F₁ = e^{2f₁}, F₂ = e^{2f₂}`. -/
def toDiag (E : ExpDiagDoubleNullData4) : DiagDoubleNullData4 where
  A u v := Real.exp (2 * E.η u v)
  F₁ u v := Real.exp (2 * E.f₁ u v)
  F₂ u v := Real.exp (2 * E.f₂ u v)
  hA_smooth := (contDiffOn_const.mul E.hη_smooth).exp
  hF₁_smooth := (contDiffOn_const.mul E.hf₁_smooth).exp
  hF₂_smooth := (contDiffOn_const.mul E.hf₂_smooth).exp
  hA_pos _ _ _ _ := Real.exp_pos _
  hF₁_pos _ _ _ _ := Real.exp_pos _
  hF₂_pos _ _ _ _ := Real.exp_pos _

/-- Closed-form Christoffel array of `E.toDiag.field` on `futureHorizonDomain4`. -/
def christoffelVal (E : ExpDiagDoubleNullData4) (z : Vec4) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  let r₁ := (1 / 2 : ℝ) * (Real.exp (2 * E.f₁4 z) / Real.exp (2 * E.η4 z))
  let r₂ := (1 / 2 : ℝ) * (Real.exp (2 * E.f₂4 z) / Real.exp (2 * E.η4 z))
  ![!![2 * pderiv4 0 E.η4 z, 0, 0, 0;
       0, 0, 0, 0;
       0, 0, r₁ * pderiv4 1 E.f₁4 z, 0;
       0, 0, 0, r₂ * pderiv4 1 E.f₂4 z],
    !![0, 0, 0, 0;
       0, 2 * pderiv4 1 E.η4 z, 0, 0;
       0, 0, r₁ * pderiv4 0 E.f₁4 z, 0;
       0, 0, 0, r₂ * pderiv4 0 E.f₂4 z],
    !![0, 0, pderiv4 0 E.f₁4 z, 0;
       0, 0, pderiv4 1 E.f₁4 z, 0;
       pderiv4 0 E.f₁4 z, pderiv4 1 E.f₁4 z, 0, 0;
       0, 0, 0, 0],
    !![0, 0, 0, pderiv4 0 E.f₂4 z;
       0, 0, 0, pderiv4 1 E.f₂4 z;
       0, 0, 0, 0;
       pderiv4 0 E.f₂4 z, pderiv4 1 E.f₂4 z, 0, 0]]

lemma pderiv4_field_entries (E : ExpDiagDoubleNullData4)
    {z : Vec4} (hz : z ∈ (futureHorizonDomain4 : Set Vec4)) :
    (∀ α : Fin 4, pderiv4 α (fun w : Vec4 => -2 * Real.exp (2 * E.η (w 0) (w 1))) z =
      -4 * Real.exp (2 * E.η4 z) * pderiv4 α E.η4 z) ∧
    (∀ α : Fin 4, pderiv4 α (fun w : Vec4 => Real.exp (2 * E.f₁ (w 0) (w 1))) z =
      2 * Real.exp (2 * E.f₁4 z) * pderiv4 α E.f₁4 z) ∧
    (∀ α : Fin 4, pderiv4 α (fun w : Vec4 => Real.exp (2 * E.f₂ (w 0) (w 1))) z =
      2 * Real.exp (2 * E.f₂4 z) * pderiv4 α E.f₂4 z) ∧
    pderiv4 2 E.η4 z = 0 ∧ pderiv4 3 E.η4 z = 0 ∧
    pderiv4 2 E.f₁4 z = 0 ∧ pderiv4 3 E.f₁4 z = 0 ∧
    pderiv4 2 E.f₂4 z = 0 ∧ pderiv4 3 E.f₂4 z = 0 := by
  have hp_uv : (z 0, z 1) ∈ Set.Ioi (-1 : ℝ) ×ˢ Set.Ioo (-1 : ℝ) 0 :=
    ⟨hz.1, hz.2.1, hz.2.2⟩
  have hη_at : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => E.η p.1 p.2) (z 0, z 1) :=
    (E.hη_smooth.contDiffAt (isOpen_uvDomain.mem_nhds hp_uv)).of_le (by simp)
  have hf₁_at : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => E.f₁ p.1 p.2) (z 0, z 1) :=
    (E.hf₁_smooth.contDiffAt (isOpen_uvDomain.mem_nhds hp_uv)).of_le (by simp)
  have hf₂_at : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => E.f₂ p.1 p.2) (z 0, z 1) :=
    (E.hf₂_smooth.contDiffAt (isOpen_uvDomain.mem_nhds hp_uv)).of_le (by simp)
  have hη_diff : DifferentiableAt ℝ E.η4 z :=
    (E.smooth_η4.contDiffAt (futureHorizonDomain4.isOpen.mem_nhds hz)).differentiableAt (by decide)
  have hf₁_diff : DifferentiableAt ℝ E.f₁4 z :=
    (E.smooth_f₁4.contDiffAt (futureHorizonDomain4.isOpen.mem_nhds hz)).differentiableAt (by decide)
  have hf₂_diff : DifferentiableAt ℝ E.f₂4 z :=
    (E.smooth_f₂4.contDiffAt (futureHorizonDomain4.isOpen.mem_nhds hz)).differentiableAt (by decide)
  have hη_uv := pderiv4_uv_apply hη_at
  have hf₁_uv := pderiv4_uv_apply hf₁_at
  have hf₂_uv := pderiv4_uv_apply hf₂_at
  refine ⟨?_, ?_, ?_, hη_uv.2.2.1, hη_uv.2.2.2.1, hf₁_uv.2.2.1, hf₁_uv.2.2.2.1,
    hf₂_uv.2.2.1, hf₂_uv.2.2.2.1⟩
  · intro α
    change pderiv4 α (fun w : Vec4 => -2 * Real.exp (2 * E.η4 w)) z = _
    rw [pderiv4_const_mul (hη_diff.const_mul 2).exp (-2) α,
      pderiv4_exp (hη_diff.const_mul 2) α,
      pderiv4_const_mul hη_diff 2 α]
    ring
  · intro α
    change pderiv4 α (fun w : Vec4 => Real.exp (2 * E.f₁4 w)) z = _
    rw [pderiv4_exp (hf₁_diff.const_mul 2) α, pderiv4_const_mul hf₁_diff 2 α]
    ring
  · intro α
    change pderiv4 α (fun w : Vec4 => Real.exp (2 * E.f₂4 w)) z = _
    rw [pderiv4_exp (hf₂_diff.const_mul 2) α, pderiv4_const_mul hf₂_diff 2 α]
    ring

private lemma fin4_val_0 : (0 : Fin 4).val = 0 := by decide
private lemma fin4_val_1 : (1 : Fin 4).val = 1 := by decide
private lemma fin4_val_2 : (2 : Fin 4).val = 2 := by decide
private lemma fin4_val_3 : (3 : Fin 4).val = 3 := by decide

private lemma vec4_at_0 {α : Type*} (a b c d : α) : ![a, b, c, d] (0 : Fin 4) = a := rfl
private lemma vec4_at_1 {α : Type*} (a b c d : α) : ![a, b, c, d] (1 : Fin 4) = b := rfl
private lemma vec4_at_2 {α : Type*} (a b c d : α) : ![a, b, c, d] (2 : Fin 4) = c := rfl
private lemma vec4_at_3 {α : Type*} (a b c d : α) : ![a, b, c, d] (3 : Fin 4) = d := rfl

lemma diagDoubleNullMat4_apply (A F₁ F₂ : ℝ) (i j : Fin 4) :
    diagDoubleNullMat4 A F₁ F₂ i j =
      match i.val, j.val with
      | 0, 1 => -2 * A
      | 1, 0 => -2 * A
      | 2, 2 => F₁
      | 3, 3 => F₂
      | _, _ => 0 := by
  fin_cases i <;> fin_cases j <;> simp [diagDoubleNullMat4]

lemma diagDoubleNullInvMat4_apply (A F₁ F₂ : ℝ) (i j : Fin 4) :
    diagDoubleNullInvMat4 A F₁ F₂ i j =
      match i.val, j.val with
      | 0, 1 => -(1 / (2 * A))
      | 1, 0 => -(1 / (2 * A))
      | 2, 2 => 1 / F₁
      | 3, 3 => 1 / F₂
      | _, _ => 0 := by
  fin_cases i <;> fin_cases j <;> simp [diagDoubleNullInvMat4]

/-- Exact 64-component Christoffel identity on `futureHorizonDomain4`. -/
theorem christoffel4_eq_val (E : ExpDiagDoubleNullData4)
    {z : Vec4} (hz : z ∈ (futureHorizonDomain4 : Set Vec4)) (σ μ ν : Fin 4) :
    christoffel4 E.toDiag.field z σ μ ν = E.christoffelVal z σ μ ν := by
  obtain ⟨hd_A, hd_F₁, hd_F₂, hη2, hη3, hf₁2, hf₁3, hf₂2, hf₂3⟩ := E.pderiv4_field_entries hz
  have hinv : (E.toDiag.field z)⁻¹ =
      diagDoubleNullInvMat4 (Real.exp (2 * E.η4 z)) (Real.exp (2 * E.f₁4 z)) (Real.exp (2 * E.f₂4 z)) :=
    diagDoubleNullMat4_inv (Real.exp_pos _).ne' (Real.exp_pos _).ne' (Real.exp_pos _).ne'
  have heη_ne : Real.exp (2 * E.η4 z) ≠ 0 := (Real.exp_pos _).ne'
  have hef₁_ne : Real.exp (2 * E.f₁4 z) ≠ 0 := (Real.exp_pos _).ne'
  have hef₂_ne : Real.exp (2 * E.f₂4 z) ≠ 0 := (Real.exp_pos _).ne'
  unfold christoffel4
  rw [hinv, Fin.sum_univ_four]
  fin_cases σ <;> fin_cases μ <;> fin_cases ν <;>
    (simp only [DiagDoubleNullData4.field, toDiag, diagDoubleNullField4,
       diagDoubleNullMat4_apply, diagDoubleNullInvMat4_apply, christoffelVal,
       Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
       fin4_val_0, fin4_val_1, fin4_val_2, fin4_val_3,
       Matrix.of_apply, vec4_at_0, vec4_at_1, vec4_at_2, vec4_at_3,
       zero_mul, mul_zero, zero_add, add_zero, sub_self, pderiv4_const];
     repeat' first
       | rw [hd_A] | rw [hd_F₁] | rw [hd_F₂]
       | rw [hη2] | rw [hη3] | rw [hf₁2] | rw [hf₁3] | rw [hf₂2] | rw [hf₂3];
     try field_simp [heη_ne, hef₁_ne, hef₂_ne];
     try ring)

private lemma pderiv4_half_exp_ratio_mul {g₁ g₂ h : Vec4 → ℝ} {z : Vec4}
    (hg₁ : DifferentiableAt ℝ g₁ z) (hg₂ : DifferentiableAt ℝ g₂ z)
    (hh : DifferentiableAt ℝ h z) (α : Fin 4) :
    pderiv4 α (fun w => (1 / 2 : ℝ) * (Real.exp (2 * g₁ w) / Real.exp (2 * g₂ w)) * h w) z =
      (Real.exp (2 * g₁ z) / Real.exp (2 * g₂ z)) *
        ((pderiv4 α g₁ z - pderiv4 α g₂ z) * h z + (1 / 2 : ℝ) * pderiv4 α h z) := by
  let s_fn : Vec4 → ℝ := fun w => 2 * g₁ w - 2 * g₂ w
  let e_fn : Vec4 → ℝ := fun w => Real.exp (s_fn w)
  have hg₁2 : DifferentiableAt ℝ (fun w => 2 * g₁ w) z := hg₁.const_mul 2
  have hg₂2 : DifferentiableAt ℝ (fun w => 2 * g₂ w) z := hg₂.const_mul 2
  have hs : DifferentiableAt ℝ s_fn z := hg₁2.sub hg₂2
  have he : DifferentiableAt ℝ e_fn z := hs.exp
  have heh : DifferentiableAt ℝ (fun w => e_fn w * h w) z := he.mul hh
  have hrew : (fun w => (1 / 2 : ℝ) * (Real.exp (2 * g₁ w) / Real.exp (2 * g₂ w)) * h w) =
      fun w => (1 / 2 : ℝ) * (e_fn w * h w) := by
    ext w; dsimp only [e_fn, s_fn]; rw [← Real.exp_sub]; ring
  rw [hrew]
  have h1 := pderiv4_const_mul heh (1 / 2 : ℝ) α
  have h2 := pderiv4_mul he hh α
  have h3 := pderiv4_exp hs α
  have h4 := pderiv4_sub hg₁2 hg₂2 α
  have h5 := pderiv4_const_mul hg₁ 2 α
  have h6 := pderiv4_const_mul hg₂ 2 α
  rw [h1, h2]
  change (1 / 2 : ℝ) * (pderiv4 α (fun w => Real.exp (s_fn w)) z * h z + e_fn z * pderiv4 α h z) = _
  rw [h3]
  change (1 / 2 : ℝ) *
      ((Real.exp (s_fn z) * pderiv4 α (fun w => 2 * g₁ w - 2 * g₂ w) z) * h z +
        e_fn z * pderiv4 α h z) = _
  rw [h4, h5, h6]
  dsimp only [e_fn, s_fn]
  rw [Real.exp_sub]
  ring

/-- Closed-form coordinate partial derivatives `∂_α Γ^σ_{μν}(z)` on `futureHorizonDomain4`,
represented as a `Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ` array for `O(1)` lookup. -/
def dChristoffelVal (E : ExpDiagDoubleNullData4) (z : Vec4) :
    Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  let q₁ := Real.exp (2 * E.f₁4 z) / Real.exp (2 * E.η4 z)
  let q₂ := Real.exp (2 * E.f₂4 z) / Real.exp (2 * E.η4 z)
  ![![!![2 * pderiv4 0 (pderiv4 0 E.η4) z, 0, 0, 0;
         0, 0, 0, 0;
         0, 0, q₁ * ((pderiv4 0 E.f₁4 z - pderiv4 0 E.η4 z) * pderiv4 1 E.f₁4 z +
           (1 / 2 : ℝ) * pderiv4 0 (pderiv4 1 E.f₁4) z), 0;
         0, 0, 0, q₂ * ((pderiv4 0 E.f₂4 z - pderiv4 0 E.η4 z) * pderiv4 1 E.f₂4 z +
           (1 / 2 : ℝ) * pderiv4 0 (pderiv4 1 E.f₂4) z)],
      !![0, 0, 0, 0;
         0, 2 * pderiv4 0 (pderiv4 1 E.η4) z, 0, 0;
         0, 0, q₁ * ((pderiv4 0 E.f₁4 z - pderiv4 0 E.η4 z) * pderiv4 0 E.f₁4 z +
           (1 / 2 : ℝ) * pderiv4 0 (pderiv4 0 E.f₁4) z), 0;
         0, 0, 0, q₂ * ((pderiv4 0 E.f₂4 z - pderiv4 0 E.η4 z) * pderiv4 0 E.f₂4 z +
           (1 / 2 : ℝ) * pderiv4 0 (pderiv4 0 E.f₂4) z)],
      !![0, 0, pderiv4 0 (pderiv4 0 E.f₁4) z, 0;
         0, 0, pderiv4 0 (pderiv4 1 E.f₁4) z, 0;
         pderiv4 0 (pderiv4 0 E.f₁4) z, pderiv4 0 (pderiv4 1 E.f₁4) z, 0, 0;
         0, 0, 0, 0],
      !![0, 0, 0, pderiv4 0 (pderiv4 0 E.f₂4) z;
         0, 0, 0, pderiv4 0 (pderiv4 1 E.f₂4) z;
         0, 0, 0, 0;
         pderiv4 0 (pderiv4 0 E.f₂4) z, pderiv4 0 (pderiv4 1 E.f₂4) z, 0, 0]],
    ![!![2 * pderiv4 0 (pderiv4 1 E.η4) z, 0, 0, 0;
         0, 0, 0, 0;
         0, 0, q₁ * ((pderiv4 1 E.f₁4 z - pderiv4 1 E.η4 z) * pderiv4 1 E.f₁4 z +
           (1 / 2 : ℝ) * pderiv4 1 (pderiv4 1 E.f₁4) z), 0;
         0, 0, 0, q₂ * ((pderiv4 1 E.f₂4 z - pderiv4 1 E.η4 z) * pderiv4 1 E.f₂4 z +
           (1 / 2 : ℝ) * pderiv4 1 (pderiv4 1 E.f₂4) z)],
      !![0, 0, 0, 0;
         0, 2 * pderiv4 1 (pderiv4 1 E.η4) z, 0, 0;
         0, 0, q₁ * ((pderiv4 1 E.f₁4 z - pderiv4 1 E.η4 z) * pderiv4 0 E.f₁4 z +
           (1 / 2 : ℝ) * pderiv4 0 (pderiv4 1 E.f₁4) z), 0;
         0, 0, 0, q₂ * ((pderiv4 1 E.f₂4 z - pderiv4 1 E.η4 z) * pderiv4 0 E.f₂4 z +
           (1 / 2 : ℝ) * pderiv4 0 (pderiv4 1 E.f₂4) z)],
      !![0, 0, pderiv4 0 (pderiv4 1 E.f₁4) z, 0;
         0, 0, pderiv4 1 (pderiv4 1 E.f₁4) z, 0;
         pderiv4 0 (pderiv4 1 E.f₁4) z, pderiv4 1 (pderiv4 1 E.f₁4) z, 0, 0;
         0, 0, 0, 0],
      !![0, 0, 0, pderiv4 0 (pderiv4 1 E.f₂4) z;
         0, 0, 0, pderiv4 1 (pderiv4 1 E.f₂4) z;
         0, 0, 0, 0;
         pderiv4 0 (pderiv4 1 E.f₂4) z, pderiv4 1 (pderiv4 1 E.f₂4) z, 0, 0]],
    ![0, 0, 0, 0],
    ![0, 0, 0, 0]]

lemma pderiv4_second_entries (E : ExpDiagDoubleNullData4)
    {z : Vec4} (hz : z ∈ (futureHorizonDomain4 : Set Vec4)) :
    DifferentiableAt ℝ E.η4 z ∧ DifferentiableAt ℝ E.f₁4 z ∧ DifferentiableAt ℝ E.f₂4 z ∧
    (∀ β : Fin 4, DifferentiableAt ℝ (pderiv4 β E.η4) z ∧
      DifferentiableAt ℝ (pderiv4 β E.f₁4) z ∧
      DifferentiableAt ℝ (pderiv4 β E.f₂4) z) ∧
    pderiv4 1 (pderiv4 0 E.η4) z = pderiv4 0 (pderiv4 1 E.η4) z ∧
    pderiv4 1 (pderiv4 0 E.f₁4) z = pderiv4 0 (pderiv4 1 E.f₁4) z ∧
    pderiv4 1 (pderiv4 0 E.f₂4) z = pderiv4 0 (pderiv4 1 E.f₂4) z ∧
    pderiv4 2 (pderiv4 0 E.η4) z = 0 ∧ pderiv4 3 (pderiv4 0 E.η4) z = 0 ∧
    pderiv4 2 (pderiv4 1 E.η4) z = 0 ∧ pderiv4 3 (pderiv4 1 E.η4) z = 0 ∧
    pderiv4 2 (pderiv4 0 E.f₁4) z = 0 ∧ pderiv4 3 (pderiv4 0 E.f₁4) z = 0 ∧
    pderiv4 2 (pderiv4 1 E.f₁4) z = 0 ∧ pderiv4 3 (pderiv4 1 E.f₁4) z = 0 ∧
    pderiv4 2 (pderiv4 0 E.f₂4) z = 0 ∧ pderiv4 3 (pderiv4 0 E.f₂4) z = 0 ∧
    pderiv4 2 (pderiv4 1 E.f₂4) z = 0 ∧ pderiv4 3 (pderiv4 1 E.f₂4) z = 0 := by
  have hnhd := futureHorizonDomain4.isOpen.mem_nhds hz
  have hη_top := E.smooth_η4.contDiffAt hnhd
  have hf₁_top := E.smooth_f₁4.contDiffAt hnhd
  have hf₂_top := E.smooth_f₂4.contDiffAt hnhd
  have hp_uv : (z 0, z 1) ∈ Set.Ioi (-1 : ℝ) ×ˢ Set.Ioo (-1 : ℝ) 0 := ⟨hz.1, hz.2.1, hz.2.2⟩
  have hη_uv := pderiv4_uv_apply ((E.hη_smooth.contDiffAt (isOpen_uvDomain.mem_nhds hp_uv)).of_le (by simp))
  have hf₁_uv := pderiv4_uv_apply ((E.hf₁_smooth.contDiffAt (isOpen_uvDomain.mem_nhds hp_uv)).of_le (by simp))
  have hf₂_uv := pderiv4_uv_apply ((E.hf₂_smooth.contDiffAt (isOpen_uvDomain.mem_nhds hp_uv)).of_le (by simp))
  refine ⟨hη_top.differentiableAt (by simp), hf₁_top.differentiableAt (by simp),
    hf₂_top.differentiableAt (by simp), fun β => ⟨?_, ?_, ?_⟩,
    pderiv4_comm 1 0 (hη_top.of_le (by simp)),
    pderiv4_comm 1 0 (hf₁_top.of_le (by simp)),
    pderiv4_comm 1 0 (hf₂_top.of_le (by simp)),
    hη_uv.2.2.2.2.1, hη_uv.2.2.2.2.2.1, hη_uv.2.2.2.2.2.2.1, hη_uv.2.2.2.2.2.2.2,
    hf₁_uv.2.2.2.2.1, hf₁_uv.2.2.2.2.2.1, hf₁_uv.2.2.2.2.2.2.1, hf₁_uv.2.2.2.2.2.2.2,
    hf₂_uv.2.2.2.2.1, hf₂_uv.2.2.2.2.2.1, hf₂_uv.2.2.2.2.2.2.1, hf₂_uv.2.2.2.2.2.2.2⟩
  · exact (contDiffAt_pderiv4 (n := 1) β hη_top (by simp)).differentiableAt one_ne_zero
  · exact (contDiffAt_pderiv4 (n := 1) β hf₁_top (by simp)).differentiableAt one_ne_zero
  · exact (contDiffAt_pderiv4 (n := 1) β hf₂_top (by simp)).differentiableAt one_ne_zero

set_option maxHeartbeats 400000 in
theorem pderiv4_christoffel4_eq_val (E : ExpDiagDoubleNullData4)
    {z : Vec4} (hz : z ∈ (futureHorizonDomain4 : Set Vec4)) (α σ μ ν : Fin 4) :
    pderiv4 α (fun w => christoffel4 E.toDiag.field w σ μ ν) z =
      E.dChristoffelVal z α σ μ ν := by
  have hev : (fun w => christoffel4 E.toDiag.field w σ μ ν) =ᶠ[𝓝 z]
      (fun w => E.christoffelVal w σ μ ν) := by
    filter_upwards [futureHorizonDomain4.isOpen.mem_nhds hz] with w hw
    exact E.christoffel4_eq_val hw σ μ ν
  rw [pderiv4_eq_of_eventuallyEq hev α]
  obtain ⟨_, _, _, hη2, hη3, hf₁2, hf₁3, hf₂2, hf₂3⟩ := E.pderiv4_field_entries hz
  obtain ⟨hη_d, hf₁_d, hf₂_d, hp_d, hη_c, hf₁_c, hf₂_c,
    hη02, hη03, hη12, hη13, hf₁02, hf₁03, hf₁12, hf₁13, hf₂02, hf₂03, hf₂12, hf₂13⟩ :=
    E.pderiv4_second_entries hz
  have hr₁0 := pderiv4_half_exp_ratio_mul hf₁_d hη_d (hp_d 0).2.1
  have hr₁1 := pderiv4_half_exp_ratio_mul hf₁_d hη_d (hp_d 1).2.1
  have hr₂0 := pderiv4_half_exp_ratio_mul hf₂_d hη_d (hp_d 0).2.2
  have hr₂1 := pderiv4_half_exp_ratio_mul hf₂_d hη_d (hp_d 1).2.2
  have hmη0 := pderiv4_const_mul (hp_d 0).1 2
  have hmη1 := pderiv4_const_mul (hp_d 1).1 2
  fin_cases σ <;> fin_cases μ <;> fin_cases ν <;> fin_cases α <;>
    (simp only [christoffelVal, dChristoffelVal, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
       Fin.isValue, Matrix.of_apply, vec4_at_0, vec4_at_1, vec4_at_2, vec4_at_3,
       Matrix.zero_apply];
     (try first
       | rw [pderiv4_const]
       | rw [hr₁0] | rw [hr₁1] | rw [hr₂0] | rw [hr₂1]
       | rw [hmη0] | rw [hmη1]);
     repeat' first
       | rw [hη2] | rw [hη3] | rw [hf₁2] | rw [hf₁3] | rw [hf₂2] | rw [hf₂3]
       | rw [hη_c] | rw [hf₁_c] | rw [hf₂_c]
       | rw [hη02] | rw [hη03] | rw [hη12] | rw [hη13]
       | rw [hf₁02] | rw [hf₁03] | rw [hf₁12] | rw [hf₁13]
       | rw [hf₂02] | rw [hf₂03] | rw [hf₂12] | rw [hf₂13];
     (try ring1))

/-- Closed-form Riemann tensor `R^σ_{ρμν}(z)` on `futureHorizonDomain4`. -/
def riemannVal (E : ExpDiagDoubleNullData4) (z : Vec4) (σ ρ μ ν : Fin 4) : ℝ :=
  E.dChristoffelVal z μ σ ν ρ - E.dChristoffelVal z ν σ μ ρ +
    ∑ lam : Fin 4,
      (E.christoffelVal z σ μ lam * E.christoffelVal z lam ν ρ -
       E.christoffelVal z σ ν lam * E.christoffelVal z lam μ ρ)

theorem riemann4_eq_val (E : ExpDiagDoubleNullData4)
    {z : Vec4} (hz : z ∈ (futureHorizonDomain4 : Set Vec4)) (σ ρ μ ν : Fin 4) :
    riemann4 E.toDiag.field z σ ρ μ ν = E.riemannVal z σ ρ μ ν := by
  unfold riemann4 riemannVal
  rw [E.pderiv4_christoffel4_eq_val hz μ σ ν ρ,
      E.pderiv4_christoffel4_eq_val hz ν σ μ ρ]
  congr 1
  refine Finset.sum_congr rfl fun lam _ => ?_
  rw [E.christoffel4_eq_val hz σ μ lam, E.christoffel4_eq_val hz lam ν ρ,
      E.christoffel4_eq_val hz σ ν lam, E.christoffel4_eq_val hz lam μ ρ]

/-- Closed-form Ricci tensor `Ric_{μν}(z)` of `E.toDiag.field` on `futureHorizonDomain4`. -/
def ricciVal (E : ExpDiagDoubleNullData4) (z : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let r₀₁ := -2 * pderiv4 0 (pderiv4 1 E.η4) z -
      pderiv4 0 (pderiv4 1 E.f₁4) z - pderiv4 0 (pderiv4 1 E.f₂4) z -
      pderiv4 0 E.f₁4 z * pderiv4 1 E.f₁4 z - pderiv4 0 E.f₂4 z * pderiv4 1 E.f₂4 z
  let s_cr := (1 / 2 : ℝ) * (pderiv4 0 E.f₁4 z * pderiv4 1 E.f₂4 z +
      pderiv4 1 E.f₁4 z * pderiv4 0 E.f₂4 z)
  !![2 * pderiv4 0 E.η4 z * (pderiv4 0 E.f₁4 z + pderiv4 0 E.f₂4 z) -
       (pderiv4 0 E.f₁4 z) ^ 2 - pderiv4 0 (pderiv4 0 E.f₁4) z -
       (pderiv4 0 E.f₂4 z) ^ 2 - pderiv4 0 (pderiv4 0 E.f₂4) z,
     r₀₁, 0, 0;
     r₀₁,
     2 * pderiv4 1 E.η4 z * (pderiv4 1 E.f₁4 z + pderiv4 1 E.f₂4 z) -
       (pderiv4 1 E.f₁4 z) ^ 2 - pderiv4 1 (pderiv4 1 E.f₁4) z -
       (pderiv4 1 E.f₂4 z) ^ 2 - pderiv4 1 (pderiv4 1 E.f₂4) z,
     0, 0;
     0, 0,
     (pderiv4 0 (pderiv4 1 E.f₁4) z + pderiv4 0 E.f₁4 z * pderiv4 1 E.f₁4 z + s_cr) *
       (Real.exp (2 * E.f₁4 z) / Real.exp (2 * E.η4 z)),
     0;
     0, 0, 0,
     (pderiv4 0 (pderiv4 1 E.f₂4) z + pderiv4 0 E.f₂4 z * pderiv4 1 E.f₂4 z + s_cr) *
       (Real.exp (2 * E.f₂4 z) / Real.exp (2 * E.η4 z))]

/-- Exact 16-component Ricci tensor identity on `futureHorizonDomain4`. -/
theorem ricci4_eq_val (E : ExpDiagDoubleNullData4)
    {z : Vec4} (hz : z ∈ (futureHorizonDomain4 : Set Vec4)) (μ ν : Fin 4) :
    ricci4 E.toDiag.field z μ ν = E.ricciVal z μ ν := by
  unfold ricci4
  simp_rw [E.riemann4_eq_val hz]
  unfold riemannVal
  fin_cases μ <;> fin_cases ν <;>
    (simp only [Fin.sum_univ_four, dChristoffelVal, christoffelVal, ricciVal,
       Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
       Matrix.of_apply, vec4_at_0, vec4_at_1, vec4_at_2, vec4_at_3, Matrix.zero_apply];
     ring)

/-- Intrinsic Einstein pure-vacuum criterion (`E.toDiag.metric.IsVacuum`) on `futureHorizonDomain4`:
holds if and only if the five PDE components `ricciVal 0 0, 0 1, 1 1, 2 2, 3 3` vanish. -/
theorem isVacuum_iff_ricciVal_zero (E : ExpDiagDoubleNullData4) :
    E.toDiag.metric.IsVacuum ↔
      ∀ z ∈ (futureHorizonDomain4 : Set Vec4),
        E.ricciVal z 0 0 = 0 ∧
        E.ricciVal z 0 1 = 0 ∧
        E.ricciVal z 1 1 = 0 ∧
        E.ricciVal z 2 2 = 0 ∧
        E.ricciVal z 3 3 = 0 := by
  unfold DiagDoubleNullData4.metric
  rw [← coordinateVacuum_iff_intrinsicVacuum futureHorizonDomain4 E.toDiag.field
    E.toDiag.smooth_field E.toDiag.isLorentzian]
  constructor
  · intro hvac z hz
    have hr := fun μ ν => (E.ricci4_eq_val hz μ ν).symm.trans (hvac.ricci_zero z hz μ ν)
    exact ⟨hr 0 0, hr 0 1, hr 1 1, hr 2 2, hr 3 3⟩
  · intro hzero
    refine ⟨futureHorizonDomain4.isOpen, E.toDiag.smooth_field, E.toDiag.isLorentzian, ?_⟩
    intro z hz μ ν
    rw [E.ricci4_eq_val hz μ ν]
    obtain ⟨h00, h01, h11, h22, h33⟩ := hzero z hz
    fin_cases μ <;> fin_cases ν <;>
      simp only [ricciVal, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.of_apply, vec4_at_0, vec4_at_1, vec4_at_2, vec4_at_3] at h00 h01 h11 h22 h33 ⊢ <;>
      assumption

/-- The 8 semi-orthonormal coframe lowered-Riemann scalars of `E` with respect to
`w₀ = -(2 e^{2η} / vp) du, dV = vp dv, e₁ = e^{f₁} dx, e₂ = e^{f₂} dy` (`vp ≠ 0`). -/
def orthRiemann0101 (E : ExpDiagDoubleNullData4) (z : Vec4) : ℝ :=
  pderiv4 0 (pderiv4 1 E.η4) z / Real.exp (2 * E.η4 z)

def orthRiemann0202 (E : ExpDiagDoubleNullData4) (vp : ℝ) (z : Vec4) : ℝ :=
  (vp ^ 2 / (4 * (Real.exp (2 * E.η4 z)) ^ 2)) *
    (pderiv4 0 (pderiv4 0 E.f₁4) z + (pderiv4 0 E.f₁4 z) ^ 2 -
      2 * pderiv4 0 E.η4 z * pderiv4 0 E.f₁4 z)

def orthRiemann0303 (E : ExpDiagDoubleNullData4) (vp : ℝ) (z : Vec4) : ℝ :=
  (vp ^ 2 / (4 * (Real.exp (2 * E.η4 z)) ^ 2)) *
    (pderiv4 0 (pderiv4 0 E.f₂4) z + (pderiv4 0 E.f₂4 z) ^ 2 -
      2 * pderiv4 0 E.η4 z * pderiv4 0 E.f₂4 z)

def orthRiemann1212 (E : ExpDiagDoubleNullData4) (vp : ℝ) (z : Vec4) : ℝ :=
  (pderiv4 1 (pderiv4 1 E.f₁4) z + (pderiv4 1 E.f₁4 z) ^ 2 -
    2 * pderiv4 1 E.η4 z * pderiv4 1 E.f₁4 z) / vp ^ 2

def orthRiemann1313 (E : ExpDiagDoubleNullData4) (vp : ℝ) (z : Vec4) : ℝ :=
  (pderiv4 1 (pderiv4 1 E.f₂4) z + (pderiv4 1 E.f₂4 z) ^ 2 -
    2 * pderiv4 1 E.η4 z * pderiv4 1 E.f₂4 z) / vp ^ 2

def orthRiemann2323 (E : ExpDiagDoubleNullData4) (z : Vec4) : ℝ :=
  -((1 / 2 : ℝ) / Real.exp (2 * E.η4 z)) *
    (pderiv4 0 E.f₁4 z * pderiv4 1 E.f₂4 z + pderiv4 1 E.f₁4 z * pderiv4 0 E.f₂4 z)

def orthRiemann0212 (E : ExpDiagDoubleNullData4) (z : Vec4) : ℝ :=
  -((1 / 2 : ℝ) / Real.exp (2 * E.η4 z)) *
    (pderiv4 0 (pderiv4 1 E.f₁4) z + pderiv4 0 E.f₁4 z * pderiv4 1 E.f₁4 z)

def orthRiemann0313 (E : ExpDiagDoubleNullData4) (z : Vec4) : ℝ :=
  -((1 / 2 : ℝ) / Real.exp (2 * E.η4 z)) *
    (pderiv4 0 (pderiv4 1 E.f₂4) z + pderiv4 0 E.f₂4 z * pderiv4 1 E.f₂4 z)

lemma orthRiemann1212_add_1313_eq_neg_ricci11 (E : ExpDiagDoubleNullData4) (vp : ℝ) (z : Vec4) :
    E.orthRiemann1212 vp z + E.orthRiemann1313 vp z = -E.ricciVal z 1 1 / vp ^ 2 := by
  simp only [orthRiemann1212, orthRiemann1313, ricciVal,
    Matrix.of_apply, vec4_at_1]
  ring

/-- Coframe wedge-product expansion of `loweredRiemann4` in coordinate indices `(a, b, c, d)`. -/
def loweredRiemannWedgeVal (E : ExpDiagDoubleNullData4) (vp : ℝ) (z : Vec4)
    (a b c d : Fin 4) : ℝ :=
  let w₀ : Fin 4 → ℝ := ![-(2 * Real.exp (2 * E.η4 z) / vp), 0, 0, 0]
  let dV : Fin 4 → ℝ := ![0, vp, 0, 0]
  let e₁ : Fin 4 → ℝ := ![0, 0, Real.exp (E.f₁4 z), 0]
  let e₂ : Fin 4 → ℝ := ![0, 0, 0, Real.exp (E.f₂4 z)]
  E.orthRiemann0101 z * (wedgeBivector4 w₀ dV a b * wedgeBivector4 w₀ dV c d) +
  E.orthRiemann0202 vp z * (wedgeBivector4 w₀ e₁ a b * wedgeBivector4 w₀ e₁ c d) +
  E.orthRiemann0303 vp z * (wedgeBivector4 w₀ e₂ a b * wedgeBivector4 w₀ e₂ c d) +
  E.orthRiemann1212 vp z * (wedgeBivector4 dV e₁ a b * wedgeBivector4 dV e₁ c d) +
  E.orthRiemann1313 vp z * (wedgeBivector4 dV e₂ a b * wedgeBivector4 dV e₂ c d) +
  E.orthRiemann2323 z * (wedgeBivector4 e₁ e₂ a b * wedgeBivector4 e₁ e₂ c d) +
  E.orthRiemann0212 z * (wedgeBivector4 w₀ e₁ a b * wedgeBivector4 dV e₁ c d +
                         wedgeBivector4 dV e₁ a b * wedgeBivector4 w₀ e₁ c d) +
  E.orthRiemann0313 z * (wedgeBivector4 w₀ e₂ a b * wedgeBivector4 dV e₂ c d +
                         wedgeBivector4 dV e₂ a b * wedgeBivector4 w₀ e₂ c d)

private lemma exp_two_mul_eq_sq (t : ℝ) : Real.exp (2 * t) = (Real.exp t) ^ 2 := by
  rw [two_mul, Real.exp_add, sq]

set_option maxHeartbeats 800000 in
/-- Exact 256-component coframe wedge expansion of `loweredRiemann4 E.toDiag.field`. -/
theorem loweredRiemann4_eq_wedge (E : ExpDiagDoubleNullData4)
    {z : Vec4} (hz : z ∈ (futureHorizonDomain4 : Set Vec4))
    {vp : ℝ} (hvp : vp ≠ 0) (a b c d : Fin 4) :
    loweredRiemann4 E.toDiag.field z a b c d = E.loweredRiemannWedgeVal vp z a b c d := by
  have hη4_def : E.η (z 0) (z 1) = E.η4 z := rfl
  have hf₁4_def : E.f₁ (z 0) (z 1) = E.f₁4 z := rfl
  have hf₂4_def : E.f₂ (z 0) (z 1) = E.f₂4 z := rfl
  have heη : Real.exp (2 * E.η4 z) ≠ 0 := (Real.exp_pos _).ne'
  have hef₁ : Real.exp (2 * E.f₁4 z) = (Real.exp (E.f₁4 z)) ^ 2 := exp_two_mul_eq_sq _
  have hef₂ : Real.exp (2 * E.f₂4 z) = (Real.exp (E.f₂4 z)) ^ 2 := exp_two_mul_eq_sq _
  unfold loweredRiemann4
  simp_rw [E.riemann4_eq_val hz]
  fin_cases d <;> fin_cases a <;> fin_cases b <;> fin_cases c <;>
    (simp only [Fin.sum_univ_four, DiagDoubleNullData4.field, toDiag, diagDoubleNullField4,
       diagDoubleNullMat4, riemannVal, dChristoffelVal, christoffelVal,
       loweredRiemannWedgeVal, wedgeBivector4,
       orthRiemann0101, orthRiemann0202, orthRiemann0303, orthRiemann1212, orthRiemann1313,
       orthRiemann2323, orthRiemann0212, orthRiemann0313,
       Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
       Matrix.of_apply, vec4_at_0, vec4_at_1, vec4_at_2, vec4_at_3, Matrix.zero_apply,
       zero_mul, mul_zero, add_zero, zero_add, sub_self, sub_zero, zero_sub, neg_zero];
     try rw [hη4_def];
     try rw [hf₁4_def];
     try rw [hf₂4_def];
     try rw [hef₁];
     try rw [hef₂];
     try field_simp [heη, hvp];
     try ring1)

/-! ## Section 3C: Intrinsic Coframe Calculus and `IntrinsicDoubleNullTidalStructure4` Constructor -/

lemma coordinateVelocity_preferredChart_eq {U : TopologicalSpace.Opens Vec4}
    (p : U) (Y : PseudoRiemannianMetric.TangentField I₄ U) :
    AtlasConnection.coordinateVelocity (chartAt Vec4 p) Y = Y := by
  funext q
  change mvfderiv I₄ (chartAt Vec4 p) q (Y q) = Y q
  have hid : mvfderiv I₄ (chartAt Vec4 p) q = ContinuousLinearMap.id ℝ Vec4 :=
    mfderiv_extChartAt_self (I := I₄) (x := q)
  rw [hid]
  rfl

lemma open_tangentField_mdifferentiableAt {U : TopologicalSpace.Opens Vec4}
    {Y : PseudoRiemannianMetric.TangentField I₄ U} {p : U}
    (hY : MDifferentiableAt I₄ (𝓘(ℝ, Vec4)).tangent
      (fun q => Bundle.TotalSpace.mk' Vec4 q (Y q)) p) :
    MDifferentiableAt I₄ I₄ (fun q : U => (Y q : Vec4)) p := by
  have hc : chartAt Vec4 p ∈ IsManifold.maximalAtlas I₄ ∞ U :=
    IsManifold.chart_mem_maximalAtlas p
  have hp : p ∈ (chartAt Vec4 p).source := mem_chart_source Vec4 p
  have h := AtlasConnection.coordinateVelocity_mdifferentiable (chartAt Vec4 p) hc hp Y hY
  rwa [coordinateVelocity_preferredChart_eq p Y] at h

lemma open_tangentField_contMDiffAt {U : TopologicalSpace.Opens Vec4}
    {Y : PseudoRiemannianMetric.TangentField I₄ U} {p : U}
    (hY : ContMDiffAt I₄ (𝓘(ℝ, Vec4)).tangent ∞
      (fun q => Bundle.TotalSpace.mk' Vec4 q (Y q)) p) :
    ContMDiffAt I₄ I₄ ∞ (fun q : U => (Y q : Vec4)) p := by
  let c := chartAt Vec4 p
  have hc : c ∈ IsManifold.maximalAtlas I₄ ∞ U := IsManifold.chart_mem_maximalAtlas p
  have hp : p ∈ c.source := mem_chart_source Vec4 p
  let sec := fun q : U => Bundle.TotalSpace.mk' Vec4 q (Y q)
  have ht : ContMDiffAt (𝓘(ℝ, Vec4)).tangent (𝓘(ℝ, Vec4)).tangent ∞
      (tangentMap I₄ I₄ c) (sec p) :=
    (contMDiffAt_of_mem_maximalAtlas hc hp).contMDiffAt_tangentMap (by simp)
  have ho : ContMDiffAt (𝓘(ℝ, Vec4)).tangent I₄ ∞
      (fun z : TangentBundle I₄ Vec4 => z.snd) (tangentMap I₄ I₄ c (sec p)) :=
    (contMDiff_snd_tangentBundle_modelSpace (n := ∞) Vec4 I₄).contMDiffAt
  have hcomp : ContMDiffAt I₄ I₄ ∞
      ((fun z : TangentBundle I₄ Vec4 => z.snd) ∘ tangentMap I₄ I₄ c ∘ sec) p :=
    ho.comp p (ht.comp p hY)
  have hfn : ((fun z : TangentBundle I₄ Vec4 => z.snd) ∘ tangentMap I₄ I₄ c ∘ sec) =
      AtlasConnection.coordinateVelocity c Y := rfl
  rw [hfn, coordinateVelocity_preferredChart_eq p Y] at hcomp
  exact hcomp

/-- Coordinate `1`-form `dx^k` typed natively on `TangentSpace I₄ q` for `U : Opens Vec4`. -/
def openCoord1Form4 {U : TopologicalSpace.Opens Vec4} (k : Fin 4) (q : U) :
    TangentSpace I₄ q →L[ℝ] ℝ :=
  coordCLM4 k

@[simp]
lemma openCoord1Form4_apply {U : TopologicalSpace.Opens Vec4} (k : Fin 4) (q : U)
    (v : TangentSpace I₄ q) :
    openCoord1Form4 k q v = (show Vec4 from v) k :=
  rfl

lemma isSmooth1Form4_open_singleCoord {U : TopologicalSpace.Opens Vec4}
    {φ : U → ℝ} (hφ : ContMDiff I₄ 𝓘(ℝ, ℝ) ∞ φ) (k : Fin 4) :
    IsSmooth1Form4 (fun q : U => φ q • openCoord1Form4 k q) := by
  intro X p hX
  have hXv : ContMDiffAt I₄ I₄ ∞ (fun q : U => (X q : Vec4)) p :=
    open_tangentField_contMDiffAt hX
  have hXk : ContMDiffAt I₄ 𝓘(ℝ, ℝ) ∞ (fun q : U => openCoord1Form4 k q (X q)) p :=
    ((coordCLM4 k).contDiff.contMDiff.contMDiffAt).comp p hXv
  exact ContMDiffAt.smul (hφ p) hXk

lemma contMDiff_open_of_contDiffOn {U : TopologicalSpace.Opens Vec4}
    {F : Vec4 → ℝ} (hF : ContDiffOn ℝ (⊤ : ℕ∞) F (U : Set Vec4)) :
    ContMDiff I₄ 𝓘(ℝ, ℝ) ∞ (fun p : U => F (p : Vec4)) := by
  intro p
  exact ((hF.contDiffAt (U.isOpen.mem_nhds p.2)).contMDiffAt).comp p
    contMDiff_subtype_val.contMDiffAt

lemma mvfderiv_open_of_differentiableAt {U : TopologicalSpace.Opens Vec4}
    {F : Vec4 → ℝ} (p : U) (hF : DifferentiableAt ℝ F (p : Vec4)) (v : TangentSpace I₄ p) :
    mvfderiv I₄ (fun q : U => F (q : Vec4)) p v =
      ∑ μ : Fin 4, pderiv4 μ F (p : Vec4) * openCoord1Form4 μ p v := by
  have hsub : MDifferentiableAt I₄ I₄ (fun q : U => (q : Vec4)) p :=
    (contMDiff_subtype_val (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)
  have hcomp : mvfderiv I₄ (F ∘ fun q : U => (q : Vec4)) p =
      (mvfderiv I₄ F (p : Vec4)).comp (mvfderiv I₄ (fun q : U => (q : Vec4)) p) :=
    mfderiv_comp p hF.mdifferentiableAt hsub
  have hid_map : mvfderiv I₄ (fun q : U => (q : Vec4)) p = ContinuousLinearMap.id ℝ Vec4 :=
    mfderiv_extChartAt_self (I := I₄) (x := p)
  have hid : mvfderiv I₄ (fun q : U => (q : Vec4)) p v = (v : Vec4) :=
    DFunLike.congr_fun hid_map v
  have h1 : mvfderiv I₄ (fun q : U => F (q : Vec4)) p v =
      mvfderiv I₄ F (p : Vec4) (mvfderiv I₄ (fun q : U => (q : Vec4)) p v) :=
    DFunLike.congr_fun hcomp v
  let w : Vec4 := v
  have h2 : mvfderiv I₄ F (p : Vec4) w = fderiv ℝ F (p : Vec4) w := by
    rw [mvfderiv_eq_fderiv]; rfl
  have hv_sum : w = ∑ μ : Fin 4, openCoord1Form4 μ p v • basisVec4 μ := by
    ext i
    simp [Finset.sum_apply, basisVec4_apply, w]
  calc mvfderiv I₄ (fun q : U => F (q : Vec4)) p v
      = mvfderiv I₄ F (p : Vec4) w := by rw [h1, hid]
    _ = fderiv ℝ F (p : Vec4) w := h2
    _ = ∑ μ : Fin 4, pderiv4 μ F (p : Vec4) * openCoord1Form4 μ p v := by
        rw [hv_sum, map_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [map_smul, smul_eq_mul, mul_comm]
        rfl

lemma contMDiff_u_comp4 {g : ℝ → ℝ} (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (Set.Ioi (-1))) :
    ContMDiff I₄ 𝓘(ℝ, ℝ) ∞ (fun p : futureHorizonDomain4 => g ((p : Vec4) 0)) := by
  refine contMDiff_open_of_contDiffOn (F := fun z : Vec4 => g (z 0)) ?_
  exact hg.comp (coordCLM4 0).contDiff.contDiffOn (fun z hz => hz.1)

lemma contMDiff_v_comp4 {h : ℝ → ℝ} (hh : ContDiffOn ℝ (⊤ : ℕ∞) h (Set.Ioo (-1) 0)) :
    ContMDiff I₄ 𝓘(ℝ, ℝ) ∞ (fun p : futureHorizonDomain4 => h ((p : Vec4) 1)) := by
  refine contMDiff_open_of_contDiffOn (F := fun z : Vec4 => h (z 1)) ?_
  exact hh.comp (coordCLM4 1).contDiff.contDiffOn (fun z hz => ⟨hz.2.1, hz.2.2⟩)

lemma mvfderiv_u_comp4 {g : ℝ → ℝ} (p : futureHorizonDomain4)
    (hg : DifferentiableAt ℝ g ((p : Vec4) 0)) :
    mvfderiv I₄ (fun q : futureHorizonDomain4 => g ((q : Vec4) 0)) p =
      deriv g ((p : Vec4) 0) • openCoord1Form4 0 p := by
  ext v
  have hF : DifferentiableAt ℝ (fun z : Vec4 => g (z 0)) (p : Vec4) :=
    hg.comp (p : Vec4) (coordCLM4 0).differentiableAt
  rw [mvfderiv_open_of_differentiableAt p hF v]
  have hd : ∀ μ : Fin 4,
      pderiv4 μ (fun z : Vec4 => g (z 0)) (p : Vec4) =
        deriv g ((p : Vec4) 0) * (basisVec4 μ 0) := by
    intro μ
    have hch := (hg.hasDerivAt.comp_hasFDerivAt (p : Vec4) (coordCLM4 0).hasFDerivAt).fderiv
    unfold pderiv4
    have hfn : (g ∘ (coordCLM4 0 : Vec4 → ℝ)) = fun z : Vec4 => g (z 0) := rfl
    rw [← hfn, hch]
    simp [coordCLM4_apply]
  simp only [Fin.sum_univ_four, hd, basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    smul_apply, smul_eq_mul]
  ring1

lemma mvfderiv_v_comp4 {h : ℝ → ℝ} (p : futureHorizonDomain4)
    (hh : DifferentiableAt ℝ h ((p : Vec4) 1)) :
    mvfderiv I₄ (fun q : futureHorizonDomain4 => h ((q : Vec4) 1)) p =
      deriv h ((p : Vec4) 1) • openCoord1Form4 1 p := by
  ext v
  have hF : DifferentiableAt ℝ (fun z : Vec4 => h (z 1)) (p : Vec4) :=
    hh.comp (p : Vec4) (coordCLM4 1).differentiableAt
  rw [mvfderiv_open_of_differentiableAt p hF v]
  have hd : ∀ μ : Fin 4,
      pderiv4 μ (fun z : Vec4 => h (z 1)) (p : Vec4) =
        deriv h ((p : Vec4) 1) * (basisVec4 μ 1) := by
    intro μ
    have hch := (hh.hasDerivAt.comp_hasFDerivAt (p : Vec4) (coordCLM4 1).hasFDerivAt).fderiv
    unfold pderiv4
    have hfn : (h ∘ (coordCLM4 1 : Vec4 → ℝ)) = fun z : Vec4 => h (z 1) := rfl
    rw [← hfn, hch]
    simp [coordCLM4_apply]
  simp only [Fin.sum_univ_four, hd, basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    smul_apply, smul_eq_mul]
  ring1

lemma christoffel4_eq_of_eventuallyEq {h₁ h₂ : Sym2Field4} {z : Vec4}
    (hev : h₁ =ᶠ[𝓝 z] h₂) (σ μ ν : Fin 4) :
    christoffel4 h₁ z σ μ ν = christoffel4 h₂ z σ μ ν := by
  have hent : ∀ a b : Fin 4, (fun w => h₁ w a b) =ᶠ[𝓝 z] (fun w => h₂ w a b) :=
    fun a b => hev.mono fun w hw => congrFun (congrFun hw a) b
  unfold christoffel4
  rw [hev.eq_of_nhds]
  congr 1
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [pderiv4_eq_of_eventuallyEq (hent ν ρ) μ,
      pderiv4_eq_of_eventuallyEq (hent μ ρ) ν,
      pderiv4_eq_of_eventuallyEq (hent μ ν) ρ]

lemma riemann4_eq_of_eventuallyEq {h₁ h₂ : Sym2Field4} {z : Vec4}
    (hev : h₁ =ᶠ[𝓝 z] h₂) (σ ρ μ ν : Fin 4) :
    riemann4 h₁ z σ ρ μ ν = riemann4 h₂ z σ ρ μ ν := by
  have hchr : ∀ a b c : Fin 4,
      (fun w => christoffel4 h₁ w a b c) =ᶠ[𝓝 z] (fun w => christoffel4 h₂ w a b c) :=
    fun a b c => hev.eventually_nhds.mono fun w hw => christoffel4_eq_of_eventuallyEq hw a b c
  unfold riemann4
  rw [pderiv4_eq_of_eventuallyEq (hchr σ ν ρ) μ,
      pderiv4_eq_of_eventuallyEq (hchr σ μ ρ) ν]
  congr 1
  refine Finset.sum_congr rfl fun lam _ => ?_
  rw [christoffel4_eq_of_eventuallyEq hev σ μ lam,
      christoffel4_eq_of_eventuallyEq hev lam ν ρ,
      christoffel4_eq_of_eventuallyEq hev σ ν lam,
      christoffel4_eq_of_eventuallyEq hev lam μ ρ]

lemma loweredRiemann4_eq_of_eventuallyEq {h₁ h₂ : Sym2Field4} {z : Vec4}
    (hev : h₁ =ᶠ[𝓝 z] h₂) (a b c d : Fin 4) :
    loweredRiemann4 h₁ z a b c d = loweredRiemann4 h₂ z a b c d := by
  unfold loweredRiemann4
  rw [hev.eq_of_nhds]
  refine Finset.sum_congr rfl fun lam _ => ?_
  rw [riemann4_eq_of_eventuallyEq hev lam c a b]

lemma metricInChart4_eventuallyEq_field (E : ExpDiagDoubleNullData4)
    (p : futureHorizonDomain4) :
    metricInChart4 E.toDiag.metric.toPseudoRiemannianMetric (chartAt Vec4 p) =ᶠ[𝓝 (p : Vec4)]
      E.toDiag.field := by
  filter_upwards [futureHorizonDomain4.isOpen.mem_nhds p.2] with z hz
  exact metricOfComponents_chart futureHorizonDomain4 E.toDiag.field
    E.toDiag.smooth_field
    (fun w hw => (E.toDiag.isLorentzian w hw).isSymm)
    (fun w hw => (E.toDiag.isLorentzian w hw).det_neg.ne)
    p hz

/-- Single-coordinate 1-form covariant derivative formula on `futureHorizonDomain4`:
`(∇_X (φ dx^k))(Y)(p) = (X φ)(p) Y^k(p) - φ(p) ∑_{i,j} Γ^k_{ij}(p) X^i(p) Y^j(p)`. -/
theorem covDeriv1FormEval4_open_singleCoord (E : ExpDiagDoubleNullData4)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : futureHorizonDomain4 → Type _))
    (hg : E.toDiag.metric.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
    {φ : futureHorizonDomain4 → ℝ} (p : futureHorizonDomain4)
    (hφ : MDifferentiableAt I₄ 𝓘(ℝ, ℝ) φ p)
    (k : Fin 4)
    (X Y : PseudoRiemannianMetric.TangentField I₄ futureHorizonDomain4)
    (hY : MDifferentiableAt I₄ (𝓘(ℝ, Vec4)).tangent
      (fun q => Bundle.TotalSpace.mk' Vec4 q (Y q)) p) :
    covDeriv1FormEval4 D (fun q => φ q • openCoord1Form4 k q) X Y p =
      (mvfderiv I₄ φ p (X p)) * openCoord1Form4 k p (Y p) -
        φ p * ∑ i : Fin 4, ∑ j : Fin 4,
          E.christoffelVal (p : Vec4) k i j *
            openCoord1Form4 i p (X p) * openCoord1Form4 j p (Y p) := by
  let g₀ := E.toDiag.metric.toPseudoRiemannianMetric
  let c := chartAt Vec4 p
  have hc : c ∈ IsManifold.maximalAtlas I₄ ∞ futureHorizonDomain4 :=
    IsManifold.chart_mem_maximalAtlas p
  have hp : p ∈ c.source := mem_chart_source Vec4 p
  have hh : ∀ (c' : OpenPartialHomeomorph futureHorizonDomain4 Vec4),
      c' ∈ IsManifold.maximalAtlas I₄ ∞ futureHorizonDomain4 →
      ∀ q ∈ c'.source, ∀ k' i' j' : Fin 4,
        connectionComponent4 D c' q k' i' j' = christoffel4 (metricInChart4 g₀ c') (c' q) k' i' j' :=
    fun c' hc' q hq => connectionComponent4_eq_christoffel4 g₀ D hg ht c' hc' hq
  have hD_eq := connection_eq_symbol_chart g₀ D hh c hc hp Y hY
  have hid_map : mvfderiv I₄ c p = ContinuousLinearMap.id ℝ Vec4 :=
    mfderiv_extChartAt_self (I := I₄) (x := p)
  have hid_apply : ∀ w : TangentSpace I₄ p, mvfderiv I₄ c p w = (w : Vec4) :=
    fun w => DFunLike.congr_fun hid_map w
  have hinv_apply : ∀ w : Vec4, ((mvfderiv I₄ c p).inverse w : Vec4) = w :=
    fun w => open_frame futureHorizonDomain4 w
  let Xv : Vec4 := X p
  let Yv : Vec4 := Y p
  have hDY : openCoord1Form4 k p (D Y p (X p)) =
      coordCLM4 k (mvfderiv I₄ (fun q : futureHorizonDomain4 => (Y q : Vec4)) p (X p)) +
        coordCLM4 k (symbolMap4 g₀ c p Yv Xv) := by
    have h1 : D Y p (X p) =
        AtlasConnection.connectionFromCoefficients c (symbolMap4 g₀ c) Y p (X p) :=
      DFunLike.congr_fun hD_eq (X p)
    rw [h1]
    unfold AtlasConnection.connectionFromCoefficients
    have hvel := coordinateVelocity_preferredChart_eq p Y
    have harg : (mvfderiv I₄ (AtlasConnection.coordinateVelocity c Y) p +
        (symbolMap4 g₀ c p (AtlasConnection.coordinateVelocity c Y p)).comp (mvfderiv I₄ c p)) (X p) =
        mvfderiv I₄ (fun q : futureHorizonDomain4 => (Y q : Vec4)) p (X p) +
          symbolMap4 g₀ c p Yv Xv := by
      rw [hvel]
      change mvfderiv I₄ (fun q : futureHorizonDomain4 => (Y q : Vec4)) p (X p) +
        symbolMap4 g₀ c p Yv (mvfderiv I₄ c p (X p)) = _
      rw [hid_apply (X p)]
    have h2 := hinv_apply (mvfderiv I₄ (fun q : futureHorizonDomain4 => (Y q : Vec4)) p (X p) +
        symbolMap4 g₀ c p Yv Xv)
    change coordCLM4 k ((mvfderiv I₄ c p).inverse
      ((mvfderiv I₄ (AtlasConnection.coordinateVelocity c Y) p +
        (symbolMap4 g₀ c p (AtlasConnection.coordinateVelocity c Y p)).comp (mvfderiv I₄ c p)) (X p))) = _
    rw [harg]
    exact (congrArg (coordCLM4 k) h2).trans (map_add (coordCLM4 k) _ _)
  have hYv : MDifferentiableAt I₄ I₄ (fun q : futureHorizonDomain4 => (Y q : Vec4)) p :=
    open_tangentField_mdifferentiableAt hY
  have hYk_diff : MDifferentiableAt I₄ 𝓘(ℝ, ℝ)
      (fun q : futureHorizonDomain4 => openCoord1Form4 k q (Y q)) p :=
    (coordCLM4 k).differentiableAt.mdifferentiableAt.comp p hYv
  have hYk_der : mvfderiv I₄ (fun q : futureHorizonDomain4 => openCoord1Form4 k q (Y q)) p (X p) =
      coordCLM4 k (mvfderiv I₄ (fun q : futureHorizonDomain4 => (Y q : Vec4)) p (X p)) := by
    have hcomp := mfderiv_comp p (coordCLM4 k).differentiableAt.mdifferentiableAt hYv
    have h1 := DFunLike.congr_fun hcomp (X p)
    change mvfderiv I₄ (fun q : futureHorizonDomain4 => openCoord1Form4 k q (Y q)) p (X p) =
      mvfderiv I₄ (coordCLM4 k) Yv
        (mvfderiv I₄ (fun q : futureHorizonDomain4 => (Y q : Vec4)) p (X p)) at h1
    rw [h1, mvfderiv_eq_fderiv, (coordCLM4 k).fderiv]
    rfl
  have hprod_der :
      mvfderiv I₄ (fun q : futureHorizonDomain4 => φ q * openCoord1Form4 k q (Y q)) p (X p) =
        φ p * coordCLM4 k (mvfderiv I₄ (fun q : futureHorizonDomain4 => (Y q : Vec4)) p (X p)) +
          (mvfderiv I₄ φ p (X p)) * openCoord1Form4 k p (Y p) := by
    have hm := mvfderiv_mul hφ hYk_diff
    have h1 := DFunLike.congr_fun hm (X p)
    simp only [add_apply, smul_apply, smul_eq_mul] at h1
    exact h1.trans (by rw [hYk_der]; ring1)
  have hchr_eq : ∀ k' i' j' : Fin 4,
      christoffel4 (metricInChart4 g₀ c) (c p) k' i' j' = E.christoffelVal (p : Vec4) k' i' j' := by
    intro k' i' j'
    have hcp_eq : (c p : Vec4) = (p : Vec4) := rfl
    rw [hcp_eq, christoffel4_eq_of_eventuallyEq (E.metricInChart4_eventuallyEq_field p) k' i' j',
      E.christoffel4_eq_val p.2 k' i' j']
  have hsym_k : coordCLM4 k (symbolMap4 g₀ c p Yv Xv) =
      ∑ i : Fin 4, ∑ j : Fin 4,
        E.christoffelVal (p : Vec4) k i j *
          openCoord1Form4 i p (X p) * openCoord1Form4 j p (Y p) := by
    have hXv_sum : Xv = ∑ i : Fin 4, openCoord1Form4 i p (X p) • basisVec4 i := by
      ext m; simp [Finset.sum_apply, basisVec4_apply, Xv]
    have hYv_sum : Yv = ∑ j : Fin 4, openCoord1Form4 j p (Y p) • basisVec4 j := by
      ext m; simp [Finset.sum_apply, basisVec4_apply, Yv]
    conv_lhs => rw [hXv_sum]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, smul_eq_mul]
    conv_lhs => rw [hYv_sum]
    rw [map_sum (symbolMap4 g₀ c p), FunLike.coe_sum, Finset.sum_apply, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul (symbolMap4 g₀ c p), smul_apply, map_smul, smul_eq_mul,
      coordCLM4_apply, symbolMap4_basis, hchr_eq]
    ring1
  unfold covDeriv1FormEval4
  have hα_apply : (fun q : futureHorizonDomain4 => (φ q • openCoord1Form4 k q) (Y q)) =
      fun q => φ q * openCoord1Form4 k q (Y q) := by
    ext q; simp
  rw [hα_apply, hprod_der]
  simp only [smul_apply, smul_eq_mul, hDY, hsym_k]
  ring1

/-- Intrinsic lowered-Riemann evaluation on `(futureHorizonDomain4, E.toDiag.metric)` expressed
directly in the semi-orthonormal coframe
`w₀ = -(2 e^{2η} / vp) du, dV = vp dv, e₁ = e^{f₁} dx, e₂ = e^{f₂} dy`. -/
theorem loweredRiemann_open_eq_wedge (E : ExpDiagDoubleNullData4)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : futureHorizonDomain4 → Type _))
    (hg : E.toDiag.metric.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
    (p : futureHorizonDomain4)
    {w₀ dV e₁ e₂ : (q : futureHorizonDomain4) → TangentSpace I₄ q →L[ℝ] ℝ}
    {vp : ℝ} (hvp : vp ≠ 0)
    (hw₀ : w₀ p = (-(2 * Real.exp (2 * E.η4 (p : Vec4)) / vp)) • openCoord1Form4 0 p)
    (hdV : dV p = vp • openCoord1Form4 1 p)
    (he₁ : e₁ p = Real.exp (E.f₁4 (p : Vec4)) • openCoord1Form4 2 p)
    (he₂ : e₂ p = Real.exp (E.f₂4 (p : Vec4)) • openCoord1Form4 3 p)
    (u₁ u₂ u₃ u₄ : TangentSpace I₄ p) :
    (loweredRiemann E.toDiag.metric.toPseudoRiemannianMetric D
        (leviCivita_contMDiffOn E.toDiag.metric.toPseudoRiemannianMetric D hg ht) ht p).eval
        u₁ u₂ u₃ u₄ =
      E.orthRiemann0101 (p : Vec4) *
        (intrinsicWedge2Form4 w₀ dV p u₁ u₂ * intrinsicWedge2Form4 w₀ dV p u₃ u₄) +
      E.orthRiemann0202 vp (p : Vec4) *
        (intrinsicWedge2Form4 w₀ e₁ p u₁ u₂ * intrinsicWedge2Form4 w₀ e₁ p u₃ u₄) +
      E.orthRiemann0303 vp (p : Vec4) *
        (intrinsicWedge2Form4 w₀ e₂ p u₁ u₂ * intrinsicWedge2Form4 w₀ e₂ p u₃ u₄) +
      E.orthRiemann1212 vp (p : Vec4) *
        (intrinsicWedge2Form4 dV e₁ p u₁ u₂ * intrinsicWedge2Form4 dV e₁ p u₃ u₄) +
      E.orthRiemann1313 vp (p : Vec4) *
        (intrinsicWedge2Form4 dV e₂ p u₁ u₂ * intrinsicWedge2Form4 dV e₂ p u₃ u₄) +
      E.orthRiemann2323 (p : Vec4) *
        (intrinsicWedge2Form4 e₁ e₂ p u₁ u₂ * intrinsicWedge2Form4 e₁ e₂ p u₃ u₄) +
      E.orthRiemann0212 (p : Vec4) *
        (intrinsicWedge2Form4 w₀ e₁ p u₁ u₂ * intrinsicWedge2Form4 dV e₁ p u₃ u₄ +
         intrinsicWedge2Form4 dV e₁ p u₁ u₂ * intrinsicWedge2Form4 w₀ e₁ p u₃ u₄) +
      E.orthRiemann0313 (p : Vec4) *
        (intrinsicWedge2Form4 w₀ e₂ p u₁ u₂ * intrinsicWedge2Form4 dV e₂ p u₃ u₄ +
         intrinsicWedge2Form4 dV e₂ p u₁ u₂ * intrinsicWedge2Form4 w₀ e₂ p u₃ u₄) := by
  let g₀ := E.toDiag.metric.toPseudoRiemannianMetric
  let c := chartAt Vec4 p
  have hc : c ∈ IsManifold.maximalAtlas I₄ ∞ futureHorizonDomain4 :=
    IsManifold.chart_mem_maximalAtlas p
  have hp : p ∈ c.source := mem_chart_source Vec4 p
  let monoML : (TangentSpace I₄ p →L[ℝ] ℝ) → (TangentSpace I₄ p →L[ℝ] ℝ) →
      (TangentSpace I₄ p →L[ℝ] ℝ) → (TangentSpace I₄ p →L[ℝ] ℝ) →
      MultilinearMap ℝ (fun _ : Fin 4 => TangentSpace I₄ p) ℝ := fun l₀ l₁ l₂ l₃ =>
    (MultilinearMap.mkPiAlgebra ℝ (Fin 4) ℝ).compLinearMap
      ![l₀.toLinearMap, l₁.toLinearMap, l₂.toLinearMap, l₃.toLinearMap]
  let wedgeML : (TangentSpace I₄ p →L[ℝ] ℝ) → (TangentSpace I₄ p →L[ℝ] ℝ) →
      (TangentSpace I₄ p →L[ℝ] ℝ) → (TangentSpace I₄ p →L[ℝ] ℝ) →
      MultilinearMap ℝ (fun _ : Fin 4 => TangentSpace I₄ p) ℝ := fun α₁ β₁ α₂ β₂ =>
    monoML α₁ β₁ α₂ β₂ - monoML α₁ β₁ β₂ α₂ - monoML β₁ α₁ α₂ β₂ + monoML β₁ α₁ β₂ α₂
  have hwedge : ∀ (α₁ β₁ α₂ β₂ : TangentSpace I₄ p →L[ℝ] ℝ) (m : Fin 4 → TangentSpace I₄ p),
      wedgeML α₁ β₁ α₂ β₂ m =
        (α₁ (m 0) * β₁ (m 1) - α₁ (m 1) * β₁ (m 0)) *
        (α₂ (m 2) * β₂ (m 3) - α₂ (m 3) * β₂ (m 2)) := by
    intro α₁ β₁ α₂ β₂ m
    simp only [wedgeML, monoML, add_apply, sub_apply,
      MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply, Fin.prod_univ_four,
      vec4_at_0, vec4_at_1, vec4_at_2, vec4_at_3, ContinuousLinearMap.coe_coe]
    ring1
  let rhsML : MultilinearMap ℝ (fun _ : Fin 4 => TangentSpace I₄ p) ℝ :=
    E.orthRiemann0101 (p : Vec4) • wedgeML (w₀ p) (dV p) (w₀ p) (dV p) +
    E.orthRiemann0202 vp (p : Vec4) • wedgeML (w₀ p) (e₁ p) (w₀ p) (e₁ p) +
    E.orthRiemann0303 vp (p : Vec4) • wedgeML (w₀ p) (e₂ p) (w₀ p) (e₂ p) +
    E.orthRiemann1212 vp (p : Vec4) • wedgeML (dV p) (e₁ p) (dV p) (e₁ p) +
    E.orthRiemann1313 vp (p : Vec4) • wedgeML (dV p) (e₂ p) (dV p) (e₂ p) +
    E.orthRiemann2323 (p : Vec4) • wedgeML (e₁ p) (e₂ p) (e₁ p) (e₂ p) +
    E.orthRiemann0212 (p : Vec4) •
      (wedgeML (w₀ p) (e₁ p) (dV p) (e₁ p) + wedgeML (dV p) (e₁ p) (w₀ p) (e₁ p)) +
    E.orthRiemann0313 (p : Vec4) •
      (wedgeML (w₀ p) (e₂ p) (dV p) (e₂ p) + wedgeML (dV p) (e₂ p) (w₀ p) (e₂ p))
  let lhsML : MultilinearMap ℝ (fun _ : Fin 4 => TangentSpace I₄ p) ℝ :=
    loweredRiemann g₀ D (leviCivita_contMDiffOn g₀ D hg ht) ht p
  suffices hML : lhsML = rhsML by
    have h1 := DFunLike.congr_fun hML ![u₁, u₂, u₃, u₄]
    change (loweredRiemann g₀ D (leviCivita_contMDiffOn g₀ D hg ht) ht p).eval u₁ u₂ u₃ u₄ =
      rhsML ![u₁, u₂, u₃, u₄] at h1
    rw [h1]
    simp only [rhsML, add_apply, smul_apply, smul_eq_mul,
      hwedge, intrinsicWedge2Form4, vec4_at_0, vec4_at_1, vec4_at_2, vec4_at_3]
  let eb : Fin 4 → TangentSpace I₄ p := fun a => basisVec4 a
  have hw₀_b : ∀ a : Fin 4, w₀ p (eb a) =
      (![-(2 * Real.exp (2 * E.η4 (p : Vec4)) / vp), 0, 0, 0] : Fin 4 → ℝ) a := by
    intro a; rw [hw₀]
    fin_cases a <;>
      simp [eb, openCoord1Form4_apply, basisVec4_apply, vec4_at_2, vec4_at_3]
  have hdV_b : ∀ a : Fin 4, dV p (eb a) = (![0, vp, 0, 0] : Fin 4 → ℝ) a := by
    intro a; rw [hdV]
    fin_cases a <;>
      simp [eb, openCoord1Form4_apply, basisVec4_apply, vec4_at_2, vec4_at_3]
  have he₁_b : ∀ a : Fin 4, e₁ p (eb a) =
      (![0, 0, Real.exp (E.f₁4 (p : Vec4)), 0] : Fin 4 → ℝ) a := by
    intro a; rw [he₁]
    fin_cases a <;>
      simp [eb, openCoord1Form4_apply, basisVec4_apply, vec4_at_2, vec4_at_3]
  have he₂_b : ∀ a : Fin 4, e₂ p (eb a) =
      (![0, 0, 0, Real.exp (E.f₂4 (p : Vec4))] : Fin 4 → ℝ) a := by
    intro a; rw [he₂]
    fin_cases a <;>
      simp [eb, openCoord1Form4_apply, basisVec4_apply, vec4_at_2, vec4_at_3]
  have hbasis_eq : ∀ a b c' d : Fin 4,
      lhsML ![eb a, eb b, eb c', eb d] = rhsML ![eb a, eb b, eb c', eb d] := by
    intro a b c' d
    have hlhs := loweredRiemann_chart_eq_loweredRiemann4 g₀ D hg ht c hc hp a b c' d
    rw [open_frame futureHorizonDomain4, open_frame futureHorizonDomain4,
      open_frame futureHorizonDomain4, open_frame futureHorizonDomain4] at hlhs
    have hcp_eq : (c p : Vec4) = (p : Vec4) := rfl
    rw [hcp_eq, loweredRiemann4_eq_of_eventuallyEq (E.metricInChart4_eventuallyEq_field p) a b c' d]
      at hlhs
    change lhsML ![eb a, eb b, eb c', eb d] =
      loweredRiemann4 E.toDiag.field (p : Vec4) a b c' d at hlhs
    rw [hlhs, E.loweredRiemann4_eq_wedge p.2 hvp a b c' d]
    simp only [rhsML, loweredRiemannWedgeVal, wedgeBivector4,
      add_apply, smul_apply, smul_eq_mul, hwedge,
      vec4_at_0, vec4_at_1, vec4_at_2, vec4_at_3, hw₀_b, hdV_b, he₁_b, he₂_b]
    ring1
  have hv_sum : ∀ v : Vec4, v = ∑ a : Fin 4, v a • basisVec4 a := by
    intro v; ext j; simp [Finset.sum_apply, basisVec4_apply]
  ext m
  have hm : m = fun i : Fin 4 => ∑ a : Fin 4, ((show Vec4 from m i) a) • eb a := by
    funext i
    exact hv_sum (m i)
  rw [hm, lhsML.map_sum_finset, rhsML.map_sum_finset]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hf_smul : (fun i : Fin 4 => ((show Vec4 from m i) (f i)) • eb (f i)) =
      fun i => ((show Vec4 from m i) (f i)) • (![eb (f 0), eb (f 1), eb (f 2), eb (f 3)] i) := by
    funext i
    fin_cases i <;> rfl
  rw [hf_smul, lhsML.map_smul_univ, rhsML.map_smul_univ, hbasis_eq (f 0) (f 1) (f 2) (f 3)]


/-! ### Section 3C: Intrinsic Double-Null Connection, Geodesic Completeness, and Tidal Obstruction Wrapper -/


lemma curveVelocity4_open_hasDerivAt_of_contMDiffAt {U : TopologicalSpace.Opens Vec4}
    {σ : ℝ → U} {s : ℝ} (hσ : ContMDiffAt 𝓘(ℝ, ℝ) I₄ 1 σ s) (μ : Fin 4) :
    HasDerivAt (fun r : ℝ => (σ r : Vec4) μ) ((show Vec4 from curveVelocity4 σ s) μ) s := by
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I₄ σ s := hσ.mdifferentiableAt one_ne_zero
  have hsub : MDifferentiableAt I₄ I₄ (fun z : U => (z : Vec4)) (σ s) :=
    (contMDiff_subtype_val (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp s hsub hmd
  have hid : mfderiv I₄ I₄ (fun z : U => (z : Vec4)) (σ s) = ContinuousLinearMap.id ℝ Vec4 :=
    mfderiv_extChartAt_self (I := I₄) (x := σ s)
  have h1 := DFunLike.congr_fun hcomp ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) s)
  rw [hid] at h1
  have hval_cd : ContMDiffAt 𝓘(ℝ, ℝ) I₄ 1 (fun r : ℝ => (σ r : Vec4)) s :=
    (contMDiff_subtype_val (n := 1)).contMDiffAt.comp s hσ
  have hval_diff : DifferentiableAt ℝ (fun r : ℝ => (σ r : Vec4)) s :=
    hval_cd.contDiffAt.differentiableAt one_ne_zero
  have hcoord := (coordCLM4 μ).hasFDerivAt.comp_hasDerivAt s hval_diff.hasDerivAt
  have hfn : ((coordCLM4 μ : Vec4 → ℝ) ∘ fun r : ℝ => (σ r : Vec4)) =
      fun r : ℝ => (σ r : Vec4) μ := rfl
  rw [hfn] at hcoord
  convert hcoord using 1
  unfold curveVelocity4
  have h2 : (mfderiv 𝓘(ℝ, ℝ) I₄ σ s ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) s) : Vec4) =
      deriv (fun r : ℝ => (σ r : Vec4)) s := by
    calc (mfderiv 𝓘(ℝ, ℝ) I₄ σ s ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) s) : Vec4)
        = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Vec4) ((fun z : U => (z : Vec4)) ∘ σ) s
            ((1 : ℝ) : TangentSpace 𝓘(ℝ, ℝ) s) := h1.symm
      _ = fderiv ℝ (fun r : ℝ => (σ r : Vec4)) s (1 : ℝ) := by rw [mfderiv_eq_fderiv]; rfl
      _ = deriv (fun r : ℝ => (σ r : Vec4)) s := rfl
  exact congrArg (coordCLM4 μ) h2

/-- Scalar sum of Levi-Civita connection coefficients of `(dV, dU, e₁, e₂)` on
`futureHorizonDomain4` for `U_aff = u_aff ∘ z_0` and `V_opt = v_opt ∘ z_1`. -/
def connCoeffSum (E : ExpDiagDoubleNullData4) (u_aff v_opt : ℝ → ℝ) (z : Vec4) : ℝ :=
  |deriv (deriv v_opt) (z 1) - 2 * pderiv4 1 E.η4 z * deriv v_opt (z 1)| / (deriv v_opt (z 1)) ^ 2 +
  ((1 / 2 : ℝ) * deriv v_opt (z 1) / Real.exp (2 * E.η4 z)) *
    (|pderiv4 0 E.f₁4 z| + |pderiv4 0 E.f₂4 z|) +
  |deriv (deriv u_aff) (z 0) - 2 * pderiv4 0 E.η4 z * deriv u_aff (z 0)| / (deriv u_aff (z 0)) ^ 2 +
  ((1 / 2 : ℝ) * deriv u_aff (z 0) / Real.exp (2 * E.η4 z)) *
    (|pderiv4 1 E.f₁4 z| + |pderiv4 1 E.f₂4 z|) +
  (|pderiv4 0 E.f₁4 z| + |pderiv4 0 E.f₂4 z|) / deriv u_aff (z 0) +
  (|pderiv4 1 E.f₁4 z| + |pderiv4 1 E.f₂4 z|) / deriv v_opt (z 1)

lemma covDeriv_dU_eq (E : ExpDiagDoubleNullData4)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : futureHorizonDomain4 → Type _))
    (hg : E.toDiag.metric.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
    {u_aff : ℝ → ℝ} (hu_sm : ContDiffOn ℝ (⊤ : ℕ∞) u_aff (Set.Ioi (-1)))
    (hu_pos : ∀ u : ℝ, -1 < u → 0 < deriv u_aff u)
    (X Y : PseudoRiemannianMetric.TangentField I₄ futureHorizonDomain4)
    (p : futureHorizonDomain4)
    (hY : MDifferentiableAt I₄ (𝓘(ℝ, Vec4)).tangent
      (fun q => Bundle.TotalSpace.mk' Vec4 q (Y q)) p) :
    let U_aff : futureHorizonDomain4 → ℝ := fun q => u_aff ((q : Vec4) 0)
    let dU := mvfderiv I₄ U_aff
    let e₁ : (q : futureHorizonDomain4) → TangentSpace I₄ q →L[ℝ] ℝ :=
      fun q => Real.exp (E.f₁4 (q : Vec4)) • openCoord1Form4 2 q
    let e₂ : (q : futureHorizonDomain4) → TangentSpace I₄ q →L[ℝ] ℝ :=
      fun q => Real.exp (E.f₂4 (q : Vec4)) • openCoord1Form4 3 q
    let z := (p : Vec4)
    covDeriv1FormEval4 D dU X Y p =
      ((deriv (deriv u_aff) (z 0) - 2 * pderiv4 0 E.η4 z * deriv u_aff (z 0)) /
        (deriv u_aff (z 0)) ^ 2) * (dU p (X p) * dU p (Y p)) -
      ((1 / 2 : ℝ) * deriv u_aff (z 0) / Real.exp (2 * E.η4 z)) *
        (pderiv4 1 E.f₁4 z * (e₁ p (X p) * e₁ p (Y p)) +
         pderiv4 1 E.f₂4 z * (e₂ p (X p) * e₂ p (Y p))) := by
  intro U_aff dU e₁ e₂ z
  have hdu_sm : ContDiffOn ℝ (⊤ : ℕ∞) (deriv u_aff) (Set.Ioi (-1)) :=
    hu_sm.deriv_of_isOpen isOpen_Ioi (by simp)
  have hdU_fn : dU = fun q : futureHorizonDomain4 =>
      deriv u_aff ((q : Vec4) 0) • openCoord1Form4 0 q := by
    funext q
    exact mvfderiv_u_comp4 q ((hu_sm.contDiffAt (isOpen_Ioi.mem_nhds q.2.1)).differentiableAt (by simp))
  have hφ_md : MDifferentiableAt I₄ 𝓘(ℝ, ℝ)
      (fun q : futureHorizonDomain4 => deriv u_aff ((q : Vec4) 0)) p :=
    ((contMDiff_u_comp4 hdu_sm) p).mdifferentiableAt (by simp)
  have hdu_diff : DifferentiableAt ℝ (deriv u_aff) (z 0) :=
    (hdu_sm.contDiffAt (isOpen_Ioi.mem_nhds p.2.1)).differentiableAt (by simp)
  have hdU_p : dU p = deriv u_aff (z 0) • openCoord1Form4 0 p := congrFun hdU_fn p
  conv_lhs => rw [hdU_fn]
  rw [E.covDeriv1FormEval4_open_singleCoord D hg ht p hφ_md 0 X Y hY,
    mvfderiv_u_comp4 p hdu_diff, hdU_p]
  have hup : deriv u_aff ((p : Vec4) 0) ≠ 0 := (hu_pos ((p : Vec4) 0) p.2.1).ne'
  have hef₁ : Real.exp (2 * E.f₁4 (p : Vec4)) = (Real.exp (E.f₁4 (p : Vec4))) ^ 2 := by
    rw [two_mul, Real.exp_add, sq]
  have hef₂ : Real.exp (2 * E.f₂4 (p : Vec4)) = (Real.exp (E.f₂4 (p : Vec4))) ^ 2 := by
    rw [two_mul, Real.exp_add, sq]
  have heη : Real.exp (2 * E.η4 (p : Vec4)) ≠ 0 := (Real.exp_pos _).ne'
  dsimp only [z] at *
  simp only [e₁, e₂, christoffelVal, Fin.sum_univ_four,
    Fin.isValue, Matrix.of_apply, vec4_at_0, vec4_at_1, vec4_at_2, vec4_at_3,
    smul_apply, smul_eq_mul, hef₁, hef₂]
  field_simp [hup, heη]
  ring1

lemma covDeriv_dV_eq (E : ExpDiagDoubleNullData4)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : futureHorizonDomain4 → Type _))
    (hg : E.toDiag.metric.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
    {v_opt : ℝ → ℝ} (hv_sm : ContDiffOn ℝ (⊤ : ℕ∞) v_opt (Set.Ioo (-1) 0))
    (hv_pos : ∀ v ∈ Set.Ioo (-1 : ℝ) 0, 0 < deriv v_opt v)
    (X Y : PseudoRiemannianMetric.TangentField I₄ futureHorizonDomain4)
    (p : futureHorizonDomain4)
    (hY : MDifferentiableAt I₄ (𝓘(ℝ, Vec4)).tangent
      (fun q => Bundle.TotalSpace.mk' Vec4 q (Y q)) p) :
    let V_opt : futureHorizonDomain4 → ℝ := fun q => v_opt ((q : Vec4) 1)
    let dV := mvfderiv I₄ V_opt
    let e₁ : (q : futureHorizonDomain4) → TangentSpace I₄ q →L[ℝ] ℝ :=
      fun q => Real.exp (E.f₁4 (q : Vec4)) • openCoord1Form4 2 q
    let e₂ : (q : futureHorizonDomain4) → TangentSpace I₄ q →L[ℝ] ℝ :=
      fun q => Real.exp (E.f₂4 (q : Vec4)) • openCoord1Form4 3 q
    let z := (p : Vec4)
    covDeriv1FormEval4 D dV X Y p =
      ((deriv (deriv v_opt) (z 1) - 2 * pderiv4 1 E.η4 z * deriv v_opt (z 1)) /
        (deriv v_opt (z 1)) ^ 2) * (dV p (X p) * dV p (Y p)) -
      ((1 / 2 : ℝ) * deriv v_opt (z 1) / Real.exp (2 * E.η4 z)) *
        (pderiv4 0 E.f₁4 z * (e₁ p (X p) * e₁ p (Y p)) +
         pderiv4 0 E.f₂4 z * (e₂ p (X p) * e₂ p (Y p))) := by
  intro V_opt dV e₁ e₂ z
  have hdv_sm : ContDiffOn ℝ (⊤ : ℕ∞) (deriv v_opt) (Set.Ioo (-1) 0) :=
    hv_sm.deriv_of_isOpen isOpen_Ioo (by simp)
  have hdV_fn : dV = fun q : futureHorizonDomain4 =>
      deriv v_opt ((q : Vec4) 1) • openCoord1Form4 1 q := by
    funext q
    exact mvfderiv_v_comp4 q
      ((hv_sm.contDiffAt (isOpen_Ioo.mem_nhds ⟨q.2.2.1, q.2.2.2⟩)).differentiableAt (by simp))
  have hφ_md : MDifferentiableAt I₄ 𝓘(ℝ, ℝ)
      (fun q : futureHorizonDomain4 => deriv v_opt ((q : Vec4) 1)) p :=
    ((contMDiff_v_comp4 hdv_sm) p).mdifferentiableAt (by simp)
  have hdv_diff : DifferentiableAt ℝ (deriv v_opt) (z 1) :=
    (hdv_sm.contDiffAt (isOpen_Ioo.mem_nhds ⟨p.2.2.1, p.2.2.2⟩)).differentiableAt (by simp)
  have hdV_p : dV p = deriv v_opt (z 1) • openCoord1Form4 1 p := congrFun hdV_fn p
  conv_lhs => rw [hdV_fn]
  rw [E.covDeriv1FormEval4_open_singleCoord D hg ht p hφ_md 1 X Y hY,
    mvfderiv_v_comp4 p hdv_diff, hdV_p]
  have hvp : deriv v_opt ((p : Vec4) 1) ≠ 0 := (hv_pos ((p : Vec4) 1) ⟨p.2.2.1, p.2.2.2⟩).ne'
  have hef₁ : Real.exp (2 * E.f₁4 (p : Vec4)) = (Real.exp (E.f₁4 (p : Vec4))) ^ 2 := by
    rw [two_mul, Real.exp_add, sq]
  have hef₂ : Real.exp (2 * E.f₂4 (p : Vec4)) = (Real.exp (E.f₂4 (p : Vec4))) ^ 2 := by
    rw [two_mul, Real.exp_add, sq]
  have heη : Real.exp (2 * E.η4 (p : Vec4)) ≠ 0 := (Real.exp_pos _).ne'
  dsimp only [z] at *
  simp only [e₁, e₂, christoffelVal, Fin.sum_univ_four,
    Fin.isValue, Matrix.of_apply, vec4_at_0, vec4_at_1, vec4_at_2, vec4_at_3,
    smul_apply, smul_eq_mul, hef₁, hef₂]
  field_simp [hvp, heη]
  ring1

lemma covDeriv_e₁_eq (E : ExpDiagDoubleNullData4)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : futureHorizonDomain4 → Type _))
    (hg : E.toDiag.metric.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
    {u_aff v_opt : ℝ → ℝ}
    (hu_sm : ContDiffOn ℝ (⊤ : ℕ∞) u_aff (Set.Ioi (-1)))
    (hv_sm : ContDiffOn ℝ (⊤ : ℕ∞) v_opt (Set.Ioo (-1) 0))
    (hu_pos : ∀ u : ℝ, -1 < u → 0 < deriv u_aff u)
    (hv_pos : ∀ v ∈ Set.Ioo (-1 : ℝ) 0, 0 < deriv v_opt v)
    (X Y : PseudoRiemannianMetric.TangentField I₄ futureHorizonDomain4)
    (p : futureHorizonDomain4)
    (hY : MDifferentiableAt I₄ (𝓘(ℝ, Vec4)).tangent
      (fun q => Bundle.TotalSpace.mk' Vec4 q (Y q)) p) :
    let U_aff : futureHorizonDomain4 → ℝ := fun q => u_aff ((q : Vec4) 0)
    let V_opt : futureHorizonDomain4 → ℝ := fun q => v_opt ((q : Vec4) 1)
    let dU := mvfderiv I₄ U_aff
    let dV := mvfderiv I₄ V_opt
    let e₁ : (q : futureHorizonDomain4) → TangentSpace I₄ q →L[ℝ] ℝ :=
      fun q => Real.exp (E.f₁4 (q : Vec4)) • openCoord1Form4 2 q
    let z := (p : Vec4)
    covDeriv1FormEval4 D e₁ X Y p =
      -((pderiv4 0 E.f₁4 z / deriv u_aff (z 0)) * (e₁ p (X p) * dU p (Y p)) +
        (pderiv4 1 E.f₁4 z / deriv v_opt (z 1)) * (e₁ p (X p) * dV p (Y p))) := by
  intro U_aff V_opt dU dV e₁ z
  have hf₁_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 => Real.exp (E.f₁4 w))
      (futureHorizonDomain4 : Set Vec4) := E.smooth_f₁4.exp
  have hφ_md : MDifferentiableAt I₄ 𝓘(ℝ, ℝ)
      (fun q : futureHorizonDomain4 => Real.exp (E.f₁4 (q : Vec4))) p :=
    ((contMDiff_open_of_contDiffOn hf₁_sm) p).mdifferentiableAt (by simp)
  have hf₁_diff : DifferentiableAt ℝ E.f₁4 (p : Vec4) :=
    (E.smooth_f₁4.contDiffAt (futureHorizonDomain4.isOpen.mem_nhds p.2)).differentiableAt (by simp)
  have hexp_diff : DifferentiableAt ℝ (fun w : Vec4 => Real.exp (E.f₁4 w)) (p : Vec4) := hf₁_diff.exp
  rw [E.covDeriv1FormEval4_open_singleCoord D hg ht p hφ_md 2 X Y hY,
    mvfderiv_open_of_differentiableAt p hexp_diff (X p)]
  have hpd_exp : ∀ μ : Fin 4,
      pderiv4 μ (fun w : Vec4 => Real.exp (E.f₁4 w)) (p : Vec4) =
        Real.exp (E.f₁4 (p : Vec4)) * pderiv4 μ E.f₁4 (p : Vec4) :=
    fun μ => pderiv4_exp hf₁_diff μ
  obtain ⟨_, _, _, _, _, hf₁2, hf₁3, _, _⟩ := E.pderiv4_field_entries p.2
  have hdU_p : dU p = deriv u_aff ((p : Vec4) 0) • openCoord1Form4 0 p :=
    mvfderiv_u_comp4 p ((hu_sm.contDiffAt (isOpen_Ioi.mem_nhds p.2.1)).differentiableAt (by simp))
  have hdV_p : dV p = deriv v_opt ((p : Vec4) 1) • openCoord1Form4 1 p :=
    mvfderiv_v_comp4 p
      ((hv_sm.contDiffAt (isOpen_Ioo.mem_nhds ⟨p.2.2.1, p.2.2.2⟩)).differentiableAt (by simp))
  have hup : deriv u_aff ((p : Vec4) 0) ≠ 0 := (hu_pos ((p : Vec4) 0) p.2.1).ne'
  have hvp : deriv v_opt ((p : Vec4) 1) ≠ 0 := (hv_pos ((p : Vec4) 1) ⟨p.2.2.1, p.2.2.2⟩).ne'
  dsimp only [z] at *
  simp only [hdU_p, hdV_p, e₁, hpd_exp, hf₁2, hf₁3,
    christoffelVal, Fin.sum_univ_four,
    Fin.isValue, Matrix.of_apply, vec4_at_0, vec4_at_1, vec4_at_2, vec4_at_3,
    smul_apply, smul_eq_mul]
  field_simp [hup, hvp]
  ring1

lemma covDeriv_e₂_eq (E : ExpDiagDoubleNullData4)
    (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : futureHorizonDomain4 → Type _))
    (hg : E.toDiag.metric.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
    {u_aff v_opt : ℝ → ℝ}
    (hu_sm : ContDiffOn ℝ (⊤ : ℕ∞) u_aff (Set.Ioi (-1)))
    (hv_sm : ContDiffOn ℝ (⊤ : ℕ∞) v_opt (Set.Ioo (-1) 0))
    (hu_pos : ∀ u : ℝ, -1 < u → 0 < deriv u_aff u)
    (hv_pos : ∀ v ∈ Set.Ioo (-1 : ℝ) 0, 0 < deriv v_opt v)
    (X Y : PseudoRiemannianMetric.TangentField I₄ futureHorizonDomain4)
    (p : futureHorizonDomain4)
    (hY : MDifferentiableAt I₄ (𝓘(ℝ, Vec4)).tangent
      (fun q => Bundle.TotalSpace.mk' Vec4 q (Y q)) p) :
    let U_aff : futureHorizonDomain4 → ℝ := fun q => u_aff ((q : Vec4) 0)
    let V_opt : futureHorizonDomain4 → ℝ := fun q => v_opt ((q : Vec4) 1)
    let dU := mvfderiv I₄ U_aff
    let dV := mvfderiv I₄ V_opt
    let e₂ : (q : futureHorizonDomain4) → TangentSpace I₄ q →L[ℝ] ℝ :=
      fun q => Real.exp (E.f₂4 (q : Vec4)) • openCoord1Form4 3 q
    let z := (p : Vec4)
    covDeriv1FormEval4 D e₂ X Y p =
      -((pderiv4 0 E.f₂4 z / deriv u_aff (z 0)) * (e₂ p (X p) * dU p (Y p)) +
        (pderiv4 1 E.f₂4 z / deriv v_opt (z 1)) * (e₂ p (X p) * dV p (Y p))) := by
  intro U_aff V_opt dU dV e₂ z
  have hf₂_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 => Real.exp (E.f₂4 w))
      (futureHorizonDomain4 : Set Vec4) := E.smooth_f₂4.exp
  have hφ_md : MDifferentiableAt I₄ 𝓘(ℝ, ℝ)
      (fun q : futureHorizonDomain4 => Real.exp (E.f₂4 (q : Vec4))) p :=
    ((contMDiff_open_of_contDiffOn hf₂_sm) p).mdifferentiableAt (by simp)
  have hf₂_diff : DifferentiableAt ℝ E.f₂4 (p : Vec4) :=
    (E.smooth_f₂4.contDiffAt (futureHorizonDomain4.isOpen.mem_nhds p.2)).differentiableAt (by simp)
  have hexp_diff : DifferentiableAt ℝ (fun w : Vec4 => Real.exp (E.f₂4 w)) (p : Vec4) := hf₂_diff.exp
  rw [E.covDeriv1FormEval4_open_singleCoord D hg ht p hφ_md 3 X Y hY,
    mvfderiv_open_of_differentiableAt p hexp_diff (X p)]
  have hpd_exp : ∀ μ : Fin 4,
      pderiv4 μ (fun w : Vec4 => Real.exp (E.f₂4 w)) (p : Vec4) =
        Real.exp (E.f₂4 (p : Vec4)) * pderiv4 μ E.f₂4 (p : Vec4) :=
    fun μ => pderiv4_exp hf₂_diff μ
  obtain ⟨_, _, _, _, _, _, _, hf₂2, hf₂3⟩ := E.pderiv4_field_entries p.2
  have hdU_p : dU p = deriv u_aff ((p : Vec4) 0) • openCoord1Form4 0 p :=
    mvfderiv_u_comp4 p ((hu_sm.contDiffAt (isOpen_Ioi.mem_nhds p.2.1)).differentiableAt (by simp))
  have hdV_p : dV p = deriv v_opt ((p : Vec4) 1) • openCoord1Form4 1 p :=
    mvfderiv_v_comp4 p
      ((hv_sm.contDiffAt (isOpen_Ioo.mem_nhds ⟨p.2.2.1, p.2.2.2⟩)).differentiableAt (by simp))
  have hup : deriv u_aff ((p : Vec4) 0) ≠ 0 := (hu_pos ((p : Vec4) 0) p.2.1).ne'
  have hvp : deriv v_opt ((p : Vec4) 1) ≠ 0 := (hv_pos ((p : Vec4) 1) ⟨p.2.2.1, p.2.2.2⟩).ne'
  dsimp only [z] at *
  simp only [hdU_p, hdV_p, e₂, hpd_exp, hf₂2, hf₂3,
    christoffelVal, Fin.sum_univ_four,
    Fin.isValue, Matrix.of_apply, vec4_at_0, vec4_at_1, vec4_at_2, vec4_at_3,
    smul_apply, smul_eq_mul]
  field_simp [hup, hvp]
  ring1

/-- Pure scalar gauge and PDE bound specification on `futureHorizonDomain4` packaging an
`ExpDiagDoubleNullData4` metric into an `IntrinsicDoubleNullTidalStructure4`. -/
structure TidalGaugeSpec4 (E : ExpDiagDoubleNullData4) (q_conn : ℝ) where
  V_max : ℝ
  hV_max_pos : 0 < V_max
  v_opt : ℝ → ℝ
  u_aff : ℝ → ℝ
  hv_opt_smooth : ContDiffOn ℝ (⊤ : ℕ∞) v_opt (Set.Ioo (-1) 0)
  hu_aff_smooth : ContDiffOn ℝ (⊤ : ℕ∞) u_aff (Set.Ioi (-1))
  hv_opt_range : ∀ v ∈ Set.Ioo (-1 : ℝ) 0, v_opt v ∈ Set.Ioo (-V_max) 0
  hv_opt_deriv_pos : ∀ v ∈ Set.Ioo (-1 : ℝ) 0, 0 < deriv v_opt v
  hv_opt_tendsto_zero : Filter.Tendsto v_opt (𝓝[<] (0 : ℝ)) (𝓝 0)
  hu_aff_pos : ∀ u : ℝ, -1 < u → 0 < u_aff u
  hu_aff_deriv_pos : ∀ u : ℝ, -1 < u → 0 < deriv u_aff u
  hu_aff_tendsto_top : Filter.Tendsto u_aff Filter.atTop Filter.atTop
  Φ_lapse : ℝ → ℝ
  hΦ_cont : Continuous Φ_lapse
  hlam_le : ∀ z ∈ (futureHorizonDomain4 : Set Vec4),
    2 * Real.exp (2 * E.η4 z) / (deriv v_opt (z 1) * deriv u_aff (z 0)) ≤ Φ_lapse (u_aff (z 0))
  H_opt : ℝ → ℝ
  C_opt : ℝ
  hH_opt_meas : Measurable H_opt
  hH_opt_nn : ∀ v : ℝ, 0 ≤ H_opt v
  hH_opt_int : Integrable H_opt (volume.restrict (Set.Ioo (-V_max) 0))
  hC_opt_nn : 0 ≤ C_opt
  hray_U_v : ∀ z ∈ (futureHorizonDomain4 : Set Vec4),
    2 * (|pderiv4 1 E.f₁4 z| + |pderiv4 1 E.f₂4 z|) / deriv v_opt (z 1) ≤ H_opt (v_opt (z 1))
  hray_U_u : ∀ z ∈ (futureHorizonDomain4 : Set Vec4),
    |deriv (deriv u_aff) (z 0) - 2 * pderiv4 0 E.η4 z * deriv u_aff (z 0)| /
      (deriv u_aff (z 0)) ^ 2 ≤ C_opt / (u_aff (z 0)) ^ 2
  hray_V_v : ∀ z ∈ (futureHorizonDomain4 : Set Vec4),
    |deriv (deriv v_opt) (z 1) - 2 * pderiv4 1 E.η4 z * deriv v_opt (z 1)| /
      (deriv v_opt (z 1)) ^ 2 ≤ H_opt (v_opt (z 1))
  hray_V_u : ∀ z ∈ (futureHorizonDomain4 : Set Vec4),
    2 * (|pderiv4 0 E.f₁4 z| + |pderiv4 0 E.f₂4 z|) / deriv u_aff (z 0) ≤ C_opt
  H_conn : ℝ → ℝ
  hH_conn_meas : Measurable H_conn
  hH_conn_nn : ∀ v : ℝ, 0 ≤ H_conn v
  hH_conn_lq : MemLp H_conn (ENNReal.ofReal q_conn) (volume.restrict (Set.Ioo (-V_max) 0))
  hconn_band_scalar : ∀ (U₁ U₂ : ℝ), 0 < U₁ → U₁ ≤ U₂ →
    ∃ C_band : ℝ, 0 ≤ C_band ∧
      ∀ z ∈ (futureHorizonDomain4 : Set Vec4), u_aff (z 0) ∈ Set.Icc U₁ U₂ →
        E.connCoeffSum u_aff v_opt z ≤ C_band * (1 + H_conn (v_opt (z 1)))
  hricci11 : ∀ z ∈ (futureHorizonDomain4 : Set Vec4), E.ricciVal z 1 1 = 0
  R_low : ℝ → ℝ
  hR_low_cont : ContinuousOn R_low (Set.Ioo (-V_max) 0)
  hR_low_nn : ∀ v : ℝ, 0 ≤ R_low v
  H_rem : ℝ → ℝ
  hH_rem_meas : Measurable H_rem
  hH_rem_nn : ∀ v : ℝ, 0 ≤ H_rem v
  hH_rem_int : Integrable H_rem (volume.restrict (Set.Ioo (-V_max) 0))
  hR_band_scalar : ∀ (U₁ U₂ : ℝ), 0 < U₁ → U₁ ≤ U₂ →
    ∃ c_low_band C_rem_band : ℝ, 0 < c_low_band ∧ 0 ≤ C_rem_band ∧
      ∀ z ∈ (futureHorizonDomain4 : Set Vec4), u_aff (z 0) ∈ Set.Icc U₁ U₂ →
        let vp := deriv v_opt (z 1)
        c_low_band * R_low (v_opt (z 1)) ≤ E.orthRiemann1313 vp z ∧
        |E.orthRiemann0101 z| + |E.orthRiemann0202 vp z| + |E.orthRiemann0303 vp z| +
        |E.orthRiemann2323 z| + |E.orthRiemann0212 z| + |E.orthRiemann0313 z| ≤
          C_rem_band * H_rem (v_opt (z 1))

lemma future_timelike_frame_cone (E : ExpDiagDoubleNullData4) {q_conn : ℝ} (S : TidalGaugeSpec4 E q_conn)
    (p : futureHorizonDomain4) (v : TangentSpace I₄ p)
    (htime : E.toDiag.metric.form p v v < 0)
    (hfut : E.toDiag.metric.form p (E.toDiag.timeOrient.vec p) v < 0) :
    let U_aff : futureHorizonDomain4 → ℝ := fun q => S.u_aff ((q : Vec4) 0)
    let V_opt : futureHorizonDomain4 → ℝ := fun q => S.v_opt ((q : Vec4) 1)
    let e₁ : (q : futureHorizonDomain4) → TangentSpace I₄ q →L[ℝ] ℝ :=
      fun q => Real.exp (E.f₁4 (q : Vec4)) • openCoord1Form4 2 q
    let e₂ : (q : futureHorizonDomain4) → TangentSpace I₄ q →L[ℝ] ℝ :=
      fun q => Real.exp (E.f₂4 (q : Vec4)) • openCoord1Form4 3 q
    let z := (p : Vec4)
    0 < mvfderiv I₄ U_aff p v ∧
    0 < mvfderiv I₄ V_opt p v ∧
    (e₁ p v) ^ 2 + (e₂ p v) ^ 2 <
      4 * Real.exp (2 * E.η4 z) *
        (mvfderiv I₄ U_aff p v * mvfderiv I₄ V_opt p v) /
        (deriv S.u_aff (z 0) * deriv S.v_opt (z 1)) := by
  intro U_aff V_opt e₁ e₂ z
  have hcone := diagDoubleNull_future_timelike_cone
    (E.toDiag.hA_pos _ p.2.1 _ ⟨p.2.2.1, p.2.2.2⟩)
    (E.toDiag.hF₁_pos _ p.2.1 _ ⟨p.2.2.1, p.2.2.2⟩)
    (E.toDiag.hF₂_pos _ p.2.1 _ ⟨p.2.2.1, p.2.2.2⟩)
    (u := show Vec4 from v) htime hfut
  have hdU_p : mvfderiv I₄ U_aff p = deriv S.u_aff (z 0) • openCoord1Form4 0 p :=
    mvfderiv_u_comp4 p
      ((S.hu_aff_smooth.contDiffAt (isOpen_Ioi.mem_nhds p.2.1)).differentiableAt (by simp))
  have hdV_p : mvfderiv I₄ V_opt p = deriv S.v_opt (z 1) • openCoord1Form4 1 p :=
    mvfderiv_v_comp4 p
      ((S.hv_opt_smooth.contDiffAt (isOpen_Ioo.mem_nhds ⟨p.2.2.1, p.2.2.2⟩)).differentiableAt (by simp))
  have hup : 0 < deriv S.u_aff (z 0) := S.hu_aff_deriv_pos (z 0) p.2.1
  have hvp : 0 < deriv S.v_opt (z 1) := S.hv_opt_deriv_pos (z 1) ⟨p.2.2.1, p.2.2.2⟩
  have hdU_pos : 0 < mvfderiv I₄ U_aff p v := by
    rw [hdU_p]; simp only [smul_apply, smul_eq_mul, openCoord1Form4_apply]
    exact mul_pos hup hcone.1
  have hdV_pos : 0 < mvfderiv I₄ V_opt p v := by
    rw [hdV_p]; simp only [smul_apply, smul_eq_mul, openCoord1Form4_apply]
    exact mul_pos hvp hcone.2.1
  refine ⟨hdU_pos, hdV_pos, ?_⟩
  have htime' : matrixPair4 (E.toDiag.field p) (show Vec4 from v) (show Vec4 from v) < 0 := htime
  unfold DiagDoubleNullData4.field toDiag diagDoubleNullField4 at htime'
  rw [matrixPair4_diagDoubleNullMat4] at htime'
  have hef₁ : Real.exp (2 * E.f₁ (z 0) (z 1)) = (Real.exp (E.f₁4 z)) ^ 2 := by
    change Real.exp (2 * E.f₁4 z) = _; rw [two_mul, Real.exp_add, sq]
  have hef₂ : Real.exp (2 * E.f₂ (z 0) (z 1)) = (Real.exp (E.f₂4 z)) ^ 2 := by
    change Real.exp (2 * E.f₂4 z) = _; rw [two_mul, Real.exp_add, sq]
  have hη_eq : Real.exp (2 * E.η (z 0) (z 1)) = Real.exp (2 * E.η4 z) := rfl
  dsimp only [z] at *
  rw [hef₁, hef₂, hη_eq] at htime'
  have hquot : 4 * Real.exp (2 * E.η4 (p : Vec4)) *
      (mvfderiv I₄ U_aff p v * mvfderiv I₄ V_opt p v) /
      (deriv S.u_aff ((p : Vec4) 0) * deriv S.v_opt ((p : Vec4) 1)) =
      4 * Real.exp (2 * E.η4 (p : Vec4)) * ((show Vec4 from v) 0 * (show Vec4 from v) 1) := by
    rw [hdU_p, hdV_p]
    simp only [smul_apply, smul_eq_mul, openCoord1Form4_apply]
    field_simp [hup.ne', hvp.ne']
  rw [hquot]
  simp only [e₁, e₂, smul_apply, smul_eq_mul, openCoord1Form4_apply]
  linarith

lemma future_complete_of_spec (E : ExpDiagDoubleNullData4) {q_conn : ℝ} (S : TidalGaugeSpec4 E q_conn) :
    let U_aff : futureHorizonDomain4 → ℝ := fun q => S.u_aff ((q : Vec4) 0)
    let V_opt : futureHorizonDomain4 → ℝ := fun q => S.v_opt ((q : Vec4) 1)
    let e₁ : (q : futureHorizonDomain4) → TangentSpace I₄ q →L[ℝ] ℝ :=
      fun q => Real.exp (E.f₁4 (q : Vec4)) • openCoord1Form4 2 q
    let e₂ : (q : futureHorizonDomain4) → TangentSpace I₄ q →L[ℝ] ℝ :=
      fun q => Real.exp (E.f₂4 (q : Vec4)) • openCoord1Form4 3 q
    ∀ (τ₀ C_spd δ : ℝ), 0 < τ₀ → 0 < δ →
      ∀ σ : ℝ → futureHorizonDomain4, ContMDiffOn 𝓘(ℝ, ℝ) I₄ 1 σ (Set.Ioc 0 τ₀) →
        (∀ s ∈ Set.Ioc 0 τ₀, V_opt (σ τ₀) ≤ V_opt (σ s) ∧ V_opt (σ s) ≤ -δ) →
        (∀ s ∈ Set.Ioc 0 τ₀, U_aff (σ τ₀) ≤ U_aff (σ s) ∧ U_aff (σ s) ≤ U_aff (σ τ₀) + C_spd * τ₀) →
        (∀ s ∈ Set.Ioc 0 τ₀,
          |mvfderiv I₄ V_opt (σ s) (curveVelocity4 σ s)| +
          |mvfderiv I₄ U_aff (σ s) (curveVelocity4 σ s)| +
          |e₁ (σ s) (curveVelocity4 σ s)| +
          |e₂ (σ s) (curveVelocity4 σ s)| ≤ C_spd) →
        ∃ x_lim : futureHorizonDomain4, Filter.Tendsto σ (𝓝[>] (0 : ℝ)) (𝓝 x_lim) := by
  intro U_aff V_opt e₁ e₂ τ₀ C_spd δ hτ₀ hδ σ hσ hV_trap hU_trap hspd
  have hu_mono : StrictMonoOn S.u_aff (Set.Ioi (-1)) :=
    strictMonoOn_of_deriv_pos (convex_Ioi (-1)) S.hu_aff_smooth.continuousOn fun u hu => by
      rw [interior_Ioi] at hu; exact S.hu_aff_deriv_pos u hu
  have hv_mono : StrictMonoOn S.v_opt (Set.Ioo (-1) 0) :=
    strictMonoOn_of_deriv_pos (convex_Ioo (-1) 0) S.hv_opt_smooth.continuousOn fun v hv => by
      rw [interior_Ioo] at hv; exact S.hv_opt_deriv_pos v hv
  let u₀ : ℝ := (σ τ₀ : Vec4) 0
  let v₀ : ℝ := (σ τ₀ : Vec4) 1
  have hu₀ : -1 < u₀ := (σ τ₀).2.1
  have hv₀ : v₀ ∈ Set.Ioo (-1 : ℝ) 0 := ⟨(σ τ₀).2.2.1, (σ τ₀).2.2.2⟩
  obtain ⟨M_u, hM_u⟩ :=
    (S.hu_aff_tendsto_top.eventually_gt_atTop (S.u_aff u₀ + C_spd * τ₀)).exists_forall_of_atTop
  let u_hi : ℝ := max u₀ M_u
  have hu_ord : u₀ ≤ u_hi := le_max_left _ _
  have hI_u_sub : Set.Icc u₀ u_hi ⊆ Set.Ioi (-1 : ℝ) := fun u hu => lt_of_lt_of_le hu₀ hu.1
  have hv_ev : ∀ᶠ v in 𝓝[<] (0 : ℝ), -δ < S.v_opt v :=
    S.hv_opt_tendsto_zero.eventually (Ioi_mem_nhds (by linarith))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hv_ev
  obtain ⟨r_v, hr_v_pos, hrv⟩ := hv_ev
  let v_hi : ℝ := max v₀ (-min (1 / 2) (r_v / 2))
  have hv_ord : v₀ ≤ v_hi := le_max_left _ _
  have hv_hi_neg : v_hi < 0 := max_lt hv₀.2 (neg_lt_zero.mpr (lt_min (by norm_num) (half_pos hr_v_pos)))
  have hI_v_sub : Set.Icc v₀ v_hi ⊆ Set.Ioo (-1 : ℝ) 0 := fun v hv =>
    ⟨lt_of_lt_of_le hv₀.1 hv.1, lt_of_le_of_lt hv.2 hv_hi_neg⟩
  have hσ_u_mem : ∀ s ∈ Set.Ioc 0 τ₀, (σ s : Vec4) 0 ∈ Set.Icc u₀ u_hi := by
    intro s hs
    have hU := hU_trap s hs
    have hsu : (σ s : Vec4) 0 ∈ Set.Ioi (-1 : ℝ) := (σ s).2.1
    refine ⟨?_, ?_⟩
    · by_contra hlt
      push Not at hlt
      exact not_lt_of_ge hU.1 (hu_mono hsu hu₀ hlt)
    · by_contra hgt
      push Not at hgt
      have hgeM : M_u ≤ (σ s : Vec4) 0 := le_trans (le_max_right _ _) hgt.le
      exact not_lt_of_ge hU.2 (hM_u _ hgeM)
  have hσ_v_mem : ∀ s ∈ Set.Ioc 0 τ₀, (σ s : Vec4) 1 ∈ Set.Icc v₀ v_hi := by
    intro s hs
    have hV := hV_trap s hs
    have hsv : (σ s : Vec4) 1 ∈ Set.Ioo (-1 : ℝ) 0 := ⟨(σ s).2.2.1, (σ s).2.2.2⟩
    refine ⟨?_, ?_⟩
    · by_contra hlt
      push Not at hlt
      exact not_lt_of_ge hV.1 (hv_mono hsv hv₀ hlt)
    · by_contra hgt
      push Not at hgt
      have hgt_r : -min (1 / 2) (r_v / 2) < (σ s : Vec4) 1 :=
        lt_of_le_of_lt (le_max_right _ _) hgt
      have hdist : dist ((σ s : Vec4) 1) 0 < r_v := by
        rw [Real.dist_eq, sub_zero, abs_of_neg hsv.2]
        have hmin_le : min (1 / 2) (r_v / 2) ≤ r_v / 2 := min_le_right _ _
        linarith
      exact not_lt_of_ge hV.2 (hrv hdist hsv.2)
  have hdu_sm : ContDiffOn ℝ (⊤ : ℕ∞) (deriv S.u_aff) (Set.Ioi (-1)) :=
    S.hu_aff_smooth.deriv_of_isOpen isOpen_Ioi (by simp)
  have hdv_sm : ContDiffOn ℝ (⊤ : ℕ∞) (deriv S.v_opt) (Set.Ioo (-1) 0) :=
    S.hv_opt_smooth.deriv_of_isOpen isOpen_Ioo (by simp)
  have hdu_cont : ContinuousOn (deriv S.u_aff) (Set.Icc u₀ u_hi) :=
    hdu_sm.continuousOn.mono hI_u_sub
  have hdv_cont : ContinuousOn (deriv S.v_opt) (Set.Icc v₀ v_hi) :=
    hdv_sm.continuousOn.mono hI_v_sub
  obtain ⟨u_m, hu_m_mem, hu_m_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨u₀, le_rfl, hu_ord⟩ hdu_cont
  obtain ⟨v_m, hv_m_mem, hv_m_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨v₀, le_rfl, hv_ord⟩ hdv_cont
  let m_u : ℝ := deriv S.u_aff u_m
  let m_v : ℝ := deriv S.v_opt v_m
  have hm_u_pos : 0 < m_u := S.hu_aff_deriv_pos u_m (hI_u_sub hu_m_mem)
  have hm_v_pos : 0 < m_v := S.hv_opt_deriv_pos v_m (hI_v_sub hv_m_mem)
  let K_uv : Set (ℝ × ℝ) := Set.Icc u₀ u_hi ×ˢ Set.Icc v₀ v_hi
  have hK_comp : IsCompact K_uv := isCompact_Icc.prod isCompact_Icc
  have hK_ne : K_uv.Nonempty := ⟨(u₀, v₀), ⟨le_rfl, hu_ord⟩, ⟨le_rfl, hv_ord⟩⟩
  have hK_sub : K_uv ⊆ Set.Ioi (-1) ×ˢ Set.Ioo (-1) 0 := Set.prod_mono hI_u_sub hI_v_sub
  obtain ⟨q₁_m, hq₁_mem, hq₁_min⟩ := hK_comp.exists_isMinOn hK_ne
    ((Real.continuous_exp.comp_continuousOn E.hf₁_smooth.continuousOn).mono hK_sub)
  obtain ⟨q₂_m, hq₂_mem, hq₂_min⟩ := hK_comp.exists_isMinOn hK_ne
    ((Real.continuous_exp.comp_continuousOn E.hf₂_smooth.continuousOn).mono hK_sub)
  let m₁ : ℝ := Real.exp (E.f₁ q₁_m.1 q₁_m.2)
  let m₂ : ℝ := Real.exp (E.f₂ q₂_m.1 q₂_m.2)
  have hm₁_pos : 0 < m₁ := Real.exp_pos _
  have hm₂_pos : 0 < m₂ := Real.exp_pos _
  have hC_nn : 0 ≤ C_spd := by
    have h0 := hspd τ₀ ⟨hτ₀, le_rfl⟩
    linarith [abs_nonneg (mvfderiv I₄ V_opt (σ τ₀) (curveVelocity4 σ τ₀)),
              abs_nonneg (mvfderiv I₄ U_aff (σ τ₀) (curveVelocity4 σ τ₀)),
              abs_nonneg (e₁ (σ τ₀) (curveVelocity4 σ τ₀)),
              abs_nonneg (e₂ (σ τ₀) (curveVelocity4 σ τ₀))]
  let L_c : ℝ := C_spd * (1 / m_u + 1 / m_v + 1 / m₁ + 1 / m₂)
  have hL_nn : 0 ≤ L_c := by dsimp [L_c]; positivity
  have hvel_le : ∀ s ∈ Set.Ioo 0 τ₀, ∀ μ : Fin 4,
      |(show Vec4 from curveVelocity4 σ s) μ| ≤ L_c := by
    intro s hs μ
    have hs_oc : s ∈ Set.Ioc 0 τ₀ := ⟨hs.1, hs.2.le⟩
    have hsp := hspd s hs_oc
    have hu_in := hσ_u_mem s hs_oc
    have hv_in := hσ_v_mem s hs_oc
    have hdU_s : mvfderiv I₄ U_aff (σ s) = deriv S.u_aff ((σ s : Vec4) 0) • openCoord1Form4 0 (σ s) :=
      mvfderiv_u_comp4 (σ s)
        ((S.hu_aff_smooth.contDiffAt (isOpen_Ioi.mem_nhds (σ s).2.1)).differentiableAt (by simp))
    have hdV_s : mvfderiv I₄ V_opt (σ s) = deriv S.v_opt ((σ s : Vec4) 1) • openCoord1Form4 1 (σ s) :=
      mvfderiv_v_comp4 (σ s)
        ((S.hv_opt_smooth.contDiffAt (isOpen_Ioo.mem_nhds ⟨(σ s).2.2.1, (σ s).2.2.2⟩)).differentiableAt
          (by simp))
    fin_cases μ
    · have hle : m_u ≤ deriv S.u_aff ((σ s : Vec4) 0) := hu_m_min hu_in
      have ha : m_u * |(show Vec4 from curveVelocity4 σ s) 0| ≤ C_spd := by
        have h1 : |mvfderiv I₄ U_aff (σ s) (curveVelocity4 σ s)| ≤ C_spd := by
          linarith [abs_nonneg (mvfderiv I₄ V_opt (σ s) (curveVelocity4 σ s)),
                    abs_nonneg (e₁ (σ s) (curveVelocity4 σ s)),
                    abs_nonneg (e₂ (σ s) (curveVelocity4 σ s))]
        rw [hdU_s] at h1
        simp only [smul_apply, smul_eq_mul, openCoord1Form4_apply, abs_mul,
          abs_of_pos (lt_of_lt_of_le hm_u_pos hle)] at h1
        nlinarith [abs_nonneg ((show Vec4 from curveVelocity4 σ s) 0)]
      have hdiv : |(show Vec4 from curveVelocity4 σ s) 0| ≤ C_spd * (1 / m_u) := by
        rw [mul_one_div, le_div_iff₀ hm_u_pos]; linarith
      have hpos_rest : 0 ≤ C_spd * (1 / m_v + 1 / m₁ + 1 / m₂) := by positivity
      dsimp [L_c]; linarith
    · have hle : m_v ≤ deriv S.v_opt ((σ s : Vec4) 1) := hv_m_min hv_in
      have ha : m_v * |(show Vec4 from curveVelocity4 σ s) 1| ≤ C_spd := by
        have h1 : |mvfderiv I₄ V_opt (σ s) (curveVelocity4 σ s)| ≤ C_spd := by
          linarith [abs_nonneg (mvfderiv I₄ U_aff (σ s) (curveVelocity4 σ s)),
                    abs_nonneg (e₁ (σ s) (curveVelocity4 σ s)),
                    abs_nonneg (e₂ (σ s) (curveVelocity4 σ s))]
        rw [hdV_s] at h1
        simp only [smul_apply, smul_eq_mul, openCoord1Form4_apply, abs_mul,
          abs_of_pos (lt_of_lt_of_le hm_v_pos hle)] at h1
        nlinarith [abs_nonneg ((show Vec4 from curveVelocity4 σ s) 1)]
      have hdiv : |(show Vec4 from curveVelocity4 σ s) 1| ≤ C_spd * (1 / m_v) := by
        rw [mul_one_div, le_div_iff₀ hm_v_pos]; linarith
      have hpos_rest : 0 ≤ C_spd * (1 / m_u + 1 / m₁ + 1 / m₂) := by positivity
      dsimp [L_c]; linarith
    · have hle : m₁ ≤ Real.exp (E.f₁4 (σ s : Vec4)) :=
        @hq₁_min ((σ s : Vec4) 0, (σ s : Vec4) 1) ⟨hu_in, hv_in⟩
      have ha : m₁ * |(show Vec4 from curveVelocity4 σ s) 2| ≤ C_spd := by
        have h1 : |e₁ (σ s) (curveVelocity4 σ s)| ≤ C_spd := by
          linarith [abs_nonneg (mvfderiv I₄ V_opt (σ s) (curveVelocity4 σ s)),
                    abs_nonneg (mvfderiv I₄ U_aff (σ s) (curveVelocity4 σ s)),
                    abs_nonneg (e₂ (σ s) (curveVelocity4 σ s))]
        simp only [e₁, smul_apply, smul_eq_mul, openCoord1Form4_apply, abs_mul,
          abs_of_pos (Real.exp_pos _)] at h1
        nlinarith [abs_nonneg ((show Vec4 from curveVelocity4 σ s) 2)]
      have hdiv : |(show Vec4 from curveVelocity4 σ s) 2| ≤ C_spd * (1 / m₁) := by
        rw [mul_one_div, le_div_iff₀ hm₁_pos]; linarith
      have hpos_rest : 0 ≤ C_spd * (1 / m_u + 1 / m_v + 1 / m₂) := by positivity
      dsimp [L_c]; linarith
    · have hle : m₂ ≤ Real.exp (E.f₂4 (σ s : Vec4)) :=
        @hq₂_min ((σ s : Vec4) 0, (σ s : Vec4) 1) ⟨hu_in, hv_in⟩
      have ha : m₂ * |(show Vec4 from curveVelocity4 σ s) 3| ≤ C_spd := by
        have h1 : |e₂ (σ s) (curveVelocity4 σ s)| ≤ C_spd := by
          linarith [abs_nonneg (mvfderiv I₄ V_opt (σ s) (curveVelocity4 σ s)),
                    abs_nonneg (mvfderiv I₄ U_aff (σ s) (curveVelocity4 σ s)),
                    abs_nonneg (e₁ (σ s) (curveVelocity4 σ s))]
        simp only [e₂, smul_apply, smul_eq_mul, openCoord1Form4_apply, abs_mul,
          abs_of_pos (Real.exp_pos _)] at h1
        nlinarith [abs_nonneg ((show Vec4 from curveVelocity4 σ s) 3)]
      have hdiv : |(show Vec4 from curveVelocity4 σ s) 3| ≤ C_spd * (1 / m₂) := by
        rw [mul_one_div, le_div_iff₀ hm₂_pos]; linarith
      have hpos_rest : 0 ≤ C_spd * (1 / m_u + 1 / m_v + 1 / m₁) := by positivity
      dsimp [L_c]; linarith
  have hcoord_lip : ∀ {a b : ℝ}, a ∈ Set.Ioc 0 τ₀ → b ∈ Set.Ioc 0 τ₀ → a < b →
      ∀ μ : Fin 4, |(σ b : Vec4) μ - (σ a : Vec4) μ| ≤ L_c * (b - a) := by
    intro a b ha hb hab μ
    have hcont : ContinuousOn (fun r : ℝ => (σ r : Vec4) μ) (Set.Icc a b) := by
      have hc1 : ContinuousOn (fun r : ℝ => (σ r : Vec4)) (Set.Ioc 0 τ₀) :=
        continuous_subtype_val.comp_continuousOn hσ.continuousOn
      exact ((coordCLM4 μ).continuous.comp_continuousOn hc1).mono fun r hr =>
        ⟨lt_of_lt_of_le ha.1 hr.1, le_trans hr.2 hb.2⟩
    have hder : ∀ r ∈ Set.Ioo a b,
        HasDerivAt (fun t : ℝ => (σ t : Vec4) μ) ((show Vec4 from curveVelocity4 σ r) μ) r := by
      intro r hr
      have hr_oo : r ∈ Set.Ioo 0 τ₀ := ⟨lt_trans ha.1 hr.1, lt_of_lt_of_le hr.2 hb.2⟩
      have hnhd : Set.Ioc 0 τ₀ ∈ 𝓝 r :=
        Filter.mem_of_superset (isOpen_Ioo.mem_nhds hr_oo) Set.Ioo_subset_Ioc_self
      exact curveVelocity4_open_hasDerivAt_of_contMDiffAt (hσ.contMDiffAt hnhd) μ
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope
      (fun r : ℝ => (σ r : Vec4) μ) (fun r : ℝ => (show Vec4 from curveVelocity4 σ r) μ)
      hab hcont hder
    have hc_oo : c ∈ Set.Ioo 0 τ₀ := ⟨lt_trans ha.1 hc_mem.1, lt_of_lt_of_le hc_mem.2 hb.2⟩
    have hba_pos : 0 < b - a := sub_pos.mpr hab
    have heq : (σ b : Vec4) μ - (σ a : Vec4) μ =
        (show Vec4 from curveVelocity4 σ c) μ * (b - a) :=
      (eq_div_iff hba_pos.ne').mp hc_eq |>.symm
    rw [heq, abs_mul, abs_of_pos hba_pos]
    exact mul_le_mul_of_nonneg_right (hvel_le c hc_oo μ) hba_pos.le
  have hdist_lip : ∀ s₁ ∈ Set.Ioc 0 τ₀, ∀ s₂ ∈ Set.Ioc 0 τ₀,
      dist (σ s₁ : Vec4) (σ s₂ : Vec4) ≤ 2 * L_c * |s₁ - s₂| := by
    intro s₁ hs₁ s₂ hs₂
    have hcoord_sym : ∀ μ : Fin 4, |(σ s₁ : Vec4) μ - (σ s₂ : Vec4) μ| ≤ L_c * |s₁ - s₂| := by
      intro μ
      rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
      · rw [abs_sub_comm ((σ s₁ : Vec4) μ), abs_sub_comm s₁ s₂, abs_of_pos (sub_pos.mpr hlt)]
        exact hcoord_lip hs₁ hs₂ hlt μ
      · simp
      · rw [abs_of_pos (sub_pos.mpr hgt)]
        exact hcoord_lip hs₂ hs₁ hgt μ
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    have hsq : ∑ μ : Fin 4, ‖(σ s₁ : Vec4) μ - (σ s₂ : Vec4) μ‖ ^ 2 ≤
        (2 * L_c * |s₁ - s₂|) ^ 2 := by
      calc ∑ μ : Fin 4, ‖(σ s₁ : Vec4) μ - (σ s₂ : Vec4) μ‖ ^ 2
          ≤ ∑ _μ : Fin 4, (L_c * |s₁ - s₂|) ^ 2 := Finset.sum_le_sum fun μ _ => by
            rw [Real.norm_eq_abs]
            have h0 := abs_nonneg ((σ s₁ : Vec4) μ - (σ s₂ : Vec4) μ)
            have h1 := hcoord_sym μ
            nlinarith
        _ = 4 * (L_c * |s₁ - s₂|) ^ 2 := by simp
        _ = (2 * L_c * |s₁ - s₂|) ^ 2 := by ring1
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  have hcauchy : Cauchy (Filter.map (fun s : ℝ => (σ s : Vec4)) (𝓝[>] (0 : ℝ))) := by
    rw [Metric.cauchy_iff]
    refine ⟨Filter.map_neBot, fun ε hε => ?_⟩
    let r_δ : ℝ := min τ₀ (ε / (4 * L_c + 1))
    have hr_pos : 0 < r_δ := lt_min hτ₀ (by positivity)
    refine ⟨(fun s : ℝ => (σ s : Vec4)) '' Set.Ioo 0 r_δ, ?_, ?_⟩
    · exact Filter.image_mem_map (Ioo_mem_nhdsGT hr_pos)
    · rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩
      have hs₁_oc : s₁ ∈ Set.Ioc 0 τ₀ := ⟨hs₁.1, hs₁.2.le.trans (min_le_left _ _)⟩
      have hs₂_oc : s₂ ∈ Set.Ioc 0 τ₀ := ⟨hs₂.1, hs₂.2.le.trans (min_le_left _ _)⟩
      have hs_diff : |s₁ - s₂| < r_δ := by
        rw [abs_lt]; constructor <;> linarith [hs₁.1, hs₁.2, hs₂.1, hs₂.2]
      have hr_le : r_δ ≤ ε / (4 * L_c + 1) := min_le_right _ _
      calc dist (σ s₁ : Vec4) (σ s₂ : Vec4)
          ≤ 2 * L_c * |s₁ - s₂| := hdist_lip s₁ hs₁_oc s₂ hs₂_oc
        _ ≤ 2 * L_c * (ε / (4 * L_c + 1)) := by nlinarith [hs_diff.le, hr_le, hL_nn]
        _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith [hε, hL_nn]
  obtain ⟨z_lim, hz_tend⟩ := CompleteSpace.complete hcauchy
  have hIoc_nhd : Set.Ioc 0 τ₀ ∈ 𝓝[>] (0 : ℝ) :=
    Filter.mem_of_superset (Ioo_mem_nhdsGT hτ₀) Set.Ioo_subset_Ioc_self
  have hz0_mem : z_lim 0 ∈ Set.Icc u₀ u_hi := by
    have h0_tend : Filter.Tendsto (fun s : ℝ => (σ s : Vec4) 0) (𝓝[>] (0 : ℝ)) (𝓝 (z_lim 0)) :=
      ((coordCLM4 0).continuous.tendsto z_lim).comp hz_tend
    exact isClosed_Icc.mem_of_tendsto h0_tend
      (Filter.eventually_of_mem hIoc_nhd fun s hs => hσ_u_mem s hs)
  have hz1_mem : z_lim 1 ∈ Set.Icc v₀ v_hi := by
    have h1_tend : Filter.Tendsto (fun s : ℝ => (σ s : Vec4) 1) (𝓝[>] (0 : ℝ)) (𝓝 (z_lim 1)) :=
      ((coordCLM4 1).continuous.tendsto z_lim).comp hz_tend
    exact isClosed_Icc.mem_of_tendsto h1_tend
      (Filter.eventually_of_mem hIoc_nhd fun s hs => hσ_v_mem s hs)
  have hz_dom : z_lim ∈ (futureHorizonDomain4 : Set Vec4) :=
    ⟨hI_u_sub hz0_mem, (hI_v_sub hz1_mem).1, (hI_v_sub hz1_mem).2⟩
  exact ⟨⟨z_lim, hz_dom⟩, tendsto_subtype_rng.mpr hz_tend⟩

private lemma abs_sub_le_add_abs (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa only [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)

private lemma ray_ode_step_bound
    {numA ap bp eη f₁' f₂' dA dB e₁X e₂X B₁ B₂ : ℝ}
    (hap : 0 < ap) (hbp : 0 < bp) (heη : 0 < eη)
    (hdA : 0 < dA) (hdB : 0 < dB)
    (he_sq : e₁X ^ 2 + e₂X ^ 2 ≤ 4 * eη * (dA * dB) / (ap * bp))
    (hc₁ : |numA| / ap ^ 2 ≤ B₁)
    (hf : 2 * (|f₁'| + |f₂'|) / bp ≤ B₂) :
    |(numA / ap ^ 2) * (dA * dA) -
      ((1 / 2 : ℝ) * ap / eη) * (f₁' * (e₁X * e₁X) + f₂' * (e₂X * e₂X))| ≤
      dA * (B₂ * dB + B₁ * dA) := by
  have h1 : |(numA / ap ^ 2) * (dA * dA)| ≤ dA * (B₁ * dA) := by
    rw [abs_mul, abs_div, abs_sq, abs_mul, abs_of_pos hdA]
    nlinarith [hc₁, hdA]
  have hc_pos : 0 < (1 / 2 : ℝ) * ap / eη := by positivity
  have hinner : |f₁' * (e₁X * e₁X) + f₂' * (e₂X * e₂X)| ≤
      (|f₁'| + |f₂'|) * (e₁X ^ 2 + e₂X ^ 2) := by
    calc |f₁' * (e₁X * e₁X) + f₂' * (e₂X * e₂X)|
        ≤ |f₁' * (e₁X * e₁X)| + |f₂' * (e₂X * e₂X)| := abs_add_le _ _
      _ = |f₁'| * e₁X ^ 2 + |f₂'| * e₂X ^ 2 := by
          rw [← sq e₁X, ← sq e₂X, abs_mul, abs_mul,
            abs_of_nonneg (sq_nonneg e₁X), abs_of_nonneg (sq_nonneg e₂X)]
      _ ≤ (|f₁'| + |f₂'|) * (e₁X ^ 2 + e₂X ^ 2) := by
          nlinarith [abs_nonneg f₁', abs_nonneg f₂', sq_nonneg e₁X, sq_nonneg e₂X]
  have h2 : |((1 / 2 : ℝ) * ap / eη) * (f₁' * (e₁X * e₁X) + f₂' * (e₂X * e₂X))| ≤
      dA * (B₂ * dB) := by
    rw [abs_mul, abs_of_pos hc_pos]
    have hid : ((1 / 2 : ℝ) * ap / eη) *
        ((|f₁'| + |f₂'|) * (4 * eη * (dA * dB) / (ap * bp))) =
        dA * ((2 * (|f₁'| + |f₂'|) / bp) * dB) := by
      field_simp [hap.ne', hbp.ne', heη.ne']
      ring1
    have hf_nn : 0 ≤ |f₁'| + |f₂'| := by positivity
    have hstep : ((1 / 2 : ℝ) * ap / eη) * |f₁' * (e₁X * e₁X) + f₂' * (e₂X * e₂X)| ≤
        dA * ((2 * (|f₁'| + |f₂'|) / bp) * dB) := by
      rw [← hid]
      exact mul_le_mul_of_nonneg_left
        (le_trans hinner (mul_le_mul_of_nonneg_left he_sq hf_nn)) hc_pos.le
    exact le_trans hstep
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf hdB.le) hdA.le)
  calc |(numA / ap ^ 2) * (dA * dA) -
        ((1 / 2 : ℝ) * ap / eη) * (f₁' * (e₁X * e₁X) + f₂' * (e₂X * e₂X))|
      ≤ |(numA / ap ^ 2) * (dA * dA)| +
        |((1 / 2 : ℝ) * ap / eη) * (f₁' * (e₁X * e₁X) + f₂' * (e₂X * e₂X))| :=
        abs_sub_le_add_abs _ _
    _ ≤ dA * (B₁ * dA) + dA * (B₂ * dB) := add_le_add h1 h2
    _ = dA * (B₂ * dB + B₁ * dA) := by ring1

private lemma conn_frame_step_bound
    {numV numU up vp eη f₁₀ f₁₁ f₂₀ f₂₁ dVX dVY dUX dUY e₁X e₁Y e₂X e₂Y B : ℝ}
    (hup : 0 < up) (hvp : 0 < vp) (heη : 0 < eη)
    (hB : |numV| / vp ^ 2 +
          ((1 / 2 : ℝ) * vp / eη) * (|f₁₀| + |f₂₀|) +
          |numU| / up ^ 2 +
          ((1 / 2 : ℝ) * up / eη) * (|f₁₁| + |f₂₁|) +
          (|f₁₀| + |f₂₀|) / up +
          (|f₁₁| + |f₂₁|) / vp ≤ B) :
    let NX := |dVX| + |dUX| + |e₁X| + |e₂X|
    let NY := |dVY| + |dUY| + |e₁Y| + |e₂Y|
    |(numV / vp ^ 2) * (dVX * dVY) -
      ((1 / 2 : ℝ) * vp / eη) * (f₁₀ * (e₁X * e₁Y) + f₂₀ * (e₂X * e₂Y))| +
    |(numU / up ^ 2) * (dUX * dUY) -
      ((1 / 2 : ℝ) * up / eη) * (f₁₁ * (e₁X * e₁Y) + f₂₁ * (e₂X * e₂Y))| +
    |-((f₁₀ / up) * (e₁X * dUY) + (f₁₁ / vp) * (e₁X * dVY))| +
    |-((f₂₀ / up) * (e₂X * dUY) + (f₂₁ / vp) * (e₂X * dVY))| ≤
      B * NX * NY := by
  intro NX NY
  have hNX_nn : 0 ≤ NX := by dsimp [NX]; positivity
  have hVX : |dVX| ≤ NX := by
    dsimp [NX]; linarith [abs_nonneg dUX, abs_nonneg e₁X, abs_nonneg e₂X]
  have hUX : |dUX| ≤ NX := by
    dsimp [NX]; linarith [abs_nonneg dVX, abs_nonneg e₁X, abs_nonneg e₂X]
  have h1X : |e₁X| ≤ NX := by
    dsimp [NX]; linarith [abs_nonneg dVX, abs_nonneg dUX, abs_nonneg e₂X]
  have h2X : |e₂X| ≤ NX := by
    dsimp [NX]; linarith [abs_nonneg dVX, abs_nonneg dUX, abs_nonneg e₁X]
  have hVY : |dVY| ≤ NY := by
    dsimp [NY]; linarith [abs_nonneg dUY, abs_nonneg e₁Y, abs_nonneg e₂Y]
  have hUY : |dUY| ≤ NY := by
    dsimp [NY]; linarith [abs_nonneg dVY, abs_nonneg e₁Y, abs_nonneg e₂Y]
  have h1Y : |e₁Y| ≤ NY := by
    dsimp [NY]; linarith [abs_nonneg dVY, abs_nonneg dUY, abs_nonneg e₂Y]
  have h2Y : |e₂Y| ≤ NY := by
    dsimp [NY]; linarith [abs_nonneg dVY, abs_nonneg dUY, abs_nonneg e₁Y]
  have hp_VV : |dVX| * |dVY| ≤ NX * NY := mul_le_mul hVX hVY (abs_nonneg _) hNX_nn
  have hp_UU : |dUX| * |dUY| ≤ NX * NY := mul_le_mul hUX hUY (abs_nonneg _) hNX_nn
  have hp_11 : |e₁X| * |e₁Y| ≤ NX * NY := mul_le_mul h1X h1Y (abs_nonneg _) hNX_nn
  have hp_22 : |e₂X| * |e₂Y| ≤ NX * NY := mul_le_mul h2X h2Y (abs_nonneg _) hNX_nn
  have hp_1U : |e₁X| * |dUY| ≤ NX * NY := mul_le_mul h1X hUY (abs_nonneg _) hNX_nn
  have hp_1V : |e₁X| * |dVY| ≤ NX * NY := mul_le_mul h1X hVY (abs_nonneg _) hNX_nn
  have hp_2U : |e₂X| * |dUY| ≤ NX * NY := mul_le_mul h2X hUY (abs_nonneg _) hNX_nn
  have hp_2V : |e₂X| * |dVY| ≤ NX * NY := mul_le_mul h2X hVY (abs_nonneg _) hNX_nn
  have hNY_nn : 0 ≤ NY := by dsimp [NY]; positivity
  have h1 : |(numV / vp ^ 2) * (dVX * dVY) -
      ((1 / 2 : ℝ) * vp / eη) * (f₁₀ * (e₁X * e₁Y) + f₂₀ * (e₂X * e₂Y))| ≤
      (|numV| / vp ^ 2 + ((1 / 2 : ℝ) * vp / eη) * (|f₁₀| + |f₂₀|)) * (NX * NY) := by
    have hs := abs_sub_le_add_abs
      ((numV / vp ^ 2) * (dVX * dVY))
      (((1 / 2 : ℝ) * vp / eη) * (f₁₀ * (e₁X * e₁Y) + f₂₀ * (e₂X * e₂Y)))
    have ha1 : |(numV / vp ^ 2) * (dVX * dVY)| ≤ (|numV| / vp ^ 2) * (NX * NY) := by
      rw [abs_mul, abs_div, abs_sq, abs_mul]
      exact mul_le_mul_of_nonneg_left hp_VV (by positivity)
    have hc : 0 < (1 / 2 : ℝ) * vp / eη := by positivity
    have ha2 : |((1 / 2 : ℝ) * vp / eη) * (f₁₀ * (e₁X * e₁Y) + f₂₀ * (e₂X * e₂Y))| ≤
        ((1 / 2 : ℝ) * vp / eη) * ((|f₁₀| + |f₂₀|) * (NX * NY)) := by
      rw [abs_mul, abs_of_pos hc]
      refine mul_le_mul_of_nonneg_left ?_ hc.le
      have hadd : |f₁₀ * (e₁X * e₁Y) + f₂₀ * (e₂X * e₂Y)| ≤
          |f₁₀| * (|e₁X| * |e₁Y|) + |f₂₀| * (|e₂X| * |e₂Y|) := by
        simpa only [abs_mul] using abs_add_le (f₁₀ * (e₁X * e₁Y)) (f₂₀ * (e₂X * e₂Y))
      have hb1 := mul_le_mul_of_nonneg_left hp_11 (abs_nonneg f₁₀)
      have hb2 := mul_le_mul_of_nonneg_left hp_22 (abs_nonneg f₂₀)
      linarith
    linarith
  have h2 : |(numU / up ^ 2) * (dUX * dUY) -
      ((1 / 2 : ℝ) * up / eη) * (f₁₁ * (e₁X * e₁Y) + f₂₁ * (e₂X * e₂Y))| ≤
      (|numU| / up ^ 2 + ((1 / 2 : ℝ) * up / eη) * (|f₁₁| + |f₂₁|)) * (NX * NY) := by
    have hs := abs_sub_le_add_abs
      ((numU / up ^ 2) * (dUX * dUY))
      (((1 / 2 : ℝ) * up / eη) * (f₁₁ * (e₁X * e₁Y) + f₂₁ * (e₂X * e₂Y)))
    have ha1 : |(numU / up ^ 2) * (dUX * dUY)| ≤ (|numU| / up ^ 2) * (NX * NY) := by
      rw [abs_mul, abs_div, abs_sq, abs_mul]
      exact mul_le_mul_of_nonneg_left hp_UU (by positivity)
    have hc : 0 < (1 / 2 : ℝ) * up / eη := by positivity
    have ha2 : |((1 / 2 : ℝ) * up / eη) * (f₁₁ * (e₁X * e₁Y) + f₂₁ * (e₂X * e₂Y))| ≤
        ((1 / 2 : ℝ) * up / eη) * ((|f₁₁| + |f₂₁|) * (NX * NY)) := by
      rw [abs_mul, abs_of_pos hc]
      refine mul_le_mul_of_nonneg_left ?_ hc.le
      have hadd : |f₁₁ * (e₁X * e₁Y) + f₂₁ * (e₂X * e₂Y)| ≤
          |f₁₁| * (|e₁X| * |e₁Y|) + |f₂₁| * (|e₂X| * |e₂Y|) := by
        simpa only [abs_mul] using abs_add_le (f₁₁ * (e₁X * e₁Y)) (f₂₁ * (e₂X * e₂Y))
      have hb1 := mul_le_mul_of_nonneg_left hp_11 (abs_nonneg f₁₁)
      have hb2 := mul_le_mul_of_nonneg_left hp_22 (abs_nonneg f₂₁)
      linarith
    linarith
  have h3 : |-((f₁₀ / up) * (e₁X * dUY) + (f₁₁ / vp) * (e₁X * dVY))| ≤
      (|f₁₀| / up + |f₁₁| / vp) * (NX * NY) := by
    rw [abs_neg]
    have hadd := abs_add_le ((f₁₀ / up) * (e₁X * dUY)) ((f₁₁ / vp) * (e₁X * dVY))
    rw [abs_mul, abs_div, abs_of_pos hup, abs_mul,
        abs_mul, abs_div, abs_of_pos hvp, abs_mul] at hadd
    have hb1 := mul_le_mul_of_nonneg_left hp_1U (by positivity : 0 ≤ |f₁₀| / up)
    have hb2 := mul_le_mul_of_nonneg_left hp_1V (by positivity : 0 ≤ |f₁₁| / vp)
    linarith
  have h4 : |-((f₂₀ / up) * (e₂X * dUY) + (f₂₁ / vp) * (e₂X * dVY))| ≤
      (|f₂₀| / up + |f₂₁| / vp) * (NX * NY) := by
    rw [abs_neg]
    have hadd := abs_add_le ((f₂₀ / up) * (e₂X * dUY)) ((f₂₁ / vp) * (e₂X * dVY))
    rw [abs_mul, abs_div, abs_of_pos hup, abs_mul,
        abs_mul, abs_div, abs_of_pos hvp, abs_mul] at hadd
    have hb1 := mul_le_mul_of_nonneg_left hp_2U (by positivity : 0 ≤ |f₂₀| / up)
    have hb2 := mul_le_mul_of_nonneg_left hp_2V (by positivity : 0 ≤ |f₂₁| / vp)
    linarith
  have htot := mul_le_mul_of_nonneg_right hB (mul_nonneg hNX_nn hNY_nn)
  calc _ ≤ ((|numV| / vp ^ 2 + ((1 / 2 : ℝ) * vp / eη) * (|f₁₀| + |f₂₀|)) +
            (|numU| / up ^ 2 + ((1 / 2 : ℝ) * up / eη) * (|f₁₁| + |f₂₁|)) +
            (|f₁₀| / up + |f₁₁| / vp) + (|f₂₀| / up + |f₂₁| / vp)) * (NX * NY) := by linarith
    _ = (|numV| / vp ^ 2 + ((1 / 2 : ℝ) * vp / eη) * (|f₁₀| + |f₂₀|) +
         |numU| / up ^ 2 + ((1 / 2 : ℝ) * up / eη) * (|f₁₁| + |f₂₁|) +
         (|f₁₀| + |f₂₀|) / up + (|f₁₁| + |f₂₁|) / vp) * (NX * NY) := by ring1
    _ ≤ B * (NX * NY) := htot
    _ = B * NX * NY := by ring1

/-- Package an `ExpDiagDoubleNullData4` together with a scalar `TidalGaugeSpec4` into a full
manifold-intrinsic `IntrinsicDoubleNullTidalStructure4 E.toDiag.metric E.toDiag.timeOrient`. -/
def mkTidalStructure (E : ExpDiagDoubleNullData4) {q_conn : ℝ} (S : TidalGaugeSpec4 E q_conn) :
    IntrinsicDoubleNullTidalStructure4 E.toDiag.metric E.toDiag.timeOrient q_conn where
  V_max := S.V_max
  hV_max_pos := S.hV_max_pos
  V_opt p := S.v_opt ((p : Vec4) 1)
  U_aff p := S.u_aff ((p : Vec4) 0)
  hV_smooth := contMDiff_v_comp4 S.hv_opt_smooth
  hU_smooth := contMDiff_u_comp4 S.hu_aff_smooth
  hV_range p := S.hv_opt_range ((p : Vec4) 1) ⟨p.2.2.1, p.2.2.2⟩
  hU_pos p := S.hu_aff_pos ((p : Vec4) 0) p.2.1
  w₀ p := (-(2 * Real.exp (2 * E.η4 (p : Vec4)) / deriv S.v_opt ((p : Vec4) 1))) • openCoord1Form4 0 p
  e₁ p := Real.exp (E.f₁4 (p : Vec4)) • openCoord1Form4 2 p
  e₂ p := Real.exp (E.f₂4 (p : Vec4)) • openCoord1Form4 3 p
  hw₀_smooth := by
    apply isSmooth1Form4_open_singleCoord
    apply contMDiff_open_of_contDiffOn (F := fun z : Vec4 =>
      -(2 * Real.exp (2 * E.η4 z) / deriv S.v_opt (z 1)))
    have hnum : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => 2 * Real.exp (2 * E.η4 z))
        (futureHorizonDomain4 : Set Vec4) :=
      contDiffOn_const.mul (contDiffOn_const.mul E.smooth_η4).exp
    have hdv : ContDiffOn ℝ (⊤ : ℕ∞) (deriv S.v_opt) (Set.Ioo (-1) 0) :=
      S.hv_opt_smooth.deriv_of_isOpen isOpen_Ioo (by simp)
    have hden : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => deriv S.v_opt (z 1))
        (futureHorizonDomain4 : Set Vec4) :=
      hdv.comp (coordCLM4 1).contDiff.contDiffOn fun z hz => ⟨hz.2.1, hz.2.2⟩
    exact (hnum.div hden fun z hz => (S.hv_opt_deriv_pos (z 1) ⟨hz.2.1, hz.2.2⟩).ne').neg
  he₁_smooth := isSmooth1Form4_open_singleCoord (contMDiff_open_of_contDiffOn E.smooth_f₁4.exp) 2
  he₂_smooth := isSmooth1Form4_open_singleCoord (contMDiff_open_of_contDiffOn E.smooth_f₂4.exp) 3
  hmetric_decomp p u v := by
    have hdV_p : mvfderiv I₄ (fun q : futureHorizonDomain4 => S.v_opt ((q : Vec4) 1)) p =
        deriv S.v_opt ((p : Vec4) 1) • openCoord1Form4 1 p :=
      mvfderiv_v_comp4 p
        ((S.hv_opt_smooth.contDiffAt (isOpen_Ioo.mem_nhds ⟨p.2.2.1, p.2.2.2⟩)).differentiableAt (by simp))
    have hvp : deriv S.v_opt ((p : Vec4) 1) ≠ 0 :=
      (S.hv_opt_deriv_pos ((p : Vec4) 1) ⟨p.2.2.1, p.2.2.2⟩).ne'
    have hform : E.toDiag.metric.form p u v =
        matrixPair4 (E.toDiag.field p) (show Vec4 from u) (show Vec4 from v) := rfl
    rw [hform, hdV_p]
    unfold DiagDoubleNullData4.field toDiag diagDoubleNullField4
    rw [matrixPair4_diagDoubleNullMat4]
    dsimp only
    have hef₁ : Real.exp (2 * E.f₁ ((p : Vec4) 0) ((p : Vec4) 1)) =
        (Real.exp (E.f₁4 (p : Vec4))) ^ 2 := by
      change Real.exp (2 * E.f₁4 (p : Vec4)) = _; rw [two_mul, Real.exp_add, sq]
    have hef₂ : Real.exp (2 * E.f₂ ((p : Vec4) 0) ((p : Vec4) 1)) =
        (Real.exp (E.f₂4 (p : Vec4))) ^ 2 := by
      change Real.exp (2 * E.f₂4 (p : Vec4)) = _; rw [two_mul, Real.exp_add, sq]
    have hη_eq : Real.exp (2 * E.η ((p : Vec4) 0) ((p : Vec4) 1)) =
        Real.exp (2 * E.η4 (p : Vec4)) := rfl
    rw [hef₁, hef₂, hη_eq]
    simp only [smul_apply, smul_eq_mul, openCoord1Form4_apply]
    field_simp [hvp]
    ring1
  lam_lapse p :=
    2 * Real.exp (2 * E.η4 (p : Vec4)) /
      (deriv S.v_opt ((p : Vec4) 1) * deriv S.u_aff ((p : Vec4) 0))
  Φ_lapse := S.Φ_lapse
  hlam_pos p := by
    have hvp := S.hv_opt_deriv_pos ((p : Vec4) 1) ⟨p.2.2.1, p.2.2.2⟩
    have hup := S.hu_aff_deriv_pos ((p : Vec4) 0) p.2.1
    have hexp := Real.exp_pos (2 * E.η4 (p : Vec4))
    positivity
  hΦ_cont := S.hΦ_cont
  hlam_le p := S.hlam_le (p : Vec4) p.2
  hw₀_collinear p u := by
    have hdU_p : mvfderiv I₄ (fun q : futureHorizonDomain4 => S.u_aff ((q : Vec4) 0)) p =
        deriv S.u_aff ((p : Vec4) 0) • openCoord1Form4 0 p :=
      mvfderiv_u_comp4 p
        ((S.hu_aff_smooth.contDiffAt (isOpen_Ioi.mem_nhds p.2.1)).differentiableAt (by simp))
    have hup : deriv S.u_aff ((p : Vec4) 0) ≠ 0 :=
      (S.hu_aff_deriv_pos ((p : Vec4) 0) p.2.1).ne'
    have hvp : deriv S.v_opt ((p : Vec4) 1) ≠ 0 :=
      (S.hv_opt_deriv_pos ((p : Vec4) 1) ⟨p.2.2.1, p.2.2.2⟩).ne'
    rw [hdU_p]
    simp only [smul_apply, smul_eq_mul, openCoord1Form4_apply]
    field_simp [hup, hvp]
  hdV_pos_on_future p u htime hfut := (E.future_timelike_frame_cone S p u htime hfut).2.1
  hfuture_complete := E.future_complete_of_spec S
  H_opt := S.H_opt
  C_opt := S.C_opt
  hH_opt_meas := S.hH_opt_meas
  hH_opt_nn := S.hH_opt_nn
  hH_opt_int := S.hH_opt_int
  hC_opt_nn := S.hC_opt_nn
  hray_ode_U D hg ht X p hX htime hfut := by
    have hcone := E.future_timelike_frame_cone S p (X p) htime hfut
    have heq := E.covDeriv_dU_eq D hg ht S.hu_aff_smooth S.hu_aff_deriv_pos X X p hX
    dsimp only at heq hcone
    rw [heq]
    exact ray_ode_step_bound
      (S.hu_aff_deriv_pos ((p : Vec4) 0) p.2.1)
      (S.hv_opt_deriv_pos ((p : Vec4) 1) ⟨p.2.2.1, p.2.2.2⟩)
      (Real.exp_pos (2 * E.η4 (p : Vec4)))
      hcone.1 hcone.2.1 hcone.2.2.le
      (S.hray_U_u (p : Vec4) p.2)
      (S.hray_U_v (p : Vec4) p.2)
  hray_ode_V D hg ht X p hX htime hfut := by
    have hcone := E.future_timelike_frame_cone S p (X p) htime hfut
    have heq := E.covDeriv_dV_eq D hg ht S.hv_opt_smooth S.hv_opt_deriv_pos X X p hX
    dsimp only at heq hcone
    rw [heq]
    have he_sym :
        ((Real.exp (E.f₁4 (p : Vec4)) • openCoord1Form4 2 p) (X p)) ^ 2 +
        ((Real.exp (E.f₂4 (p : Vec4)) • openCoord1Form4 3 p) (X p)) ^ 2 ≤
        4 * Real.exp (2 * E.η4 (p : Vec4)) *
          (mvfderiv I₄ (fun q : futureHorizonDomain4 => S.v_opt ((q : Vec4) 1)) p (X p) *
           mvfderiv I₄ (fun q : futureHorizonDomain4 => S.u_aff ((q : Vec4) 0)) p (X p)) /
          (deriv S.v_opt ((p : Vec4) 1) * deriv S.u_aff ((p : Vec4) 0)) := by
      convert hcone.2.2.le using 2 <;> ring1
    have hres := ray_ode_step_bound
      (S.hv_opt_deriv_pos ((p : Vec4) 1) ⟨p.2.2.1, p.2.2.2⟩)
      (S.hu_aff_deriv_pos ((p : Vec4) 0) p.2.1)
      (Real.exp_pos (2 * E.η4 (p : Vec4)))
      hcone.2.1 hcone.1 he_sym
      (S.hray_V_v (p : Vec4) p.2)
      (S.hray_V_u (p : Vec4) p.2)
    linarith
  H_conn := S.H_conn
  hH_conn_meas := S.hH_conn_meas
  hH_conn_nn := S.hH_conn_nn
  hH_conn_lq := S.hH_conn_lq
  hconn_band U₁ U₂ hU₁ hU₁₂ := by
    obtain ⟨C_band, hC_nn, hC_bound⟩ := S.hconn_band_scalar U₁ U₂ hU₁ hU₁₂
    refine ⟨C_band, hC_nn, fun D hg ht X Y p hY hU_mem => ?_⟩
    intro N_frame
    have hdV := E.covDeriv_dV_eq D hg ht S.hv_opt_smooth S.hv_opt_deriv_pos X Y p hY
    have hdU := E.covDeriv_dU_eq D hg ht S.hu_aff_smooth S.hu_aff_deriv_pos X Y p hY
    have he₁ := E.covDeriv_e₁_eq D hg ht S.hu_aff_smooth S.hv_opt_smooth
      S.hu_aff_deriv_pos S.hv_opt_deriv_pos X Y p hY
    have he₂ := E.covDeriv_e₂_eq D hg ht S.hu_aff_smooth S.hv_opt_smooth
      S.hu_aff_deriv_pos S.hv_opt_deriv_pos X Y p hY
    dsimp only at hdV hdU he₁ he₂
    rw [hdV, hdU, he₁, he₂]
    exact conn_frame_step_bound
      (S.hu_aff_deriv_pos ((p : Vec4) 0) p.2.1)
      (S.hv_opt_deriv_pos ((p : Vec4) 1) ⟨p.2.2.1, p.2.2.2⟩)
      (Real.exp_pos (2 * E.η4 (p : Vec4)))
      (hC_bound (p : Vec4) p.2 hU_mem)
  R_low := S.R_low
  hR_low_cont := S.hR_low_cont
  hR_low_nn := S.hR_low_nn
  H_rem := S.H_rem
  hH_rem_meas := S.hH_rem_meas
  hH_rem_nn := S.hH_rem_nn
  hH_rem_int := S.hH_rem_int
  hR_decomp U₁ U₂ hU₁ hU₁₂ := by
    obtain ⟨c_low, C_rem, hc_pos, hC_nn, hR_b⟩ := S.hR_band_scalar U₁ U₂ hU₁ hU₁₂
    refine ⟨c_low, C_rem, hc_pos, hC_nn, fun D hg ht p hU_mem => ?_⟩
    let vp : ℝ := deriv S.v_opt ((p : Vec4) 1)
    have hvp : vp ≠ 0 := (S.hv_opt_deriv_pos ((p : Vec4) 1) ⟨p.2.2.1, p.2.2.2⟩).ne'
    obtain ⟨hlow, hrem⟩ := hR_b (p : Vec4) p.2 hU_mem
    refine ⟨E.orthRiemann0101 (p : Vec4),
            E.orthRiemann0202 vp (p : Vec4),
            E.orthRiemann0303 vp (p : Vec4),
            E.orthRiemann1313 vp (p : Vec4),
            E.orthRiemann2323 (p : Vec4),
            E.orthRiemann0212 (p : Vec4),
            E.orthRiemann0313 (p : Vec4),
            hlow, hrem, fun u₁ u₂ u₃ u₄ => ?_⟩
    intro dV
    have hdV_p : dV p = vp • openCoord1Form4 1 p :=
      mvfderiv_v_comp4 p
        ((S.hv_opt_smooth.contDiffAt (isOpen_Ioo.mem_nhds ⟨p.2.2.1, p.2.2.2⟩)).differentiableAt (by simp))
    have hw := E.loweredRiemann_open_eq_wedge D hg ht p
      (w₀ := fun q => (-(2 * Real.exp (2 * E.η4 (q : Vec4)) / deriv S.v_opt ((q : Vec4) 1))) •
        openCoord1Form4 0 q)
      (dV := dV)
      (e₁ := fun q => Real.exp (E.f₁4 (q : Vec4)) • openCoord1Form4 2 q)
      (e₂ := fun q => Real.exp (E.f₂4 (q : Vec4)) • openCoord1Form4 3 q)
      hvp rfl hdV_p rfl rfl u₁ u₂ u₃ u₄
    have h12_eq : E.orthRiemann1212 vp (p : Vec4) = -E.orthRiemann1313 vp (p : Vec4) := by
      have hsum := E.orthRiemann1212_add_1313_eq_neg_ricci11 vp (p : Vec4)
      rw [S.hricci11 (p : Vec4) p.2] at hsum
      simp only [neg_zero, zero_div] at hsum
      linarith
    rw [h12_eq] at hw
    exact hw

/-- Direct scalar-criterion future `C⁰ ∩ W^{1,p}_{loc}` inextendibility theorem on
`(futureHorizonDomain4, E.toDiag.metric, E.toDiag.timeOrient)` across all `2 < p < ∞` under
dual-exponent `L^{p/(p-1)}` connection control. -/
theorem not_isFutureC0W1pLocExtendible4_of_spec (E : ExpDiagDoubleNullData4) {p : ℝ}
    (S : TidalGaugeSpec4 E (p / (p - 1))) (hp_gt2 : 2 < p)
    (h_blowup : ∀ δ ∈ Set.Ioo (0 : ℝ) S.V_max,
      ¬ MemLp (fun σ : ℝ => ∫ v in Set.Ioo (-δ) (-σ), S.R_low v)
          (ENNReal.ofReal p) (volume.restrict (Set.Ioo 0 δ))) :
    ¬ IsFutureC0W1pLocExtendible4 E.toDiag.metric E.toDiag.timeOrient p :=
  not_isFutureC0W1pLocExtendible4_of_tidalBlowUp
    E.toDiag.hasCompactCausalDiamonds (E.mkTidalStructure S) hp_gt2 h_blowup


end ExpDiagDoubleNullData4
end TruthMines.StrongCosmicCensorship
