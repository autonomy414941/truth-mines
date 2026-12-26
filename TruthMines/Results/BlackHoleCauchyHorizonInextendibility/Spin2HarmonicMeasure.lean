module

public import TruthMines.Results.BlackHoleCauchyHorizonInextendibility.Statement
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Five-Mode Complex Spin-`2`, `ℓ = 2` Spherical-Harmonic Pointwise Extraction on `S²`

Proves Part 1a of `Claim.spherical_spin2_cauchy_horizon_w1s_inextendibility`:
from the five-mode `ℓ = 2` complex spin-`2` spherical-harmonic lower bound
`∫⁻_{s ≥ v1_plus} s^{q_exp} ∑_{m=0}^4 ‖f_mode m s‖² ds = ⊤`, unweighted `L²` finiteness,
measure-dominating null projection `Π(u̲, ϑ) = (v_+(u̲, ϑ), ϑ_=(u̲, ϑ))` converging at rate
`u̲^{-δ_ang}` to a null-preserving measurable sphere map `Φ_inf` (satisfying longitudinal
monotonicity and linear growth `hproj_bounds`), and Bianchi transfer
`hf_CH_bianchi`, there exists an intermediate exponent `q_tilde ∈ (0, q_exp]` such that for every
`u ∈ (u_min, u_f)` and `metricVolumeMeasure h_S2`-a.e. `ϑ ∈ S2`,
`∫⁻_{u̲ ≥ u_bar0} u̲^{q_tilde} ‖f_CH i u u̲ ϑ‖² du̲ = ⊤` on every chart `i` containing `ϑ`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Bundle MeasureTheory Polynomial
open scoped Manifold ContDiff Topology BigOperators NNReal ENNReal Classical

namespace TruthMines.Results.BlackHoleCauchyHorizonInextendibility

open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.AsymptoticallyKasnerInextendibility

private lemma aemeasurable_coe_nnnorm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : AEStronglyMeasurable f μ) :
    AEMeasurable (fun x => (‖f x‖₊ : ℝ≥0∞) ^ 2) μ :=
  (ENNReal.continuous_coe.measurable.comp_aemeasurable hf.nnnorm.aemeasurable).pow_const 2

private lemma measurable_coe_nnnorm_sq {α : Type*} [MeasurableSpace α]
    {f : α → ℂ} (hf : Measurable f) :
    Measurable (fun x => (‖f x‖₊ : ℝ≥0∞) ^ 2) :=
  (ENNReal.continuous_coe.measurable.comp hf.nnnorm).pow_const 2

private lemma measurable_ofReal_rpow_const (q : ℝ) :
    Measurable (fun s : ℝ => ENNReal.ofReal (Real.rpow s q)) := by
  change Measurable (fun s : ℝ => ENNReal.ofReal (s ^ q))
  exact ENNReal.continuous_ofReal.measurable.comp (measurable_id.pow_const q)

private lemma ennnorm_sq_eq_ofReal (z : ℂ) :
    (‖z‖₊ : ℝ≥0∞) ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg z), ← coe_nnnorm, ENNReal.ofReal_coe_nnreal]

private lemma lintegral_const_mul_le_of_ne_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {r : ℝ≥0∞} (hr : r ≠ ⊤) (f : α → ℝ≥0∞) :
    (∫⁻ x, r * f x ∂μ) ≤ r * ∫⁻ x, f x ∂μ := by
  by_cases hr0 : r = 0
  · simp [hr0]
  · have h1 := mul_le_mul_of_nonneg_left
      (lintegral_const_mul_le (μ := μ) r⁻¹ (fun x => r * f x)) (a := r) zero_le
    have hlhs : r * (r⁻¹ * ∫⁻ x, r * f x ∂μ) = ∫⁻ x, r * f x ∂μ := by
      rw [← mul_assoc, ENNReal.mul_inv_cancel hr0 hr, one_mul]
    have hrhs : (fun x => r⁻¹ * (r * f x)) = f := by
      funext x; rw [← mul_assoc, ENNReal.inv_mul_cancel hr0 hr, one_mul]
    rwa [hlhs, hrhs] at h1


/-! ### 1. Intermediate Polynomial Exponent Selection -/

/-- Finite-step exponent ladder yielding `q_tilde ∈ (0, H.q_exp]` at which the five-mode energy
diverges (`= ⊤`) while the `(q_tilde - 2 * H.δ_ang)`-weighted energy is finite (`< ⊤`). -/
lemma exists_intermediate_q_tilde
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    {g : LorentzianMetric 𝓘(ℝ, Vec4) M} {T : TimeOrientation g}
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold 𝓘(ℝ, Vec2) ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric 𝓘(ℝ, Vec2) S2}
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) :
    ∃ q_tilde ∈ Set.Ioc (0 : ℝ) H.q_exp,
      (∫⁻ s in Set.Ici H.v1_plus,
        ENNReal.ofReal (Real.rpow s q_tilde) *
          ∑ m : Fin 5, (‖H.f_mode m s‖₊ : ℝ≥0∞) ^ 2 = ⊤) ∧
      (∫⁻ s in Set.Ici H.v1_plus,
        ENNReal.ofReal (Real.rpow s (q_tilde - 2 * H.δ_ang)) *
          ∑ m : Fin 5, (‖H.f_mode m s‖₊ : ℝ≥0∞) ^ 2 < ⊤) := by
  let F : ℝ → ℝ≥0∞ := fun s => ∑ m : Fin 5, (‖H.f_mode m s‖₊ : ℝ≥0∞) ^ 2
  have hF_l2 : ∫⁻ s in Set.Ici H.v1_plus, F s < ⊤ := by
    have hsum : ∫⁻ s in Set.Ici H.v1_plus, F s =
        ∑ m : Fin 5, ∫⁻ s in Set.Ici H.v1_plus, (‖H.f_mode m s‖₊ : ℝ≥0∞) ^ 2 :=
      lintegral_finsetSum' Finset.univ fun m _ => aemeasurable_coe_nnnorm_sq (H.hf_mode_meas m)
    rw [hsum]
    exact ENNReal.sum_lt_top.mpr fun m _ => H.hf_mode_l2 m
  let r : ℕ → ℝ := fun k => min H.q_exp ((k : ℝ) * H.δ_ang)
  let N : ℕ := Nat.ceil (H.q_exp / H.δ_ang)
  have hrN : r N = H.q_exp := by
    apply min_eq_left
    have hceil : H.q_exp / H.δ_ang ≤ (N : ℝ) := Nat.le_ceil _
    exact (div_le_iff₀ H.hδ_ang_pos).mp hceil
  let P : ℕ → Prop := fun k =>
    ∫⁻ s in Set.Ici H.v1_plus, ENNReal.ofReal (Real.rpow s (r k)) * F s = ⊤
  have hPN : ∃ k : ℕ, P k := ⟨N, by simpa [P, hrN, F] using H.hf_mode_blowup⟩
  let k_star : ℕ := Nat.find hPN
  have hk_spec : P k_star := Nat.find_spec hPN
  have hnotP0 : ¬ P 0 := by
    have hr0 : r 0 = 0 := by dsimp [r]; simp [H.hq_pos.le]
    have heq : ∫⁻ s in Set.Ici H.v1_plus, ENNReal.ofReal (Real.rpow s (r 0)) * F s =
        ∫⁻ s in Set.Ici H.v1_plus, F s := by
      refine setLIntegral_congr_fun measurableSet_Ici fun s _ => ?_
      simp [hr0]
    dsimp only [P]
    rw [heq]
    exact hF_l2.ne
  have hk_pos : 0 < k_star := Nat.pos_of_ne_zero fun h0 => hnotP0 (h0 ▸ hk_spec)
  have hprev : ¬ P (k_star - 1) := Nat.find_min hPN (Nat.sub_lt hk_pos Nat.one_pos)
  refine ⟨r k_star, ⟨?_, min_le_left _ _⟩, hk_spec, ?_⟩
  · exact lt_min H.hq_pos (mul_pos (Nat.cast_pos.mpr hk_pos) H.hδ_ang_pos)
  · have hprev_lt : ∫⁻ s in Set.Ici H.v1_plus,
        ENNReal.ofReal (Real.rpow s (r (k_star - 1))) * F s < ⊤ := lt_top_iff_ne_top.mpr hprev
    have hexp_le : r k_star - 2 * H.δ_ang ≤ r (k_star - 1) := by
      have h1 : r k_star ≤ H.q_exp := min_le_left _ _
      have h2 : r k_star ≤ (k_star : ℝ) * H.δ_ang := min_le_right _ _
      have hk_cast : ((k_star - 1 : ℕ) : ℝ) = (k_star : ℝ) - 1 := by
        rw [Nat.cast_sub hk_pos, Nat.cast_one]
      refine le_min ?_ ?_
      · linarith [H.hδ_ang_pos]
      · rw [hk_cast]; nlinarith [H.hδ_ang_pos]
    refine lt_of_le_of_lt ?_ hprev_lt
    refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ici).mpr
      (Filter.Eventually.of_forall fun s hs => ?_))
    have hs1 : (1 : ℝ) ≤ s := le_trans H.hv1_plus_ge1 hs
    exact mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hs1 hexp_le)) zero_le

/-! ### 2. Complex Spin-`2` Stereographic Coordinate, Degree-`≤ 4` Polynomial, and Finite Zero Set -/

/-- Stereographic complex coordinate `w(ξ) = (x - i y) / (1 - z)` on `S² \ {z = ±1}`. -/
def spin2StereoCoord (ξ : Vec3) : ℂ :=
  (((ξ 0 : ℂ) - Complex.I * (ξ 1 : ℂ)) / ((1 - ξ 2 : ℝ) : ℂ))

lemma sphere_xy_sq_eq {ξ : Vec3} (hξ : ξ ∈ Metric.sphere (0 : Vec3) 1) :
    (ξ 0) ^ 2 + (ξ 1) ^ 2 = (1 - ξ 2) * (1 + ξ 2) := by
  have hnorm : ‖ξ‖ ^ 2 = 1 := by
    rw [mem_sphere_zero_iff_norm.mp hξ]; norm_num
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hnorm
  simp only [Real.norm_eq_abs, sq_abs] at hnorm
  linarith

lemma spin2StereoCoord_normSq {ξ : Vec3} (hξ : ξ ∈ Metric.sphere (0 : Vec3) 1)
    (hz : |ξ 2| < 1) :
    Complex.normSq (spin2StereoCoord ξ) = (1 + ξ 2) / (1 - ξ 2) := by
  have hz1 : 0 < 1 - ξ 2 := by linarith [(abs_lt.mp hz).2]
  have hxy := sphere_xy_sq_eq hξ
  unfold spin2StereoCoord
  rw [map_div₀]
  have hnum : Complex.normSq ((ξ 0 : ℂ) - Complex.I * (ξ 1 : ℂ)) = (ξ 0) ^ 2 + (ξ 1) ^ 2 := by
    have hre : ((ξ 0 : ℂ) - Complex.I * (ξ 1 : ℂ)).re = ξ 0 := by simp
    have him : ((ξ 0 : ℂ) - Complex.I * (ξ 1 : ℂ)).im = -(ξ 1) := by simp
    rw [Complex.normSq_apply, hre, him]; ring
  have hden : Complex.normSq ((1 - ξ 2 : ℝ) : ℂ) = (1 - ξ 2) ^ 2 := by
    rw [Complex.normSq_ofReal]; ring
  rw [hnum, hden, hxy]
  field_simp [hz1.ne']

lemma spin2StereoCoord_ne_zero {ξ : Vec3} (hξ : ξ ∈ Metric.sphere (0 : Vec3) 1)
    (hz : |ξ 2| < 1) : spin2StereoCoord ξ ≠ 0 := by
  intro h0
  have hns := spin2StereoCoord_normSq hξ hz
  rw [h0, map_zero] at hns
  have hz1 : 0 < 1 - ξ 2 := by linarith [(abs_lt.mp hz).2]
  have hz2 : 0 < 1 + ξ 2 := by linarith [(abs_lt.mp hz).1]
  linarith [div_pos hz2 hz1]

lemma spin2StereoCoord_injOn :
    Set.InjOn spin2StereoCoord {ξ : Vec3 | ξ ∈ Metric.sphere (0 : Vec3) 1 ∧ |ξ 2| < 1} := by
  rintro ξ₁ ⟨hξ₁, hz₁⟩ ξ₂ ⟨hξ₂, hz₂⟩ heq
  have hns : (1 + ξ₁ 2) / (1 - ξ₁ 2) = (1 + ξ₂ 2) / (1 - ξ₂ 2) := by
    rw [← spin2StereoCoord_normSq hξ₁ hz₁, ← spin2StereoCoord_normSq hξ₂ hz₂, heq]
  have h1 : 1 - ξ₁ 2 ≠ 0 := by linarith [(abs_lt.mp hz₁).2]
  have h2 : 1 - ξ₂ 2 ≠ 0 := by linarith [(abs_lt.mp hz₂).2]
  have hz_eq : ξ₁ 2 = ξ₂ 2 := by
    have hmul : (1 + ξ₁ 2) * (1 - ξ₂ 2) = (1 + ξ₂ 2) * (1 - ξ₁ 2) := by
      exact (div_eq_div_iff h1 h2).mp hns
    linarith
  have hc1 : ((1 - ξ₁ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1
  have hnum : (ξ₁ 0 : ℂ) - Complex.I * (ξ₁ 1 : ℂ) = (ξ₂ 0 : ℂ) - Complex.I * (ξ₂ 1 : ℂ) := by
    unfold spin2StereoCoord at heq
    rw [← hz_eq] at heq
    exact (div_left_inj' hc1).mp heq
  have hx_eq : ξ₁ 0 = ξ₂ 0 := by
    have := congrArg Complex.re hnum; simpa using this
  have hy_eq : ξ₁ 1 = ξ₂ 1 := by
    have := congrArg Complex.im hnum; simp at this; linarith
  ext i; fin_cases i
  · exact hx_eq
  · exact hy_eq
  · exact hz_eq

/-- Univariate degree-`≤ 4` polynomial representing a five-mode spin-`2`, `ℓ = 2` combination. -/
def spin2Poly (n : Fin 5 → ℂ) : Polynomial ℂ :=
  let c_pm2 : ℂ := (((1 / 4 : ℝ) * Real.sqrt (5 / (4 * Real.pi)) : ℝ) : ℂ)
  let c_pm1 : ℂ := (((1 / 2 : ℝ) * Real.sqrt (5 / (4 * Real.pi)) : ℝ) : ℂ)
  let c_0 : ℂ := ((Real.sqrt (15 / (32 * Real.pi)) : ℝ) : ℂ)
  Polynomial.C (n 4 * c_pm2) +
    Polynomial.C (n 3 * c_pm1) * Polynomial.X +
    Polynomial.C (n 2 * c_0) * Polynomial.X ^ 2 +
    Polynomial.C (n 1 * c_pm1) * Polynomial.X ^ 3 +
    Polynomial.C (n 0 * c_pm2) * Polynomial.X ^ 4

lemma spin2Poly_ne_zero {n : Fin 5 → ℂ} (hn : n ≠ 0) : spin2Poly n ≠ 0 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hs1 : (0 : ℝ) < Real.sqrt (5 / (4 * Real.pi)) :=
    Real.sqrt_pos.mpr (by positivity)
  have hs2 : (0 : ℝ) < Real.sqrt (15 / (32 * Real.pi)) :=
    Real.sqrt_pos.mpr (by positivity)
  have hc2 : (((1 / 4 : ℝ) * Real.sqrt (5 / (4 * Real.pi)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have hc1 : (((1 / 2 : ℝ) * Real.sqrt (5 / (4 * Real.pi)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have hc0 : ((Real.sqrt (15 / (32 * Real.pi)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hs2.ne'
  intro hzero
  apply hn
  ext m
  have hcoeff4 : (spin2Poly n).coeff 4 =
      n 0 * (((1 / 4 : ℝ) * Real.sqrt (5 / (4 * Real.pi)) : ℝ) : ℂ) := by
    unfold spin2Poly; simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  have hcoeff3 : (spin2Poly n).coeff 3 =
      n 1 * (((1 / 2 : ℝ) * Real.sqrt (5 / (4 * Real.pi)) : ℝ) : ℂ) := by
    unfold spin2Poly; simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  have hcoeff2 : (spin2Poly n).coeff 2 =
      n 2 * ((Real.sqrt (15 / (32 * Real.pi)) : ℝ) : ℂ) := by
    unfold spin2Poly; simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  have hcoeff1 : (spin2Poly n).coeff 1 =
      n 3 * (((1 / 2 : ℝ) * Real.sqrt (5 / (4 * Real.pi)) : ℝ) : ℂ) := by
    unfold spin2Poly; simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  have hcoeff0 : (spin2Poly n).coeff 0 =
      n 4 * (((1 / 4 : ℝ) * Real.sqrt (5 / (4 * Real.pi)) : ℝ) : ℂ) := by
    unfold spin2Poly; simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
  rw [hzero] at hcoeff4 hcoeff3 hcoeff2 hcoeff1 hcoeff0
  simp only [Polynomial.coeff_zero] at hcoeff4 hcoeff3 hcoeff2 hcoeff1 hcoeff0
  fin_cases m
  · exact (mul_eq_zero.mp hcoeff4.symm).resolve_right hc2
  · exact (mul_eq_zero.mp hcoeff3.symm).resolve_right hc1
  · exact (mul_eq_zero.mp hcoeff2.symm).resolve_right hc0
  · exact (mul_eq_zero.mp hcoeff1.symm).resolve_right hc1
  · exact (mul_eq_zero.mp hcoeff0.symm).resolve_right hc2

lemma spin2SphericalHarmonicL2_poly_eval {ξ : Vec3}
    (hξ : ξ ∈ Metric.sphere (0 : Vec3) 1) (hz : |ξ 2| < 1) (n : Fin 5 → ℂ) :
    (spin2StereoCoord ξ ^ 2 / (((1 - ξ 2) * (1 + ξ 2) : ℝ) : ℂ)) *
      (∑ m : Fin 5, n m * spin2SphericalHarmonicL2 m ξ) =
      (spin2Poly n).eval (spin2StereoCoord ξ) := by
  have hz1 : 1 - ξ 2 ≠ 0 := by linarith [(abs_lt.mp hz).2]
  have hz2 : 1 + ξ 2 ≠ 0 := by linarith [(abs_lt.mp hz).1]
  have hc1 : ((1 - ξ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz1
  have hc2 : ((1 + ξ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz2
  have hxy : ((ξ 0 : ℂ) ^ 2 + (ξ 1 : ℂ) ^ 2) =
      ((1 - ξ 2 : ℝ) : ℂ) * ((1 + ξ 2 : ℝ) : ℂ) := by
    have hreal := congrArg (Complex.ofReal) (sphere_xy_sq_eq hξ)
    simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow] using hreal
  set w : ℂ := spin2StereoCoord ξ
  have hw_ne : w ≠ 0 := spin2StereoCoord_ne_zero hξ hz
  have hzbar : (ξ 0 : ℂ) - Complex.I * (ξ 1 : ℂ) = ((1 - ξ 2 : ℝ) : ℂ) * w := by
    dsimp [w, spin2StereoCoord]
    field_simp [hc1]
  have hprod : ((ξ 0 : ℂ) + Complex.I * (ξ 1 : ℂ)) * ((ξ 0 : ℂ) - Complex.I * (ξ 1 : ℂ)) =
      ((1 - ξ 2 : ℝ) : ℂ) * ((1 + ξ 2 : ℝ) : ℂ) := by
    have hI : ((ξ 0 : ℂ) + Complex.I * (ξ 1 : ℂ)) * ((ξ 0 : ℂ) - Complex.I * (ξ 1 : ℂ)) =
        (ξ 0 : ℂ) ^ 2 + (ξ 1 : ℂ) ^ 2 := by
      calc ((ξ 0 : ℂ) + Complex.I * (ξ 1 : ℂ)) * ((ξ 0 : ℂ) - Complex.I * (ξ 1 : ℂ))
          = (ξ 0 : ℂ) ^ 2 - Complex.I ^ 2 * (ξ 1 : ℂ) ^ 2 := by ring
        _ = (ξ 0 : ℂ) ^ 2 + (ξ 1 : ℂ) ^ 2 := by simp [Complex.I_sq]
    rw [hI, hxy]
  have hzeq : (ξ 0 : ℂ) + Complex.I * (ξ 1 : ℂ) = ((1 + ξ 2 : ℝ) : ℂ) / w := by
    rw [hzbar] at hprod
    apply (eq_div_iff hw_ne).mpr
    apply mul_left_cancel₀ hc1
    calc ((1 - ξ 2 : ℝ) : ℂ) * (((ξ 0 : ℂ) + Complex.I * (ξ 1 : ℂ)) * w)
        = ((ξ 0 : ℂ) + Complex.I * (ξ 1 : ℂ)) * (((1 - ξ 2 : ℝ) : ℂ) * w) := by ring
      _ = ((1 - ξ 2 : ℝ) : ℂ) * ((1 + ξ 2 : ℝ) : ℂ) := hprod
  have hsum5 : ∑ m : Fin 5, n m * spin2SphericalHarmonicL2 m ξ =
      n 0 * spin2SphericalHarmonicL2 0 ξ +
      n 1 * spin2SphericalHarmonicL2 1 ξ +
      n 2 * spin2SphericalHarmonicL2 2 ξ +
      n 3 * spin2SphericalHarmonicL2 3 ξ +
      n 4 * spin2SphericalHarmonicL2 4 ξ := by
    rw [Fin.sum_univ_five]
  rw [hsum5]
  dsimp [spin2SphericalHarmonicL2, spin2Poly]
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
  have hxy' : (ξ 0 : ℂ) ^ 2 + (ξ 1 : ℂ) ^ 2 = (1 - (ξ 2 : ℂ)) * (1 + (ξ 2 : ℂ)) := by
    simpa only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_one] using hxy
  have hzbar' : (ξ 0 : ℂ) - Complex.I * (ξ 1 : ℂ) = (1 - (ξ 2 : ℂ)) * w := by
    simpa only [Complex.ofReal_sub, Complex.ofReal_one] using hzbar
  have hzeq' : (ξ 0 : ℂ) + Complex.I * (ξ 1 : ℂ) = (1 + (ξ 2 : ℂ)) / w := by
    simpa only [Complex.ofReal_add, Complex.ofReal_one] using hzeq
  have hc1' : (1 : ℂ) - (ξ 2 : ℂ) ≠ 0 := by
    simpa only [Complex.ofReal_sub, Complex.ofReal_one] using hc1
  have hc2' : (1 : ℂ) + (ξ 2 : ℂ) ≠ 0 := by
    simpa only [Complex.ofReal_add, Complex.ofReal_one] using hc2
  push_cast
  rw [hzbar', hzeq', hxy']
  field_simp [hc1', hc2', hw_ne]
  ring

/-- Every singleton on a compact Hausdorff smooth 2-manifold has `metricVolumeMeasure = 0`. -/
lemma metricVolumeMeasure_singleton_zero
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2]
    [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold 𝓘(ℝ, Vec2) ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    (h_S2 : PseudoRiemannianMetric 𝓘(ℝ, Vec2) S2) (y₀ : S2) :
    ManifoldDivergence.metricVolumeMeasure h_S2 {y₀} = 0 := by
  classical
  let h := ManifoldDivergence.exists_finite_chart_partition (I := 𝓘(ℝ, Vec2)) (M := S2)
  let ρ := h.choose
  let s := h.choose_spec.choose
  change ManifoldDivergence.metricVolumeMeasureFrom h_S2 (fun x => chartAt Vec2 x) ρ s {y₀} = 0
  unfold ManifoldDivergence.metricVolumeMeasureFrom
  rw [Measure.sum_apply _ isClosed_singleton.measurableSet, tsum_fintype]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [withDensity_apply _ isClosed_singleton.measurableSet]
  have hchart_zero : ManifoldDivergence.chartMeasure h_S2 (chartAt Vec2 i.1) {y₀} = 0 := by
    let f_ind : S2 → ℝ≥0∞ := ({y₀} : Set S2).indicator (fun _ => 1)
    have hind : ManifoldDivergence.chartMeasure h_S2 (chartAt Vec2 i.1) {y₀} =
        ∫⁻ a, f_ind a ∂(ManifoldDivergence.chartMeasure h_S2 (chartAt Vec2 i.1)) :=
      (lintegral_indicator_one isClosed_singleton.measurableSet).symm
    have hf_meas : Measurable f_ind := measurable_const.indicator isClosed_singleton.measurableSet
    rw [hind, ManifoldDivergence.chartMeasure_lintegral h_S2
      (IsManifold.chart_mem_maximalAtlas i.1) hf_meas]
    unfold ManifoldDivergence.chartLIntegral
    have hte := ManifoldDivergence.measurableSet_extend_target (I := 𝓘(ℝ, Vec2)) (chartAt Vec2 i.1)
    have hae0 : ∀ᵐ y ∂(volume.restrict ((chartAt Vec2 i.1).extend 𝓘(ℝ, Vec2)).target),
        ENNReal.ofReal (ManifoldDivergence.chartVolumeDensity h_S2 (chartAt Vec2 i.1) y) *
          f_ind (((chartAt Vec2 i.1).extend 𝓘(ℝ, Vec2)).symm y) = 0 := by
      rw [ae_restrict_iff' hte]
      let v₀ : Vec2 := (chartAt Vec2 i.1).extend 𝓘(ℝ, Vec2) y₀
      have hsingle_vol : (volume : Measure Vec2) ({v₀} : Set Vec2) = 0 := by
        have hbot_ne : (⊥ : Submodule ℝ Vec2) ≠ ⊤ := by
          intro htop
          have hmem : (EuclideanSpace.single 0 (1 : ℝ) : Vec2) ∈ (⊥ : Submodule ℝ Vec2) :=
            htop ▸ Submodule.mem_top
          rw [Submodule.mem_bot] at hmem
          have h1 : (EuclideanSpace.single 0 (1 : ℝ) : Vec2) 0 = 0 := by rw [hmem]; simp
          simp [EuclideanSpace.single] at h1
        have hvsub : ({v₀} : Set Vec2) ⊆ (fun z : Vec2 => -v₀ + z) ⁻¹' (⊥ : Submodule ℝ Vec2) := by
          intro z hz; rw [Set.mem_singleton_iff.mp hz]
          change -v₀ + v₀ ∈ (⊥ : Submodule ℝ Vec2)
          simp
        refine measure_mono_null hvsub ?_
        rw [measure_preimage_add]
        exact Measure.addHaar_submodule volume ⊥ hbot_ne
      filter_upwards [compl_mem_ae_iff.mpr hsingle_vol] with y hy hyt
      have hne : ((chartAt Vec2 i.1).extend 𝓘(ℝ, Vec2)).symm y ≠ y₀ := by
        intro heq; apply hy
        have hy_eq : ((chartAt Vec2 i.1).extend 𝓘(ℝ, Vec2))
            (((chartAt Vec2 i.1).extend 𝓘(ℝ, Vec2)).symm y) = y :=
          ((chartAt Vec2 i.1).extend 𝓘(ℝ, Vec2)).right_inv hyt
        have hv_eq : v₀ = y :=
          (congrArg ((chartAt Vec2 i.1).extend 𝓘(ℝ, Vec2)) heq).symm.trans hy_eq
        exact Set.mem_singleton_iff.mpr hv_eq.symm
      have hind0 : f_ind (((chartAt Vec2 i.1).extend 𝓘(ℝ, Vec2)).symm y) = 0 :=
        Set.indicator_of_notMem (by simpa using hne) _
      rw [hind0, mul_zero]
    rw [lintegral_congr_ae hae0, lintegral_zero]
  exact setLIntegral_measure_zero _ _ hchart_zero

/-- The bad angular locus on `S2` (poles `|z| ≥ 1` together with zeroes of a nonzero five-mode
spin-`2` linear combination) is finite, hence measurable of `metricVolumeMeasure h_S2 = 0`. -/
def badSphereSet
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    {g : LorentzianMetric 𝓘(ℝ, Vec4) M} {T : TimeOrientation g}
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold 𝓘(ℝ, Vec2) ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric 𝓘(ℝ, Vec2) S2}
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) (n : Fin 5 → ℂ) : Set S2 :=
  {y : S2 | 1 ≤ |(H.ι_S2 y) 2| ∨
    ∑ m : Fin 5, n m * spin2SphericalHarmonicL2 m (H.ι_S2 y) = 0}

lemma badSphereSet_finite
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    {g : LorentzianMetric 𝓘(ℝ, Vec4) M} {T : TimeOrientation g}
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold 𝓘(ℝ, Vec2) ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric 𝓘(ℝ, Vec2) S2}
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) {n : Fin 5 → ℂ} (hn : n ≠ 0) :
    (badSphereSet H n).Finite := by
  have hS2_inj : Function.Injective H.ι_S2 := H.hS2_round.2.1
  have hS2_mem : ∀ y : S2, H.ι_S2 y ∈ Metric.sphere (0 : Vec3) 1 := fun y => by
    rw [← H.hS2_round.2.2.1]; exact Set.mem_range_self y
  let S_poles : Set S2 := {y : S2 | 1 ≤ |(H.ι_S2 y) 2|}
  let S_roots : Set S2 := {y : S2 | |(H.ι_S2 y) 2| < 1 ∧
    ∑ m : Fin 5, n m * spin2SphericalHarmonicL2 m (H.ι_S2 y) = 0}
  have hunion : badSphereSet H n ⊆ S_poles ∪ S_roots := by
    intro y hy
    rcases hy with hp | hr
    · exact Or.inl hp
    · by_cases hlt : |(H.ι_S2 y) 2| < 1
      · exact Or.inr ⟨hlt, hr⟩
      · exact Or.inl (not_lt.mp hlt)
  refine (Set.Finite.union ?_ ?_).subset hunion
  · let poleN : Vec3 := EuclideanSpace.single 2 (1 : ℝ)
    let poleS : Vec3 := EuclideanSpace.single 2 (-1 : ℝ)
    have hpole_sub : H.ι_S2 '' S_poles ⊆ ({poleN, poleS} : Set Vec3) := by
      rintro _ ⟨y, hy, rfl⟩
      have hxy := sphere_xy_sq_eq (hS2_mem y)
      have hz_sq_le : ((H.ι_S2 y) 2) ^ 2 ≤ 1 := by
        nlinarith [sq_nonneg ((H.ι_S2 y) 0), sq_nonneg ((H.ι_S2 y) 1)]
      have hz_sq_ge : 1 ≤ ((H.ι_S2 y) 2) ^ 2 := by
        have := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 1) hy
        simpa [sq_abs, sq] using this
      have hz_sq : ((H.ι_S2 y) 2) ^ 2 = 1 := le_antisymm hz_sq_le hz_sq_ge
      have hx0 : (H.ι_S2 y) 0 = 0 := by
        nlinarith [sq_nonneg ((H.ι_S2 y) 0), sq_nonneg ((H.ι_S2 y) 1)]
      have hy0 : (H.ι_S2 y) 1 = 0 := by
        nlinarith [sq_nonneg ((H.ι_S2 y) 0), sq_nonneg ((H.ι_S2 y) 1)]
      rcases sq_eq_one_iff.mp hz_sq with hz1 | hzm1
      · left; ext i; fin_cases i <;> simp [poleN, hx0, hy0, hz1]
      · right; ext i; fin_cases i <;> simp [poleS, hx0, hy0, hzm1]
    exact ((Set.finite_singleton poleS).insert poleN |>.subset hpole_sub).of_finite_image
      hS2_inj.injOn
  · have hP_ne : spin2Poly n ≠ 0 := spin2Poly_ne_zero hn
    let f_w : S2 → ℂ := fun y => spin2StereoCoord (H.ι_S2 y)
    have hfw_inj : Set.InjOn f_w S_roots := by
      intro y₁ hy₁ y₂ hy₂ heq
      apply hS2_inj
      exact spin2StereoCoord_injOn ⟨hS2_mem y₁, hy₁.1⟩ ⟨hS2_mem y₂, hy₂.1⟩ heq
    have hfw_sub : f_w '' S_roots ⊆ ((spin2Poly n).roots.toFinset : Set ℂ) := by
      rintro _ ⟨y, ⟨hlt, hsum0⟩, rfl⟩
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
      rw [← spin2SphericalHarmonicL2_poly_eval (hS2_mem y) hlt n, hsum0, mul_zero]
    exact ((Finset.finite_toSet _).subset hfw_sub).of_finite_image hfw_inj

lemma badSphereSet_measure_zero
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    {g : LorentzianMetric 𝓘(ℝ, Vec4) M} {T : TimeOrientation g}
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold 𝓘(ℝ, Vec2) ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric 𝓘(ℝ, Vec2) S2}
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) {n : Fin 5 → ℂ} (hn : n ≠ 0) :
    MeasurableSet (badSphereSet H n) ∧
      ManifoldDivergence.metricVolumeMeasure h_S2 (badSphereSet H n) = 0 := by
  have hfin := badSphereSet_finite H hn
  refine ⟨hfin.isClosed.measurableSet, ?_⟩
  have hbi : badSphereSet H n = ⋃ y ∈ badSphereSet H n, ({y} : Set S2) := by
    ext z; simp
  rw [hbi]
  exact (measure_biUnion_null_iff hfin.countable).mpr fun y _ =>
    metricVolumeMeasure_singleton_zero h_S2 y

/-! ### 3. Elementary Lipschitz Bound on `spin2SphericalHarmonicL2` Away from Poles -/

lemma vec3_coord_abs_le_one {ξ : Vec3} (hξ : ξ ∈ Metric.sphere (0 : Vec3) 1) (i : Fin 3) :
    |ξ i| ≤ 1 := by
  have hnorm : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  calc |ξ i| = ‖ξ i‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖ξ‖ := PiLp.norm_apply_le ξ i
    _ = 1 := hnorm

lemma vec3_coord_sub_le_norm (ξ₁ ξ₂ : Vec3) (i : Fin 3) :
    |ξ₁ i - ξ₂ i| ≤ ‖ξ₁ - ξ₂‖ := by
  calc |ξ₁ i - ξ₂ i| = ‖(ξ₁ - ξ₂) i‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖ξ₁ - ξ₂‖ := PiLp.norm_apply_le (ξ₁ - ξ₂) i

lemma spin2SphericalHarmonicL2_lipschitzOn_belt {ε : ℝ} (hε : 0 < ε) :
    ∃ L_lip : ℝ, 0 < L_lip ∧
      ∀ (m : Fin 5) (ξ₁ ξ₂ : Vec3),
        ξ₁ ∈ Metric.sphere (0 : Vec3) 1 → ξ₂ ∈ Metric.sphere (0 : Vec3) 1 →
        |ξ₁ 2| ≤ 1 - ε → |ξ₂ 2| ≤ 1 - ε →
        ‖spin2SphericalHarmonicL2 m ξ₁ - spin2SphericalHarmonicL2 m ξ₂‖ ≤
          L_lip * ‖ξ₁ - ξ₂‖ := by
  refine ⟨100 * (1 + ε⁻¹ ^ 2), by positivity, fun m ξ₁ ξ₂ hξ₁ hξ₂ hz₁ hz₂ => ?_⟩
  have hx1 := vec3_coord_abs_le_one hξ₁ 0
  have hy1 := vec3_coord_abs_le_one hξ₁ 1
  have hzz1 := vec3_coord_abs_le_one hξ₁ 2
  have hx2 := vec3_coord_abs_le_one hξ₂ 0
  have hy2 := vec3_coord_abs_le_one hξ₂ 1
  have hzz2 := vec3_coord_abs_le_one hξ₂ 2
  have hdx := vec3_coord_sub_le_norm ξ₁ ξ₂ 0
  have hdy := vec3_coord_sub_le_norm ξ₁ ξ₂ 1
  have hdz := vec3_coord_sub_le_norm ξ₁ ξ₂ 2
  have h1mz1 : ε ≤ 1 - ξ₁ 2 := by linarith [(abs_le.mp hz₁).2]
  have h1mz2 : ε ≤ 1 - ξ₂ 2 := by linarith [(abs_le.mp hz₂).2]
  have h1pz1 : ε ≤ 1 + ξ₁ 2 := by linarith [(abs_le.mp hz₁).1]
  have h1pz2 : ε ≤ 1 + ξ₂ 2 := by linarith [(abs_le.mp hz₂).1]
  have hreal_norm : ∀ r : ℝ, ‖(r : ℂ)‖ = |r| := fun r => by
    rw [Complex.norm_real, Real.norm_eq_abs]
  let ζeq1 : ℂ := (ξ₁ 0 : ℂ) + Complex.I * (ξ₁ 1 : ℂ)
  let ζeq2 : ℂ := (ξ₂ 0 : ℂ) + Complex.I * (ξ₂ 1 : ℂ)
  let ζbar1 : ℂ := (ξ₁ 0 : ℂ) - Complex.I * (ξ₁ 1 : ℂ)
  let ζbar2 : ℂ := (ξ₂ 0 : ℂ) - Complex.I * (ξ₂ 1 : ℂ)
  have hζeq_norm1 : ‖ζeq1‖ ≤ 2 :=
    (norm_add_le _ _).trans (by rw [norm_mul, Complex.norm_I, one_mul, hreal_norm, hreal_norm]; linarith)
  have hζeq_norm2 : ‖ζeq2‖ ≤ 2 :=
    (norm_add_le _ _).trans (by rw [norm_mul, Complex.norm_I, one_mul, hreal_norm, hreal_norm]; linarith)
  have hζbar_norm1 : ‖ζbar1‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by rw [norm_mul, Complex.norm_I, one_mul, hreal_norm, hreal_norm]; linarith)
  have hζbar_norm2 : ‖ζbar2‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by rw [norm_mul, Complex.norm_I, one_mul, hreal_norm, hreal_norm]; linarith)
  have hζeq_diff : ‖ζeq1 - ζeq2‖ ≤ 2 * ‖ξ₁ - ξ₂‖ := by
    have heq : ζeq1 - ζeq2 = ((ξ₁ 0 - ξ₂ 0 : ℝ) : ℂ) + Complex.I * ((ξ₁ 1 - ξ₂ 1 : ℝ) : ℂ) := by
      dsimp [ζeq1, ζeq2]; push_cast; ring
    rw [heq]
    exact (norm_add_le _ _).trans
      (by rw [norm_mul, Complex.norm_I, one_mul, hreal_norm, hreal_norm]; linarith)
  have hζbar_diff : ‖ζbar1 - ζbar2‖ ≤ 2 * ‖ξ₁ - ξ₂‖ := by
    have heq : ζbar1 - ζbar2 = ((ξ₁ 0 - ξ₂ 0 : ℝ) : ℂ) - Complex.I * ((ξ₁ 1 - ξ₂ 1 : ℝ) : ℂ) := by
      dsimp [ζbar1, ζbar2]; push_cast; ring
    rw [heq]
    exact (norm_sub_le _ _).trans
      (by rw [norm_mul, Complex.norm_I, one_mul, hreal_norm, hreal_norm]; linarith)
  have hc_le1 : Real.sqrt (5 / (4 * Real.pi)) ≤ 1 := by
    rw [Real.sqrt_le_one]; exact div_le_one_of_le₀ (by linarith [Real.two_le_pi]) (by positivity)
  have hc0_le1 : Real.sqrt (15 / (32 * Real.pi)) ≤ 1 := by
    rw [Real.sqrt_le_one]; exact div_le_one_of_le₀ (by linarith [Real.two_le_pi]) (by positivity)
  have hmul_diff : ∀ (A₁ A₂ B₁ B₂ : ℂ) {MA MB LA LB : ℝ},
      0 ≤ MA → 0 ≤ MB → ‖A₂‖ ≤ MA → ‖B₁‖ ≤ MB →
      ‖A₁ - A₂‖ ≤ LA * ‖ξ₁ - ξ₂‖ → ‖B₁ - B₂‖ ≤ LB * ‖ξ₁ - ξ₂‖ →
      ‖A₁ * B₁ - A₂ * B₂‖ ≤ (LA * MB + MA * LB) * ‖ξ₁ - ξ₂‖ := by
    intro A₁ A₂ B₁ B₂ MA MB LA LB hMA hMB hA2 hB1 hLA hLB
    have hsplit : A₁ * B₁ - A₂ * B₂ = (A₁ - A₂) * B₁ + A₂ * (B₁ - B₂) := by ring
    rw [hsplit]
    calc ‖(A₁ - A₂) * B₁ + A₂ * (B₁ - B₂)‖
        ≤ ‖(A₁ - A₂) * B₁‖ + ‖A₂ * (B₁ - B₂)‖ := norm_add_le _ _
      _ = ‖A₁ - A₂‖ * ‖B₁‖ + ‖A₂‖ * ‖B₁ - B₂‖ := by simp only [norm_mul]
      _ ≤ (LA * ‖ξ₁ - ξ₂‖) * MB + MA * (LB * ‖ξ₁ - ξ₂‖) :=
          add_le_add (mul_le_mul hLA hB1 (norm_nonneg _) (le_trans (norm_nonneg _) hLA))
            (mul_le_mul hA2 hLB (norm_nonneg _) hMA)
      _ = (LA * MB + MA * LB) * ‖ξ₁ - ξ₂‖ := by ring
  have hinv_le : ε⁻¹ ≤ 1 + ε⁻¹ ^ 2 := by
    nlinarith [sq_nonneg (ε⁻¹ - 1), inv_pos.mpr hε]
  fin_cases m
  · -- m = 0
    change ‖(((1 / 4 : ℝ) * Real.sqrt (5 / (4 * Real.pi)) : ℝ) : ℂ) *
        (((1 + ξ₁ 2) / (1 - ξ₁ 2) : ℝ) : ℂ) * ζbar1 ^ 2 -
      (((1 / 4 : ℝ) * Real.sqrt (5 / (4 * Real.pi)) : ℝ) : ℂ) *
        (((1 + ξ₂ 2) / (1 - ξ₂ 2) : ℝ) : ℂ) * ζbar2 ^ 2‖ ≤ _
    simp only [mul_assoc]
    rw [← mul_sub, norm_mul]
    have hc_norm : ‖(((1 / 4 : ℝ) * Real.sqrt (5 / (4 * Real.pi)) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [hreal_norm, abs_of_nonneg (by positivity)]; linarith
    have hrat_diff : ‖(((1 + ξ₁ 2) / (1 - ξ₁ 2) : ℝ) : ℂ) -
        (((1 + ξ₂ 2) / (1 - ξ₂ 2) : ℝ) : ℂ)‖ ≤ (2 * ε⁻¹ ^ 2) * ‖ξ₁ - ξ₂‖ := by
      rw [← Complex.ofReal_sub, hreal_norm]
      have hd1 : 0 < 1 - ξ₁ 2 := lt_of_lt_of_le hε h1mz1
      have hd2 : 0 < 1 - ξ₂ 2 := lt_of_lt_of_le hε h1mz2
      have hsub_eq : ((1 + ξ₁ 2) / (1 - ξ₁ 2)) - ((1 + ξ₂ 2) / (1 - ξ₂ 2)) =
          2 * (ξ₁ 2 - ξ₂ 2) / ((1 - ξ₁ 2) * (1 - ξ₂ 2)) := by
        field_simp [hd1.ne', hd2.ne']; ring
      rw [hsub_eq, abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_pos (mul_pos hd1 hd2)]
      have hden_ge : ε ^ 2 ≤ (1 - ξ₁ 2) * (1 - ξ₂ 2) := by
        rw [sq]; exact mul_le_mul h1mz1 h1mz2 hε.le hd1.le
      calc 2 * |ξ₁ 2 - ξ₂ 2| / ((1 - ξ₁ 2) * (1 - ξ₂ 2))
          ≤ 2 * ‖ξ₁ - ξ₂‖ / (ε ^ 2) :=
            div_le_div₀ (by positivity) (by linarith) (sq_pos_of_pos hε) hden_ge
        _ = (2 * ε⁻¹ ^ 2) * ‖ξ₁ - ξ₂‖ := by rw [inv_pow]; ring
    have hrat_bound2 : ‖(((1 + ξ₂ 2) / (1 - ξ₂ 2) : ℝ) : ℂ)‖ ≤ 2 * ε⁻¹ := by
      rw [hreal_norm, abs_div, abs_of_pos (lt_of_lt_of_le hε h1pz2),
        abs_of_pos (lt_of_lt_of_le hε h1mz2)]
      calc (1 + ξ₂ 2) / (1 - ξ₂ 2) ≤ 2 / ε :=
            div_le_div₀ (by norm_num) (by linarith [(abs_le.mp hzz2).2]) hε h1mz2
        _ = 2 * ε⁻¹ := div_eq_mul_inv 2 ε
    have hsq_diff : ‖ζbar1 ^ 2 - ζbar2 ^ 2‖ ≤ 8 * ‖ξ₁ - ξ₂‖ := by
      have : ζbar1 ^ 2 - ζbar2 ^ 2 = (ζbar1 - ζbar2) * (ζbar1 + ζbar2) := by ring
      rw [this, norm_mul]
      have hsum_le : ‖ζbar1 + ζbar2‖ ≤ 4 := (norm_add_le _ _).trans (by linarith)
      calc ‖ζbar1 - ζbar2‖ * ‖ζbar1 + ζbar2‖ ≤ (2 * ‖ξ₁ - ξ₂‖) * 4 :=
            mul_le_mul hζbar_diff hsum_le (norm_nonneg _) (by positivity)
        _ = 8 * ‖ξ₁ - ξ₂‖ := by ring
    have hsq_norm1 : ‖ζbar1 ^ 2‖ ≤ 4 := by
      rw [norm_pow]; exact (pow_le_pow_left₀ (norm_nonneg _) hζbar_norm1 2).trans (by norm_num)
    have hmid := hmul_diff (((1 + ξ₁ 2) / (1 - ξ₁ 2) : ℝ) : ℂ)
      (((1 + ξ₂ 2) / (1 - ξ₂ 2) : ℝ) : ℂ) (ζbar1 ^ 2) (ζbar2 ^ 2)
      (by positivity) (by norm_num) hrat_bound2 hsq_norm1 hrat_diff hsq_diff
    have hcoef : (2 * ε⁻¹ ^ 2) * 4 + (2 * ε⁻¹) * 8 ≤ 100 * (1 + ε⁻¹ ^ 2) := by
      linarith [hinv_le, sq_nonneg ε⁻¹]
    refine (mul_le_mul_of_nonneg_right hc_norm (norm_nonneg _)).trans ?_
    rw [one_mul, ← mul_assoc]
    exact hmid.trans (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _))
  · -- m = 1
    change ‖(((1 / 2 : ℝ) * Real.sqrt (5 / (4 * Real.pi)) : ℝ) : ℂ) *
        ((1 + ξ₁ 2 : ℝ) : ℂ) * ζbar1 -
      (((1 / 2 : ℝ) * Real.sqrt (5 / (4 * Real.pi)) : ℝ) : ℂ) *
        ((1 + ξ₂ 2 : ℝ) : ℂ) * ζbar2‖ ≤ _
    simp only [mul_assoc]
    rw [← mul_sub, norm_mul]
    have hc_norm : ‖(((1 / 2 : ℝ) * Real.sqrt (5 / (4 * Real.pi)) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [hreal_norm, abs_of_nonneg (by positivity)]; linarith
    have h1 : ‖((1 + ξ₁ 2 : ℝ) : ℂ) - ((1 + ξ₂ 2 : ℝ) : ℂ)‖ ≤ 1 * ‖ξ₁ - ξ₂‖ := by
      rw [← Complex.ofReal_sub, hreal_norm, one_mul]
      simpa [sub_sub_sub_cancel_left] using hdz
    have h2 : ‖((1 + ξ₂ 2 : ℝ) : ℂ)‖ ≤ 2 := by
      rw [hreal_norm, abs_of_pos (lt_of_lt_of_le hε h1pz2)]; linarith [(abs_le.mp hzz2).2]
    have hmid := hmul_diff ((1 + ξ₁ 2 : ℝ) : ℂ) ((1 + ξ₂ 2 : ℝ) : ℂ) ζbar1 ζbar2
      (by norm_num) (by norm_num) h2 hζbar_norm1 h1 hζbar_diff
    have hcoef : (1 : ℝ) * 2 + 2 * 2 ≤ 100 * (1 + ε⁻¹ ^ 2) := by linarith [sq_nonneg ε⁻¹]
    refine (mul_le_mul_of_nonneg_right hc_norm (norm_nonneg _)).trans ?_
    rw [one_mul, ← mul_assoc]
    exact hmid.trans (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _))
  · -- m = 2
    change ‖((Real.sqrt (15 / (32 * Real.pi)) : ℝ) : ℂ) * ((ξ₁ 0 ^ 2 + ξ₁ 1 ^ 2 : ℝ) : ℂ) -
      ((Real.sqrt (15 / (32 * Real.pi)) : ℝ) : ℂ) * ((ξ₂ 0 ^ 2 + ξ₂ 1 ^ 2 : ℝ) : ℂ)‖ ≤ _
    rw [← mul_sub, norm_mul]
    have hc_norm : ‖((Real.sqrt (15 / (32 * Real.pi)) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [hreal_norm, abs_of_nonneg (Real.sqrt_nonneg _)]; exact hc0_le1
    have h1 : ‖((ξ₁ 0 ^ 2 + ξ₁ 1 ^ 2 : ℝ) : ℂ) - ((ξ₂ 0 ^ 2 + ξ₂ 1 ^ 2 : ℝ) : ℂ)‖ ≤
        4 * ‖ξ₁ - ξ₂‖ := by
      rw [← Complex.ofReal_sub, hreal_norm]
      have hsplit : (ξ₁ 0 ^ 2 + ξ₁ 1 ^ 2) - (ξ₂ 0 ^ 2 + ξ₂ 1 ^ 2) =
          (ξ₁ 0 - ξ₂ 0) * (ξ₁ 0 + ξ₂ 0) + (ξ₁ 1 - ξ₂ 1) * (ξ₁ 1 + ξ₂ 1) := by ring
      rw [hsplit]
      have hsx : |ξ₁ 0 + ξ₂ 0| ≤ 2 := (abs_add_le _ _).trans (by linarith)
      have hsy : |ξ₁ 1 + ξ₂ 1| ≤ 2 := (abs_add_le _ _).trans (by linarith)
      calc |(ξ₁ 0 - ξ₂ 0) * (ξ₁ 0 + ξ₂ 0) + (ξ₁ 1 - ξ₂ 1) * (ξ₁ 1 + ξ₂ 1)|
          ≤ |ξ₁ 0 - ξ₂ 0| * |ξ₁ 0 + ξ₂ 0| + |ξ₁ 1 - ξ₂ 1| * |ξ₁ 1 + ξ₂ 1| := by
            simpa only [abs_mul] using abs_add_le ((ξ₁ 0 - ξ₂ 0) * (ξ₁ 0 + ξ₂ 0))
              ((ξ₁ 1 - ξ₂ 1) * (ξ₁ 1 + ξ₂ 1))
        _ ≤ ‖ξ₁ - ξ₂‖ * 2 + ‖ξ₁ - ξ₂‖ * 2 :=
            add_le_add (mul_le_mul hdx hsx (abs_nonneg _) (norm_nonneg _))
              (mul_le_mul hdy hsy (abs_nonneg _) (norm_nonneg _))
        _ = 4 * ‖ξ₁ - ξ₂‖ := by ring
    have hcoef : (4 : ℝ) ≤ 100 * (1 + ε⁻¹ ^ 2) := by linarith [sq_nonneg ε⁻¹]
    refine (mul_le_mul hc_norm h1 (norm_nonneg _) zero_le_one).trans ?_
    rw [one_mul]
    exact mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
  · -- m = 3
    change ‖(((1 / 2 : ℝ) * Real.sqrt (5 / (4 * Real.pi)) : ℝ) : ℂ) *
        ((1 - ξ₁ 2 : ℝ) : ℂ) * ζeq1 -
      (((1 / 2 : ℝ) * Real.sqrt (5 / (4 * Real.pi)) : ℝ) : ℂ) *
        ((1 - ξ₂ 2 : ℝ) : ℂ) * ζeq2‖ ≤ _
    simp only [mul_assoc]
    rw [← mul_sub, norm_mul]
    have hc_norm : ‖(((1 / 2 : ℝ) * Real.sqrt (5 / (4 * Real.pi)) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [hreal_norm, abs_of_nonneg (by positivity)]; linarith
    have h1 : ‖((1 - ξ₁ 2 : ℝ) : ℂ) - ((1 - ξ₂ 2 : ℝ) : ℂ)‖ ≤ 1 * ‖ξ₁ - ξ₂‖ := by
      rw [← Complex.ofReal_sub, hreal_norm, one_mul]
      have : (1 - ξ₁ 2) - (1 - ξ₂ 2) = -(ξ₁ 2 - ξ₂ 2) := by ring
      rw [this, abs_neg]; exact hdz
    have h2 : ‖((1 - ξ₂ 2 : ℝ) : ℂ)‖ ≤ 2 := by
      rw [hreal_norm, abs_of_pos (lt_of_lt_of_le hε h1mz2)]; linarith [(abs_le.mp hzz2).1]
    have hmid := hmul_diff ((1 - ξ₁ 2 : ℝ) : ℂ) ((1 - ξ₂ 2 : ℝ) : ℂ) ζeq1 ζeq2
      (by norm_num) (by norm_num) h2 hζeq_norm1 h1 hζeq_diff
    have hcoef : (1 : ℝ) * 2 + 2 * 2 ≤ 100 * (1 + ε⁻¹ ^ 2) := by linarith [sq_nonneg ε⁻¹]
    refine (mul_le_mul_of_nonneg_right hc_norm (norm_nonneg _)).trans ?_
    rw [one_mul, ← mul_assoc]
    exact hmid.trans (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _))
  · -- m = 4
    change ‖(((1 / 4 : ℝ) * Real.sqrt (5 / (4 * Real.pi)) : ℝ) : ℂ) *
        (((1 - ξ₁ 2) / (1 + ξ₁ 2) : ℝ) : ℂ) * ζeq1 ^ 2 -
      (((1 / 4 : ℝ) * Real.sqrt (5 / (4 * Real.pi)) : ℝ) : ℂ) *
        (((1 - ξ₂ 2) / (1 + ξ₂ 2) : ℝ) : ℂ) * ζeq2 ^ 2‖ ≤ _
    simp only [mul_assoc]
    rw [← mul_sub, norm_mul]
    have hc_norm : ‖(((1 / 4 : ℝ) * Real.sqrt (5 / (4 * Real.pi)) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [hreal_norm, abs_of_nonneg (by positivity)]; linarith
    have hrat_diff : ‖(((1 - ξ₁ 2) / (1 + ξ₁ 2) : ℝ) : ℂ) -
        (((1 - ξ₂ 2) / (1 + ξ₂ 2) : ℝ) : ℂ)‖ ≤ (2 * ε⁻¹ ^ 2) * ‖ξ₁ - ξ₂‖ := by
      rw [← Complex.ofReal_sub, hreal_norm]
      have hd1 : 0 < 1 + ξ₁ 2 := lt_of_lt_of_le hε h1pz1
      have hd2 : 0 < 1 + ξ₂ 2 := lt_of_lt_of_le hε h1pz2
      have hsub_eq : ((1 - ξ₁ 2) / (1 + ξ₁ 2)) - ((1 - ξ₂ 2) / (1 + ξ₂ 2)) =
          -2 * (ξ₁ 2 - ξ₂ 2) / ((1 + ξ₁ 2) * (1 + ξ₂ 2)) := by
        field_simp [hd1.ne', hd2.ne']; ring
      rw [hsub_eq, abs_div, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_pos (mul_pos hd1 hd2)]
      have hden_ge : ε ^ 2 ≤ (1 + ξ₁ 2) * (1 + ξ₂ 2) := by
        rw [sq]; exact mul_le_mul h1pz1 h1pz2 hε.le hd1.le
      calc 2 * |ξ₁ 2 - ξ₂ 2| / ((1 + ξ₁ 2) * (1 + ξ₂ 2))
          ≤ 2 * ‖ξ₁ - ξ₂‖ / (ε ^ 2) :=
            div_le_div₀ (by positivity) (by linarith) (sq_pos_of_pos hε) hden_ge
        _ = (2 * ε⁻¹ ^ 2) * ‖ξ₁ - ξ₂‖ := by rw [inv_pow]; ring
    have hrat_bound2 : ‖(((1 - ξ₂ 2) / (1 + ξ₂ 2) : ℝ) : ℂ)‖ ≤ 2 * ε⁻¹ := by
      rw [hreal_norm, abs_div, abs_of_pos (lt_of_lt_of_le hε h1mz2),
        abs_of_pos (lt_of_lt_of_le hε h1pz2)]
      calc (1 - ξ₂ 2) / (1 + ξ₂ 2) ≤ 2 / ε :=
            div_le_div₀ (by norm_num) (by linarith [(abs_le.mp hzz2).1]) hε h1pz2
        _ = 2 * ε⁻¹ := div_eq_mul_inv 2 ε
    have hsq_diff : ‖ζeq1 ^ 2 - ζeq2 ^ 2‖ ≤ 8 * ‖ξ₁ - ξ₂‖ := by
      have : ζeq1 ^ 2 - ζeq2 ^ 2 = (ζeq1 - ζeq2) * (ζeq1 + ζeq2) := by ring
      rw [this, norm_mul]
      have hsum_le : ‖ζeq1 + ζeq2‖ ≤ 4 := (norm_add_le _ _).trans (by linarith)
      calc ‖ζeq1 - ζeq2‖ * ‖ζeq1 + ζeq2‖ ≤ (2 * ‖ξ₁ - ξ₂‖) * 4 :=
            mul_le_mul hζeq_diff hsum_le (norm_nonneg _) (by positivity)
        _ = 8 * ‖ξ₁ - ξ₂‖ := by ring
    have hsq_norm1 : ‖ζeq1 ^ 2‖ ≤ 4 := by
      rw [norm_pow]; exact (pow_le_pow_left₀ (norm_nonneg _) hζeq_norm1 2).trans (by norm_num)
    have hmid := hmul_diff (((1 - ξ₁ 2) / (1 + ξ₁ 2) : ℝ) : ℂ)
      (((1 - ξ₂ 2) / (1 + ξ₂ 2) : ℝ) : ℂ) (ζeq1 ^ 2) (ζeq2 ^ 2)
      (by positivity) (by norm_num) hrat_bound2 hsq_norm1 hrat_diff hsq_diff
    have hcoef : (2 * ε⁻¹ ^ 2) * 4 + (2 * ε⁻¹) * 8 ≤ 100 * (1 + ε⁻¹ ^ 2) := by
      linarith [hinv_le, sq_nonneg ε⁻¹]
    refine (mul_le_mul_of_nonneg_right hc_norm (norm_nonneg _)).trans ?_
    rw [one_mul, ← mul_assoc]
    exact hmid.trans (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _))

/-! ### 4. Proper `ℂ`-Subspace Annihilator and 1D Monotone Change of Variables -/

lemma real_finset_sum_sq_le {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ s, a i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (a i) ^ 2 := by
  have hdiff : (s.card : ℝ) * ∑ i ∈ s, (a i) ^ 2 - (∑ i ∈ s, a i) ^ 2 =
      (1 / 2 : ℝ) * ∑ i ∈ s, ∑ j ∈ s, (a i - a j) ^ 2 := by
    have h1 : ∑ i ∈ s, ∑ j ∈ s, (a i - a j) ^ 2 =
        ∑ i ∈ s, ((s.card : ℝ) * (a i) ^ 2 - 2 * a i * (∑ j ∈ s, a j) + ∑ j ∈ s, (a j) ^ 2) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have : ∑ j ∈ s, (a i - a j) ^ 2 =
          ∑ j ∈ s, ((a i) ^ 2 - 2 * a i * a j + (a j) ^ 2) :=
        Finset.sum_congr rfl fun j _ => by ring
      rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        ← Finset.mul_sum]
      simp [nsmul_eq_mul]
    rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const]
    have h2 : ∑ x ∈ s, 2 * a x * ∑ j ∈ s, a j = 2 * (∑ i ∈ s, a i) ^ 2 := by
      have : ∑ x ∈ s, 2 * a x * ∑ j ∈ s, a j =
          2 * (∑ x ∈ s, a x * ∑ j ∈ s, a j) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
      rw [this, ← Finset.sum_mul]; ring
    rw [h2]; simp [nsmul_eq_mul]; ring
  have hnn : 0 ≤ (1 / 2 : ℝ) * ∑ i ∈ s, ∑ j ∈ s, (a i - a j) ^ 2 :=
    mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
  linarith

lemma ennnorm_add_sq_le (a b : ℂ) :
    (‖a + b‖₊ : ℝ≥0∞) ^ 2 ≤ 2 * ((‖a‖₊ : ℝ≥0∞) ^ 2 + (‖b‖₊ : ℝ≥0∞) ^ 2) := by
  have hreal : ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    have htri : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
    have hsq : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  rw [ennnorm_sq_eq_ofReal, ennnorm_sq_eq_ofReal, ennnorm_sq_eq_ofReal]
  have hrhs : (2 : ℝ≥0∞) * (ENNReal.ofReal (‖a‖ ^ 2) + ENNReal.ofReal (‖b‖ ^ 2)) =
      ENNReal.ofReal (2 * (‖a‖ ^ 2 + ‖b‖ ^ 2)) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    simp
  rw [hrhs]
  exact ENNReal.ofReal_le_ofReal hreal

lemma ennnorm_finset_sum_sq_le {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (‖∑ i ∈ s, f i‖₊ : ℝ≥0∞) ^ 2 ≤ (s.card : ℝ≥0∞) * ∑ i ∈ s, (‖f i‖₊ : ℝ≥0∞) ^ 2 := by
  have hreal : ‖∑ i ∈ s, f i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2 := by
    have htri : ‖∑ i ∈ s, f i‖ ≤ ∑ i ∈ s, ‖f i‖ := norm_sum_le s f
    have hsq : ‖∑ i ∈ s, f i‖ ^ 2 ≤ (∑ i ∈ s, ‖f i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    exact hsq.trans (real_finset_sum_sq_le s (fun i => ‖f i‖))
  rw [ennnorm_sq_eq_ofReal]
  have hrhs : (s.card : ℝ≥0∞) * (∑ i ∈ s, (‖f i‖₊ : ℝ≥0∞) ^ 2) =
      ENNReal.ofReal ((s.card : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
    congr 1
    exact Finset.sum_congr rfl fun i _ => ennnorm_sq_eq_ofReal (f i)
  rw [hrhs]
  exact ENNReal.ofReal_le_ofReal hreal

/-- Existence of a nonzero linear functional `n : Fin 5 → ℂ` vanishing on the finite-energy
subspace `{c : Fin 5 → ℂ | ∫⁻_{s ≥ v1_plus} s^{q_tilde} ‖∑_m c_m f_mode m s‖² ds < ⊤}`. -/
lemma exists_annihilator_of_mode_blowup
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    {g : LorentzianMetric 𝓘(ℝ, Vec4) M} {T : TimeOrientation g}
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold 𝓘(ℝ, Vec2) ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric 𝓘(ℝ, Vec2) S2}
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) {q_tilde : ℝ}
    (hblow : ∫⁻ s in Set.Ici H.v1_plus,
      ENNReal.ofReal (Real.rpow s q_tilde) *
        ∑ m : Fin 5, (‖H.f_mode m s‖₊ : ℝ≥0∞) ^ 2 = ⊤) :
    ∃ n : Fin 5 → ℂ, n ≠ 0 ∧
      ∀ c : Fin 5 → ℂ, ∑ m : Fin 5, n m * c m ≠ 0 →
        ∫⁻ s in Set.Ici H.v1_plus,
          ENNReal.ofReal (Real.rpow s q_tilde) *
            (‖∑ m : Fin 5, H.f_mode m s * c m‖₊ : ℝ≥0∞) ^ 2 = ⊤ := by
  let W : Submodule ℂ (EuclideanSpace ℂ (Fin 5)) :=
    { carrier := {c : EuclideanSpace ℂ (Fin 5) |
        ∫⁻ s in Set.Ici H.v1_plus,
          ENNReal.ofReal (Real.rpow s q_tilde) *
            (‖∑ m : Fin 5, H.f_mode m s * c m‖₊ : ℝ≥0∞) ^ 2 < ⊤}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        change ∫⁻ s in Set.Ici H.v1_plus,
          ENNReal.ofReal (Real.rpow s q_tilde) *
            (‖∑ m : Fin 5, H.f_mode m s * (a m + b m)‖₊ : ℝ≥0∞) ^ 2 < ⊤
        have hpt : ∀ s : ℝ,
            ENNReal.ofReal (Real.rpow s q_tilde) *
              (‖∑ m : Fin 5, H.f_mode m s * (a m + b m)‖₊ : ℝ≥0∞) ^ 2 ≤
            2 * (ENNReal.ofReal (Real.rpow s q_tilde) *
              (‖∑ m : Fin 5, H.f_mode m s * a m‖₊ : ℝ≥0∞) ^ 2) +
            2 * (ENNReal.ofReal (Real.rpow s q_tilde) *
              (‖∑ m : Fin 5, H.f_mode m s * b m‖₊ : ℝ≥0∞) ^ 2) := fun s => by
          have hsum_eq : (∑ m : Fin 5, H.f_mode m s * (a m + b m)) =
              (∑ m : Fin 5, H.f_mode m s * a m) + (∑ m : Fin 5, H.f_mode m s * b m) := by
            simp_rw [mul_add, Finset.sum_add_distrib]
          rw [hsum_eq]
          calc ENNReal.ofReal (Real.rpow s q_tilde) *
                (‖(∑ m : Fin 5, H.f_mode m s * a m) + (∑ m : Fin 5, H.f_mode m s * b m)‖₊ : ℝ≥0∞) ^ 2
              ≤ ENNReal.ofReal (Real.rpow s q_tilde) *
                  (2 * ((‖∑ m : Fin 5, H.f_mode m s * a m‖₊ : ℝ≥0∞) ^ 2 +
                    (‖∑ m : Fin 5, H.f_mode m s * b m‖₊ : ℝ≥0∞) ^ 2)) :=
                mul_le_mul_of_nonneg_left (ennnorm_add_sq_le _ _) zero_le
            _ = 2 * (ENNReal.ofReal (Real.rpow s q_tilde) *
                  (‖∑ m : Fin 5, H.f_mode m s * a m‖₊ : ℝ≥0∞) ^ 2) +
                2 * (ENNReal.ofReal (Real.rpow s q_tilde) *
                  (‖∑ m : Fin 5, H.f_mode m s * b m‖₊ : ℝ≥0∞) ^ 2) := by ring
        have hmeas_a : AEMeasurable
            (fun s => (2 : ℝ≥0∞) * (ENNReal.ofReal (Real.rpow s q_tilde) *
              (‖∑ m : Fin 5, H.f_mode m s * a m‖₊ : ℝ≥0∞) ^ 2))
            (volume.restrict (Set.Ici H.v1_plus)) :=
          ((measurable_ofReal_rpow_const q_tilde).aemeasurable.mul
            (aemeasurable_coe_nnnorm_sq (Finset.aestronglyMeasurable_fun_sum Finset.univ fun m _ =>
              (H.hf_mode_meas m).mul_const (a m)))).const_mul 2
        have hle : (∫⁻ s in Set.Ici H.v1_plus,
            ENNReal.ofReal (Real.rpow s q_tilde) *
              (‖∑ m : Fin 5, H.f_mode m s * (a m + b m)‖₊ : ℝ≥0∞) ^ 2) ≤
            2 * (∫⁻ s in Set.Ici H.v1_plus,
              ENNReal.ofReal (Real.rpow s q_tilde) *
                (‖∑ m : Fin 5, H.f_mode m s * a m‖₊ : ℝ≥0∞) ^ 2) +
            2 * (∫⁻ s in Set.Ici H.v1_plus,
              ENNReal.ofReal (Real.rpow s q_tilde) *
                (‖∑ m : Fin 5, H.f_mode m s * b m‖₊ : ℝ≥0∞) ^ 2) := by
          refine (lintegral_mono hpt).trans ?_
          rw [lintegral_add_left' hmeas_a]
          exact add_le_add (lintegral_const_mul_le_of_ne_top (by norm_num) _) (lintegral_const_mul_le_of_ne_top (by norm_num) _)
        exact lt_of_le_of_lt hle
          (ENNReal.add_lt_top.mpr
            ⟨ENNReal.mul_lt_top (by norm_num) ha, ENNReal.mul_lt_top (by norm_num) hb⟩)
      smul_mem' := fun r c hc => by
        change ∫⁻ s in Set.Ici H.v1_plus,
          ENNReal.ofReal (Real.rpow s q_tilde) *
            (‖∑ m : Fin 5, H.f_mode m s * (r * c m)‖₊ : ℝ≥0∞) ^ 2 < ⊤
        have hpt : ∀ s : ℝ,
            ENNReal.ofReal (Real.rpow s q_tilde) *
              (‖∑ m : Fin 5, H.f_mode m s * (r * c m)‖₊ : ℝ≥0∞) ^ 2 ≤
            ((‖r‖₊ : ℝ≥0∞) ^ 2) * (ENNReal.ofReal (Real.rpow s q_tilde) *
              (‖∑ m : Fin 5, H.f_mode m s * c m‖₊ : ℝ≥0∞) ^ 2) := fun s => by
          have hfactor : (∑ m : Fin 5, H.f_mode m s * (r * c m)) =
              r * ∑ m : Fin 5, H.f_mode m s * c m := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
          rw [hfactor, nnnorm_mul, ENNReal.coe_mul, mul_pow]
          exact le_of_eq (by ring)
        have hle := (lintegral_mono (μ := volume.restrict (Set.Ici H.v1_plus)) hpt).trans (lintegral_const_mul_le_of_ne_top ((ENNReal.pow_lt_top ENNReal.coe_lt_top).ne) _)
        exact lt_of_le_of_lt hle
          (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) hc) }
  have hW_ne_top : W ≠ ⊤ := by
    intro htop
    have hall : ∀ m : Fin 5,
        ∫⁻ s in Set.Ici H.v1_plus,
          ENNReal.ofReal (Real.rpow s q_tilde) * (‖H.f_mode m s‖₊ : ℝ≥0∞) ^ 2 < ⊤ := by
      intro m
      have hmem : EuclideanSpace.single m (1 : ℂ) ∈ W := htop ▸ Submodule.mem_top
      have hcongr : (fun s => ENNReal.ofReal (Real.rpow s q_tilde) *
          (‖H.f_mode m s‖₊ : ℝ≥0∞) ^ 2) =
          (fun s => ENNReal.ofReal (Real.rpow s q_tilde) *
            (‖∑ k : Fin 5, H.f_mode k s * (EuclideanSpace.single m (1 : ℂ)) k‖₊ : ℝ≥0∞) ^ 2) := by
        funext s
        congr 2
        rw [Finset.sum_eq_single m]
        · simp
        · intro k _ hkm; simp [EuclideanSpace.single, hkm]
        · intro hm; exact absurd (Finset.mem_univ m) hm
      rw [hcongr]
      exact hmem
    have hwt : AEMeasurable (fun s : ℝ => ENNReal.ofReal (Real.rpow s q_tilde))
        (volume.restrict (Set.Ici H.v1_plus)) :=
      (measurable_ofReal_rpow_const q_tilde).aemeasurable
    have hsum_lt : (∫⁻ s in Set.Ici H.v1_plus,
        ENNReal.ofReal (Real.rpow s q_tilde) *
          ∑ m : Fin 5, (‖H.f_mode m s‖₊ : ℝ≥0∞) ^ 2) < ⊤ := by
      have heq : (∫⁻ s in Set.Ici H.v1_plus,
          ENNReal.ofReal (Real.rpow s q_tilde) *
            ∑ m : Fin 5, (‖H.f_mode m s‖₊ : ℝ≥0∞) ^ 2) =
          ∑ m : Fin 5, ∫⁻ s in Set.Ici H.v1_plus,
            ENNReal.ofReal (Real.rpow s q_tilde) * (‖H.f_mode m s‖₊ : ℝ≥0∞) ^ 2 := by
        simp_rw [Finset.mul_sum]
        exact lintegral_finsetSum' Finset.univ fun m _ =>
          hwt.mul (aemeasurable_coe_nnnorm_sq (H.hf_mode_meas m))
      rw [heq]
      exact ENNReal.sum_lt_top.mpr fun m _ => hall m
    exact hsum_lt.ne hblow
  have horth_ne_bot : Wᗮ ≠ ⊥ := by
    have : CompleteSpace W := FiniteDimensional.complete ℂ W
    intro hbot
    exact hW_ne_top ((Submodule.orthogonal_eq_bot_iff (K := W)).mp hbot)
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne_bot
  let n : Fin 5 → ℂ := fun m => starRingEnd ℂ (w m)
  have hn_ne : n ≠ 0 := by
    intro hn0
    apply hw_ne
    ext m
    have : starRingEnd ℂ (w m) = 0 := congrFun hn0 m
    simpa using congrArg (starRingEnd ℂ) this
  refine ⟨n, hn_ne, fun c hc_ne => ?_⟩
  by_contra hnot_top
  let c_euc : EuclideanSpace ℂ (Fin 5) := WithLp.toLp 2 c
  have hc_mem : c_euc ∈ W := lt_top_iff_ne_top.mpr hnot_top
  have hinner : inner ℂ w c_euc = 0 := (Submodule.mem_orthogonal' W w).mp hw_mem c_euc hc_mem
  rw [PiLp.inner_apply] at hinner
  have hsum0 : ∑ m : Fin 5, n m * c m = 0 := by
    simpa [n, c_euc, mul_comm] using hinner
  exact hc_ne hsum0

/-- 1D monotone `C¹` change of variables `s = H.v_plus u_bar ϑ` on `[U₁, ∞)`. -/
lemma lintegral_v_plus_tail
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    {g : LorentzianMetric 𝓘(ℝ, Vec4) M} {T : TimeOrientation g}
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold 𝓘(ℝ, Vec2) ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric 𝓘(ℝ, Vec2) S2}
    (H : SphericalSpin2CauchyHorizon4 g T h_S2)
    {ϑ : S2} {c_v c_lin : ℝ} (hc_v : 0 < c_v) (hc_lin : 0 < c_lin)
    (hderiv_ge : ∀ u_bar ≥ H.u_bar0, c_v ≤ deriv (fun s => H.v_plus s ϑ) u_bar)
    (hlin_ge : ∀ u_bar ≥ H.u_bar0, c_lin * u_bar ≤ H.v_plus u_bar ϑ)
    {U₁ : ℝ} (hU₁ : H.u_bar0 ≤ U₁) (G : ℝ → ℝ≥0∞) :
    ∫⁻ s in Set.Ici (H.v_plus U₁ ϑ), G s =
      ∫⁻ u_bar in Set.Ici U₁,
        ENNReal.ofReal (deriv (fun τ => H.v_plus τ ϑ) u_bar) * G (H.v_plus u_bar ϑ) := by
  let f : ℝ → ℝ := fun s => H.v_plus s ϑ
  have hf_c1 : ContDiffOn ℝ 1 f (Set.Ici U₁) :=
    (H.hv_plus_c1 ϑ).mono (Set.Ici_subset_Ici.mpr hU₁)
  have hf_diff_Ioi : ∀ x ∈ Set.Ioi U₁, HasDerivWithinAt f (deriv f x) (Set.Ioi U₁) x := by
    intro x hx
    have hmem_nhds : Set.Ici U₁ ∈ 𝓝 x := Ici_mem_nhds hx
    have hdiffAt : DifferentiableAt ℝ f x :=
      ((hf_c1 x (le_of_lt hx)).differentiableWithinAt one_ne_zero).differentiableAt hmem_nhds
    exact hdiffAt.hasDerivAt.hasDerivWithinAt
  have hf_strictMono : StrictMonoOn f (Set.Ici U₁) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici U₁) hf_c1.continuousOn fun x hx => ?_
    rw [interior_Ici] at hx
    exact lt_of_lt_of_le hc_v (hderiv_ge x (le_trans hU₁ (le_of_lt hx)))
  have himg : f '' Set.Ioi U₁ = Set.Ioi (f U₁) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hf_strictMono (le_rfl) (le_of_lt hx) hx
    · intro hy
      let X_hi : ℝ := max (U₁ + 1) ((y + 1) / c_lin)
      have hU_lt_X : U₁ < X_hi := lt_of_lt_of_le (lt_add_one U₁) (le_max_left _ _)
      have hy_le_fX : y ≤ f X_hi := by
        have hX_ge : H.u_bar0 ≤ X_hi := le_trans hU₁ (le_of_lt hU_lt_X)
        have h1 : (y + 1) / c_lin ≤ X_hi := le_max_right _ _
        have h2 : y + 1 ≤ X_hi * c_lin := (div_le_iff₀ hc_lin).mp h1
        linarith [hlin_ge X_hi hX_ge]
      have hmem : y ∈ Set.Icc (f U₁) (f X_hi) := ⟨le_of_lt hy, hy_le_fX⟩
      obtain ⟨x, hx_Icc, hfx⟩ := intermediate_value_Icc (le_of_lt hU_lt_X)
        (hf_c1.continuousOn.mono (Set.Icc_subset_Ici_self)) hmem
      have hx_gt : U₁ < x := lt_of_le_of_ne hx_Icc.1 fun heq => by
        rw [← heq] at hfx; exact hy.ne hfx
      exact ⟨x, hx_gt, hfx⟩
  rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici,
    ← Measure.restrict_congr_set (Ioi_ae_eq_Ici (a := U₁))]
  change ∫⁻ s in Set.Ioi (f U₁), G s = _
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hf_diff_Ioi
    (hf_strictMono.injOn.mono Set.Ioi_subset_Ici_self)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hd_pos : 0 < deriv f x := lt_of_lt_of_le hc_v (hderiv_ge x (le_trans hU₁ (le_of_lt hx)))
  rw [abs_of_pos hd_pos]

/-! ### 5. Main Pointwise `S²` Spin-`2` Weyl Extraction Theorem (Part 1a) -/

/-- **Part 1a (`ae_pointwise_weyl_blowup`)**: There exists `q_tilde ∈ (0, H.q_exp]` such that for
every `u ∈ (H.u_min, H.u_f)` and `metricVolumeMeasure h_S2`-a.e. `ϑ ∈ S2`, the `u̲^{q_tilde}`-weighted
`L²(du̲)` integral of `H.f_CH i u · ϑ` diverges (`= ⊤`) on every chart `i` containing `ϑ`. -/
theorem ae_pointwise_weyl_blowup
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold 𝓘(ℝ, Vec4) ∞ M]
    {g : LorentzianMetric 𝓘(ℝ, Vec4) M} {T : TimeOrientation g}
    {S2 : Type*} [TopologicalSpace S2] [T2Space S2] [SecondCountableTopology S2]
    [ConnectedSpace S2] [CompactSpace S2] [ChartedSpace Vec2 S2] [IsManifold 𝓘(ℝ, Vec2) ∞ S2]
    [MeasurableSpace S2] [BorelSpace S2]
    {h_S2 : PseudoRiemannianMetric 𝓘(ℝ, Vec2) S2}
    (H : SphericalSpin2CauchyHorizon4 g T h_S2) :
    ∃ q_tilde ∈ Set.Ioc (0 : ℝ) H.q_exp,
      ∀ u ∈ Set.Ioo H.u_min H.u_f,
        ∀ᵐ ϑ ∂(ManifoldDivergence.metricVolumeMeasure h_S2),
          ∀ i : Fin H.k_charts, ϑ ∈ (H.e_chart i).source →
            ∫⁻ u_bar in Set.Ici H.u_bar0,
              ENNReal.ofReal (Real.rpow u_bar q_tilde) *
                (‖H.f_CH i u u_bar ϑ‖₊ : ℝ≥0∞) ^ 2 = ⊤ := by
  obtain ⟨q_tilde, hq_tilde_mem, hmode_blow, hmode_sub_fin⟩ := exists_intermediate_q_tilde H
  obtain ⟨n, hn_ne, hann⟩ := exists_annihilator_of_mode_blowup H hmode_blow
  obtain ⟨hbad_meas, hbad_zero⟩ := badSphereSet_measure_zero H hn_ne
  obtain ⟨c_v, C_v, c_lin, C_lin, C_Φ, C_jac,
    hc_v, hcv_le, hc_lin, hclin_le, hC_Φ, hC_jac,
    hpt_bounds, hΦ_inf_null, hjac_pull⟩ := H.hproj_bounds
  refine ⟨q_tilde, hq_tilde_mem, fun u hu => ?_⟩
  let μ_S2 : Measure S2 := ManifoldDivergence.metricVolumeMeasure h_S2
  let μ_u : Measure ℝ := volume.restrict (Set.Ici H.u_bar0)
  let μ_v : Measure ℝ := volume.restrict (Set.Ici H.v1_plus)
  have : SFinite μ_u := inferInstance
  have : SFinite μ_v := inferInstance
  have : IsFiniteMeasure μ_S2 := ManifoldDivergence.isFiniteMeasure_metricVolumeMeasure h_S2
  -- 1. Null-set avoidance for `Φ_inf ⁻¹' badSphereSet H n`:
  have hΦ_good : ∀ᵐ ϑ ∂μ_S2, H.Φ_inf ϑ ∉ badSphereSet H n :=
    compl_mem_ae_iff.mpr (hΦ_inf_null _ hbad_meas hbad_zero)
  -- 2. Pullback finiteness for `R_gamma (v_plus u_bar ϑ) (ϑ_eq u_bar ϑ)`:
  let R_mk : ℝ × S2 → ℂ := H.hR_gamma_meas.mk H.R_gamma.uncurry
  have hR_mk_meas : Measurable R_mk := H.hR_gamma_meas.stronglyMeasurable_mk.measurable
  have hR_diff_zero : (μ_v.prod μ_S2) {q : ℝ × S2 | H.R_gamma.uncurry q ≠ R_mk q} = 0 :=
    ae_iff.mp H.hR_gamma_meas.ae_eq_mk
  obtain ⟨N_R, hNR_sub, hNR_meas, hNR_zero⟩ := exists_measurable_superset_of_null hR_diff_zero
  let projMap : ℝ × S2 → ℝ × S2 := fun p => (H.v_plus p.1 p.2, H.ϑ_eq p.1 p.2)
  have hprojMap_meas : Measurable projMap := H.hproj_meas
  let g_null : ℝ × S2 → ℝ≥0∞ := N_R.indicator (fun _ => ⊤)
  have hg_null_meas : Measurable g_null := measurable_const.indicator hNR_meas
  have hg_null_pull : ∫⁻ p, (g_null ∘ projMap) p ∂(μ_u.prod μ_S2) = 0 := by
    have hle := hjac_pull g_null hg_null_meas
    have hrhs : ∫⁻ q, g_null q ∂(μ_v.prod μ_S2) = 0 := by
      simp [g_null, lintegral_indicator hNR_meas, hNR_zero]
    rw [hrhs, mul_zero] at hle
    exact nonpos_iff_eq_zero.mp hle
  have hR_ae_eq_slice : ∀ᵐ ϑ ∂μ_S2,
      ∀ᵐ u_bar ∂μ_u, H.R_gamma (H.v_plus u_bar ϑ) (H.ϑ_eq u_bar ϑ) = R_mk (projMap (u_bar, ϑ)) := by
    have hsymm : ∫⁻ ϑ, (∫⁻ u_bar, (g_null ∘ projMap) (u_bar, ϑ) ∂μ_u) ∂μ_S2 = 0 := by
      rw [← lintegral_prod_symm (g_null ∘ projMap) (hg_null_meas.comp hprojMap_meas).aemeasurable]
      exact hg_null_pull
    have houter_meas : Measurable (fun ϑ => ∫⁻ u_bar, (g_null ∘ projMap) (u_bar, ϑ) ∂μ_u) :=
      (hg_null_meas.comp hprojMap_meas).lintegral_prod_left'
    have hae0 : ∀ᵐ ϑ ∂μ_S2, (∫⁻ u_bar, (g_null ∘ projMap) (u_bar, ϑ) ∂μ_u) = 0 :=
      (lintegral_eq_zero_iff houter_meas).mp hsymm
    filter_upwards [hae0] with ϑ hϑ0
    have hinner_meas : Measurable (fun u_bar => (g_null ∘ projMap) (u_bar, ϑ)) :=
      (hg_null_meas.comp hprojMap_meas).comp (measurable_id.prodMk measurable_const)
    filter_upwards [(lintegral_eq_zero_iff hinner_meas).mp hϑ0] with u_bar hub0
    by_contra hneq
    have hmem : projMap (u_bar, ϑ) ∈ N_R := hNR_sub hneq
    simp [g_null, Function.comp_apply, Set.indicator_of_mem hmem] at hub0
  let g_R : ℝ × S2 → ℝ≥0∞ := fun q =>
    ENNReal.ofReal (Real.rpow q.1 H.q_exp) * (‖R_mk q‖₊ : ℝ≥0∞) ^ 2
  have hg_R_meas : Measurable g_R :=
    ((measurable_ofReal_rpow_const H.q_exp).comp measurable_fst).mul
      (measurable_coe_nnnorm_sq hR_mk_meas)
  have hg_R_fin : ∫⁻ p, (g_R ∘ projMap) p ∂(μ_u.prod μ_S2) < ⊤ := by
    refine lt_of_le_of_lt (hjac_pull g_R hg_R_meas) ?_
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    have hcongr : ∫⁻ q, g_R q ∂(μ_v.prod μ_S2) =
        ∫⁻ q, ENNReal.ofReal (Real.rpow q.1 H.q_exp) * (‖H.R_gamma q.1 q.2‖₊ : ℝ≥0∞) ^ 2
          ∂(μ_v.prod μ_S2) := by
      refine lintegral_congr_ae ?_
      filter_upwards [H.hR_gamma_meas.ae_eq_mk] with q hq
      change ENNReal.ofReal (Real.rpow q.1 H.q_exp) * (‖R_mk q‖₊ : ℝ≥0∞) ^ 2 = _
      have hq' : H.R_gamma q.1 q.2 = R_mk q := hq
      rw [hq']
    rw [hcongr]
    exact H.hR_gamma_l2
  have hR_mk_fin_slice : ∀ᵐ ϑ ∂μ_S2,
      ∫⁻ u_bar in Set.Ici H.u_bar0,
        ENNReal.ofReal (Real.rpow u_bar q_tilde) *
          (‖R_mk (projMap (u_bar, ϑ))‖₊ : ℝ≥0∞) ^ 2 < ⊤ := by
    have hsymm : ∫⁻ ϑ, (∫⁻ u_bar, (g_R ∘ projMap) (u_bar, ϑ) ∂μ_u) ∂μ_S2 < ⊤ := by
      rw [← lintegral_prod_symm (g_R ∘ projMap) (hg_R_meas.comp hprojMap_meas).aemeasurable]
      exact hg_R_fin
    have houter_meas : Measurable (fun ϑ => ∫⁻ u_bar, (g_R ∘ projMap) (u_bar, ϑ) ∂μ_u) :=
      (hg_R_meas.comp hprojMap_meas).lintegral_prod_left'
    filter_upwards [ae_lt_top houter_meas hsymm.ne] with ϑ hϑ_lt
    let C_scale : ℝ := Real.rpow c_lin (-H.q_exp)
    have hC_pos : 0 < C_scale := Real.rpow_pos_of_pos hc_lin _
    have hle_scale : (∫⁻ u_bar in Set.Ici H.u_bar0,
        ENNReal.ofReal (Real.rpow u_bar q_tilde) *
          (‖R_mk (projMap (u_bar, ϑ))‖₊ : ℝ≥0∞) ^ 2) ≤
        ENNReal.ofReal C_scale * (∫⁻ u_bar, (g_R ∘ projMap) (u_bar, ϑ) ∂μ_u) := by
      refine (lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ici).mpr
        (Filter.Eventually.of_forall fun u_bar hub => ?_))).trans
        (lintegral_const_mul_le_of_ne_top ENNReal.ofReal_ne_top _)
      have hub1 : (1 : ℝ) ≤ u_bar := le_trans H.hu_bar0_ge1 hub
      have hub_pos : 0 < u_bar := lt_of_lt_of_le zero_lt_one hub1
      have hv_ge : c_lin * u_bar ≤ H.v_plus u_bar ϑ := (hpt_bounds u_bar hub ϑ).2.2.1
      have hpow1 : Real.rpow u_bar q_tilde ≤ Real.rpow u_bar H.q_exp :=
        Real.rpow_le_rpow_of_exponent_le hub1 hq_tilde_mem.2
      have hpow2 : Real.rpow u_bar H.q_exp =
          C_scale * Real.rpow (c_lin * u_bar) H.q_exp := by
        dsimp [C_scale]
        simp only [← Real.rpow_eq_pow]
        have hm := Real.mul_rpow hc_lin.le hub_pos.le (z := H.q_exp)
        simp only [← Real.rpow_eq_pow] at hm
        rw [hm, ← mul_assoc]; simp only [Real.rpow_eq_pow]; rw [← Real.rpow_add hc_lin, neg_add_cancel, Real.rpow_zero, one_mul]
      have hpow3 : Real.rpow (c_lin * u_bar) H.q_exp ≤
          Real.rpow (H.v_plus u_bar ϑ) H.q_exp :=
        Real.rpow_le_rpow (mul_nonneg hc_lin.le hub_pos.le) hv_ge H.hq_pos.le
      have htot : Real.rpow u_bar q_tilde ≤
          C_scale * Real.rpow (H.v_plus u_bar ϑ) H.q_exp := by
        nlinarith [hpow1, hpow2, hpow3]
      change _ ≤ ENNReal.ofReal C_scale *
        (ENNReal.ofReal (Real.rpow (H.v_plus u_bar ϑ) H.q_exp) *
          (‖R_mk (projMap (u_bar, ϑ))‖₊ : ℝ≥0∞) ^ 2)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        ((ENNReal.ofReal_le_ofReal htot).trans
          (le_of_eq (ENNReal.ofReal_mul hC_pos.le))) zero_le
    exact lt_of_le_of_lt hle_scale (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hϑ_lt)
  -- 3. Chartwise `E_bianchi` finiteness for all `i : Fin H.k_charts`:
  have hbianchi_all : ∀ i : Fin H.k_charts,
      ∃ (c_tr : ℝ) (E_bianchi : ℝ → S2 → ℝ),
        0 < c_tr ∧
        Measurable E_bianchi.uncurry ∧
        (∀ᵐ ϑ ∂μ_S2,
          ∫⁻ u_bar in Set.Ici H.u_bar0,
            ENNReal.ofReal (Real.rpow u_bar q_tilde) *
              ENNReal.ofReal ((E_bianchi u_bar ϑ) ^ 2) < ⊤) ∧
        (∀ u_bar ≥ H.u_bar0, ∀ ϑ ∈ (H.e_chart i).source,
          |(H.ι_S2 (H.ϑ_eq u_bar ϑ)) 2| < 1 →
          0 ≤ E_bianchi u_bar ϑ ∧
          ‖(∑ m : Fin 5,
              H.f_mode m (H.v_plus u_bar ϑ) *
                spin2SphericalHarmonicL2 m (H.ι_S2 (H.ϑ_eq u_bar ϑ))) +
            H.R_gamma (H.v_plus u_bar ϑ) (H.ϑ_eq u_bar ϑ)‖ ≤
            c_tr⁻¹ * ‖H.f_CH i u u_bar ϑ‖ + E_bianchi u_bar ϑ) := by
    intro i
    obtain ⟨c_tr, E_b, hc_tr, hEb_meas, hEb_l2, hEb_pt⟩ := H.hf_CH_bianchi i u hu
    refine ⟨c_tr, E_b, hc_tr, hEb_meas, ?_, hEb_pt⟩
    let g_E : ℝ × S2 → ℝ≥0∞ := fun p =>
      ENNReal.ofReal (Real.rpow p.1 H.q_exp) * ENNReal.ofReal ((E_b p.1 p.2) ^ 2)
    have hg_E_meas : Measurable g_E :=
      ((measurable_ofReal_rpow_const H.q_exp).comp measurable_fst).mul
        (ENNReal.continuous_ofReal.measurable.comp (hEb_meas.pow_const 2))
    have hsymm : ∫⁻ ϑ, (∫⁻ u_bar, g_E (u_bar, ϑ) ∂μ_u) ∂μ_S2 < ⊤ := by
      rw [← lintegral_prod_symm g_E hg_E_meas.aemeasurable]
      exact hEb_l2
    filter_upwards [ae_lt_top hg_E_meas.lintegral_prod_left' hsymm.ne] with ϑ hϑ_lt
    refine lt_of_le_of_lt ?_ hϑ_lt
    refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ici).mpr
      (Filter.Eventually.of_forall fun u_bar hub => ?_))
    have hub1 : (1 : ℝ) ≤ u_bar := le_trans H.hu_bar0_ge1 hub
    exact mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le hub1 hq_tilde_mem.2)) zero_le
  choose c_tr E_b hc_tr hEb_meas_all hEb_ae hEb_pt using hbianchi_all
  have hEb_all_ae : ∀ᵐ ϑ ∂μ_S2, ∀ i : Fin H.k_charts,
      ∫⁻ u_bar in Set.Ici H.u_bar0,
        ENNReal.ofReal (Real.rpow u_bar q_tilde) *
          ENNReal.ofReal ((E_b i u_bar ϑ) ^ 2) < ⊤ :=
    eventually_all.mpr hEb_ae
  -- 4. Pointwise assembly at every good `ϑ`:
  filter_upwards [hΦ_good, hR_ae_eq_slice, hR_mk_fin_slice, hEb_all_ae]
    with ϑ hϑ_good hϑ_R_eq hϑ_R_fin hϑ_E i hϑ_src
  have hS2_mem : ∀ y : S2, H.ι_S2 y ∈ Metric.sphere (0 : Vec3) 1 := fun y => by
    rw [← H.hS2_round.2.2.1]; exact Set.mem_range_self y
  have hz_inf_lt : |(H.ι_S2 (H.Φ_inf ϑ)) 2| < 1 :=
    lt_of_not_ge fun hge => hϑ_good (Or.inl hge)
  have hsum_inf_ne :
      ∑ m : Fin 5, n m * spin2SphericalHarmonicL2 m (H.ι_S2 (H.Φ_inf ϑ)) ≠ 0 :=
    fun h0 => hϑ_good (Or.inr h0)
  have hA_blow_v :
      ∫⁻ s in Set.Ici H.v1_plus,
        ENNReal.ofReal (Real.rpow s q_tilde) *
          (‖∑ m : Fin 5, H.f_mode m s *
            spin2SphericalHarmonicL2 m (H.ι_S2 (H.Φ_inf ϑ))‖₊ : ℝ≥0∞) ^ 2 = ⊤ :=
    hann (fun m => spin2SphericalHarmonicL2 m (H.ι_S2 (H.Φ_inf ϑ))) hsum_inf_ne
  let ε_ϑ : ℝ := (1 - |(H.ι_S2 (H.Φ_inf ϑ)) 2|) / 2
  have hε_pos : 0 < ε_ϑ := by dsimp [ε_ϑ]; linarith
  let U₁ : ℝ := max H.u_bar0 (Real.rpow (C_Φ / ε_ϑ) (H.δ_ang⁻¹) + 1)
  have hU₁_ge : H.u_bar0 ≤ U₁ := le_max_left _ _
  have hU₁_pos : 0 < U₁ := lt_of_lt_of_le zero_lt_one (le_trans H.hu_bar0_ge1 hU₁_ge)
  have hbelt_tail : ∀ u_bar ≥ U₁,
      |(H.ι_S2 (H.ϑ_eq u_bar ϑ)) 2| ≤ 1 - ε_ϑ := by
    intro u_bar hub
    have hub0 : H.u_bar0 ≤ u_bar := le_trans hU₁_ge hub
    have hdist := (hpt_bounds u_bar hub0 ϑ).2.2.2.2
    have hU_gt : Real.rpow (C_Φ / ε_ϑ) (H.δ_ang⁻¹) < u_bar := by
      have : Real.rpow (C_Φ / ε_ϑ) (H.δ_ang⁻¹) + 1 ≤ u_bar :=
        le_trans (le_max_right _ _) hub
      linarith
    have hrpow_gt : C_Φ / ε_ϑ < Real.rpow u_bar H.δ_ang := by
      have hpos_rat : 0 ≤ C_Φ / ε_ϑ := div_nonneg hC_Φ.le hε_pos.le
      have hmul := Real.rpow_mul hpos_rat (H.δ_ang⁻¹) H.δ_ang
      simp only [← Real.rpow_eq_pow] at hmul
      calc C_Φ / ε_ϑ = Real.rpow (Real.rpow (C_Φ / ε_ϑ) (H.δ_ang⁻¹)) H.δ_ang := by
            rw [← hmul, inv_mul_cancel₀ H.hδ_ang_pos.ne']
            simp [Real.rpow_eq_pow]
        _ < Real.rpow u_bar H.δ_ang :=
            Real.rpow_lt_rpow (Real.rpow_nonneg hpos_rat _) hU_gt H.hδ_ang_pos
    have hdecay_le : C_Φ * Real.rpow u_bar (-H.δ_ang) ≤ ε_ϑ := by
      have hub_nn : 0 ≤ u_bar := le_trans zero_le_one (le_trans H.hu_bar0_ge1 hub0)
      have hneg := Real.rpow_neg hub_nn H.δ_ang
      simp only [← Real.rpow_eq_pow] at hneg
      rw [hneg]
      have hpos_rp : 0 < Real.rpow u_bar H.δ_ang :=
        Real.rpow_pos_of_pos (lt_of_lt_of_le hU₁_pos hub) _
      rw [← div_eq_mul_inv, div_le_iff₀ hpos_rp]
      have := (div_lt_iff₀ hε_pos).mp hrpow_gt
      linarith
    have hcoord := (vec3_coord_sub_le_norm (H.ι_S2 (H.ϑ_eq u_bar ϑ))
      (H.ι_S2 (H.Φ_inf ϑ)) 2).trans (hdist.trans hdecay_le)
    have htri : |(H.ι_S2 (H.ϑ_eq u_bar ϑ)) 2| ≤
        |(H.ι_S2 (H.Φ_inf ϑ)) 2| +
          |(H.ι_S2 (H.ϑ_eq u_bar ϑ)) 2 - (H.ι_S2 (H.Φ_inf ϑ)) 2| := by
      have := abs_add_le ((H.ι_S2 (H.Φ_inf ϑ)) 2)
        ((H.ι_S2 (H.ϑ_eq u_bar ϑ)) 2 - (H.ι_S2 (H.Φ_inf ϑ)) 2)
      simpa using this
    dsimp [ε_ϑ] at hcoord ⊢
    linarith
  -- 4a. Show the `s ≥ v_plus U₁ ϑ` tail of `A_v(s)` still diverges (`= ⊤`):
  let Y_inf : Fin 5 → ℂ := fun m => spin2SphericalHarmonicL2 m (H.ι_S2 (H.Φ_inf ϑ))
  let gA_v : ℝ → ℝ≥0∞ := fun s =>
    ENNReal.ofReal (Real.rpow s q_tilde) *
      (‖∑ m : Fin 5, H.f_mode m s * Y_inf m‖₊ : ℝ≥0∞) ^ 2
  have hvU₁_ge : H.v1_plus ≤ H.v_plus U₁ ϑ := by
    have hmono : MonotoneOn (fun s => H.v_plus s ϑ) (Set.Ici H.u_bar0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici H.u_bar0)
        (H.hv_plus_c1 ϑ).continuousOn
        ((H.hv_plus_c1 ϑ).differentiableOn one_ne_zero |>.mono interior_subset) fun x hx => ?_
      rw [interior_Ici] at hx
      exact le_trans hc_v.le (hpt_bounds x (le_of_lt hx) ϑ).1
    exact le_trans (H.hv_plus_init ϑ) (hmono le_rfl hU₁_ge hU₁_ge)
  have hA_tail_v : ∫⁻ s in Set.Ici (H.v_plus U₁ ϑ), gA_v s = ⊤ := by
    have hsplit_set : Set.Ici H.v1_plus =
        Set.Ico H.v1_plus (H.v_plus U₁ ϑ) ∪ Set.Ici (H.v_plus U₁ ϑ) :=
      (Set.Ico_union_Ici_eq_Ici hvU₁_ge).symm
    have hdisj : Disjoint (Set.Ico H.v1_plus (H.v_plus U₁ ϑ)) (Set.Ici (H.v_plus U₁ ϑ)) :=
      Set.disjoint_left.mpr fun _ hx₁ hx₂ => not_le_of_gt hx₁.2 hx₂
    have hprefix_lt : ∫⁻ s in Set.Ico H.v1_plus (H.v_plus U₁ ϑ), gA_v s < ⊤ := by
      let M_Y_sum : ℝ≥0∞ := ∑ k : Fin 5, (‖Y_inf k‖₊ : ℝ≥0∞) ^ 2
      let M_Y : ℝ≥0∞ := 5 * M_Y_sum
      have hMY_lt : M_Y < ⊤ :=
        ENNReal.mul_lt_top (by norm_num)
          (ENNReal.sum_lt_top.mpr fun m _ => ENNReal.pow_lt_top ENNReal.coe_lt_top)
      let M_w : ℝ≥0∞ := ENNReal.ofReal (Real.rpow (H.v_plus U₁ ϑ) q_tilde)
      have hle_ico : (∫⁻ s in Set.Ico H.v1_plus (H.v_plus U₁ ϑ), gA_v s) ≤
          ∫⁻ s in Set.Ico H.v1_plus (H.v_plus U₁ ϑ),
            (M_w * M_Y) * ∑ m : Fin 5, (‖H.f_mode m s‖₊ : ℝ≥0∞) ^ 2 := by
        refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ico).mpr
          (Filter.Eventually.of_forall fun s hs => ?_))
        have hs_nonneg : 0 ≤ s := le_trans zero_le_one (le_trans H.hv1_plus_ge1 hs.1)
        have hw_le : ENNReal.ofReal (Real.rpow s q_tilde) ≤ M_w :=
          ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hs_nonneg hs.2.le hq_tilde_mem.1.le)
        have hcs : (‖∑ m : Fin 5, H.f_mode m s * Y_inf m‖₊ : ℝ≥0∞) ^ 2 ≤
            M_Y * ∑ m : Fin 5, (‖H.f_mode m s‖₊ : ℝ≥0∞) ^ 2 := by
          calc (‖∑ m : Fin 5, H.f_mode m s * Y_inf m‖₊ : ℝ≥0∞) ^ 2
              ≤ 5 * ∑ m : Fin 5, (‖H.f_mode m s * Y_inf m‖₊ : ℝ≥0∞) ^ 2 := by
                simpa using ennnorm_finset_sum_sq_le Finset.univ (fun m => H.f_mode m s * Y_inf m)
            _ ≤ 5 * ∑ m : Fin 5, (‖H.f_mode m s‖₊ : ℝ≥0∞) ^ 2 * M_Y_sum := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => ?_) zero_le
                rw [nnnorm_mul, ENNReal.coe_mul, mul_pow]
                exact mul_le_mul_of_nonneg_left
                  (Finset.single_le_sum (f := fun k : Fin 5 => (‖Y_inf k‖₊ : ℝ≥0∞) ^ 2) (fun _ _ => zero_le) (Finset.mem_univ m)) zero_le
            _ = M_Y * ∑ m : Fin 5, (‖H.f_mode m s‖₊ : ℝ≥0∞) ^ 2 := by
                dsimp [M_Y]; rw [← Finset.sum_mul]; ring
        calc gA_v s ≤ M_w * (M_Y * ∑ m : Fin 5, (‖H.f_mode m s‖₊ : ℝ≥0∞) ^ 2) :=
              mul_le_mul hw_le hcs zero_le zero_le
          _ = (M_w * M_Y) * ∑ m : Fin 5, (‖H.f_mode m s‖₊ : ℝ≥0∞) ^ 2 := (mul_assoc _ _ _).symm
      refine lt_of_le_of_lt
        (hle_ico.trans ((lintegral_mono_set Set.Ico_subset_Ici_self).trans
          (lintegral_const_mul_le_of_ne_top ((ENNReal.mul_lt_top ENNReal.ofReal_lt_top hMY_lt).ne) _))) ?_
      rw [lintegral_finsetSum' Finset.univ fun m _ =>
        aemeasurable_coe_nnnorm_sq (H.hf_mode_meas m)]
      exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hMY_lt)
        (ENNReal.sum_lt_top.mpr fun m _ => H.hf_mode_l2 m)
    have hunion_eq : ∫⁻ s in Set.Ici H.v1_plus, gA_v s =
        (∫⁻ s in Set.Ico H.v1_plus (H.v_plus U₁ ϑ), gA_v s) +
          (∫⁻ s in Set.Ici (H.v_plus U₁ ϑ), gA_v s) := by
      conv_lhs => rw [hsplit_set]
      exact lintegral_union measurableSet_Ici hdisj
    rw [hA_blow_v] at hunion_eq
    by_contra hne_top
    have hsum_lt : (∫⁻ s in Set.Ico H.v1_plus (H.v_plus U₁ ϑ), gA_v s) +
        (∫⁻ s in Set.Ici (H.v_plus U₁ ϑ), gA_v s) < ⊤ :=
      ENNReal.add_lt_top.mpr ⟨hprefix_lt, lt_top_iff_ne_top.mpr hne_top⟩
    exact hsum_lt.ne hunion_eq.symm
  -- 4b. Change variables `s = v_plus u_bar ϑ` to get `u_bar^{q_tilde}` blow-up of `A(u_bar)` on `Ici U₁`:
  have hA_tail_u :
      ∫⁻ u_bar in Set.Ici U₁,
        ENNReal.ofReal (Real.rpow u_bar q_tilde) *
          (‖∑ m : Fin 5, H.f_mode m (H.v_plus u_bar ϑ) * Y_inf m‖₊ : ℝ≥0∞) ^ 2 = ⊤ := by
    have hcov := lintegral_v_plus_tail H hc_v hc_lin
      (fun ub hub => (hpt_bounds ub hub ϑ).1)
      (fun ub hub => (hpt_bounds ub hub ϑ).2.2.1) hU₁_ge gA_v
    rw [hA_tail_v] at hcov
    let K_up : ℝ≥0∞ := ENNReal.ofReal (C_v * Real.rpow C_lin q_tilde)
    have hK_lt : K_up < ⊤ := ENNReal.ofReal_lt_top
    have hle_ae : ∀ᵐ u_bar ∂(volume.restrict (Set.Ici U₁)),
        ENNReal.ofReal (deriv (fun τ => H.v_plus τ ϑ) u_bar) * gA_v (H.v_plus u_bar ϑ) ≤
          K_up * (ENNReal.ofReal (Real.rpow u_bar q_tilde) *
            (‖∑ m : Fin 5, H.f_mode m (H.v_plus u_bar ϑ) * Y_inf m‖₊ : ℝ≥0∞) ^ 2) := by
      rw [ae_restrict_iff' measurableSet_Ici]
      refine Filter.Eventually.of_forall fun u_bar hub => ?_
      have hub0 : H.u_bar0 ≤ u_bar := le_trans hU₁_ge hub
      have hub_pos : 0 < u_bar := lt_of_lt_of_le hU₁_pos hub
      have hd_le : deriv (fun τ => H.v_plus τ ϑ) u_bar ≤ C_v := (hpt_bounds u_bar hub0 ϑ).2.1
      have hv_le : H.v_plus u_bar ϑ ≤ C_lin * u_bar := (hpt_bounds u_bar hub0 ϑ).2.2.2.1
      have hv_nonneg : 0 ≤ H.v_plus u_bar ϑ :=
        le_trans (mul_nonneg hc_lin.le hub_pos.le) (hpt_bounds u_bar hub0 ϑ).2.2.1
      have hC_lin_pos : 0 < C_lin := lt_of_lt_of_le hc_lin hclin_le
      have hC_v_pos : 0 < C_v := lt_of_lt_of_le hc_v hcv_le
      have hrp_le : Real.rpow (H.v_plus u_bar ϑ) q_tilde ≤
          Real.rpow C_lin q_tilde * Real.rpow u_bar q_tilde := by
        have hm := Real.mul_rpow hC_lin_pos.le hub_pos.le (z := q_tilde)
        simp only [← Real.rpow_eq_pow] at hm
        rw [← hm]
        exact Real.rpow_le_rpow hv_nonneg hv_le hq_tilde_mem.1.le
      have hd_nn : 0 ≤ deriv (fun τ => H.v_plus τ ϑ) u_bar :=
        le_trans hc_v.le (hpt_bounds u_bar hub0 ϑ).1
      have hprod_real : deriv (fun τ => H.v_plus τ ϑ) u_bar *
          Real.rpow (H.v_plus u_bar ϑ) q_tilde ≤
          (C_v * Real.rpow C_lin q_tilde) * Real.rpow u_bar q_tilde := by
        calc deriv (fun τ => H.v_plus τ ϑ) u_bar * Real.rpow (H.v_plus u_bar ϑ) q_tilde
            ≤ C_v * (Real.rpow C_lin q_tilde * Real.rpow u_bar q_tilde) :=
              mul_le_mul hd_le hrp_le (Real.rpow_nonneg hv_nonneg _) hC_v_pos.le
          _ = (C_v * Real.rpow C_lin q_tilde) * Real.rpow u_bar q_tilde := (mul_assoc _ _ _).symm
      dsimp [gA_v, K_up]
      rw [← mul_assoc, ← ENNReal.ofReal_mul hd_nn, ← mul_assoc,
        ← ENNReal.ofReal_mul (mul_nonneg hC_v_pos.le (Real.rpow_nonneg hC_lin_pos.le _))]
      exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hprod_real) zero_le
    have htop_le : (⊤ : ℝ≥0∞) ≤ K_up * ∫⁻ u_bar in Set.Ici U₁,
        ENNReal.ofReal (Real.rpow u_bar q_tilde) *
          (‖∑ m : Fin 5, H.f_mode m (H.v_plus u_bar ϑ) * Y_inf m‖₊ : ℝ≥0∞) ^ 2 := by
      rw [hcov]
      exact (lintegral_mono_ae hle_ae).trans (lintegral_const_mul_le_of_ne_top hK_lt.ne _)
    rw [top_le_iff] at htop_le
    by_contra hnot_top
    have : K_up * ∫⁻ u_bar in Set.Ici U₁,
        ENNReal.ofReal (Real.rpow u_bar q_tilde) *
          (‖∑ m : Fin 5, H.f_mode m (H.v_plus u_bar ϑ) * Y_inf m‖₊ : ℝ≥0∞) ^ 2 < ⊤ :=
      ENNReal.mul_lt_top hK_lt (lt_top_iff_ne_top.mpr hnot_top)
    exact this.ne htop_le
  -- 4c. Bound the angular Lipschitz error `Δ(u_bar)` on `Ici U₁`:
  obtain ⟨L_lip, hL_pos, hL_belt⟩ := spin2SphericalHarmonicL2_lipschitzOn_belt hε_pos
  have hΔ_fin :
      ∫⁻ u_bar in Set.Ici U₁,
        ENNReal.ofReal (Real.rpow u_bar q_tilde) *
          (‖∑ m : Fin 5, H.f_mode m (H.v_plus u_bar ϑ) *
            (spin2SphericalHarmonicL2 m (H.ι_S2 (H.ϑ_eq u_bar ϑ)) - Y_inf m)‖₊ : ℝ≥0∞) ^ 2 < ⊤ := by
    let p_sub : ℝ := q_tilde - 2 * H.δ_ang
    let C_lin_p : ℝ := max (Real.rpow c_lin (-p_sub)) (Real.rpow C_lin (-p_sub))
    have hC_lin_pos : 0 < C_lin := lt_of_lt_of_le hc_lin hclin_le
    let K_Δ : ℝ≥0∞ := ENNReal.ofReal (5 * (L_lip * C_Φ) ^ 2 * C_lin_p * c_v⁻¹)
    let g_sub_v : ℝ → ℝ≥0∞ := fun s =>
      ENNReal.ofReal (Real.rpow s p_sub) *
        ∑ m : Fin 5, (‖H.f_mode m s‖₊ : ℝ≥0∞) ^ 2
    have hcov_sub := lintegral_v_plus_tail H hc_v hc_lin
      (fun ub hub => (hpt_bounds ub hub ϑ).1)
      (fun ub hub => (hpt_bounds ub hub ϑ).2.2.1) hU₁_ge g_sub_v
    have hsub_tail_lt : ∫⁻ s in Set.Ici (H.v_plus U₁ ϑ), g_sub_v s < ⊤ :=
      lt_of_le_of_lt (lintegral_mono_set (Set.Ici_subset_Ici.mpr hvU₁_ge)) hmode_sub_fin
    have hle_ae : ∀ᵐ u_bar ∂(volume.restrict (Set.Ici U₁)),
        ENNReal.ofReal (Real.rpow u_bar q_tilde) *
          (‖∑ m : Fin 5, H.f_mode m (H.v_plus u_bar ϑ) *
            (spin2SphericalHarmonicL2 m (H.ι_S2 (H.ϑ_eq u_bar ϑ)) - Y_inf m)‖₊ : ℝ≥0∞) ^ 2 ≤
          K_Δ * (ENNReal.ofReal (deriv (fun τ => H.v_plus τ ϑ) u_bar) *
            g_sub_v (H.v_plus u_bar ϑ)) := by
      rw [ae_restrict_iff' measurableSet_Ici]
      refine Filter.Eventually.of_forall fun u_bar hub => ?_
      have hub0 : H.u_bar0 ≤ u_bar := le_trans hU₁_ge hub
      have hub_pos : 0 < u_bar := lt_of_lt_of_le hU₁_pos hub
      have hbelt_u := hbelt_tail u_bar hub
      have hbelt_inf : |(H.ι_S2 (H.Φ_inf ϑ)) 2| ≤ 1 - ε_ϑ := by dsimp [ε_ϑ]; linarith
      have hdist := (hpt_bounds u_bar hub0 ϑ).2.2.2.2
      have hsum_sq : (‖∑ m : Fin 5, H.f_mode m (H.v_plus u_bar ϑ) *
            (spin2SphericalHarmonicL2 m (H.ι_S2 (H.ϑ_eq u_bar ϑ)) - Y_inf m)‖₊ : ℝ≥0∞) ^ 2 ≤
          ENNReal.ofReal (5 * (L_lip * C_Φ) ^ 2 * Real.rpow u_bar (-2 * H.δ_ang)) *
            ∑ m : Fin 5, (‖H.f_mode m (H.v_plus u_bar ϑ)‖₊ : ℝ≥0∞) ^ 2 := by
        have hlip_m : ∀ m : Fin 5,
            ‖spin2SphericalHarmonicL2 m (H.ι_S2 (H.ϑ_eq u_bar ϑ)) - Y_inf m‖ ≤
              (L_lip * C_Φ) * Real.rpow u_bar (-H.δ_ang) := fun m => by
          calc ‖spin2SphericalHarmonicL2 m (H.ι_S2 (H.ϑ_eq u_bar ϑ)) - Y_inf m‖
              ≤ L_lip * ‖H.ι_S2 (H.ϑ_eq u_bar ϑ) - H.ι_S2 (H.Φ_inf ϑ)‖ :=
                hL_belt m _ _ (hS2_mem _) (hS2_mem _) hbelt_u hbelt_inf
            _ ≤ L_lip * (C_Φ * Real.rpow u_bar (-H.δ_ang)) :=
                mul_le_mul_of_nonneg_left hdist hL_pos.le
            _ = (L_lip * C_Φ) * Real.rpow u_bar (-H.δ_ang) := (mul_assoc _ _ _).symm
        calc (‖∑ m : Fin 5, H.f_mode m (H.v_plus u_bar ϑ) *
              (spin2SphericalHarmonicL2 m (H.ι_S2 (H.ϑ_eq u_bar ϑ)) - Y_inf m)‖₊ : ℝ≥0∞) ^ 2
            ≤ 5 * ∑ m : Fin 5, (‖H.f_mode m (H.v_plus u_bar ϑ) *
                (spin2SphericalHarmonicL2 m (H.ι_S2 (H.ϑ_eq u_bar ϑ)) - Y_inf m)‖₊ : ℝ≥0∞) ^ 2 := by
              simpa using ennnorm_finset_sum_sq_le Finset.univ fun m =>
                H.f_mode m (H.v_plus u_bar ϑ) *
                  (spin2SphericalHarmonicL2 m (H.ι_S2 (H.ϑ_eq u_bar ϑ)) - Y_inf m)
          _ ≤ 5 * ∑ m : Fin 5,
                (‖H.f_mode m (H.v_plus u_bar ϑ)‖₊ : ℝ≥0∞) ^ 2 *
                  ENNReal.ofReal ((L_lip * C_Φ) ^ 2 * Real.rpow u_bar (-2 * H.δ_ang)) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => ?_) zero_le
              rw [nnnorm_mul, ENNReal.coe_mul, mul_pow]
              refine mul_le_mul_of_nonneg_left ?_ zero_le
              rw [ennnorm_sq_eq_ofReal]
              refine ENNReal.ofReal_le_ofReal ?_
              have hsq := pow_le_pow_left₀ (norm_nonneg _) (hlip_m m) 2
              rw [mul_pow] at hsq
              have hr2 : (Real.rpow u_bar (-H.δ_ang)) ^ 2 = Real.rpow u_bar (-2 * H.δ_ang) := by
                have hm := Real.rpow_mul hub_pos.le (-H.δ_ang) 2
                simp only [← Real.rpow_eq_pow] at hm
                have h2 : Real.rpow (Real.rpow u_bar (-H.δ_ang)) (2 : ℝ) =
                    (Real.rpow u_bar (-H.δ_ang)) ^ 2 := Real.rpow_two _
                rw [← h2, ← hm]; ring_nf
              rwa [hr2] at hsq
          _ = ENNReal.ofReal (5 * (L_lip * C_Φ) ^ 2 * Real.rpow u_bar (-2 * H.δ_ang)) *
                ∑ m : Fin 5, (‖H.f_mode m (H.v_plus u_bar ϑ)‖₊ : ℝ≥0∞) ^ 2 := by
              rw [← Finset.sum_mul]
              have h5 : (5 : ℝ≥0∞) = ENNReal.ofReal 5 := by norm_num
              conv_lhs => rw [h5]
              rw [mul_comm (∑ m : Fin 5, _) _, ← mul_assoc,
                ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 5)]
              congr 2; ring
      have hp_comp : Real.rpow u_bar p_sub ≤
          C_lin_p * Real.rpow (H.v_plus u_bar ϑ) p_sub := by
        have hv_ge : c_lin * u_bar ≤ H.v_plus u_bar ϑ := (hpt_bounds u_bar hub0 ϑ).2.2.1
        have hv_le : H.v_plus u_bar ϑ ≤ C_lin * u_bar := (hpt_bounds u_bar hub0 ϑ).2.2.2.1
        have hv_pos : 0 < H.v_plus u_bar ϑ := lt_of_lt_of_le (mul_pos hc_lin hub_pos) hv_ge
        by_cases hp_nn : 0 ≤ p_sub
        · have h1 : Real.rpow (c_lin * u_bar) p_sub ≤ Real.rpow (H.v_plus u_bar ϑ) p_sub :=
            Real.rpow_le_rpow (mul_nonneg hc_lin.le hub_pos.le) hv_ge hp_nn
          have hm := Real.mul_rpow hc_lin.le hub_pos.le (z := p_sub)
          simp only [← Real.rpow_eq_pow] at hm
          have h2 : Real.rpow u_bar p_sub =
              Real.rpow c_lin (-p_sub) * Real.rpow (c_lin * u_bar) p_sub := by
            rw [hm, ← mul_assoc]; simp only [Real.rpow_eq_pow]; rw [← Real.rpow_add hc_lin, neg_add_cancel, Real.rpow_zero, one_mul]
          calc Real.rpow u_bar p_sub
              ≤ Real.rpow c_lin (-p_sub) * Real.rpow (H.v_plus u_bar ϑ) p_sub := by
                rw [h2]; exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hc_lin.le _)
            _ ≤ C_lin_p * Real.rpow (H.v_plus u_bar ϑ) p_sub :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hv_pos.le _)
        · push Not at hp_nn
          have h1 : Real.rpow (C_lin * u_bar) p_sub ≤ Real.rpow (H.v_plus u_bar ϑ) p_sub :=
            Real.rpow_le_rpow_of_nonpos hv_pos hv_le hp_nn.le
          have hm := Real.mul_rpow hC_lin_pos.le hub_pos.le (z := p_sub)
          simp only [← Real.rpow_eq_pow] at hm
          have h2 : Real.rpow u_bar p_sub =
              Real.rpow C_lin (-p_sub) * Real.rpow (C_lin * u_bar) p_sub := by
            rw [hm, ← mul_assoc]; simp only [Real.rpow_eq_pow]; rw [← Real.rpow_add hC_lin_pos, neg_add_cancel, Real.rpow_zero, one_mul]
          calc Real.rpow u_bar p_sub
              ≤ Real.rpow C_lin (-p_sub) * Real.rpow (H.v_plus u_bar ϑ) p_sub := by
                rw [h2]; exact mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hC_lin_pos.le _)
            _ ≤ C_lin_p * Real.rpow (H.v_plus u_bar ϑ) p_sub :=
                mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hv_pos.le _)
      have hd_ge : 1 ≤ c_v⁻¹ * deriv (fun τ => H.v_plus τ ϑ) u_bar := by
        rw [← inv_mul_cancel₀ hc_v.ne']
        exact mul_le_mul_of_nonneg_left (hpt_bounds u_bar hub0 ϑ).1 (inv_nonneg.mpr hc_v.le)
      have hw_combine : Real.rpow u_bar q_tilde *
          (5 * (L_lip * C_Φ) ^ 2 * Real.rpow u_bar (-2 * H.δ_ang)) ≤
          (5 * (L_lip * C_Φ) ^ 2 * C_lin_p * c_v⁻¹) *
            (deriv (fun τ => H.v_plus τ ϑ) u_bar * Real.rpow (H.v_plus u_bar ϑ) p_sub) := by
        have hexp : Real.rpow u_bar q_tilde * Real.rpow u_bar (-2 * H.δ_ang) =
            Real.rpow u_bar p_sub := by
          simp only [Real.rpow_eq_pow]; rw [← Real.rpow_add hub_pos]; dsimp [p_sub]; ring_nf
        have hCp_nn : 0 ≤ C_lin_p :=
          le_trans (Real.rpow_nonneg hc_lin.le _) (le_max_left _ _)
        have hv_pos : 0 < H.v_plus u_bar ϑ :=
          lt_of_lt_of_le (mul_pos hc_lin hub_pos) (hpt_bounds u_bar hub0 ϑ).2.2.1
        calc Real.rpow u_bar q_tilde *
              (5 * (L_lip * C_Φ) ^ 2 * Real.rpow u_bar (-2 * H.δ_ang))
            = 5 * (L_lip * C_Φ) ^ 2 *
                (Real.rpow u_bar q_tilde * Real.rpow u_bar (-2 * H.δ_ang)) := by ring
          _ = 5 * (L_lip * C_Φ) ^ 2 * Real.rpow u_bar p_sub := by rw [hexp]
          _ ≤ 5 * (L_lip * C_Φ) ^ 2 *
                (C_lin_p * Real.rpow (H.v_plus u_bar ϑ) p_sub) :=
              mul_le_mul_of_nonneg_left hp_comp (by positivity)
          _ ≤ 5 * (L_lip * C_Φ) ^ 2 *
                (C_lin_p * Real.rpow (H.v_plus u_bar ϑ) p_sub) *
                (c_v⁻¹ * deriv (fun τ => H.v_plus τ ϑ) u_bar) :=
              le_mul_of_one_le_right (mul_nonneg (by positivity) (mul_nonneg hCp_nn (Real.rpow_nonneg hv_pos.le _))) hd_ge
          _ = (5 * (L_lip * C_Φ) ^ 2 * C_lin_p * c_v⁻¹) *
                (deriv (fun τ => H.v_plus τ ϑ) u_bar * Real.rpow (H.v_plus u_bar ϑ) p_sub) := by
              ring
      calc ENNReal.ofReal (Real.rpow u_bar q_tilde) *
            (‖∑ m : Fin 5, H.f_mode m (H.v_plus u_bar ϑ) *
              (spin2SphericalHarmonicL2 m (H.ι_S2 (H.ϑ_eq u_bar ϑ)) - Y_inf m)‖₊ : ℝ≥0∞) ^ 2
          ≤ ENNReal.ofReal (Real.rpow u_bar q_tilde) *
              (ENNReal.ofReal (5 * (L_lip * C_Φ) ^ 2 * Real.rpow u_bar (-2 * H.δ_ang)) *
                ∑ m : Fin 5, (‖H.f_mode m (H.v_plus u_bar ϑ)‖₊ : ℝ≥0∞) ^ 2) :=
            mul_le_mul_of_nonneg_left hsum_sq zero_le
        _ = ENNReal.ofReal (Real.rpow u_bar q_tilde *
              (5 * (L_lip * C_Φ) ^ 2 * Real.rpow u_bar (-2 * H.δ_ang))) *
              ∑ m : Fin 5, (‖H.f_mode m (H.v_plus u_bar ϑ)‖₊ : ℝ≥0∞) ^ 2 := by
            rw [← mul_assoc]
            congr 1
            exact (ENNReal.ofReal_mul (Real.rpow_nonneg hub_pos.le _)).symm
        _ ≤ ENNReal.ofReal ((5 * (L_lip * C_Φ) ^ 2 * C_lin_p * c_v⁻¹) *
              (deriv (fun τ => H.v_plus τ ϑ) u_bar * Real.rpow (H.v_plus u_bar ϑ) p_sub)) *
              ∑ m : Fin 5, (‖H.f_mode m (H.v_plus u_bar ϑ)‖₊ : ℝ≥0∞) ^ 2 :=
            mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hw_combine) zero_le
        _ = K_Δ * (ENNReal.ofReal (deriv (fun τ => H.v_plus τ ϑ) u_bar) *
              g_sub_v (H.v_plus u_bar ϑ)) := by
            have hd_nn : 0 ≤ deriv (fun τ => H.v_plus τ ϑ) u_bar :=
              le_trans hc_v.le (hpt_bounds u_bar hub0 ϑ).1
            have hCp_nn : 0 ≤ C_lin_p :=
              le_trans (Real.rpow_nonneg hc_lin.le _) (le_max_left _ _)
            dsimp [K_Δ, g_sub_v]
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hd_nn]
            ring
    refine lt_of_le_of_lt ((lintegral_mono_ae hle_ae).trans
      (lintegral_const_mul_le_of_ne_top ENNReal.ofReal_ne_top _)) ?_
    rw [← hcov_sub]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hsub_tail_lt
  -- 4d. Triangle inequality combining `hf_CH_bianchi`, `E_b`, `R_mk`, and `Δ`:
  have hfCH_c1 : ContDiffOn ℝ 1 (fun s => H.f_CH i u s ϑ) (Set.Ici H.u_bar0) :=
    (H.hf_CH_regularity_and_riemann i u hu).1 ϑ hϑ_src |>.1
  have hϑ_R_eq_tail : ∀ᵐ u_bar ∂(volume.restrict (Set.Ici U₁)),
      H.R_gamma (H.v_plus u_bar ϑ) (H.ϑ_eq u_bar ϑ) = R_mk (projMap (u_bar, ϑ)) :=
    ae_mono (Measure.restrict_mono (Set.Ici_subset_Ici.mpr hU₁_ge) le_rfl) hϑ_R_eq
  let term_f : ℝ → ℝ≥0∞ := fun u_bar =>
    ENNReal.ofReal (4 * (c_tr i)⁻¹ ^ 2) *
      (ENNReal.ofReal (Real.rpow u_bar q_tilde) * (‖H.f_CH i u u_bar ϑ‖₊ : ℝ≥0∞) ^ 2)
  let term_E : ℝ → ℝ≥0∞ := fun u_bar =>
    4 * (ENNReal.ofReal (Real.rpow u_bar q_tilde) * ENNReal.ofReal ((E_b i u_bar ϑ) ^ 2))
  let term_R : ℝ → ℝ≥0∞ := fun u_bar =>
    4 * (ENNReal.ofReal (Real.rpow u_bar q_tilde) * (‖R_mk (projMap (u_bar, ϑ))‖₊ : ℝ≥0∞) ^ 2)
  let term_Δ : ℝ → ℝ≥0∞ := fun u_bar =>
    4 * (ENNReal.ofReal (Real.rpow u_bar q_tilde) *
      (‖∑ m : Fin 5, H.f_mode m (H.v_plus u_bar ϑ) *
        (spin2SphericalHarmonicL2 m (H.ι_S2 (H.ϑ_eq u_bar ϑ)) - Y_inf m)‖₊ : ℝ≥0∞) ^ 2)
  have hle_four : ∀ᵐ u_bar ∂(volume.restrict (Set.Ici U₁)),
      ENNReal.ofReal (Real.rpow u_bar q_tilde) *
        (‖∑ m : Fin 5, H.f_mode m (H.v_plus u_bar ϑ) * Y_inf m‖₊ : ℝ≥0∞) ^ 2 ≤
      term_f u_bar + (term_E u_bar + (term_R u_bar + term_Δ u_bar)) := by
    filter_upwards [hϑ_R_eq_tail, (ae_restrict_iff' measurableSet_Ici).mpr
      (Filter.Eventually.of_forall fun _ h => h)] with u_bar hReq hub
    have hub0 : H.u_bar0 ≤ u_bar := le_trans hU₁_ge hub
    have hub_pos : 0 < u_bar := lt_of_lt_of_le hU₁_pos hub
    have hz_lt1 : |(H.ι_S2 (H.ϑ_eq u_bar ϑ)) 2| < 1 :=
      lt_of_le_of_lt (hbelt_tail u_bar hub) (by linarith)
    obtain ⟨hEb_nn, hbianchi_u⟩ := hEb_pt i u_bar hub0 ϑ hϑ_src hz_lt1
    let A := ∑ m : Fin 5, H.f_mode m (H.v_plus u_bar ϑ) * Y_inf m
    let Δ := ∑ m : Fin 5, H.f_mode m (H.v_plus u_bar ϑ) *
      (spin2SphericalHarmonicL2 m (H.ι_S2 (H.ϑ_eq u_bar ϑ)) - Y_inf m)
    let R := R_mk (projMap (u_bar, ϑ))
    have hA_eq : A = ((A + Δ) + R) - Δ - R := by ring
    have hAD_eq : A + Δ = ∑ m : Fin 5,
        H.f_mode m (H.v_plus u_bar ϑ) *
          spin2SphericalHarmonicL2 m (H.ι_S2 (H.ϑ_eq u_bar ϑ)) := by
      dsimp [A, Δ]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => by ring
    have htri : ‖A‖ ≤ (c_tr i)⁻¹ * ‖H.f_CH i u u_bar ϑ‖ + E_b i u_bar ϑ + ‖R‖ + ‖Δ‖ := by
      rw [hReq] at hbianchi_u
      calc ‖A‖ = ‖((A + Δ) + R) - Δ - R‖ := by rw [← hA_eq]
        _ ≤ ‖((A + Δ) + R) - Δ‖ + ‖R‖ := norm_sub_le _ _
        _ ≤ (‖(A + Δ) + R‖ + ‖Δ‖) + ‖R‖ := add_le_add (norm_sub_le _ _) le_rfl
        _ ≤ ((c_tr i)⁻¹ * ‖H.f_CH i u u_bar ϑ‖ + E_b i u_bar ϑ) + ‖R‖ + ‖Δ‖ := by
            rw [hAD_eq]; linarith [hbianchi_u]
    have hsq4 : ‖A‖ ^ 2 ≤ 4 * ((c_tr i)⁻¹ ^ 2 * ‖H.f_CH i u u_bar ϑ‖ ^ 2 +
        (E_b i u_bar ϑ) ^ 2 + ‖R‖ ^ 2 + ‖Δ‖ ^ 2) := by
      let b1 := (c_tr i)⁻¹ * ‖H.f_CH i u u_bar ϑ‖
      let b2 := E_b i u_bar ϑ
      let b3 := ‖R‖
      let b4 := ‖Δ‖
      have h1 : ‖A‖ ^ 2 ≤ (b1 + b2 + b3 + b4) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have h2 : (b1 + b2 + b3 + b4) ^ 2 ≤ 4 * (b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + b4 ^ 2) := by
        nlinarith [sq_nonneg (b1 - b2), sq_nonneg (b1 - b3), sq_nonneg (b1 - b4),
          sq_nonneg (b2 - b3), sq_nonneg (b2 - b4), sq_nonneg (b3 - b4)]
      have hb1_sq : b1 ^ 2 = (c_tr i)⁻¹ ^ 2 * ‖H.f_CH i u u_bar ϑ‖ ^ 2 := mul_pow _ _ 2
      linarith
    dsimp [term_f, term_E, term_R, term_Δ]
    rw [ennnorm_sq_eq_ofReal A, ennnorm_sq_eq_ofReal (H.f_CH i u u_bar ϑ),
      ennnorm_sq_eq_ofReal R, ennnorm_sq_eq_ofReal Δ]
    have hw_nn : 0 ≤ Real.rpow u_bar q_tilde := Real.rpow_nonneg hub_pos.le _
    have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
    have hlhs : ENNReal.ofReal (Real.rpow u_bar q_tilde) * ENNReal.ofReal (‖A‖ ^ 2) =
        ENNReal.ofReal (Real.rpow u_bar q_tilde * ‖A‖ ^ 2) :=
      (ENNReal.ofReal_mul hw_nn).symm
    have ht1 : ENNReal.ofReal (4 * (c_tr i)⁻¹ ^ 2) *
        (ENNReal.ofReal (Real.rpow u_bar q_tilde) * ENNReal.ofReal (‖H.f_CH i u u_bar ϑ‖ ^ 2)) =
        ENNReal.ofReal (4 * (c_tr i)⁻¹ ^ 2 * (Real.rpow u_bar q_tilde * ‖H.f_CH i u u_bar ϑ‖ ^ 2)) := by
      rw [← ENNReal.ofReal_mul hw_nn, ← ENNReal.ofReal_mul (by positivity)]
    have ht2 : (4 : ℝ≥0∞) *
        (ENNReal.ofReal (Real.rpow u_bar q_tilde) * ENNReal.ofReal ((E_b i u_bar ϑ) ^ 2)) =
        ENNReal.ofReal (4 * (Real.rpow u_bar q_tilde * (E_b i u_bar ϑ) ^ 2)) := by
      rw [h4, ← ENNReal.ofReal_mul hw_nn, ← ENNReal.ofReal_mul (by norm_num)]
    have ht3 : (4 : ℝ≥0∞) *
        (ENNReal.ofReal (Real.rpow u_bar q_tilde) * ENNReal.ofReal (‖R‖ ^ 2)) =
        ENNReal.ofReal (4 * (Real.rpow u_bar q_tilde * ‖R‖ ^ 2)) := by
      rw [h4, ← ENNReal.ofReal_mul hw_nn, ← ENNReal.ofReal_mul (by norm_num)]
    have ht4 : (4 : ℝ≥0∞) *
        (ENNReal.ofReal (Real.rpow u_bar q_tilde) * ENNReal.ofReal (‖Δ‖ ^ 2)) =
        ENNReal.ofReal (4 * (Real.rpow u_bar q_tilde * ‖Δ‖ ^ 2)) := by
      rw [h4, ← ENNReal.ofReal_mul hw_nn, ← ENNReal.ofReal_mul (by norm_num)]
    simp only [Real.rpow_eq_pow] at hlhs ht1 ht2 ht3 ht4 ⊢
    rw [hlhs, ht1, ht2, ht3, ht4,
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    have hmul_sq : u_bar ^ q_tilde * ‖A‖ ^ 2 ≤
        4 * (c_tr i)⁻¹ ^ 2 * (u_bar ^ q_tilde * ‖H.f_CH i u u_bar ϑ‖ ^ 2) +
          (4 * (u_bar ^ q_tilde * (E_b i u_bar ϑ) ^ 2) +
            (4 * (u_bar ^ q_tilde * ‖R‖ ^ 2) + 4 * (u_bar ^ q_tilde * ‖Δ‖ ^ 2))) := by
      have h1 : u_bar ^ q_tilde * ‖A‖ ^ 2 ≤
          u_bar ^ q_tilde * (4 * ((c_tr i)⁻¹ ^ 2 * ‖H.f_CH i u u_bar ϑ‖ ^ 2 +
            (E_b i u_bar ϑ) ^ 2 + ‖R‖ ^ 2 + ‖Δ‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hsq4 (by simpa only [Real.rpow_eq_pow] using hw_nn)
      linarith
    exact ENNReal.ofReal_le_ofReal hmul_sq
  have hmf : AEMeasurable term_f (volume.restrict (Set.Ici U₁)) := by
    have hcont : ContinuousOn (fun u_bar => H.f_CH i u u_bar ϑ) (Set.Ici U₁) :=
      hfCH_c1.continuousOn.mono (Set.Ici_subset_Ici.mpr hU₁_ge)
    exact ((measurable_ofReal_rpow_const q_tilde).aemeasurable.mul
      (aemeasurable_coe_nnnorm_sq (hcont.aestronglyMeasurable measurableSet_Ici))).const_mul _
  have hmE : AEMeasurable term_E (volume.restrict (Set.Ici U₁)) :=
    (((measurable_ofReal_rpow_const q_tilde).mul
      (ENNReal.continuous_ofReal.measurable.comp
        (((hEb_meas_all i).comp (measurable_id.prodMk measurable_const)).pow_const 2))).const_mul 4).aemeasurable
  have hmR : AEMeasurable term_R (volume.restrict (Set.Ici U₁)) :=
    (((measurable_ofReal_rpow_const q_tilde).mul
      (measurable_coe_nnnorm_sq
        (hR_mk_meas.comp (hprojMap_meas.comp (measurable_id.prodMk measurable_const))))).const_mul 4).aemeasurable
  by_contra hnot_top
  have hf_tail_lt : ∫⁻ u_bar in Set.Ici U₁,
      ENNReal.ofReal (Real.rpow u_bar q_tilde) * (‖H.f_CH i u u_bar ϑ‖₊ : ℝ≥0∞) ^ 2 < ⊤ :=
    lt_of_le_of_lt (lintegral_mono_set (Set.Ici_subset_Ici.mpr hU₁_ge))
      (lt_top_iff_ne_top.mpr hnot_top)
  have hE_tail_lt : ∫⁻ u_bar in Set.Ici U₁,
      ENNReal.ofReal (Real.rpow u_bar q_tilde) * ENNReal.ofReal ((E_b i u_bar ϑ) ^ 2) < ⊤ :=
    lt_of_le_of_lt (lintegral_mono_set (Set.Ici_subset_Ici.mpr hU₁_ge)) (hϑ_E i)
  have hR_tail_lt : ∫⁻ u_bar in Set.Ici U₁,
      ENNReal.ofReal (Real.rpow u_bar q_tilde) *
        (‖R_mk (projMap (u_bar, ϑ))‖₊ : ℝ≥0∞) ^ 2 < ⊤ :=
    lt_of_le_of_lt (lintegral_mono_set (Set.Ici_subset_Ici.mpr hU₁_ge)) hϑ_R_fin
  have hsum_le : (∫⁻ u_bar in Set.Ici U₁,
      ENNReal.ofReal (Real.rpow u_bar q_tilde) *
        (‖∑ m : Fin 5, H.f_mode m (H.v_plus u_bar ϑ) * Y_inf m‖₊ : ℝ≥0∞) ^ 2) ≤
      ENNReal.ofReal (4 * (c_tr i)⁻¹ ^ 2) *
        (∫⁻ u_bar in Set.Ici U₁,
          ENNReal.ofReal (Real.rpow u_bar q_tilde) * (‖H.f_CH i u u_bar ϑ‖₊ : ℝ≥0∞) ^ 2) +
      (4 * (∫⁻ u_bar in Set.Ici U₁,
        ENNReal.ofReal (Real.rpow u_bar q_tilde) * ENNReal.ofReal ((E_b i u_bar ϑ) ^ 2)) +
      (4 * (∫⁻ u_bar in Set.Ici U₁,
        ENNReal.ofReal (Real.rpow u_bar q_tilde) *
          (‖R_mk (projMap (u_bar, ϑ))‖₊ : ℝ≥0∞) ^ 2) +
      4 * (∫⁻ u_bar in Set.Ici U₁,
        ENNReal.ofReal (Real.rpow u_bar q_tilde) *
          (‖∑ m : Fin 5, H.f_mode m (H.v_plus u_bar ϑ) *
            (spin2SphericalHarmonicL2 m (H.ι_S2 (H.ϑ_eq u_bar ϑ)) - Y_inf m)‖₊ : ℝ≥0∞) ^ 2))) := by
    refine (lintegral_mono_ae hle_four).trans ?_
    rw [lintegral_add_left' hmf, lintegral_add_left' hmE, lintegral_add_left' hmR]
    exact add_le_add (lintegral_const_mul_le_of_ne_top ENNReal.ofReal_ne_top _)
      (add_le_add (lintegral_const_mul_le_of_ne_top (by norm_num) _)
        (add_le_add (lintegral_const_mul_le_of_ne_top (by norm_num) _)
          (lintegral_const_mul_le_of_ne_top (by norm_num) _)))
  have hrhs_lt :
      ENNReal.ofReal (4 * (c_tr i)⁻¹ ^ 2) *
        (∫⁻ u_bar in Set.Ici U₁,
          ENNReal.ofReal (Real.rpow u_bar q_tilde) * (‖H.f_CH i u u_bar ϑ‖₊ : ℝ≥0∞) ^ 2) +
      (4 * (∫⁻ u_bar in Set.Ici U₁,
        ENNReal.ofReal (Real.rpow u_bar q_tilde) * ENNReal.ofReal ((E_b i u_bar ϑ) ^ 2)) +
      (4 * (∫⁻ u_bar in Set.Ici U₁,
        ENNReal.ofReal (Real.rpow u_bar q_tilde) *
          (‖R_mk (projMap (u_bar, ϑ))‖₊ : ℝ≥0∞) ^ 2) +
      4 * (∫⁻ u_bar in Set.Ici U₁,
        ENNReal.ofReal (Real.rpow u_bar q_tilde) *
          (‖∑ m : Fin 5, H.f_mode m (H.v_plus u_bar ϑ) *
            (spin2SphericalHarmonicL2 m (H.ι_S2 (H.ϑ_eq u_bar ϑ)) - Y_inf m)‖₊ : ℝ≥0∞) ^ 2))) < ⊤ := by
    refine ENNReal.add_lt_top.mpr ⟨?_, ENNReal.add_lt_top.mpr ⟨?_, ENNReal.add_lt_top.mpr ⟨?_, ?_⟩⟩⟩
    · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_tail_lt
    · exact ENNReal.mul_lt_top (by norm_num) hE_tail_lt
    · exact ENNReal.mul_lt_top (by norm_num) hR_tail_lt
    · exact ENNReal.mul_lt_top (by norm_num) hΔ_fin
  exact (lt_of_le_of_lt hsum_le hrhs_lt).ne hA_tail_u

end TruthMines.Results.BlackHoleCauchyHorizonInextendibility
