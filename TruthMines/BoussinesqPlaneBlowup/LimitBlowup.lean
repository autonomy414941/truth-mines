import TruthMines.BoussinesqPlaneBlowup.LabelFlowCriterion
import TruthMines.BoussinesqPlaneBlowup.LimitIncrement
import TruthMines.BoussinesqPlaneBlowup.LimitSmooth

/-!
# From exact flows to smooth data without a regular solution

A sequence of exact flows with one common temperature and converging initial velocities is given.
At some time of each flow, at the central label, the derivative of the temperature in some direction
is larger than the derivative of the particle map in the same direction, by a factor that tends to
infinity. The limit of the initial velocities is then a smooth divergence free field, and no regular
solution on `[0, 1]` starts from it and from the common temperature.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal NNReal ContDiff Topology

namespace TruthMines.BoussinesqPlaneBlowup

section Data

/-- A smooth function whose derivatives are bounded and square integrable, times a fixed vector. -/
theorem limit_iteratedFDeriv_smul {f : Plane → ℝ} (hf : ContDiff ℝ (∞ : ℕ∞ω) f) (e : Plane) (k : ℕ)
    (h : MemLp (iteratedFDeriv ℝ k f) 2 volume ∧ ∃ C, ∀ a, ‖iteratedFDeriv ℝ k f a‖ ≤ C) :
    MemLp (iteratedFDeriv ℝ k fun a => f a • e) 2 volume ∧
      ∃ C, ∀ a, ‖iteratedFDeriv ℝ k (fun a => f a • e) a‖ ≤ C := by
  have hk : ∀ a, ‖iteratedFDeriv ℝ k (fun a => f a • e) a‖ ≤
      ‖ContinuousLinearMap.toSpanSingleton ℝ e‖ * ‖iteratedFDeriv ℝ k f a‖ := fun a =>
    (ContinuousLinearMap.toSpanSingleton ℝ e).norm_iteratedFDeriv_comp_left hf.contDiffAt
      (by exact_mod_cast le_top)
  have hs : ContDiff ℝ (∞ : ℕ∞ω) fun a => f a • e := hf.smul contDiff_const
  obtain ⟨h1, C, hC⟩ := h
  have hc := hs.continuous_iteratedFDeriv (m := k) (by exact_mod_cast le_top)
  refine ⟨h1.of_le_mul hc.aestronglyMeasurable (Eventually.of_forall hk),
    ‖ContinuousLinearMap.toSpanSingleton ℝ e‖ * C, fun a => ?_⟩
  exact (hk a).trans (mul_le_mul_of_nonneg_left (hC a) (norm_nonneg _))

variable {f g : WaveField}

theorem contDiff_vecOnPlane (hf : IsSmooth f) (hg : IsSmooth g) :
    ContDiff ℝ (∞ : ℕ∞ω) fun a => labelFlowVec (onPlane f a) (onPlane g a) :=
  ((contDiff_onPlane hf).smul contDiff_const).add ((contDiff_onPlane hg).smul contDiff_const)

/-- All derivatives of a planar field with smooth flat components are bounded and square
integrable. -/
theorem iteratedFDeriv_vecOnPlane (hf : IsSmooth f) (hg : IsSmooth g) (hf' : Flat f) (hg' : Flat g)
    (k : ℕ) :
    MemLp (iteratedFDeriv ℝ k fun a => labelFlowVec (onPlane f a) (onPlane g a)) 2 volume ∧
      ∃ C, ∀ a, ‖iteratedFDeriv ℝ k (fun a => labelFlowVec (onPlane f a) (onPlane g a)) a‖ ≤ C := by
  have c1 : ContDiff ℝ (∞ : ℕ∞ω) fun a => onPlane f a • (EuclideanSpace.single 0 1 : Plane) :=
    (contDiff_onPlane hf).smul contDiff_const
  have c2 : ContDiff ℝ (∞ : ℕ∞ω) fun a => onPlane g a • (EuclideanSpace.single 1 1 : Plane) :=
    (contDiff_onPlane hg).smul contDiff_const
  obtain ⟨m1, C1, h1⟩ := limit_iteratedFDeriv_smul (contDiff_onPlane hf)
    (EuclideanSpace.single 0 1) k (iteratedFDeriv_onPlane k hf hf')
  obtain ⟨m2, C2, h2⟩ := limit_iteratedFDeriv_smul (contDiff_onPlane hg)
    (EuclideanSpace.single 1 1) k (iteratedFDeriv_onPlane k hg hg')
  have e : iteratedFDeriv ℝ k (fun a => labelFlowVec (onPlane f a) (onPlane g a)) =
      iteratedFDeriv ℝ k (fun a => onPlane f a • (EuclideanSpace.single 0 1 : Plane)) +
        iteratedFDeriv ℝ k (fun a => onPlane g a • (EuclideanSpace.single 1 1 : Plane)) :=
    funext fun a => iteratedFDeriv_add_apply (c1.contDiffAt.of_le (by exact_mod_cast le_top))
      (c2.contDiffAt.of_le (by exact_mod_cast le_top))
  rw [e]
  exact ⟨m1.add m2, C1 + C2, fun a => (norm_add_le _ _).trans (add_le_add (h1 a) (h2 a))⟩

theorem divergence_vecOnPlane (hf : IsSmooth f) (hg : IsSmooth g) (a : Plane) :
    divergence (fun a => labelFlowVec (onPlane f a) (onPlane g a)) a =
      onPlane (dir (lab 0) f) a + onPlane (dir (lab 1) g) a := by
  have hd := fun b => (LabelFlowComponents.hasFDerivAt_vec
    ((contDiff_onPlane hf).differentiable (by simp) a)
    ((contDiff_onPlane hg).differentiable (by simp) a) b).2
  rw [divergence, Fin.sum_univ_two, hd, hd, labelFlowVec_zero, labelFlowVec_one,
    fderiv_onPlane_single hf, fderiv_onPlane_single hg]

/-- The square integral of the difference of two planar fields. -/
theorem integral_vecOnPlane_sub_le {f' g' : WaveField} (hf : IsSmooth f) (hg : IsSmooth g)
    (hf' : IsSmooth f') (hg' : IsSmooth g') (kf : Flat f) (kg : Flat g) (kf' : Flat f')
    (kg' : Flat g') {M : ℝ} (h1 : ‖f - f'‖ ≤ M) (h2 : ‖g - g'‖ ≤ M) :
    ∫ a, ‖labelFlowVec (onPlane f a) (onPlane g a) -
      labelFlowVec (onPlane f' a) (onPlane g' a)‖ ^ 2 ≤ 2 * M ^ 2 := by
  have e : ∀ a, labelFlowVec (onPlane f a) (onPlane g a) -
      labelFlowVec (onPlane f' a) (onPlane g' a) =
      labelFlowVec (onPlane (f - f') a) (onPlane (g - g') a) := fun a => by
    rw [onPlane_sub, onPlane_sub]
    simp only [labelFlowVec]
    module
  have c1 := (contDiff_onPlane (hf.sub hf')).continuous
  have c2 := (contDiff_onPlane (hg.sub hg')).continuous
  simp only [e]
  exact (LabelFlowComponents.integrable_vec (memLp_onPlane (kf.sub kf') c1).integrable_sq
    (memLp_onPlane (kg.sub kg') c2).integrable_sq
    ((integral_onPlane_sq_le (kf.sub kf') c1).trans (pow_le_pow_left₀ (norm_nonneg _) h1 2))
    ((integral_onPlane_sq_le (kg.sub kg') c2).trans (pow_le_pow_left₀ (norm_nonneg _) h2 2))).2

end Data

section Stage

variable {τ : ℝ} {hτ : 0 < τ} {ϑ : WaveField} {ξ : Fin 2 → Jet τ}

theorem ExactFlow.isSmooth_vel (h : ExactFlow hτ ϑ ξ) (i : Fin 2) : IsSmooth (vel hτ (ξ i)) :=
  isSmooth_atTime (h.smooth i).d1 _

theorem ExactFlow.flat_vel (h : ExactFlow hτ ϑ ξ) (i : Fin 2) : Flat (vel hτ (ξ i)) :=
  ((h.flat i).map d1 d1_shift).map _ (atTime_shift _)

theorem timeFun_zero_vel (a : Jet τ) : timeFun hτ (d1 a) 0 = onPlane (vel hτ a) := by
  funext x
  rw [timeFun, clampTime_zero, vel_apply]

/-- The initial velocity of an exact flow is divergence free. -/
theorem ExactFlow.div_vel (h : ExactFlow hτ ϑ ξ) (a : Plane) :
    onPlane (dir (lab 0) (vel hτ (ξ 0))) a + onPlane (dir (lab 1) (vel hτ (ξ 1))) a = 0 := by
  have h1 := h.components.div_init hτ a
  simp only [timeFun_zero_vel] at h1
  rwa [fderiv_onPlane_single (h.isSmooth_vel 0), fderiv_onPlane_single (h.isSmooth_vel 1)] at h1

end Stage

/-- **Smooth data without a regular solution.** Exact flows on `[0, τ j]` with `τ j ≤ 1` and one
common temperature are given, with converging initial velocities. Suppose that at some time, at the
central label and in some direction, the derivative of the temperature is at least `j` times the
derivative of the particle map plus `(R j)⁻¹`. Then the limit data are smooth, all their derivatives
are bounded and square integrable, and no regular solution on `[0, 1]` starts from them. -/
theorem blowup_of_exactFlows {ϑ : WaveField} {τ : ℕ → ℝ} (hτ : ∀ j, 0 < τ j) (h1 : ∀ j, τ j ≤ 1)
    {ξ : ∀ j, Fin 2 → Jet (τ j)} (hξ : ∀ j, ExactFlow (hτ j) ϑ (ξ j)) {R : ℕ → ℝ}
    (hR : ∀ j : ℕ, (j : ℝ) + 2 ≤ R j)
    (hb : ∀ j i w, w.length ≤ 2 → ‖dirs w (ξ j i)‖ ≤ R j)
    (hbϑ : ∀ j w, w.length ≤ 2 → ‖dirs w ϑ‖ ≤ R j)
    (hclose : ∀ j k, j ≤ k → ∀ i, ‖vel (hτ k) (ξ k i) - vel (hτ j) (ξ j i)‖ ≤ (R j ^ 12)⁻¹)
    (hsum : ∀ w i, Summable fun j =>
      ‖dirs w (vel (hτ (j + 1)) (ξ (j + 1) i) - vel (hτ j) (ξ j i))‖)
    (hgrad : ∀ j, ∃ (t : Time (τ j)) (h : Fin 2 → ℝ), 0 < (t : ℝ) ∧ (t : ℝ) < τ j ∧
      |h 0| ≤ 1 ∧ |h 1| ≤ 1 ∧
      j * (|flowVec lab (ξ j) t 0 h 0| + |flowVec lab (ξ j) t 0 h 1|) + (R j)⁻¹ ≤
        |h 0 * WaveField.bc (dir (lab 0) ϑ) 0 + h 1 * WaveField.bc (dir (lab 1) ϑ) 0|) :
    ∃ (u₀ : Plane → Plane) (θ₀ : Plane → ℝ), ContDiff ℝ ∞ u₀ ∧ ContDiff ℝ ∞ θ₀ ∧
      (∀ k, MemLp (iteratedFDeriv ℝ k u₀) 2 volume) ∧
      (∀ k, MemLp (iteratedFDeriv ℝ k θ₀) 2 volume) ∧
      (∀ k, ∃ C, ∀ x, ‖iteratedFDeriv ℝ k u₀ x‖ ≤ C) ∧
      (∀ k, ∃ C, ∀ x, ‖iteratedFDeriv ℝ k θ₀ x‖ ≤ C) ∧
      (∀ x, divergence u₀ x = 0) ∧
      ¬∃ v φ q, IsRegularSolution 1 v φ q ∧ v 0 = u₀ ∧ φ 0 = θ₀ := by
  have hlim := fun i => exists_smooth_limit (fun j => (hξ j).isSmooth_vel i) (fun w => hsum w i)
  choose U hU hUlim hUdir using hlim
  have hUflat : ∀ i, Flat (U i) := fun i s =>
    tendsto_nhds_unique
      ((((shift (0, 0, s)).continuous.tendsto (U i)).comp (hUlim i)).congr
        fun j => (hξ j).flat_vel i s) (hUlim i)
  have hUclose : ∀ j i, ‖vel (hτ j) (ξ j i) - U i‖ ≤ (R j ^ 12)⁻¹ := fun j i => by
    rw [norm_sub_rev]
    exact le_of_tendsto ((hUlim i).sub_const _).norm
      ((eventually_ge_atTop j).mono fun k hk => hclose j k hk i)
  have hR0 : ∀ j, 0 < R j := fun j => by linarith [hR j, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hR2 : ∀ j, 2 ≤ R j := fun j => by linarith [hR j, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hu := iteratedFDeriv_vecOnPlane (hU 0) (hU 1) (hUflat 0) (hUflat 1)
  have hθ := fun k => iteratedFDeriv_onPlane k (hξ 0).smooth_ϑ (hξ 0).flat_ϑ
  refine ⟨fun a => labelFlowVec (onPlane (U 0) a) (onPlane (U 1) a), onPlane ϑ,
    contDiff_vecOnPlane (hU 0) (hU 1), contDiff_onPlane (hξ 0).smooth_ϑ, fun k => (hu k).1,
    fun k => (hθ k).1, fun k => (hu k).2, fun k => (hθ k).2, fun a => ?_, ?_⟩
  · rw [divergence_vecOnPlane (hU 0) (hU 1)]
    have hc : Continuous fun f : WaveField => onPlane f a :=
      continuous_onPlane.comp (continuous_id.prodMk continuous_const)
    refine tendsto_nhds_unique (((hc.tendsto _).comp (hUdir 0 (lab 0))).add
      ((hc.tendsto _).comp (hUdir 1 (lab 1)))) (tendsto_const_nhds.congr fun j => ?_)
    exact ((hξ j).div_vel a).symm
  choose t h ht0 ht1 h0 h1' hg using hgrad
  refine blowup_of_labelFlows (S := τ) (t := fun j => (t j : ℝ)) (r := fun j => (160 * R j ^ 3)⁻¹)
    (s := fun j => (320 * R j ^ 4)⁻¹) (G := fun j => (j : ℝ)) (c := fun _ => 0)
    (d := fun j => labelFlowVec ((160 * R j ^ 3)⁻¹ * h j 0) ((160 * R j ^ 3)⁻¹ * h j 1))
    (fun j => (hξ j).components.labelFlow) h1 (fun j => ⟨ht0 j, ht1 j⟩)
    (fun j => by have := hR0 j; positivity) (fun j => by have := hR0 j; positivity)
    tendsto_natCast_atTop_atTop (fun j a ha => ?_) ?_
  · exact (hξ j).increment (hR2 j) (Nat.cast_nonneg j) (by linarith [hR j]) (hb j) (hbϑ j) (h0 j)
      (h1' j) (hg j) ha
  · have hq : ∀ j, (∫ a, ‖labelFlowVec (timeFun (hτ j) (d1 (ξ j 0)) 0 a)
        (timeFun (hτ j) (d1 (ξ j 1)) 0 a) - labelFlowVec (onPlane (U 0) a) (onPlane (U 1) a)‖ ^ 2) /
        ((320 * R j ^ 4)⁻¹ ^ 2 * (160 * R j ^ 3)⁻¹ ^ 2) ≤
        2 * 320 ^ 2 * 160 ^ 2 * (1 / ((j : ℝ) + 1)) := fun j => by
      have e1 := integral_vecOnPlane_sub_le ((hξ j).isSmooth_vel 0) ((hξ j).isSmooth_vel 1) (hU 0)
        (hU 1) ((hξ j).flat_vel 0) ((hξ j).flat_vel 1) (hUflat 0) (hUflat 1) (hUclose j 0)
        (hUclose j 1)
      simp only [timeFun_zero_vel]
      have e2 : 0 < R j := hR0 j
      have e3 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have e4 : (R j ^ 10)⁻¹ ≤ 1 / ((j : ℝ) + 1) := by
        rw [one_div]
        refine inv_anti₀ e3 ?_
        calc (j : ℝ) + 1 ≤ R j := by linarith [hR j]
          _ ≤ R j ^ 10 := le_self_pow₀ (by linarith [hR2 j]) (by norm_num)
      refine (div_le_div_of_nonneg_right e1 (by positivity)).trans ?_
      calc _ = 2 * 320 ^ 2 * 160 ^ 2 * (R j ^ 10)⁻¹ := by field_simp
        _ ≤ _ := by gcongr
    refine squeeze_zero (fun j => ?_) hq ?_
    · exact div_nonneg (integral_nonneg fun a => by positivity) (by positivity)
    · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
        (2 * 320 ^ 2 * 160 ^ 2)

end TruthMines.BoussinesqPlaneBlowup
