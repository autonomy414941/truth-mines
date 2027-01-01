/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskGradientMoments
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Local exponential control from a small actual Dirichlet energy

Expanding the exponential and using the disk L^k estimates gives
uniform integrability of every fixed positive exponential order for
sufficiently small gradient energy. The means are kept explicit.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff ENNReal NNReal RealInnerProductSpace
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

private theorem nat_power_div_factorial_le (k : ℕ) :
    (k:ℝ)^k / (k.factorial:ℝ) ≤ Real.exp 1 ^ k := by
  have hs := NormedSpace.expSeries_div_summable (k:ℝ)
  have h := hs.le_tsum k (fun n _ => by positivity)
  have he := (NormedSpace.expSeries_div_hasSum_exp (k:ℝ)).tsum_eq
  rw [he,← Real.exp_eq_exp_ℝ] at h
  rw [← Real.exp_nat_mul,mul_one]
  exact h

/-- Small local Dirichlet energy gives a uniform exponential integral of
the deviation from the actual disk mean. -/
theorem diskMean_local_exponential_le {u : Plane → ℝ} {R S s : ℝ}
    (hR : 0<R) (hRS : 3*R<S) (hs : 0≤s) (c : Plane)
    (hu : ContDiffOn ℝ ∞ u (ball c S))
    (hsmall : s*diskMomentConstant R*Real.sqrt (diskDirichletEnergy u c R)*Real.exp 1 ≤ 1/2) :
    IntegrableOn (fun x => Real.exp (s*|u x-diskMean u c R|)) (ball c R) ∧
      (∫ x in ball c R, Real.exp (s*|u x-diskMean u c R|)) ≤
        2*volume.real (ball c R)+1 := by
  let μ := (volume:Measure Plane).restrict (ball c R)
  let g (x : Plane) := s*|u x-diskMean u c R|
  let F (n : ℕ) (x : Plane) := (g x)^(n+2)/((n+2).factorial:ℝ)
  let C := diskMomentConstant R*Real.sqrt (diskDirichletEnergy u c R)
  have hC : 0≤C := mul_nonneg (diskMomentConstant_pos R).le (Real.sqrt_nonneg _)
  have hgpos (x : Plane) : 0≤g x := mul_nonneg hs (abs_nonneg _)
  have hsub : closedBall c R ⊆ ball c S := by
    intro x hx
    exact mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (by linarith))
  have hc : ContinuousOn g (closedBall c R) :=
    continuousOn_const.mul ((hu.continuousOn.mono hsub).sub continuousOn_const).abs
  have hgi : Integrable g μ :=
    (hc.integrableOn_compact (isCompact_closedBall c R)).mono_set ball_subset_closedBall
  have hFpos (n : ℕ) (x : Plane) : 0≤F n x := by
    unfold F
    exact div_nonneg (pow_nonneg (hgpos x) _) (by positivity)
  have hFi (n : ℕ) : Integrable (F n) μ :=
    ((hc.pow _).div_const _ |>.integrableOn_compact (isCompact_closedBall c R)).mono_set ball_subset_closedBall
  have hterm (n : ℕ) : (∫ x, F n x ∂μ) ≤ (1/2:ℝ)^(n+2) := by
    let k := n+2
    have hk : 2≤k := by dsimp [k]; omega
    have hk1 : 1≤(k:ℝ) := by exact_mod_cast (show 1≤k by omega)
    have hfact : 0<(k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hmoment := diskMean_local_moment_le hR hRS c hu hk
    have hEq : (fun x => F n x) = fun x => s^k/(k.factorial:ℝ)*|u x-diskMean u c R|^k := by
      funext x
      unfold F g
      dsimp [k]
      rw [mul_pow]
      ring
    rw [hEq,integral_const_mul]
    have h := mul_le_mul_of_nonneg_left hmoment (div_nonneg (pow_nonneg hs k) hfact.le)
    change _ ≤ (s^k/(k.factorial:ℝ))*(diskMomentConstant R*Real.sqrt k*
      Real.sqrt (diskDirichletEnergy u c R))^k at h
    refine h.trans ?_
    calc
      _ = (s*C*Real.sqrt k)^k/(k.factorial:ℝ) := by
        unfold C
        simp only [mul_pow]
        ring
      _ ≤ (s*C*k)^k/(k.factorial:ℝ) := by
        apply div_le_div_of_nonneg_right ?_ hfact.le
        exact pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_self_iff.mpr (Or.inr hk1)) (mul_nonneg hs hC)) _
      _ = (s*C)^k*((k:ℝ)^k/(k.factorial:ℝ)) := by rw [mul_pow]; ring
      _ ≤ (s*C)^k*(Real.exp 1)^k :=
        mul_le_mul_of_nonneg_left (nat_power_div_factorial_le k) (pow_nonneg (mul_nonneg hs hC) _)
      _ = (s*C*Real.exp 1)^k := by simp [mul_pow]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by simpa [C,mul_assoc] using hsmall) _
  have hgeo : Summable (fun n : ℕ => (1/2:ℝ)^(n+2)) := by
    simp_rw [pow_add]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  have hsum : Summable (fun n => ∫ x, F n x ∂μ) :=
    Summable.of_nonneg_of_le (fun n => integral_nonneg (hFpos n)) hterm hgeo
  have hnormsum : Summable (fun n => ∫ x, ‖F n x‖ ∂μ) := by
    have he : (fun n => ∫ x, ‖F n x‖ ∂μ) = (fun n => ∫ x, F n x ∂μ) := by
      funext n
      apply integral_congr_ae
      filter_upwards with x
      exact Real.norm_of_nonneg (hFpos n x)
    rwa [he]
  have htaille := hsum.tsum_le_tsum hterm hgeo
  have hsgeo : (∑' n : ℕ, (1/2:ℝ)^(n+2))=1/2 := by
    simp_rw [pow_add]
    rw [tsum_mul_right,tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  rw [hsgeo] at htaille
  have hexp : Integrable (fun x => Real.exp (g x)) μ :=
    ((Real.continuous_exp.comp_continuousOn hc).integrableOn_compact
      (isCompact_closedBall c R)).mono_set ball_subset_closedBall
  have hi1 : Integrable (fun _ : Plane => (1:ℝ)) μ := integrableOn_const measure_ball_lt_top.ne
  have hseries (x : Plane) : Real.exp (g x) - (1+g x) = ∑' n, F n x := by
    have h := (NormedSpace.expSeries_div_hasSum_exp (g x)).tsum_eq
    rw [← Real.exp_eq_exp_ℝ] at h
    have he := (NormedSpace.expSeries_div_summable (g x)).sum_add_tsum_nat_add 2
    rw [h] at he
    simp [Finset.sum_range_succ] at he
    linarith
  have htail : (∫ x, Real.exp (g x)-(1+g x) ∂μ) ≤ 1/2 := by
    have he := integral_tsum_of_summable_integral_norm hFi hnormsum
    rw [show (fun x => Real.exp (g x)-(1+g x)) = (fun x => ∑' n, F n x) from funext hseries]
    rw [← he]
    exact htaille
  have hAdd : Integrable (fun x => 1+g x) μ := hi1.add hgi
  have he₁ : (∫ x, Real.exp (g x)-(1+g x) ∂μ) =
      (∫ x, Real.exp (g x) ∂μ)-(∫ x, 1+g x ∂μ) := integral_sub hexp hAdd
  have he₂ : (∫ x, 1+g x ∂μ) = (∫ _ : Plane, (1:ℝ) ∂μ) + ∫ x, g x ∂μ :=
    integral_add hi1 hgi
  rw [he₁,he₂] at htail
  have hg2 : Integrable (fun x => g x^2) μ :=
    ((hc.pow 2).integrableOn_compact (isCompact_closedBall c R)).mono_set ball_subset_closedBall
  have hAdd2 : Integrable (fun x => 1+g x^2) μ := hi1.add hg2
  have hgfirst : (∫ x, g x ∂μ) ≤ ∫ x, 1+g x^2 ∂μ :=
    integral_mono hgi hAdd2 (fun x => by nlinarith [sq_nonneg (g x-1/2)])
  have he₃ : (∫ x, 1+g x^2 ∂μ) = (∫ _ : Plane, (1:ℝ) ∂μ) + ∫ x, g x^2 ∂μ :=
    integral_add hi1 hg2
  rw [he₃] at hgfirst
  have htwo := hterm 0
  norm_num [F] at htwo
  rw [integral_div] at htwo
  have hm : (∫ _ : Plane, (1:ℝ) ∂μ) = volume.real (ball c R) := by
    simp [μ,measureReal_def]
  rw [hm] at htail hgfirst
  refine ⟨hexp,?_⟩
  change (∫ x, Real.exp (g x) ∂μ) ≤ _
  linarith

/-- The same uniform estimate for the absolute original potential, retaining
the actual mean in the bound. In particular both signs of a potential have
bounded exponentials at every fixed order once its local energy is small. -/
theorem disk_local_exponential_le {u : Plane → ℝ} {R S s : ℝ}
    (hR : 0<R) (hRS : 3*R<S) (hs : 0≤s) (c : Plane)
    (hu : ContDiffOn ℝ ∞ u (ball c S))
    (hsmall : s*diskMomentConstant R*Real.sqrt (diskDirichletEnergy u c R)*Real.exp 1 ≤ 1/2) :
    IntegrableOn (fun x => Real.exp (s*|u x|)) (ball c R) ∧
      (∫ x in ball c R, Real.exp (s*|u x|)) ≤
        Real.exp (s*|diskMean u c R|)*(2*volume.real (ball c R)+1) := by
  obtain ⟨hi,hle⟩ := diskMean_local_exponential_le hR hRS hs c hu hsmall
  have hpt (x : Plane) : Real.exp (s*|u x|) ≤
      Real.exp (s*|diskMean u c R|)*Real.exp (s*|u x-diskMean u c R|) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [← mul_add]
    have hh := abs_add_le (u x-diskMean u c R) (diskMean u c R)
    rw [sub_add_cancel] at hh
    exact mul_le_mul_of_nonneg_left (by simpa [add_comm] using hh) hs
  have hsub : closedBall c R ⊆ ball c S := fun y hy =>
    mem_ball.mpr ((mem_closedBall.mp hy).trans_lt (by linarith))
  have hc : ContinuousOn (fun x => Real.exp (s*|u x|)) (closedBall c R) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (hu.continuousOn.mono hsub).abs)
  have hg : IntegrableOn (fun x => Real.exp (s*|u x|)) (ball c R) :=
    (hc.integrableOn_compact (isCompact_closedBall c R)).mono_set ball_subset_closedBall
  refine ⟨hg,?_⟩
  calc
    _ ≤ ∫ x in ball c R, Real.exp (s*|diskMean u c R|)*Real.exp (s*|u x-diskMean u c R|) :=
      setIntegral_mono_on hg (hi.const_mul _) measurableSet_ball (fun x _ => hpt x)
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
