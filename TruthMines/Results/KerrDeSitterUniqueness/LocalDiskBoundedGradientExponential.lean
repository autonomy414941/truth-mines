/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskVanishingGradient
import Mathlib.Tactic

/-! # Exponential integrability at every fixed order from bounded disk energy

The genuine disk moments grow only as the square root of the order.
The factorial in the exponential series therefore dominates for every
fixed energy bound, without the small-energy hypothesis of the previous
quantitative estimate. This is the local exponential Sobolev step in
the open-horizon argument.
-/

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff ENNReal

namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

private def sqrtMomentTail (A : ℝ) (n : ℕ) : ℝ :=
  (A*Real.sqrt (n+2:ℕ))^(n+2)/((n+2).factorial:ℝ)

private theorem sqrtMomentTail_nonneg {A : ℝ} (hA : 0≤A) (n : ℕ) :
    0≤sqrtMomentTail A n := by
  unfold sqrtMomentTail
  positivity

private theorem summable_sqrtMomentTail {A : ℝ} (hA : 0≤A) :
    Summable (sqrtMomentTail A) := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((2*A*Real.exp 1)^2)
  apply (summable_nat_add_iff N).mp
  have hgeo : Summable (fun n : ℕ => (1/2:ℝ)^(n+N+2)) := by
    simp_rw [show ∀ n:ℕ, n+N+2=n+(N+2) from fun n=>by omega,pow_add]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  apply Summable.of_nonneg_of_le (fun n=>sqrtMomentTail_nonneg hA _) _ hgeo
  intro n
  let k := n+N+2
  have hk : 0<(k:ℝ) := by
    dsimp [k]
    positivity
  have hks : 0<Real.sqrt (k:ℝ) := Real.sqrt_pos.2 hk
  have hlarge : (2*A*Real.exp 1)^2≤(k:ℝ) := by
    refine hN.le.trans ?_
    exact_mod_cast (show N≤k by dsimp [k];omega)
  have hsmall : A/Real.sqrt (k:ℝ)*Real.exp 1≤1/2 := by
    have hroot : 2*A*Real.exp 1≤Real.sqrt (k:ℝ) := by
      have hs := Real.sqrt_le_sqrt hlarge
      rwa [Real.sqrt_sq (by positivity : 0≤2*A*Real.exp 1)] at hs
    rw [show A/Real.sqrt (k:ℝ)*Real.exp 1=(A*Real.exp 1)/Real.sqrt (k:ℝ) by ring]
    exact (div_le_iff₀ hks).2 (by linarith)
  have hfac := (NormedSpace.expSeries_div_summable (k:ℝ)).le_tsum k
    (fun j _=>by positivity)
  rw [(NormedSpace.expSeries_div_hasSum_exp (k:ℝ)).tsum_eq,←Real.exp_eq_exp_ℝ,
    show Real.exp (k:ℝ)=(Real.exp 1)^k by rw [←Real.exp_nat_mul,mul_one]] at hfac
  have hs : A*Real.sqrt (k:ℝ)=(A/Real.sqrt (k:ℝ))*(k:ℝ) := by
    have hsquare := Real.sq_sqrt hk.le
    calc
      _ = A / Real.sqrt (k:ℝ) * (Real.sqrt (k:ℝ))^2 := by field_simp
      _ = _ := by rw [hsquare]
  change (A*Real.sqrt (k:ℝ))^k/(k.factorial:ℝ)≤(1/2:ℝ)^k
  calc
    _ = (A/Real.sqrt (k:ℝ))^k*((k:ℝ)^k/(k.factorial:ℝ)) := by
      rw [hs,mul_pow]
      ring
    _ ≤ (A/Real.sqrt (k:ℝ))^k*(Real.exp 1)^k :=
      mul_le_mul_of_nonneg_left hfac (by positivity)
    _ = (A/Real.sqrt (k:ℝ)*Real.exp 1)^k := by rw [mul_pow]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hsmall _

/-- The constant depends on the disk, energy upper bound, and fixed
exponential order, not on the function or its actual mean. -/
theorem diskMean_boundedEnergy_exponential {R S E s : ℝ}
    (hR : 0<R) (hRS : 3*R<S) (_hE : 0≤E) (hs : 0≤s) (c : Plane) :
    ∃ C≥0,∀ u : Plane→ℝ,ContDiffOn ℝ ∞ u (ball c S)→
      diskDirichletEnergy u c R≤E→
      IntegrableOn (fun x=>Real.exp (s*|u x-diskMean u c R|)) (ball c R)∧
      (∫ x in ball c R,Real.exp (s*|u x-diskMean u c R|))≤C := by
  let A := s*diskMomentConstant R*Real.sqrt E
  have hD : 0≤diskMomentConstant R := (diskMomentConstant_pos R).le
  have hA : 0≤A := mul_nonneg (mul_nonneg hs (diskMomentConstant_pos R).le) (Real.sqrt_nonneg _)
  let V := volume.real (ball c R)
  let T := sqrtMomentTail A
  have hT := summable_sqrtMomentTail hA
  refine ⟨2*V+2*T 0+∑' n,T n,by
    have h : 0≤∑' n,T n := tsum_nonneg (sqrtMomentTail_nonneg hA)
    have h0 : 0≤T 0 := sqrtMomentTail_nonneg hA 0
    have hV : 0≤V := ENNReal.toReal_nonneg
    linarith,?_⟩
  intro u hu huE
  let μ : Measure Plane := volume.restrict (ball c R)
  let g (x : Plane) := s*|u x-diskMean u c R|
  let F (n : ℕ) (x : Plane) := (g x)^(n+2)/((n+2).factorial:ℝ)
  have hg (x : Plane) : 0≤g x := mul_nonneg hs (abs_nonneg _)
  have hc : ContinuousOn g (closedBall c R) :=
    continuousOn_const.mul ((hu.continuousOn.mono (closedBall_subset_ball (by linarith))).sub
      continuousOn_const).abs
  have ho : Integrable g μ :=
    (hc.integrableOn_compact (isCompact_closedBall c R)).mono_set ball_subset_closedBall
  have hFi (n : ℕ) : Integrable (F n) μ :=
    ((hc.pow _).div_const _ |>.integrableOn_compact (isCompact_closedBall c R)).mono_set ball_subset_closedBall
  have hFpos (n : ℕ) (x : Plane) : 0≤F n x := by
    unfold F
    positivity
  have hterm (n : ℕ) : (∫ x,F n x ∂μ)≤T n := by
    let k := n+2
    have hk : 2≤k := by dsimp [k];omega
    have hmoment := diskMean_local_moment_le hR hRS c hu hk
    have hEq : F n = fun x=>s^k/(k.factorial:ℝ)*|u x-diskMean u c R|^k := by
      funext x
      unfold F g
      dsimp [k]
      rw [mul_pow]
      ring
    rw [hEq,integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hmoment (by positivity)).trans ?_
    have hscale : s*(diskMomentConstant R*Real.sqrt k*Real.sqrt (diskDirichletEnergy u c R))≤
        A*Real.sqrt k := by
      calc
        _ = s*diskMomentConstant R*Real.sqrt k*Real.sqrt (diskDirichletEnergy u c R) := by ring
        _ ≤ s*diskMomentConstant R*Real.sqrt k*Real.sqrt E :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt huE) (by positivity)
        _ = _ := by dsimp [A];ring
    calc
      _ = (s*(diskMomentConstant R*Real.sqrt k*Real.sqrt (diskDirichletEnergy u c R)))^k/
          (k.factorial:ℝ) := by rw [mul_pow];ring
      _ ≤ (A*Real.sqrt k)^k/(k.factorial:ℝ) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hscale _) (by positivity)
      _ = T n := rfl
  have hsum : Summable (fun n=>∫ x,F n x ∂μ) :=
    Summable.of_nonneg_of_le (fun n=>integral_nonneg (hFpos n)) hterm hT
  have hnormsum : Summable (fun n=>∫ x,‖F n x‖ ∂μ) := by
    convert hsum using 1
    funext n
    apply integral_congr_ae
    exact Eventually.of_forall fun x=>Real.norm_of_nonneg (hFpos n x)
  have hseries (x : Plane) : Real.exp (g x)-(1+g x)=∑' n,F n x := by
    have h := (NormedSpace.expSeries_div_hasSum_exp (g x)).tsum_eq
    rw [←Real.exp_eq_exp_ℝ] at h
    have he := (NormedSpace.expSeries_div_summable (g x)).sum_add_tsum_nat_add 2
    rw [h] at he
    simp [Finset.sum_range_succ] at he
    linarith
  have hexp : Integrable (fun x=>Real.exp (g x)) μ :=
    ((Real.continuous_exp.comp_continuousOn hc).integrableOn_compact
      (isCompact_closedBall c R)).mono_set ball_subset_closedBall
  have hi1 : Integrable (fun _ : Plane=>(1:ℝ)) μ := integrableOn_const measure_ball_lt_top.ne
  have htail : (∫ x,Real.exp (g x)-(1+g x) ∂μ)≤∑' n,T n := by
    rw [show (fun x=>Real.exp (g x)-(1+g x))=(fun x=>∑' n,F n x) from funext hseries,
      ←integral_tsum_of_summable_integral_norm hFi hnormsum]
    exact hsum.tsum_le_tsum hterm hT
  have hi2 : Integrable (fun x=>g x^2) μ :=
    ((hc.pow 2).integrableOn_compact (isCompact_closedBall c R)).mono_set ball_subset_closedBall
  have hfirst : (∫ x,g x ∂μ)≤(∫ _ : Plane,(1:ℝ) ∂μ)+∫ x,g x^2 ∂μ := by
    rw [←integral_add hi1 hi2]
    exact integral_mono ho (hi1.add hi2) (fun x=>by nlinarith [sq_nonneg (g x-1/2)])
  have htwo := hterm 0
  norm_num [F] at htwo
  rw [integral_div] at htwo
  have hsub : (∫ x,Real.exp (g x)-(1+g x) ∂μ)=(∫ x,Real.exp (g x) ∂μ)-
      (∫ x,1+g x ∂μ) := integral_sub hexp (hi1.add ho)
  have hadd : (∫ x,1+g x ∂μ)=(∫ _ : Plane,(1:ℝ) ∂μ)+∫ x,g x ∂μ := integral_add hi1 ho
  rw [hsub,hadd] at htail
  have hV : (∫ _ : Plane,(1:ℝ) ∂μ)=V := by simp [μ,V,measureReal_def]
  rw [hV] at hfirst htail
  exact ⟨hexp,by linarith⟩

/-- Uniform absolute exponential moments, with only bounded actual
local Dirichlet energy and a uniform local absolute L¹ bound. -/
theorem disk_boundedEnergy_exponential_uniform (u : ℕ→Plane→ℝ) (c : Plane)
    {R S E M s : ℝ} (hR : 0<R) (hRS : 3*R<S) (hE : 0≤E) (hs : 0≤s)
    (hu : ∀ᶠ n in atTop,ContDiffOn ℝ ∞ (u n) (ball c S))
    (hgrad : ∀ᶠ n in atTop,diskDirichletEnergy (u n) c R≤E)
    (hmass : ∀ᶠ n in atTop,(∫ x in ball c R,|u n x|)≤M) :
    ∃ C≥0,∀ᶠ n in atTop,IntegrableOn (fun x=>Real.exp (s*|u n x|)) (ball c R)∧
      (∫ x in ball c R,Real.exp (s*|u n x|))≤C := by
  obtain ⟨K,hK,h⟩ := diskMean_boundedEnergy_exponential hR hRS hE hs c
  let A := Real.exp (s*(M/volume.real (ball c R)))
  refine ⟨A*K,by positivity,?_⟩
  filter_upwards [hu,hgrad,hmass] with n hn he hm
  obtain ⟨hi,hb⟩ := h (u n) hn he
  have hmean := diskMean_abs_le_mass c hR hm
  have hcont : ContinuousOn (fun x=>Real.exp (s*|u n x|)) (closedBall c R) :=
    Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (hn.continuousOn.mono (closedBall_subset_ball (by linarith))).abs)
  have hInt : IntegrableOn (fun x=>Real.exp (s*|u n x|)) (ball c R) :=
    (hcont.integrableOn_compact (isCompact_closedBall c R)).mono_set ball_subset_closedBall
  refine ⟨hInt,?_⟩
  calc
    _ ≤ ∫ x in ball c R,A*Real.exp (s*|u n x-diskMean (u n) c R|) := by
      apply setIntegral_mono_on hInt (hi.const_mul _) measurableSet_ball
      intro x _
      dsimp [A]
      rw [←Real.exp_add]
      apply Real.exp_le_exp.mpr
      have htri := abs_add_le (u n x-diskMean (u n) c R) (diskMean (u n) c R)
      rw [sub_add_cancel] at htri
      nlinarith [mul_le_mul_of_nonneg_left hmean hs,mul_le_mul_of_nonneg_left htri hs]
    _ ≤ A*K := by rw [integral_const_mul];exact mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
