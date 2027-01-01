/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskPoissonFirstMoment
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic

/-! # Signed interior gradient estimate on planar disks

The exact first moment is estimated using the fourth power of the
signed Laplacian, Hölder's inequality, and Cauchy's mean value theorem
against the square root of the radius. This avoids any assertion of
general Calderón–Zygmund regularity.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal NNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.MeasureTheory.SphereMeasure
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

def diskFourthNorm (f : Plane→ℝ) (c : Plane) (R : ℝ) : ℝ :=
  (∫ x in ball c R, |f x|^(4:ℝ))^(1/4:ℝ)

theorem diskFourthNorm_nonneg (f : Plane→ℝ) (c : Plane) (R : ℝ) :
    0≤diskFourthNorm f c R :=
  Real.rpow_nonneg (setIntegral_nonneg measurableSet_ball (fun _ _=>Real.rpow_nonneg (abs_nonneg _) _)) _

theorem diskFourthNorm_eq_lpNorm {f : Plane→ℝ} {c : Plane} {R : ℝ}
    (h : AEStronglyMeasurable f (volume.restrict (ball c R))) :
    diskFourthNorm f c R=lpNorm f 4 (volume.restrict (ball c R)) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) h]
  norm_num [diskFourthNorm,Real.norm_eq_abs]

theorem diskFourthNorm_mono_of_continuous {f : Plane→ℝ} (hf : Continuous f)
    {x c : Plane} {r R : ℝ} (hs : ball x r⊆ball c R) :
    diskFourthNorm f x r≤diskFourthNorm f c R := by
  apply Real.rpow_le_rpow
  · exact setIntegral_nonneg measurableSet_ball (fun _ _=>Real.rpow_nonneg (abs_nonneg _) _)
  · exact setIntegral_mono_set (continuous_integrableOn_ball
      (hf.abs.rpow_const (fun _=>Or.inr (by norm_num))) c R)
      (Eventually.of_forall fun _=>Real.rpow_nonneg (abs_nonneg _) _)
      (Eventually.of_forall hs)
  · norm_num

/-- Hölder's inequality on the smaller disk, keeping the larger
source norm fixed. -/
theorem disk_abs_integral_le_fourth {f : Plane→ℝ} (hf : Continuous f)
    {x c : Plane} {r R : ℝ} (hs : ball x r⊆ball c R) :
    (∫ y in ball x r, |f y|)≤
      diskFourthNorm f c R * (volume.real (ball x r))^(3/4:ℝ) := by
  let μ := (volume:Measure Plane).restrict (ball x r)
  let hμ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have h4 : MemLp (fun y=>|f y|) (ENNReal.ofReal 4) μ := by
    obtain ⟨B,hB⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn hf.continuousOn
    apply MemLp.of_bound hf.abs.aestronglyMeasurable B
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_ball] with y hy
    simpa [Real.norm_eq_abs,abs_abs] using hB y (ball_subset_closedBall hy)
  have hconst : MemLp (fun _ : Plane=>(1:ℝ)) (ENNReal.ofReal (4/3:ℝ)) μ :=
    memLp_const 1
  have H := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=μ)
    (show (4:ℝ).HolderConjugate (4/3:ℝ) from Real.holderConjugate_iff.mpr (by norm_num))
    (Eventually.of_forall fun _=>abs_nonneg _) (Eventually.of_forall fun _=>zero_le_one)
    h4 hconst
  have H' : (∫ y in ball x r, |f y|)≤
      diskFourthNorm f x r*(volume.real (ball x r))^(3/4:ℝ) := by
    simpa [μ,diskFourthNorm,measureReal_def] using H
  exact H'.trans (mul_le_mul_of_nonneg_right (diskFourthNorm_mono_of_continuous hf hs)
    (Real.rpow_nonneg (measureReal_nonneg) _))

/-- The normalized moment tends to the true central coordinate
derivative times the area of the unit disk. -/
theorem normalized_firstMoment_tendsto {u : Plane→ℝ} (hu : ContDiff ℝ ∞ u) (j : Fin 2) :
    Tendsto (fun t : ℝ=>sphereIntegral (fun y : Plane=>y j*u y) t/t^2)
      (𝓝[>] 0) (𝓝 ((surfaceMass/2)*partialDeriv j u 0)) := by
  let d := partialDeriv j u
  let c := surfaceMass/2
  have hc : 0<c := div_pos surfaceMass_pos (by norm_num)
  have hd : Continuous d := (partialDeriv_smooth hu j).continuous
  apply Metric.tendsto_nhds.2
  intro ε he
  obtain ⟨δ,hδ,hmod⟩ := Metric.continuousAt_iff.mp hd.continuousAt (ε/(2*c)) (by positivity)
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0:ℝ) hδ),
    self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with r hr hpos
  have hr0 : 0<r := hpos
  have hrδ : r<δ := by simpa [mem_ball,Real.dist_eq,abs_of_pos hr0] using hr
  rw [Real.dist_eq,sphere_coord_mul_eq_integral_partial hu j hr0]
  change |(∫ y in ball (0:Plane) r,d y)/r^2-c*d 0|<ε
  have E : (∫ y in ball (0:Plane) r,d y-d 0)=
      (∫ y in ball (0:Plane) r,d y)-c*r^2*d 0 := by
    have hd0 : IntegrableOn (fun _ : Plane=>d 0) (ball 0 r) :=
      continuous_integrableOn_ball continuous_const _ _
    rw [integral_sub (continuous_integrableOn_ball hd _ _) hd0]
    simp only [integral_const,smul_eq_mul,show (volume.restrict (ball (0:Plane) r)).real univ=
      volume.real (ball (0:Plane) r) by simp [measureReal_def],diskVolume_real _ hr0.le,c]
  have hb := norm_setIntegral_le_of_norm_le_const (μ:=(volume:Measure Plane)) (s:=ball (0:Plane) r) (f:=fun y=>d y-d 0)
    (C:=ε/(2*c)) measure_ball_lt_top (fun y hy=>by
      rw [← dist_eq_norm]
      exact (hmod (mem_ball.mp (ball_subset_ball hrδ.le hy))).le)
  rw [Real.norm_eq_abs,E,diskVolume_real _ hr0.le,← show c=surfaceMass/2 from rfl] at hb
  rw [show (∫ y in ball (0:Plane) r,d y)/r^2-c*d 0=
    ((∫ y in ball (0:Plane) r,d y)-c*r^2*d 0)/r^2 by field_simp [hr0.ne'],
    abs_div,abs_of_pos (sq_pos_of_pos hr0)]
  -- Use the estimate before division, with the strictly smaller target ε/2.
  have hsmall : |(∫ y in ball (0:Plane) r,d y)-c*r^2*d 0|≤ε/2*r^2 := by
    convert hb using 1
    field_simp [hc.ne']
  exact ((div_le_iff₀ (sq_pos_of_pos hr0)).2 hsmall).trans_lt (by linarith)

private theorem firstMoment_source_bound {f : Plane→ℝ} (hf : Continuous f)
    (j : Fin 2) {r R : ℝ} (hr : 0<r) (hrR : r≤R) :
    |∫ y in ball (0:Plane) r,y j*f y|≤
      r^2*Real.sqrt r*((surfaceMass/2)^(3/4:ℝ)*diskFourthNorm f 0 R) := by
  have hcoord (y : Plane) : |y j|≤‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y j
  have H : |∫ y in ball (0:Plane) r,y j*f y|≤r*(∫ y in ball (0:Plane) r,|f y|) := by
    have hn := norm_integral_le_integral_norm (μ:=volume.restrict (ball (0:Plane) r))
      (fun y=>y j*f y)
    have hn' : |∫ y in ball (0:Plane) r,y j*f y|≤
        ∫ y in ball (0:Plane) r,|y j| * |f y| := by simpa [Real.norm_eq_abs,abs_mul] using hn
    refine hn'.trans ?_
    rw [← integral_const_mul]
    exact setIntegral_mono_on
      (continuous_integrableOn_ball ((EuclideanSpace.proj (𝕜:=ℝ) j).continuous.abs.mul hf.abs) _ _)
      (continuous_integrableOn_ball (continuous_const.mul hf.abs) _ _)
      measurableSet_ball (fun y hy=>mul_le_mul_of_nonneg_right
        ((hcoord y).trans (by simpa [mem_ball,dist_zero_right] using (mem_ball.mp hy).le)) (abs_nonneg _))
  have hL := disk_abs_integral_le_fourth hf (ball_subset_ball hrR : ball (0:Plane) r⊆ball 0 R)
  have hpow : (r^2)^(3/4:ℝ)=r*Real.sqrt r := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hr.le]
    norm_num only [Nat.cast_ofNat]
    rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add hr,Real.rpow_one,← Real.sqrt_eq_rpow]
  refine H.trans ((mul_le_mul_of_nonneg_left hL hr.le).trans_eq ?_)
  rw [diskVolume_real _ hr.le,Real.mul_rpow (div_nonneg surfaceMass_pos.le (by norm_num)) (sq_nonneg r),hpow]
  ring

/-- A pointwise interior bound for the true first partial derivatives
of any smooth signed planar Poisson field. -/
theorem signed_poisson_partial_bound_origin {u : Plane→ℝ} (hu : ContDiff ℝ ∞ u)
    (j : Fin 2) {R M : ℝ} (hR : 0<R)
    (hbound : ∀ x∈closedBall (0:Plane) R, |u x|≤M) :
    |partialDeriv j u 0|≤
      (surfaceMass*M/R+2*Real.sqrt R*(surfaceMass/2)^(3/4:ℝ)*
        diskFourthNorm (Laplacian.laplacian u) 0 R)/(surfaceMass/2) := by
  let F (r : ℝ) := sphereIntegral (fun y : Plane=>y j*u y) r/r^2
  let d := (surfaceMass/2)*partialDeriv j u 0
  let C := (surfaceMass/2)^(3/4:ℝ)*diskFourthNorm (Laplacian.laplacian u) 0 R
  let F' (r : ℝ) := (∫ y in ball (0:Plane) r,y j*Laplacian.laplacian u y)/r^3
  have hF (r : ℝ) (hr : 0<r) : HasDerivAt F (F' r) r :=
    normalized_firstMoment_hasDerivAt hu j hr
  have hC : 0≤C := mul_nonneg (Real.rpow_nonneg (div_nonneg surfaceMass_pos.le (by norm_num)) _)
    (diskFourthNorm_nonneg _ _ _)
  have hm : 0≤M := (abs_nonneg _).trans (hbound 0 (mem_closedBall_self hR.le))
  obtain ⟨r,hr,H⟩ := exists_ratio_hasDerivAt_eq_ratio_slope' F F' hR Real.sqrt
    (fun x=>1/(2*Real.sqrt x)) (fun r hr=>hF r hr.1)
    (fun r hr=>Real.hasDerivAt_sqrt hr.1.ne')
    (normalized_firstMoment_tendsto hu j)
    (by simpa using Real.continuous_sqrt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((hF R hR).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (Real.continuous_sqrt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hs : 0<Real.sqrt r := Real.sqrt_pos.2 hr.1
  have hsr := Real.sq_sqrt hr.1.le
  have hQ := firstMoment_source_bound (laplacian_continuous hu) j hr.1 hr.2.le
  have hE : |F R-d|≤2*Real.sqrt R*C := by
    have E : F R-d=2*Real.sqrt r*Real.sqrt R*F' r := by
      simp only [Real.sqrt_zero,sub_zero] at H
      change Real.sqrt R*F' r=(F R-d)*(1/(2*Real.sqrt r)) at H
      field_simp [hs.ne'] at H
      linarith [H]
    rw [E,abs_mul,abs_of_nonneg (by positivity : 0≤2*Real.sqrt r*Real.sqrt R)]
    change (2*Real.sqrt r*Real.sqrt R)*|(∫ y in ball (0:Plane) r,y j*Laplacian.laplacian u y)/r^3|≤_
    rw [abs_div,abs_of_pos (pow_pos hr.1 3)]
    refine (mul_le_mul_of_nonneg_left ((div_le_div_iff_of_pos_right (pow_pos hr.1 3)).2 hQ)
      (by positivity)).trans_eq ?_
    field_simp [hr.1.ne']
    nlinarith [hsr]
  have hboundary : |F R|≤surfaceMass*M/R := by
    have H := norm_integral_le_of_norm_le_const (μ:=surfaceMeasure 2)
      (f:=fun w : UnitSphere 2=>(R•(w:Plane)) j*u (R•(w:Plane)))
      (C:=R*M) (by
        filter_upwards with w
        rw [Real.norm_eq_abs,abs_mul]
        have h1 : |(R•(w:Plane)) j|≤R := by
          have h := PiLp.norm_apply_le (R•(w:Plane)) j
          simpa [Real.norm_eq_abs,norm_smul,abs_of_pos hR,unitSphere_norm] using h
        exact mul_le_mul h1 (hbound _ (by
          simp [mem_closedBall,dist_zero_right,norm_smul,abs_of_pos hR]))
          (abs_nonneg _) hR.le)
    change |sphereIntegral (fun y:Plane=>y j*u y) R/R^2|≤_
    rw [abs_div,abs_of_pos (sq_pos_of_pos hR)]
    apply (div_le_iff₀ (sq_pos_of_pos hR)).2
    change |∫ w : UnitSphere 2,(R•(w:Plane)) j*u (R•(w:Plane)) ∂surfaceMeasure 2|≤_
    have HB : |∫ w : UnitSphere 2,(R•(w:Plane)) j*u (R•(w:Plane)) ∂surfaceMeasure 2|≤R*M*surfaceMass :=
      by simpa only [Real.norm_eq_abs,surfaceMass] using H
    exact HB.trans_eq (by field_simp [hR.ne'])
  have hd : |d|≤surfaceMass*M/R+2*Real.sqrt R*C := by
    have e : d=F R-(F R-d) := by ring
    rw [e]
    exact (abs_sub _ _).trans (add_le_add hboundary hE)
  change |(surfaceMass/2)*partialDeriv j u 0|≤_ at hd
  rw [abs_mul,abs_of_pos (div_pos surfaceMass_pos (by norm_num))] at hd
  apply (le_div_iff₀ (div_pos surfaceMass_pos (by norm_num))).2
  simpa [C,mul_comm,mul_left_comm,mul_assoc] using hd

/-- Localizing the signed derivative estimate by an actual smooth disk
extension; the source and boundary data remain those of the original
function. -/
theorem signed_poisson_partial_bound {u : Plane→ℝ} {x : Plane} {r R M : ℝ}
    (hr : 0<r) (hrR : r<R) (hu : ContDiffOn ℝ ∞ u (ball x R))
    (hbound : ∀ y∈closedBall x r, |u y|≤M) (j : Fin 2) :
    |partialDeriv j u x|≤
      (surfaceMass*M/r+2*Real.sqrt r*(surfaceMass/2)^(3/4:ℝ)*
        diskFourthNorm (Laplacian.laplacian u) x r)/(surfaceMass/2) := by
  obtain ⟨v,hv,hev,hlap⟩ := exists_smooth_disk_extension hr hrR hu
  let w (y : Plane) := v (y+x)
  have hw : ContDiff ℝ ∞ w := hv.comp (contDiff_id.add contDiff_const)
  have hb (y : Plane) (hy : y∈closedBall (0:Plane) r) : |w y|≤M := by
    have hy' : y+x∈closedBall x r := by simpa [mem_closedBall,dist_zero_right,dist_eq_norm] using hy
    rw [show w y=u (y+x) from hev hy']
    exact hbound _ hy'
  have H := signed_poisson_partial_bound_origin hw j hr hb
  have e : v=ᶠ[𝓝 x] u := by
    filter_upwards [Metric.ball_mem_nhds x hr] with y hy
    exact hev (ball_subset_closedBall hy)
  have hgrad : partialDeriv j w 0=partialDeriv j u x := by
    unfold partialDeriv
    rw [show fderiv ℝ w 0=fderiv ℝ v (0+x) from fderiv_comp_add_right (f:=v) (x:=0) x,zero_add,e.fderiv_eq]
  have hsource : diskFourthNorm (Laplacian.laplacian w) 0 r=
      diskFourthNorm (Laplacian.laplacian u) x r := by
    unfold diskFourthNorm
    congr 1
    simp_rw [show Laplacian.laplacian w=fun y=>Laplacian.laplacian v (y+x)
      from funext (laplacian_translate v x)]
    rw [integral_ball_translate (fun y=>|Laplacian.laplacian v y|^(4:ℝ))]
    apply setIntegral_congr_fun measurableSet_ball
    intro y hy
    change |Laplacian.laplacian v y|^(4:ℝ)=|Laplacian.laplacian u y|^(4:ℝ)
    rw [hlap hy]
  rwa [hgrad,hsource] at H

theorem signed_poisson_fderiv_bound {u : Plane→ℝ} {x : Plane} {r R M : ℝ}
    (hr : 0<r) (hrR : r<R) (hu : ContDiffOn ℝ ∞ u (ball x R))
    (hbound : ∀ y∈closedBall x r, |u y|≤M) :
    ‖fderiv ℝ u x‖≤
      2*((surfaceMass*M/r+2*Real.sqrt r*(surfaceMass/2)^(3/4:ℝ)*
        diskFourthNorm (Laplacian.laplacian u) x r)/(surfaceMass/2)) := by
  let B := (surfaceMass*M/r+2*Real.sqrt r*(surfaceMass/2)^(3/4:ℝ)*
        diskFourthNorm (Laplacian.laplacian u) x r)/(surfaceMass/2)
  have hB : ∀ j : Fin 2, |partialDeriv j u x|≤B :=
    fun j=>signed_poisson_partial_bound hr hrR hu hbound j
  have hp : 0≤B := (abs_nonneg _).trans (hB 0)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [Real.norm_eq_abs,directional_eq_sum]
  calc
    |∑ i : Fin 2, v i*partialDeriv i u x| ≤ ∑ i : Fin 2, |v i*partialDeriv i u x| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 2, ‖v‖*B := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i)
        (hB i) (abs_nonneg _) (norm_nonneg _)
    _ = 2*B*‖v‖ := by simp; ring


end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
