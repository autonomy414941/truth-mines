module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.CompactAreaDistance
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic

/-! # The true distance squared is bounded by actual area energy

For any regular curve staying in the domain, a reparametrization gives
its original intrinsic length (no minimizing assumption). The elementary
integral variance inequality bounds the square of that length by the
time interval times its actual metric energy. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped ENNReal Interval ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
local notation "Plane" => (ℝ × ℝ)

theorem interval_squareMean_bound {r:ℝ} (hr:0<r) {f:ℝ→ℝ} (hf:ContinuousOn f (Icc 0 r)) :
    (∫ t in (0:ℝ)..r,f t)^2≤r*(∫ t in (0:ℝ)..r,(f t)^2) := by
  let A:=∫t in (0:ℝ)..r,f t
  let m:=A/r
  have I:IntervalIntegrable f volume 0 r:=hf.intervalIntegrable_of_Icc hr.le
  have I2:IntervalIntegrable (fun t=>f t^2) volume 0 r:=(hf.pow 2).intervalIntegrable_of_Icc hr.le
  have C:0≤∫t in (0:ℝ)..r,(f t-m)^2:=intervalIntegral.integral_nonneg hr.le (fun _ _=>sq_nonneg _)
  have E : (fun t=> (f t-m)^2)=(fun t=>f t^2-(2*m)*f t+m^2) := funext fun t=>by ring
  rw [E,intervalIntegral.integral_add (I2.sub (I.const_mul _)) intervalIntegrable_const,
    intervalIntegral.integral_sub I2 (I.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const] at C
  change 0≤(∫t in (0:ℝ)..r,f t^2)-2*m*A+(r-0)*m^2 at C
  rw [sub_zero] at C
  change A^2≤_
  have E':r*((∫t in (0:ℝ)..r, f t^2)-2*m*A+r*m^2)=r*(∫t in (0:ℝ)..r,f t^2)-A^2:=by
    dsimp [m];field_simp [hr.ne'];ring
  have H:=mul_nonneg hr.le C
  rw [E'] at H
  linarith

theorem interval_arc_distance {μ:ℝ} {F:Fields} {D:Set Plane}
    (hF:ContinuousOn (completionDensity F) D) {r:ℝ}(hr:0<r)
    {γ:ℝ→Plane} (reg:∀t∈Icc (0:ℝ) r,ContDiffAt ℝ 1 γ t)
    (inside:MapsTo γ (Icc 0 r) D) :
    finiteAreaDistance μ F D (γ 0) (γ r)≤∫ t in (0:ℝ)..r,areaSpeed μ F (γ t) (deriv γ t) := by
  let β:=fun t:ℝ=>γ (r*t)
  have map(t:ℝ)(ht:t∈Icc (0:ℝ) 1):r*t∈Icc (0:ℝ) r:=
    ⟨mul_nonneg hr.le ht.1,by simpa using mul_le_mul_of_nonneg_left ht.2 hr.le⟩
  have sm(t:ℝ)(ht:t∈Icc (0:ℝ) 1):ContDiffAt ℝ 1 β t :=
    (reg _ (map t ht)).comp t (contDiffAt_const.mul contDiffAt_id)
  have im:MapsTo β (Icc (0:ℝ) 1) D:=fun t ht=>inside (map t ht)
  have d(t:ℝ)(ht:t∈Icc (0:ℝ) 1):HasDerivAt β (r•deriv γ (r*t)) t:=by
    have A:HasDerivAt (fun s:ℝ=>r*s) r t:=by simpa using (hasDerivAt_id t).const_mul r
    exact (((reg _ (map t ht)).differentiableAt (by norm_num)).hasDerivAt).scomp t A
  have L:=areaDistance_le (HasAreaChain.arc (μ:=μ) (F:=F) β sm im)
  have e0:β 0=γ 0:=by simp [β]
  have e1:β 1=γ r:=by simp [β]
  rw [e0,e1,areaArcLength_eq_integral μ F hF sm im] at L
  let f:=fun t=>areaSpeed μ F (γ t) (deriv γ t)
  have H(t:ℝ)(ht:t∈uIcc (0:ℝ) 1):areaSpeed μ F (β t) (deriv β t)=r*f (r*t) := by
    rw [uIcc_of_le zero_le_one] at ht
    rw [(d t ht).deriv,areaSpeed_smul μ F _ _ hr.le]
  rw [intervalIntegral.integral_congr H,intervalIntegral.integral_const_mul] at L
  change _≤ENNReal.ofReal (r•(∫ t in (0:ℝ)..1,f (r*t))) at L
  rw [intervalIntegral.smul_integral_comp_mul_left, mul_zero,mul_one] at L
  have E:=ENNReal.toReal_mono ENNReal.ofReal_ne_top L
  have N:0≤∫ t in (0:ℝ)..r,f t :=intervalIntegral.integral_nonneg hr.le (fun _ _=>areaSpeed_nonneg μ F _ _)
  rwa [ENNReal.toReal_ofReal N] at E

theorem area_energy_upper_distance_squared {μ:ℝ} {F:Fields} {D:Set Plane}
    (hF:ContinuousOn (completionDensity F) D) {r:ℝ}(hr:0<r)
    {γ:ℝ→Plane} (reg:∀t∈Icc (0:ℝ) r,ContDiffAt ℝ 1 γ t)
    (inside:MapsTo γ (Icc 0 r) D)
    (positive:∀t∈Icc (0:ℝ) r,0<F.axial (γ t)) :
    (finiteAreaDistance μ F D (γ 0) (γ r))^2≤
      r*(∫t in (0:ℝ)..r,areaMetric μ F (γ t) (deriv γ t) (deriv γ t)) := by
  let f:=fun t=>areaSpeed μ F (γ t) (deriv γ t)
  have A:=interval_arc_distance (μ:=μ) hF hr reg inside
  have N:0≤ ∫t in (0:ℝ)..r,f t:=intervalIntegral.integral_nonneg hr.le (fun _ _=>areaSpeed_nonneg μ F _ _)
  have B: (finiteAreaDistance μ F D (γ 0) (γ r))^2≤(∫t in (0:ℝ)..r,f t)^2 :=
    (sq_le_sq₀ ENNReal.toReal_nonneg N).2 A
  have cf:ContinuousOn f (Icc 0 r) := by
    have d:ContinuousOn (deriv γ) (Icc (0:ℝ) r) := by
      have k:ContDiffOn ℝ 1 γ (Icc (0:ℝ) r):=fun t ht=>(reg t ht).contDiffWithinAt
      have u:=uniqueDiffOn_Icc hr
      refine (k.continuousOn_derivWithin u le_rfl).congr ?_
      intro t ht
      exact (((reg t ht).differentiableAt (by norm_num)).derivWithin (u t ht)).symm
    have c:ContinuousOn γ (Icc (0:ℝ) r):=fun t ht=>(reg t ht).continuousAt.continuousWithinAt
    unfold f areaSpeed
    exact ((hF.comp c inside).abs).mul ((((continuousOn_const.mul d.fst).pow 2).add (d.snd.pow 2)).sqrt)
  have V:=interval_squareMean_bound hr cf
  refine B.trans (V.trans_eq ?_)
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hr.le] at ht
  exact areaSpeed_sq μ F (positive t ht) (deriv γ t)

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
