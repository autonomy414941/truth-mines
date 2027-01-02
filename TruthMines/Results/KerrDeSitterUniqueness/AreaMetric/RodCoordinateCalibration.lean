module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.AreaBridgeGeometry
import Mathlib.Tactic

/-! # The intrinsic collapsed-axis distance controls genuine interior
coordinates. A second independent scalar test, x sin² y, complements
the cos y height test. Both derivatives are dominated by the area line
element all the way to the collapsed axes; the metric is thus a
genuine distance at each regular point without assuming a metric
topology at the singular rods. -/
@[expose] public noncomputable section
open Set Filter Metric
open scoped ENNReal Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
local notation "Plane" => (ℝ × ℝ)
local notation "Dπ" => (Set.prod (Icc (0:ℝ) Real.pi) (Icc 0 Real.pi))

def horizontalRodTest (p:Plane):ℝ:=p.1*(Real.sin p.2)^2

theorem horizontal_rod_calibration {μ C:ℝ}{F:Fields}(hm:0<μ)(C0:0<C)
    (cont:Continuous (completionDensity F))
    (density:∀p∈Dπ,Real.sin p.2≤C*|completionDensity F p|)
    {p q:Plane}(hp:p∈Dπ)(hq:q∈Dπ):
    |horizontalRodTest q-horizontalRodTest p|≤
      (μ⁻¹+2*Real.pi)*C*finiteAreaDistance μ F Dπ p q := by
  have Freg:=cont.continuousOn (s:=Dπ)
  have hD:Convex ℝ Dπ:=(convex_Icc _ _).prod (convex_Icc _ _)
  have hK:IsCompact Dπ:=isCompact_Icc.prod isCompact_Icc
  obtain ⟨K,bnd⟩:=exists_areaDistance_bound (μ:=μ) hD hK Freg
  have fin:areaDistance μ F Dπ p q≠⊤:=ne_top_of_le_ne_top ENNReal.ofReal_ne_top (bnd p hp q hq)
  have Hs:ContDiff ℝ 1 horizontalRodTest:=
    contDiff_fst.mul ((Real.contDiff_sin.comp contDiff_snd).pow 2)
  let B:=μ⁻¹+2*Real.pi
  have B0:0≤B:=by dsimp [B];positivity
  apply areaDistance_test_bound Freg (fun _ _=>Hs.contDiffAt) (mul_nonneg B0 C0.le) ?_ fin
  intro z hz v
  have dX:HasFDerivAt (fun p:Plane=>p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) z:=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have dS:HasFDerivAt (fun p:Plane=>Real.sin p.2) (Real.cos z.2•ContinuousLinearMap.snd ℝ ℝ ℝ) z:=
    (Real.hasDerivAt_sin z.2).comp_hasFDerivAt z (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have d:HasFDerivAt horizontalRodTest
      ((Real.sin z.2)^2•ContinuousLinearMap.fst ℝ ℝ ℝ+
        (z.1*(2*Real.sin z.2*Real.cos z.2))•ContinuousLinearMap.snd ℝ ℝ ℝ) z:=by
    convert dX.mul (dS.pow 2) using 1
    · rfl
    · apply ContinuousLinearMap.ext
      intro w
      simp only [add_apply,smul_apply,smul_eq_mul]
      norm_num [nsmul_eq_mul] <;> ring
  rw [d.fderiv]
  change |Real.sin z.2^2*v.1+(z.1*(2*Real.sin z.2*Real.cos z.2))*v.2|≤_
  let R:=Real.sqrt ((μ*v.1)^2+v.2^2)
  have R0:0≤R:=Real.sqrt_nonneg _
  have Y:|v.2|≤R:=by
    rw [←Real.sqrt_sq_eq_abs];exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  have X:|v.1|≤μ⁻¹*R:=by
    have H:|μ*v.1|≤R:=by rw [←Real.sqrt_sq_eq_abs];exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    rw [abs_mul,abs_of_pos hm] at H
    rw [←div_eq_inv_mul]
    exact (le_div_iff₀ hm).mpr (by linarith only [H])
  have s0:0≤Real.sin z.2:=Real.sin_nonneg_of_nonneg_of_le_pi hz.2.1 hz.2.2
  have s1:Real.sin z.2≤1:=Real.sin_le_one _
  have Z:|z.1|≤Real.pi:=by rw [abs_of_nonneg hz.1.1];exact hz.1.2
  have A:|Real.sin z.2^2*v.1|≤Real.sin z.2*(μ⁻¹*R):=by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_left X (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (by nlinarith only [mul_nonneg s0 (sub_nonneg.mpr s1)]) (by positivity))
  have B':|z.1*(2*Real.sin z.2*Real.cos z.2)*v.2|≤2*Real.pi*Real.sin z.2*R:=by
    rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg (by norm_num:(0:ℝ)≤2),abs_of_nonneg s0]
    have E:=mul_le_mul Z (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one z.2) (by positivity:0≤2*Real.sin z.2))
      (by positivity) Real.pi_pos.le
    have E':=mul_le_mul E Y (abs_nonneg _) (by positivity:0≤Real.pi*(2*Real.sin z.2*1))
    convert E' using 1 <;> ring
  calc _ ≤ |Real.sin z.2^2*v.1|+|z.1*(2*Real.sin z.2*Real.cos z.2)*v.2|:=abs_add_le _ _
       _ ≤ Real.sin z.2*(μ⁻¹*R)+2*Real.pi*Real.sin z.2*R:=add_le_add A B'
       _ = B*Real.sin z.2*R:=by dsimp [B];ring
       _ ≤ (B*C)*areaSpeed μ F z v:=by
         have h:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (density z hz) B0) R0
         unfold areaSpeed
         simpa [R,mul_assoc] using h

theorem rod_distance_separates_regular {μ C:ℝ}{F:Fields}(hm:0<μ)(C0:0<C)
    (cont:Continuous (completionDensity F))
    (density:∀p∈Dπ,Real.sin p.2≤C*|completionDensity F p|)
    {p q:Plane}(hp:p∈Dπ)(hq:q∈Dπ)
    (py:p.2∈Ioo 0 Real.pi)(dist:finiteAreaDistance μ F Dπ p q=0):p=q:=by
  have h:=height_calibration (μ:=μ) Real.pi_pos.le C0 cont density hp hq
  have k:=horizontal_rod_calibration hm C0 cont density hp hq
  change |Real.cos q.2-Real.cos p.2|≤C*finiteAreaDistance μ F Dπ p q at h
  rw [dist,mul_zero,abs_nonpos_iff] at h
  rw [dist,mul_zero,abs_nonpos_iff] at k
  have Y:p.2=q.2:=
    Real.strictAntiOn_cos.injOn hp.2 hq.2 (sub_eq_zero.mp h).symm
  have sin0:0<Real.sin p.2:=Real.sin_pos_of_pos_of_lt_pi py.1 py.2
  have E:=sub_eq_zero.mp k
  unfold horizontalRodTest at E
  rw [←Y] at E
  exact Prod.ext (mul_right_cancel₀ (pow_ne_zero _ sin0.ne') E.symm) Y

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
