module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.ConformalGeodesicEquation
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.NormalAreaDistanceExact
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.SmallGeodesicHalfPlane
import Mathlib.Tactic

/-! # Normal rays in a regular reflected conformal half-domain

A short true native radial geodesic has a scalar homogeneous normal
equation with small coefficients. The bounds come from the genuine
constant metric energy and the smooth reflection-even coefficient.
A local geodesic with endpoints on one side cannot cross out and back. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Set Filter Metric
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
local notation "Plane" => (ℝ × ℝ)

namespace ConformalNormalChart
variable {μ : ℝ} {a : Plane→ℝ} {p : Plane} {hm : μ≠0} {ha : ContDiff ℝ ∞ a}
variable (N : ConformalNormalChart hm a ha p)

theorem radial_arc_acceleration {v:Plane} (hv:(2:ℝ)•v∈N.exp.source) :
    let γ:=fun t:ℝ=>N.exp (t•v)
    ∀t∈Icc (0:ℝ) 1,
    let q:=γ t
    let w:=deriv γ t
    HasDerivAt (deriv γ)
      (-(2*directional w a q)•w+(μ^2*w.1^2+w.2^2)•
        (μ⁻¹^2*orbitD 0 a q,orbitD 1 a q)) t := by
  dsimp only
  let γ:=fun t:ℝ=>N.exp (t•v)
  obtain ⟨η,geo,η0,ηv,η1,ray⟩:=N.radial ((2:ℝ)•v) hv
  let β:=fun s:ℝ=>η (s/2)
  intro t ht
  have tI:t/2∈Ioo (-1:ℝ) 1:=⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  have tI':t/2∈Ioo (-2:ℝ) 2:=⟨by linarith only [tI.1],by linarith only [tI.2]⟩
  have E:β=ᶠ[𝓝 t] γ := by
    have h:ContinuousAt (fun s:ℝ=>s/2) t:=continuous_id.continuousAt.div_const 2
    filter_upwards [h.tendsto.eventually (isOpen_Ioo.mem_nhds tI)] with s hs
    change η (s/2)=N.exp (s•v)
    rw [ray _ (Ioo_subset_Icc_self hs),smul_smul,div_mul_cancel₀ _ (by norm_num: (2:ℝ)≠0)]
  have ηsm:ContDiffAt ℝ ∞ η (t/2):=
    (geo.1.contMDiffAt (isOpen_Ioo.mem_nhds tI')).contDiffAt
  have eqV:deriv β=ᶠ[𝓝 t] fun s=>(1/2:ℝ)•deriv η (s/2) := by
    have h:ContinuousAt (fun s:ℝ=>s/2) t:=continuous_id.continuousAt.div_const 2
    filter_upwards [h.tendsto.eventually ((ηsm.of_le (by simp: (1:ℕ∞ω)≤∞)).eventually (by norm_num))] with s hs
    have A:HasDerivAt (fun s:ℝ=>s/2) (1/2) s:=by simpa using (hasDerivAt_id s).div_const (2:ℝ)
    exact (((hs.differentiableAt (by norm_num)).hasDerivAt).scomp s A).deriv
  have dE:deriv γ=ᶠ[𝓝 t] fun s=>(1/2:ℝ)•deriv η (s/2):=E.symm.deriv.trans eqV
  have A:=native_conformal_geodesic_acceleration hm a ha N.D N.compatible N.torsionFree geo tI'
  let V:=deriv η (t/2)
  let q:=η (t/2)
  have D0:HasDerivAt (fun s:ℝ=>s/2) (1/2) t:=by simpa using (hasDerivAt_id t).div_const (2:ℝ)
  dsimp only at A
  have H:=((A.scomp t D0).const_smul (1/2:ℝ)).congr_of_eventuallyEq dE
  change HasDerivAt (deriv γ)
    (-(2*directional (deriv γ t) a (γ t))•deriv γ t+
      (μ^2*(deriv γ t).1^2+(deriv γ t).2^2)•(μ⁻¹^2*orbitD 0 a (γ t),orbitD 1 a (γ t))) t
  have qG:γ t=q:=E.self_of_nhds.symm
  have wG:deriv γ t=(1/2:ℝ)•V:=dE.self_of_nhds
  rw [qG,wG]
  convert H using 1
  have scalar:directional ((1/2:ℝ)•V) a q=(1/2:ℝ)*directional V a q:=by
    unfold directional;rw [map_smul];rfl
  rw [scalar]
  apply Prod.ext <;> simp [smul_smul,smul_eq_mul,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd] <;> ring

theorem radial_arc_halfplane {v:Plane} (hv:v∈N.exp.source) (hv2:(2:ℝ)•v∈N.exp.source)
    {edge L B C:ℝ} (L0:0≤L) (B0:0≤B) (C0:0≤C)
    {left:Bool} (pSide:if left then edge≤p.1 else p.1≤edge)
    (qSide:if left then edge≤(N.exp v).1 else (N.exp v).1≤edge)
    (tiny:2*(2*L*C+(1+μ⁻¹^2)*C ^ 2*B)<1)
    (derivBound:∀t∈Icc (0:ℝ) 1,‖fderiv ℝ a (N.exp (t•v))‖≤L)
    (normalBound:∀t∈Icc (0:ℝ) 1,
      |orbitD 0 a (N.exp (t•v))|≤B*|(N.exp (t•v)).1-edge|)
    (velocityBound:∀t∈Icc (0:ℝ) 1,‖deriv (fun s:ℝ=>N.exp (s•v)) t‖≤C) :
    ∀t∈Icc (0:ℝ) 1,if left then edge≤(N.exp (t•v)).1 else (N.exp (t•v)).1≤edge := by
  let γ:=fun t:ℝ=>N.exp (t•v)
  let x:=fun t:ℝ=>(γ t).1-edge
  let u:=fun t:ℝ=>(deriv γ t).1
  let z:=fun t:ℝ=>
    -(2*directional (deriv γ t) a (γ t))*u t+
      (μ^2*(deriv γ t).1^2+(deriv γ t).2^2)*μ⁻¹^2*orbitD 0 a (γ t)
  obtain ⟨reg,energy⟩:=N.radial_arc_regular_energy hv
  have dx(t:ℝ)(ht:t∈Icc (0:ℝ) 1):HasDerivAt x (u t) t := by
    have A:HasDerivAt (fun s=>(γ s).1) ((deriv γ t).1) t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
        ((reg t ht).differentiableAt (by norm_num)).hasDerivAt
    exact A.sub_const edge
  have du(t:ℝ)(ht:t∈Icc (0:ℝ) 1):HasDerivAt u (z t) t := by
    have A:=N.radial_arc_acceleration hv2 t ht
    dsimp only at A
    have H := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t A
    change HasDerivAt u _ t at H
    convert H using 1
    change z t = (-(2*directional (deriv γ t) a (γ t))•deriv γ t+
      (μ^2*(deriv γ t).1^2+(deriv γ t).2^2)•
        (μ⁻¹^2*orbitD 0 a (γ t),orbitD 1 a (γ t))).1
    simp only [z,u,smul_eq_mul,Prod.fst_add,Prod.smul_fst]
    ring
  have eqn(t:ℝ)(ht:t∈Icc (0:ℝ) 1):
      |z t|≤(2*L*C+(1+μ⁻¹^2)*C ^ 2*B)*(|u t|+|x t|) := by
    have d:=derivBound t ht
    have vb:=velocityBound t ht
    let w:=deriv γ t
    have w1:|w.1|≤C:=(le_max_left _ _ : |w.1|≤max |w.1| |w.2|).trans (by simpa [Prod.norm_def,w,γ] using vb)
    have w2:|w.2|≤C:=(le_max_right _ _ : |w.2|≤max |w.1| |w.2|).trans (by simpa [Prod.norm_def,w,γ] using vb)
    have dw:|directional w a (γ t)|≤L*C := by
      change ‖fderiv ℝ a (γ t) w‖≤_
      exact ((fderiv ℝ a (γ t)).le_opNorm w).trans (mul_le_mul d vb (norm_nonneg _) L0)
    have Q:μ^2*w.1^2+w.2^2≤(μ^2+1)*C ^ 2 := by
      have W1:= (sq_le_sq₀ (abs_nonneg _) C0).2 w1
      have W2:= (sq_le_sq₀ (abs_nonneg _) C0).2 w2
      rw [sq_abs] at W1 W2
      nlinarith only [mul_le_mul_of_nonneg_left W1 (sq_nonneg μ),W2]
    have Q0:0≤μ^2*w.1^2+w.2^2:=by positivity
    have Q':(μ^2*w.1^2+w.2^2)*μ⁻¹^2≤(1+μ⁻¹^2)*C ^ 2 := by
      have h:=mul_le_mul_of_nonneg_right Q (sq_nonneg μ⁻¹)
      field_simp [hm] at h ⊢
      nlinarith only [h]
    have H:=abs_add_le (-(2*directional w a (γ t))*u t)
      ((μ^2*w.1^2+w.2^2)*μ⁻¹^2*orbitD 0 a (γ t))
    change |z t|≤_
    refine H.trans ?_
    rw [abs_mul,abs_neg,abs_mul,abs_of_nonneg (by norm_num:(0:ℝ)≤2),
      abs_mul (a:=(μ^2*w.1^2+w.2^2)*μ⁻¹^2),abs_of_nonneg (mul_nonneg Q0 (sq_nonneg μ⁻¹))]
    have h1:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left dw (by norm_num:0≤(2:ℝ))) (abs_nonneg (u t))
    have h2:=mul_le_mul Q' (normalBound t ht) (abs_nonneg _) (by positivity)
    nlinarith only [h1,h2,mul_nonneg (show 0≤2*L*C by positivity) (abs_nonneg (x t)),
      mul_nonneg (show 0≤(1+μ⁻¹^2)*C ^ 2*B by positivity) (abs_nonneg (u t))]
  cases left with
  | true =>
    simp only [Bool.true_eq, if_true] at pSide qSide ⊢
    have x0:0≤x 0:=by simpa only [x,γ,zero_smul,N.base,sub_nonneg] using pSide
    have x1:0≤x 1:=by simpa only [x,γ,one_smul,sub_nonneg] using qSide
    intro t ht
    exact sub_nonneg.mp (short_reflected_coordinate_nonnegative (by positivity) tiny dx du eqn x0 x1 t ht)
  | false =>
    simp only [Bool.false_eq_true, if_false] at pSide qSide ⊢
    have x0:0≤ -x 0:=by simpa only [x,γ,zero_smul,N.base,neg_nonneg,sub_nonpos] using pSide
    have x1:0≤ -x 1:=by simpa only [x,γ,one_smul,neg_nonneg,sub_nonpos] using qSide
    have H:=short_reflected_coordinate_nonnegative (f:=fun t=>-x t) (u:=fun t=>-u t) (v:=fun t=>-z t)
      (by positivity) tiny (fun t ht=>(dx t ht).neg) (fun t ht=>(du t ht).neg)
      (fun t ht=>by simpa only [abs_neg] using eqn t ht) x0 x1
    intro t ht
    exact sub_nonpos.mp (neg_nonneg.mp (H t ht))

end ConformalNormalChart
end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
