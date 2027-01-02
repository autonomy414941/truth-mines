module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.NormalAreaDistanceExact
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! # Distance-realizing arcs and rigidity in a normal chart

A constant-speed shortest arc satisfies the exact distance identity
on every subdivision. Applying the equality case of the native Gauss
lemma to a shortest arc between two points of a fixed normal chart
with increasing radial distance forces its normalized logarithmic
coordinate to be constant. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory
open scoped ENNReal Interval Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
local notation "Plane" => (ℝ × ℝ)

theorem finiteAreaDistance_triangle {μ : ℝ} {F : Fields} {D : Set Plane}
    (hD:Convex ℝ D) (hK:IsCompact D) (hF:ContinuousOn (completionDensity F) D)
    {p q r:Plane} (hp:p∈D) (hq:q∈D) (hr:r∈D) :
    finiteAreaDistance μ F D p r≤finiteAreaDistance μ F D p q+finiteAreaDistance μ F D q r := by
  obtain ⟨C,hC⟩:=exists_areaDistance_bound (μ:=μ) hD hK hF
  have N(x y:Plane)(hx:x∈D)(hy:y∈D):areaDistance μ F D x y≠⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hC x hx y hy)
  have T:=ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨N p q hp hq,N q r hq hr⟩)
    (areaDistance_triangle μ F D p q r)
  rwa [ENNReal.toReal_add (N p q hp hq) (N q r hq hr)] at T

theorem constantSpeed_subarc_distance {μ:ℝ} {F:Fields} {D:Set Plane}
    (hD:Convex ℝ D) (hK:IsCompact D) (hF:ContinuousOn (completionDensity F) D)
    {γ:ℝ→Plane}
    (reg:∀ t∈Icc (0:ℝ) 1,ContDiffAt ℝ 1 γ t)
    (image:MapsTo γ (Icc 0 1) D) {m:ℝ} (hm:0≤m)
    (speed:∀t∈Icc (0:ℝ) 1,areaSpeed μ F (γ t) (deriv γ t)=m)
    {a b:ℝ}(ha:0≤a)(hb:b≤1)(hab:a≤b) :
    finiteAreaDistance μ F D (γ a) (γ b)≤(b-a)*m := by
  have inI(t:ℝ)(ht:t∈Icc (0:ℝ) 1):(b-a)*t+a∈Icc (0:ℝ) 1 := by
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hab) ht.1) ha
    · calc _ ≤ (b-a)*1+a := by gcongr;exact ht.2
           _ ≤ 1 := by linarith
  have hI:MapsTo (arcSection γ a b) (Icc (0:ℝ) 1) D := fun _ ht=>image (inI _ ht)
  have hR(t:ℝ)(ht:t∈Icc (0:ℝ) 1):ContDiffAt ℝ 1 (arcSection γ a b) t :=
    (reg _ (inI t ht)).comp t ((contDiffAt_const.mul contDiffAt_id).add contDiffAt_const)
  have L:=areaDistance_le (HasAreaChain.arc (μ:=μ) (F:=F) (arcSection γ a b) hR hI)
  have eq0:arcSection γ a b 0=γ a:=by simp [arcSection]
  have eq1:arcSection γ a b 1=γ b:=by simp [arcSection]
  rw [eq0,eq1,section_length μ F hF reg image ha hb hab] at L
  have E:∀t∈uIcc a b,areaSpeed μ F (γ t) (deriv γ t)=m := by
    rw [uIcc_of_le hab]
    exact fun t ht=>speed t ⟨ha.trans ht.1,ht.2.trans hb⟩
  rw [intervalIntegral.integral_congr E,intervalIntegral.integral_const] at L
  have T:=ENNReal.toReal_mono ENNReal.ofReal_ne_top L
  change (areaDistance μ F D (γ a) (γ b)).toReal≤(ENNReal.ofReal ((b-a)*m)).toReal at T
  rwa [ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hab) hm)] at T

/-- All subarcs of a shortest arc have exactly their proportional length.
The statement includes a zero-speed arc. -/
theorem constantSpeed_minimizer_subarc {μ:ℝ} {F:Fields} {D:Set Plane}
    (hD:Convex ℝ D) (hK:IsCompact D) (hF:ContinuousOn (completionDensity F) D)
    {γ:ℝ→Plane}
    (reg:∀ t∈Icc (0:ℝ) 1,ContDiffAt ℝ 1 γ t)
    (image:MapsTo γ (Icc 0 1) D) {m:ℝ} (hm:0≤m)
    (speed:∀t∈Icc (0:ℝ) 1,areaSpeed μ F (γ t) (deriv γ t)=m)
    (minim:finiteAreaDistance μ F D (γ 0) (γ 1)=m)
    {a b:ℝ}(ha:0≤a)(hb:b≤1)(hab:a≤b) :
    finiteAreaDistance μ F D (γ a) (γ b)=(b-a)*m := by
  have h0:=image (left_mem_Icc.2 zero_le_one)
  have h1:=image (right_mem_Icc.2 zero_le_one)
  have hA:=image (show a∈Icc (0:ℝ) 1 from ⟨ha,hab.trans hb⟩)
  have hB:=image (show b∈Icc (0:ℝ) 1 from ⟨ha.trans hab,hb⟩)
  have A:=constantSpeed_subarc_distance hD hK hF reg image hm speed (a:=0) (b:=a) le_rfl (hab.trans hb) ha
  have B:=constantSpeed_subarc_distance hD hK hF reg image hm speed ha hb hab
  have C:=constantSpeed_subarc_distance hD hK hF reg image hm speed (a:=b) (b:=1) (ha.trans hab) le_rfl hb
  have T1:=finiteAreaDistance_triangle (μ:=μ) hD hK hF h0 hA h1
  have T2:=finiteAreaDistance_triangle (μ:=μ) hD hK hF hA hB h1
  apply le_antisymm B
  rw [minim] at T1
  linarith only [A,C,T1,T2]

namespace ConformalNormalChart
variable {μ : ℝ} {a : Plane→ℝ} {p : Plane} {hm : μ≠0} {ha : ContDiff ℝ ∞ a}
variable (N : ConformalNormalChart hm a ha p)

theorem increasing_radial_arc_has_constant_direction
    {γ:ℝ→Plane} {r m:ℝ} (hr:0<r) (hr1:0<r+m)
    (reg:∀t∈Icc (0:ℝ) 1,ContDiffAt ℝ 1 γ t)
    (inside:MapsTo γ (Icc (0:ℝ) 1) N.exp.target)
    (rad:∀t∈Icc (0:ℝ) 1,radialNorm μ a p (N.exp.symm (γ t))=r+t*m)
    (speed:∀t∈Icc (0:ℝ) 1,conformalAreaPair μ a (γ t) (deriv γ t) (deriv γ t)=m^2) :
    ∀t∈Icc (0:ℝ) 1,N.exp.symm (γ t)=((r+t*m)/r)•N.exp.symm (γ 0) := by
  let v:=fun t:ℝ=>N.exp.symm (γ t)
  let R:=fun t:ℝ=>radialNorm μ a p (v t)
  let u:=fun t:ℝ=>(R t)⁻¹•v t
  have positive(t:ℝ)(ht:t∈Icc (0:ℝ) 1):0<R t := by
    change 0<radialNorm μ a p (N.exp.symm (γ t))
    rw [rad t ht]
    by_cases h:0≤m
    · exact add_pos_of_pos_of_nonneg hr (mul_nonneg ht.1 h)
    · calc 0<r+m:=hr1
           _≤r+t*m:=by nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) (neg_nonneg.mpr (le_of_not_ge h))]
  have d(t:ℝ)(ht:t∈Ioo (0:ℝ) 1):HasDerivAt u 0 t := by
    have ht':t∈Icc (0:ℝ) 1:=Ioo_subset_Icc_self ht
    have T:=inside ht'
    have H:=N.exp.map_target T
    have hE:=((N.smooth.contDiffAt (N.exp.open_source.mem_nhds H))).differentiableAt (by simp)
    have hL:=((N.smoothLog.contDiffAt (N.exp.open_target.mem_nhds T))).differentiableAt (by simp)
    have hg: DifferentiableAt ℝ γ t:=(reg t ht').differentiableAt (by norm_num)
    have G(w:Plane):conformalAreaPair μ a (γ t) (fderiv ℝ N.exp (v t) (v t)) (fderiv ℝ N.exp (v t) w)=
        conformalAreaPair μ a p (v t) w := by
      have E:=N.gauss (v t) H w
      rw [show N.exp (v t)=γ t from N.exp.right_inv T] at E
      exact E
    have nz:v t≠0 := by
      intro e
      have z:=positive t ht'
      change 0<radialNorm μ a p (v t) at z
      rw [e] at z
      simp [radialNorm] at z
    have hEq : R=ᶠ[𝓝 t] fun s=>r+s*m := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact rad s (Ioo_subset_Icc_self hs)
    have dR:HasDerivAt R m t := by
      apply HasDerivAt.congr_of_eventuallyEq _ hEq
      simpa using ((hasDerivAt_id t).mul_const m).const_add r
    exact normal_direction_derivative_zero hm T hE hL hg G nz dR (speed t ht')
  have vc : ContinuousOn v (Icc (0:ℝ) 1) :=
    N.smoothLog.continuousOn.comp (fun t ht=>(reg t ht).continuousAt.continuousWithinAt) inside
  have Rc : ContinuousOn R (Icc (0:ℝ) 1) := by
    exact (((continuousOn_const (c:=conformalAreaPair μ a p)).clm_apply vc).clm_apply vc).sqrt
  have uc : ContinuousOn u (Icc (0:ℝ) 1) :=
    (Rc.inv₀ (fun t ht=>(positive t ht).ne')).smul vc
  obtain ⟨c,hc⟩:=isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    (convex_Ioo (0:ℝ) 1).isPreconnected
    (fun t ht=>(d t ht).differentiableAt.differentiableWithinAt)
    (fun t ht=>(d t ht).deriv)
  have A : EqOn u (fun _=>c) (Icc (0:ℝ) 1) := by
    rw [←closure_Ioo (by norm_num : (0:ℝ)≠1)]
    apply ContinuousWithinAt.eqOn_const_closure ?_ hc
    intro t ht
    rw [closure_Ioo (by norm_num : (0:ℝ)≠1)] at ht
    exact (uc t ht).mono Ioo_subset_Icc_self
  intro t ht
  have ht0:(0:ℝ)∈Icc 0 1:=left_mem_Icc.2 zero_le_one
  have E: u t=u 0 := (A ht).trans (A ht0).symm
  change (R t)⁻¹•v t=(R 0)⁻¹•v 0 at E
  have F:=congrArg (fun x:Plane=>R t • x) E
  rw [smul_smul,mul_inv_cancel₀ (positive t ht).ne',one_smul,smul_smul] at F
  change _=(radialNorm μ a p (N.exp.symm (γ t))*(radialNorm μ a p (N.exp.symm (γ 0)))⁻¹)•_ at F
  rw [rad t ht,rad 0 ht0,zero_mul,add_zero,←div_eq_mul_inv] at F
  exact F


/-- A shortest arc whose endpoints satisfy equality in the radial triangle
inequality must stay on a single ray of the native Gauss chart. The arc may
be followed outwards or inwards. No smoothness of the distance function,
other than the proven exact normal coordinate identity, is assumed. -/
theorem minimizing_arc_same_ray {F:Fields} {D:Set Plane}
    (hD:Convex ℝ D) (hK:IsCompact D) (hF:ContinuousOn (completionDensity F) D)
    (hp:p∈D) {γ:ℝ→Plane}
    (reg:∀t∈Icc (0:ℝ) 1,ContDiffAt ℝ 1 γ t)
    (image:MapsTo γ (Icc (0:ℝ) 1) D)
    (inside:MapsTo γ (Icc (0:ℝ) 1) N.exp.target)
    (positive:∀t∈Icc (0:ℝ) 1,0<F.axial (γ t))
    (same:∀t∈Icc (0:ℝ) 1,a (γ t)=F.k (γ t))
    (exactRadial:∀t∈Icc (0:ℝ) 1,
      finiteAreaDistance μ F D p (γ t)=radialNorm μ a p (N.exp.symm (γ t)))
    {r m:ℝ} (hr:0<r) (hr1:0<r+m)
    (start:finiteAreaDistance μ F D p (γ 0)=r)
    (finish:finiteAreaDistance μ F D p (γ 1)=r+m)
    (shortest:finiteAreaDistance μ F D (γ 0) (γ 1)=|m|)
    (speed:∀t∈Icc (0:ℝ) 1,areaSpeed μ F (γ t) (deriv γ t)=|m|) :
    N.exp.symm (γ 1)=((r+m)/r)•N.exp.symm (γ 0) := by
  have h0:(0:ℝ)∈Icc 0 1:=left_mem_Icc.2 zero_le_one
  have h1:(1:ℝ)∈Icc 0 1:=right_mem_Icc.2 zero_le_one
  have energy (t:ℝ)(ht:t∈Icc (0:ℝ) 1):
      conformalAreaPair μ a (γ t) (deriv γ t) (deriv γ t)=m^2 := by
    rw [pair_eval,same t ht]
    change areaMetric μ F (γ t) (deriv γ t) (deriv γ t)=_
    rw [←areaSpeed_sq μ F (positive t ht),speed t ht,sq_abs]
  have rad (t:ℝ)(ht:t∈Icc (0:ℝ) 1):
      radialNorm μ a p (N.exp.symm (γ t))=r+t*m := by
    rw [←exactRadial t ht]
    have A:=constantSpeed_minimizer_subarc hD hK hF reg image (abs_nonneg m) speed shortest le_rfl ht.2 ht.1
    have B:=constantSpeed_minimizer_subarc hD hK hF reg image (abs_nonneg m) speed shortest ht.1 le_rfl ht.2
    have sym (u v:Plane):finiteAreaDistance μ F D u v=finiteAreaDistance μ F D v u := by
      unfold finiteAreaDistance;rw [areaDistance_symm μ F D]
    by_cases mn:0≤m
    · rw [abs_of_nonneg mn] at A B
      have U:=finiteAreaDistance_triangle (μ:=μ) hD hK hF hp (image h0) (image ht)
      have L:=finiteAreaDistance_triangle (μ:=μ) hD hK hF hp (image ht) (image h1)
      linarith only [A,B,U,L,start,finish]
    · rw [abs_of_nonpos (le_of_not_ge mn)] at A B
      have U:=finiteAreaDistance_triangle (μ:=μ) hD hK hF hp (image h1) (image ht)
      have L:=finiteAreaDistance_triangle (μ:=μ) hD hK hF hp (image ht) (image h0)
      rw [sym (γ 1) (γ t)] at U
      rw [sym (γ t) (γ 0)] at L
      linarith only [A,B,U,L,start,finish]
  have T:=N.increasing_radial_arc_has_constant_direction hr hr1 reg inside rad energy 1 h1
  simpa only [one_mul] using T

end ConformalNormalChart
end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
