module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.PlaneNormalChart
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.SmoothRadialCutoff
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.LocalAreaTopology
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.WeightedCalculus
import Mathlib.Tactic

/-! # Sharp local lower distance in the genuine conformal metric

A smooth regularized radial potential is clipped before the edge of
a compact subset of the normal chart. Extending that potential by
a constant gives an admissible global differential test, including
for competing chains that leave the normal neighborhood. Passing
to the zero regularization yields the exact radial lower bound. -/
@[expose] public noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal Manifold ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
local notation "Plane" => (ℝ × ℝ)

def radialNorm (μ : ℝ) (a : Plane→ℝ) (p v : Plane) : ℝ :=
  Real.sqrt (conformalAreaPair μ a p v v)

private theorem radialReg_nonneg_le {q ε : ℝ} (hq : 0≤q) (hε : 0<ε) :
    0≤Real.sqrt (q+ε^2)-ε ∧
    Real.sqrt q-ε≤Real.sqrt (q+ε^2)-ε ∧
    Real.sqrt (q+ε^2)-ε≤Real.sqrt q := by
  have S:ε≤Real.sqrt (q+ε^2) := by
    calc ε = Real.sqrt (ε^2) := (Real.sqrt_sq hε.le).symm
      _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_left hq)
  have L:=Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε) : q≤q+ε^2)
  have U:Real.sqrt (q+ε^2)≤Real.sqrt q+ε := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    nlinarith only [Real.sq_sqrt hq,mul_nonneg (Real.sqrt_nonneg q) hε.le]
  exact ⟨by linarith,by linarith,by linarith⟩

private theorem radialNorm_lower {μ : ℝ} (a : Plane→ℝ) (p v : Plane) :
    (Real.exp (a p)*min |μ| 1)*‖v‖≤radialNorm μ a p v := by
  have H : conformalAreaPair μ a p v v=
      (Real.exp (a p))^2*((μ*v.1)^2+v.2^2) := by
    rw [pair_eval,←Real.exp_nat_mul]
    norm_num;ring
  unfold radialNorm
  rw [H,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (Real.exp_nonneg _)]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (flatSpeed_lower μ v) (Real.exp_nonneg _)

namespace ConformalNormalChart
variable {μ : ℝ} {a : Plane→ℝ} {p : Plane} {hm : μ≠0} {ha : ContDiff ℝ ∞ a}
variable (N : ConformalNormalChart hm a ha p)
private def regularized (ε : ℝ) (x : Plane) :=
  Real.sqrt (conformalAreaPair μ a p (N.exp.symm x) (N.exp.symm x)+ε^2)-ε

private theorem regularized_smooth {ε : ℝ} (hε : 0<ε) {x : Plane} (hx : x∈N.exp.target) :
    ContDiffAt ℝ 1 (N.regularized ε) x := by
  have hl:ContDiffAt ℝ ∞ N.exp.symm x := N.smoothLog.contDiffAt (N.exp.open_target.mem_nhds hx)
  have sq0:ContDiffAt ℝ 1 (fun y=>conformalAreaPair μ a p (N.exp.symm y) (N.exp.symm y)+ε^2) x := by
    have hL:ContDiffAt ℝ 1 N.exp.symm x := hl.of_le (by simp)
    exact (((contDiffAt_const (c:=conformalAreaPair μ a p)).clm_apply hL).clm_apply hL).add contDiffAt_const
  have hn:conformalAreaPair μ a p (N.exp.symm x) (N.exp.symm x)+ε^2≠0 :=
    (add_pos_of_nonneg_of_pos (pair_nonneg μ a p _) (sq_pos_of_pos hε)).ne'
  exact (sq0.sqrt hn).sub contDiffAt_const

private theorem regularized_bound {ε : ℝ} (hε : 0<ε) {x : Plane} (hx : x∈N.exp.target) (w : Plane) :
    |fderiv ℝ (N.regularized ε) x w|≤Real.sqrt (conformalAreaPair μ a x w w) := by
  apply normal_radius_derivative_bound hx
    ((N.smooth.contDiffAt (N.exp.open_source.mem_nhds (N.exp.map_target hx))).differentiableAt (by simp))
    ((N.smoothLog.contDiffAt (N.exp.open_target.mem_nhds hx)).differentiableAt (by simp)) _ hε w
  intro v
  simpa only [N.exp.right_inv hx] using N.gauss (N.exp.symm x) (N.exp.map_target hx) v

/-- The sharp radial lower estimate applies to all admissible chains,
not only competitors which remain inside the positive normal chart. -/
theorem radial_lower_distance_relative (hμ : 0<μ) {F : Fields} {D O : Set Plane}
    (hD : Convex ℝ D) (hK : IsCompact D) (hF : ContinuousOn (completionDensity F) D)
    (hO : IsOpen O) (hpO : p∈O) (hpD : p∈D)
    (positive : ∀z∈O ∩ D, 0<F.axial z) (same : EqOn a F.k (O ∩ D)) :
    ∃ R : ℝ, 0<R ∧ ∀ v∈N.exp.source, radialNorm μ a p v≤R →
      (∀ t∈Icc (0:ℝ) 1,N.exp (t•v)∈O) ∧
      (N.exp v∈D → radialNorm μ a p v≤finiteAreaDistance μ F D p (N.exp v)) := by
  classical
  let c:=Real.exp (a p)*min |μ| 1
  have hc:0<c := mul_pos (Real.exp_pos _) (lt_min (abs_pos.mpr hm) zero_lt_one)
  have hp:N.exp 0∈O := by rw [N.base];exact hpO
  have zeroS:(0:Plane)∈N.exp.source := by rw [N.source]; exact mem_ball_self N.positive
  have near:{v : Plane | N.exp v∈O}∈𝓝 (0:Plane) :=
    ((N.smooth.contDiffAt (N.exp.open_source.mem_nhds zeroS)).continuousAt).preimage_mem_nhds (hO.mem_nhds hp)
  obtain ⟨s,hs,ss⟩ := Metric.mem_nhds_iff.mp
      (inter_mem (N.exp.open_source.mem_nhds zeroS) near)
  let B:=closedBall (0:Plane) (s/2)
  let K:=N.exp '' B
  let R:=c*s/8
  have hR:0<R := by dsimp [R];positivity
  have BS:B⊆N.exp.source := fun v hv=>(ss (lt_of_le_of_lt hv (half_lt_self hs))).1
  have KO:K⊆O := by
    rintro _ ⟨v,hv,rfl⟩
    exact (ss (lt_of_le_of_lt hv (half_lt_self hs))).2
  have KT:K⊆N.exp.target := by
    rintro _ ⟨v,hv,rfl⟩; exact N.exp.map_source (BS hv)
  have Bcompact:IsCompact B := isCompact_closedBall _ _
  have Kclosed:IsClosed K := (Bcompact.image_of_continuousOn (N.smooth.continuousOn.mono BS)).isClosed
  refine ⟨R,hR,fun v hv small=>?_⟩
  let q:=N.exp v
  let d:=finiteAreaDistance μ F D p q
  let L:=radialNorm μ a p v
  have vB:v∈B := by
    have l:=radialNorm_lower a p v (μ:=μ)
    have le:‖v‖≤s/2 := by
      have H:c*‖v‖≤R := l.trans small
      have rr:R≤c*(s/2) := by
        change c*s/8≤c*(s/2)
        nlinarith only [mul_nonneg hc.le hs.le]
      exact le_of_mul_le_mul_left (H.trans rr) hc
    simpa only [B,mem_closedBall,dist_zero_right] using le
  have path (t:ℝ) (ht:t∈Icc (0:ℝ) 1) : N.exp (t•v)∈O := by
    apply KO
    refine ⟨t•v,?_,rfl⟩
    have hB:‖v‖≤s/2 := by simpa only [B,mem_closedBall,dist_zero_right] using vB
    rw [show B=closedBall 0 (s/2) by rfl,mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    calc _ ≤ ‖v‖ := by nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) (norm_nonneg v)]
         _ ≤ _ := hB
  refine ⟨path,?_⟩
  intro qD
  obtain ⟨C,hC⟩:=exists_areaDistance_bound (μ:=μ) hD hK hF
  have fin:areaDistance μ F D p q≠⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hC _ hpD _ qD)
  have bound (ε:ℝ) (hε:0<ε) (hrε:ε<R) : L-ε≤d := by
    let A:=clippedRadius R hR (2*R)
    let u:=fun x:Plane=>if x∈N.exp.target then clippedRadius R hR (N.regularized ε x) else A
    have outside (x:Plane) (hx:x∉K) : u x=A := by
      by_cases tx:x∈N.exp.target
      · rw [show u x=clippedRadius R hR (N.regularized ε x) by simp [u,tx]]
        apply clippedRadius_saturated R hR
        have zB : N.exp.symm x∉B := fun h=>hx ⟨N.exp.symm x,h,N.exp.right_inv tx⟩
        have zB':s/2<‖N.exp.symm x‖ := by simpa [B,dist_zero_right] using zB
        have H:=radialNorm_lower a p (N.exp.symm x) (μ:=μ)
        have Z:=radialReg_nonneg_le (pair_nonneg μ a p (N.exp.symm x)) hε
        unfold regularized
        have P: c*(s/2)<radialNorm μ a p (N.exp.symm x) :=
          (mul_lt_mul_of_pos_left zB' hc).trans_le H
        have Pr:4*R<Real.sqrt (conformalAreaPair μ a p (N.exp.symm x) (N.exp.symm x)) := by
          calc 4*R=c*(s/2) := by dsimp [R];ring
               _ < _ := P
        linarith only [Pr,hrε,Z.2.1,hR]
      · simp [u,tx]
    have uSmooth (x:Plane) : ContDiffAt ℝ 1 u x := by
      by_cases tx:x∈N.exp.target
      · have E:u=ᶠ[𝓝 x] fun y=>clippedRadius R hR (N.regularized ε y) := by
          filter_upwards [N.exp.open_target.mem_nhds tx] with y hy
          simp [u,hy]
        exact ((clippedRadius_contDiff R hR).contDiffAt.comp x (N.regularized_smooth hε tx)).congr_of_eventuallyEq E
      · have nx:x∉K := fun h=>tx (KT h)
        have E:u=ᶠ[𝓝 x] fun _=>A := by
          filter_upwards [Kclosed.isOpen_compl.mem_nhds nx] with y hy
          exact outside y hy
        exact contDiffAt_const.congr_of_eventuallyEq E
    have bd (x:Plane) (hx:x∈D) (w:Plane) : |fderiv ℝ u x w|≤1*areaSpeed μ F x w := by
      by_cases xx:x∈K
      · have tx:=KT xx
        have E:u=ᶠ[𝓝 x] fun y=>clippedRadius R hR (N.regularized ε y) := by
          filter_upwards [N.exp.open_target.mem_nhds tx] with y hy
          simp [u,hy]
        have h:=dir_chain (v:=w) ((N.regularized_smooth hε tx).differentiableAt (by norm_num))
          (clippedRadius_deriv R hR (N.regularized ε x))
        rw [E.fderiv_eq]
        change |directional w (fun y=>clippedRadius R hR (N.regularized ε y)) x|≤_
        rw [h,abs_mul,abs_of_nonneg (radiusBump R hR).nonneg]
        have H:=N.regularized_bound hε tx w
        have norm : Real.sqrt (conformalAreaPair μ a x w w)=areaSpeed μ F x w := by
          rw [pair_eval,same ⟨KO xx,hx⟩]
          change Real.sqrt (areaMetric μ F x w w)=_
          rw [←areaSpeed_sq μ F (positive _ ⟨KO xx,hx⟩),Real.sqrt_sq (areaSpeed_nonneg μ F x w)]
        rw [norm] at H
        exact mul_le_mul (radiusBump R hR).le_one H (abs_nonneg _) zero_le_one
      · have E:u=ᶠ[𝓝 x] fun _=>A := by
          filter_upwards [Kclosed.isOpen_compl.mem_nhds xx] with y hy
          exact outside y hy
        have dA : fderiv ℝ (fun _ : Plane=>A) x=0 := (hasFDerivAt_const A x).fderiv
        rw [E.fderiv_eq,dA,zero_apply,abs_zero,one_mul]
        exact areaSpeed_nonneg μ F x w
    have atP:N.exp.symm p=0 := (congrArg N.exp.symm N.base.symm).trans (N.exp.left_inv zeroS)
    have hpT:p∈N.exp.target := KT ⟨0,by simpa [B] using (half_pos hs).le,N.base⟩
    have uP:u p=0 := by
      rw [show u p=clippedRadius R hR (N.regularized ε p) by simp [u,hpT]]
      rw [show N.regularized ε p=0 by simp [regularized,atP,Real.sqrt_sq hε.le]]
      exact clippedRadius_eq_self R hR le_rfl hR.le
    have hQ:=radialReg_nonneg_le (pair_nonneg μ a p v) hε
    have uQ:u q=N.regularized ε q := by
      rw [show u q=clippedRadius R hR (N.regularized ε q) by simp [u,q,N.exp.map_source hv]]
      apply clippedRadius_eq_self R hR
      · simpa [regularized,q,N.exp.left_inv hv] using hQ.1
      · have h:N.regularized ε q≤radialNorm μ a p v := by
          simpa [regularized,q,N.exp.left_inv hv,radialNorm] using hQ.2.2
        exact h.trans small
    have D:=areaDistance_test_bound hF (fun x _=>uSmooth x) zero_le_one bd fin
    rw [uP,uQ,sub_zero,one_mul] at D
    have Q0:0≤N.regularized ε q := by simpa [regularized,q,N.exp.left_inv hv] using hQ.1
    rw [abs_of_nonneg Q0] at D
    have T:L-ε≤N.regularized ε q := by
      simpa [regularized,q,N.exp.left_inv hv,L,radialNorm] using hQ.2.1
    exact T.trans D
  by_contra! neg
  let ε:=min (R/2) ((L-d)/2)
  have ep:0<ε := lt_min (half_pos hR) (half_pos (sub_pos.mpr neg))
  have er:ε<R := (min_le_left _ _).trans_lt (half_lt_self hR)
  have E:ε≤(L-d)/2 := min_le_right _ _
  linarith only [bound ε ep er,E,neg]


/-- In particular the relative calibration gives the sharp lower bound
on an ordinary interior normal chart, together with the entire radial
arc lying in the positive region. -/
theorem radial_lower_distance (hμ : 0<μ) {F : Fields} {D O : Set Plane}
    (hD : Convex ℝ D) (hK : IsCompact D) (hF : ContinuousOn (completionDensity F) D)
    (hO : IsOpen O) (hpO : p∈O) (OD : O⊆D)
    (positive : ∀z∈O, 0<F.axial z) (same : EqOn a F.k O) :
    ∃ R : ℝ, 0<R ∧ ∀ v∈N.exp.source, radialNorm μ a p v≤R →
      (∀ t∈Icc (0:ℝ) 1,N.exp (t•v)∈O) ∧ radialNorm μ a p v≤finiteAreaDistance μ F D p (N.exp v) := by
  obtain ⟨R,hR,h⟩:=N.radial_lower_distance_relative hμ hD hK hF hO hpO (OD hpO)
    (fun z hz=>positive z hz.1) (fun z hz=>same hz.1)
  refine ⟨R,hR,fun v hv vr=>?_⟩
  obtain ⟨path,lower⟩:=h v hv vr
  have qO:N.exp v∈O:=by simpa only [one_smul] using path 1 (right_mem_Icc.2 zero_le_one)
  exact ⟨path,lower (OD qO)⟩

end ConformalNormalChart
end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
