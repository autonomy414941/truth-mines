/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHarmonicRectangle
public import TruthMines.Results.KerrDeSitterUniqueness.NativeTwistLevelTopology
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! # Harmonic affine coordinate and true twist independence -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric

namespace TruthMines.Results.KerrDeSitterUniqueness.Comparison

theorem harmonicRectangle_zero (μ:ℝ){f:OrbitPlane→ℝ}
    (hc:ContinuousOn f closedOrbitRect2)
    (hs:∀p∈nonpolarClosedStrip,ContDiffAt ℝ 2 f p)
    (hleft:∀x y,f (-x,y)=f (x,y))(hright:∀x y,f (2*Real.pi-x,y)=f (x,y))
    (hbot:∀x∈Icc 0 Real.pi,f (x,0)=0)(htop:∀x∈Icc 0 Real.pi,f (x,Real.pi)=0)
    (hLap:∀p∈nonpolarClosedStrip,conformalLaplacian μ f p=0):
    ∀p∈closedOrbitRect2,f p=0:=by
  have dn(v:OrbitPlane)(u:OrbitPlane→ℝ):directional v (-u)= -(directional v u):=by
    funext q
    unfold directional
    rw [fderiv_neg]
    rfl
  have Ln(p:OrbitPlane)(hp:p∈nonpolarClosedStrip):conformalLaplacian μ (-f) p=0:=by
    unfold conformalLaplacian dxConformal dyConformal
    simp only [dn,Pi.neg_apply]
    have h:=hLap p hp
    unfold conformalLaplacian dxConformal dyConformal at h
    linarith
  have A:=harmonicRectangle_nonpos μ hc hs hleft hright (fun x hx=>(hbot x hx).le)
    (fun x hx=>(htop x hx).le) hLap
  have B:=harmonicRectangle_nonpos μ hc.neg (fun p hp=>(hs p hp).neg)
    (by intro x y;change -f (-x,y)= -f (x,y);rw [hleft])
    (by intro x y;change -f (2*Real.pi-x,y)= -f (x,y);rw [hright])
    (by intro x hx;change -f (x,0)≤0;rw [hbot x hx];norm_num)
    (by intro x hx;change -f (x,Real.pi)≤0;rw [htop x hx];norm_num) Ln
  intro p hp
  exact le_antisymm (A p hp) (neg_nonpos.mp (B p hp))

theorem conformalLap_continuousAt2 {f:OrbitPlane→ℝ}{p:OrbitPlane}(hf:ContDiffAt ℝ 2 f p)(μ:ℝ):
    ContinuousAt (conformalLaplacian μ f) p:=by
  have H(v:OrbitPlane):ContinuousAt (directional v (directional v f)) p:=
    (directional_contDiffAt (n:=0) v (directional_contDiffAt (n:=1) v hf)).continuousAt
  exact ((H _).const_mul _).add (H _)

theorem lap_sub_local (μ:ℝ){f g:OrbitPlane→ℝ}{p:OrbitPlane}
    (hf:ContDiffAt ℝ 2 f p)(hg:ContDiffAt ℝ 2 g p):
    conformalLaplacian μ (f-g) p=conformalLaplacian μ f p-conformalLaplacian μ g p:=by
  have D(v:OrbitPlane):directional v (directional v (f-g)) p=
      directional v (directional v f) p-directional v (directional v g) p:=by
    have eq:directional v (f-g)=ᶠ[𝓝 p] directional v f-directional v g:=by
      filter_upwards [hf.eventually (by norm_num),hg.eventually (by norm_num)] with q hq hq'
      unfold directional
      rw [fderiv_sub (hq.differentiableAt (by norm_num)) (hq'.differentiableAt (by norm_num))]
      rfl
    rw [directional_congr v eq]
    unfold directional
    change fderiv ℝ (directional v f-directional v g) p v=_
    rw [fderiv_sub ((directional_contDiffAt (n:=1) v hf).differentiableAt (by norm_num))
      ((directional_contDiffAt (n:=1) v hg).differentiableAt (by norm_num))]
    rfl
  unfold conformalLaplacian dxConformal dyConformal
  rw [D,D]
  ring

def affineTwistCoordinate (lo hi:ℝ)(p:OrbitPlane):ℝ:=lo+(hi-lo)/Real.pi*p.2

theorem affineTwistCoordinate_smooth (lo hi:ℝ):ContDiff ℝ ∞ (affineTwistCoordinate lo hi):=
  contDiff_const.add (contDiff_const.mul contDiff_snd)

theorem affineTwistCoordinate_lap (lo hi μ:ℝ)(p:OrbitPlane):
    conformalLaplacian μ (affineTwistCoordinate lo hi) p=0:=by
  have D(v:OrbitPlane):directional v (affineTwistCoordinate lo hi)=fun _=>(hi-lo)/Real.pi*v.2:=by
    funext q
    unfold directional
    have H:=((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x:=q)).const_mul ((hi-lo)/Real.pi)
    have T:=H.const_add lo
    change HasFDerivAt (affineTwistCoordinate lo hi) _ q at T
    rw [T.fderiv]
    simp
  unfold conformalLaplacian dxConformal dyConformal
  rw [D,D,directional_const,directional_const,mul_zero,add_zero]

theorem nativeTwist_closed_range (S:Space)(T:GlobalTwist S)(hJ:T.J≠0)
    {p:OrbitPlane}(hp:p∈closedOrbitRect2):T.Y p∈Icc (-4*|T.J|) (4*|T.J|):=by
  rcases eq_or_lt_of_le hp.2.1 with h0|h0
  · change T.Y p≥_∧T.Y p≤_
    rw [show p=(p.1,0) from Prod.ext rfl h0.symm,T.axisLeft]
    constructor <;> linarith [neg_le_abs T.J,le_abs_self T.J]
  · rcases lt_or_eq_of_le hp.2.2 with hπ|hπ
    · exact Ioo_subset_Icc_self (RadialLift.nativeTwist_range_strict S T hJ hp ⟨h0,hπ⟩)
    · change T.Y p≥_∧T.Y p≤_
      rw [show p=(p.1,Real.pi) from Prod.ext rfl hπ,T.axisRight]
      constructor <;> linarith [neg_le_abs T.J,le_abs_self T.J]

/-- The actual harmonic twist coordinate is affine all the way to both
polar sides. Only continuity, not differentiability, is used there. -/
theorem nativeHarmonicTwist_affine (S:Space)(T:GlobalTwist S)(hJ:T.J≠0){G:ℝ→ℝ}
    (Gc:ContinuousOn G (Icc (-4*|T.J|) (4*|T.J|)))
    (Gs:∀y∈Ioo (-4*|T.J|) (4*|T.J|),ContDiffAt ℝ 2 G y)
    (harm:∀p∈Exterior,conformalLaplacian S.μ (G∘T.Y) p=0):
    ∀p∈closedOrbitRect2,G (T.Y p)=affineTwistCoordinate (G (-4*T.J)) (G (4*T.J)) p:=by
  let u:=G∘T.Y
  let a:=affineTwistCoordinate (G (-4*T.J)) (G (4*T.J))
  let f:=u-a
  have uc:ContinuousOn u closedOrbitRect2:=Gc.comp T.smooth.continuous.continuousOn
    (fun p hp=>nativeTwist_closed_range S T hJ hp)
  have us(p:OrbitPlane)(hp:p∈nonpolarClosedStrip):ContDiffAt ℝ 2 u p:=
    (Gs _ (RadialLift.nativeTwist_range_strict S T hJ ⟨hp.1,Ioo_subset_Icc_self hp.2⟩ hp.2)).comp p
      (T.smooth.contDiffAt.of_le (by simp))
  have as:ContDiff ℝ ∞ a:=affineTwistCoordinate_smooth _ _
  have fc:ContinuousOn f closedOrbitRect2:=uc.sub as.continuous.continuousOn
  have fs(p:OrbitPlane)(hp:p∈nonpolarClosedStrip):ContDiffAt ℝ 2 f p:=
    (us p hp).sub (as.contDiffAt.of_le (by simp))
  have hlap(p:OrbitPlane)(hp:p∈nonpolarClosedStrip):conformalLaplacian S.μ u p=0:=by
    have hcl:p∈closure Exterior:=by
      unfold Exterior
      rw [closure_prod_eq,closure_Ioo Real.pi_pos.ne]
      exact ⟨hp.1,Ioo_subset_Icc_self hp.2⟩
    exact (conformalLap_continuousAt2 (us p hp) S.μ).continuousWithinAt.eq_const_of_mem_closure hcl harm
  have F(p:OrbitPlane)(hp:p∈nonpolarClosedStrip):conformalLaplacian S.μ f p=0:=by
    rw [lap_sub_local S.μ (us p hp) (as.contDiffAt.of_le (by simp)),hlap p hp]
    rw [show conformalLaplacian S.μ a p=0 from affineTwistCoordinate_lap _ _ _ _,sub_zero]
  have left(x y:ℝ):f (-x,y)=f (x,y):=by simp [f,u,a,affineTwistCoordinate,(T.reflected x y).1]
  have right(x y:ℝ):f (2*Real.pi-x,y)=f (x,y):=by simp [f,u,a,affineTwistCoordinate,(T.reflected x y).2.1]
  have bot(x:ℝ)(hx:x∈Icc 0 Real.pi):f (x,0)=0:=by simp [f,u,a,affineTwistCoordinate,T.axisLeft]
  have top(x:ℝ)(hx:x∈Icc 0 Real.pi):f (x,Real.pi)=0:=by
    simp [f,u,a,affineTwistCoordinate,T.axisRight]
  intro p hp
  exact sub_eq_zero.mp (harmonicRectangle_zero S.μ fc fs left right bot top F p hp)

theorem nativeHarmonicTwist_x_independent (S:Space)(T:GlobalTwist S)(hJ:T.J≠0){G:ℝ→ℝ}
    (Gc:ContinuousOn G (Icc (-4*|T.J|) (4*|T.J|)))
    (Gs:∀y∈Ioo (-4*|T.J|) (4*|T.J|),ContDiffAt ℝ 2 G y)
    (Gn:∀y∈Ioo (-4*|T.J|) (4*|T.J|),deriv G y≠0)
    (harm:∀p∈Exterior,conformalLaplacian S.μ (G∘T.Y) p=0):
    ∀p∈Exterior,orbD 0 T.Y p=0:=by
  let I:=Ioo (-4*|T.J|) (4*|T.J|)
  have inj:InjOn G I:=by
    intro x hx y hy H
    by_contra! ne
    rcases lt_or_gt_of_ne ne with h|h
    · have sub:Icc x y⊆I:=fun t ht=>⟨hx.1.trans_le ht.1,ht.2.trans_lt hy.2⟩
      obtain ⟨t,ht,eq⟩:=exists_deriv_eq_slope G h (Gc.mono (fun _ hz=>Ioo_subset_Icc_self (sub hz)))
        (fun t ht=>(Gs _ (sub (Ioo_subset_Icc_self ht))).differentiableAt (by norm_num) |>.differentiableWithinAt)
      rw [←H,sub_self,zero_div] at eq
      exact Gn t (sub (Ioo_subset_Icc_self ht)) eq
    · have sub:Icc y x⊆I:=fun t ht=>⟨hy.1.trans_le ht.1,ht.2.trans_lt hx.2⟩
      obtain ⟨t,ht,eq⟩:=exists_deriv_eq_slope G h (Gc.mono (fun _ hz=>Ioo_subset_Icc_self (sub hz)))
        (fun t ht=>(Gs _ (sub (Ioo_subset_Icc_self ht))).differentiableAt (by norm_num) |>.differentiableWithinAt)
      rw [H,sub_self,zero_div] at eq
      exact Gn t (sub (Ioo_subset_Icc_self ht)) eq
  have eq:=nativeHarmonicTwist_affine S T hJ Gc Gs harm
  have same(p:OrbitPlane)(hp:p∈Exterior):T.Y p=T.Y (Real.pi/2,p.2):=by
    have hq:(Real.pi/2,p.2)∈Exterior:=⟨⟨by positivity,by linarith [Real.pi_pos]⟩,hp.2⟩
    have hpc:p∈closedOrbitRect2:=⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2⟩
    have hqc:(Real.pi/2,p.2)∈closedOrbitRect2:=⟨Ioo_subset_Icc_self hq.1,Ioo_subset_Icc_self hq.2⟩
    apply inj (RadialLift.nativeTwist_range_strict S T hJ hpc hp.2)
      (RadialLift.nativeTwist_range_strict S T hJ hqc hq.2)
    rw [eq p hpc,eq _ hqc]
    rfl
  intro p hp
  have E:T.Y=ᶠ[𝓝 p] (fun q:OrbitPlane=>T.Y (Real.pi/2,q.2)):=by
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp] with q hq
    exact same q hq
  change directional (planarBasis 0) T.Y p=0
  rw [directional_congr _ E]
  unfold directional
  have F:HasFDerivAt (fun q:OrbitPlane=>(Real.pi/2,q.2))
    ((0:OrbitPlane→L[ℝ]ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) p:=
    (hasFDerivAt_const (Real.pi/2) p).prodMk (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have H:=((T.smooth.differentiable (by simp) (Real.pi/2,p.2)).hasFDerivAt.comp p F)
  change HasFDerivAt (fun q:OrbitPlane=>T.Y (Real.pi/2,q.2)) _ p at H
  rw [H.fderiv,ContinuousLinearMap.comp_apply]
  simp [planarBasis]
  exact map_zero _

end TruthMines.Results.KerrDeSitterUniqueness.Comparison
