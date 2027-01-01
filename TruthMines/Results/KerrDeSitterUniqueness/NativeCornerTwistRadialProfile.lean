/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerWindowDensityBounds
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerRetainedRegular
public import TruthMines.Results.KerrDeSitterUniqueness.NativeOddBoundaryDensityLift
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerDifferenceEquations
import all TruthMines.Results.KerrDeSitterUniqueness.NativeAxisSuperharmonic
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerRetainedDensity
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerReflectedPotentials
import Mathlib.Tactic

/-! # Actual corner-edge normalized density and twist square

The normal chart uses the actual inward distance and a translated
logarithmic time. The normalized density is odd and has a genuine
smooth even divided profile. The twist square is smooth and even
on the signed chart, including either edge. In the positive half,
the true weighted subsolution equation follows from the native
relative-twist equation, without a boundary regularity assumption.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- Signed inward normal and translated logarithmic time. -/
def cornerEdgeOrbit (upper:Bool)(t:ℝ)(p:OrbitPlane):OrbitPlane :=
  cornerNormalOrbit upper (p.1,t+p.2)

theorem cornerEdgeOrbit_apply (upper:Bool)(t:ℝ)(p:OrbitPlane):
    cornerEdgeOrbit upper t p=(t+p.2,cornerNormalOffset upper+cornerNormalSign upper*p.1):=by
  rw [cornerEdgeOrbit,cornerNormalOrbit_apply]

theorem cornerEdgeOrbit_smooth (upper:Bool)(t:ℝ):
    ContDiff ℝ ∞ (cornerEdgeOrbit upper t) :=
  (cornerNormalOrbit_smooth upper).comp (contDiff_fst.prodMk (contDiff_const.add contDiff_snd))

private theorem cornerEdgeOrbit_deriv (upper:Bool)(t:ℝ)(p:OrbitPlane):
    HasFDerivAt (cornerEdgeOrbit upper t) (cornerNormalCLM upper) p:=by
  have E:cornerEdgeOrbit upper t=fun q=>cornerNormalOrbit upper q+(t,0):=by
    funext q
    rw [cornerEdgeOrbit_apply,cornerNormalOrbit_apply]
    ext <;> simp [add_comm]
  rw [E]
  exact (cornerNormalOrbit_deriv upper p).add_const _

private theorem cornerEdge_partial (upper:Bool)(t:ℝ){f:OrbitPlane→ℝ}{p:OrbitPlane}
    (hf:DifferentiableAt ℝ f (cornerEdgeOrbit upper t p))(i:Fin 2):
    orbD i (f∘cornerEdgeOrbit upper t) p=
      cornerNormalCoefficient upper i*orbD (cornerNormalSlot i) f (cornerEdgeOrbit upper t p):=by
  unfold orbD
  rw [(hf.hasFDerivAt.comp p (cornerEdgeOrbit_deriv upper t p)).fderiv,
    ContinuousLinearMap.comp_apply,cornerNormal_basis,map_smul,smul_eq_mul]

private theorem cornerEdge_laplacian (upper:Bool)(t:ℝ){f:OrbitPlane→ℝ}{p:OrbitPlane}
    (hf:ContDiffAt ℝ ∞ f (cornerEdgeOrbit upper t p)):
    conformalLaplacian 1 (f∘cornerEdgeOrbit upper t) p=
      conformalLaplacian 1 f (cornerEdgeOrbit upper t p):=by
  let R:=cornerEdgeOrbit upper t
  have H(i:Fin 2):orbD i (orbD i (f∘R)) p=
      orbD (cornerNormalSlot i) (orbD (cornerNormalSlot i) f) (R p):=by
    have hs:∀ᶠ q in 𝓝 p,DifferentiableAt ℝ f (R q):=
      (cornerEdgeOrbit_smooth upper t).continuous.continuousAt.tendsto.eventually
        (((hf.of_le (by simp:(1:ℕ∞ω)≤∞)).eventually (by norm_num)).mono
          fun _ h=>h.differentiableAt (by norm_num))
    have e:orbD i (f∘R)=ᶠ[𝓝 p]
        fun q=>cornerNormalCoefficient upper i*(orbD (cornerNormalSlot i) f∘R) q:=by
      filter_upwards [hs] with q hq
      exact cornerEdge_partial upper t hq i
    have hh:ContDiffAt ℝ ∞ (orbD (cornerNormalSlot i) f) (R p):=
      (hf.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const
    rw [show orbD i (orbD i (f∘R)) p=orbD i (fun q=>cornerNormalCoefficient upper i*
      (orbD (cornerNormalSlot i) f∘R) q) p from directional_congr _ e,
      orbD_scale_local i _ ((hh.comp p (cornerEdgeOrbit_smooth upper t).contDiffAt).differentiableAt (by simp)),
      cornerEdge_partial upper t (hh.differentiableAt (by simp))]
    cases upper <;> fin_cases i <;> simp [cornerNormalCoefficient,cornerNormalSlot,cornerNormalSign,R]
  change (1:ℝ)⁻¹^2*orbD 0 (orbD 0 (f∘R)) p+orbD 1 (orbD 1 (f∘R)) p=
    (1:ℝ)⁻¹^2*orbD 0 (orbD 0 f) (R p)+orbD 1 (orbD 1 f) (R p)
  rw [H 0,H 1]
  cases upper <;> simp [cornerNormalSlot,R,add_comm]

private theorem cornerEdge_dot (upper:Bool)(t:ℝ){f g:OrbitPlane→ℝ}{p:OrbitPlane}
    (hf:DifferentiableAt ℝ f (cornerEdgeOrbit upper t p))
    (hg:DifferentiableAt ℝ g (cornerEdgeOrbit upper t p)):
    conformalDot 1 (f∘cornerEdgeOrbit upper t) (g∘cornerEdgeOrbit upper t) p=
      conformalDot 1 f g (cornerEdgeOrbit upper t p):=by
  rw [dot_eq_dsum,dot_eq_dsum]
  simp only [Fin.sum_univ_two,d0,d1,inv_one,one_mul]
  change orbD 0 (f∘cornerEdgeOrbit upper t) p*orbD 0 (g∘cornerEdgeOrbit upper t) p+
    orbD 1 (f∘cornerEdgeOrbit upper t) p*orbD 1 (g∘cornerEdgeOrbit upper t) p=
    orbD 0 f (cornerEdgeOrbit upper t p)*orbD 0 g (cornerEdgeOrbit upper t p)+
    orbD 1 f (cornerEdgeOrbit upper t p)*orbD 1 g (cornerEdgeOrbit upper t p)
  rw [cornerEdge_partial upper t hf 0,cornerEdge_partial upper t hf 1,
    cornerEdge_partial upper t hg 0,cornerEdge_partial upper t hg 1]
  cases upper <;> simp [cornerNormalCoefficient,cornerNormalSlot,cornerNormalSign] <;> ring

def cornerEdgeSignedDomain : Set OrbitPlane :=
  Ioo (-(5*Real.pi/12)) (5*Real.pi/12) ×ˢ Ioo (-1:ℝ) 1

theorem cornerEdgeSignedDomain_open : IsOpen cornerEdgeSignedDomain :=
  isOpen_Ioo.prod isOpen_Ioo

def cornerEdgeMatchedDensityProfile (S:Space)(T:GlobalTwist S)(left north upper:Bool)
    (r0 t m:ℝ):OrbitPlane→ℝ :=
  logCornerMatchedR S T left north r0 m∘cornerEdgeOrbit upper t

def cornerEdgeTwistSquareProfile (S:Space)(T:GlobalTwist S)(left north upper:Bool)
    (r0 t:ℝ)(p:OrbitPlane):ℝ :=
  (logCornerB S T left north r0 (cornerEdgeOrbit upper t p))^2

theorem cornerEdgeMatchedDensityProfile_smooth (S:Space)(T:GlobalTwist S)(left north upper:Bool)
    (r0 t m:ℝ):ContDiff ℝ ∞ (cornerEdgeMatchedDensityProfile S T left north upper r0 t m):=
  (logCornerMatchedR_smooth S T left north r0 m).comp (cornerEdgeOrbit_smooth upper t)

theorem cornerEdgeMatchedDensityProfile_odd (S:Space)(T:GlobalTwist S)(left north upper:Bool)
    (r0 t m x y:ℝ):
    cornerEdgeMatchedDensityProfile S T left north upper r0 t m (-x,y)=
      -cornerEdgeMatchedDensityProfile S T left north upper r0 t m (x,y):=by
  have H:=cornerNormalDensity_odd S T left north upper r0 x (t+y)
  simp only [cornerNormalDensity,microscopicEuclidean_plane] at H
  change logCornerR S T left north r0 (cornerNormalOrbit upper (-x,t+y))/Real.exp m=
    -(logCornerR S T left north r0 (cornerNormalOrbit upper (x,t+y))/Real.exp m)
  rw [H,neg_div]

theorem logCornerB_reflect_horizon (S:Space)(T:GlobalTwist S)(left north:Bool)(r0:ℝ):
    logCornerB S T left north r0∘cornerThetaReflect (Real.pi/2)=logCornerB S T left north r0:=by
  funext z
  unfold Function.comp logCornerB
  rw [corner_map_reflect_horizon]
  have H:=nativeAxisNormalizedTwist_reflected S T north
    (logCornerMap S.μ left north r0 z).1 (logCornerMap S.μ left north r0 z).2
  cases left
  · rw [show logCornerSide false=Real.pi from rfl,H.2.1]
  · rw [show logCornerSide true=0 from rfl,mul_zero,zero_sub,H.1]

theorem cornerEdgeTwistSquareProfile_even (S:Space)(T:GlobalTwist S)(left north upper:Bool)
    (r0 t x y:ℝ):
    cornerEdgeTwistSquareProfile S T left north upper r0 t (-x,y)=
      cornerEdgeTwistSquareProfile S T left north upper r0 t (x,y):=by
  change (logCornerB S T left north r0 (cornerNormalOrbit upper (-x,t+y)))^2=
    (logCornerB S T left north r0 (cornerNormalOrbit upper (x,t+y)))^2
  rw [cornerNormal_reflect]
  cases upper
  · exact congrArg (·^2) (congrFun (logCornerB_reflect_axis S T left north r0) (cornerNormalOrbit false (x,t+y)))
  · exact congrArg (·^2) (congrFun (logCornerB_reflect_horizon S T left north r0) (cornerNormalOrbit true (x,t+y)))

/-- Smooth through both edges: the native quotient only needs the
same-axis denominator and the everywhere positive axial profile. -/
theorem cornerEdgeTwistSquareProfile_smoothAt (S:Space)(T:GlobalTwist S)
    (left north upper:Bool){r0 t:ℝ}(hr:0<r0)(hry:r0≤Real.pi/2)(ht:2≤t)
    {p:OrbitPlane}(hp:p∈cornerEdgeSignedDomain):
    ContDiffAt ℝ ∞ (cornerEdgeTwistSquareProfile S T left north upper r0 t) p:=by
  let q:=cornerEdgeOrbit upper t p
  let w:=logCornerMap S.μ left north r0 q
  have htime:0≤q.1:=by
    change 0≤(cornerEdgeOrbit upper t p).1
    rw [cornerEdgeOrbit_apply]
    change 0≤t+p.2
    exact le_of_lt (by linarith [hp.2.1])
  have hY:|logCornerY r0 q|≤Real.pi/2:=by
    unfold logCornerY
    rw [abs_mul,abs_of_nonneg (logCornerRadius_pos hr q).le]
    exact ((mul_le_mul_of_nonneg_left (abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩)
      (logCornerRadius_pos hr q).le).trans (by simpa using logCornerRadius_le hr.le htime)).trans hry
  have hcos:0≤Real.cos (logCornerY r0 q):=Real.cos_nonneg_of_mem_Icc (abs_le.mp hY)
  have hd:1+relativeAxisSign north*Real.cos w.2≠0:=by
    cases north
    · change 1+(-1:ℝ)*Real.cos (Real.pi+(-1)*logCornerY r0 q)≠0
      rw [show Real.pi+(-1)*logCornerY r0 q=Real.pi-logCornerY r0 q by ring,Real.cos_pi_sub]
      linarith
    · change 1+1*Real.cos (0+1*logCornerY r0 q)≠0
      simp only [one_mul,zero_add]
      linarith
  have hs:ContDiffAt ℝ ∞ (nativeAxisNormalizedTwist S T north) w:=
    nativeAxisNormalizedTwist_smoothAt S T north (vProfile_pos S w).ne' hd
  exact ((hs.comp q (logCornerMap_smooth S.μ left north r0).contDiffAt).comp p
    (cornerEdgeOrbit_smooth upper t).contDiffAt).pow 2

theorem cornerEdge_positive_map_interior (S:Space)(left north upper:Bool){r0 t:ℝ}
    (hr:0<r0)(hrx:r0<S.μ*Real.pi)(hry:r0<Real.pi)(ht:2≤t)
    {p:OrbitPlane}(hp:p∈cornerEdgeSignedDomain)(hx:0<p.1):
    logCornerMap S.μ left north r0 (cornerEdgeOrbit upper t p)∈Exterior:=by
  rw [cornerEdgeOrbit_apply]
  apply logCornerMap_interior S.μ_pos hr hrx hry
  · linarith [hp.2.1]
  · cases upper <;> simp [cornerNormalOffset,cornerNormalSign] <;>
      constructor <;> linarith [hp.1.2,Real.pi_pos]

/-- The true normalized planar weighted subsolution on the inward
half of the chart. -/
theorem cornerEdgeTwistSquare_weighted_nonneg (S:Space)(T:GlobalTwist S)
    (left north upper:Bool){r0 t:ℝ}(m:ℝ)(hr:0<r0)(hrx:r0<S.μ*Real.pi)
    (hry:r0≤Real.pi/2)(ht:2≤t){p:OrbitPlane}(hp:p∈cornerEdgeSignedDomain)(hx:0<p.1):
    conformalDiv 1 (cornerEdgeMatchedDensityProfile S T left north upper r0 t m)
      (cornerEdgeTwistSquareProfile S T left north upper r0 t) p≥0:=by
  let A:=cornerEdgeOrbit upper t
  let q:=A p
  let R:=logCornerR S T left north r0
  let F:=fun z=>Real.log (R z)
  let b:=nativeAxisNormalizedTwist S T north
  let u:=fun z:OrbitPlane=> (logCornerB S T left north r0 z)^2
  let f:=cornerEdgeMatchedDensityProfile S T left north upper r0 t m
  let v:=cornerEdgeTwistSquareProfile S T left north upper r0 t
  have hz:=cornerEdge_positive_map_interior S left north upper hr hrx
    (hry.trans_lt (by linarith [Real.pi_pos])) ht hp hx
  have bs:ContDiffAt ℝ ∞ b (logCornerMap S.μ left north r0 q):=native_b_data S T north hz
  have us:ContDiffAt ℝ ∞ u q:=(bs.comp q (logCornerMap_smooth S.μ left north r0).contDiffAt).pow 2
  have Rp:0<R q:=logCornerR_pos S T left north r0 hz
  have Fs:ContDiffAt ℝ ∞ F q:=(logCornerR_smooth S T left north r0).contDiffAt.log Rp.ne'
  have H:=corner_logDrift_pull S T left north r0 (g:=fun z=>b z^2) 0 hz (bs.pow 2)
  simp only [add_zero] at H
  change conformalLaplacian 1 u q+conformalDot 1 F u q=
    (logCornerRadius r0 q)^2*drift S.μ (actualTargetBackground S T).ρ (fun z=>b z^2)
      (logCornerMap S.μ left north r0 q) at H
  have H0:=nativeAxisNormalizedTwist_square_ge S T north hz
  have hT:0≤targetTwistEnergy S.μ (actualTargetBackground S T) (logCornerMap S.μ left north r0 q):=by
    rw [targetTwistEnergy_eq_sum_B]
    exact Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hd:0≤drift S.μ (actualTargetBackground S T).ρ (fun z=>b z^2)
      (logCornerMap S.μ left north r0 q):=by linarith only [H0,hT]
  have Hv:0≤conformalLaplacian 1 v p+conformalDot 1 (F∘A) v p:=by
    change 0≤conformalLaplacian 1 (u∘A) p+conformalDot 1 (F∘A) (u∘A) p
    rw [cornerEdge_laplacian upper t us,
      cornerEdge_dot upper t (Fs.differentiableAt (by simp)) (us.differentiableAt (by simp)),H]
    exact mul_nonneg (sq_nonneg _) hd
  have fp:0<f p:=div_pos Rp (Real.exp_pos _)
  have fs:ContDiffAt ℝ ∞ f p:=(cornerEdgeMatchedDensityProfile_smooth S T left north upper r0 t m).contDiffAt
  have vs:ContDiffAt ℝ ∞ v p:=by
    change ContDiffAt ℝ ∞ (u∘A) p
    exact us.comp p (cornerEdgeOrbit_smooth upper t).contDiffAt
  have E:(fun z=>Real.log (f z))=ᶠ[𝓝 p] fun z=>(F∘A) z+(-m):=by
    filter_upwards [((logCornerR_smooth S T left north r0).continuous.comp
      (cornerEdgeOrbit_smooth upper t).continuous).continuousAt.eventually
        (isOpen_Ioi.mem_nhds Rp)] with z hz
    change Real.log (R (A z)/Real.exp m)=_
    have hz':0<R (A z):=hz
    rw [Real.log_div hz'.ne' (Real.exp_ne_zero _),Real.log_exp]
    change _=Real.log (R (A z))+(-m)
    ring
  have hD(i:Fin 2):d 1 i (fun z=>Real.log (f z)) p=d 1 i (F∘A) p:=by
    rw [d_local_eq 1 i E,shift_d 1 _ ((Fs.comp p (cornerEdgeOrbit_smooth upper t).contDiffAt).differentiableAt (by simp))]
  have J:conformalDot 1 (fun z=>Real.log (f z)) v p=conformalDot 1 (F∘A) v p:=by
    rw [dot_eq_dsum,dot_eq_dsum]
    simp only [hD]
  change 0≤conformalDiv 1 f v p
  rw [div_eq_drift 1 (fs.differentiableAt (by simp)) (vs.of_le (by simp)) fp.ne',
    log_drift_expand 1 (fs.differentiableAt (by simp)) fp.ne',J]
  exact mul_nonneg fp.le Hv

/-- Literal density quotient, with its actual inward derivative at
the edge. No unrelated chosen coefficient is introduced. -/
def cornerEdgeDensityQuotient (S:Space)(T:GlobalTwist S)(left north upper:Bool)(r0 t m:ℝ)
    (p:OrbitPlane):ℝ :=
  let f:=cornerEdgeMatchedDensityProfile S T left north upper r0 t m
  if p.1=0 then orbD 0 f p else f p/p.1

theorem cornerEdgeDensityQuotient_properties (S:Space)(T:GlobalTwist S)(left north upper:Bool)
    (r0 t m:ℝ):
    let f:=cornerEdgeMatchedDensityProfile S T left north upper r0 t m
    let g:=cornerEdgeDensityQuotient S T left north upper r0 t m
    ContDiff ℝ ∞ g ∧ (∀x y,g (-x,y)=g (x,y)) ∧ (∀p,f p=p.1*g p):=by
  intro f g
  obtain ⟨a,as,ae,fac,edge⟩:=smooth_odd_density_division
    (cornerEdgeMatchedDensityProfile_smooth S T left north upper r0 t m)
    (cornerEdgeMatchedDensityProfile_odd S T left north upper r0 t m)
  have he:g=a:=by
    funext p
    change (if p.1=0 then orbD 0 f p else f p/p.1)=a p
    split_ifs with h
    · have E:p=(0,p.2):=Prod.ext h rfl
      rw [E,edge]
    · rw [show f p=p.1*a p from fac p,mul_comm,mul_div_cancel_right₀ _ h]
  rw [he]
  exact ⟨as,ae,fac⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
