/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticEdgeDensityQuotient
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerPositiveLimitPotentialMoments
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerEdgeNormalTrace
import all TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisReflectedPotentials
import Mathlib.Tactic

/-! # The actual first-moment normalized logarithmic edge trace

The original regular potential at each edge equals the logarithm
of the actual inward density derivative in exactly the same D0
normalization. The signed density limit has positive inward
derivative by the genuine sine comparison and normal quotient.
Compact C1 convergence then gives uniform convergence of the
logarithmic edge traces, with no assigned trace of the interior
limiting conformal field.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff NNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def nativeCornerD0NormalizedEdgePotential (S:Space)(T:GlobalTwist S)
    (left north upper:Bool)(r0 B t:ℝ)(z:E₂):ℝ :=
  cornerNormalizedPull 1 t (cornerRetainedOrbitW S T left north upper r0 B) z-
    Real.log (nativeCornerDensityMoment S T left north r0 t)

def cornerInwardDerivative (v:E₂→ℝ)(upper:Bool)(s:ℝ):ℝ :=
  cornerNormalSign upper*partialDeriv 1 v (microscopicEuclidean (s,cornerNormalOffset upper))

/-- Literal original trace in the actual D0 normalization, for
either inward normal rather than a reflected sign proxy. -/
theorem nativeCornerD0Normalized_edge_trace (S:Space)(T:GlobalTwist S)(left north upper:Bool)
    {r0:ℝ}(hr:0<r0)(hrx:r0<S.μ*Real.pi)(hry:r0<Real.pi)
    (B t s:ℝ)(ht:0≤t+s)(hD:0<nativeCornerDensityMoment S T left north r0 t):
    let q:=nativeCornerD0NormalizedDensity S T left north r0 t
    let W:=nativeCornerD0NormalizedEdgePotential S T left north upper r0 B t
    0<cornerInwardDerivative q upper s∧
      W (microscopicEuclidean (s,cornerNormalOffset upper))=Real.log (cornerInwardDerivative q upper s):=by
  intro q W
  let R:=logCornerR S T left north r0
  let D:=nativeCornerDensityMoment S T left north r0 t
  have hcoord:cornerShiftEquiv t (microscopicEuclidean (s,cornerNormalOffset upper))=
      (t+s,cornerNormalOffset upper):=by rw [cornerShiftEquiv_apply];rfl
  have hder:partialDeriv 1 q (microscopicEuclidean (s,cornerNormalOffset upper))=
      orbD 1 R (t+s,cornerNormalOffset upper)/D:=by
    change partialDeriv 1 (cornerNormalizedPull D t R) _=_
    rw [cornerNormalizedPull_partial D t ((logCornerR_smooth S T left north r0).differentiable (by simp) _) 1,
      hcoord]
  have hW:W (microscopicEuclidean (s,cornerNormalOffset upper))=
      cornerRetainedOrbitW S T left north upper r0 B (t+s,cornerNormalOffset upper)-Real.log D:=by
    unfold W nativeCornerD0NormalizedEdgePotential cornerNormalizedPull D
    rw [hcoord,div_one]
  cases upper
  · have H:=logCorner_axis_trace S T left north hr hrx (axisSquareEta B) ht
    have hR:0<orbD 1 R (t+s,0):=H.2.2.1
    have hG:cornerInwardDerivative q false s=orbD 1 R (t+s,0)/D:=by
      unfold cornerInwardDerivative
      rw [hder]
      simp [cornerNormalSign,cornerNormalOffset]
    rw [hG,hW]
    simp only [cornerRetainedOrbitW,Bool.false_eq_true,ite_false,cornerNormalOffset]
    rw [H.2.2.2,Real.log_div hR.ne' hD.ne']
    exact ⟨div_pos hR hD,rfl⟩
  · have H:=logCorner_horizon_trace S T left north hr hry ht
    have hR:0< -orbD 1 R (t+s,Real.pi/2):=neg_pos.mpr H.2.2.1
    have hG:cornerInwardDerivative q true s=(-orbD 1 R (t+s,Real.pi/2))/D:=by
      unfold cornerInwardDerivative
      rw [hder]
      simp [cornerNormalSign,cornerNormalOffset,neg_div]
    rw [hG,hW]
    simp only [cornerRetainedOrbitW,ite_true,cornerNormalOffset]
    rw [H.2.2.2,Real.log_div hR.ne' hD.ne']
    exact ⟨div_pos hR hD,rfl⟩

/-- The actual signed limit's inward derivative is uniformly
positive at every real edge point by the exact normal quotient. -/
theorem cornerStatic_inwardDerivative_bounds (v:E₂→ℝ)
    (hv:ContDiffOn ℝ 1 v (nativeCornerStrip (-(Real.pi/2)) Real.pi))
    (hHolder:∀z∈nativeCornerStrip (-(Real.pi/2)) Real.pi,
      ∃r>0,closedBall z r⊆nativeCornerStrip (-(Real.pi/2)) Real.pi∧∃H:ℝ≥0,
        HolderOnWith H (1/3:ℝ≥0) (fderiv ℝ v) (closedBall z r))
    (hzero:∀s:ℝ,v (microscopicEuclidean (s,0))=0∧v (microscopicEuclidean (s,Real.pi/2))=0)
    (hodd₀:∀s θ:ℝ,microscopicEuclidean (s,θ)∈nativeCornerStrip (-(Real.pi/2)) Real.pi→
      microscopicEuclidean (s,-θ)∈nativeCornerStrip (-(Real.pi/2)) Real.pi→
      v (microscopicEuclidean (s,-θ))= -v (microscopicEuclidean (s,θ)))
    (hodd₁:∀s θ:ℝ,microscopicEuclidean (s,θ)∈nativeCornerStrip (-(Real.pi/2)) Real.pi→
      microscopicEuclidean (s,Real.pi-θ)∈nativeCornerStrip (-(Real.pi/2)) Real.pi→
      v (microscopicEuclidean (s,Real.pi-θ))= -v (microscopicEuclidean (s,θ)))
    {c C:ℝ}(hc:0<c)(hC:0≤C)
    (hsine:∀s θ:ℝ,θ∈Icc 0 (Real.pi/2)→
      c*Real.sin (2*θ)≤v (microscopicEuclidean (s,θ))∧
      v (microscopicEuclidean (s,θ))≤C*Real.sin (2*θ))
    (s:ℝ)(upper:Bool):
    4*c/Real.pi≤cornerInwardDerivative v upper s∧cornerInwardDerivative v upper s≤2*C:=by
  obtain ⟨r,hr,hrπ,H,HF⟩:=cornerStatic_edge_density_quotient v hv hHolder hzero hodd₀ hodd₁ hc hC hsine s upper
  let K:=cornerPackedRect (-r) r (-r) r
  let f:=fun z:E₂=>v (microscopicEuclidean (s+z 0,if upper then Real.pi/2-z 1 else z 1))
  let g:=edgeDensityQuotient f
  have hz:(0:E₂)∈K:=by
    change (0:ℝ)∈Icc (-r) r∧(0:ℝ)∈Icc (-r) r
    exact ⟨⟨by linarith,hr.le⟩,by linarith,hr.le⟩
  have HG:4*c/Real.pi≤g 0∧g 0≤2*C:=HF.2.2.2.2.2.2 0 hz
  have HE:g 0=partialDeriv 1 f 0:=HF.2.2.1 0 hz (by simp)
  let b:=cornerNormalOffset upper
  let φ:=polarAffine s b upper
  have hφ(z:E₂):φ z=microscopicEuclidean (s+z 0,if upper then Real.pi/2-z 1 else z 1):=by
    have J:=polarAffine_coords s b upper z
    ext i
    fin_cases i
    · exact J.1
    · change (φ z) 1=(if upper then Real.pi/2-z 1 else z 1)
      rw [J.2]
      cases upper <;> simp [b,cornerNormalOffset,sub_eq_add_neg]
  have hF:f=v∘φ:=funext fun z=>by simp only [f,Function.comp_apply,hφ]
  have he:φ 0=microscopicEuclidean (s,b):=by simp [φ,polarAffine]
  have hd:DifferentiableAt ℝ v (φ 0):=by
    rw [he]
    have hU:microscopicEuclidean (s,b)∈nativeCornerStrip (-(Real.pi/2)) Real.pi:=by
      change -(Real.pi/2)<b∧b<Real.pi
      cases upper <;> simp [b,cornerNormalOffset] <;> linarith [Real.pi_pos]
    exact (hv.contDiffAt ((nativeCornerStrip_open _ _).mem_nhds hU)).differentiableAt (by simp)
  have hD:partialDeriv 1 f 0=cornerInwardDerivative v upper s:=by
    rw [hF,polarAffine_partial s b upper hd 1]
    change polarSign upper 1*partialDeriv 1 v (φ 0)=_
    rw [he]
    cases upper <;> simp [polarSign,cornerInwardDerivative,cornerNormalSign,b]
  simpa only [HE,hD] using HG

private theorem log_sub_abs_le_lower {m x y:ℝ}(hm:0<m)(hx:m≤x)(hy:m≤y):
    |Real.log x-Real.log y|≤|x-y|/m:=by
  have hx0:0<x:=hm.trans_le hx
  have hy0:0<y:=hm.trans_le hy
  rcases le_total x y with H|H
  · have L:=Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
    rw [Real.log_div hy0.ne' hx0.ne'] at L
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hx0 H)),abs_of_nonpos (sub_nonpos.mpr H),neg_sub,neg_sub]
    calc
      _≤y/x-1:=L
      _=(y-x)/x:=by field_simp [hx0.ne']
      _≤(y-x)/m:=div_le_div_of_nonneg_left (sub_nonneg.mpr H) hm hx
  · have L:=Real.log_le_sub_one_of_pos (div_pos hx0 hy0)
    rw [Real.log_div hx0.ne' hy0.ne'] at L
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hy0 H)),abs_of_nonneg (sub_nonneg.mpr H)]
    calc
      _≤x/y-1:=L
      _=(x-y)/y:=by field_simp [hy0.ne']
      _≤(x-y)/m:=div_le_div_of_nonneg_left (sub_nonneg.mpr H) hm hy

/-- The actual normalized regular edge potentials converge uniformly
to the logarithm of the true inward derivative of the signed density
limit on every finite edge interval. No trace equality for the
interior limiting regular or conformal field is asserted. -/
theorem nativeCornerD0Normalized_edge_trace_uniform_limit
    {Λ r0 δ B d Mmax Dstar:ℝ}(hr:0<r0)(hry:r0≤Real.pi/2)(hDstar:0<Dstar)
    (left north:Bool)(S:ℕ→Space)(T:∀n,GlobalTwist (S n))(t:ℕ→ℝ)(ht:Tendsto t atTop atTop)
    (hclass:∀ᶠ n in atTop,(S n).Λ=Λ∧r0≤(S n).μ*Real.pi/2∧
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S n) (T n) north p|≤B)∧
      nativePolarNormalization (S n) (T n) r0 δ B d≤Mmax)
    (hD:Tendsto (fun n=>nativeCornerDensityMoment (S n) (T n) left north r0 (t n)) atTop (𝓝 Dstar))
    (v:E₂→ℝ)
    (hlim:∀K:Set E₂,IsCompact K→K⊆nativeCornerStrip (-(Real.pi/2)) Real.pi→
      TendstoUniformlyOn (fun n=>fderiv ℝ (nativeCornerD0NormalizedDensity (S n) (T n) left north r0 (t n))) (fderiv ℝ v) atTop K)
    {m:ℝ}(hm:0<m)(hpos:∀s:ℝ,∀upper:Bool,m≤cornerInwardDerivative v upper s)
    (a b:ℝ)(upper:Bool):
    TendstoUniformlyOn (fun n s=>nativeCornerD0NormalizedEdgePotential (S n) (T n) left north upper r0 B (t n)
      (microscopicEuclidean (s,cornerNormalOffset upper)))
      (fun s=>Real.log (cornerInwardDerivative v upper s)) atTop (Icc a b):=by
  let q:=fun n=>nativeCornerD0NormalizedDensity (S n) (T n) left north r0 (t n)
  let e:=cornerNormalOffset upper
  let K:=cornerPackedRect a b e e
  have hK:IsCompact K:=cornerPackedRect_compact _ _ _ _
  have hKV:K⊆nativeCornerStrip (-(Real.pi/2)) Real.pi:=by
    intro z hz
    have he:z 1=e:=le_antisymm hz.2.2 hz.2.1
    change -(Real.pi/2)<z 1∧z 1<Real.pi
    rw [he]
    cases upper <;> simp [e,cornerNormalOffset] <;> linarith [Real.pi_pos]
  have hsign:|cornerNormalSign upper|=1:=by cases upper <;> simp [cornerNormalSign]
  have hg:TendstoUniformlyOn (fun n s=>cornerInwardDerivative (q n) upper s)
      (fun s=>cornerInwardDerivative v upper s) atTop (Icc a b):=by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (hlim K hK hKV)) ε hε] with n hn s hs
    let z:=microscopicEuclidean (s,e)
    have hz:z∈K:=⟨hs,le_rfl,le_rfl⟩
    have J:=hn z hz
    rw [dist_eq_norm] at J
    have H:|cornerInwardDerivative v upper s-cornerInwardDerivative (q n) upper s|≤
        ‖fderiv ℝ v z-fderiv ℝ (q n) z‖:=by
      unfold cornerInwardDerivative
      rw [←mul_sub,abs_mul,hsign,one_mul]
      simpa only [partialDeriv,sub_apply,Real.norm_eq_abs,norm_stdBasis,mul_one] using
        (fderiv ℝ v z-fderiv ℝ (q n) z).le_opNorm (stdBasis 1)
    rw [Real.dist_eq]
    exact H.trans_lt J
  have hDpos:∀ᶠ n in atTop,0<nativeCornerDensityMoment (S n) (T n) left north r0 (t n):=
    (tendsto_order.1 hD).1 0 hDstar
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  let η:=min (m/2) (ε*(m/2))
  have hη:0<η:=lt_min (by positivity) (by positivity)
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hg) η hη,hclass,
    ht.eventually_ge_atTop (-a),hDpos] with n hn hc ht0 hDn s hs
  have hrx:r0<(S n).μ*Real.pi:=by linarith [hc.2.1,mul_pos (S n).μ_pos Real.pi_pos]
  have hry':r0<Real.pi:=by linarith [Real.pi_pos]
  have htime:0≤t n+s:=by linarith [hs.1]
  have E:=(nativeCornerD0Normalized_edge_trace (S n) (T n) left north upper hr hrx hry' B (t n) s htime hDn).2
  let x:=cornerInwardDerivative v upper s
  let y:=cornerInwardDerivative (q n) upper s
  have hx:m≤x:=hpos s upper
  have hxy:|x-y|<η:=by simpa only [Real.dist_eq,x,y] using hn s hs
  have hy:m/2≤y:=by
    have H:=abs_lt.mp (hxy.trans_le (min_le_left _ _))
    linarith
  rw [E,Real.dist_eq]
  change |Real.log x-Real.log y|<ε
  exact (log_sub_abs_le_lower (by positivity) (by linarith [hx]) hy).trans_lt
    ((div_lt_iff₀ (by positivity:m/2>0)).2 (hxy.trans_le (min_le_right _ _)))

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
