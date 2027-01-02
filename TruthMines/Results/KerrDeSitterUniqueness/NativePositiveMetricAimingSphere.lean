/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativePositiveMetricGeodesicComplete
public import TruthMines.Core.Geometry.Lorentzian.LeviCivitaChart
import Mathlib.Tactic

/-! # A genuine normal geodesic aiming at a distant point

On a connected positive Riemannian manifold, the true extended distance
is finite. A sufficiently small compact metric sphere has a closest
point to the target. Approximate genuine paths crossing that sphere
prove the exact aiming equality. This is the first part of Löh,
Proposition 3.3.5. -/

@[expose] public noncomputable section
open Set Filter Metric Bundle MeasureTheory Manifold
open scoped Manifold Topology ContDiff Interval ENNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalRiemannian
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {E M:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : M→Type _)

/-- Compatible torsion-free connections have the same genuine geodesic
predicate. Only their values on differentiable chart fields are used. -/
theorem positiveMetric_geodesic_congr_connection (g:PseudoRiemannianMetric I₀ M)
    {D₁ D₂:Conn}(hm₁:g.Compatible D₁)(ht₁:D₁.torsion=0)
    (hm₂:g.Compatible D₂)(ht₂:D₂.torsion=0)
    {γ:ℝ→M}{J:Set ℝ}(hg:IsGeodesicOn D₁ γ J):IsGeodesicOn D₂ γ J:=by
  refine ⟨hg.1,fun c hc t ht hsrc=>?_⟩
  rw [←g.compatible_torsionFree_unique D₁ D₂ hm₁ hm₂ ht₁ ht₂ (γ t)
    (AtlasChart.field c (chartVelocity c γ t)) (AtlasChart.field_mdifferentiable c hc _ hsrc)
    (AtlasChart.field c (chartVelocity c γ t) (γ t))]
  exact hg.2 c hc t ht hsrc

variable [T3Space M] [ConnectedSpace M]

omit [CompleteSpace E] in
/-- Connectedness of the original manifold makes its genuine Riemannian
extended metric finite between any two points. -/
theorem positiveRiemannian_edist_finite
    (g:PseudoRiemannianMetric I₀ M)
    (hpos:∀p:M,∀v:TangentSpace I₀ p,v≠0→0<g.form p v v)
    (x y:M):
    letI:RiemannianBundle (fun p:M=>TangentSpace I₀ p):=positiveRiemannianBundle g hpos
    riemannianEDist I₀ x y≠⊤:=by
  let _:RiemannianBundle (fun p:M=>TangentSpace I₀ p):=positiveRiemannianBundle g hpos
  let _:EMetricSpace M:=positiveRiemannianEMetric g hpos
  let A: Set M:={z|edist x z≠⊤}
  have hOpen:IsOpen A:=isOpen_iff_mem_nhds.mpr fun z hz=>by
    apply Filter.mem_of_superset (Metric.eball_mem_nhds z (show (0:ℝ≥0∞)<1 from zero_lt_one))
    intro w hw
    have hf:edist z w≠⊤:=ne_top_of_le_ne_top ENNReal.one_ne_top
      (by rw [edist_comm];exact le_of_lt hw)
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hz,hf⟩) (edist_triangle x z w)
  have hCompl:IsOpen Aᶜ:=isOpen_iff_mem_nhds.mpr fun z hz=>by
    apply Filter.mem_of_superset (Metric.eball_mem_nhds z (show (0:ℝ≥0∞)<1 from zero_lt_one))
    intro w hw hW
    have hf:edist w z≠⊤:=ne_top_of_le_ne_top ENNReal.one_ne_top (le_of_lt hw)
    exact hz (ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hW,hf⟩) (edist_triangle x w z))
  have hx:x∈A:=by change edist x x≠⊤;simp
  rcases isClopen_iff.mp (show IsClopen A from ⟨isOpen_compl_iff.mp hCompl,hOpen⟩) with h|h
  · rw [h] at hx
    exact False.elim hx
  · have hy:y∈A:=by rw [h];exact mem_univ _
    exact hy

/-- The real distance of the actual positive metric. -/
def positiveRiemannianDistance (g:PseudoRiemannianMetric I₀ M)
    (hpos:∀p:M,∀v:TangentSpace I₀ p,v≠0→0<g.form p v v)(x y:M):ℝ:=
  letI:RiemannianBundle (fun p:M=>TangentSpace I₀ p):=positiveRiemannianBundle g hpos
  (riemannianEDist I₀ x y).toReal

omit [CompleteSpace E] in
theorem positiveRiemannianDistance_ofReal
    (g:PseudoRiemannianMetric I₀ M)
    (hpos:∀p:M,∀v:TangentSpace I₀ p,v≠0→0<g.form p v v) (x y:M):
    letI:RiemannianBundle (fun p:M=>TangentSpace I₀ p):=positiveRiemannianBundle g hpos
    ENNReal.ofReal (positiveRiemannianDistance g hpos x y)=riemannianEDist I₀ x y:=
  ENNReal.ofReal_toReal (positiveRiemannian_edist_finite g hpos x y)

omit [CompleteSpace E] [T3Space M] [ConnectedSpace M] in
theorem positiveRiemannianDistance_nonneg
    (g:PseudoRiemannianMetric I₀ M)
    (hpos:∀p:M,∀v:TangentSpace I₀ p,v≠0→0<g.form p v v) (x y:M):0≤positiveRiemannianDistance g hpos x y:=ENNReal.toReal_nonneg

omit [CompleteSpace E] [T3Space M] [ConnectedSpace M] in
theorem positiveRiemannianDistance_self
    (g:PseudoRiemannianMetric I₀ M)
    (hpos:∀p:M,∀v:TangentSpace I₀ p,v≠0→0<g.form p v v) (x:M):positiveRiemannianDistance g hpos x x=0:=by
  let _:RiemannianBundle (fun p:M=>TangentSpace I₀ p):=positiveRiemannianBundle g hpos
  unfold positiveRiemannianDistance
  rw [riemannianEDist_self,ENNReal.toReal_zero]

omit [CompleteSpace E] in
theorem positiveRiemannianDistance_zero_iff
    (g:PseudoRiemannianMetric I₀ M)
    (hpos:∀p:M,∀v:TangentSpace I₀ p,v≠0→0<g.form p v v) (x y:M):positiveRiemannianDistance g hpos x y=0↔x=y:=by
  let _:RiemannianBundle (fun p:M=>TangentSpace I₀ p):=positiveRiemannianBundle g hpos
  let _:EMetricSpace M:=positiveRiemannianEMetric g hpos
  constructor
  · intro h
    have H:=positiveRiemannianDistance_ofReal g hpos x y
    rw [h,ENNReal.ofReal_zero] at H
    exact edist_eq_zero.mp H.symm
  · rintro rfl
    exact positiveRiemannianDistance_self g hpos x

omit [CompleteSpace E] in
theorem positiveRiemannianDistance_triangle
    (g:PseudoRiemannianMetric I₀ M)
    (hpos:∀p:M,∀v:TangentSpace I₀ p,v≠0→0<g.form p v v) (x y z:M):positiveRiemannianDistance g hpos x z≤positiveRiemannianDistance g hpos x y+positiveRiemannianDistance g hpos y z:=by
  let _:RiemannianBundle (fun p:M=>TangentSpace I₀ p):=positiveRiemannianBundle g hpos
  have T:riemannianEDist I₀ x z≤riemannianEDist I₀ x y+riemannianEDist I₀ y z:=riemannianEDist_triangle
  have hf₁:=positiveRiemannian_edist_finite g hpos x y
  have hf₂:=positiveRiemannian_edist_finite g hpos y z
  have H:=ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf₁,hf₂⟩) T
  rw [ENNReal.toReal_add hf₁ hf₂] at H
  exact H

omit [CompleteSpace E] in
theorem positiveRiemannianDistance_continuous
    (g:PseudoRiemannianMetric I₀ M)
    (hpos:∀p:M,∀v:TangentSpace I₀ p,v≠0→0<g.form p v v) :Continuous (fun z:M×M=>positiveRiemannianDistance g hpos z.1 z.2):=by
  let _:RiemannianBundle (fun p:M=>TangentSpace I₀ p):=positiveRiemannianBundle g hpos
  let _:EMetricSpace M:=positiveRiemannianEMetric g hpos
  apply continuous_iff_continuousAt.mpr
  intro z
  have h:ContinuousAt (fun z:M×M=>edist z.1 z.2) z:=continuous_edist.continuousAt
  have hf:ContinuousAt ENNReal.toReal (edist z.1 z.2):=
    ENNReal.continuousAt_toReal (positiveRiemannian_edist_finite g hpos z.1 z.2)
  change ContinuousAt (fun w:M×M=>(edist w.1 w.2).toReal) z
  exact ContinuousAt.comp (f:=fun w:M×M=>edist w.1 w.2) (x:=z) hf h

omit [CompleteSpace E] in
/-- A real distance is bounded by the actual length of any genuine C1
path, in the extended metric. -/
theorem positiveRiemannianDistance_le_pathLength
    (g:PseudoRiemannianMetric I₀ M)
    (hpos:∀p:M,∀v:TangentSpace I₀ p,v≠0→0<g.form p v v) {γ:ℝ→M}{a b:ℝ}
    (hab:a≤b)(hγ:ContMDiffOn 𝓘(ℝ,ℝ) I₀ 1 γ (Icc a b)):
    letI:RiemannianBundle (fun p:M=>TangentSpace I₀ p):=positiveRiemannianBundle g hpos
    ENNReal.ofReal (positiveRiemannianDistance g hpos (γ a) (γ b))≤pathELength I₀ γ a b:=by
  let _:RiemannianBundle (fun p:M=>TangentSpace I₀ p):=positiveRiemannianBundle g hpos
  rw [positiveRiemannianDistance_ofReal g hpos]
  exact riemannianEDist_le_pathELength hγ rfl rfl hab

omit [CompleteSpace E] in
/-- At any positive radius strictly below the distance to a target, an
actual approximating path crosses its real metric sphere. -/
theorem positiveRiemannian_path_crosses_sphere
    (g:PseudoRiemannianMetric I₀ M)
    (hpos:∀p:M,∀v:TangentSpace I₀ p,v≠0→0<g.form p v v) {x y:M}{r:ℝ}(hr:0≤r)(hry:r≤positiveRiemannianDistance g hpos x y)
    {γ:ℝ→M}(gx:γ 0=x)(gy:γ 1=y)(hγ:ContinuousOn γ (Icc (0:ℝ) 1)):
    ∃t∈Icc (0:ℝ) 1,positiveRiemannianDistance g hpos x (γ t)=r:=by
  have H:ContinuousOn (fun t=>positiveRiemannianDistance g hpos x (γ t)) (Icc (0:ℝ) 1):=
    (positiveRiemannianDistance_continuous g hpos).comp_continuousOn
      (continuousOn_const.prodMk hγ)
  apply intermediate_value_Icc zero_le_one H
  rw [gx,gy,positiveRiemannianDistance_self]
  exact ⟨hr,hry⟩

omit [CompleteSpace E] in
/-- A compact small distance sphere has a closest point to the target,
and the exact aiming equality follows from crossing every sufficiently
short approximating path. -/
theorem positiveRiemannian_compact_sphere_aims
    (g:PseudoRiemannianMetric I₀ M)
    (hpos:∀p:M,∀v:TangentSpace I₀ p,v≠0→0<g.form p v v)
    (x y:M){r:ℝ}(hr:0<r)(hry:r<positiveRiemannianDistance g hpos x y)
    (hcompact:IsCompact {z:M|positiveRiemannianDistance g hpos x z=r}):
    ∃z:M,positiveRiemannianDistance g hpos x z=r∧positiveRiemannianDistance g hpos x y=r+positiveRiemannianDistance g hpos z y:=by
  let _:RiemannianBundle (fun p:M=>TangentSpace I₀ p):=positiveRiemannianBundle g hpos
  have hf:=positiveRiemannian_edist_finite g hpos x y
  obtain ⟨γ,gx,gy,hγ,_⟩:=exists_lt_of_riemannianEDist_lt (lt_top_iff_ne_top.mpr hf)
  obtain ⟨t,_,ht⟩:=positiveRiemannian_path_crosses_sphere g hpos hr.le hry.le gx gy hγ.continuousOn
  have sne:({z:M|positiveRiemannianDistance g hpos x z=r}:Set M).Nonempty:=⟨γ t,ht⟩
  have H:Continuous (fun z=>positiveRiemannianDistance g hpos z y):=(positiveRiemannianDistance_continuous g hpos).comp
    (continuous_id.prodMk continuous_const)
  obtain ⟨z,hz,hmin⟩:=hcompact.exists_isMinOn sne H.continuousOn
  refine ⟨z,hz,le_antisymm ?_ ?_⟩
  · have T:=positiveRiemannianDistance_triangle g hpos x z y
    rwa [show positiveRiemannianDistance g hpos x z=r from hz] at T
  · by_contra h
    have hlt:positiveRiemannianDistance g hpos x y<r+positiveRiemannianDistance g hpos z y:=lt_of_not_ge h
    have hcomp:riemannianEDist I₀ x y<ENNReal.ofReal (r+positiveRiemannianDistance g hpos z y):=by
      rw [←positiveRiemannianDistance_ofReal g hpos]
      exact (ENNReal.ofReal_lt_ofReal_iff (add_pos_of_pos_of_nonneg hr
        (positiveRiemannianDistance_nonneg g hpos z y))).2 hlt
    obtain ⟨η,ex,ey,hη,lη⟩:=exists_lt_of_riemannianEDist_lt hcomp
    obtain ⟨s,hs,he⟩:=positiveRiemannian_path_crosses_sphere g hpos hr.le hry.le ex ey hη.continuousOn
    have h₁:=positiveRiemannianDistance_le_pathLength g hpos hs.1
      (hη.mono (Icc_subset_Icc_right hs.2))
    have h₂:=positiveRiemannianDistance_le_pathLength g hpos hs.2
      (hη.mono (Icc_subset_Icc_left hs.1))
    rw [ex,he] at h₁
    rw [ey] at h₂
    have hl₂:ENNReal.ofReal (positiveRiemannianDistance g hpos z y)≤pathELength I₀ η s 1:=
      (ENNReal.ofReal_le_ofReal (hmin (show η s∈{z:M|positiveRiemannianDistance g hpos x z=r} from he))).trans h₂
    have T:=add_le_add h₁ hl₂
    rw [pathELength_add hs.1 hs.2,←ENNReal.ofReal_add hr.le
      (positiveRiemannianDistance_nonneg g hpos z y)] at T
    exact (not_lt_of_ge T) lη

/-- The normal geodesic step towards a target has positive unit speed
and exact aiming equality, for the fixed actual compatible connection. -/
theorem positiveNormal_aiming_step
    (g:PseudoRiemannianMetric I₀ M)
    (hpos:∀p:M,∀v:TangentSpace I₀ p,v≠0→0<g.form p v v)
    (D:Conn)(hm:g.Compatible D)(htor:D.torsion=0)
    (x y:M)(hxy:0<positiveRiemannianDistance g hpos x y):
    ∃r:ℝ,0<r∧r<positiveRiemannianDistance g hpos x y∧∃η:ℝ→M,
      IsGeodesicOn D η (Ioo (-(2*r)) (2*r))∧η 0=x∧
      (∀t∈Icc (0:ℝ) r,g.form (η t) (curveVelocity (I:=I₀) η t) (curveVelocity (I:=I₀) η t)=1)∧
      positiveRiemannianDistance g hpos x (η r)=r∧positiveRiemannianDistance g hpos x y=r+positiveRiemannianDistance g hpos (η r) y:=by
  let _:RiemannianBundle (fun p:M=>TangentSpace I₀ p):=positiveRiemannianBundle g hpos
  obtain ⟨D₀,exp,R,hm₀,ht₀,hR,_,_,hRad,hBall⟩:=positiveNormal_distance_minimizing g hpos x
  let r:=min (R/2) (positiveRiemannianDistance g hpos x y/2)
  have hr:0<r:=lt_min (by linarith) (by linarith)
  have hrr:r<R:=(min_le_left _ _).trans_lt (half_lt_self hR)
  have hry:r<positiveRiemannianDistance g hpos x y:=(min_le_right _ _).trans_lt (half_lt_self hxy)
  obtain ⟨_,hClosed,hcomp⟩:=hBall r hr hrr
  have hdc:Continuous (positiveRiemannianDistance g hpos x):=(positiveRiemannianDistance_continuous g hpos).comp
    (continuous_const.prodMk continuous_id)
  have sphereClosed:IsClosed {z:M|positiveRiemannianDistance g hpos x z=r}:=isClosed_singleton.preimage hdc
  have sub:{z:M|positiveRiemannianDistance g hpos x z=r}⊆{z:M|riemannianEDist I₀ x z≤ENNReal.ofReal r}:=by
    intro z hz
    change riemannianEDist I₀ x z≤ENNReal.ofReal r
    rw [←positiveRiemannianDistance_ofReal g hpos,show positiveRiemannianDistance g hpos x z=r from hz]
  have sphereComp:=hcomp.of_isClosed_subset sphereClosed sub
  obtain ⟨z,hz,haim⟩:=positiveRiemannian_compact_sphere_aims g hpos x y hr hry sphereComp
  have Z:z∈{z:M|riemannianEDist I₀ x z≤ENNReal.ofReal r}:=sub hz
  rw [hClosed] at Z
  obtain ⟨v,hv,hvz⟩:=Z
  obtain ⟨he,γ,hγ₀,g0,g1,gL⟩:=hRad v ((show positiveFormRadius (g.form x) v≤r from hv).trans hrr.le)
  have hγ:IsGeodesicOn D γ (Ioo (-2:ℝ) 2):=
    positiveMetric_geodesic_congr_connection g hm₀ ht₀ hm htor hγ₀
  have hrad:positiveFormRadius (g.form x) v=r:=by
    rw [hvz,←positiveRiemannianDistance_ofReal g hpos,hz] at he
    exact ((ENNReal.ofReal_eq_ofReal_iff hr.le (Real.sqrt_nonneg _)).mp he).symm
  have hzero:(0:ℝ)∈Ioo (-2:ℝ) 2:=by norm_num
  have hone:(1:ℝ)∈Ioo (-2:ℝ) 2:=by norm_num
  have len:=positiveGeodesic_constantSpeed_length g hpos D hm isOpen_Ioo
    (show (Ioo (-2:ℝ) 2).OrdConnected from inferInstance) hγ hzero hzero hone zero_le_one
  rw [gL,hrad,sub_zero,mul_one] at len
  have ks:positiveFormRadius (g.form (γ 0)) (curveVelocity (I:=I₀) γ 0)=r:=
    ((ENNReal.ofReal_eq_ofReal_iff hr.le (Real.sqrt_nonneg _)).mp len).symm
  have sq0:g.form (γ 0) (curveVelocity (I:=I₀) γ 0) (curveVelocity (I:=I₀) γ 0)=r^2:=by
    have H:0≤g.form (γ 0) (curveVelocity (I:=I₀) γ 0) (curveVelocity (I:=I₀) γ 0):=by
      by_cases hv:curveVelocity (I:=I₀) γ 0=0
      · simp [hv]
      · exact (hpos _ _ hv).le
    have E:=Real.sq_sqrt H
    change Real.sqrt (g.form (γ 0) (curveVelocity (I:=I₀) γ 0) (curveVelocity (I:=I₀) γ 0))=r at ks
    rw [ks] at E
    exact E.symm
  let η:=γ∘fun t:ℝ=>r⁻¹*t+0
  have mapJ:MapsTo (fun t:ℝ=>r⁻¹*t+0) (Ioo (-(2*r)) (2*r)) (Ioo (-2:ℝ) 2):=by
    intro t ht
    simp only [add_zero]
    rw [inv_mul_eq_div]
    constructor
    · apply (lt_div_iff₀ hr).2
      linarith [ht.1]
    · apply (div_lt_iff₀ hr).2
      exact ht.2
  have hη:=hγ.affine_comp isOpen_Ioo isOpen_Ioo r⁻¹ 0 mapJ
  have h0:η 0=x:=by simpa [η] using g0
  have h1:η r=z:=by simp [η,hr.ne',g1,hvz]
  have unit(t:ℝ)(ht:t∈Icc 0 r):
      g.form (η t) (curveVelocity (I:=I₀) η t) (curveVelocity (I:=I₀) η t)=1:=by
    have hj:t∈Ioo (-(2*r)) (2*r):=⟨by linarith [ht.1],by linarith [ht.2]⟩
    have hj':r⁻¹*t+0∈Ioo (-2:ℝ) 2:=mapJ hj
    have cv:=curveVelocity_affine_comp (a:=r⁻¹) (b:=0) (t:=t)
      ((hγ.1.contMDiffAt (isOpen_Ioo.mem_nhds hj')).mdifferentiableAt (by simp))
    have hs:=positiveGeodesic_metric_speed_sq_constant g D hm isOpen_Ioo
      (show (Ioo (-2:ℝ) 2).OrdConnected from inferInstance) hγ hzero hj'
    change g.form (γ (r⁻¹*t+0)) (curveVelocity (I:=I₀) η t) (curveVelocity (I:=I₀) η t)=1
    rw [show (curveVelocity (I:=I₀) η t:E)=r⁻¹•(curveVelocity (I:=I₀) γ (r⁻¹*t+0):E) from cv]
    simp only [map_smul,smul_apply,smul_eq_mul,hs,sq0]
    field_simp [hr.ne']
  exact ⟨r,hr,hry,η,hη,h0,unit,h1.symm ▸ hz,h1.symm ▸ haim⟩

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalRiemannian
