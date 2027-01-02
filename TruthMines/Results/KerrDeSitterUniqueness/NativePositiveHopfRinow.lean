/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativePositiveMetricAimingSphere
import Mathlib.Tactic

/-! # Existence of actual minimizing geodesics under metric completeness

A complete actual positive Riemannian metric gives a global affine
geodesic with an initial segment aiming at the target. The set of
times with this aiming property is a nonempty compact subset of the
distance interval. If its greatest time were short of the target,
another genuine normal aiming step would give a minimizing geodesic
concatenation. The already proved no-corner result and native maximal
geodesic uniqueness then extend the aiming time. This proves the
minimizing-geodesic consequence of Hopf-Rinow (Löh, Prop. 3.3.5
and Cor. 3.3.7). -/

@[expose] public noncomputable section
open Set Filter Metric Bundle MeasureTheory Manifold
open scoped Manifold Topology ContDiff Interval ENNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
open TruthMines.Core.Geometry.Lorentzian.GeodesicFlow
namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalRiemannian
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {E M:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T3Space M] [ConnectedSpace M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : M→Type _)
local notation "TM" => TangentBundle I₀ M

/-- In a connected, metrically complete true positive Riemannian
manifold any two points are joined by a unit-speed minimizing affine
geodesic (when distinct), defined for all real affine times. The
length and endpoint are actual and not assumed. -/
theorem positive_metric_complete_minimizing_geodesic
    (g:PseudoRiemannianMetric I₀ M)
    (hpos:∀p:M,∀v:TangentSpace I₀ p,v≠0→0<g.form p v v)
    (D:Conn)(hm:g.Compatible D)(htor:D.torsion=0)
    (hreg:∀U:Set M,IsOpen U→ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (hcomplete:letI:EMetricSpace M:=positiveRiemannianEMetric g hpos;CompleteSpace M)
    (x y:M):
    letI:RiemannianBundle (fun p:M=>TangentSpace I₀ p):=positiveRiemannianBundle g hpos
    let R:=positiveRiemannianDistance g hpos x y
    ∃γ:ℝ→M,IsGeodesicOn D γ univ∧γ 0=x∧γ R=y∧
      pathELength I₀ γ 0 R=riemannianEDist I₀ x y∧
      (0<R→∀t:ℝ,g.form (γ t) (curveVelocity (I:=I₀) γ t) (curveVelocity (I:=I₀) γ t)=1):=by
  let _:RiemannianBundle (fun p:M=>TangentSpace I₀ p):=positiveRiemannianBundle g hpos
  let d:=positiveRiemannianDistance g hpos
  let R:=d x y
  have hR:0≤R:=positiveRiemannianDistance_nonneg g hpos x y
  have htotal(u:TM):geodesicTimeDomain D hreg u=univ:=
    positive_metric_complete_geodesicTimeDomain_univ g hpos D hm hreg hcomplete u
  have allgeo(u:TM):IsGeodesicOn D (maximalGeodesic D hreg u) univ:=by
    rw [←htotal]
    exact (maximalGeodesic_spec D hreg u).1
  change ∃γ:ℝ→M,IsGeodesicOn D γ univ∧γ 0=x∧γ R=y∧
    pathELength I₀ γ 0 R=riemannianEDist I₀ x y∧
    (0<R→∀t:ℝ,g.form (γ t) (curveVelocity (I:=I₀) γ t) (curveVelocity (I:=I₀) γ t)=1)
  by_cases hR0:R=0
  · have hxy:x=y:=(positiveRiemannianDistance_zero_iff g hpos x y).mp hR0
    let u:TM:=TotalSpace.mk' E x (0:TangentSpace I₀ x)
    let γ:=maximalGeodesic D hreg u
    have gx:γ 0=x:=congrArg (fun z:TM=>z.1) (maximalGeodesic_initial D hreg u)
    refine ⟨γ,allgeo u,gx,?_,?_,?_⟩
    · rw [hR0,gx,hxy]
    · rw [hR0,pathELength_self,hxy,riemannianEDist_self]
    · intro h;linarith
  have hRp:0<R:=lt_of_le_of_ne hR (Ne.symm hR0)
  obtain ⟨r,hr,hrR,η,hη,hη0,hηunit,hrdist,haim⟩:=
    positiveNormal_aiming_step g hpos D hm htor x y hRp
  let u:TM:=tangentLift (E:=E) η 0
  let γ:=maximalGeodesic D hreg u
  have hγ:IsGeodesicOn D γ univ:=allgeo u
  have hinit:tangentLift (E:=E) γ 0=u:=maximalGeodesic_initial D hreg u
  have hγ0:γ 0=x:=(congrArg (fun z:TM=>z.1) hinit).trans hη0
  have rJ:r∈Ioo (-(2*r)) (2*r):=⟨by linarith,by linarith⟩
  have zJ:(0:ℝ)∈Ioo (-(2*r)) (2*r):=⟨by linarith,by linarith⟩
  have eqη:EqOn γ η (Ioo (-(2*r)) (2*r)):=
    (maximalGeodesic_maximal D hreg u isOpen_Ioo (by infer_instance) zJ hη rfl).2
  have unit0:g.form (γ 0) (curveVelocity (I:=I₀) γ 0) (curveVelocity (I:=I₀) γ 0)=1:=by
    have H:=congrArg (fun z:TM=>g.form z.1 z.2 z.2) hinit
    exact H.trans (hηunit 0 ⟨le_rfl,hr.le⟩)
  have unit(t:ℝ):g.form (γ t) (curveVelocity (I:=I₀) γ t) (curveVelocity (I:=I₀) γ t)=1:=
    (positiveGeodesic_metric_speed_sq_constant g D hm isOpen_univ
      (show (univ:Set ℝ).OrdConnected from inferInstance) hγ (mem_univ 0) (mem_univ t)).trans unit0
  have dc:Continuous (fun z:M×M=>d z.1 z.2):=positiveRiemannianDistance_continuous g hpos
  have γc:Continuous γ:=continuousOn_univ.mp hγ.1.continuousOn
  let J:=Icc (0:ℝ) R∩({t|d x (γ t)=t}∩{t|d (γ t) y=R-t})
  have hJ:IsCompact J:=isCompact_Icc.inter_right
    ((isClosed_eq (dc.comp (continuous_const.prodMk γc)) continuous_id).inter
      (isClosed_eq (dc.comp (γc.prodMk continuous_const)) (continuous_const.sub continuous_id)))
  have hrJ:r∈J:=by
    refine ⟨⟨hr.le,hrR.le⟩,?_,?_⟩
    · change d x (γ r)=r
      rw [eqη rJ]
      exact hrdist
    · change d (γ r) y=R-r
      rw [eqη rJ]
      change R=r+d (η r) y at haim
      linarith
  obtain ⟨S,hSJ,hmax⟩:=hJ.exists_isMaxOn ⟨r,hrJ⟩ continuous_id.continuousOn
  have hSr:r≤S:=hmax hrJ
  have hS:0<S:=hr.trans_le hSr
  have hSR:S≤R:=hSJ.1.2
  have hSx:d x (γ S)=S:=hSJ.2.1
  have hSy:d (γ S) y=R-S:=hSJ.2.2
  have hS_eq:S=R:=by
    by_contra H
    have hslt:S<R:=lt_of_le_of_ne hSR H
    have hd:0<d (γ S) y:=by rw [hSy];linarith
    obtain ⟨r',hr',hr'd,η',hη',hη'0,hη'unit,hdist',haim'⟩:=
      positiveNormal_aiming_step g hpos D hm htor (γ S) y hd
    let w:=η' r'
    have cw:S+r'≤R:=by
      change r'<d (γ S) y at hr'd
      rw [hSy] at hr'd
      linarith
    have hxw:d x w=S+r':=by
      apply le_antisymm
      · have H:=positiveRiemannianDistance_triangle g hpos x (γ S) w
        change d (γ S) w=r' at hdist'
        change d x w≤d x (γ S)+d (γ S) w at H
        rw [hSx,hdist'] at H
        exact H
      · have H:=positiveRiemannianDistance_triangle g hpos x w y
        change R≤d x w+d w y at H
        change d (γ S) y=r'+d w y at haim'
        rw [hSy] at haim'
        linarith
    let β:=η'∘fun t:ℝ=>1*t+(-S)
    have bmap:MapsTo (fun t:ℝ=>1*t+(-S)) (Ioo (S-2*r') (S+2*r')) (Ioo (-(2*r')) (2*r')):=by
      intro t ht
      simp only [one_mul]
      constructor <;> linarith [ht.1,ht.2]
    have hβ:IsGeodesicOn D β (Ioo (S-2*r') (S+2*r')):=
      hη'.affine_comp isOpen_Ioo isOpen_Ioo 1 (-S) bmap
    have β0:β S=γ S:=by simpa [β] using hη'0
    have β1:β (S+r')=w:=by
      dsimp [β,w]
      congr 1
      ring
    have βunit(t:ℝ)(ht:t∈Icc S (S+r')):
        g.form (β t) (curveVelocity (I:=I₀) β t) (curveVelocity (I:=I₀) β t)=1:=by
      have Jt:t∈Ioo (S-2*r') (S+2*r'):=⟨by linarith [ht.1],by linarith [ht.2]⟩
      have JT:1*t+(-S)∈Ioo (-(2*r')) (2*r'):=bmap Jt
      have cv:=curveVelocity_affine_comp (a:=1) (b:=(-S)) (t:=t)
        ((hη'.1.contMDiffAt (isOpen_Ioo.mem_nhds JT)).mdifferentiableAt (by simp))
      have ht':1*t+(-S)∈Icc (0:ℝ) r':=⟨by linarith [ht.1],by linarith [ht.2]⟩
      change g.form (η' (1*t+(-S))) (curveVelocity (I:=I₀) β t) (curveVelocity (I:=I₀) β t)=1
      rw [show (curveVelocity (I:=I₀) β t:E)=(1:ℝ)•(curveVelocity (I:=I₀) η' (1*t+(-S)):E) from cv,one_smul]
      exact hη'unit _ ht'
    have hmin:riemannianEDist I₀ (γ 0) (β (S+r'))=
        pathELength I₀ γ 0 S+pathELength I₀ β S (S+r'):=by
      rw [hγ0,β1,←positiveRiemannianDistance_ofReal g hpos,show positiveRiemannianDistance g hpos x w=S+r' from hxw,
        positive_unitSpeed_pathLength g hpos γ hS.le (fun t _=>unit t),
        positive_unitSpeed_pathLength g hpos β (by linarith :S≤S+r') βunit,
        ←ENNReal.ofReal_add (sub_nonneg.mpr hS.le) (sub_nonneg.mpr (by linarith :S≤S+r'))]
      congr 1
      ring
    have gleft:IsGeodesicOn D γ (Ioo (-1:ℝ) (S+1)):=
      ⟨hγ.1.mono (subset_univ _),fun c hc t _ hs=>hγ.2 c hc t (mem_univ _) hs⟩
    have hjoined:=positiveGeodesic_minimizing_join g hpos D hm htor hreg
      (a:=0) (b:=S) (c:=S+r') (aL:=(-1)) (bL:=S+1) (bR:=S-2*r') (cR:=S+2*r')
      (by norm_num) hS (by linarith) (by linarith) (by linarith) (by linarith)
      γ β gleft hβ β0.symm (fun t _=>unit t) βunit hmin
    let ζ:ℝ→M:=fun t=>if t≤S then γ t else β t
    have hgerm:ζ=ᶠ[𝓝 (0:ℝ)]γ:=by
      filter_upwards [isOpen_Iio.mem_nhds hS] with t ht
      simp [ζ,le_of_lt ht]
    have hjet:(curveVelocity (I:=I₀) ζ 0:E)=curveVelocity (I:=I₀) γ 0:=by
      unfold curveVelocity
      rw [hgerm.mfderiv_eq (I:=𝓘(ℝ,ℝ)) (I':=I₀)]
      rfl
    have zinit:tangentLift (E:=E) ζ 0=u:=by
      rw [←hinit]
      exact TotalSpace.ext hgerm.self_of_nhds (heq_of_eq hjet)
    have z0:(0:ℝ)∈Ioo (-1:ℝ) (S+2*r'):=⟨by norm_num,by linarith⟩
    have common:EqOn γ ζ (Ioo (-1:ℝ) (S+2*r')):=
      (maximalGeodesic_maximal D hreg u isOpen_Ioo (by infer_instance) z0 hjoined.2 zinit).2
    have ct:S+r'∈Ioo (-1:ℝ) (S+2*r'):=⟨by linarith,by linarith⟩
    have cont:γ (S+r')=w:=by
      rw [common ct]
      simp [ζ,show ¬S+r'≤S by linarith,β1]
    have new:S+r'∈J:=by
      refine ⟨⟨by linarith,cw⟩,?_,?_⟩
      · change d x (γ (S+r'))=S+r'
        rw [cont]
        exact hxw
      · change d (γ (S+r')) y=R-(S+r')
        rw [cont]
        change d (γ S) y=r'+d w y at haim'
        rw [hSy] at haim'
        linarith
    have hmS:S+r'≤S:=hmax new
    linarith
  have finish:γ R=y:=by
    rw [hS_eq,sub_self] at hSy
    exact (positiveRiemannianDistance_zero_iff g hpos (γ R) y).mp hSy
  refine ⟨γ,hγ,hγ0,finish,?_,fun _=>unit⟩
  rw [positive_unitSpeed_pathLength g hpos γ hR (fun t _=>unit t),sub_zero]
  exact positiveRiemannianDistance_ofReal g hpos x y

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalRiemannian
