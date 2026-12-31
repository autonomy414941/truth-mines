module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.LocalAreaTopology
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.SmoothRadialCutoff
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.WeightedCalculus
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! # Quadratic area distance to a regular collapsed axis

A linearly vanishing density makes the intrinsic distance to the axis
quadratic in the transverse coordinate. The lower comparison uses a
smooth saturated primitive of the transverse differential and applies
to all chains, including those making large excursions along the axis. -/
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Interval ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

/-- Calibrate the distance to a regular collapsed axis even for points
outside the small strip. The truncated lower bound also implies that
approaching the axis in the intrinsic distance forces the transverse
coordinate to tend to zero. -/
theorem axis_distance_lower_truncated {μ : ℝ} {F : Fields} {D A : Set OrbitPlane}
    (hD : Convex ℝ D) (hK : IsCompact D) (hF : ContinuousOn (completionDensity F) D)
    (axis : A= D ∩ {z | z.2=0}) (yNonneg : ∀ z∈D, 0≤z.2)
    {ε c : ℝ} (hε : 0<ε) (hc : 0<c)
    (lo : ∀ z∈D, z.2≤ε → c*z.2≤|completionDensity F z|)
    {p : OrbitPlane} (hp : p∈D) :
    ENNReal.ofReal (c*(min p.2 (ε/2))^2/2)≤areaDistanceTo μ F D p A := by
  have py:=yNonneg p hp
  let R:=ε^2/4
  have hR:0<R := by dsimp [R];positivity
  let f : OrbitPlane→ℝ:=fun z=>clippedRadius R hR (z.2^2/2)
  have reg:ContDiff ℝ 1 f :=
    (clippedRadius_contDiff R hR).comp ((contDiff_snd.pow 2).div_const 2)
  have B (z:OrbitPlane) (hz:z∈D) (w:OrbitPlane) :
      |fderiv ℝ f z w|≤(1/c)*areaSpeed μ F z w := by
    have yz:=yNonneg z hz
    let P:OrbitPlane→ℝ:=fun z=>z.2^2/2
    have dm:HasFDerivAt P (z.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
      have K:=((hasDerivAt_pow 2 z.2).div_const 2).comp_hasFDerivAt z
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)
      convert K using 1
      · rfl
      · apply ContinuousLinearMap.ext;intro w
        simp only [smul_apply,smul_eq_mul]
        change z.2*w.2=(2*z.2^1/2)*w.2
        ring
    have E:=dir_chain (v:=w) dm.differentiableAt (clippedRadius_deriv R hR (P z))
    change |directional w (fun z=>clippedRadius R hR (P z)) z|≤_
    rw [E,show directional w P z=z.2*w.2 by unfold directional;rw [dm.fderiv];rfl]
    by_cases near:z.2≤ε
    · have bh:radiusBump R hR (P z)≤1:=(radiusBump R hR).le_one
      have bn:0≤radiusBump R hR (P z):=(radiusBump R hR).nonneg
      rw [abs_mul,abs_of_nonneg bn,abs_mul,abs_of_nonneg yz]
      have S:|w.2|≤Real.sqrt ((μ*w.1)^2+w.2^2) := by
        rw [←Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
      have H: c*(z.2*|w.2|)≤areaSpeed μ F z w := by
        unfold areaSpeed
        have u:=mul_le_mul (lo z hz near) S (abs_nonneg _) (by positivity)
        linarith only [u]
      calc _ ≤ z.2*|w.2| := mul_le_of_le_one_left (mul_nonneg yz (abs_nonneg _)) bh
           _ ≤ (1/c)*areaSpeed μ F z w := by rw [div_mul_eq_mul_div,one_mul];exact (le_div_iff₀ hc).2 (by linarith only [H])
    · have R0 : radiusBump R hR (P z)=0 := by
        apply (radiusBump R hR).zero_of_le_dist
        change 2*R≤dist (P z) (0:ℝ)
        rw [Real.dist_eq,sub_zero,abs_of_nonneg (by dsimp [P];positivity)]
        dsimp [P,R]
        have nn:ε<z.2 := lt_of_not_ge near
        nlinarith only [sq_nonneg (z.2-ε),mul_nonneg yz (sub_nonneg.mpr nn.le),
          mul_nonneg hε.le (sub_nonneg.mpr nn.le)]
      rw [R0,zero_mul,abs_zero]
      exact mul_nonneg (by positivity) (areaSpeed_nonneg μ F z w)
  obtain ⟨M,hM⟩:=exists_areaDistance_bound (μ:=μ) hD hK hF
  have nonzero (x y:OrbitPlane) (hx:x∈D) (hy:y∈D) : areaDistance μ F D x y≠⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hM x hx y hy)
  have f0 (q:OrbitPlane) (hq:q∈A) : f q=0 := by
    rw [axis] at hq
    unfold f
    rw [hq.2,pow_two,mul_zero,zero_div]
    exact clippedRadius_eq_self R hR le_rfl hR.le
  let y:=min p.2 (ε/2)
  let L:=y^2/2
  have y0:0≤y:=le_min py (half_pos hε).le
  have leP:L≤p.2^2/2 := by
    dsimp only [L]
    nlinarith only [mul_nonneg (sub_nonneg.mpr (show y≤p.2 from min_le_left _ _)) (add_nonneg py y0)]
  have leR:L≤R := by
    dsimp only [L,R]
    nlinarith only [mul_nonneg (sub_nonneg.mpr (show y≤ε/2 from min_le_right _ _))
      (add_nonneg (half_pos hε).le y0),sq_nonneg ε]
  have fp:L≤f p := by
    have B0:clippedRadius R hR L=L:=clippedRadius_eq_self R hR (by dsimp [L];positivity) leR
    have addI:=intervalIntegral.integral_add_adjacent_intervals
      ((radiusBump R hR).continuous.intervalIntegrable (μ:=volume) (0:ℝ) L)
      ((radiusBump R hR).continuous.intervalIntegrable (μ:=volume) L (p.2^2/2))
    have posI:0≤∫ t in L..p.2^2/2,radiusBump R hR t :=
      intervalIntegral.integral_nonneg leP (fun _ _=>(radiusBump R hR).nonneg)
    change clippedRadius R hR L+(∫ t in L..p.2^2/2,radiusBump R hR t)=f p at addI
    rw [B0] at addI
    linarith
  unfold areaDistanceTo
  refine le_iInf fun q=>?_
  have hq:q.val∈D := by
    have h : (q.val:OrbitPlane)∈A:=q.property
    exact (show (q.val:OrbitPlane)∈D ∩ {z | z.2=0} from axis ▸ h).1
  have H:=areaDistance_test_bound hF (fun z _=>reg.contDiffAt) (by positivity : 0≤1/c) B (nonzero p q.val hp hq)
  rw [f0 q.val q.property,zero_sub,abs_neg,abs_of_nonneg (le_trans (by dsimp [L];positivity) fp)] at H
  apply (ENNReal.ofReal_le_iff_le_toReal (nonzero p q.val hp hq)).2
  have z:L≤(areaDistance μ F D p q.val).toReal/c := fp.trans (by simpa only [one_div,mul_comm (c⁻¹),←div_eq_mul_inv] using H)
  have Q:= (le_div_iff₀ hc).1 z
  dsimp only [L,y] at Q
  linarith only [Q]

theorem axis_distance_quadratic {μ : ℝ} {F : Fields} {D A : Set OrbitPlane}
    (hD : Convex ℝ D) (hK : IsCompact D) (hF : ContinuousOn (completionDensity F) D)
    (axis : A= D ∩ {z | z.2=0})
    (yNonneg : ∀ z∈D, 0≤z.2)
    (vertical : ∀ z∈D, (z.1,(0:ℝ))∈D)
    {ε c C : ℝ} (hε : 0<ε) (hc : 0<c) (_hC : 0<C)
    (lo : ∀ z∈D, z.2≤ε → c*z.2≤|completionDensity F z|)
    (hi : ∀ z∈D, z.2≤ε → |completionDensity F z|≤C*z.2)
    {p : OrbitPlane} (hp : p∈D) (small : p.2≤ε/2) :
    ENNReal.ofReal (c*p.2^2/2)≤areaDistanceTo μ F D p A ∧
      areaDistanceTo μ F D p A≤ENNReal.ofReal (C*p.2^2/2) := by
  have py:=yNonneg p hp
  constructor
  · simpa only [min_eq_left small] using axis_distance_lower_truncated (μ:=μ) hD hK hF axis yNonneg hε hc lo hp
  · let q : OrbitPlane := (p.1,0)
    have hq:q∈D := vertical p hp
    have hqA:q∈A := by rw [axis];exact ⟨hq,rfl⟩
    calc _ ≤ areaDistance μ F D p q := iInf_le_of_le ⟨q,hqA⟩ le_rfl
         _ ≤ ENNReal.ofReal (C*p.2^2/2) := ?_
    rw [areaDistance_symm μ F D p q]
    let γ:=fun t:ℝ=>(p.1,t*p.2)
    have g0:γ 0=q:=by simp [γ,q]
    have g1:γ 1=p:=by simp [γ]
    have regγ (t:ℝ) : ContDiffAt ℝ 1 γ t := contDiffAt_const.prodMk (contDiffAt_id.mul contDiffAt_const)
    have image : MapsTo γ (Icc 0 1) D := by
      intro t ht
      have E:γ t=(1-t)•q+t•p := by ext <;> simp [γ,q] <;> ring
      rw [E];exact hD hq hp (sub_nonneg.mpr ht.2) ht.1 (by ring)
    have dγ(t:ℝ):HasDerivAt γ (0,p.2) t := by
      have h : HasDerivAt (fun t:ℝ=>t*p.2) p.2 t := by simpa using (hasDerivAt_id t).mul_const p.2
      exact HasDerivAt.prodMk (hasDerivAt_const t p.1) h
    have arc:HasAreaChain μ F D (γ 0) (γ 1) (areaArcLength μ F γ) := .arc γ (fun t _=>regγ t) image
    have A:=areaDistance_le arc
    rw [g0,g1,areaArcLength_eq_integral μ F hF (fun t _=>regγ t) image] at A
    apply A.trans
    apply ENNReal.ofReal_le_ofReal
    have E(t:ℝ)(ht:t∈Icc (0:ℝ) 1):areaSpeed μ F (γ t) (deriv γ t)≤C*p.2^2*t := by
      have y: (γ t).2≤ε := by
        change t*p.2≤ε
        have H:=mul_nonneg (sub_nonneg.mpr ht.2) py
        nlinarith only [H,small,hε]
      rw [(dγ t).deriv,areaSpeed]
      change |completionDensity F (γ t)| * Real.sqrt ((μ*0)^2+p.2^2)≤_
      simp [Real.sqrt_sq py]
      have H:=mul_le_mul_of_nonneg_right (hi _ (image ht) y) py
      dsimp [γ] at H
      linarith only [H]
    have I := (speed_continuous μ F hF (fun t _=>regγ t) image).intervalIntegrable_of_Icc (μ:=volume) zero_le_one
    have intR : IntervalIntegrable (fun t:ℝ=>C*p.2^2*t) volume 0 1 :=
      (continuous_const.mul continuous_id).intervalIntegrable 0 1
    calc _ ≤ ∫ t in (0:ℝ)..1,C*p.2^2*t := intervalIntegral.integral_mono_on zero_le_one I intR E
         _ = _ := by rw [intervalIntegral.integral_const_mul,integral_id];ring


/-- Every two points on one collapsed axis are at zero intrinsic distance;
the distance to the axis is its distance to any of these representatives. -/
theorem axis_distanceTo_eq_point {μ:ℝ} {F:Fields} {D A:Set OrbitPlane}
    (hD:Convex ℝ D) {y0:ℝ}
    (axis:A=D∩{z|z.2=y0}) (vanish:∀q∈A,F.axial q=0)
    (p:OrbitPlane) {a:OrbitPlane}(ha:a∈A) :
    areaDistanceTo μ F D p A=areaDistance μ F D p a := by
  have aD:a∈D∧a.2=y0 := by rw [axis] at ha;exact ha
  have zero (q:OrbitPlane)(hq:q∈A):areaDistance μ F D a q=0 := by
    have qD:q∈D∧q.2=y0:=by rw [axis] at hq;exact hq
    let γ:=fun t:ℝ=>(1-t)•a+t•q
    have reg:∀t∈Icc (0:ℝ) 1,ContDiffAt ℝ 1 γ t := fun _ _=>
      (contDiffAt_const.sub contDiffAt_id).smul contDiffAt_const |>.add (contDiffAt_id.smul contDiffAt_const)
    have img:MapsTo γ (Icc (0:ℝ) 1) D:=fun t ht=>hD aD.1 qD.1 (sub_nonneg.mpr ht.2) ht.1 (by ring)
    have ax:∀t∈Icc (0:ℝ) 1,F.axial (γ t)=0:=by
      intro t ht
      apply vanish
      rw [axis]
      refine ⟨img ht,?_⟩
      change (γ t).2=y0
      simp [γ,aD.2,qD.2];ring
    have L:=areaDistance_le (HasAreaChain.arc (μ:=μ) (F:=F) γ reg img)
    have e0:γ 0=a:=by simp [γ]
    have e1:γ 1=q:=by simp [γ]
    rw [e0,e1,areaArcLength_axis ax] at L
    exact le_bot_iff.mp L
  unfold areaDistanceTo
  apply le_antisymm
  · exact iInf_le_of_le ⟨a,ha⟩ le_rfl
  · refine le_iInf fun q=>?_
    have H:=areaDistance_triangle μ F D p q.val a
    rw [areaDistance_symm μ F D q.val a,zero q.val q.property,add_zero] at H
    exact H

/-- A sequence of points in the positive interior approaching the
collapsed axis in actual intrinsic distance also approaches it in the
transverse chart coordinate, even though the tangential coordinate is
not yet controlled. -/
theorem axis_height_tendsto_zero {μ:ℝ} {F:Fields} {D A:Set OrbitPlane}
    (hD:Convex ℝ D) (hK:IsCompact D) (hF:ContinuousOn (completionDensity F) D)
    (axis:A=D∩{z|z.2=0}) (yNonneg:∀z∈D,0≤z.2)
    {ε c δ:ℝ}(hε:0<ε)(hc:0<c)(hδ:0<δ)
    (lo:∀z∈D,z.2≤ε→c*z.2≤|completionDensity F z|)
    {γ:ℝ→OrbitPlane}(image:MapsTo γ (Ioo (0:ℝ) δ) D)
    (dist:∀s∈Ioo (0:ℝ) δ,areaDistanceTo μ F D (γ s) A=ENNReal.ofReal s) :
    Tendsto (fun s=>(γ s).2) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro η hη
  let e:=min η (ε/2)
  have e0:0<e:=lt_min hη (half_pos hε)
  have S:∀ᶠ s in 𝓝[>] (0:ℝ),s∈Ioo 0 δ :=
    inter_mem self_mem_nhdsWithin ((eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds)
  have Q:∀ᶠ s in 𝓝[>] (0:ℝ),s<c*e^2/2 :=
    (eventually_lt_nhds (by positivity:0<c*e^2/2)).filter_mono nhdsWithin_le_nhds
  filter_upwards [S,Q] with s hs hsmall
  have y0:=yNonneg _ (image hs)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg y0]
  by_contra! H
  have L:=axis_distance_lower_truncated (μ:=μ) hD hK hF axis yNonneg hε hc lo (image hs)
  rw [dist s hs,ENNReal.ofReal_le_ofReal_iff hs.1.le] at L
  have u:e≤min (γ s).2 (ε/2):=min_le_min H le_rfl
  have v: e^2≤(min (γ s).2 (ε/2))^2 := by
    have t0:0≤min (γ s).2 (ε/2):=le_min y0 (half_pos hε).le
    nlinarith only [mul_nonneg (sub_nonneg.mpr u) (add_nonneg t0 e0.le)]
  nlinarith only [L,hsmall,mul_le_mul_of_nonneg_left v hc.le]

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
