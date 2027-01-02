/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativePositiveFirstVariation
public import TruthMines.Core.Geometry.Lorentzian.GeodesicExponential.ShortGeodesic
import Mathlib.Tactic

/-! # A minimizing affine geodesic concatenation has no corner

The two true unit-speed geodesic extensions are varied on short compact
segments in one chart. The actual triangle inequality gives a local
length minimum for these variations. The first variation is the negative
squared norm of the difference of the two junction velocities. Smooth
gluing then follows from actual geodesic ODE uniqueness. This is the
two-geodesic case of Löh, Theorem 3.2.11 and Corollary 3.2.12. -/

@[expose] public noncomputable section
open Set Filter Metric Bundle MeasureTheory Manifold
open scoped Manifold Topology ContDiff Interval ENNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalRiemannian
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 100000

variable {E M:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : M→Type _)

omit [CompleteSpace E] in
/-- A true unit-speed smooth segment has its actual parameter length. -/
theorem positive_unitSpeed_pathLength (g:PseudoRiemannianMetric I₀ M)
    (hpos:∀p:M,∀v:TangentSpace I₀ p,v≠0→0<g.form p v v)
    (γ:ℝ→M){a b:ℝ}(_hab:a≤b)
    (hunit:∀t∈Icc a b,g.form (γ t) (curveVelocity (I:=I₀) γ t) (curveVelocity (I:=I₀) γ t)=1):
    letI:RiemannianBundle (fun p:M=>TangentSpace I₀ p):=positiveRiemannianBundle g hpos
    pathELength I₀ γ a b=ENNReal.ofReal (b-a):=by
  let _:RiemannianBundle (fun p:M=>TangentSpace I₀ p):=positiveRiemannianBundle g hpos
  rw [pathELength_eq_lintegral_mfderiv_Icc]
  calc
    _=∫⁻t in Icc a b,(1:ℝ≥0∞):=by
      apply setLIntegral_congr_fun measurableSet_Icc
      intro t ht
      have H:=positiveRiemannian_norm_sq g hpos (γ t) (curveVelocity (I:=I₀) γ t)
      rw [hunit t ht] at H
      have hnorm:‖curveVelocity (I:=I₀) γ t‖=1:=by
        nlinarith [norm_nonneg (curveVelocity (I:=I₀) γ t)]
      change ‖curveVelocity (I:=I₀) γ t‖ₑ=1
      rw [←ofReal_norm,hnorm,ENNReal.ofReal_one]
    _=_:=by simp [Real.volume_Icc]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I₀ ∞ M] in
private theorem chartVelocity_eventuallyEq (ch:OpenPartialHomeomorph M E)
    {f g:ℝ→M}{t:ℝ}(h:f=ᶠ[𝓝 t]g):chartVelocity ch f t=chartVelocity ch g t:=by
  have H:(curveVelocity (I:=I₀) f t:E)=curveVelocity (I:=I₀) g t:=by
    unfold curveVelocity
    rw [h.mfderiv_eq (I:=𝓘(ℝ,ℝ)) (I':=I₀)]
    rfl
  unfold chartVelocity
  rw [h.self_of_nhds,H]

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
private theorem geodesic_rate_eventuallyEq (D:Conn)(ch:OpenPartialHomeomorph M E)
    {f g:ℝ→M}{t:ℝ}(h:f=ᶠ[𝓝 t]g)
    (rate:HasDerivAt (chartVelocity ch g)
      (-mvfderiv I₀ ch (g t) (D (AtlasChart.field ch (chartVelocity ch g t)) (g t)
        (AtlasChart.field ch (chartVelocity ch g t) (g t)))) t):
    HasDerivAt (chartVelocity ch f)
      (-mvfderiv I₀ ch (f t) (D (AtlasChart.field ch (chartVelocity ch f t)) (f t)
        (AtlasChart.field ch (chartVelocity ch f t) (f t)))) t:=by
  have eq:chartVelocity ch f=ᶠ[𝓝 t]chartVelocity ch g:=
    h.eventuallyEq_nhds.mono fun _ hs=>chartVelocity_eventuallyEq ch hs
  rw [h.self_of_nhds,chartVelocity_eventuallyEq ch h]
  exact rate.congr_of_eventuallyEq eq

/-- Unit-speed affine geodesic pieces which attain the actual metric
distance when concatenated cannot have a corner. The joined curve is a
genuine smooth affine geodesic on the entire extended interval. -/
theorem positiveGeodesic_minimizing_join
    (g:PseudoRiemannianMetric I₀ M)
    (hpos:∀p:M,∀v:TangentSpace I₀ p,v≠0→0<g.form p v v)
    (D:Conn)(hmet:g.Compatible D)(htor:D.torsion=0)
    (hreg:∀U:Set M,IsOpen U→ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    {a b c aL bL bR cR:ℝ}
    (haL:aL<a)(hab:a<b)(hbL:b<bL)(hbR:bR<b)(hbc:b<c)(hcR:c<cR)
    (γ₁ γ₂:ℝ→M)(hg₁:IsGeodesicOn D γ₁ (Ioo aL bL))(hg₂:IsGeodesicOn D γ₂ (Ioo bR cR))
    (hjoin:γ₁ b=γ₂ b)
    (hu₁:∀t∈Icc a b,g.form (γ₁ t) (curveVelocity (I:=I₀) γ₁ t) (curveVelocity (I:=I₀) γ₁ t)=1)
    (hu₂:∀t∈Icc b c,g.form (γ₂ t) (curveVelocity (I:=I₀) γ₂ t) (curveVelocity (I:=I₀) γ₂ t)=1)
    (hmin:letI:RiemannianBundle (fun p:M=>TangentSpace I₀ p):=positiveRiemannianBundle g hpos
      riemannianEDist I₀ (γ₁ a) (γ₂ c)=pathELength I₀ γ₁ a b+pathELength I₀ γ₂ b c):
    (curveVelocity (I:=I₀) γ₁ b:E)=(curveVelocity (I:=I₀) γ₂ b:E)∧
      IsGeodesicOn D (fun t=>if t≤b then γ₁ t else γ₂ t) (Ioo aL cR):=by
  let _:RiemannianBundle (fun p:M=>TangentSpace I₀ p):=positiveRiemannianBundle g hpos
  have hbb₁:b∈Ioo aL bL:=⟨haL.trans hab,hbL⟩
  have hbb₂:b∈Ioo bR cR:=⟨hbR,hbc.trans hcR⟩
  let ch:=chartAt E (γ₁ b)
  have hch:ch∈IsManifold.maximalAtlas I₀ ∞ M:=IsManifold.chart_mem_maximalAtlas _
  have hp:γ₁ b∈ch.source:=mem_chart_source E _
  have nh:Ioo aL bL∩Ioo bR cR∩γ₁⁻¹'ch.source∩γ₂⁻¹'ch.source∈𝓝 b:=
    inter_mem (inter_mem (inter_mem (isOpen_Ioo.mem_nhds hbb₁) (isOpen_Ioo.mem_nhds hbb₂))
      ((hg₁.1.contMDiffAt (isOpen_Ioo.mem_nhds hbb₁)).continuousAt.preimage_mem_nhds
        (ch.open_source.mem_nhds hp)))
      ((hg₂.1.contMDiffAt (isOpen_Ioo.mem_nhds hbb₂)).continuousAt.preimage_mem_nhds
        (ch.open_source.mem_nhds (hjoin ▸ hp)))
  obtain ⟨δ₀,hδ₀,hsub⟩:=Metric.mem_nhds_iff.mp nh
  let δ:=min δ₀ (min (b-a) (c-b))
  have hδ:0<δ:=lt_min hδ₀ (lt_min (by linarith) (by linarith))
  have hδa:δ≤b-a:=(min_le_right _ _).trans (min_le_left _ _)
  have hδc:δ≤c-b:=(min_le_right _ _).trans (min_le_right _ _)
  let J:=Ioo (b-δ) (b+δ)
  have hJ:IsOpen J:=isOpen_Ioo
  have hJsub:J⊆Ioo aL bL∩Ioo bR cR∩γ₁⁻¹'ch.source∩γ₂⁻¹'ch.source:=by
    intro t ht
    apply hsub
    rw [mem_ball,Real.dist_eq,abs_lt]
    have ht':b-δ<t∧t<b+δ:=ht
    have hd:δ≤δ₀:=min_le_left _ _
    constructor <;> linarith [ht'.1,ht'.2]
  have hG₁:IsGeodesicOn D γ₁ J:=
    ⟨hg₁.1.mono (fun _ ht=>(hJsub ht).1.1.1),
      fun ch hc t ht H=>hg₁.2 ch hc t (hJsub ht).1.1.1 H⟩
  have hG₂:IsGeodesicOn D γ₂ J:=
    ⟨hg₂.1.mono (fun _ ht=>(hJsub ht).1.1.2),
      fun ch hc t ht H=>hg₂.2 ch hc t (hJsub ht).1.1.2 H⟩
  have C₁:MapsTo γ₁ J ch.source:=fun _ ht=>(hJsub ht).1.2
  have C₂:MapsTo γ₂ J ch.source:=fun _ ht=>(hJsub ht).2
  let l:=b-δ/2
  let r:=b+δ/2
  have hal:a<l:=by dsimp [l];linarith
  have hlb:l<b:=by dsimp [l];linarith
  have hbr:b<r:=by dsimp [r];linarith
  have hrc:r<c:=by dsimp [r];linarith
  have hleft:Icc l b⊆J:=fun t ht=>⟨by dsimp [l] at ht;linarith [ht.1],by linarith [ht.2]⟩
  have hright:Icc b r⊆J:=fun t ht=>⟨by linarith [ht.1],by dsimp [r] at ht;linarith [ht.2]⟩
  have uL:∀t∈Icc l b,g.form (γ₁ t) (curveVelocity (I:=I₀) γ₁ t) (curveVelocity (I:=I₀) γ₁ t)=1:=
    fun t ht=>hu₁ t ⟨hal.le.trans ht.1,ht.2⟩
  have uR:∀t∈Icc b r,g.form (γ₂ t) (curveVelocity (I:=I₀) γ₂ t) (curveVelocity (I:=I₀) γ₂ t)=1:=
    fun t ht=>hu₂ t ⟨ht.1,ht.2.trans hrc.le⟩
  have L₁:=positive_unitSpeed_pathLength g hpos γ₁ hab.le hu₁
  have L₂:=positive_unitSpeed_pathLength g hpos γ₂ hbc.le hu₂
  have Ll:=positive_unitSpeed_pathLength g hpos γ₁ hlb.le uL
  have Lr:=positive_unitSpeed_pathLength g hpos γ₂ hbr.le uR
  have full:riemannianEDist I₀ (γ₁ a) (γ₂ c)=ENNReal.ofReal (c-a):=by
    change riemannianEDist I₀ (γ₁ a) (γ₂ c)=pathELength I₀ γ₁ a b+pathELength I₀ γ₂ b c at hmin
    rw [hmin,L₁,L₂,←ENNReal.ofReal_add (by linarith :0≤b-a) (by linarith :0≤c-b)]
    congr 1
    ring
  have ed₁(x y:ℝ)(hxy:x≤y)(hx:a≤x)(hy:y≤b):
      riemannianEDist I₀ (γ₁ x) (γ₁ y)≤ENNReal.ofReal (y-x):=by
    have sub:Icc x y⊆Ioo aL bL:=fun t ht=>⟨haL.trans_le (hx.trans ht.1),ht.2.trans_lt (hy.trans_lt hbL)⟩
    rw [←positive_unitSpeed_pathLength g hpos γ₁ hxy (fun t ht=>hu₁ t ⟨hx.trans ht.1,ht.2.trans hy⟩)]
    exact riemannianEDist_le_pathELength ((hg₁.1.mono sub).of_le (by simp)) rfl rfl hxy
  have ed₂(x y:ℝ)(hxy:x≤y)(hx:b≤x)(hy:y≤c):
      riemannianEDist I₀ (γ₂ x) (γ₂ y)≤ENNReal.ofReal (y-x):=by
    have sub:Icc x y⊆Ioo bR cR:=fun t ht=>⟨hbR.trans_le (hx.trans ht.1),ht.2.trans_lt (hy.trans_lt hcR)⟩
    rw [←positive_unitSpeed_pathLength g hpos γ₂ hxy (fun t ht=>hu₂ t ⟨hx.trans ht.1,ht.2.trans hy⟩)]
    exact riemannianEDist_le_pathELength ((hg₂.1.mono sub).of_le (by simp)) rfl rfl hxy
  let d:=riemannianEDist I₀ (γ₁ l) (γ₂ r)
  have dUpper:d≤ENNReal.ofReal (r-l):=by
    calc
      _≤riemannianEDist I₀ (γ₁ l) (γ₁ b)+riemannianEDist I₀ (γ₁ b) (γ₂ r):=riemannianEDist_triangle
      _≤ENNReal.ofReal (b-l)+ENNReal.ofReal (r-b):=by
        apply add_le_add (ed₁ l b hlb.le hal.le le_rfl)
        rw [hjoin]
        exact ed₂ b r hbr.le le_rfl hrc.le
      _=_:=by rw [←ENNReal.ofReal_add (by linarith :0≤b-l) (by linarith :0≤r-b)];congr 1;ring
  have dfin:d≠⊤:=ne_top_of_le_ne_top ENNReal.ofReal_ne_top dUpper
  have dLower:ENNReal.ofReal (r-l)≤d:=by
    have H:ENNReal.ofReal (c-a)≤ENNReal.ofReal (l-a)+d+ENNReal.ofReal (c-r):=by
      rw [←full]
      calc
        _≤riemannianEDist I₀ (γ₁ a) (γ₂ r)+riemannianEDist I₀ (γ₂ r) (γ₂ c):=riemannianEDist_triangle
        _≤(riemannianEDist I₀ (γ₁ a) (γ₁ l)+d)+riemannianEDist I₀ (γ₂ r) (γ₂ c):=
          add_le_add riemannianEDist_triangle le_rfl
        _≤_:=add_le_add (add_le_add (ed₁ a l hal.le le_rfl hlb.le) le_rfl)
          (ed₂ r c hrc.le hbr.le le_rfl)
    have Hreal:=ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,dfin⟩,ENNReal.ofReal_ne_top⟩) H
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,dfin⟩) ENNReal.ofReal_ne_top,
      ENNReal.toReal_add ENNReal.ofReal_ne_top dfin,
      ENNReal.toReal_ofReal (by linarith :0≤c-a),ENNReal.toReal_ofReal (sub_nonneg.mpr hal.le),
      ENNReal.toReal_ofReal (sub_nonneg.mpr hrc.le)] at Hreal
    rw [←ENNReal.ofReal_toReal dfin]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have dEq:d=ENNReal.ofReal (r-l):=le_antisymm dUpper dLower
  let w:=chartVelocity ch γ₂ b-chartVelocity ch γ₁ b
  let V₁:ℝ→E:=fun t=>((t-l)/(b-l))•w
  let V₂:ℝ→E:=fun t=>((r-t)/(r-b))•w
  have vL:ContDiff ℝ ∞ V₁:=((contDiff_id.sub contDiff_const).div_const _).smul contDiff_const
  have vR:ContDiff ℝ ∞ V₂:=((contDiff_const.sub contDiff_id).div_const _).smul contDiff_const
  have vla:V₁ l=0:=by simp [V₁]
  have vlb:V₁ b=w:=by simp [V₁,sub_ne_zero.mpr hlb.ne']
  have vrb:V₂ b=w:=by simp [V₂,sub_ne_zero.mpr hbr.ne']
  have vrc:V₂ r=0:=by simp [V₂]
  obtain ⟨⟨U₁,hU₁,h01,hvar₁⟩,dL⟩:=positiveChart_geodesic_segment_firstVariation
    g hpos D hmet htor ch hch hJ hlb hleft γ₁ hG₁ C₁ uL V₁ vL.contDiffOn
  obtain ⟨⟨U₂,hU₂,h02,hvar₂⟩,dR⟩:=positiveChart_geodesic_segment_firstVariation
    g hpos D hmet htor ch hch hJ hbr hright γ₂ hG₂ C₂ uR V₂ vR.contDiffOn
  let f:=fun s=>positiveChartVariationLength g ch γ₁ V₁ l b s+
    positiveChartVariationLength g ch γ₂ V₂ b r s
  have f0:f 0=r-l:=by
    obtain ⟨_,_,hn₁,he₁⟩:=hvar₁ 0 h01
    obtain ⟨_,_,hn₂,he₂⟩:=hvar₂ 0 h02
    have E₁:EqOn (positiveChartVariation ch γ₁ V₁ 0) γ₁ (Icc l b):=by
      intro t ht
      simp [positiveChartVariation,ch.left_inv (C₁ (hleft ht))]
    have E₂:EqOn (positiveChartVariation ch γ₂ V₂ 0) γ₂ (Icc b r):=by
      intro t ht
      simp [positiveChartVariation,ch.left_inv (C₂ (hright ht))]
    rw [pathELength_congr E₁,Ll] at he₁
    rw [pathELength_congr E₂,Lr] at he₂
    have H₁:=congrArg ENNReal.toReal he₁
    have H₂:=congrArg ENNReal.toReal he₂
    rw [ENNReal.toReal_ofReal (by linarith :0≤b-l),ENNReal.toReal_ofReal hn₁] at H₁
    rw [ENNReal.toReal_ofReal (by linarith :0≤r-b),ENNReal.toReal_ofReal hn₂] at H₂
    dsimp [f];linarith
  have fmin:IsLocalMin f 0:=by
    filter_upwards [hU₁.mem_nhds h01,hU₂.mem_nhds h02] with s hs₁ hs₂
    obtain ⟨_,hsmooth₁,hn₁,hlen₁⟩:=hvar₁ s hs₁
    obtain ⟨_,hsmooth₂,hn₂,hlen₂⟩:=hvar₂ s hs₂
    have end₁:positiveChartVariation ch γ₁ V₁ s l=γ₁ l:=by
      simp [positiveChartVariation,vla,ch.left_inv (C₁ (hleft ⟨le_rfl,hlb.le⟩))]
    have end₂:positiveChartVariation ch γ₂ V₂ s r=γ₂ r:=by
      simp [positiveChartVariation,vrc,ch.left_inv (C₂ (hright ⟨hbr.le,le_rfl⟩))]
    have join:positiveChartVariation ch γ₁ V₁ s b=positiveChartVariation ch γ₂ V₂ s b:=by
      simp [positiveChartVariation,vlb,vrb,hjoin]
    have LL:riemannianEDist I₀ (γ₁ l) (positiveChartVariation ch γ₁ V₁ s b)≤
        pathELength I₀ (positiveChartVariation ch γ₁ V₁ s) l b:=
      riemannianEDist_le_pathELength hsmooth₁ end₁ rfl hlb.le
    have LR:riemannianEDist I₀ (positiveChartVariation ch γ₁ V₁ s b) (γ₂ r)≤
        pathELength I₀ (positiveChartVariation ch γ₂ V₂ s) b r:=
      riemannianEDist_le_pathELength hsmooth₂ join.symm end₂ hbr.le
    have H:d≤ENNReal.ofReal (f s):=by
      dsimp [d,f]
      rw [ENNReal.ofReal_add hn₁ hn₂,←hlen₁,←hlen₂]
      exact riemannianEDist_triangle.trans (add_le_add LL LR)
    rw [dEq] at H
    rw [f0]
    have fs:0≤f s:=add_nonneg hn₁ hn₂
    exact (ENNReal.ofReal_le_ofReal_iff fs).mp H
  let B:=AtlasChart.metricInChart g ch (ch (γ₁ b))
  have dL':HasDerivAt (positiveChartVariationLength g ch γ₁ V₁ l b)
      (B w (chartVelocity ch γ₁ b)) 0:=by
    simpa [B,vla,vlb] using dL
  have dR':HasDerivAt (positiveChartVariationLength g ch γ₂ V₂ b r)
      (-B w (chartVelocity ch γ₂ b)) 0:=by
    simpa [B,vrb,vrc,hjoin] using dR
  have der:=dL'.add dR'
  have zero:deriv f 0=0:=fmin.deriv_eq_zero
  change HasDerivAt f (B w (chartVelocity ch γ₁ b)+ -B w (chartVelocity ch γ₂ b)) 0 at der
  rw [der.deriv] at zero
  have hw0:B w w=0:=by
    change B w (chartVelocity ch γ₂ b-chartVelocity ch γ₁ b)=0
    rw [map_sub]
    linarith
  have hw:w=0:=by
    by_contra hn
    exact (ne_of_gt (positiveChart_metric_pos g hpos ch hch (ch.map_source hp) hn)) hw0
  have jet:chartVelocity ch γ₁ b=chartVelocity ch γ₂ b:=(sub_eq_zero.mp hw).symm
  have tangent:(curveVelocity (I:=I₀) γ₁ b:E)=(curveVelocity (I:=I₀) γ₂ b:E):=by
    apply (AtlasChart.deriv_invertible ch hch hp).injective
    change chartVelocity ch γ₁ b=mvfderiv I₀ ch (γ₁ b) (curveVelocity (I:=I₀) γ₂ b)
    rw [hjoin]
    exact jet
  have hbJ:b∈J:=⟨by linarith,by linarith⟩
  have common:EqOn γ₁ γ₂ J:=chart_geodesic_eqOn D hreg ch hch hbJ hG₁ hG₂ C₁ C₂ hjoin jet
  let γ:ℝ→M:=fun t=>if t≤b then γ₁ t else γ₂ t
  have germ₁(t:ℝ)(ht:t≤b):γ=ᶠ[𝓝 t]γ₁:=by
    rcases ht.eq_or_lt with eq|lt
    · subst t
      filter_upwards [hJ.mem_nhds hbJ] with t ht
      by_cases h:t≤b
      · simp [γ,h]
      · simpa [γ,h] using (common ht).symm
    · filter_upwards [isOpen_Iio.mem_nhds lt] with t ht
      simp [γ,le_of_lt ht]
  have germ₂(t:ℝ)(ht:b≤t):γ=ᶠ[𝓝 t]γ₂:=by
    rcases ht.eq_or_lt with eq|lt
    · subst t
      filter_upwards [hJ.mem_nhds hbJ] with t ht
      by_cases h:t≤b
      · simpa [γ,h] using common ht
      · simp [γ,h]
    · filter_upwards [isOpen_Ioi.mem_nhds lt] with t ht
      simp [γ,not_le_of_gt ht]
  have left(t:ℝ)(ht:t∈Ioo aL cR)(h:t≤b):t∈Ioo aL bL:=⟨ht.1,h.trans_lt hbL⟩
  have right(t:ℝ)(ht:t∈Ioo aL cR)(h:b≤t):t∈Ioo bR cR:=⟨hbR.trans_le h,ht.2⟩
  refine ⟨tangent,⟨?_,?_⟩⟩
  · intro t ht
    by_cases H:t≤b
    · exact ((hg₁.1.contMDiffAt (isOpen_Ioo.mem_nhds (left t ht H))).congr_of_eventuallyEq
        (germ₁ t H)).contMDiffWithinAt
    · exact ((hg₂.1.contMDiffAt (isOpen_Ioo.mem_nhds (right t ht (le_of_not_ge H)))).congr_of_eventuallyEq
        (germ₂ t (le_of_not_ge H))).contMDiffWithinAt
  · intro d hd t ht hsrc
    by_cases H:t≤b
    · have he:=germ₁ t H
      exact geodesic_rate_eventuallyEq D d he (hg₁.2 d hd t (left t ht H) (he.self_of_nhds ▸ hsrc))
    · have he:=germ₂ t (le_of_not_ge H)
      exact geodesic_rate_eventuallyEq D d he (hg₂.2 d hd t (right t ht (le_of_not_ge H)) (he.self_of_nhds ▸ hsrc))

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalRiemannian
