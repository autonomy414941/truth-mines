/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerConditionalDensityDecay
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerPhysicalWeightedTail
public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisPhysicalExpThree
public import TruthMines.Results.KerrDeSitterUniqueness.NativePolarNormalizationUpper
import all TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisPhysicalExpThree
import Mathlib.Tactic

/-! # Conditional cubic conformal mass in the full physical axis collar

The four actual positive-density short-window hypotheses yield the
four conditional physical corner tails. A fresh uniform ordinary
polar normalization is obtained at a smaller collar width. Its
clipped central rectangle and the two actual quarter tails cover
each full physical unit window, except for the two null corner
singletons. No additional normalization bound is assumed.

The independent positive-density long-window exclusion is still an
explicit input for every corner. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Filter
open scoped Topology ContDiff ENNReal
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private def physicalCornerPoint (S:Space)(left north:Bool):E₂:=
  microscopicEuclidean (S.μ*logCornerSide left,logCornerSide north)

/-- A genuine near-corner rectangle is inside the corresponding
physical quarter tail, possibly including the actual corner itself. -/
private theorem near_axis_corner_cover (S:Space)(left north:Bool){r0 t R δ r:ℝ}
    (hR:0<R)(hRtail:R≤r0*Real.exp (-t))(hδR:δ≤R/4)(hrδ:r≤δ)
    {z:E₂}(hX:logCornerSignedPhysicalX S left z∈Icc 0 (r/4))
    (hY:logCornerSignedPhysicalY north z∈Icc 0 δ):
    z∈logCornerPhysicalQuarterRegion S left north r0 t ∪ {physicalCornerPoint S left north}:=by
  let X:=logCornerSignedPhysicalX S left z
  let Y:=logCornerSignedPhysicalY north z
  have hXle:X≤R/4:=by linarith [hX.2,hX.1,hrδ,hδR]
  have hYle:Y≤R/4:=hY.2.trans hδR
  have hXs:=pow_le_pow_left₀ hX.1 hXle 2
  have hYs:=pow_le_pow_left₀ hY.1 hYle 2
  have hsum:X^2+Y^2≤R^2:=by nlinarith only [hXs,hYs,sq_nonneg R]
  by_cases hp:0<X^2+Y^2
  · exact Or.inl ⟨hX.1,hY.1,hp,hsum.trans (pow_le_pow_left₀ hR.le hRtail 2)⟩
  · apply Or.inr
    have hX0:X=0:=by
      by_contra hn
      exact hp (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hn) (sq_nonneg Y))
    have hY0:Y=0:=by
      by_contra hn
      exact hp (add_pos_of_nonneg_of_pos (sq_nonneg X) (sq_pos_of_ne_zero hn))
    apply mem_singleton_iff.mpr
    ext i
    fin_cases i
    · change z 0=S.μ*logCornerSide left
      cases left <;> simp [X,logCornerSignedPhysicalX,logCornerSign,logCornerSide] at hX0 ⊢ <;> linarith
    · change z 1=logCornerSide north
      cases north <;> simp [Y,logCornerSignedPhysicalY,logCornerSign,logCornerSide] at hY0 ⊢ <;> linarith

/-- The genuine full physical unit window in either axis collar has
uniform cubic conformal mass under the explicit four-corner
positive-density short-window hypotheses. -/
theorem nativeOpenAxis_full_physical_clipped_unit_expThree_bound_of_short_windows
    {Λ J A r0 δ B d Mmax:ℝ}(hΛ:0<Λ)(hJ:J≠0)(hr:0<r0)(hry:r0≤Real.pi/2)
    (hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)
    (hshort:∀left north:Bool,∀e>0,∀T₀≥2,∃L≥0,∀(S:Space)(T:GlobalTwist S),
      S.Λ=Λ → T.J=J → S.horizonAreaLeft≤A → S.horizonAreaRight≤A →
      r0≤S.μ*Real.pi/2 →
      (∀north p,p∈relativeAxisCollar north δ → |nativeAxisNormalizedTwist S T north p|≤B) →
      nativePolarNormalization S T r0 δ B d≤Mmax →
      ∃s∈Icc T₀ (T₀+L),nativeCornerDensityMoment S T left north r0 s<e):
    ∃δ'>0,δ'≤δ ∧ ∃C≥0,∀(S:Space)(T:GlobalTwist S),
      S.Λ=Λ → T.J=J → S.horizonAreaLeft≤A → S.horizonAreaRight≤A →
      r0≤S.μ*Real.pi/2 →
      (∀north p,p∈relativeAxisCollar north δ → |nativeAxisNormalizedTwist S T north p|≤B) →
      nativePolarNormalization S T r0 δ B d≤Mmax →
      ∀(north:Bool)(x0:ℝ),
      let F:=fun z:E₂=>Real.exp (3*S.a (physicalTargetPoint S z))
      let P:=nativeOpenAxisPhysicalPackedRect north δ' (max x0 0) (min (x0+1) (S.μ*Real.pi))
      IntegrableOn F P volume ∧ (∫z in P,F z)≤C:=by
  have H0(left north:Bool):=nativeCornerDensityMoment_uniform_decay_of_short_windows
    hΛ hJ hr hry hrδ hδ hδπ hB hd hMmax left north (hshort left north)
  choose TD _hTD CD hCD HD using H0
  have H1(left north:Bool):=nativeCorner_physical_weighted_tail_bound
    (C_D:=CD left north) (Tstar:=TD left north)
    hΛ hr hry hrδ hδ hδπ hB hd hMmax (hCD left north) left north
  choose TQ _hTQ CQ hCQ HQ using H1
  let Tmax:=max (max (TQ false false) (TQ false true)) (max (TQ true false) (TQ true true))
  have hTmax(l n:Bool):TQ l n≤Tmax:=by
    cases l <;> cases n
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  let Rtail:=r0*Real.exp (-Tmax)
  have hRtail:0<Rtail:=mul_pos hr (Real.exp_pos _)
  have hRtail_le(l n:Bool):Rtail≤r0*Real.exp (-TQ l n):=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (hTmax l n))) hr.le
  let δ':=min (δ/2) (min (Rtail/4) (Real.pi/4))
  have hδ':0<δ':=lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hδ'δ:δ'≤δ:=(min_le_left _ _).trans (by linarith)
  have hδ'R:δ'≤Rtail/4:=(min_le_right _ _).trans (min_le_left _ _)
  have hδ'π:δ'<Real.pi/2:=(min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith [Real.pi_pos]))
  obtain ⟨r1,hr1,B1,hB1,M1,hM1,hr1δ,hr1π,Hnew⟩:=
    fixedSpin_polarNormalization_uniform (A:=A) hΛ hJ hδ' hδ'π
  have hr1δ':r1≤δ':=by linarith
  have hr1π':r1≤Real.pi/2:=by linarith [Real.pi_pos]
  obtain ⟨Cmid,hCmid,Hmid⟩:=nativeOpenAxis_physical_clipped_unit_expThree_bound
    (A:=A) (δ0:=δ') hΛ hJ hr1 hr1π' hr1δ' hδ' (by linarith [Real.pi_pos,hδ'π])
    hB1 (by linarith) hδ' le_rfl hδ'π.le
  let C:=Cmid+CQ false false+CQ false true+CQ true false+CQ true true
  have hC:0≤C:=by unfold C;linarith [hCQ false false,hCQ false true,hCQ true false,hCQ true true]
  refine ⟨δ',hδ',hδ'δ,C,hC,?_⟩
  intro S T hS hJ' hAl hAr hrx hb hM north x0 F P
  obtain ⟨hrx',hb',_,hM'⟩:=Hnew S T hS hJ' hAl hAr
  let Pmid:=nativeOpenAxisPhysicalPackedRect north δ' (max x0 (r1/4)) (min (x0+1) (S.μ*Real.pi-r1/4))
  let Q:=fun l:Bool=>logCornerPhysicalQuarterRegion S l north r0 (TQ l north)
  let Z:=fun l:Bool=>physicalCornerPoint S l north
  have mid:IntegrableOn F Pmid volume ∧ (∫z in Pmid,F z)≤Cmid:=
    Hmid S T hS hJ' hAl hAr hrx' hb' hM' north x0
  have tail(l:Bool):IntegrableOn F (Q l) volume ∧ (∫z in Q l,F z)≤CQ l north:=
    HQ l north S T hS hrx hb hM
      (fun t ht=>(HD l north S T t ht hS hJ' hAl hAr hrx hb hM).2)
  have hPc:IsCompact P:=axisPackedRect_compact _ _ _ _
  have hFI:IntegrableOn F P volume:=
    (Real.continuous_exp.comp (continuous_const.mul
      (S.a_smooth.continuous.comp (physicalTargetPoint_smooth S).continuous))).continuousOn.integrableOn_compact hPc
  have hF0(z:E₂):0≤F z:=Real.exp_nonneg _
  have hcover:P⊆(Pmid∪(Q true ∪ {Z true}))∪(Q false ∪ {Z false}):=by
    intro z hz
    have hx:z 0∈Icc (max x0 0) (min (x0+1) (S.μ*Real.pi)):=hz.1
    have hy:z 1∈Icc (relativeAxisCollarLower north δ') (relativeAxisCollarUpper north δ'):=hz.2
    have hY:logCornerSignedPhysicalY north z∈Icc 0 δ':=by
      have E:logCornerSignedPhysicalY north z=axisInwardDistance north z:=by
        cases north <;> simp [logCornerSignedPhysicalY,axisInwardDistance,logCornerSign,logCornerSide]
      rw [E]
      exact axisPackedRect_distance north hz
    have hx0:0≤z 0:=(le_max_right _ _).trans hx.1
    have hxπ:z 0≤S.μ*Real.pi:=hx.2.trans (min_le_right _ _)
    by_cases hl:z 0<r1/4
    · apply Or.inl
      apply Or.inr
      have hX:logCornerSignedPhysicalX S true z∈Icc 0 (r1/4):=by
        simpa [logCornerSignedPhysicalX,logCornerSide,logCornerSign] using And.intro hx0 hl.le
      exact near_axis_corner_cover S true north hRtail (hRtail_le true north) hδ'R hr1δ' hX hY
    · by_cases hrgt:S.μ*Real.pi-r1/4<z 0
      · apply Or.inr
        have hX:logCornerSignedPhysicalX S false z∈Icc 0 (r1/4):=by
          change -(1:ℝ)*(z 0-S.μ*Real.pi)∈Icc 0 (r1/4)
          exact ⟨by linarith,by linarith⟩
        exact near_axis_corner_cover S false north hRtail (hRtail_le false north) hδ'R hr1δ' hX hY
      · apply Or.inl
        apply Or.inl
        change z 0∈Icc (max x0 (r1/4)) (min (x0+1) (S.μ*Real.pi-r1/4)) ∧ _
        exact ⟨⟨max_le ((le_max_left _ _).trans hx.1) (le_of_not_gt hl),
          le_min (hx.2.trans (min_le_left _ _)) (le_of_not_gt hrgt)⟩,hy⟩
  have hlinMid:(∫⁻z in Pmid,ENNReal.ofReal (F z))≤ENNReal.ofReal Cmid:=by
    rw [←ofReal_integral_eq_lintegral_ofReal mid.1 (Eventually.of_forall hF0)]
    exact ENNReal.ofReal_le_ofReal mid.2
  have hlinQ(l:Bool):(∫⁻z in Q l,ENNReal.ofReal (F z))≤ENNReal.ofReal (CQ l north):=by
    rw [←ofReal_integral_eq_lintegral_ofReal (tail l).1 (Eventually.of_forall hF0)]
    exact ENNReal.ofReal_le_ofReal (tail l).2
  have hlinZ(l:Bool):(∫⁻z in {Z l},ENNReal.ofReal (F z))=0:=by
    rw [Measure.restrict_eq_zero.mpr (measure_singleton (Z l)),lintegral_zero_measure]
  have hlinU(l:Bool):(∫⁻z in Q l∪{Z l},ENNReal.ofReal (F z))≤ENNReal.ofReal (CQ l north):=by
    apply (lintegral_union_le _ _ _).trans
    rw [hlinZ l,add_zero]
    exact hlinQ l
  have hCbound:Cmid+CQ true north+CQ false north≤C:=by
    cases north <;> unfold C <;> linarith [hCQ false false,hCQ false true,hCQ true false,hCQ true true]
  have hlin:(∫⁻z in P,ENNReal.ofReal (F z))≤ENNReal.ofReal C:=by
    calc
      _≤∫⁻z in (Pmid∪(Q true∪{Z true}))∪(Q false∪{Z false}),ENNReal.ofReal (F z):=
        lintegral_mono' (Measure.restrict_mono_set volume hcover) le_rfl
      _≤(∫⁻z in Pmid∪(Q true∪{Z true}),ENNReal.ofReal (F z))+
          (∫⁻z in Q false∪{Z false},ENNReal.ofReal (F z)):=lintegral_union_le _ _ _
      _≤((∫⁻z in Pmid,ENNReal.ofReal (F z))+(∫⁻z in Q true∪{Z true},ENNReal.ofReal (F z)))+
          (∫⁻z in Q false∪{Z false},ENNReal.ofReal (F z)):=
        add_le_add (lintegral_union_le _ _ _) le_rfl
      _≤ENNReal.ofReal Cmid+ENNReal.ofReal (CQ true north)+ENNReal.ofReal (CQ false north):=
        add_le_add (add_le_add hlinMid (hlinU true)) (hlinU false)
      _=ENNReal.ofReal (Cmid+CQ true north+CQ false north):=by
        rw [ENNReal.ofReal_add (add_nonneg hCmid (hCQ true north)) (hCQ false north),ENNReal.ofReal_add hCmid (hCQ true north)]
      _≤ENNReal.ofReal C:=ENNReal.ofReal_le_ofReal hCbound
  rw [←ofReal_integral_eq_lintegral_ofReal hFI (Eventually.of_forall hF0)] at hlin
  exact ⟨hFI,(ENNReal.ofReal_le_ofReal_iff hC).mp hlin⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
