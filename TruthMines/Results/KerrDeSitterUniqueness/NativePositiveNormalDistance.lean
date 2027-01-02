/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativePositiveGaussRadius
import Mathlib.Tactic

/-! # Local normal radial minimization for the genuine Riemannian distance

The actual positive form gives compact radial spheres contained in
the existing normal chart. A first exit of any competing continuous
C¹ path reaches the same radial sphere. The Gauss radius inequality
bounds the length of this initial segment from below, and the
actual radial path has exactly that length. This is the local
normal-distance part of Löh, Corollary 3.2.21 and its following
radial-distance consequence. No global completeness is assumed. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Bundle MeasureTheory Manifold
open scoped Manifold Topology ContDiff ENNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalRiemannian

section FirstExit
variable {M:Type*} [TopologicalSpace M]

private theorem first_exit_closed_neighborhood (γ:ℝ→M)
    (hγ:ContinuousOn γ (Icc (0:ℝ) 1))
    {U K:Set M}(hU:IsOpen U)(hK:IsClosed K)(hUK:U⊆K)
    (h0:γ 0∈U)(h1:γ 1∉U):
    ∃t∈Ioc (0:ℝ) 1,γ t∉U∧MapsTo γ (Icc 0 t) K:=by
  let J:=Icc (0:ℝ) 1
  let γc:J→M:=fun t=>γ t
  let C: Set J:=γc⁻¹' Uᶜ
  let _:CompactSpace J:=isCompact_iff_compactSpace.mp isCompact_Icc
  have hcont:Continuous γc:=continuousOn_iff_continuous_domRestrict.mp hγ
  have hC:IsCompact C:=(hU.isClosed_compl.preimage hcont).isCompact
  have hCne:C.Nonempty:=⟨⟨1,by simp [J]⟩,h1⟩
  obtain ⟨t,ht,hmin⟩:=hC.exists_isMinOn hCne continuous_subtype_val.continuousOn
  have ht0:0<(t:ℝ):=by
    have H:t.1∈J:=t.property
    by_contra! H0
    have he:t.1=0:=le_antisymm H0 H.1
    exact ht (by change γ t.1∈U;rw [he];exact h0)
  have hbefore(s:ℝ)(hs0:0≤s)(hst:s<t.1):γ s∈U:=by
    by_contra hs
    let sc:J:=⟨s,hs0,hst.le.trans t.property.2⟩
    have hsc:sc∈C:=hs
    have H:=hmin hsc
    change t.1≤s at H
    linarith
  have hKend:γ t.1∈K:=by
    have hnear:∀ᶠ s:ℝ in 𝓝[<] t.1,s∈Icc (0:ℝ) 1:=by
      have hpos:∀ᶠ s:ℝ in 𝓝 t.1,0<s:=Ioi_mem_nhds ht0
      filter_upwards [hpos.filter_mono nhdsWithin_le_nhds,
        (self_mem_nhdsWithin : Iio t.1∈𝓝[<] t.1)] with s hs hst
      exact ⟨hs.le,hst.le.trans t.property.2⟩
    have hfil:𝓝[<] t.1≤𝓝[Icc (0:ℝ) 1] t.1:=
      le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hnear)
    apply hK.mem_of_tendsto ((hγ t.1 t.property).mono_left hfil)
    filter_upwards [hnear,(self_mem_nhdsWithin : Iio t.1∈𝓝[<] t.1)] with s hs hst
    exact hUK (hbefore s hs.1 hst)
  refine ⟨t.1,⟨ht0,t.property.2⟩,ht,?_⟩
  intro s hs
  rcases hs.2.eq_or_lt with rfl|h
  · exact hKend
  · exact hUK (hbefore s hs.1 h)

end FirstExit

section RadiusBall
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem positiveFormRadius_continuous (B:E→L[ℝ]E→L[ℝ]ℝ):
    Continuous (positiveFormRadius B):=
  Real.continuous_sqrt.comp (B.continuous.clm_apply continuous_id)

theorem positiveFormRadius_zero (B:E→L[ℝ]E→L[ℝ]ℝ):
    positiveFormRadius B 0=0:=by simp [positiveFormRadius]

theorem positiveFormRadius_pos (B:E→L[ℝ]E→L[ℝ]ℝ)
    (hpos:∀v:E,v≠0→0<B v v){v:E}(hv:v≠0):0<positiveFormRadius B v:=
  Real.sqrt_pos.2 (hpos v hv)

/-- A compact closed genuine metric-radius ball inside an arbitrary
open model-norm ball. -/
theorem exists_positiveFormRadius_closedBall [FiniteDimensional ℝ E] (B:E→L[ℝ]E→L[ℝ]ℝ)
    (hpos:∀v:E,v≠0→0<B v v){r:ℝ}(hr:0<r):
    ∃R>0,{v:E|positiveFormRadius B v≤R}⊆ball (0:E) r∧
      ∀s≤R,IsCompact {v:E|positiveFormRadius B v≤s}:=by
  obtain ⟨c,hc,H⟩:=positive_form_coercive B hpos
  let R:=Real.sqrt c*r/2
  have hR:0<R:=by positivity
  have sub:{v:E|positiveFormRadius B v≤R}⊆ball (0:E) r:=by
    intro v hv
    have hV:0≤B v v:=by
      by_cases h:v=0
      · simp [h]
      · exact (hpos v h).le
    have h1:=Real.sq_sqrt hV
    have hv':Real.sqrt (B v v)≤R:=hv
    have h2:=pow_le_pow_left₀ (Real.sqrt_nonneg _) hv' 2
    have hR2:R^2=c*r^2/4:=by
      dsimp [R]
      rw [div_pow,mul_pow,Real.sq_sqrt hc.le]
      ring
    apply mem_ball_zero_iff.mpr
    by_contra! hV'
    have H0:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hV' 2) hc.le
    nlinarith [H v,show 0<c*r^2 by positivity]
  refine ⟨R,hR,sub,?_⟩
  intro s hs
  apply (isCompact_closedBall (0:E) r).of_isClosed_subset
    (isClosed_Iic.preimage (positiveFormRadius_continuous B))
  intro v hv
  exact ball_subset_closedBall (sub (show positiveFormRadius B v≤R from (show positiveFormRadius B v≤s from hv).trans hs))

end RadiusBall

section RadialLength
variable {E M:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)

/-- The actual radial curve has the original positive metric length
of its initial vector. -/
theorem positiveNormal_radial_pathLength
    (g:PseudoRiemannianMetric I₀ M)
    (hpos:∀p:M,∀v:TangentSpace I₀ p,v≠0→0<g.form p v v)
    (p:M)(exp:OpenPartialHomeomorph E M)
    (hexp:ContMDiffOn I₀ I₀ ∞ (exp:E→M) exp.source)
    (hGauss:∀v∈exp.source,∀w:E,g.form (exp v)
      (mfderiv I₀ I₀ (exp:E→M) v v) (mfderiv I₀ I₀ (exp:E→M) v w)=g.form p v w)
    (v:E)(hRay:∀t∈Icc (0:ℝ) 1,t•v∈exp.source):
    letI:RiemannianBundle (fun x:M=>TangentSpace I₀ x):=positiveRiemannianBundle g hpos
    ContMDiffOn 𝓘(ℝ,ℝ) I₀ 1 (fun t:ℝ=>exp (t•v)) (Icc (0:ℝ) 1)∧
      pathELength I₀ (fun t:ℝ=>exp (t•v)) 0 1=ENNReal.ofReal (positiveFormRadius (g.form p) v):=by
  let _:RiemannianBundle (fun x:M=>TangentSpace I₀ x):=positiveRiemannianBundle g hpos
  let line:=fun t:ℝ=>t•v
  have hline:ContDiff ℝ ∞ line:=contDiff_id.smul contDiff_const
  have hexp1:ContMDiffOn I₀ I₀ 1 (exp:E→M) exp.source:=hexp.of_le (by simp)
  have hline1:ContDiff ℝ 1 line:=hline.of_le (by simp)
  have hγ:ContMDiffOn 𝓘(ℝ,ℝ) I₀ 1 (fun t:ℝ=>exp (t•v)) (Icc (0:ℝ) 1):=
    hexp1.comp hline1.contMDiff.contMDiffOn hRay
  refine ⟨hγ,?_⟩
  have hV:0≤g.form p v v:=by
    by_cases hv:v=0
    · simp [hv]
    · exact (hpos p v hv).le
  rw [pathELength_eq_lintegral_mfderiv_Ioo]
  calc
    _=∫⁻t in Ioo (0:ℝ) 1,ENNReal.ofReal (positiveFormRadius (g.form p) v):=by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro t ht
      have htC:t∈Icc (0:ℝ) 1:=⟨ht.1.le,ht.2.le⟩
      have htv:=hRay t htC
      let D:=mfderiv I₀ I₀ (exp:E→M) (t•v)
      have hG:=hGauss (t•v) htv v
      have hG':t*g.form (exp (t•v)) (D v) (D v)=t*g.form p v v:=by
        simpa [D,map_smul,smul_apply,smul_eq_mul] using hG
      have hE:g.form (exp (t•v)) (D v) (D v)=g.form p v v:=mul_left_cancel₀ ht.1.ne' hG'
      have hsq:‖D v‖^2=g.form p v v:=
        (positiveRiemannian_norm_sq g hpos _ _).trans hE
      have hN:‖D v‖=positiveFormRadius (g.form p) v:=by
        unfold positiveFormRadius
        nlinarith [Real.sq_sqrt hV,Real.sqrt_nonneg (g.form p v v),norm_nonneg (D v)]
      have hD:mfderiv 𝓘(ℝ,ℝ) I₀ (fun s:ℝ=>exp (s•v)) t 1=D v:=by
        change mfderiv 𝓘(ℝ,ℝ) I₀ (exp∘line) t 1=D v
        rw [mfderiv_comp_apply t
          ((hexp.contMDiffAt (exp.open_source.mem_nhds htv)).mdifferentiableAt (by simp))
          ((hline.contDiffAt.differentiableAt (by simp)).mdifferentiableAt),
          mfderiv_eq_fderiv]
        change D (fderiv ℝ line t 1)=_
        rw [fderiv_apply_one_eq_deriv]
        have hd:HasDerivAt line v t:=by simpa [line] using (hasDerivAt_id t).smul_const v
        rw [hd.deriv]
      change ‖mfderiv 𝓘(ℝ,ℝ) I₀ (fun s:ℝ=>exp (s•v)) t 1‖ₑ=ENNReal.ofReal (positiveFormRadius (g.form p) v)
      rw [←ofReal_norm,hD,hN]
    _=_:=by simp [Real.volume_Ioo]

end RadialLength

section NormalDistance
variable {E M:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)

/-- Actual local radial distance and minimizing geodesic existence
on the genuine normal chart of a positive smooth metric. -/
theorem positiveNormal_distance_minimizing
    (g:PseudoRiemannianMetric I₀ M)
    (hpos:∀p:M,∀v:TangentSpace I₀ p,v≠0→0<g.form p v v)
    (p:M):
    letI:RiemannianBundle (fun x:M=>TangentSpace I₀ x):=positiveRiemannianBundle g hpos
    ∃ (D:CovariantDerivative I₀ E (TangentSpace I₀ : M→Type _))
      (exp:OpenPartialHomeomorph E M)(R:ℝ),
      g.Compatible D∧D.torsion=0∧0<R∧exp 0=p∧
      {v:E|positiveFormRadius (g.form p) v≤R}⊆exp.source∧
      (∀v:E,positiveFormRadius (g.form p) v≤R→
        riemannianEDist I₀ p (exp v)=ENNReal.ofReal (positiveFormRadius (g.form p) v)∧
        ∃γ:ℝ→M,IsGeodesicOn D γ (Ioo (-2:ℝ) 2)∧γ 0=p∧γ 1=exp v∧
          pathELength I₀ γ 0 1=ENNReal.ofReal (positiveFormRadius (g.form p) v))∧
      (∀s:ℝ,0<s→s<R→
        {y:M|riemannianEDist I₀ p y<ENNReal.ofReal s}=exp '' {v:E|positiveFormRadius (g.form p) v<s}∧
        {y:M|riemannianEDist I₀ p y≤ENNReal.ofReal s}=exp '' {v:E|positiveFormRadius (g.form p) v≤s}∧
        IsCompact {y:M|riemannianEDist I₀ p y≤ENNReal.ofReal s}):=by
  let _:RiemannianBundle (fun x:M=>TangentSpace I₀ x):=positiveRiemannianBundle g hpos
  obtain ⟨D,exp,r,hmet,htor,_,hr,hsrc,he0,hexp,hinv,_,hgeo,hGauss0,_,_⟩:=intrinsic_gauss_lemma g p
  let B:E→L[ℝ]E→L[ℝ]ℝ:=g.form p
  let rad:=positiveFormRadius B
  obtain ⟨R,hR,hRsub,hRcomp⟩:=exists_positiveFormRadius_closedBall B (hpos p) hr
  have hsub:{v:E|rad v≤R}⊆exp.source:=by rw [hsrc];exact hRsub
  have h0:0∈exp.source:=by rw [hsrc];exact mem_ball_self hr
  have hGauss(v:E)(hv:v∈exp.source)(w:E):
      g.form (exp v) (mfderiv I₀ I₀ (exp:E→M) v v) (mfderiv I₀ I₀ (exp:E→M) v w)=g.form p v w:=by
    simpa using hGauss0 v hv 1 w
  have hOutside(s:ℝ)(hs:0<s)(hsR:s≤R)(y:M)(hy:y∉exp '' {w:E|rad w<s}):
      ENNReal.ofReal s≤riemannianEDist I₀ p y:=by
    let U:=exp '' {w:E|rad w<s}
    let K:=exp '' {w:E|rad w≤s}
    have hSmall:{w:E|rad w<s}⊆exp.source:=fun w hw=>hsub ((show rad w<s from hw).le.trans hsR)
    have hLarge:{w:E|rad w≤s}⊆exp.source:=fun w hw=>hsub ((show rad w≤s from hw).trans hsR)
    have hU:IsOpen U:=exp.isOpen_image_of_subset_source (isOpen_Iio.preimage (positiveFormRadius_continuous B)) hSmall
    have hK:IsClosed K:=(hRcomp s hsR).image_of_continuousOn (exp.continuousOn.mono hLarge) |>.isClosed
    have hUK:U⊆K:=image_mono fun w hw=>(show rad w<s from hw).le
    have hpU:p∈U:=⟨0,by change positiveFormRadius B 0<s;rw [positiveFormRadius_zero];exact hs,he0⟩
    by_contra! H
    obtain ⟨η,hη0,hη1,hηc,hηL⟩:=exists_lt_of_riemannianEDist_lt H
    obtain ⟨t,ht,hηt,hηK⟩:=first_exit_closed_neighborhood η hηc.continuousOn hU hK hUK
      (hη0.symm▸hpU) (hη1.symm▸hy)
    have hηT:MapsTo η (Icc 0 t) exp.target:=by
      intro x hx
      obtain ⟨w,hw,he⟩:=hηK hx
      rw [←he]
      exact exp.map_source (hLarge hw)
    have hEq:rad (exp.symm (η t))=s:=by
      obtain ⟨w,hw,he⟩:=hηK (right_mem_Icc.mpr ht.1.le)
      rw [←he,exp.left_inv (hLarge hw)]
      apply le_antisymm hw
      by_contra! Hlt
      exact hηt ⟨w,Hlt,he⟩
    have hLow:=positiveNormal_pathLength_lower g hpos p exp h0 he0 hexp hinv hGauss
      ht.1.le η (hηc.mono (Icc_subset_Icc le_rfl ht.2)) hη0 hηT
    change ENNReal.ofReal (rad (exp.symm (η t)))≤pathELength I₀ η 0 t at hLow
    rw [hEq] at hLow
    exact (not_lt_of_ge (hLow.trans (pathELength_mono le_rfl ht.2))) hηL
  have hDistV(v:E)(hv:rad v≤R):
      riemannianEDist I₀ p (exp v)=ENNReal.ofReal (rad v)∧
      ∃γ:ℝ→M,IsGeodesicOn D γ (Ioo (-2:ℝ) 2)∧γ 0=p∧γ 1=exp v∧
        pathELength I₀ γ 0 1=ENNReal.ofReal (rad v):=by
    have hvsrc:=hsub hv
    obtain ⟨γ,hγ,hγ0,_,hγ1,hγray⟩:=hgeo v hvsrc
    have hRay(t:ℝ)(ht:t∈Icc (0:ℝ) 1):t•v∈exp.source:=by
      rw [hsrc]
      have hvN:‖v‖<r:=mem_ball_zero_iff.mp (hRsub hv)
      rw [mem_ball_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hvN
    obtain ⟨hγc,hγL⟩:=positiveNormal_radial_pathLength g hpos p exp hexp hGauss v hRay
    have hγL':pathELength I₀ γ 0 1=ENNReal.ofReal (rad v):=
      (pathELength_congr (fun t ht=>hγray t ⟨by linarith [ht.1],ht.2⟩)).trans hγL
    have hUpper:riemannianEDist I₀ p (exp v)≤ENNReal.ofReal (rad v):=by
      change riemannianEDist I₀ p (exp v)≤ENNReal.ofReal (positiveFormRadius (g.form p) v)
      rw [←hγL]
      exact riemannianEDist_le_pathELength hγc (by simpa using he0) (by simp) zero_le_one
    refine ⟨le_antisymm hUpper ?_,γ,hγ,hγ0,hγ1,hγL'⟩
    by_cases hV:v=0
    · rw [hV]
      change ENNReal.ofReal (positiveFormRadius B 0)≤riemannianEDist I₀ p (exp 0)
      simp [positiveFormRadius_zero]
    · have hs:0<rad v:=positiveFormRadius_pos B (hpos p) hV
      apply hOutside (rad v) hs hv (exp v)
      rintro ⟨w,hw,he⟩
      have H:=exp.injOn (hsub ((show rad w<rad v from hw).le.trans hv)) hvsrc he
      subst w
      exact (lt_irrefl (rad v)) hw
  refine ⟨D,exp,R,hmet,htor,hR,he0,hsub,hDistV,?_⟩
  intro s hs hsR
  have hOpen(s:ℝ)(hs:0<s)(hsR:s≤R):
      {y:M|riemannianEDist I₀ p y<ENNReal.ofReal s}=exp '' {v:E|rad v<s}:=by
    ext y
    constructor
    · intro hy
      by_contra H
      exact (not_lt_of_ge (hOutside s hs hsR y H)) hy
    · rintro ⟨v,hv,rfl⟩
      have hvR:rad v≤R:=(show rad v<s from hv).le.trans hsR
      change riemannianEDist I₀ p (exp v)<ENNReal.ofReal s
      rw [(hDistV v hvR).1]
      exact (ENNReal.ofReal_lt_ofReal_iff hs).2 (show rad v<s from hv)
  have hClosed:{y:M|riemannianEDist I₀ p y≤ENNReal.ofReal s}=exp '' {v:E|rad v≤s}:=by
    ext y
    constructor
    · intro hy
      have hyR:riemannianEDist I₀ p y<ENNReal.ofReal R:=
        (show riemannianEDist I₀ p y≤ENNReal.ofReal s from hy).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hR).2 hsR)
      have J:y∈exp '' {v:E|rad v<R}:=by rw [←hOpen R hR le_rfl];exact hyR
      obtain ⟨v,hv,rfl⟩:=J
      refine ⟨v,?_,rfl⟩
      change riemannianEDist I₀ p (exp v)≤ENNReal.ofReal s at hy
      rw [(hDistV v (show rad v<R from hv).le).1] at hy
      exact (ENNReal.ofReal_le_ofReal_iff hs.le).mp hy
    · rintro ⟨v,hv,rfl⟩
      change riemannianEDist I₀ p (exp v)≤ENNReal.ofReal s
      have hvR:rad v≤R:=(show rad v≤s from hv).trans hsR.le
      rw [(hDistV v hvR).1]
      exact ENNReal.ofReal_le_ofReal hv
  refine ⟨hOpen s hs hsR.le,hClosed,?_⟩
  rw [hClosed]
  exact (hRcomp s hsR.le).image_of_continuousOn (exp.continuousOn.mono
    (fun x hx=>hsub ((show rad x≤s from hx).trans hsR.le)))

end NormalDistance

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalRiemannian
