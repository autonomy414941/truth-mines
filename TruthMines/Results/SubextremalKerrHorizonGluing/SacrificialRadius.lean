module

public import TruthMines.Results.SubextremalKerrHorizonGluing.SacrificialAngular
public import TruthMines.Results.SubextremalKerrHorizonGluing.GeneralBackwardOptics
public import TruthMines.Results.SubextremalKerrHorizonGluing.ParametricAlgebraicLapse
public import TruthMines.Results.SubextremalKerrHorizonGluing.StrictTailExpansion

/-!
# Shear and radius on the expanding tail
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization

open Superposition Collar Rotation Correction Pulse TruthMines.BlackHoleUniqueness

variable {s : ℕ} (pack : WindowPack ℝ s 2) (b : ℝ)

/-! ## Tensorial covariance and determinant derivative on the sacrificial tail -/

lemma sacRaw_stereo (c : Bool) (ε : ℝ) {z : Vec4} (hp : normSq2 (angle z)≠0) :
    pullAngular (angle z) (sacRaw pack b (!c) ε (stereoTransition4 z))=sacRaw pack b c ε z := by
  unfold sacRaw
  rw [pullAngular_sub,pullAngular_add,angle_stereo,reference_stereo b hp,
    ← pack.shape_stereo c ε hp,roundMetric_pull hp]

lemma sacAngular_stereo (c : Bool) (ε : ℝ) {z : Vec4} (hp : normSq2 (angle z)≠0)
    (hd : angularDet (sacRaw pack b (!c) ε (stereoTransition4 z))≠0) :
    pullAngular (angle z) (fun i=>sacAngular pack b (!c) ε i (stereoTransition4 z))=
      fun i=>sacAngular pack b c ε i z := by
  let G:=fun i=>referenceComponent b i (angle (stereoTransition4 z))
  have hG : pullAngular (angle z) G=fun i=>referenceComponent b i (angle z) := by
    unfold G
    rw [angle_stereo,reference_stereo b hp]
  have hgd : angularDet G=referenceDet b (stereoTransition4 z) := unitKerrHor_det_eq b _
  have hgt : angularDet (pullAngular (angle z) G)=referenceDet b z := by
    rw [hG]
    exact unitKerrHor_det_eq b _
  have H := normAngular_pull (angle z) (sacRaw pack b (!c) ε (stereoTransition4 z)) G hp hd
  rw [hgd,hgt,sacRaw_stereo pack b c ε hp] at H
  exact H

lemma sacAngular_turn (h : ∀ i,(pack.W i).EvenAmplitudes) (c : Bool) (ε : ℝ) (i : Fin 3) (z : Vec4) :
    sacAngular pack b c ε i (halfTurnPolar4 z)=sacAngular pack b c ε i z := by
  have hR : sacRaw pack b c ε (halfTurnPolar4 z)=sacRaw pack b c ε z := by
    simp only [sacRaw,pack.shape_turn h,angle_turn,reference_turn]
    have he : halfTurn2 (angle z)= -(angle z) := rfl
    rw [he]
    simp [roundMetric,roundAreaWeight2,normSq2]
  unfold sacAngular
  rw [hR]
  simp [referenceDet,angle_turn,unitKerrHorDet,Disk.norm_turn]

theorem sacAngular_det (h : ∀ i,(pack.W i).A 0=0 ∧ (pack.W i).B 0=0) (c : Bool) :
    ∀ᶠ ε : ℝ in 𝓝 0,∀ z∈cylH4 (sacPatch c).lo (sacPatch c).hi,
      sacAngular pack b c ε 0 z*sacAngular pack b c ε 2 z-
        (sacAngular pack b c ε 1 z)^2=referenceDet b z := by
  filter_upwards [near_iff.mp (sacRaw_lower pack b h c).pos] with ε hε z hz
  have hd := hε (projH4 z) (Patch.project (P:=sacPatch c) hz)
  rw [sacRaw_proj] at hd
  exact normalizeAngular_det (unitKerrHorDet_pos b _) hd

theorem sacAngular_det_deriv {Ω : Collar.Field ℝ}
    (h : ∀ i,(pack.W i).A 0=0 ∧ (pack.W i).B 0=0) (c : Bool)
    (hΩ : Rep (sacPatch c) s Ω) (hp : Lower (sacPatch c) Ω) :
    ∀ᶠ ε : ℝ in 𝓝 0,∀ z∈cylH4 (sacPatch c).lo (sacPatch c).hi,
      sacAngular pack b c ε 2 z*pderiv4 1 (sacAngular pack b c ε 0) z+
      sacAngular pack b c ε 0 z*pderiv4 1 (sacAngular pack b c ε 2) z-
      2*sacAngular pack b c ε 1 z*pderiv4 1 (sacAngular pack b c ε 1) z=0 := by
  have hh := (sacAngular_seed pack b h c hΩ hp).projected
  filter_upwards [sacAngular_det pack b h c,hh.xx.smooth (k:=1) (by omega),
    hh.xy.smooth (k:=1) (by omega),hh.yy.smooth (k:=1) (by omega)] with x he h₁ h₂ h₃
  intro z hz
  let l:=sacAngular pack b c x 0
  let m:=sacAngular pack b c x 1
  let n:=sacAngular pack b c x 2
  have ho := (isOpen_cylH4 _ _).mem_nhds hz
  have hl := (show ContDiffOn ℝ 1 l _ from by simpa [sacAngular_proj,l] using h₁).contDiffAt ho
  have hm := (show ContDiffOn ℝ 1 m _ from by simpa [sacAngular_proj,m] using h₂).contDiffAt ho
  have hn := (show ContDiffOn ℝ 1 n _ from by simpa [sacAngular_proj,n] using h₃).contDiffAt ho
  have dl := hl.differentiableAt one_ne_zero
  have dm := hm.differentiableAt one_ne_zero
  have dn := hn.differentiableAt one_ne_zero
  have he' : (fun w=>l w*n w-m w*m w)=ᶠ[𝓝 z] liftPt2_4 (unitKerrHorDet b) := by
    filter_upwards [ho] with w hw
    simpa [pow_two,l,m,n,referenceDet,liftPt2_4,angle] using he w hw
  have hd := pderiv4_eq_of_eventuallyEq he' 1
  rw [pderiv4_one_liftPt2_4,pderiv4_sub (dl.fun_mul dn) (dm.fun_mul dm),
    pderiv4_mul dl dn,pderiv4_mul dm dm] at hd
  change n z*pderiv4 1 l z+l z*pderiv4 1 n z-2*m z*pderiv4 1 m z=0
  linear_combination hd

/-!
## Positive shear along every generator of the small Kerr tail

The two chart-local pulses have a nonzero tangential variation at
their centers, even though their value there is the reference metric.
-/

theorem sacAngular_shearAtCenter (c : Bool) (ε : ℝ) (i : Fin 2) {z : Vec4}
    (hz : normSq2 (angle z)<4) (ht : z 1=(pack.W i).center)
    (hρ : (pack.W i).rho c ε z=0) (hV : (pack.W i).rhoV c ε z≠0)
    (hf : c=(pack.W i).source ∨ 1/16<normSq2 (angle z)) :
    0<shearCoefficient (sacAngular pack b c ε 0) (sacAngular pack b c ε 1)
      (sacAngular pack b c ε 2) z := by
  let W:=pack.W i
  let l:=fun w=>sacRaw pack b c ε w 0
  let m:=fun w=>sacRaw pack b c ε w 1
  let n:=fun w=>sacRaw pack b c ε w 2
  change W.rho c ε z=0 at hρ
  change W.rhoV c ε z≠0 at hV
  let α:=roundAreaWeight2 (angle z)*W.rhoV c ε z
  let X:=frameX W.source c W.pol (angle z)
  let Y:=frameY W.source c W.pol (angle z)
  have htime : Continuous (fun w:Vec4=>|w 1-W.center|) :=
    (((coordCLM4 1).continuous).sub continuous_const).abs
  have hclose : |z 1-W.center|<(1/4:ℝ) := by simp [W,ht]
  have hov : pack.shape c ε=ᶠ[𝓝 z] W.shape c ε := by
    filter_upwards [(isOpen_lt htime continuous_const).mem_nhds hclose] with w hw
    exact pack.shape_window c ε i (le_of_lt hw)
  have hval : sacRaw pack b c ε z=fun j=>referenceComponent b j (angle z) := by
    rw [sacRaw,hov.eq_of_nhds,SphereWindow.shape,hρ,windowShape_zero]
    abel
  obtain ⟨h₀,h₁,h₂⟩ := W.shape_PD c ε z hz
  have h₀' : PD 1 z (fun w=>W.shape c ε w 0) (α*X) := h₀.value (by simp [α,X,hρ])
  have h₁' : PD 1 z (fun w=>W.shape c ε w 1) (α*Y) := h₁.value (by simp [α,Y,hρ])
  have h₂' : PD 1 z (fun w=>W.shape c ε w 2) (-(α*X)) := h₂.value (by simp [α,X,hρ])
  have hQ := angular_PD contDiff_roundAreaWeight2 z
  have hR (j : Fin 3) := angular_PD (referenceComponent_smooth b j) z
  have hPD₀ : PD 1 z l (α*X) := by
    have h := (((hR 0).add h₀').sub hQ).value (by ring : 0+α*X-0=α*X)
    apply h.congr
    filter_upwards [hov] with w hw
    simp [l,sacRaw,hw,roundMetric]
  have hPD₁ : PD 1 z m (α*Y) := by
    have h := (hR 1).add h₁' |>.value (by ring : 0+α*Y=α*Y)
    apply h.congr
    filter_upwards [hov] with w hw
    simp [m,sacRaw,hw,roundMetric]
  have hPD₂ : PD 1 z n (-(α*X)) := by
    have h := (((hR 2).add h₂').sub hQ).value (by ring : 0+ -(α*X)-0=-(α*X))
    apply h.congr
    filter_upwards [hov] with w hw
    simp [n,sacRaw,hw,roundMetric]
  have hα : α≠0 := mul_ne_zero (roundAreaWeight2_pos _).ne' hV
  have hu : X^2+Y^2=1 := frame_unit _ _ _ hf
  have hnz : α*X≠0 ∨ α*Y≠0 ∨ -(α*X)≠0 := by
    by_contra! hh
    have hx : X=0 := (mul_eq_zero.mp hh.1).resolve_left hα
    have hy : Y=0 := (mul_eq_zero.mp hh.2.1).resolve_left hα
    simp [hx,hy] at hu
  have hdet : l z*n z-(m z)^2=referenceDet b z := by
    change angularDet (sacRaw pack b c ε z)=_
    rw [hval]
    exact unitKerrHor_det_eq b (angle z)
  have hpD : 0<referenceDet b z := unitKerrHorDet_pos b (angle z)
  have hdp : 0<l z*n z-(m z)^2 := hdet.symm ▸ hpD
  have hlp : 0<l z := by
    change 0<sacRaw pack b c ε z 0
    rw [hval]
    exact unitKerrHorG22_pos b (angle z)
  have hnp : 0<n z := by
    have hln : 0<l z*n z := by linarith [sq_nonneg (m z)]
    exact pos_of_mul_pos_right hln hlp.le
  have hd : PD 1 z (referenceDet b) 0 := by
    have hh : ContDiff ℝ smoothOrder (unitKerrHorDet b) := by
      obtain ⟨h₁,h₂,h₃⟩ := contDiff_unitKerrHorG b
      rw [show unitKerrHorDet b=fun p=>unitKerrHorG22 b p*unitKerrHorG33 b p-(unitKerrHorG23 b p)^2
        from funext fun p=>(unitKerrHor_det_eq b p).symm]
      exact (h₁.mul h₃).sub (h₂.pow 2)
    exact angular_PD hh z
  have hnon := normalizingDerivative_nonzero hPD₀ hPD₁ hPD₂ hd hdp hdet.symm
    (add_pos hlp hnp) (by ring) hnz
  let A:=sacAngular pack b c ε
  have hnorm (j : Fin 3) : A j z=referenceComponent b j (angle z) := by
    unfold A sacAngular
    rw [hval]
    have h' := unitKerrHor_det_eq b (angle z)
    change unitKerrHorG22 b (angle z)*unitKerrHorG33 b (angle z)-(unitKerrHorG23 b (angle z))^2=
      referenceDet b z at h'
    rw [← h']
    change normalizeAngular (unitKerrHorG22 b (angle z)*unitKerrHorG33 b (angle z)-
      (unitKerrHorG23 b (angle z))^2) (unitKerrHorG22 b (angle z))
      (unitKerrHorG23 b (angle z)) (unitKerrHorG33 b (angle z)) j=_
    rw [normalizeAngular_self (h'.symm ▸ hpD)]
    fin_cases j <;> rfl
  have hA₀ : 0<A 0 z := (hnorm 0).symm ▸ unitKerrHorG22_pos b (angle z)
  have hAD : 0<A 0 z*A 2 z-(A 1 z)^2 := by
    rw [hnorm,hnorm,hnorm]
    exact (unitKerrHor_det_eq b (angle z)).symm ▸ hpD
  have hraw : DifferentiableAt ℝ (fun w=>l w*n w-(m w)^2) z :=
    (hPD₀.diff.fun_mul hPD₂.diff).sub (hPD₁.diff.pow 2)
  have hrawp : ∀ᶠ w in 𝓝 z,0<l w*n w-(m w)^2 :=
    hraw.continuousAt.eventually (lt_mem_nhds hdp)
  have hDp : ∀ᶠ w in 𝓝 z,0<referenceDet b w :=
    Eventually.of_forall fun _=>unitKerrHorDet_pos b _
  have hfactor : DifferentiableAt ℝ
      (fun w=>conformalFactor (referenceDet b w) (l w) (m w) (n w)) z := by
    have hdiv : DifferentiableAt ℝ (fun w=>referenceDet b w/(l w*n w-(m w)^2)) z := diffAt_div4 hd.diff hraw hdp.ne'
    exact hdiv.sqrt (div_pos hpD hdp).ne'
  have hAd (j : Fin 3) : DifferentiableAt ℝ (A j) z := by
    fin_cases j
    · exact hfactor.fun_mul hPD₀.diff
    · exact hfactor.fun_mul hPD₁.diff
    · exact hfactor.fun_mul hPD₂.diff
  have hE : (fun w=>A 0 w*A 2 w-A 1 w*A 1 w)=ᶠ[𝓝 z] referenceDet b := by
    filter_upwards [hrawp,hDp] with w hw hw'
    simpa [A,sacAngular,pow_two] using normalizeAngular_det hw' hw
  have hdt := pderiv4_eq_of_eventuallyEq hE 1
  rw [hd.eq,pderiv4_sub ((hAd 0).fun_mul (hAd 2)) ((hAd 1).fun_mul (hAd 1)),
    pderiv4_mul (hAd 0) (hAd 2),pderiv4_mul (hAd 1) (hAd 1)] at hdt
  have htr : A 2 z*pderiv4 1 (A 0) z+A 0 z*pderiv4 1 (A 2) z-
      2*A 1 z*pderiv4 1 (A 1) z=0 := by linear_combination hdt
  exact mul_pos (by norm_num) (tracefree_shear_pos hA₀ hAD htr hnon)

/-! ## The positive radius and strictly expanding entrance of the Kerr tail -/

def sacLapse (κ : ℝ) (z : Vec4) := Real.exp (κ/2*(z 1-20))

lemma sacLapse_rep (κ : ℝ) (c : Bool) :
    Rep (sacPatch c) s (fun (_:ℝ) z=>sacLapse κ z) :=
  Rep.scalar (a:=fun q:ℝ×ℝ=>Real.exp (κ/2*(q.2-20))) (Real.contDiff_exp.comp (by fun_prop))

lemma sacLapse_lower {κ : ℝ} (hκ : 0≤κ) (c : Bool) :
    Lower (sacPatch c) (fun (_:ℝ) z=>sacLapse κ z) := by
  refine ⟨Real.exp (-2*κ),Real.exp_pos _,?_⟩
  filter_upwards [near_face (P:=sacPatch c) (X:=ℝ)] with q hq
  apply Real.exp_le_exp.mpr
  have ht : 17<q.2 1 := hq.1.1.1
  nlinarith only [hκ,mul_nonneg hκ (sub_nonneg.mpr ht.le)]

lemma sacLapse_proj (κ : ℝ) (z : Vec4) : sacLapse κ (projH4 z)=sacLapse κ z := by
  simp [sacLapse]

theorem sacCoeff (h : ∀ i,(pack.W i).A 0=0 ∧ (pack.W i).B 0=0)
    {κ : ℝ} (hκ : 0≤κ) (c : Bool) :
    Coeff (sacPatch c) s (fun (_:ℝ)=>sacLapse κ)
      (fun ε=>sacAngular pack b c ε 0) (fun ε=>sacAngular pack b c ε 1)
      (fun ε=>sacAngular pack b c ε 2) := by
  simpa only [sacLapse_proj,sacAngular_proj] using
    (sacAngular_seed pack b h c (sacLapse_rep (s:=s) κ c) (sacLapse_lower hκ c)).projected

lemma sacRegular (h : ∀ i,(pack.W i).A 0=0 ∧ (pack.W i).B 0=0)
    {κ : ℝ} (hκ : 0≤κ) (c : Bool) {k : ℕ} (hk : k≤s+2) :
    ∀ᶠ ε : ℝ in 𝓝 0,
      ContDiffOn ℝ (k:WithTop ℕ∞) (sacLapse κ) (cylH4 (sacPatch c).lo (sacPatch c).hi) ∧
      ∀ i,ContDiffOn ℝ (k:WithTop ℕ∞) (sacAngular pack b c ε i) (cylH4 (sacPatch c).lo (sacPatch c).hi) := by
  have hc := sacCoeff pack b h hκ c
  filter_upwards [hc.lapse.smoothFixed hk (fun _=>sacLapse_proj κ),
    hc.xx.smoothFixed hk (fun ε=>sacAngular_proj pack b c ε 0),
    hc.xy.smoothFixed hk (fun ε=>sacAngular_proj pack b c ε 1),
    hc.yy.smoothFixed hk (fun ε=>sacAngular_proj pack b c ε 2)] with ε hΩ h₀ h₁ h₂
  exact ⟨hΩ,fun i=>by fin_cases i <;> assumption⟩

lemma sacPositive (h : ∀ i,(pack.W i).A 0=0 ∧ (pack.W i).B 0=0)
    {κ : ℝ} (hκ : 0≤κ) (c : Bool) :
    ∀ᶠ ε : ℝ in 𝓝 0,
      (∀ z∈cylH4 (sacPatch c).lo (sacPatch c).hi,0<sacAngular pack b c ε 0 z) ∧
      ∀ z∈cylH4 (sacPatch c).lo (sacPatch c).hi,
        0<sacAngular pack b c ε 0 z*sacAngular pack b c ε 2 z-(sacAngular pack b c ε 1 z)^2 := by
  have hc := sacCoeff pack b h hκ c
  filter_upwards [near_iff.mp hc.elliptic.pos,near_iff.mp hc.det.pos] with ε h₀ hd
  exact ⟨fun z hz=>by simpa [sacAngular_proj] using h₀ _ (Patch.project (P:=sacPatch c) hz),
    fun z hz=>by simpa [area,sacAngular_proj] using hd _ (Patch.project (P:=sacPatch c) hz)⟩

def sacRadius (κ : ℝ) (c : Bool) (ε : ℝ) : Vec4→Fin 2→ℝ :=
  backwardRadius (sacPatch c) 20 (sacLapse κ) (sacAngular pack b c ε 0)
    (sacAngular pack b c ε 1) (sacAngular pack b c ε 2) (fun _=>1)

theorem sacRadius_rep (h : ∀ i,(pack.W i).A 0=0 ∧ (pack.W i).B 0=0) {κ : ℝ} (hκ : 0≤κ) (c : Bool) :
    VRep (sacPatch c) s (sacRadius pack b κ c) :=
  backwardRadius_rep (sacCoeff pack b h hκ c) (Rep.const 1) (by norm_num [sacPatch])

theorem sacRadius_solution (h : ∀ i,(pack.W i).A 0=0 ∧ (pack.W i).B 0=0)
    {κ : ℝ} (hκ : 0≤κ) (c : Bool) :
    ∀ᶠ ε : ℝ in 𝓝 0,RadiusSolution (sacPatch c).lo (sacPatch c).hi 20 (s+1)
      (sacLapse κ) (sacAngular pack b c ε 0) (sacAngular pack b c ε 1)
      (sacAngular pack b c ε 2) (fun _=>1) (sacRadius pack b κ c ε) := by
  filter_upwards [sacRegular pack b h hκ c (k:=s+2) le_rfl,sacPositive pack b h hκ c] with ε hr hp
  exact backwardRadius_spec (P:=sacPatch c) (r:=s+1) (by omega) (by norm_num [sacPatch])
    hr.1 (hr.2 0) (hr.2 1) (hr.2 2) contDiffOn_const (fun _ _=>Real.exp_pos _) hp.2

lemma sacRadius_base (h : ∀ i,(pack.W i).A 0=0 ∧ (pack.W i).B 0=0)
    {κ : ℝ} (hκ : 0≤κ) (c : Bool) {z : Vec4}
    (hz : z∈cylH4 (sacPatch c).lo (sacPatch c).hi) :
    sacRadius pack b κ c 0 z=![1,0] := by
  have hr := (sacRegular pack b h hκ c (k:=1) (by omega)).self_of_nhds
  have hp := (sacPositive pack b h hκ c).self_of_nhds
  have hY := (sacRadius_solution pack b h hκ c).self_of_nhds
  apply hY.stationary (by omega) (by norm_num [sacPatch]) Subset.rfl
    (radiusMatrix_reg (r:=0) hr.1 (hr.2 0) (hr.2 1) (hr.2 2)
      (fun _ _=>Real.exp_pos _) hp.2).continuousOn ?_ 1 (fun _ _ _ _=>rfl) hz
  intro w hw _
  have hd (j : Fin 3) : pderiv4 1 (sacAngular pack b c 0 j) w=0 := by
    rw [show sacAngular pack b c 0 j=liftPt2_4 (referenceComponent b j) from
      funext (sacAngular_base pack b h c j),pderiv4_one_liftPt2_4]
  simp [shearCoefficient,sphereMetricVShearSq4,hd]

theorem sacRadius_lower (h : ∀ i,(pack.W i).A 0=0 ∧ (pack.W i).B 0=0)
    {κ : ℝ} (hκ : 0≤κ) (c : Bool) :
    Lower (sacPatch c) (fun ε z=>sacRadius pack b κ c ε z 0) := by
  apply (sacRadius_rep pack b h hκ c 0).lower_of_base
    (by norm_num [sacPatch]) (d:=1/2) (by norm_num)
  intro z hz
  rw [sacRadius_base pack b h hκ c hz.1]
  norm_num

lemma longitudinal_hasDerivAt {f : Vec4→ℝ} {p : Pt2} {t : ℝ}
    (h : DifferentiableAt ℝ f (mkVec4 0 t p.1 p.2)) :
    HasDerivAt (fun v=>f (mkVec4 0 v p.1 p.2)) (pderiv4 1 f (mkVec4 0 t p.1 p.2)) t := by
  let γ (r : ℝ) := mkVec4 0 r p.1 p.2
  have hγ : HasDerivAt γ (basisVec4 1) t := by
    have he : γ=(fun r:ℝ=>mkVec4 0 0 p.1 p.2+r•basisVec4 1) := by
      funext r
      ext j; fin_cases j <;> simp [γ,basisVec4_apply]
    rw [he]
    exact hasDerivAt_shift_basisVec4 _ 1 t
  exact h.hasFDerivAt.comp_hasDerivAt t hγ

theorem sacRadius_strict_speed {κ : ℝ} (hκ : 0≤κ) (c : Bool) {ε : ℝ}
    (hY : RadiusSolution 17 21 20 (s+1) (sacLapse κ) (sacAngular pack b c ε 0)
      (sacAngular pack b c ε 1) (sacAngular pack b c ε 2) (fun _=>1) (sacRadius pack b κ c ε))
    (hReg : ∀ i,ContDiffOn ℝ 1 (sacAngular pack b c ε i) (cylH4 17 21))
    (hpos : ∀ z∈cylH4 17 21,0<sacRadius pack b κ c ε z 0)
    (hl : ∀ z∈cylH4 17 21,0<sacAngular pack b c ε 0 z)
    (hd : ∀ z∈cylH4 17 21,0<sacAngular pack b c ε 0 z*sacAngular pack b c ε 2 z-
      (sacAngular pack b c ε 1 z)^2)
    (ht : ∀ z∈cylH4 17 21,sacAngular pack b c ε 2 z*pderiv4 1 (sacAngular pack b c ε 0) z+
      sacAngular pack b c ε 0 z*pderiv4 1 (sacAngular pack b c ε 2) z-
      2*sacAngular pack b c ε 1 z*pderiv4 1 (sacAngular pack b c ε 1) z=0)
    (p : Pt2) (hp : normSq2 p<4)
    (hshear : ∃ t∈Icc (35/2:ℝ) 20,0<shearCoefficient (sacAngular pack b c ε 0)
      (sacAngular pack b c ε 1) (sacAngular pack b c ε 2) (mkVec4 0 t p.1 p.2)) :
    0<sacRadius pack b κ c ε (mkVec4 0 (35/2) p.1 p.2) 1 := by
  let γ (t : ℝ) := mkVec4 0 t p.1 p.2
  let Y:=sacRadius pack b κ c ε
  let Ω:=sacLapse κ
  let E:=shearCoefficient (sacAngular pack b c ε 0) (sacAngular pack b c ε 1)
    (sacAngular pack b c ε 2)
  have hmap : MapsTo γ (Icc (35/2:ℝ) 20) (cylH4 17 21) := by
    intro t ht
    exact ⟨⟨by simp [γ]; linarith [ht.1],by simp [γ]; linarith [ht.2]⟩,by simpa [γ,normSq2] using hp⟩
  have hγ : ContDiff ℝ 1 γ := by
    have he : γ=(fun r:ℝ=>mkVec4 0 0 p.1 p.2+r•basisVec4 1) := by
      funext r; ext j; fin_cases j <;> simp [γ,basisVec4_apply]
    rw [he]; exact contDiff_const.add (contDiff_id.smul contDiff_const)
  have hΩ : ContDiff ℝ 1 Ω := Real.contDiff_exp.comp (contDiff_const.mul ((coordCLM4 1).contDiff.sub contDiff_const))
  have hY₁ : ContDiffOn ℝ 1 Y (cylH4 17 21) := hY.regular.of_le (by exact_mod_cast (show 1≤s+1 by omega))
  have hE : ContinuousOn E (cylH4 17 21) :=
    (shearCoefficient_reg (r:=0) (hReg 0) (hReg 1) (hReg 2) hd).continuousOn
  have hφc : ContinuousOn (fun t=>Y (γ t) 0) (Icc (35/2:ℝ) 20) :=
    (((contDiffOn_pi.mp hY₁) 0).continuousOn.comp hγ.continuous.continuousOn hmap)
  have hpc : ContinuousOn (fun t=>Ω (γ t)) (Icc (35/2:ℝ) 20) := hΩ.continuous.comp hγ.continuous |>.continuousOn
  have hep : ∀ t∈Icc (35/2:ℝ) 20,0≤E (γ t) := by
    intro t ht'
    exact mul_nonneg (by norm_num) (tracefree_shear_nonneg (hl _ (hmap ht')) (hd _ (hmap ht')) (ht _ (hmap ht')))
  have hΩd (t : ℝ) (_ : t∈Icc (35/2:ℝ) 20) :
      HasDerivAt (fun t=>Ω (γ t)) (pderiv4 1 Ω (γ t)) t :=
    longitudinal_hasDerivAt (hΩ.differentiable one_ne_zero _)
  have hpd (t : ℝ) (ht' : t∈Icc (35/2:ℝ) 20) :
      HasDerivAt (fun t=>Y (γ t) 1)
        (2*pderiv4 1 Ω (γ t)/Ω (γ t)*Y (γ t) 1-E (γ t)*Y (γ t) 0) t := by
    have hdiff := ((contDiffOn_pi.mp hY₁ 1).contDiffAt
      ((isOpen_cylH4 _ _).mem_nhds (hmap ht'))).differentiableAt one_ne_zero
    have hder := longitudinal_hasDerivAt (p:=p) (t:=t) hdiff
    change HasDerivAt (fun t=>Y (γ t) 1) (pderiv4 1 (fun w=>Y w 1) (γ t)) t at hder
    rw [hY.second _ (hmap ht') (by simp [γ])] at hder
    exact hder
  have hterminal : Y (γ 20) 1=0 := by
    change sacRadius pack b κ c ε (γ 20) 1=0
    rw [hY.terminal (γ 20) (hmap (by norm_num)) (by simp [γ])]
    simp [initialRadius]
  have hh := nonaffine_tail_speed (a:=35/2) (b:=20) (by norm_num)
    hφc hpc (hE.comp hγ.continuous.continuousOn hmap)
    (fun _ ht=>hpos _ (hmap ht)) (fun _ _=>Real.exp_pos _) hep hΩd hpd hterminal
  exact hh.2.2 _ (by norm_num) (by norm_num) hshear

end TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization
