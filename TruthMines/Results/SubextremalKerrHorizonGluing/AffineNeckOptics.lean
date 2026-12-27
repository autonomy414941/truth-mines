module

public import TruthMines.Results.SubextremalKerrHorizonGluing.AffineTailData
public import TruthMines.Results.SubextremalKerrHorizonGluing.KerrPulseTail

/-!
# Exact optical agreement at the moving affine neck

The affine lapse is constant and the free angular metric is Kerr
before the pulse. At the future end of the sacrificial tail, the
nearly stationary optical family is precisely its pullback under
V=lam exp(κ(t−20)), including both optical data.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff TruthMines.SubextremalKerrHorizonGluing.Correction

namespace TruthMines.SubextremalKerrHorizonGluing.Correction

open Superposition Collar Pulse Optics Optics.Polarization TruthMines.BlackHoleUniqueness

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable (b : ℝ) (hb : |b|<1) (s : ℕ) (R : X→L[ℝ] Potentials (s+8))

lemma clippedAffineTime_quiet {κ V : ℝ} (hκ : 0<κ) (hV : V≤affineClipBase κ) :
    clippedAffineTime κ V=5/8 := by
  unfold clippedAffineTime affineTime
  rw [safeAffineV_eq_base hκ hV,affineClipBase,Real.log_exp]
  field_simp [hκ.ne']
  <;> ring

lemma affineLapse_quiet (c : Bool) (x : Correction.State X s) {z : Vec4}
    (hz : z 1≤affineClipBase (unitKerrKappa b)) :
    affineLapse b hb s c x z=1/Real.sqrt (unitKerrKappa b) := by
  rw [affineLapse,clippedAffineTime_quiet (unitKerrKappa_pos hb) hz,
    (Waveform.first _).off _ (by norm_num)]
  simp

lemma affineAngular_quiet (c : Bool) (x : Correction.State X s) (i : Fin 3) {z : Vec4}
    (hz : z 1≤affineClipBase (unitKerrKappa b)) :
    affineAngular b hb s c R x i z=referenceComponent b i (angle z) := by
  unfold affineAngular
  rw [pulseAngular_off b hb s c R x i (by simp [clippedAffineTime_quiet (unitKerrKappa_pos hb) hz]; norm_num)]
  simp [angle]

def neckV (κ lam t : ℝ) := lam*Real.exp (κ*(t-20))

lemma neckV_smooth (κ lam : ℝ) : ContDiff ℝ ∞ (neckV κ lam) :=
  contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))

lemma neckV_deriv (κ lam t : ℝ) :
    HasDerivAt (neckV κ lam) (κ*neckV κ lam t) t := by
  have he := ((hasDerivAt_id' t).sub_const 20).const_mul κ
  exact (he.exp.const_mul lam).congr_deriv (by simp [neckV]; ring)

lemma neckV_bound {κ lam : ℝ} (hκ : 0<κ)
    (hlam : |lam|<min 1 (affineClipBase κ)/(2*Real.exp κ)) {t : ℝ} (ht : t<21) :
    -1<neckV κ lam t ∧ neckV κ lam t<affineClipBase κ := by
  have hExp : Real.exp (κ*(t-20))≤Real.exp κ :=
    Real.exp_le_exp.mpr (by nlinarith only [mul_pos hκ (sub_pos.mpr ht)])
  have h := (lt_div_iff₀ (mul_pos (by norm_num) (Real.exp_pos κ))).mp hlam
  have hm := (mul_le_mul_of_nonneg_left hExp (abs_nonneg lam))
  have habs : |neckV κ lam t| ≤ |lam| * Real.exp κ := by
    unfold neckV
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    exact hm
  have h1 := (min_le_left (1:ℝ) (affineClipBase κ))
  have h2 := (min_le_right (1:ℝ) (affineClipBase κ))
  have h3 := abs_le.mp habs
  have hnon := mul_nonneg (abs_nonneg lam) (Real.exp_pos κ).le
  exact ⟨by nlinarith only [h,h1,h3.1,hnon],by nlinarith only [h,h2,h3.2,hnon]⟩

lemma neckV_angle (κ lam : ℝ) (z : Vec4) : angle (generatorChange (neckV κ lam) z)=angle z := by simp [angle]

lemma affine_quiet_coeff (c : Bool) (x : Correction.State X s) {z : Vec4}
    (hz : z 1<affineClipBase (unitKerrKappa b)) :
    speedCoefficient (affineLapse b hb s c x) z=0 ∧
      shearCoefficient (affineAngular b hb s c R x 0) (affineAngular b hb s c R x 1)
        (affineAngular b hb s c R x 2) z=0 := by
  have H : ∀ᶠ w in 𝓝 z,w 1<affineClipBase (unitKerrKappa b) :=
    (isOpen_lt (coordCLM4 1).continuous continuous_const).mem_nhds hz
  have hΩ : affineLapse b hb s c x=ᶠ[𝓝 z] fun _=>1/Real.sqrt (unitKerrKappa b) :=
    H.mono fun _ hw=>affineLapse_quiet b hb s c x hw.le
  have hA (i : Fin 3) : affineAngular b hb s c R x i=ᶠ[𝓝 z] liftPt2_4 (referenceComponent b i) :=
    H.mono fun _ hw=>affineAngular_quiet b hb s R c x i hw.le
  have hD (i : Fin 3) : pderiv4 1 (affineAngular b hb s c R x i) z=0 := by
    rw [pderiv4_eq_of_eventuallyEq (hA i),pderiv4_one_liftPt2_4]
  constructor
  · rw [speedCoefficient,pderiv4_eq_of_eventuallyEq hΩ,pderiv4_const]
    simp
  · simp [shearCoefficient,sphereMetricVShearSq4,hD]

def neckRadius (c : Bool) (x : Correction.State X s) (lam : ℝ) (z : Vec4) : Fin 2→ℝ :=
  let κ:=unitKerrKappa b
  let w:=generatorChange (neckV κ lam) z
  ![affineRadius b hb s c R x w 0,κ*neckV κ lam (z 1)*affineRadius b hb s c R x w 1]

theorem neckRadius_matches {a : Correction.State X s→ℝ} (ha : ContDiff ℝ ∞ a) (h₀ : a 0=0)
    {pack : WindowPack ℝ (s+1) 2} {ε : ℝ}
    (hTail : FixedTail pack b (unitKerrKappa b) ε (affineTailR b hb s R a) (affineTailP b hb s R a))
    (hcent : ∀ i,(pack.W i).center=18 ∨ (pack.W i).center=19)
    (c : Bool) :
    ∀ᶠ x in 𝓝 0,∀ z∈cylH4 (39/2) 21,
      fixedTail pack b (unitKerrKappa b) c (affineTailR b hb s R a c) (affineTailP b hb s R a c) ε x z=
        neckRadius b hb s R c x (a x) z := by
  let κ:=unitKerrKappa b
  have hκ : 0<κ := unitKerrKappa_pos hb
  have hnear : ∀ᶠ x in 𝓝 0,|a x|<min 1 (affineClipBase κ)/(2*Real.exp κ) := by
    have hpos : 0<min 1 (affineClipBase κ)/(2*Real.exp κ) :=
      div_pos (lt_min zero_lt_one (Real.exp_pos _)) (mul_pos (by norm_num) (Real.exp_pos _))
    have ht : Tendsto a (𝓝 0) (𝓝 0) := h₀ ▸ ha.continuous.continuousAt
    have he : ∀ᶠ y : ℝ in 𝓝 0,y∈Metric.ball 0 (min 1 (affineClipBase κ)/(2*Real.exp κ)) :=
      Metric.ball_mem_nhds _ hpos
    exact ht.eventually (he.mono fun y hy=>by simpa [Metric.mem_ball,Real.dist_eq] using hy)
  filter_upwards [hTail.solution,affineRadius_solution (X:=X) b hb s c R,hnear] with x hT hA hx
  let W:=cylH4 (39/2) 21
  let Φ:=generatorChange (neckV κ (a x))
  let Y:=affineRadius b hb s c R x
  let Z:=neckRadius b hb s R c x (a x)
  let U:=fixedTail pack b κ c (affineTailR b hb s R a c) (affineTailP b hb s R a c) ε x
  let L:=sacAngular pack b c ε
  let Ω:=sacLapse κ
  let M:=radiusMatrix Ω (L 0) (L 1) (L 2)
  have hsub : W⊆cylH4 17 21 := by intro w hw; exact ⟨⟨by linarith [hw.1.1],hw.1.2⟩,hw.2⟩
  have hmap : MapsTo Φ W (cylH4 (affinePatch b c).lo (affinePatch b c).hi) := by
    intro w hw
    have hbd := neckV_bound hκ hx hw.1.2
    have hh : affineClipBase κ<(affinePatch b c).hi := by
      unfold affineClipBase affinePatch affinePulsePatch
      exact Real.exp_lt_exp.mpr (by linarith)
    exact ⟨⟨hbd.1,hbd.2.trans hh⟩,by simpa [Φ,angle] using hw.2⟩
  have hΦcd : ContDiffOn ℝ 1 Φ W :=
    contDiffOn_generatorChange (((neckV_smooth κ (a x)).of_le (by simp)).contDiffOn)
  have hYcd : ContDiffOn ℝ 1 Y (cylH4 (affinePatch b c).lo (affinePatch b c).hi) :=
    hA.regular.of_le (by norm_cast; omega)
  have hZcd : ContDiffOn ℝ 1 Z W := by
    have hY' (i : Fin 2) := (contDiffOn_pi.mp hYcd i).comp hΦcd hmap
    have hF : ContDiffOn ℝ 1 (fun z:Vec4=>κ*neckV κ (a x) (z 1)) W :=
      (contDiff_const.mul (((neckV_smooth κ (a x)).of_le (by simp)).comp
        (coordCLM4 1).contDiff)).contDiffOn
    apply contDiffOn_pi.mpr
    intro i; fin_cases i
    · exact hY' 0
    · exact hF.mul (hY' 1)
  have hr := hTail.regular c (k:=1) (by omega)
  have hp := hTail.shapePositive c
  have hM : ContinuousOn M W :=
    ((radiusMatrix_reg (r:=0) hr.1 (hr.2 0) (hr.2 1) (hr.2 2)
      (fun _ _=>Real.exp_pos _) hp.2).continuousOn).mono hsub
  have hLquiet (i : Fin 3) (w : Vec4) (hw : w∈W) : L i w=referenceComponent b i (angle w) := by
    apply sacAngular_quiet pack b c ε i
    intro j
    rcases hcent j with h|h <;> rw [h] <;> exact lt_of_lt_of_le (by linarith [hw.1.1]) (le_abs_self _)
  have hMquiet (w : Vec4) (hw : w∈W) :
      speedCoefficient Ω w=κ ∧ shearCoefficient (L 0) (L 1) (L 2) w=0 := by
    have hE : PD 1 w Ω (κ/2*Ω w) :=
      (((PD.time w).sub (PD.const 20)).scale (κ/2)).exp.value (by unfold Ω sacLapse; ring)
    have hD (i : Fin 3) : pderiv4 1 (L i) w=0 := by
      have hn : ∀ᶠ u in 𝓝 w,u∈W := (isOpen_cylH4 _ _).mem_nhds hw
      have he : L i=ᶠ[𝓝 w] liftPt2_4 (referenceComponent b i) :=
        hn.mono fun u hu=>hLquiet i u hu
      rw [pderiv4_eq_of_eventuallyEq he,pderiv4_one_liftPt2_4]
    constructor
    · rw [speedCoefficient,hE.eq]
      have hp : Ω w≠0 := (Real.exp_pos _).ne'
      field_simp [hp]
    · simp [shearCoefficient,sphereMetricVShearSq4,hD]
  have hZproj (z : Vec4) (_ : z∈W) : Z (projH4 z)=Z z := by
    ext i; fin_cases i <;> simp [Z,neckRadius,generatorChange_proj,hA.projected]
  intro z hz
  apply unique_linear_v_ode_on_ray_open (v₀:=20) (W:=W) (A:=M) (F:=fun _=>0)
    (isOpen_cylH4 _ _) hM (((hT c).regular.of_le (by norm_cast; omega)).mono hsub)
    hZcd (fun w _=>(hT c).projected w) hZproj ?_ ?_ ?_ hz
    (fun t ht=>rayToZ4_mem_cylH4 (by norm_num) ht hz)
  · intro w hw hw0 ht
    have h' := (hT c).terminal w (hsub hw) ht
    have he : Φ w=mkVec4 0 (a x) (w 2) (w 3) := by
      ext i; fin_cases i <;> simp [Φ,neckV,ht,hw0]
    change U w=Z w
    change U w=sacTerminal (affineTailR b hb s R a c) (affineTailP b hb s R a c) x
      (mkVec4 0 20 (w 2) (w 3)) at h'
    rw [h']
    change _=![Y (Φ w) 0,κ*neckV κ (a x) (w 1)*Y (Φ w) 1]
    rw [he,ht]
    simp [sacTerminal,affineTailR,affineTailP,onCut,Y,angle,neckV,κ]
  · intro w hw hw0 i
    fin_cases i
    · change pderiv4 1 (fun w=>U w 0) w=M w (U w) 0+0
      rw [radiusMatrix_fst,add_zero,(hT c).first _ (hsub hw)]
    · change pderiv4 1 (fun w=>U w 1) w=M w (U w) 1+0
      rw [radiusMatrix_snd,add_zero,(hT c).second _ (hsub hw) hw0]
  · intro w hw hw0 i
    have hw' := hmap hw
    have hw0' : Φ w 0=0 := hw0
    have hfd := neckV_deriv κ (a x) (w 1)
    have hdf := differentiableAt_generatorChange hfd.differentiableAt
    have hdy (j : Fin 2) : DifferentiableAt ℝ (fun u=>Y u j) (Φ w) :=
      ((contDiffOn_pi.mp hYcd j).contDiffAt ((isOpen_cylH4 _ _).mem_nhds hw')).differentiableAt one_ne_zero
    have h₁ := generatorChange_pderiv_one hfd.differentiableAt (hdy 0)
    have h₂ := generatorChange_pderiv_one hfd.differentiableAt (hdy 1)
    rw [hfd.deriv,hA.first _ hw'] at h₁
    rw [hfd.deriv,hA.second _ hw' hw0'] at h₂
    have hq := affine_quiet_coeff b hb s R c x (z:=Φ w) (neckV_bound hκ hx hw.1.2).2
    rw [hq.1,hq.2] at h₂
    obtain ⟨hS,hE⟩ := hMquiet w hw
    fin_cases i
    · change pderiv4 1 (fun u=>Y (Φ u) 0) w=M w (Z w) 0+0
      rw [radiusMatrix_fst,add_zero]
      exact h₁
    · have hF : PD 1 w (fun u=>κ*neckV κ (a x) (u 1)) (κ*(κ*neckV κ (a x) (w 1))) := by
        exact (((PD.time w).comp hfd).scale κ).value (by ring)
      have hY' : DifferentiableAt ℝ (fun u=>Y (Φ u) 1) w := (hdy 1).comp w hdf
      change pderiv4 1 (fun u=>κ*neckV κ (a x) (u 1)*Y (Φ u) 1) w=M w (Z w) 1+0
      have h₂' : pderiv4 1 (fun u=>Y (Φ u) 1) w=_ := h₂
      rw [pderiv4_mul hF.diff hY',hF.eq,h₂',radiusMatrix_snd,add_zero,hS,hE]
      simp [Z,neckRadius,Φ,κ] <;> ring

end TruthMines.SubextremalKerrHorizonGluing.Correction
