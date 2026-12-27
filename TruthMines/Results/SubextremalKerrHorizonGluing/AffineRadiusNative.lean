module

public import TruthMines.Results.SubextremalKerrHorizonGluing.AffinePulseNative

/-!
# Equality of the affine and native backward optical solutions

The outgoing coordinate change preserves the two Raychaudhuri
equations with the correct generator-speed weight. The two solutions
have the same exact terminal value and zero terminal derivative.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Matrix
open scoped ContDiff TruthMines.SubextremalKerrHorizonGluing.Correction

namespace TruthMines.SubextremalKerrHorizonGluing.Correction

open Superposition TruthMines.BlackHoleUniqueness Collar Pulse Optics

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable (b : ℝ) (hb : |b|<1) (s : ℕ) (c : Bool)
variable (R : X→L[ℝ] Potentials (s+8))

include hb in
lemma killingTime_map {z : Vec4} (hz : z∈strip) :
    generatorChange (killingTime (unitKerrKappa b)) z∈cylH4 (affinePatch b c).lo (affinePatch b c).hi := by
  have hκ := unitKerrKappa_pos hb
  refine ⟨⟨?_,?_⟩,by simpa using hz.2⟩
  · exact lt_trans (by norm_num [affinePatch,affinePulsePatch]) (Real.exp_pos _)
  · change killingTime (unitKerrKappa b) (z 1)<killingTime (unitKerrKappa b) (3/2)
    exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (sub_lt_sub_right hz.1.2 1) hκ)

lemma native_speed_weight (x : Correction.State X s) {z : Vec4}
    (hΩ : DifferentiableAt ℝ (affineLapse b hb s c x)
      (generatorChange (killingTime (unitKerrKappa b)) z))
    (hpos : 0<affineLapse b hb s c x (generatorChange (killingTime (unitKerrKappa b)) z)) :
    let κ:=unitKerrKappa b
    let f:=killingTime κ
    speedCoefficient (pulseLapse b hb s c x) z=
      κ+κ*f (z 1)*speedCoefficient (affineLapse b hb s c x) (generatorChange f z) := by
  let κ:=unitKerrKappa b
  let f:=killingTime κ
  let L:=affineLapse b hb s c x
  let A (w : Vec4) := Real.sqrt κ*Real.exp (κ/2*(w 1-1))
  have hκ : 0<κ := unitKerrKappa_pos hb
  have hAx (w : Vec4) : A w=Real.sqrt (κ*f (w 1)) := by
    rw [Real.sqrt_mul hκ.le]
    congr 1
    have he : f (w 1)=(Real.exp (κ/2*(w 1-1)))^2 := by
      rw [pow_two,← Real.exp_add]; unfold f killingTime; congr 1; ring
    rw [he,Real.sqrt_sq (Real.exp_pos _).le]
  have he : pulseLapse b hb s c x=(fun w=>A w*L (generatorChange f w)) := by
    funext w
    rw [hAx]
    exact (affineLapse_native b hb s c x w).symm
  have hA : PD 1 z A (κ/2*A z) := by
    have h := ((PD.time z).sub (PD.const 1)).scale (κ/2)
    exact (h.exp.scale (Real.sqrt κ)).value (by unfold A; ring)
  have hf := hasDerivAt_killingTime κ (z 1)
  have hL : DifferentiableAt ℝ (fun w=>L (generatorChange f w)) z :=
    hΩ.comp z (differentiableAt_generatorChange hf.differentiableAt)
  have hD := generatorChange_pderiv_one hf.differentiableAt hΩ
  rw [speedCoefficient,he,pderiv4_mul hA.diff hL,hA.eq,hD,hf.deriv]
  unfold speedCoefficient
  have hAp : 0<A z := mul_pos (Real.sqrt_pos.mpr hκ) (Real.exp_pos _)
  change 2*(κ/2*A z*L (generatorChange f z)+A z*(κ*f (z 1)*pderiv4 1 L (generatorChange f z)))/
      (A z*L (generatorChange f z))=_
  change _ = κ+κ*f (z 1)*(2*pderiv4 1 L (generatorChange f z)/L (generatorChange f z))
  have hLp : L (generatorChange f z)≠0 := hpos.ne'
  field_simp [hAp.ne',hLp] <;> ring

lemma native_shear_weight (x : Correction.State X s) {z : Vec4}
    (h : ∀ i,DifferentiableAt ℝ (affineAngular b hb s c R x i)
      (generatorChange (killingTime (unitKerrKappa b)) z)) :
    let κ:=unitKerrKappa b
    let f:=killingTime κ
    shearCoefficient (pulseAngular b hb s c R x 0) (pulseAngular b hb s c R x 1)
      (pulseAngular b hb s c R x 2) z=
      (κ*f (z 1))^2*shearCoefficient (affineAngular b hb s c R x 0) (affineAngular b hb s c R x 1)
        (affineAngular b hb s c R x 2) (generatorChange f z) := by
  let κ:=unitKerrKappa b
  let f:=killingTime κ
  have he (i : Fin 3) : pulseAngular b hb s c R x i=
      fun w=>affineAngular b hb s c R x i (generatorChange f w) :=
    funext fun w=>(affineAngular_native b hb s c R x i w).symm
  have hf := hasDerivAt_killingTime κ (z 1)
  have hD (i : Fin 3) := generatorChange_pderiv_one hf.differentiableAt (h i)
  have hD' (i : Fin 3) : pderiv4 1 (fun w=>affineAngular b hb s c R x i (generatorChange f w)) z=
      κ*f (z 1)*pderiv4 1 (affineAngular b hb s c R x i) (generatorChange f z) :=
    (hD i).trans (by rw [hf.deriv])
  simp only [shearCoefficient,sphereMetricVShearSq4,he,hD']
  ring

def nativeRadiusOfAffine (x : Correction.State X s) (z : Vec4) : Fin 2→ℝ :=
  let κ:=unitKerrKappa b
  let f:=killingTime κ
  let w:=generatorChange f z
  ![affineRadius b hb s c R x w 0,κ*f (z 1)*affineRadius b hb s c R x w 1]

theorem affineRadius_native :
    ∀ᶠ x : Correction.State X s in 𝓝 0,∀ z∈strip,
      nativeRadiusOfAffine b hb s c R x z=pulseRadius b hb s c R x z := by
  have hn := pulseCoeff (X:=X) b hb s c R
  filter_upwards [affineRadius_solution (X:=X) b hb s c R,
    affineRegular (X:=X) b hb s c R (k:=1) (by omega),affinePositive (X:=X) b hb s c R,
    pulseRadius_solution (X:=X) b hb s c R,
    hn.lapse.smoothFixed (k:=1) (by omega) (pulseLapse_proj b hb s c),
    hn.xx.smoothFixed (k:=1) (by omega) (fun x z=>pulseAngular_proj b hb s c R x 0 z),
    hn.xy.smoothFixed (k:=1) (by omega) (fun x z=>pulseAngular_proj b hb s c R x 1 z),
    hn.yy.smoothFixed (k:=1) (by omega) (fun x z=>pulseAngular_proj b hb s c R x 2 z),
    near_iff.mp hn.pos.pos,near_iff.mp hn.det.pos] with x hA hReg hpos hN nΩ n0 n1 n2 nΩp ndet
  let κ:=unitKerrKappa b
  let f:=killingTime κ
  let Φ:=generatorChange f
  let Y:=affineRadius b hb s c R x
  let Z:=nativeRadiusOfAffine b hb s c R x
  let W:=pulseRadius b hb s c R x
  let M:=radiusMatrix (pulseLapse b hb s c x) (pulseAngular b hb s c R x 0)
    (pulseAngular b hb s c R x 1) (pulseAngular b hb s c R x 2)
  have hκ : 0<κ := unitKerrKappa_pos hb
  have hΦcd : ContDiffOn ℝ 1 Φ strip := contDiffOn_generatorChange
    (((killingTime_smooth κ).of_le (by simp)).contDiffOn)
  have hmap : MapsTo Φ strip (cylH4 (affinePatch b c).lo (affinePatch b c).hi) :=
    fun _ hz=>killingTime_map b hb c hz
  have hYcd : ContDiffOn ℝ 1 Y (cylH4 (affinePatch b c).lo (affinePatch b c).hi) :=
    hA.regular.of_le (by norm_cast; omega)
  have hZcd : ContDiffOn ℝ 1 Z strip := by
    have hY' (i : Fin 2) := (contDiffOn_pi.mp hYcd i).comp hΦcd hmap
    have hF : ContDiffOn ℝ 1 (fun z:Vec4=>κ*f (z 1)) strip :=
      (contDiff_const.mul (((killingTime_smooth κ).of_le (by simp)).comp
        (coordCLM4 1).contDiff)).contDiffOn
    apply contDiffOn_pi.mpr
    intro i; fin_cases i
    · exact hY' 0
    · exact hF.mul (hY' 1)
  have hpΩ (z : Vec4) (hz : z∈strip) : 0<pulseLapse b hb s c x z :=
    by simpa only [pulseLapse_proj] using nΩp _ (Patch.project (P:=Collar.center c) hz)
  have hpD (z : Vec4) (hz : z∈strip) :
      0<pulseAngular b hb s c R x 0 z*pulseAngular b hb s c R x 2 z-
        (pulseAngular b hb s c R x 1 z)^2 :=
    by simpa only [area,pulseAngular_proj] using ndet _ (Patch.project (P:=Collar.center c) hz)
  have hM : ContinuousOn M strip := (radiusMatrix_reg (r:=0) nΩ n0 n1 n2 hpΩ hpD).continuousOn
  have hZproj (z : Vec4) (hz : z∈strip) : Z (projH4 z)=Z z := by
    ext i
    fin_cases i <;> simp [Z,nativeRadiusOfAffine,generatorChange_proj,hA.projected]
  have hZinit (z : Vec4) (hz : z∈strip) (hz0 : z 0=0) (ht : z 1=5/4) :
      Z z=W z := by
    have hZ := hA.terminal (Φ z) (hmap hz) (by simp [Φ,f,κ,ht,affineTerminal])
    have hW := hN.terminal z hz ht
    have hY : Y (Φ z)=![1,(0:ℝ)] := by
      rw [show Y (Φ z)=_ from hZ]
      ext i; fin_cases i <;> simp [initialRadius]
    have hW' : W z=![1,(0:ℝ)] := by
      rw [show W z=_ from hW]
      ext i; fin_cases i <;> simp [initialRadius]
    rw [hW']
    change ![Y (Φ z) 0,κ*f (z 1)*Y (Φ z) 1]=_
    rw [hY]
    ext i; fin_cases i <;> simp
  have hZode (z : Vec4) (hz : z∈strip) (hz0 : z 0=0) (i : Fin 2) :
      pderiv4 1 (fun w=>Z w i) z=M z (Z z) i + (0 : Fin 2→ℝ) i := by
    have hw := hmap hz
    have hw0 : Φ z 0=0 := hz0
    have hf := hasDerivAt_killingTime κ (z 1)
    have hdf := differentiableAt_generatorChange hf.differentiableAt
    have hdy (i : Fin 2) : DifferentiableAt ℝ (fun w=>Y w i) (Φ z) :=
      ((contDiffOn_pi.mp hYcd i).contDiffAt ((isOpen_cylH4 _ _).mem_nhds hw)).differentiableAt one_ne_zero
    have h1 := generatorChange_pderiv_one hf.differentiableAt (hdy 0)
    have h2 := generatorChange_pderiv_one hf.differentiableAt (hdy 1)
    rw [hf.deriv,hA.first _ hw] at h1
    rw [hf.deriv,hA.second _ hw hw0] at h2
    fin_cases i
    · change pderiv4 1 (fun w=>Y (Φ w) 0) z=M z (Z z) 0+0
      change _=radiusMatrix _ _ _ _ z (Z z) 0+0
      rw [add_zero,radiusMatrix_fst]
      exact h1
    · have hPD := (PD.time z).sub (PD.const 1) |>.scale κ
      have hFD : PD 1 z (fun w=>κ*f (w 1)) (κ*(κ*f (z 1))) :=
        (hPD.exp.scale κ).value (by unfold f killingTime; ring)
      have hY' : DifferentiableAt ℝ (fun w=>Y (Φ w) 1) z := (hdy 1).comp z hdf
      change pderiv4 1 (fun w=>κ*f (w 1)*Y (Φ w) 1) z=radiusMatrix _ _ _ _ z (Z z) 1+0
      have hh2 : pderiv4 1 (fun w=>Y (Φ w) 1) z=_ := h2
      rw [pderiv4_mul hFD.diff hY',hFD.eq,hh2,add_zero,radiusMatrix_snd]
      have hΩ := (hReg.1.contDiffAt ((isOpen_cylH4 _ _).mem_nhds hw)).differentiableAt one_ne_zero
      have hl (i : Fin 3) := ((hReg.2 i).contDiffAt ((isOpen_cylH4 _ _).mem_nhds hw)).differentiableAt one_ne_zero
      rw [native_speed_weight b hb s c x hΩ (hpos.1 _ hw),native_shear_weight b hb s c R x hl]
      simp [Z,nativeRadiusOfAffine,Φ,f,κ] <;> ring
  have hNode (z : Vec4) (hz : z∈strip) (hz0 : z 0=0) (i : Fin 2) :
      pderiv4 1 (fun w=>W w i) z=M z (W z) i+(0 : Fin 2→ℝ) i := by
    fin_cases i
    · simpa [M,radiusMatrix_fst,W] using hN.first z hz
    · simpa [M,radiusMatrix_snd,W] using hN.second z hz hz0
  intro z hz
  exact unique_linear_v_ode_on_ray_open (isOpen_cylH4 _ _) (A:=M) (F:=fun _=>0)
    hM hZcd (hN.regular.of_le (by norm_cast; omega)) hZproj (fun w _=>hN.projected w)
    hZinit hZode hNode hz (fun t ht=>rayToZ4_mem_cylH4 (by norm_num) ht hz)

end TruthMines.SubextremalKerrHorizonGluing.Correction
