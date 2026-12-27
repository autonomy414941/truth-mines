module

public import TruthMines.Results.SubextremalKerrHorizonGluing.SacrificialShear
public import TruthMines.Results.SubextremalKerrHorizonGluing.SacrificialCovariance
public import TruthMines.Results.SubextremalKerrHorizonGluing.GeneralBackwardOptics

/-!
# The positive radius and strictly expanding entrance of the Kerr tail
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Optics.Polarization

open Superposition Collar Rotation Correction Pulse TruthMines.BlackHoleUniqueness

variable {s : ℕ} (pack : WindowPack ℝ s 2) (b : ℝ)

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
