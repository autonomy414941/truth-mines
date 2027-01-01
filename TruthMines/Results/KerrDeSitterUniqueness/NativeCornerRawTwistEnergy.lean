/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerWideHorizonRegularEnergy
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerScalarProductGeometry
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerTwistCoercivity
import all TruthMines.Results.KerrDeSitterUniqueness.NativeAxisSuperharmonic
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerRetainedCoercivity

/-! # Raw unweighted relative-twist and twist-energy moments

The actual H/G source masses control the native r²-scaled target
twist energy and the actual flat relative-twist gradient. The
ordinary packed moments on the two genuine fixed corner rectangles
follow by measure-preserving translation and the actual normalization
upper bound. The physical edges are Lebesgue-null for the interior
source computations.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private def cornerOrbitTwistEnergy (S : Space) (T : GlobalTwist S)
    (left north : Bool) (r0 : ℝ) (z : OrbitPlane) : ℝ :=
  (logCornerRadius r0 z)^2*targetTwistEnergy S.μ (actualTargetBackground S T)
    (logCornerMap S.μ left north r0 z)

private theorem cornerOrbitTwistEnergy_nonneg (S : Space) (T : GlobalTwist S)
    (left north : Bool) (r0 : ℝ) (z : OrbitPlane) :
    0≤cornerOrbitTwistEnergy S T left north r0 z := by
  unfold cornerOrbitTwistEnergy
  rw [targetTwistEnergy_eq_sum_B]
  exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _=>sq_nonneg _)

private theorem cornerOrbitTwistEnergy_measurable (S : Space) (T : GlobalTwist S)
    (left north : Bool) (r0 : ℝ) :
    Measurable (cornerOrbitTwistEnergy S T left north r0) := by
  let A := actualTargetBackground S T
  have hp : Measurable A.p := by
    rw [native_p_logV]
    exact Real.measurable_log.comp (V_smooth S).continuous.measurable
  have hd (i:Fin 2) : Measurable (d S.μ i A.Y) :=
    (continuous_iff_continuousAt.mpr fun z=>(d_smoothAt S.μ i T.smooth.contDiffAt).continuousAt).measurable
  have hE : Measurable (targetTwistEnergy S.μ A) := by
    unfold targetTwistEnergy targetGradientDot
    simp only [Fin.sum_univ_two]
    exact (measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul hp))).mul
      (((hd 0).mul (hd 0)).add ((hd 1).mul (hd 1)))
  exact ((logCornerRadius_smooth r0).continuous.measurable.pow_const 2).mul
    (hE.comp (logCornerMap_smooth S.μ left north r0).continuous.measurable)

private theorem corner_axis_twist_domination (S : Space) (T : GlobalTwist S)
    (left north : Bool) {r0 B : ℝ} (hr : 0<r0) (hB : 0≤B) {z : OrbitPlane}
    (hz : logCornerMap S.μ left north r0 z∈Exterior)
    (hb : |logCornerB S T left north r0 z|≤B) :
    conformalDot 1 (logCornerB S T left north r0) (logCornerB S T left north r0) z+
      cornerOrbitTwistEnergy S T left north r0 z≤(10/axisSquareEta B)*
        (-conformalLaplacian 1 (logCornerW S T left north r0 (axisSquareEta B)) z) := by
  let p := logCornerMap S.μ left north r0 z
  let A := actualTargetBackground S T
  let b := nativeAxisNormalizedTwist S T north
  let R := (logCornerRadius r0 z)^2
  have H := (logCorner_coercivity S T left north r0 hB hr hz hb).1
  have HC := mul_le_mul_of_nonneg_left H (div_nonneg (by norm_num : (0:ℝ)≤10) (axisSquareEta_pos B).le)
  rw [←mul_assoc,show 10/axisSquareEta B*(axisSquareEta B/10)=1 by
    field_simp [(axisSquareEta_pos B).ne'],one_mul] at HC
  change conformalDot 1 (b∘logCornerMap S.μ left north r0) (b∘logCornerMap S.μ left north r0) z+
    R*targetTwistEnergy S.μ A p≤_
  have hbs := (native_b_data S T north hz).differentiableAt (by simp)
  rw [logCornerPull_dot _ _ _ _ hbs hbs,targetTwistEnergy_eq_sum_B]
  change R*targetGradientDot S.μ b b p+R*(∑i:Fin 2,(targetB S.μ A i p)^2)≤_
  rw [show targetGradientDot S.μ b b p=(∑i:Fin 2,(d S.μ i b p)^2) by
    simp [targetGradientDot,pow_two]]
  have hq : 0≤targetPotential A p := mul_nonneg S.Λ_pos.le (Real.exp_pos _).le
  have ha : 0≤∑i:Fin 2,(d S.μ i (nativeAxisLogLapse S) p)^2 :=
    Finset.sum_nonneg fun _ _=>sq_nonneg _
  have h1 : 0≤R*targetPotential A p := mul_nonneg (sq_nonneg _) hq
  have h2 : 0≤R*(∑i:Fin 2,(d S.μ i (nativeAxisLogLapse S) p)^2) := mul_nonneg (sq_nonneg _) ha
  change R*(2*targetPotential A p+
      (∑i:Fin 2,(d S.μ i (nativeAxisLogLapse S) p)^2)+
      (∑i:Fin 2,(targetB S.μ A i p)^2)+(∑i:Fin 2,(d S.μ i b p)^2))≤_ at HC
  nlinarith only [HC,h1,h2]

private theorem corner_horizon_twist_domination (S : Space) (T : GlobalTwist S)
    (left north : Bool) {r0 : ℝ} (hr : 0<r0) {z : OrbitPlane}
    (hz : logCornerMap S.μ left north r0 z∈Exterior) :
    cornerOrbitTwistEnergy S T left north r0 z≤
      -conformalLaplacian 1 (logCornerw S T left north r0) z := by
  let p := logCornerMap S.μ left north r0 z
  let A := actualTargetBackground S T
  unfold cornerOrbitTwistEnergy
  rw [targetTwistEnergy_eq_sum_B,logCorner_horizonPotential_equation S T left north r0 hr hz]
  have hq : 0≤targetPotential A p := mul_nonneg S.Λ_pos.le (Real.exp_pos _).le
  have hp : 0≤∑i:Fin 2,(d S.μ i A.p p)^2 := Finset.sum_nonneg fun _ _=>sq_nonneg _
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  linarith

private theorem corner_raw_rect_ae_interior (a b l u : ℝ) :
    ∀ᵐ z ∂volume.restrict (Icc a b×ˢ Icc l u : Set OrbitPlane),
      z∈Icc a b×ˢ Ioo l u := by
  have E : (Icc a b×ˢ Ioo l u : Set OrbitPlane)=ᵐ[volume] Icc a b×ˢ Icc l u := by
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq EventuallyEq.rfl Ioo_ae_eq_Icc
  rw [←Measure.restrict_congr_set E]
  exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Ioo)

private theorem cornerRaw_shift_rect (t a b l u : ℝ) :
    cornerShiftEquiv t ⁻¹' (Icc (t+a) (t+b)×ˢ Icc l u)=cornerPackedRect a b l u := by
  ext z
  change cornerShiftEquiv t z∈Icc (t+a) (t+b)×ˢ Icc l u ↔ z 0∈Icc a b∧z 1∈Icc l u
  rw [cornerShiftEquiv_apply]
  constructor <;> rintro ⟨h,h'⟩ <;> exact ⟨⟨by linarith [h.1],by linarith [h.2]⟩,h'⟩

private theorem cornerRaw_gradSq_eq (f : E₂→ℝ) (z : E₂) :
    ‖planarGradient f z‖^2=gradSq f z := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [planarGradient,gradSq,Real.norm_eq_abs,sq_abs]

/-- Uniform true raw relative twist H¹ moments on the regular axis
patch and twist-energy L¹ moments on both regular corner patches. -/
theorem nativeCorner_raw_rectangle_twist_energy_bound
    {r0 δ B d Mmax a b : ℝ}
    (hr : 0<r0) (hry : r0≤Real.pi/2) (hrδ : r0≤δ) (hδ : 0<δ) (hδπ : δ<Real.pi)
    (hB : 0≤B) (hd : 0<d) (hMmax : 0≤Mmax) (hab : a≤b) :
    ∃ tmin≥1,∃ N≥0, ∀ (S : Space) (T : GlobalTwist S) (left north : Bool) (t_ref : ℝ),
      tmin≤t_ref → r0≤S.μ*Real.pi/2 →
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B) →
      nativePolarNormalization S T r0 δ B d≤Mmax →
      let K0 := cornerPackedRect a b 0 (Real.pi/3)
      let K1 := cornerPackedRect a b (Real.pi/10) (Real.pi/2)
      let braw := fun z=>logCornerB S T left north r0 (cornerShiftEquiv t_ref z)
      let Traw := fun z=>logCornerTwistEnergyPlane S T left north r0 (horizonAffine t_ref 0 false z)
      (IntegrableOn (fun z=>braw z^2) K0 ∧ (∫z in K0,braw z^2)≤N) ∧
      (IntegrableOn (fun z=>‖planarGradient braw z‖^2) K0 ∧
        (∫z in K0,‖planarGradient braw z‖^2)≤N) ∧
      (IntegrableOn Traw K0 ∧ (∫z in K0,Traw z)≤N) ∧
      (IntegrableOn Traw K1 ∧ (∫z in K1,Traw z)≤N) := by
  obtain ⟨C,hC,HC⟩ := nativeLogCorner_wide_reflected_window_bounds hB
  let L := 10/axisSquareEta B
  let P := 2*(C*((⌈b-a⌉₊:ℝ)+1))*Mmax
  let F := B^2*((b-a)*(Real.pi/3))
  let N := F+L*P+P
  have hL : 0≤L := div_nonneg (by norm_num) (axisSquareEta_pos B).le
  have hP : 0≤P := by dsimp [P]; positivity
  have hF : 0≤F := by dsimp [F]; positivity
  have hN : 0≤N := by dsimp [N]; positivity
  refine ⟨max 1 (1-a),le_max_left _ _,N,hN,?_⟩
  intro S T left north t_ref ht hrx hb hM K0 K1 braw Traw
  let a' := t_ref+a
  let b' := t_ref+b
  let I := Icc a' b'×ˢ Icc 0 (Real.pi/3)
  let J := Icc a' b'×ˢ Icc (Real.pi/10) (Real.pi/2)
  let bfun := logCornerB S T left north r0
  let V := cornerOrbitTwistEnergy S T left north r0
  let H := fun z=>-conformalLaplacian 1 (logCornerW S T left north r0 (axisSquareEta B)) z
  let G := fun z=>-conformalLaplacian 1 (logCornerw S T left north r0) z
  let M := nativePolarNormalization S T r0 δ B d
  let D := fun z=>conformalDot 1 bfun bfun z
  have ha : 1≤a' := by dsimp [a']; linarith [le_max_right (1:ℝ) (1-a)]
  have hab' : a'≤b' := by dsimp [a',b']; linarith
  have hX : r0<S.μ*Real.pi := by nlinarith [mul_pos S.μ_pos Real.pi_pos]
  have hY : r0<Real.pi := by linarith [Real.pi_pos]
  have hMp : 0<M := (show (0:ℝ)<1 by norm_num).trans_le (nativePolarNormalization_pos S T r0 δ B d)
  obtain ⟨hIW,hJW⟩ := HC S T left north hr hrx hry hrδ hδ hδπ hd hb a' b' ha hab'
  have hshift : b'-a'=b-a := by dsimp [a',b']; ring
  have hsI : I⊆nativeCornerAxisWideRect a' b' := by
    intro z hz
    exact ⟨hz.1,by linarith [hz.2.1,Real.pi_pos],by linarith [hz.2.2,Real.pi_pos]⟩
  have hsJ : J⊆nativeCornerHorizonWideRect a' b' := by
    intro z hz
    exact ⟨hz.1,by linarith [hz.2.1,Real.pi_pos],by linarith [hz.2.2,Real.pi_pos]⟩
  have hHI : IntegrableOn H I := hIW.sourceIntegrable.mono_set hsI
  have hGJ : IntegrableOn G J := hJW.sourceIntegrable.mono_set hsJ
  have hHmass : (∫z in I,H z)≤P := by
    calc
      _≤∫z in nativeCornerAxisWideRect a' b',H z :=
        setIntegral_mono_set hIW.sourceIntegrable
          ((ae_restrict_mem hIW.meas).mono hIW.sourceNonneg) hsI.eventuallySubset
      _≤2*(C*((⌈b'-a'⌉₊:ℝ)+1))*M := (div_le_iff₀ hMp).mp hIW.sourceMass
      _≤P := by rw [hshift]; exact mul_le_mul_of_nonneg_left hM (by positivity)
  have hGmass : (∫z in J,G z)≤P := by
    calc
      _≤∫z in nativeCornerHorizonWideRect a' b',G z :=
        setIntegral_mono_set hJW.sourceIntegrable
          ((ae_restrict_mem hJW.meas).mono hJW.sourceNonneg) hsJ.eventuallySubset
      _≤2*(C*((⌈b'-a'⌉₊:ℝ)+1))*M := (div_le_iff₀ hMp).mp hJW.sourceMass
      _≤P := by rw [hshift]; exact mul_le_mul_of_nonneg_left hM (by positivity)
  have hb' : ∀p∈relativeAxisCollar north r0, |nativeAxisNormalizedTwist S T north p|≤B := by
    intro p hp
    apply hb north p
    cases north
    · change p∈Icc 0 Real.pi×ˢ Icc (Real.pi-r0) Real.pi at hp
      change p∈Icc 0 Real.pi×ˢ Icc (Real.pi-δ) Real.pi
      exact ⟨hp.1,by linarith [hp.2.1],hp.2.2⟩
    · change p∈Icc 0 Real.pi×ˢ Icc 0 r0 at hp
      change p∈Icc 0 Real.pi×ˢ Icc 0 δ
      exact ⟨hp.1,hp.2.1,hp.2.2.trans hrδ⟩
  have hI : IsCompact I := isCompact_Icc.prod isCompact_Icc
  have hJ : IsCompact J := isCompact_Icc.prod isCompact_Icc
  have hs (z:OrbitPlane) (hz:z∈I) : ContDiffAt ℝ ∞ bfun z :=
    logCornerB_reflected_smoothAt S T left north hr hX hY
      (by linarith [hz.1.1]) ⟨by linarith [hz.2.1,Real.pi_pos],by linarith [hz.2.2,Real.pi_pos]⟩
  have hBabs (z:OrbitPlane) (hz:z∈I) : |bfun z|≤B :=
    logCornerB_reflected_bound S T left north hr hX hY hB hb'
      (by linarith [hz.1.1]) ⟨by linarith [hz.2.1,Real.pi_pos],by linarith [hz.2.2,Real.pi_pos]⟩
  have hBi : IntegrableOn (fun z=>bfun z^2) I :=
    (show ContinuousOn (fun z=>bfun z^2) I from fun z hz=>
      ((hs z hz).continuousAt.pow 2).continuousWithinAt).integrableOn_compact hI
  have hDi : IntegrableOn D I :=
    (show ContinuousOn D I from fun z hz=>(energy_continuousAt (hs z hz)).continuousWithinAt).integrableOn_compact hI
  have hvI : volume.real I=(b-a)*(Real.pi/3) := by
    unfold I
    rw [measureReal_def,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,Real.volume_Icc,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (sub_nonneg.mpr hab'),
      ENNReal.toReal_ofReal (show 0≤Real.pi/3-0 by linarith [Real.pi_pos]),sub_zero,hshift]
  have hbmass : (∫z in I,bfun z^2)≤F := by
    have hi : IntegrableOn (fun _ : OrbitPlane=>B^2) I := integrableOn_const hI.measure_lt_top.ne
    calc
      _≤∫z in I,B^2 := setIntegral_mono_on hBi hi hI.measurableSet (fun z hz=>by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hBabs z hz) 2)
      _=F := by rw [setIntegral_const,smul_eq_mul,hvI]; dsimp [F]; ring
  have hD0 (z : OrbitPlane) : 0≤D z := by
    unfold D
    rw [dot_eq_dsum]
    exact Finset.sum_nonneg fun _ _=>mul_self_nonneg _
  have hV0 := cornerOrbitTwistEnergy_nonneg S T left north r0
  have hVm := cornerOrbitTwistEnergy_measurable S T left north r0
  have hdomI : ∀ᵐ z ∂volume.restrict I,D z+V z≤L*H z := by
    filter_upwards [corner_raw_rect_ae_interior a' b' 0 (Real.pi/3)] with z hz
    have hzI : z∈I := ⟨hz.1,Ioo_subset_Icc_self hz.2⟩
    have hext := logCornerMap_interior S.μ_pos hr hX hY left north
      (by linarith [hz.1.1]) ⟨hz.2.1,by linarith [hz.2.2,Real.pi_pos]⟩
    exact corner_axis_twist_domination S T left north hr hB hext (hBabs z hzI)
  have hdomJ : ∀ᵐ z ∂volume.restrict J,V z≤G z := by
    filter_upwards [corner_raw_rect_ae_interior a' b' (Real.pi/10) (Real.pi/2)] with z hz
    exact corner_horizon_twist_domination S T left north hr
      (logCornerMap_interior S.μ_pos hr hX hY left north (by linarith [hz.1.1])
        ⟨by linarith [hz.2.1,Real.pi_pos],hz.2.2⟩)
  have hVi : IntegrableOn V I := (hHI.const_mul L).mono' hVm.aestronglyMeasurable
    (hdomI.mono fun z hz=>by rw [Real.norm_eq_abs,abs_of_nonneg (hV0 z)]; linarith [hD0 z])
  have hVj : IntegrableOn V J := hGJ.mono' hVm.aestronglyMeasurable
    (hdomJ.mono fun z hz=>by rwa [Real.norm_eq_abs,abs_of_nonneg (hV0 z)])
  have hDmass : (∫z in I,D z)≤L*P := by
    have HH := integral_mono_ae hDi (hHI.const_mul L)
      (hdomI.mono fun z hz=>by linarith [hV0 z])
    rw [integral_const_mul] at HH
    exact HH.trans (mul_le_mul_of_nonneg_left hHmass hL)
  have hVmassI : (∫z in I,V z)≤L*P := by
    have HH := integral_mono_ae hVi (hHI.const_mul L)
      (hdomI.mono fun z hz=>by linarith [hD0 z])
    rw [integral_const_mul] at HH
    exact HH.trans (mul_le_mul_of_nonneg_left hHmass hL)
  have hVmassJ : (∫z in J,V z)≤P := (integral_mono_ae hVj hGJ hdomJ).trans hGmass
  have hKI : cornerShiftEquiv t_ref ⁻¹' I=K0 := cornerRaw_shift_rect t_ref a b 0 (Real.pi/3)
  have hKJ : cornerShiftEquiv t_ref ⁻¹' J=K1 := cornerRaw_shift_rect t_ref a b (Real.pi/10) (Real.pi/2)
  have hTraw : Traw=V∘cornerShiftEquiv t_ref := rfl
  have hbraw : (fun z=>braw z^2)=(fun z=>bfun z^2)∘cornerShiftEquiv t_ref := rfl
  have hgradEq : EqOn (fun z=>‖planarGradient braw z‖^2) (D∘cornerShiftEquiv t_ref) K0 := by
    intro z hz
    have hIz : cornerShiftEquiv t_ref z∈I := by
      change z∈cornerShiftEquiv t_ref ⁻¹' I
      rw [hKI]
      exact hz
    have hf : braw=cornerNormalizedPull 1 t_ref bfun := by funext w; simp [braw,cornerNormalizedPull,bfun]
    change ‖planarGradient braw z‖^2=D (cornerShiftEquiv t_ref z)
    rw [hf,cornerRaw_gradSq_eq,cornerNormalizedPull_gradSq 1 t_ref
      ((hs _ hIz).differentiableAt (by simp))]
    simp [D]
  have hK0 : IsCompact K0 := cornerPackedRect_compact _ _ _ _
  have hgradI : IntegrableOn (D∘cornerShiftEquiv t_ref) K0 := by
    rw [←hKI]
    exact (cornerShift_integrableOn t_ref D I).mpr hDi
  refine ⟨⟨?_,?_⟩,⟨hgradI.congr_fun (fun z hz=>(hgradEq hz).symm) hK0.measurableSet,?_⟩,
    ⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rw [hbraw,←hKI]
    exact (cornerShift_integrableOn t_ref _ I).mpr hBi
  · rw [hbraw,←hKI]
    change (∫z in cornerShiftEquiv t_ref ⁻¹' I,(bfun (cornerShiftEquiv t_ref z))^2)≤N
    exact (cornerShift_integral t_ref (fun z=>bfun z^2) I).le.trans
      (hbmass.trans (by dsimp [N]; linarith [mul_nonneg hL hP]))
  · rw [setIntegral_congr_fun hK0.measurableSet hgradEq,←hKI]
    change (∫z in cornerShiftEquiv t_ref ⁻¹' I,D (cornerShiftEquiv t_ref z))≤N
    rw [cornerShift_integral]
    exact hDmass.trans (by dsimp [N]; linarith)
  · rw [hTraw,←hKI]
    exact (cornerShift_integrableOn t_ref V I).mpr hVi
  · rw [hTraw,←hKI]
    change (∫z in cornerShiftEquiv t_ref ⁻¹' I,V (cornerShiftEquiv t_ref z))≤N
    rw [cornerShift_integral]
    exact hVmassI.trans (by dsimp [N]; linarith)
  · rw [hTraw,←hKJ]
    exact (cornerShift_integrableOn t_ref V J).mpr hVj
  · rw [hTraw,←hKJ]
    change (∫z in cornerShiftEquiv t_ref ⁻¹' J,V (cornerShiftEquiv t_ref z))≤N
    rw [cornerShift_integral]
    exact hVmassJ.trans (by dsimp [N]; linarith [mul_nonneg hL hP])

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
