/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerOverlapComparison
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerCutoff
public import TruthMines.Results.KerrDeSitterUniqueness.NativeFiniteWindowCover
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerCutoff
import Mathlib.Tactic

/-! # Uniform interior overlap logarithmic-density energy

A fixed compact middle window has a genuine compact smooth cutoff
in the interior strip. Its translates have exactly the same flat
gradient integral. The actual density equation and cutoff estimate
therefore bound the logarithmic-density gradient on each translated
unit window, and the finite interval cover gives the larger-window
bound. This is independent of the corner normalization. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Function
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.NativeFiniteConstraint
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.WindowEnergy

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem cornerTranslation_dot {f:OrbitPlane→ℝ}(hf:ContDiff ℝ ∞ f)(s z:OrbitPlane):
    conformalDot 1 (fun p=>f (p+s)) (fun p=>f (p+s)) z=conformalDot 1 f f (z+s):=by
  have hT:HasFDerivAt (fun p:OrbitPlane=>p+s) (ContinuousLinearMap.id ℝ OrbitPlane) z:=
    (hasFDerivAt_id z).add_const s
  have H(i:Fin 2):d 1 i (fun p=>f (p+s)) z=d 1 i f (z+s):=by
    unfold d directional
    change fderiv ℝ (f∘fun p:OrbitPlane=>p+s) z _=_
    rw [((hf.differentiable (by simp) (z+s)).hasFDerivAt.comp z hT).fderiv,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply]
  rw [dot_eq_dsum,dot_eq_dsum]
  simp_rw [H]

private theorem logCornerMiddle_density_grad_integrable (S:Space)(T:GlobalTwist S)(left north:Bool)
    {r0:ℝ}(hr:0<r0)(hrx:r0<S.μ*Real.pi)(hry:r0<Real.pi)
    {a b:ℝ}(ha:0≤a):
    let f:=fun p=>Real.log (logCornerR S T left north r0 p)
    IntegrableOn (fun p=>conformalDot 1 f f p)
      (Icc a b×ˢ Icc (Real.pi/12) (5*Real.pi/12)):=by
  let f:=fun p=>Real.log (logCornerR S T left north r0 p)
  let U:=Icc a b×ˢ Icc (Real.pi/12) (5*Real.pi/12)
  have hΩ:IsOpen ((logCornerMap S.μ left north r0)⁻¹' Exterior):=
    (isOpen_Ioo.prod isOpen_Ioo).preimage (logCornerMap_smooth _ _ _ _).continuous
  have hf:ContDiffOn ℝ ∞ f ((logCornerMap S.μ left north r0)⁻¹' Exterior):=
    (logCornerR_smooth S T left north r0).contDiffOn.log
      (fun p hp=>(logCornerR_pos S T left north r0 hp).ne')
  have hfs:∀p∈U,ContDiffAt ℝ ∞ f p:=by
    intro p hp
    apply hf.contDiffAt (hΩ.mem_nhds ?_)
    exact logCornerMap_interior S.μ_pos hr hrx hry left north (ha.trans hp.1.1)
      ⟨by linarith [hp.2.1,Real.pi_pos],by linarith [hp.2.2,Real.pi_pos]⟩
  exact (conformalGradientEnergy_continuousOn 1 f U hfs).integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)

theorem logCornerMiddle_density_unit_bound :
    ∃C≥0,∀(S:Space)(T:GlobalTwist S)(left north:Bool){r0:ℝ},
      0<r0 → r0<S.μ*Real.pi → r0<Real.pi → ∀a:ℝ,1≤a →
      let f:=fun p=>Real.log (logCornerR S T left north r0 p)
      IntegrableOn (fun p=>conformalDot 1 f f p)
        (Icc a (a+1)×ˢ Icc (Real.pi/12) (5*Real.pi/12)) ∧
      (∫p in Icc a (a+1)×ˢ Icc (Real.pi/12) (5*Real.pi/12),conformalDot 1 f f p)≤C:=by
  let K:Set OrbitPlane:=Icc 1 2×ˢ Icc (Real.pi/12) (5*Real.pi/12)
  let O:Set OrbitPlane:=Ioo 0 3×ˢ Ioo 0 (Real.pi/2)
  have hK:IsCompact K:=isCompact_Icc.prod isCompact_Icc
  have hO:IsOpen O:=isOpen_Ioo.prod isOpen_Ioo
  have hKO:K⊆O:=by
    intro p hp
    exact ⟨⟨by linarith [hp.1.1],by linarith [hp.1.2]⟩,
      ⟨by linarith [hp.2.1,Real.pi_pos],by linarith [hp.2.2,Real.pi_pos]⟩⟩
  obtain ⟨O',hO',hKO',hO'O,hO'comp⟩:=exists_open_between_and_isCompact_closure hK hO hKO
  obtain ⟨χ,hχ,_,hχsupp,hχone⟩:=exists_contDiff_support_eq_eq_one_iff
    (n:= (⊤:ℕ∞)) hO' hK.isClosed hKO'
  have hcχ:HasCompactSupport χ:=by rw [HasCompactSupport,tsupport,hχsupp];exact hO'comp
  have hsχ:tsupport χ⊆O:=by rw [tsupport,hχsupp];exact hO'O
  let C:=4*(∫p,conformalDot 1 χ χ p)
  have hC:0≤C:=mul_nonneg (by norm_num)
    (integral_nonneg (conformalGradientEnergy_nonneg 1 χ))
  refine ⟨C,hC,?_⟩
  intro S T left north r0 hr hrx hry a ha
  let U:Set OrbitPlane:=Icc a (a+1)×ˢ Icc (Real.pi/12) (5*Real.pi/12)
  let Ω:Set OrbitPlane:=(logCornerMap S.μ left north r0)⁻¹' Exterior
  let f:=fun p=>Real.log (logCornerR S T left north r0 p)
  let Q:=logCornerQ S left north r0
  let E:=fun p=>conformalDot 1 f f p
  let s:OrbitPlane:=(1-a,0)
  let φ:OrbitPlane→ℝ:=fun p=>χ (p+s)
  have hφ:ContDiff ℝ ∞ φ:=hχ.comp (contDiff_id.add contDiff_const)
  have hSupp:tsupport φ=(Homeomorph.addRight s)⁻¹' tsupport χ:=by
    exact tsupport_comp_eq_preimage χ (Homeomorph.addRight s)
  have hc:HasCompactSupport φ:=by
    rw [HasCompactSupport,hSupp]
    exact (Homeomorph.addRight s).isCompact_preimage.mpr hcχ
  have hsub:tsupport φ⊆Ω:=by
    intro p hp
    rw [hSupp] at hp
    have h:=hsχ hp
    change p+s∈O at h
    change p.1+(1-a)∈Ioo 0 3 ∧ p.2+0∈Ioo 0 (Real.pi/2) at h
    have hp0:0≤p.1:=by linarith [h.1.1]
    exact logCornerMap_interior S.μ_pos hr hrx hry left north hp0 (by simpa using h.2)
  have hone:∀p∈U,φ p=1:=by
    intro p hp
    apply (hχone (p+s)).mp
    change p.1+(1-a)∈Icc 1 2∧p.2+0∈Icc (Real.pi/12) (5*Real.pi/12)
    exact ⟨⟨by linarith [hp.1.1],by linarith [hp.1.2]⟩,by simpa using hp.2⟩
  have hΩ:IsOpen Ω:=(isOpen_Ioo.prod isOpen_Ioo).preimage (logCornerMap_smooth _ _ _ _).continuous
  have hf:ContDiffOn ℝ ∞ f Ω:=(logCornerR_smooth S T left north r0).contDiffOn.log
    (fun z hz=>(logCornerR_pos S T left north r0 hz).ne')
  have hE:ContinuousOn E Ω:=conformalGradientEnergy_continuousOn 1 f Ω
    (fun p hp=>hf.contDiffAt (hΩ.mem_nhds hp))
  have hQ:ContinuousOn Q Ω:=(contDiff_const.mul ((contDiff_const.mul
    (logCornerSigma_smooth_reflected S left north hr)).exp) : ContDiff ℝ ∞ Q).continuous.continuousOn
  let L:=fun p=>φ p^2*(Q p+1/2*E p)
  have hiL:Integrable L volume:=by
    have hL0:ContDiff ℝ 0 L:=compact_local_product hΩ ((hφ.pow 2).of_le (by simp))
      (compact_pow2_sub hsub) (contDiffOn_zero.mpr (hQ.add (continuousOn_const.mul hE)))
    exact hL0.continuous.integrable_of_hasCompactSupport (compact_pow2 hc).mul_right
  have hQpos(p:OrbitPlane):0≤Q p:=by
    change 0≤2*S.Λ*Real.exp _
    exact mul_nonneg (mul_nonneg (by norm_num) S.Λ_pos.le) (Real.exp_pos _).le
  have hLpos(p:OrbitPlane):0≤L p:=mul_nonneg (sq_nonneg _)
    (add_nonneg (hQpos p) (mul_nonneg (by norm_num) (conformalGradientEnergy_nonneg 1 f p)))
  have hEI:IntegrableOn E U:=logCornerMiddle_density_grad_integrable S T left north hr hrx hry (by linarith)
  have hCut:=logCorner_cutoff_energy S T left north hr hφ hc hsub
  have hTrans:(∫p,conformalDot 1 φ φ p)=∫p,conformalDot 1 χ χ p:=by
    have H:∀p,conformalDot 1 φ φ p=conformalDot 1 χ χ (p+s):=cornerTranslation_dot hχ s
    simp_rw [H]
    have ht:MeasurePreserving (fun p:OrbitPlane=>p+s) volume volume:=by
      rw [Measure.volume_eq_prod]
      exact (measurePreserving_add_right (volume:Measure ℝ) s.1).prod
        (measurePreserving_add_right (volume:Measure ℝ) s.2)
    exact ht.integral_comp (Homeomorph.addRight s).measurableEmbedding (fun p=>conformalDot 1 χ χ p)
  refine ⟨hEI,?_⟩
  calc (∫p in U,E p)≤∫p in U,2*L p:=
        setIntegral_mono_on hEI ((hiL.const_mul 2).integrableOn)
          (measurableSet_Icc.prod measurableSet_Icc) (fun p hp=>by
            change E p≤2*(φ p^2*(Q p+1/2*E p))
            rw [hone p hp]
            nlinarith [hQpos p])
       _≤∫p,2*L p:=setIntegral_le_integral (hiL.const_mul 2)
         (Eventually.of_forall fun p=>mul_nonneg (by norm_num) (hLpos p))
       _=2*(∫p,L p):=integral_const_mul 2 _
       _≤2*(2*(∫p,conformalDot 1 φ φ p)):=mul_le_mul_of_nonneg_left hCut (by norm_num)
       _=C:=by rw [hTrans];unfold C;ring

theorem logCornerMiddle_density_window_bound :
    ∃C≥0,∀(S:Space)(T:GlobalTwist S)(left north:Bool){r0:ℝ},
      0<r0 → r0<S.μ*Real.pi → r0<Real.pi → ∀a b:ℝ,1≤a → a≤b →
      let f:=fun p=>Real.log (logCornerR S T left north r0 p)
      IntegrableOn (fun p=>conformalDot 1 f f p)
        (Icc a b×ˢ Icc (Real.pi/12) (5*Real.pi/12)) ∧
      (∫p in Icc a b×ˢ Icc (Real.pi/12) (5*Real.pi/12),conformalDot 1 f f p)≤
        ((⌈b-a⌉₊:ℝ)+1)*C:=by
  obtain ⟨C,hC,H⟩:=logCornerMiddle_density_unit_bound
  refine ⟨C,hC,?_⟩
  intro S T left north r0 hr hrx hry a b ha hab
  let f:=fun p=>Real.log (logCornerR S T left north r0 p)
  let E:=fun p=>conformalDot 1 f f p
  have hi:IntegrableOn E (Icc a b×ˢ Icc (Real.pi/12) (5*Real.pi/12)):=
    logCornerMiddle_density_grad_integrable S T left north hr hrx hry (by linarith)
  refine ⟨hi,?_⟩
  apply rectangle_integral_le_full_unit_windows (Icc (Real.pi/12) (5*Real.pi/12)) E
    measurableSet_Icc ha hab le_rfl hC hi
  intro t ht
  obtain ⟨hI,hB⟩:=H S T left north hr hrx hry t ht
  exact ⟨hI,Eventually.of_forall (conformalGradientEnergy_nonneg 1 f),hB⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
