/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerTwistUniformDecay
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerHalfPlaneWindowCoefficients
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerTwistCoercivity
import all TruthMines.Results.KerrDeSitterUniqueness.NativeOpenHorizonGeometry
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerLocalDiskBounds
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerInteriorDifferencePointwise
import all TruthMines.Results.KerrDeSitterUniqueness.LocalDiskDriftCutoffEnergy
import Mathlib.Tactic

/-! # Vanishing interior twist energy on true translated windows

The uniform relative-twist decay and the genuine unweighted
cutoff inequality give vanishing local regular twist and target
twist energy. The logarithmic density drift is uniformly bounded
on the fixed angular interior of the translated cylinder.
-/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff RealInnerProductSpace Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem corner_translate_gradient (t:ℝ){f:E₂→ℝ}{z:E₂}
    (hf:DifferentiableAt ℝ f (horizonAffine t 0 false z)):
    planarGradient (f∘horizonAffine t 0 false) z=planarGradient f (horizonAffine t 0 false z):=by
  ext i
  change partialDeriv i (f∘horizonAffine t 0 false) z=partialDeriv i f (horizonAffine t 0 false z)
  rw [horizonAffine_partial t 0 false hf i]
  simp [horizonSign]

/-- The actual two nonnegative twist energies tend uniformly to zero
on each fixed translated rectangular angular interior. No convergence
of the underlying solution sequence is assumed. -/
theorem nativeCorner_interior_twist_energy_uniform_decay {Λ r0 δ B d Mmax:ℝ}
    (hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)
    (left north:Bool){L η ε:ℝ}(hL:0≤L)(hη:0<η)(hη':η<Real.pi/4)(hε:0<ε):
    ∃tmin≥2,∀(S:Space)(T:GlobalTwist S)(t:ℝ),
      tmin≤t → S.Λ=Λ → r0≤S.μ*Real.pi/2 →
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B) →
      nativePolarNormalization S T r0 δ B d≤Mmax →
      let b:=logCornerTwistPlane S T left north r0∘horizonAffine t 0 false
      let V:=logCornerTwistEnergyPlane S T left north r0∘horizonAffine t 0 false
      let K:=cornerPackedRect (-L) L η (Real.pi/2-η)
      IntegrableOn (fun z=>‖planarGradient b z‖^2) K∧
      IntegrableOn V K∧
      (∫z in K,‖planarGradient b z‖^2+V z)≤ε:=by
  let K:=cornerPackedRect (-L) L η (Real.pi/2-η)
  let U:Set E₂:={z|z 0∈Ioo (-L-1) (L+1) ∧ z 1∈Ioo (η/2) (Real.pi/2-η/2)}
  have hK:IsCompact K:=cornerPackedRect_compact _ _ _ _
  have hU:IsOpen U:=
    (isOpen_Ioo.preimage (EuclideanSpace.proj (0:Fin 2)).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (1:Fin 2)).continuous)
  have hKU:K⊆U:=by
    intro z hz
    exact ⟨⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩,
      ⟨by linarith [hz.2.1],by linarith [hz.2.2]⟩⟩
  obtain ⟨φ,hφ,_,_,hφone⟩:=exists_smoothCutoff_of_isCompact_subset_isOpen hK hU hKU
  let A₀:=∫z,‖planarGradient φ z‖^2
  let A₁:=∫z,φ z^2
  have hA₀:0≤A₀:=integral_nonneg fun _=>sq_nonneg _
  have hA₁:0≤A₁:=integral_nonneg fun _=>sq_nonneg _
  have hφI:Integrable (fun z=>φ z^2) volume:=
    cutoff_integrable (hφ.1.continuous.pow 2) hφ.2.1 fun z hz=>by
      rw [image_eq_zero_of_notMem_tsupport hz,zero_pow (by norm_num:2≠0)]
  have hφGI:Integrable (fun z=>‖planarGradient φ z‖^2) volume:=
    cutoff_integrable ((planarGradient_smooth hφ.1).continuous.norm.pow 2) hφ.2.1 fun z hz=>by
      rw [cutoff_gradient_zero hz,norm_zero,zero_pow (by norm_num:2≠0)]
  obtain ⟨t₀,ht₀,C,hC,_,_,HC⟩:=nativeCorner_halfPlane_window_coefficients
    hΛ hr hry hrδ hδ hδπ hB hd hMmax left north
  let M:=2*C/η
  have hM0:0≤M:=by dsimp [M];positivity
  let W:=A₀+M^2*A₁
  have hW:0≤W:=add_nonneg hA₀ (mul_nonneg (sq_nonneg _) hA₁)
  let β:=Real.sqrt (ε/(32*(W+1)))
  have hβ:0<β:=Real.sqrt_pos.2 (div_pos hε (by positivity))
  have hβW:32*β^2*W≤ε:=by
    have he:32*β^2*(W+1)=ε:=by
      dsimp only [β]
      rw [Real.sq_sqrt (by positivity)]
      field_simp
      <;> ring
    nlinarith [sq_nonneg β]
  obtain ⟨t₁,ht₁,Hb⟩:=nativeCorner_twist_uniform_decay
    hΛ hr hry hrδ hδ hδπ hB hd hMmax left north hβ
  let tmin:=max t₀ t₁+L+1
  refine ⟨tmin,by dsimp [tmin];linarith [le_max_left t₀ t₁],?_⟩
  intro S T t ht hS hrx hcoll hnM b V K'
  let A:=horizonAffine t 0 false
  let b₀:=logCornerTwistPlane S T left north r0
  let f₀:=logCornerLogDensityPlane S T left north r0
  let V₀:=logCornerTwistEnergyPlane S T left north r0
  let f:=f₀∘A
  have htime(z:E₂)(hz:z∈U):t₀≤A z 0 ∧ t₁≤A z 0:=by
    have H: A z 0=t+z 0:=(horizonAffine_coords t 0 false z).1
    have ht':max t₀ t₁+L+1≤t:=ht
    rw [H]
    exact ⟨by linarith [hz.1.1,le_max_left t₀ t₁],by linarith [hz.1.1,le_max_right t₀ t₁]⟩
  have hangle(z:E₂)(hz:z∈U):A z 1∈Ioo 0 (Real.pi/2)∧η/2≤cornerAngularDistance (A z 1):=by
    have H:A z 1=z 1:=by simpa using (horizonAffine_coords t 0 false z).2
    rw [H]
    exact ⟨⟨by linarith [hz.2.1],by linarith [hz.2.2]⟩,
      le_min hz.2.1.le (by linarith [hz.2.2])⟩
  have hgeom(z:E₂)(hz:z∈U):logCornerMap S.μ left north r0 (euclideanPlane (A z))∈Exterior:=
    logCornerMap_interior S.μ_pos hr (by linarith [mul_pos S.μ_pos Real.pi_pos])
      (by linarith [Real.pi_pos]) left north (by change 0≤A z 0;linarith [(htime z hz).1,ht₀]) (hangle z hz).1
  have hs(z:E₂)(hz:z∈U):ContDiffAt ℝ ∞ b₀ (A z) ∧
      ContDiffAt ℝ ∞ f₀ (A z) ∧ ContDiffAt ℝ ∞ V₀ (A z):=
    logCornerTwist_fields_smoothAt S T left north r0 (hgeom z hz)
  have hsA:ContDiff ℝ ∞ A:=horizonAffine_smooth _ _ _
  have hbs(z:E₂)(hz:z∈U):ContDiffAt ℝ ∞ b z:=(hs z hz).1.comp z hsA.contDiffAt
  have hfs(z:E₂)(hz:z∈U):ContDiffAt ℝ ∞ f z:=(hs z hz).2.1.comp z hsA.contDiffAt
  have hVs(z:E₂)(hz:z∈U):ContDiffAt ℝ ∞ V z:=(hs z hz).2.2.comp z hsA.contDiffAt
  have hV0:∀z,0≤V z:=fun z=>logCornerTwistEnergyPlane_nonneg S T left north r0 (A z)
  have hbSmall(z:E₂)(hz:z∈U):|b z|≤β:=by
    have HH:=Hb S T (A z 0) (htime z hz).2 hS hrx hcoll hnM (A z 1)
      (Ioo_subset_Icc_self (hangle z hz).1)
    simpa [b,b₀,logCornerTwistPlane,euclideanPlane_apply] using HH
  have hF(z:E₂)(hz:z∈U):‖planarGradient f z‖≤M:=by
    have ht' := htime z hz
    have hθ:=hangle z hz
    have HZ:(A z)∈cornerPackedRect (A z 0-1/2) (A z 0+1/2) 0 (Real.pi/2):=
      ⟨⟨by linarith,by linarith⟩,Ioo_subset_Icc_self hθ.1⟩
    have HC':cornerAngularDistance (A z 1)*Real.sqrt (gradSq f₀ (A z))≤C:=
      (HC S T (A z 0) ht'.1 hS hrx hcoll hnM).1 _ HZ hθ.1
    rw [←planarGradient_sq_eq_gradSq,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _),
      ←corner_translate_gradient t ((hs z hz).2.1.differentiableAt (by simp))] at HC'
    have H0:η/2*‖planarGradient f z‖≤C:=
      (mul_le_mul_of_nonneg_right hθ.2 (norm_nonneg _)).trans HC'
    exact (le_div_iff₀ hη).mpr (by dsimp [M] at *;linarith)
  have hVint:IntegrableOn V (tsupport φ):=
    (show ContinuousOn V (tsupport φ) from fun z hz=>(hVs z (hφ.2.2 hz)).continuousAt.continuousWithinAt).integrableOn_compact hφ.2.1
  have hdata(z:E₂)(hz:z∈U):
      |b z|≤β∧0≤V z∧
      (1:ℝ)*(‖planarGradient b z‖^2+V z)≤Laplacian.laplacian (fun x=>b x^2) z+
        inner ℝ (planarGradient f z) (planarGradient (fun x=>b x^2) z):=by
    refine ⟨hbSmall z hz,hV0 z,?_⟩
    have H:=logCornerAxisTwist_square_coercive S T left north r0 (hgeom z hz)
    have hb2:ContDiffAt ℝ ∞ (fun x=>b₀ x^2) (A z):=(hs z hz).1.pow 2
    change (1:ℝ)*(‖planarGradient (b₀∘A) z‖^2+V₀ (A z))≤
      Laplacian.laplacian ((fun x=>b₀ x^2)∘A) z+
      inner ℝ (planarGradient (f₀∘A) z) (planarGradient ((fun x=>b₀ x^2)∘A) z)
    rw [one_mul,corner_translate_gradient t ((hs z hz).1.differentiableAt (by simp)),
      horizonAffine_laplacian t 0 false hb2,
      corner_translate_gradient t ((hs z hz).2.1.differentiableAt (by simp)),
      corner_translate_gradient t (hb2.differentiableAt (by simp))]
    exact H
  have Hcut:=drift_twist_cutoff_energy hU hβ.le (show (0:ℝ)<1 by norm_num) b f V φ
    (fun z hz=>(hbs z hz).contDiffWithinAt) (fun z hz=>(hfs z hz).contDiffWithinAt) hφ hVint hdata
  let E:=fun z=>‖planarGradient b z‖^2+V z
  have hEc:ContinuousOn E U:=fun z hz=>
    (((planarGradient_continuousAt' (hbs z hz)).norm.pow 2).add (hVs z hz).continuousAt).continuousWithinAt
  have hE0(z:E₂):0≤E z:=add_nonneg (sq_nonneg _) (hV0 z)
  have hKφ:K⊆tsupport φ:=by
    intro z hz
    apply subset_tsupport
    rw [mem_support,hφone z hz]
    norm_num
  have hiφE:IntegrableOn (fun z=>φ z^2*E z) (tsupport φ):=
    ((hφ.1.continuous.pow 2).continuousOn.mul (hEc.mono hφ.2.2)).integrableOn_compact hφ.2.1
  have hiφF:IntegrableOn (fun z=>φ z^2*‖planarGradient f z‖^2) (tsupport φ):=
    (show ContinuousOn (fun z=>φ z^2*‖planarGradient f z‖^2) (tsupport φ) from fun z hz=>
      (((hφ.1.continuous.continuousAt).pow 2).mul
      ((planarGradient_continuousAt' (hfs z (hφ.2.2 hz))).norm.pow 2)).continuousWithinAt).integrableOn_compact hφ.2.1
  have hFmass:(∫z,φ z^2*‖planarGradient f z‖^2)≤M^2*A₁:=by
    have H:=setIntegral_mono_on hiφF (hφI.integrableOn.const_mul (M^2)) hφ.2.1.measurableSet
      (fun z hz=>by
        have hG:=pow_le_pow_left₀ (norm_nonneg _) (hF z (hφ.2.2 hz)) 2
        nlinarith only [mul_le_mul_of_nonneg_left hG (sq_nonneg (φ z))])
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz=>by rw [image_eq_zero_of_notMem_tsupport hz,zero_pow (by norm_num:2≠0),zero_mul]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz=>by rw [image_eq_zero_of_notMem_tsupport hz,zero_pow (by norm_num:2≠0),mul_zero]),
      integral_const_mul] at H
    exact H
  have hEmass:(∫z in K,E z)≤∫z,φ z^2*E z:=by
    calc
      _=∫z in K,φ z^2*E z:=setIntegral_congr_fun hK.measurableSet (fun z hz=>by rw [hφone z hz,one_pow,one_mul])
      _≤∫z in tsupport φ,φ z^2*E z:=setIntegral_mono_set hiφE
        (Eventually.of_forall fun z=>mul_nonneg (sq_nonneg _) (hE0 z)) hKφ.eventuallySubset
      _=_:=setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz=>by
        rw [image_eq_zero_of_notMem_tsupport hz,zero_pow (by norm_num:2≠0),zero_mul]
  have hGI:IntegrableOn (fun z=>‖planarGradient b z‖^2) K:=
    (show ContinuousOn (fun z=>‖planarGradient b z‖^2) K from fun z hz=>
      ((planarGradient_continuousAt' (hbs z (hKU hz))).norm.pow 2).continuousWithinAt).integrableOn_compact hK
  refine ⟨hGI,hVint.mono_set hKφ,hEmass.trans ?_⟩
  calc
    _≤(32*β^2)*(A₀+∫z,φ z^2*‖planarGradient f z‖^2):=by simpa only [one_pow,div_one] using Hcut
    _≤32*β^2*W:=mul_le_mul_of_nonneg_left (by dsimp [W];linarith [hFmass]) (by positivity)
    _≤ε:=hβW

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
