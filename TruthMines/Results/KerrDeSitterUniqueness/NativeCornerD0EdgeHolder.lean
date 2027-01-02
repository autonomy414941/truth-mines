/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerD0NormalizedDensity
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerEdgeDensityUniform
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerReferenceTimeShift
import all TruthMines.Results.KerrDeSitterUniqueness.LocalDiskPoissonHolder

/-! # Actual signed D0-normalized edge first-jet Hölder control

The true inward affine chart has orthogonal linear part. The actual
nearby reference gauge divided by the central D0 is uniformly bounded.
Consequently the genuine signed matched-density C¹ Hölder bounds
transfer to the original translated D0-normalized fields at either edge.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Function Filter
open scoped ContDiff ENNReal NNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private def d0EdgeLinear (upper:Bool):E₂→L[ℝ]E₂:=
  microscopicEuclideanCLM.comp (((cornerNormalSign upper •
    ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)).comp euclideanPlane)

private theorem d0EdgeLinear_apply (upper:Bool)(z:E₂):
    d0EdgeLinear upper z=microscopicEuclidean (cornerNormalSign upper*z 1,z 0):=by
  change microscopicEuclideanCLM (cornerNormalSign upper*(euclideanPlane z).2,(euclideanPlane z).1)=_
  rw [microscopicEuclideanCLM_apply,euclideanPlane_apply]

private theorem d0EdgeLinear_norm (upper:Bool)(z:E₂):‖d0EdgeLinear upper z‖=‖z‖:=by
  rw [d0EdgeLinear_apply,PiLp.norm_eq_of_L2,PiLp.norm_eq_of_L2]
  simp only [Fin.sum_univ_two,microscopicEuclidean,PiLp.toLp_apply,Real.norm_eq_abs]
  congr 1
  change |cornerNormalSign upper*z 1|^2+|z 0|^2=|z 0|^2+|z 1|^2
  cases upper <;> simp [cornerNormalSign] <;> ring

private theorem d0EdgeLinear_opnorm (upper:Bool):‖d0EdgeLinear upper‖≤1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro z
  rw [d0EdgeLinear_norm,one_mul]

private def d0EdgeAffine (upper:Bool)(t:ℝ)(z:E₂):E₂:=
  d0EdgeLinear upper z+microscopicEuclidean (-cornerNormalSign upper*cornerNormalOffset upper,t)

private theorem d0EdgeAffine_coords (upper:Bool)(t:ℝ)(z:E₂):
    d0EdgeAffine upper t z=
      microscopicEuclidean (cornerNormalSign upper*(z 1-cornerNormalOffset upper),t+z 0):=by
  unfold d0EdgeAffine
  rw [d0EdgeLinear_apply]
  ext i
  fin_cases i <;> simp [microscopicEuclidean,PiLp.add_apply] <;> ring

private theorem d0EdgeAffine_dist (upper:Bool)(t:ℝ)(z y:E₂):
    dist (d0EdgeAffine upper t z) (d0EdgeAffine upper t y)=dist z y:=by
  rw [dist_eq_norm,dist_eq_norm]
  unfold d0EdgeAffine
  rw [show d0EdgeLinear upper z+microscopicEuclidean (-cornerNormalSign upper*cornerNormalOffset upper,t)-
    (d0EdgeLinear upper y+microscopicEuclidean (-cornerNormalSign upper*cornerNormalOffset upper,t))=
      d0EdgeLinear upper z-d0EdgeLinear upper y by abel,←map_sub,d0EdgeLinear_norm]

private theorem d0EdgeAffine_deriv (upper:Bool)(t:ℝ)(z:E₂):
    HasFDerivAt (d0EdgeAffine upper t) (d0EdgeLinear upper) z:=
  (d0EdgeLinear upper).hasFDerivAt.add_const _

private theorem d0EdgeAffine_chart (upper:Bool)(t:ℝ)(z:E₂):
    cornerNormalOrbit upper (euclideanPlane (d0EdgeAffine upper t z))=cornerShiftEquiv t z:=by
  rw [d0EdgeAffine_coords,cornerShiftEquiv_apply,microscopicEuclidean_plane,cornerNormalOrbit_apply]
  cases upper <;> simp [cornerNormalOffset,cornerNormalSign]

private theorem d0EdgeAffine_center (upper:Bool)(t s:ℝ):
    d0EdgeAffine upper t (microscopicEuclidean (s,cornerNormalOffset upper))=
      microscopicEuclidean (0,t+s):=by
  rw [d0EdgeAffine_coords]
  change microscopicEuclidean (cornerNormalSign upper*(cornerNormalOffset upper-cornerNormalOffset upper),t+s)=_
  rw [sub_self,mul_zero]

/-- Exact globally signed scalar matching under the actual inward
coordinate order, before any bound is used. -/
private theorem d0NormalizedDensity_edge_eq (S:Space)(T:GlobalTwist S)(left north upper:Bool)
    (r0 t m:ℝ):
    nativeCornerD0NormalizedDensity S T left north r0 t=
      fun z=>(Real.exp m/nativeCornerDensityMoment S T left north r0 t)*
        cornerNormalMatchedDensity S T left north upper r0 m (d0EdgeAffine upper t z):=by
  funext z
  unfold nativeCornerD0NormalizedDensity cornerNormalizedPull cornerNormalMatchedDensity cornerNormalDensity
  rw [d0EdgeAffine_chart]
  field_simp [Real.exp_ne_zero]

/-- Uniform true D0-normalized density values, full first derivatives
and Hölder 1/3 modulus on a fixed signed disk about each point of a
bounded time interval on the chosen actual edge. No compactness or
convergence extraction is asserted here. -/
theorem nativeCornerD0Normalized_edge_C1_Holder_uniform {Λ r0 δ B d Mmax L:ℝ}
    (hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)(hL:0≤L)(left north upper:Bool):
    ∃tmin≥2,∃r>0,∃M≥0,∃H:NNReal,
      ∀(S:Space)(T:GlobalTwist S)(t:ℝ),
      tmin≤t → S.Λ=Λ → r0≤S.μ*Real.pi/2 →
      (∀north p,p∈relativeAxisCollar north δ → |nativeAxisNormalizedTwist S T north p|≤B) →
      nativePolarNormalization S T r0 δ B d≤Mmax →
      ∀s∈Icc (-L) L,
      let c:=microscopicEuclidean (s,cornerNormalOffset upper)
      let q:=nativeCornerD0NormalizedDensity S T left north r0 t
      (∀z∈closedBall c r,|q z|≤M∧‖fderiv ℝ q z‖≤M)∧
      HolderOnWith H (1/3:NNReal) (fderiv ℝ q) (closedBall c r):=by
  obtain ⟨t0,ht0,a,ha,haR,c₀,hc₀,C,hC,H,Hedge⟩:=nativeCornerMatchedEdge_density_uniform
    hΛ hr hry hrδ hδ hδπ hB hd hMmax left north upper
  obtain ⟨t1,ht1,c₁,hc₁,C₁,hC₁,C₂,hC₂,Hmoment⟩:=nativeCornerDensityMoment_uniform_compare
    hΛ hr hry hrδ hδ hδπ hB hd hMmax left north
  obtain ⟨K,hK,Hshift⟩:=nativeCornerRetainedReference_shift_bound hL
  let scale:=Real.exp K/c₁
  have hscale:0<scale:=by dsimp [scale];positivity
  let H':NNReal:=⟨scale*(H:ℝ),by positivity⟩
  let tmin:=max (t0+L) t1
  refine ⟨tmin,ht1.trans (le_max_right _ _),a/3,by positivity,scale*C,by positivity,H',?_⟩
  intro S T t ht hS hrx hb hM s hs c q
  let t':=t+s
  let m:=nativeCornerRetainedReference S T left north r0 t'
  let m₀:=nativeCornerRetainedReference S T left north r0 t
  let D:=nativeCornerDensityMoment S T left north r0 t
  let k:=Real.exp m/D
  let u:=cornerNormalMatchedDensity S T left north upper r0 m
  let φ:=d0EdgeAffine upper t
  let P:=d0EdgeLinear upper
  let y₀:=microscopicEuclidean (0,t')
  have htt0:t0≤t':=by dsimp [tmin,t'] at *;linarith [(le_max_left (t0+L) t1).trans ht,hs.1]
  have htt1:t1≤t:=(le_max_right _ _).trans ht
  have ht2:2≤t:=ht1.trans htt1
  have ht'2:2≤t':=ht0.trans htt0
  have hDlo:c₁*Real.exp m₀≤D:=(Hmoment S T t htt1 hS hrx hb hM).1
  have hD:0<D:=(mul_pos hc₁ (Real.exp_pos _)).trans_le hDlo
  have hk:0<k:=by dsimp [k];positivity
  have hm:Real.exp m≤Real.exp K*Real.exp m₀:=by
    have Hs:=Hshift S T left north hr (by linarith [mul_pos S.μ_pos Real.pi_pos])
      (by linarith [Real.pi_pos]) t' t (by linarith [Real.pi_lt_four])
      (by linarith [Real.pi_lt_four]) (by dsimp [t'];rw [add_sub_cancel_left];exact abs_le.mpr hs)
    exact Hs.2.2
  have hkb:k≤scale:=by
    apply (div_le_iff₀ hD).mpr
    calc
      _≤Real.exp K*Real.exp m₀:=hm
      _=scale*(c₁*Real.exp m₀):=by dsimp [scale];field_simp [hc₁.ne']
      _≤scale*D:=mul_le_mul_of_nonneg_left hDlo hscale.le
  have HU:=Hedge S T t' htt0 hS hrx hb hM
  have huv:∀y∈closedBall y₀ (a/2),|u y|≤C∧‖fderiv ℝ u y‖≤C:=HU.1
  have huh:HolderOnWith H (1/3:NNReal) (fderiv ℝ u) (closedBall y₀ (a/3)):=HU.2.2
  have hφc:φ c=y₀:=d0EdgeAffine_center upper t s
  have hφ(z:E₂)(hz:z∈closedBall c (a/3)):φ z∈closedBall y₀ (a/3):=by
    rw [←hφc,mem_closedBall,d0EdgeAffine_dist]
    exact mem_closedBall.mp hz
  have hu:ContDiff ℝ ∞ u:=cornerNormalMatchedDensity_smooth _ _ _ _ _ _ _
  have hEq:q=fun z=>k*u (φ z):=d0NormalizedDensity_edge_eq S T left north upper r0 t m
  have hf(z:E₂):fderiv ℝ q z=k•((fderiv ℝ u (φ z)).comp P):=by
    rw [hEq]
    exact (((hu.differentiable (by simp) (φ z)).hasFDerivAt.comp z
      (d0EdgeAffine_deriv upper t z)).const_mul k).fderiv
  have hPN:‖P‖≤1:=d0EdgeLinear_opnorm upper
  have hPN0:0≤‖P‖:=norm_nonneg _
  have hbig(z:E₂)(hz:z∈closedBall c (a/3)):|u (φ z)|≤C∧‖fderiv ℝ u (φ z)‖≤C:=
    huv _ (closedBall_subset_closedBall (by linarith) (hφ z hz))
  refine ⟨?_,?_⟩
  · intro z hz
    have H0:=hbig z hz
    constructor
    · rw [hEq]
      change |k*u (φ z)|≤scale*C
      rw [abs_mul,abs_of_pos hk]
      exact mul_le_mul hkb H0.1 (abs_nonneg _) hscale.le
    · rw [hf,norm_smul,Real.norm_eq_abs,abs_of_pos hk]
      have hb':‖(fderiv ℝ u (φ z)).comp P‖≤C:=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          ((mul_le_of_le_one_right (norm_nonneg _) hPN).trans H0.2)
      exact mul_le_mul hkb hb' (norm_nonneg _) hscale.le
  · apply holderOnWith_of_real_bound
    intro z hz y hy
    have H0:=huh.dist_le (hφ z hz) (hφ y hy)
    change dist (fderiv ℝ u (φ z)) (fderiv ℝ u (φ y))≤(H:ℝ)*(dist (φ z) (φ y))^(1/3:ℝ) at H0
    rw [d0EdgeAffine_dist,dist_eq_norm] at H0
    change dist (fderiv ℝ q z) (fderiv ℝ q y)≤(scale*(H:ℝ))*(dist z y)^(1/3:ℝ)
    rw [dist_eq_norm,hf,hf,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hk]
    have he:((fderiv ℝ u (φ z)).comp P)-((fderiv ℝ u (φ y)).comp P)=
        (fderiv ℝ u (φ z)-fderiv ℝ u (φ y)).comp P:=by
      ext w;rfl
    rw [he]
    have hb':‖(fderiv ℝ u (φ z)-fderiv ℝ u (φ y)).comp P‖≤(H:ℝ)*(dist z y)^(1/3:ℝ):=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hPN).trans H0)
    exact (mul_le_mul hkb hb' (norm_nonneg _) hscale.le).trans_eq (by ring)

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
