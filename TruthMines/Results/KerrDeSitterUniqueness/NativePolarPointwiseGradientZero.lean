/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeAwayAxisSigmaFirstJet
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerAxisTransport
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerEscapingGeometry
public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisReflectedPotentials
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskEvenStripGeometry
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerEscapingLocalInputs
import Mathlib.Tactic

/-! # Pointwise vanishing of actual normalized gradients off the axis

In the bounded corner chart a fixed nonaxis point has a fixed
positive physical angular distance from both axes. In a translated
open-axis chart the same is true of the nonzero normal coordinate.
The already verified away-axis physical first derivative bound,
the literal coordinate gradient identities, and divergence of the
individual normalization then force pointwise zero gradients.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Filter Function
open scoped Topology ContDiff
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem normalized_norm_tendsto_zero (M a:ℕ→ℝ)
    (hM:∀n,0<M n)(hT:Tendsto M atTop atTop)
    (ha:∀n,0≤a n){C:ℝ}(hC:∀ᶠ n in atTop,a n≤C):
    Tendsto (fun n=>a n/M n) atTop (𝓝 0):=by
  have hLim:Tendsto (fun n=>C/M n) atTop (𝓝 0):=tendsto_const_nhds.div_atTop hT
  apply squeeze_zero' (Eventually.of_forall fun n=>div_nonneg (ha n) (hM n).le) _ hLim
  exact hC.mono fun n hn=>div_le_div_of_nonneg_right hn (hM n).le

private theorem cornerSigma_axis_reflection_gradient (S:Space)(left north:Bool){r0:ℝ}
    (hr:0<r0)(z:E₂):
    logCornerAxisGradient S left north r0 (angularReflect 0 z)=
      logCornerAxisGradient S left north r0 z:=by
  let f:=logCornerSigma S left north r0
  have he:f∘cornerThetaReflect 0=f:=logCornerSigma_reflect_axis S left north r0
  have h:=cornerThetaReflect_dot 0 ((logCornerSigma_smooth_reflected S left north hr).differentiable
    (by simp) (cornerThetaReflect 0 (euclideanPlane z)))
  have hz:euclideanPlane (angularReflect 0 z)=cornerThetaReflect 0 (euclideanPlane z):=rfl
  rw [he] at h
  rw [logCornerAxisGradient_native S left north hr,logCornerAxisGradient_native S left north hr,hz]
  exact congrArg Real.sqrt h.symm

private theorem axis_grad_bound_of_physical (S:Space)(p:OrbitPlane):
    nativeOpenAxisGradient S p=‖fderiv ℝ (physicalTargetScalar S S.a) (physicalPointOfOrbit S p)‖:=by
  rw [←physicalTargetPoint_ofOrbit S p,nativeOpenAxisGradient_eq_physical_fderiv]
  rw [physicalTargetPoint_ofOrbit]

private theorem corner_physical_point_off_axis (S:Space)(left north:Bool){r0:ℝ}
    (hr:0<r0)(hrx:r0≤S.μ*Real.pi/2)(hry:r0≤Real.pi/3)
    (z:E₂)(ht:-(Real.log (5/4))≤z 0)(hlo:0<z 1)(hhi:z 1<Real.pi/6):
    let r:=logCornerRadius r0 (euclideanPlane z)
    let y:=r*Real.sin (z 1)
    let δ:=y/2
    0<δ∧δ<Real.pi/2∧
      logCornerMap S.μ left north r0 (euclideanPlane z)∈Icc 0 Real.pi×ˢ Icc δ (Real.pi-δ):=by
  let r:=logCornerRadius r0 (euclideanPlane z)
  let y:=r*Real.sin (z 1)
  let x:=r*Real.cos (z 1)
  have hrp:0<r:=logCornerRadius_pos hr _
  have hR:r≤5*r0/4:=by
    change r0*Real.exp (-z 0)≤_
    have he:Real.exp (-z 0)≤5/4:=by
      rw [←Real.exp_log (by norm_num:0<(5/4:ℝ))]
      exact Real.exp_le_exp.mpr (by linarith)
    nlinarith only [mul_le_mul_of_nonneg_left he hr.le]
  have hx:0≤x:=mul_nonneg hrp.le (Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩)
  have hxR:x≤r:=by simpa [x] using mul_le_mul_of_nonneg_left (Real.cos_le_one (z 1)) hrp.le
  have hxU:x≤S.μ*Real.pi:=by linarith [hxR,hR,hrx,mul_pos S.μ_pos Real.pi_pos]
  have hyp:0<y:=mul_pos hrp (Real.sin_pos_of_pos_of_lt_pi hlo (by linarith [Real.pi_pos]))
  have hyR:y≤r:=by simpa [y] using mul_le_mul_of_nonneg_left (Real.sin_le_one (z 1)) hrp.le
  have hyU:y≤5*Real.pi/12:=by linarith
  refine ⟨by change 0<y/2;positivity,by change y/2<Real.pi/2;linarith [Real.pi_pos],?_⟩
  have hxx:0≤x/S.μ ∧ x/S.μ≤Real.pi:=
    ⟨div_nonneg hx S.μ_pos.le,(div_le_iff₀ S.μ_pos).2 (by linarith [hxU])⟩
  change (logCornerSide left+logCornerSign left*x/S.μ,logCornerSide north+logCornerSign north*y)
    ∈Icc 0 Real.pi×ˢ Icc (y/2) (Real.pi-y/2)
  cases left <;> cases north <;> simp only [logCornerSide,logCornerSign,Bool.false_eq_true,ite_false,ite_true,
    one_mul,zero_add,neg_mul,neg_div] <;> constructor <;> constructor <;> linarith [hxx.1,hxx.2,Real.pi_pos]

theorem nativeBoundedCorner_normalizedSigma_pointwise_gradient_zero
    {Λ J A r0 δ B d:ℝ}(hΛ:0<Λ)(hJ:J≠0)(hr:0<r0)(hry:r0≤Real.pi/3)
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(left north:Bool)
    (hfamily:∀n,(S n).Λ=Λ∧(T n).J=J∧(S n).horizonAreaLeft≤A∧(S n).horizonAreaRight≤A)
    (hrx:∀n,r0≤(S n).μ*Real.pi/2)
    (hM:Tendsto (nativeCornerSequenceNormalization S T r0 δ B d) atTop atTop)
    (z:E₂)(ht:-(Real.log (5/4))≤z 0)(hθ:0 < |z 1|)(hθ': |z 1| <Real.pi/6):
    Tendsto (fun n=>planarGradient (nativeCornerNormalizedSigmaFamily S T left north r0 δ B d
      (fun _=>0) n) z) atTop (𝓝 0):=by
  let zp:=microscopicEuclidean (z 0, |z 1|)
  let r:=logCornerRadius r0 (euclideanPlane zp)
  let δz:=r*Real.sin (zp 1)/2
  have hz0:zp 0=z 0:=rfl
  have hz1:zp 1=|z 1|:=rfl
  have hgeom(n:ℕ):0<δz∧δz<Real.pi/2∧
      logCornerMap (S n).μ left north r0 (euclideanPlane zp)∈Icc 0 Real.pi×ˢ Icc δz (Real.pi-δz):=
    corner_physical_point_off_axis (S n) left north hr (hrx n) hry zp (hz0 ▸ ht) (hz1 ▸ hθ) (hz1 ▸ hθ')
  obtain ⟨L,hL,H⟩:=fixedSpin_awayAxis_physical_sigma_gradient_bounds (A:=A) hΛ hJ
    (hgeom 0).1 (hgeom 0).2.1
  have G(n:ℕ):logCornerAxisGradient (S n) left north r0 zp≤r*L+1:=by
    let p:=logCornerMap (S n).μ left north r0 (euclideanPlane zp)
    have hB:= (H (S n) (T n) (hfamily n).1 (hfamily n).2.1
      (hfamily n).2.2.1 (hfamily n).2.2.2 p (hgeom n).2.2).2
    have hb:nativeOpenAxisGradient (S n) p≤L:=by rw [axis_grad_bound_of_physical];exact hB
    have H':= (logCornerAxisGradient_compare (S n) left north hr zp).1
    rw [logCornerPhysicalMap_target] at H'
    exact H'.trans (add_le_add (mul_le_mul_of_nonneg_left hb (logCornerRadius_pos hr _).le) le_rfl)
  have Gz(n:ℕ):logCornerAxisGradient (S n) left north r0 z=logCornerAxisGradient (S n) left north r0 zp:=by
    by_cases h:0≤z 1
    · have E:zp=z:=by ext i;fin_cases i;exact hz0;exact (hz1.trans (abs_of_nonneg h))
      rw [E]
    · have E:zp=angularReflect 0 z:=by
        ext i
        fin_cases i
        · exact hz0
        · change zp 1=(angularReflect 0 z) 1
          rw [hz1,abs_of_neg (lt_of_not_ge h),(angularReflect_coords 0 z).2]
          ring
      rw [E,cornerSigma_axis_reflection_gradient (S n) left north hr z]
  let M:=nativeCornerSequenceNormalization S T r0 δ B d
  have hMp(n:ℕ):0<M n:=by linarith [nativeCornerSequenceNormalization_ge_one S T r0 δ B d n]
  have hnorm(n:ℕ):‖planarGradient (nativeCornerNormalizedSigmaFamily S T left north r0 δ B d (fun _=>0) n) z‖=
    logCornerAxisGradient (S n) left north r0 z/M n:=by
    change ‖planarGradient (cornerNormalizedPull (M n) 0 (logCornerSigma (S n) left north r0)) z‖=_
    rw [cornerNormalizedPull_planarGradient_norm (hMp n) 0
      ((logCornerSigma_smooth_reflected (S n) left north hr).differentiable (by simp) _),
      logCornerAxisGradient_native (S n) left north hr]
    rw [cornerShiftEquiv_apply,euclideanPlane_apply,zero_add]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp_rw [hnorm]
  exact normalized_norm_tendsto_zero M _ hMp hM (fun n=>norm_nonneg _)
    (Eventually.of_forall fun n=>(Gz n).le.trans (G n))

def nativeOpenAxisNormalizedSigmaFamily (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(north:Bool)
    (r0 δ B d:ℝ)(a:ℕ→ℝ)(n:ℕ)(z:E₂):ℝ:=
  nativeOpenAxisReflectedSigma (S n) north (a n) z/nativeCornerSequenceNormalization S T r0 δ B d n

theorem nativeOpenAxisNormalizedSigmaFamily_smooth (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(north:Bool)
    (r0 δ B d:ℝ)(a:ℕ→ℝ)(n:ℕ):
    ContDiff ℝ ∞ (nativeOpenAxisNormalizedSigmaFamily S T north r0 δ B d a n):=
  (nativeOpenAxisReflectedSigma_smooth (S n) north (a n)).div_const _

theorem nativeOpenAxis_normalizedSigma_pointwise_gradient_zero
    {Λ J A r0 δ B d:ℝ}(hΛ:0<Λ)(hJ:J≠0)
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(north:Bool)(a:ℕ→ℝ)
    (hfamily:∀n,(S n).Λ=Λ∧(T n).J=J∧(S n).horizonAreaLeft≤A∧(S n).horizonAreaRight≤A)
    (hM:Tendsto (nativeCornerSequenceNormalization S T r0 δ B d) atTop atTop)
    (z:E₂)(hax:∀ᶠ n in atTop,a n+z 0∈Icc 0 ((S n).μ*Real.pi))
    (hθ:0 < |z 1|)(hθ': |z 1| <Real.pi/2):
    Tendsto (fun n=>planarGradient (nativeOpenAxisNormalizedSigmaFamily S T north r0 δ B d a n) z) atTop (𝓝 0):=by
  let zp:=microscopicEuclidean (z 0, |z 1|)
  let δz:= |z 1|/2
  have hδz:0<δz:=by dsimp [δz];positivity
  have hδz':δz<Real.pi/2:=by dsimp [δz];linarith [Real.pi_pos]
  obtain ⟨L,hL,H⟩:=fixedSpin_awayAxis_physical_sigma_gradient_bounds (A:=A) hΛ hJ hδz hδz'
  let f:=fun n=>nativeOpenAxisReflectedSigma (S n) north (a n)
  have hz0:zp 0=z 0:=rfl
  have hz1:zp 1=|z 1|:=rfl
  have hB:∀ᶠ n in atTop,‖fderiv ℝ (f n) zp‖≤L:=by
    filter_upwards [hax] with n hn
    let p:=nativeOpenAxisChart (S n) north (a n) zp
    have hp:p∈Icc 0 Real.pi×ˢ Icc δz (Real.pi-δz):=by
      change nativeOpenAxisChart (S n) north (a n) zp∈_
      rw [nativeOpenAxisChart_coords,hz0,hz1]
      refine ⟨⟨div_nonneg hn.1 (S n).μ_pos.le,(div_le_iff₀ (S n).μ_pos).2 (by linarith [hn.2])⟩,?_⟩
      cases north <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
        constructor <;> dsimp [δz] <;> linarith [Real.pi_pos]
    change ‖fderiv ℝ (nativeOpenAxisReflectedSigma (S n) north (a n)) zp‖≤L
    rw [nativeOpenAxisReflected_sigma_gradient,axis_grad_bound_of_physical]
    exact (H (S n) (T n) (hfamily n).1 (hfamily n).2.1 (hfamily n).2.2.1 (hfamily n).2.2.2 p hp).2
  have hEven(n:ℕ):‖fderiv ℝ (f n) z‖=‖fderiv ℝ (f n) zp‖:=by
    by_cases h:0≤z 1
    · have E:zp=z:=by ext i;fin_cases i;exact hz0;exact hz1.trans (abs_of_nonneg h)
      rw [E]
    · have E:zp=polarAffine 0 0 true z:=by
        ext i
        fin_cases i
        · change zp 0=(polarAffine 0 0 true z) 0
          rw [hz0,(polarAffine_coords 0 0 true z).1,zero_add]
        · change zp 1=(polarAffine 0 0 true z) 1
          rw [hz1,abs_of_neg (lt_of_not_ge h),(polarAffine_coords 0 0 true z).2]
          simp
      have H:=polarAffine_fderiv_norm 0 0 true
        ((nativeOpenAxisReflectedSigma_smooth (S n) north (a n)).differentiable (by simp)
          (polarAffine 0 0 true z))
      rw [nativeOpenAxisReflectedSigma_even] at H
      rw [E]
      exact H
  let M:=nativeCornerSequenceNormalization S T r0 δ B d
  have hMp(n:ℕ):0<M n:=by linarith [nativeCornerSequenceNormalization_ge_one S T r0 δ B d n]
  have hnorm(n:ℕ):‖planarGradient (nativeOpenAxisNormalizedSigmaFamily S T north r0 δ B d a n) z‖=
      ‖fderiv ℝ (f n) z‖/M n:=by
    rw [planarGradient_norm_fderiv]
    change ‖fderiv ℝ (fun w=>f n w/M n) z‖=_
    have E:(fun w=>f n w/M n)=fun w=>(M n)⁻¹*f n w:=by funext w;ring
    have hfd:DifferentiableAt ℝ (f n) z:=(nativeOpenAxisReflectedSigma_smooth (S n) north (a n)).differentiable (by simp) z
    rw [E,fderiv_const_mul hfd,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (hMp n).le),div_eq_inv_mul]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp_rw [hnorm]
  exact normalized_norm_tendsto_zero M _ hMp hM (fun n=>norm_nonneg _)
    (hB.mono fun n hn=>(hEven n).le.trans hn)

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
