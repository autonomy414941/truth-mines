/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativePositiveAngularUnitPatch
public import TruthMines.Results.KerrDeSitterUniqueness.NativeUniformFourthTwistValue
public import TruthMines.Results.KerrDeSitterUniqueness.NativePhysicalUnitWindowPotential
import Mathlib.Tactic

/-! # Actual near-axis unit meridians

Theorem D uses disks away from the horizon and half-disks at the
horizon, rescaled at the actual patch radius. The already proved axial
value and quartic twist estimates, and physical unit-window source
moment, transfer to these meridians without any absorption argument. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Metric MeasureTheory
open scoped Topology ContDiff ENNReal Pointwise
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

/-- The meridian of the unweighted unit disk (case I) or the lifted
unit ball (case H). The radial coordinate of case H is nonnegative. -/
def nearAngularUnitMeridian (i:Bool):Set E₂:=
  ball 0 1∩{z|i=true → 0≤z 0}

theorem nearAngularUnitMeridian_measurable (i:Bool):MeasurableSet (nearAngularUnitMeridian i):=by
  cases i
  · simpa [nearAngularUnitMeridian] using (measurableSet_ball : MeasurableSet (ball (0:E₂) 1))
  · simpa [nearAngularUnitMeridian] using (measurableSet_ball.inter
      (isClosed_le continuous_const (EuclideanSpace.proj (0:Fin 2)).continuous).measurableSet :
      MeasurableSet (ball (0:E₂) 1∩{z:E₂|0≤z 0}))

def nearAngularCenter (north:Bool)(d:ℝ):ℝ:=if north then d else Real.pi-d

def nearAngularXCenter (S:Space)(i right:Bool)(c:ℝ):ℝ:=
  if i then (if right then S.μ*Real.pi else 0) else c

def nearAngularPhysicalMap (S:Space)(i right north:Bool)(c d r:ℝ)(z:E₂):E₂:=
  horizonAffine (nearAngularXCenter S i right c) (nearAngularCenter north d) (i&&right) (r•z)

def nearAngularOrbitMap (S:Space)(i right north:Bool)(c d r:ℝ)(z:E₂):OrbitPlane:=
  unitPhysicalChart S i false right false c (nearAngularCenter north d) (euclideanPlane (r•z))

def nearAngularNormal (north:Bool)(d r:ℝ)(z:E₂):ℝ:=
  d+(if north then (r•z) 1 else -(r•z) 1)

theorem nearAngularOrbitMap_eq (S:Space)(i right north:Bool)(c d r:ℝ)(z:E₂):
    physicalTargetPoint S (nearAngularPhysicalMap S i right north c d r z)=
      nearAngularOrbitMap S i right north c d r z:=by
  have H:=horizonAffine_coords (nearAngularXCenter S i right c)
    (nearAngularCenter north d) (i&&right) (r•z)
  change (((nearAngularPhysicalMap S i right north c d r z) 0)/S.μ, (nearAngularPhysicalMap S i right north c d r z) 1)=_
  unfold nearAngularOrbitMap nearAngularPhysicalMap
  rw [unitPhysicalChart_coords,euclideanPlane_apply,H.1,H.2]
  cases i <;> cases right <;> simp only [nearAngularXCenter, Bool.false_eq_true, ite_false, ite_true, Bool.false_and, Bool.true_and, zero_add]
  all_goals apply Prod.ext
  all_goals dsimp
  all_goals field_simp [S.μ_pos.ne']
  all_goals ring

theorem nearAngularOrbitMap_angular (S:Space)(i right north:Bool)(c d r:ℝ)(z:E₂):
    (nearAngularOrbitMap S i right north c d r z).2=
      if north then nearAngularNormal north d r z else Real.pi-nearAngularNormal north d r z:=by
  unfold nearAngularOrbitMap nearAngularCenter nearAngularNormal
  rw [unitPhysicalChart_coords,euclideanPlane_apply]
  cases north <;> simp
  ring

theorem nearAngularNormal_bounds {d r:ℝ}(_hd:0<d)(hr:0<r)(hrd:r≤d/8)
    (north:Bool){z:E₂}(hz:z∈ball 0 1):
    d/2≤nearAngularNormal north d r z ∧ nearAngularNormal north d r z≤2*d:=by
  have hN:‖r•z‖<r:=by
    rw [norm_smul,Real.norm_of_nonneg hr.le]
    simpa using mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) hr
  have H:|(r•z) 1|<r:=
    (show |(r•z) 1|≤‖r•z‖ by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (r•z) (1:Fin 2)).trans_lt hN
  unfold nearAngularNormal
  cases north <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> constructor <;> linarith [(abs_lt.mp H).1,(abs_lt.mp H).2]

theorem nearAngularPhysicalMap_rectangle (S:Space)(i right north:Bool){c d r:ℝ}
    (_hd:0<d)(hdπ:2*d<Real.pi)(hr:0<r)(hrd:r≤d/8)
    (hH:i=true → r<S.μ*Real.pi)
    (hI:i=false → r<c ∧ c+r<S.μ*Real.pi)
    {z:E₂}(hz:z∈nearAngularUnitMeridian i):
    let P:=nearAngularPhysicalMap S i right north c d r z
    P 0∈Icc 0 (S.μ*Real.pi) ∧ P 1∈Icc 0 Real.pi ∧
      nearAngularXCenter S i right c-r≤P 0 ∧ P 0≤nearAngularXCenter S i right c+r:=by
  have hN:‖r•z‖<r:=by
    rw [norm_smul,Real.norm_of_nonneg hr.le]
    simpa using mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz.1) hr
  have HA(k:Fin 2):|(r•z) k|<r:=
    (show |(r•z) k|≤‖r•z‖ by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (r•z) k).trans_lt hN
  have h0:(r•z) 0∈Ioo (-r) r:=abs_lt.mp (HA 0)
  have H:=horizonAffine_coords (nearAngularXCenter S i right c)
    (nearAngularCenter north d) (i&&right) (r•z)
  have hy:(nearAngularPhysicalMap S i right north c d r z) 1∈Icc 0 Real.pi:=by
    unfold nearAngularPhysicalMap
    rw [H.2]
    cases north <;> simp only [nearAngularCenter,Bool.false_eq_true,ite_false,ite_true,mem_Icc] <;> constructor <;>
      linarith [(abs_lt.mp (HA 1)).1,(abs_lt.mp (HA 1)).2]
  refine ⟨?_,hy,?_,?_⟩
  · unfold nearAngularPhysicalMap
    rw [H.1]
    cases i
    · simp only [Bool.false_eq_true,ite_false,Bool.false_and,nearAngularXCenter]
      exact ⟨by linarith [hI rfl |>.1,h0.1],by linarith [hI rfl |>.2,h0.2]⟩
    · have hR:0≤(r•z) 0:=mul_nonneg hr.le (hz.2 rfl)
      cases right <;> simp only [nearAngularXCenter,Bool.false_eq_true,ite_false,ite_true,Bool.true_and,mem_Icc,zero_add] <;> constructor <;>
        linarith [hH rfl,h0.1,h0.2]
  · unfold nearAngularPhysicalMap
    rw [H.1]
    split <;> linarith [h0.1,h0.2]
  · unfold nearAngularPhysicalMap
    rw [H.1]
    split <;> linarith [h0.1,h0.2]

/-- Exact Lebesgue transfer through an affine measure-preserving map
after dilation. A larger containing measurable set is allowed. -/
theorem scaledMeridian_integral_le {r:ℝ}(hr:0<r)
    (e:E₂≃ᵐ E₂)(he:MeasurePreserving e volume volume)
    {D K:Set E₂}(hD:MeasurableSet D)(hK:MeasurableSet K)
    (F:E₂ → ℝ)(hF:∀z,0≤F z)(hI:IntegrableOn F K)
    (hmap:MapsTo (fun z=>e (r•z)) D K):
    IntegrableOn (fun z=>F (e (r•z))) D ∧
      (∫z in D,F (e (r•z)))≤(r^2)⁻¹*(∫z in K,F z):=by
  let G:=K.indicator F
  have GI:Integrable G:=hI.integrable_indicator hK
  have G0(z:E₂):0≤G z:=by by_cases h:z∈K <;> simp [G,h,hF]
  have Ge:Integrable (G∘e):=(he.integrable_comp_emb e.measurableEmbedding).2 GI
  have Gs:Integrable (fun z=>G (e (r•z))):=Ge.comp_smul hr.ne'
  have Eq:EqOn (fun z=>G (e (r•z))) (fun z=>F (e (r•z))) D:=by
    intro z hz;exact indicator_of_mem (hmap hz) _
  refine ⟨Gs.integrableOn.congr_fun Eq hD,?_⟩
  rw [←setIntegral_congr_fun hD Eq]
  calc
    _≤∫z:E₂,G (e (r•z)):=setIntegral_le_integral Gs (Eventually.of_forall fun z=>G0 _)
    _=(r^2)⁻¹*∫z:E₂,(G∘e) z:=by
      have H:=Measure.integral_comp_smul_of_nonneg volume (G∘e) r (hR:=hr.le)
      rw [show Module.finrank ℝ E₂=2 by simp,smul_eq_mul] at H
      exact H
    _=_:=by
      change (r^2)⁻¹*(∫z:E₂,G (e z))=_
      rw [he.integral_comp e.measurableEmbedding G]
      unfold G;rw [integral_indicator hK]

/-- Uniform actual source moment on the rescaled flat unit meridian,
using only the verified clipped physical unit-window bound. -/
theorem fixedSpin_nearAngular_potential_moment {Λ J A:ℝ}(hΛ:0<Λ)(hJ:J≠0):
    ∃N≥0,∀(S:Space)(T:GlobalTwist S),S.Λ=Λ → T.J=J →
      S.horizonAreaLeft≤A → S.horizonAreaRight≤A → ∀i right north:Bool,∀c d r:ℝ,
      0<d → d≤1/8 → 0<r → r≤d/8 →
      (i=true → r<S.μ*Real.pi) → (i=false → r<c ∧ c+r<S.μ*Real.pi) →
      let Q:=fun z=>r^2*(2*S.Λ*Real.exp (2*S.a (nearAngularOrbitMap S i right north c d r z)))
      IntegrableOn (fun z=>|Q z|^(3/2:ℝ)) (nearAngularUnitMeridian i) ∧
      (∫z in nearAngularUnitMeridian i,|Q z|^(3/2:ℝ))≤N:=by
  obtain ⟨N,hN,H⟩:=fixedSpin_physical_full_unit_potential_moment (A:=A) hΛ hJ
  refine ⟨N,hN,?_⟩
  intro S T hS hT hL hR i right north c d r hd hd8 hr hrd hH hI Q
  let x₀:=nearAngularXCenter S i right c-r
  let e:=horizonAffineEquiv (nearAngularXCenter S i right c) (nearAngularCenter north d) (i&&right)
  let K:=physicalFullUnitWindow S x₀
  let D:=nearAngularUnitMeridian i
  let F:=fun z=>|physicalUnitPotential S z|^(3/2:ℝ)
  have hK:MeasurableSet K:=by unfold K physicalFullUnitWindow; exact (cornerPackedRect_compact _ _ _ _).measurableSet
  have hmap:MapsTo (fun z=>e (r•z)) D K:=by
    intro z hz
    have H:=nearAngularPhysicalMap_rectangle S i right north hd (by linarith [Real.pi_gt_three]) hr hrd hH hI hz
    change e (r•z) 0∈Icc (max x₀ 0) (min (x₀+1) (S.μ*Real.pi))  ∧  e (r•z) 1∈Icc 0 Real.pi
    exact ⟨⟨max_le H.2.2.1 H.1.1,le_min (H.2.2.2.trans (by dsimp [x₀];linarith)) H.1.2⟩,H.2.1⟩
  have HF:=H S T hS hT hL hR x₀
  obtain ⟨HI,HB⟩:=scaledMeridian_integral_le hr e (horizonAffine_preserving _ _ _)
    (nearAngularUnitMeridian_measurable i) hK F (fun z=>Real.rpow_nonneg (abs_nonneg _) _) HF.1 hmap
  have Eq(z:E₂):|Q z|^(3/2:ℝ)=r^3*F (e (r•z)):=by
    have E:physicalTargetPoint S (e (r•z))=nearAngularOrbitMap S i right north c d r z:=
      nearAngularOrbitMap_eq S i right north c d r z
    unfold Q F physicalUnitPotential
    rw [E,abs_mul,abs_of_nonneg (sq_nonneg r),Real.mul_rpow (sq_nonneg r) (abs_nonneg _)]
    have R:(r^2)^(3/2:ℝ)=r^3:=by rw [←Real.rpow_natCast,←Real.rpow_mul hr.le]; norm_num
    rw [R]
  rw [show (fun z=>|Q z|^(3/2:ℝ))=fun z=>r^3*F (e (r•z)) from funext Eq]
  refine ⟨HI.const_mul _,?_⟩
  rw [integral_const_mul]
  calc
    _≤r^3*((r^2)⁻¹*(∫z in K,F z)):=mul_le_mul_of_nonneg_left HB (by positivity)
    _=r*(∫z in K,F z):=by field_simp [hr.ne']
    _≤r*N:=mul_le_mul_of_nonneg_left HF.2.1 hr.le
    _≤N:=by nlinarith

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
