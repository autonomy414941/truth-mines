/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualTranslatedMinimumMeridian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Tactic

/-! The actual transverse area coordinate of the attained smooth
minimum meridian. Its normalized cumulative area is minus cosine,
not a new independent coordinate. The physical meridional metric,
positive lapse profile and original signed twist are transported by
the true inverse. At the poles the area coordinate is singular:
only the genuine one-sided derivatives of the squared axial profile
are asserted here. No higher endpoint extension or product ODE is
assumed or concluded. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Filter Metric Function MeasureTheory
open scoped Topology ContDiff Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def transverseAreaCoordinate (t:ℝ):ℝ:= -Real.cos (Real.pi*t)

def transverseAreaInverse (z:ℝ):ℝ:=Real.arccos (-z)/Real.pi

theorem transverseAreaCoordinate_derivative (t:ℝ):
    HasDerivAt transverseAreaCoordinate (Real.pi*Real.sin (Real.pi*t)) t:=by
  convert ((((hasDerivAt_id t).const_mul Real.pi).cos).neg) using 1
  · rfl
  · simp
    ring

theorem transverseAreaCoordinate_inverse {z:ℝ}(hz:z∈Icc (-1:ℝ) 1):
    transverseAreaCoordinate (transverseAreaInverse z)=z:=by
  unfold transverseAreaCoordinate transverseAreaInverse
  rw [show Real.pi*(Real.arccos (-z)/Real.pi)=Real.arccos (-z) by field_simp [Real.pi_ne_zero],
    Real.cos_arccos (by linarith [hz.2]) (by linarith [hz.1]),neg_neg]

theorem transverseAreaInverse_coordinate {t:ℝ}(ht:t∈Icc (0:ℝ) 1):
    transverseAreaInverse (transverseAreaCoordinate t)=t:=by
  unfold transverseAreaInverse transverseAreaCoordinate
  rw [neg_neg,Real.arccos_cos (mul_nonneg Real.pi_pos.le ht.1)
    (by nlinarith [mul_le_mul_of_nonneg_left ht.2 Real.pi_pos.le])]
  field_simp [Real.pi_ne_zero]

theorem transverseAreaInverse_closed (z:ℝ):transverseAreaInverse z∈Icc (0:ℝ) 1:=by
  exact ⟨div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
    (div_le_iff₀ Real.pi_pos).2 (by simpa using Real.arccos_le_pi (-z))⟩

theorem transverseAreaInverse_interior {z:ℝ}(hz:z∈Ioo (-1:ℝ) 1):
    transverseAreaInverse z∈Ioo (0:ℝ) 1:=by
  exact ⟨div_pos (Real.arccos_pos.mpr (by linarith [hz.1])) Real.pi_pos,
    (div_lt_iff₀ Real.pi_pos).2 (by simpa using Real.arccos_lt_pi.mpr (show -1 < -z by linarith [hz.2]))⟩

@[simp] theorem transverseAreaInverse_neg_one:transverseAreaInverse (-1)=0:=by
  simp [transverseAreaInverse]

@[simp] theorem transverseAreaInverse_one:transverseAreaInverse 1=1:=by
  simp [transverseAreaInverse,Real.pi_ne_zero]

theorem transverseAreaInverse_continuous:Continuous transverseAreaInverse:=
  (Real.continuous_arccos.comp continuous_neg).div_const _

theorem transverseAreaInverse_smoothAt {z:ℝ}(hz:z∈Ioo (-1:ℝ) 1):
    ContDiffAt ℝ ∞ transverseAreaInverse z:=by
  exact ((Real.contDiffAt_arccos (show -z≠ -1 by linarith [hz.2])
    (show -z≠1 by linarith [hz.1])).comp z contDiffAt_id.neg).div_const _

theorem transverseAreaInverse_derivative_product {z:ℝ}(hz:z∈Ioo (-1:ℝ) 1):
    (Real.pi*Real.sin (Real.pi*transverseAreaInverse z))*deriv transverseAreaInverse z=1:=by
  have hs:=transverseAreaInverse_smoothAt hz
  have E:transverseAreaCoordinate∘transverseAreaInverse=ᶠ[𝓝 z] id:=by
    filter_upwards [isOpen_Ioo.mem_nhds hz] with w hw
    exact transverseAreaCoordinate_inverse (Ioo_subset_Icc_self hw)
  have H:= (transverseAreaCoordinate_derivative (transverseAreaInverse z)).comp z
    ((hs.differentiableAt (by simp)).hasDerivAt)
  exact (H.congr_of_eventuallyEq E.symm).unique (hasDerivAt_id z)

namespace ActualTranslatedCylinderMinimumMeridian
variable {η Λ J a0 A δ:ℝ}(M:ActualTranslatedCylinderMinimumMeridian η Λ J a0 A)

/-- Actual squared area radius: the minimizing sphere's area is
2 pi times its meridian's weighted length. -/
def splitR2:ℝ:=M.D/2

theorem splitR2_pos:0<M.splitR2:=div_pos M.D_pos (by norm_num)

def meridianProfile (i:Fin 4)(t:ℝ):ℝ:=M.v i (microscopicEuclidean (M.β t))

def meridianAxial (t:ℝ):ℝ:=translatedCylinderAxial M.v (microscopicEuclidean (M.β t))

def meridianSigma (t:ℝ):ℝ:=M.meridianProfile 2 t

/-- True spatial meridional arclength per unit parameter. -/
def meridianSpatialSpeed (t:ℝ):ℝ:=
  Real.exp (M.meridianSigma t)*Real.sqrt ((deriv M.β t).1^2+(deriv M.β t).2^2)

def splitPoint (z:ℝ):OrbitPlane:=M.β (transverseAreaInverse z)

def splitAlpha (z:ℝ):ℝ:=M.meridianProfile 0 (transverseAreaInverse z)

def splitF (z:ℝ):ℝ:=(M.meridianAxial (transverseAreaInverse z))^2/M.splitR2

/-- The twist sign agrees with the actual comparison fields and the
cold classification theorem: it is minus the physical twist. -/
def splitY (z:ℝ):ℝ:= -translatedCylinderTwist J M.v (microscopicEuclidean (M.splitPoint z))

private theorem meridianPoint_principal {t:ℝ}(ht:t∈Icc (0:ℝ) 1):
    microscopicEuclidean (M.β t)∈translatedCylinderPrincipal:=(M.β_image ht).2

private theorem meridianPoint_signed (hη:0<η){t:ℝ}(ht:t∈Icc (0:ℝ) 1):
    microscopicEuclidean (M.β t)∈nativeCornerStrip (-η) (Real.pi+η):=by
  have H:=M.meridianPoint_principal ht
  exact ⟨by linarith [H.1],by linarith [H.2]⟩

theorem meridianProfile_smoothAt (hη:0<η)(i:Fin 4){t:ℝ}(ht:t∈Icc (0:ℝ) 1):
    ContDiffAt ℝ ∞ (M.meridianProfile i) t:=
  (M.member.1 i |>.contDiffAt ((nativeCornerStrip_open _ _).mem_nhds (M.meridianPoint_signed hη ht))).comp t
    (microscopicEuclidean_smooth.contDiffAt.comp t (M.β_smooth t ht))

theorem meridianAxial_smoothAt (hη:0<η){t:ℝ}(ht:t∈Icc (0:ℝ) 1):
    ContDiffAt ℝ ∞ M.meridianAxial t:=by
  change ContDiffAt ℝ ∞ (fun t=>M.meridianProfile 1 t*Real.sin (M.β t).2) t
  exact (M.meridianProfile_smoothAt hη 1 ht).mul (M.β_smooth t ht).snd.sin

theorem meridianProfile_positive (i:Fin 4)(hi:i=0∨i=1){t:ℝ}(ht:t∈Icc (0:ℝ) 1):
    0<M.meridianProfile i t:=by
  let p:=microscopicEuclidean (M.β t)
  obtain ⟨m,hm,H⟩:=M.member.2.1 {p} isCompact_singleton
    (singleton_subset_iff.mpr (M.meridianPoint_principal ht))
  rcases hi with rfl|rfl
  · exact hm.trans_le (H p (mem_singleton _)).1
  · exact hm.trans_le (H p (mem_singleton _)).2

theorem meridianAxial_pos {t:ℝ}(ht:t∈Ioo (0:ℝ) 1):0<M.meridianAxial t:=by
  change 0<M.meridianProfile 1 t*Real.sin (M.β t).2
  exact mul_pos (M.meridianProfile_positive 1 (Or.inr rfl) (Ioo_subset_Icc_self ht))
    (Real.sin_pos_of_pos_of_lt_pi (M.β_principal ht).2.1 (M.β_principal ht).2.2)

theorem meridianAxial_poles:M.meridianAxial 0=0∧M.meridianAxial 1=0:=by
  constructor
  · change M.meridianProfile 1 0*Real.sin (M.β 0).2=0
    rw [M.β_zero]
    simp
  · change M.meridianProfile 1 1*Real.sin (M.β 1).2=0
    rw [M.β_one]
    simp

private theorem meridianVelocity_sq_pos {t:ℝ}(ht:t∈Icc (0:ℝ) 1):
    0<(deriv M.β t).1^2+(deriv M.β t).2^2:=by
  have hn:=M.β_regular t ht
  by_contra! h
  have h0:(deriv M.β t).1=0:=by nlinarith [sq_nonneg (deriv M.β t).1,sq_nonneg (deriv M.β t).2]
  have h1:(deriv M.β t).2=0:=by nlinarith [sq_nonneg (deriv M.β t).1,sq_nonneg (deriv M.β t).2]
  exact hn (Prod.ext h0 h1)

theorem meridianSpatialSpeed_pos {t:ℝ}(ht:t∈Icc (0:ℝ) 1):0<M.meridianSpatialSpeed t:=
  mul_pos (Real.exp_pos _) (Real.sqrt_pos.2 (M.meridianVelocity_sq_pos ht))

theorem meridianSpatialSpeed_smoothAt (hη:0<η){t:ℝ}(ht:t∈Icc (0:ℝ) 1):
    ContDiffAt ℝ ∞ M.meridianSpatialSpeed t:=by
  unfold meridianSpatialSpeed meridianSigma
  have h:ContDiffAt ℝ ∞ (deriv M.β) t:=(M.β_smooth t ht).derivWithin (by simp)
  exact (M.meridianProfile_smoothAt hη 2 ht).exp.mul
    (((h.fst.pow 2).add (h.snd.pow 2)).sqrt (M.meridianVelocity_sq_pos ht).ne')

private theorem meridianSpatialSpeed_sq (t:ℝ):
    M.meridianSpatialSpeed t^2=
      Real.exp (2*M.meridianSigma t)*((deriv M.β t).1^2+(deriv M.β t).2^2):=by
  unfold meridianSpatialSpeed
  rw [mul_pow,Real.sq_sqrt (by positivity),←Real.exp_nat_mul]
  norm_num

private theorem meridianTime_eq (t:ℝ):
    (Real.sqrt M.D*Real.sin ((Real.pi/2)*t))^2=
      M.splitR2*(1+transverseAreaCoordinate t):=by
  unfold splitR2 transverseAreaCoordinate
  rw [mul_pow,Real.sq_sqrt M.D_pos.le,show Real.pi*t=2*((Real.pi/2)*t) by ring,Real.cos_two_mul]
  have H:=Real.sin_sq_add_cos_sq ((Real.pi/2)*t)
  have E:=congrArg (fun x:ℝ=>M.D*x) H
  nlinarith only [E]

/-- The actual weighted arclength derivative of the smooth original
meridian, including the zero speed at its poles. -/
theorem meridian_area_speed
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<(δ:ℝ))(hδπ:δ<Real.pi/2)
    (hη:0<η)(hηπ:η≤Real.pi)(ha0:0≤a0)
    {t:ℝ}(ht:t∈Icc (0:ℝ) 1):
    M.meridianAxial t*M.meridianSpatialSpeed t=
      M.splitR2*(Real.pi*Real.sin (Real.pi*t)):=by
  by_cases h0:t=0
  · subst t
    simp [M.meridianAxial_poles.1]
  by_cases h1:t=1
  · subst t
    simp [M.meridianAxial_poles.2]
  have ti:t∈Ioo (0:ℝ) 1:=⟨lt_of_le_of_ne ht.1 (Ne.symm h0),lt_of_le_of_ne ht.2 h1⟩
  let F:=translatedCylinderComparisonFields J M.v
  let g:=fun t:ℝ=>M.splitR2*(1+transverseAreaCoordinate t)
  have dg(s:ℝ):HasDerivAt g (M.splitR2*(Real.pi*Real.sin (Real.pi*s))) s:=
    ((transverseAreaCoordinate_derivative s).const_add 1).const_mul M.splitR2
  have gp:0<M.splitR2*(Real.pi*Real.sin (Real.pi*t)):=by
    exact mul_pos M.splitR2_pos (mul_pos Real.pi_pos (Real.sin_pos_of_pos_of_lt_pi
      (mul_pos Real.pi_pos ti.1) (by nlinarith [mul_lt_mul_of_pos_left ti.2 Real.pi_pos])))
  have gi(s:ℝ)(hs:s∈Ioo 0 1):g s∈Ioo 0 M.D:=by
    have H:=mul_pos Real.pi_pos hs.1
    have H':Real.pi*s<Real.pi:=by nlinarith [mul_lt_mul_of_pos_left hs.2 Real.pi_pos]
    have H0:=Real.strictAntiOn_cos ⟨le_rfl,Real.pi_pos.le⟩ ⟨H.le,H'.le⟩ H
    have H1:=Real.strictAntiOn_cos ⟨H.le,H'.le⟩ ⟨Real.pi_pos.le,le_rfl⟩ H'
    rw [Real.cos_zero] at H0
    rw [Real.cos_pi] at H1
    change 0<M.splitR2*(1-Real.cos (Real.pi*s))∧M.splitR2*(1-Real.cos (Real.pi*s))<M.D
    constructor
    · exact mul_pos M.splitR2_pos (by linarith)
    · have E:=mul_lt_mul_of_pos_left (show 1-Real.cos (Real.pi*s)<2 by linarith) M.splitR2_pos
      unfold splitR2 at E ⊢
      linarith only [E]
  have he:M.β=ᶠ[𝓝 t] fun s=>M.γ (g s):=by
    filter_upwards [isOpen_Ioo.mem_nhds ti] with s hs
    rw [M.β_reparam s hs,M.meridianTime_eq]
  obtain ⟨_,href,_⟩:=actualTranslatedCylinderLimitFamily_boundary hΛ hJ hδ hδπ hη hηπ ha0 M.member
  obtain ⟨As,_,_,_,_,hk⟩:=translatedCylinder_geometry_regular (J:=J) hη hηπ M.member.1 M.member.2.1 href
  have hF:ContinuousOn (completionDensity F) infiniteAreaStrip:=by
    have hP:infiniteAreaStrip⊆translatedCylinderOrbitStrip η:=by
      intro p hp
      exact ⟨mem_univ _,⟨by linarith [hp.2.1],by linarith [hp.2.2]⟩⟩
    have C:ContinuousOn (fun p:OrbitPlane=>Real.sin p.2*translatedCylinderAreaFactor M.v p) infiniteAreaStrip:=
      (Real.continuous_sin.comp continuous_snd).continuousOn.mul (As.continuousOn.mono hP)
    change ContinuousOn (completionDensity (translatedCylinderComparisonFields J M.v)) infiniteAreaStrip
    rw [translatedCylinder_completionDensity_factor]
    exact C
  have H:=infiniteAreaStrip_isometric_regular M.c_pos F hF
    (fun p hp=>(M.density_bounds p hp).1) hk M.γ M.γ_principal M.γ_isometric (gi t ti)
  have hq:0<F.axial (M.γ (g t)):=by
    have hp:=M.γ_principal (gi t ti)
    have hd:0<completionDensity F (M.γ (g t)):=(mul_pos M.c_pos
      (Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2)).trans_le
      (M.density_bounds _ ⟨hp.1,Ioo_subset_Icc_self hp.2⟩).1
    exact pos_of_mul_pos_left hd (Real.exp_pos _).le
  have S:=areaSpeed_sq 1 F hq (deriv M.γ (g t))
  rw [H.2.1] at S
  have hS:areaSpeed 1 F (M.γ (g t)) (deriv M.γ (g t))=1:=by
    nlinarith only [S,areaSpeed_nonneg 1 F (M.γ (g t)) (deriv M.γ (g t))]
  have dβ:=(((H.1.differentiableAt (by simp)).hasDerivAt.scomp t (dg t)).congr_of_eventuallyEq he).deriv
  have hB:areaSpeed 1 F (M.β t) (deriv M.β t)=M.splitR2*(Real.pi*Real.sin (Real.pi*t)):=by
    rw [he.self_of_nhds,dβ]
    let m:=M.splitR2*(Real.pi*Real.sin (Real.pi*t))
    let v:=deriv M.γ (g t)
    change areaSpeed 1 F (M.γ (g t)) (m•v)=m
    have e:areaSpeed 1 F (M.γ (g t)) (m•v)=m*areaSpeed 1 F (M.γ (g t)) v:=by
      unfold areaSpeed
      have L:(1*(m•v).1)^2+(m•v).2^2=m^2*((1*v.1)^2+v.2^2):=by
        simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul];ring
      rw [L,Real.sqrt_mul (sq_nonneg m),Real.sqrt_sq gp.le]
      ring
    rw [e,hS,mul_one]
  have hPos:0<M.meridianAxial t:=M.meridianAxial_pos ti
  change |M.meridianAxial t*Real.exp (M.meridianSigma t)| *
    Real.sqrt ((1*(deriv M.β t).1)^2+(deriv M.β t).2^2)=_ at hB
  rw [abs_of_pos (mul_pos hPos (Real.exp_pos _)),one_mul] at hB
  unfold meridianSpatialSpeed
  rw [←mul_assoc]
  exact hB

/-- The true forward normalized cumulative area coordinate. -/
theorem transverse_coordinate_actual
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<(δ:ℝ))(hδπ:δ<Real.pi/2)
    (hη:0<η)(hηπ:η≤Real.pi)(ha0:0≤a0)
    {t:ℝ}(ht:t∈Icc (0:ℝ) 1):
    (-1:ℝ)+(∫s in (0:ℝ)..t,M.meridianAxial s*M.meridianSpatialSpeed s)/M.splitR2=
      transverseAreaCoordinate t:=by
  have E:∀s∈uIcc (0:ℝ) t,M.meridianAxial s*M.meridianSpatialSpeed s=
      M.splitR2*(Real.pi*Real.sin (Real.pi*s)):=by
    rw [uIcc_of_le ht.1]
    intro s hs
    exact M.meridian_area_speed hΛ hJ hδ hδπ hη hηπ ha0 ⟨hs.1,hs.2.trans ht.2⟩
  rw [intervalIntegral.integral_congr E,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _=>transverseAreaCoordinate_derivative s)
      (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).const_mul Real.pi).intervalIntegrable _ _)]
  have z0:transverseAreaCoordinate 0=-1:=by simp [transverseAreaCoordinate]
  rw [z0]
  field_simp [M.splitR2_pos.ne']
  ring

theorem splitPoint_smoothAt {z:ℝ}(hz:z∈Ioo (-1:ℝ) 1):
    ContDiffAt ℝ ∞ M.splitPoint z:=
  (M.β_smooth _ (transverseAreaInverse_closed z)).comp z (transverseAreaInverse_smoothAt hz)

theorem splitAlpha_positive (z:ℝ):0<M.splitAlpha z:=
  M.meridianProfile_positive 0 (Or.inl rfl) (transverseAreaInverse_closed z)

theorem splitF_pos {z:ℝ}(hz:z∈Ioo (-1:ℝ) 1):0<M.splitF z:=
  div_pos (sq_pos_of_pos (M.meridianAxial_pos (transverseAreaInverse_interior hz))) M.splitR2_pos

theorem splitAlpha_smoothAt (hη:0<η){z:ℝ}(hz:z∈Ioo (-1:ℝ) 1):
    ContDiffAt ℝ ∞ M.splitAlpha z:=
  (M.meridianProfile_smoothAt hη 0 (transverseAreaInverse_closed z)).comp z
    (transverseAreaInverse_smoothAt hz)

theorem splitF_smoothAt (hη:0<η){z:ℝ}(hz:z∈Ioo (-1:ℝ) 1):ContDiffAt ℝ ∞ M.splitF z:=
  (((M.meridianAxial_smoothAt hη (transverseAreaInverse_closed z)).comp z
    (transverseAreaInverse_smoothAt hz)).pow 2).div_const _

theorem splitY_smoothAt (hη:0<η){z:ℝ}(hz:z∈Ioo (-1:ℝ) 1):ContDiffAt ℝ ∞ M.splitY z:=by
  let p:=microscopicEuclidean (M.splitPoint z)
  have hp:p∈nativeCornerStrip (-η) (Real.pi+η):=M.meridianPoint_signed hη (transverseAreaInverse_closed z)
  have hs:ContDiffAt ℝ ∞ (translatedCylinderTwist J M.v) p:=by
    unfold translatedCylinderTwist
    have hs:ContDiff ℝ ∞ (fun z:E₂=>Real.sin (z 1)^4):=by
      have h:ContDiff ℝ ∞ (fun z:E₂=>z 1):=by
        change ContDiff ℝ ∞ (fun z:E₂=>(euclideanPlane z).2)
        exact euclideanPlane.contDiff.snd
      exact h.sin.pow 4
    have hR:ContDiff ℝ ∞ (fun z:E₂=>referenceTwist J (euclideanPlane z)):=
      (referenceTwist_smooth J).comp euclideanPlane.contDiff
    exact hR.contDiffAt.add (hs.contDiffAt.mul
      (M.member.1 3 |>.contDiffAt ((nativeCornerStrip_open _ _).mem_nhds hp)))
  exact (hs.comp z (microscopicEuclidean_smooth.contDiffAt.comp z (M.splitPoint_smoothAt hz))).neg

theorem splitF_pole_values:M.splitF (-1)=0∧M.splitF 1=0:=by
  simp [splitF,M.meridianAxial_poles.1,M.meridianAxial_poles.2]

theorem splitY_pole_values:M.splitY (-1)=4*J∧M.splitY 1= -4*J:=by
  unfold splitY splitPoint
  rw [transverseAreaInverse_neg_one,transverseAreaInverse_one,M.β_zero,M.β_one,
    (translatedCylinderTwist_axes J M.v M.x₀).1,(translatedCylinderTwist_axes J M.v M.x₁).2]
  constructor <;> ring

theorem splitY_jump:M.splitY 1-M.splitY (-1)= -8*J:=by
  rw [M.splitY_pole_values.1,M.splitY_pole_values.2]
  ring

private theorem splitJacobian_relation
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<(δ:ℝ))(hδπ:δ<Real.pi/2)
    (hη:0<η)(hηπ:η≤Real.pi)(ha0:0≤a0)
    {z:ℝ}(hz:z∈Ioo (-1:ℝ) 1):
    M.meridianAxial (transverseAreaInverse z)*M.meridianSpatialSpeed (transverseAreaInverse z)*
      deriv transverseAreaInverse z=M.splitR2:=by
  rw [M.meridian_area_speed hΛ hJ hδ hδπ hη hηπ ha0 (transverseAreaInverse_closed z),
    mul_assoc,transverseAreaInverse_derivative_product hz,mul_one]

/-- Actual derivative of the squared axial profile, valid only in
the nondegenerate interior area coordinate. -/
theorem splitF_derivative
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<(δ:ℝ))(hδπ:δ<Real.pi/2)
    (hη:0<η)(hηπ:η≤Real.pi)(ha0:0≤a0)
    {z:ℝ}(hz:z∈Ioo (-1:ℝ) 1):
    HasDerivAt M.splitF (2*deriv M.meridianAxial (transverseAreaInverse z)/
      M.meridianSpatialSpeed (transverseAreaInverse z)) z:=by
  let t:=transverseAreaInverse z
  have hD:=(((M.meridianAxial_smoothAt hη (transverseAreaInverse_closed z)).differentiableAt
    (by simp)).hasDerivAt.comp z ((transverseAreaInverse_smoothAt hz).differentiableAt (by simp)).hasDerivAt).pow 2
  have H:=hD.div_const M.splitR2
  have hR:=M.splitJacobian_relation hΛ hJ hδ hδπ hη hηπ ha0 hz
  have E:2*M.meridianAxial t*(deriv M.meridianAxial t*deriv transverseAreaInverse z)/M.splitR2=
      2*deriv M.meridianAxial t/M.meridianSpatialSpeed t:=by
    have hs:0<M.meridianSpatialSpeed t:=M.meridianSpatialSpeed_pos (transverseAreaInverse_closed z)
    apply (div_eq_div_iff M.splitR2_pos.ne' hs.ne').2
    change M.meridianAxial t*M.meridianSpatialSpeed t*deriv transverseAreaInverse z=M.splitR2 at hR
    linear_combination (2*deriv M.meridianAxial t)*hR
  have H':HasDerivAt M.splitF (2*M.meridianAxial t*(deriv M.meridianAxial t*deriv transverseAreaInverse z)/M.splitR2) z:=by
    change HasDerivAt (fun x:ℝ=>(M.meridianAxial (transverseAreaInverse x))^2/M.splitR2)
      (2*M.meridianAxial t*(deriv M.meridianAxial t*deriv transverseAreaInverse z)/M.splitR2) z
    simpa [Function.comp_def,t] using H
  rw [E] at H'
  exact H'

/-- Literal induced meridional metric in the interior area
coordinate, with angular coefficient R2*f. -/
theorem splitPoint_metric
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<(δ:ℝ))(hδπ:δ<Real.pi/2)
    (hη:0<η)(hηπ:η≤Real.pi)(ha0:0≤a0)
    {z:ℝ}(hz:z∈Ioo (-1:ℝ) 1):
    conformalAreaPair 1 (M.v 2∘microscopicEuclidean) (M.splitPoint z)
      (deriv M.splitPoint z) (deriv M.splitPoint z)=M.splitR2/M.splitF z∧
    (translatedCylinderAxial M.v (microscopicEuclidean (M.splitPoint z)))^2=M.splitR2*M.splitF z:=by
  let t:=transverseAreaInverse z
  have hr:0<M.meridianAxial t:=M.meridianAxial_pos (transverseAreaInverse_interior hz)
  have H:=M.splitJacobian_relation hΛ hJ hδ hδπ hη hηπ ha0 hz
  have db:deriv M.splitPoint z=deriv transverseAreaInverse z • deriv M.β t:=
    (((M.β_smooth _ (transverseAreaInverse_closed z)).differentiableAt (by simp)).hasDerivAt.scomp z
      ((transverseAreaInverse_smoothAt hz).differentiableAt (by simp)).hasDerivAt).deriv
  have hS:M.meridianSpatialSpeed t^2*(deriv transverseAreaInverse z)^2=
      M.splitR2^2/(M.meridianAxial t)^2:=by
    apply (eq_div_iff (pow_ne_zero 2 hr.ne')).2
    have E:=congrArg (fun a:ℝ=>a^2) H
    change (M.meridianAxial t*M.meridianSpatialSpeed t*deriv transverseAreaInverse z)^2=M.splitR2^2 at E
    linear_combination E
  constructor
  · rw [db,show conformalAreaPair 1 (M.v 2∘microscopicEuclidean) (M.splitPoint z)
      (deriv transverseAreaInverse z • deriv M.β t) (deriv transverseAreaInverse z • deriv M.β t)=
      M.meridianSpatialSpeed t^2*(deriv transverseAreaInverse z)^2 by
        rw [M.meridianSpatialSpeed_sq]
        simp [conformalAreaPair,meridianSigma,meridianProfile,splitPoint,t]
        ring]
    rw [hS]
    change M.splitR2^2/(M.meridianAxial t)^2=M.splitR2/((M.meridianAxial t)^2/M.splitR2)
    field_simp [M.splitR2_pos.ne',hr.ne']
  · change (M.meridianAxial t)^2=M.splitR2*((M.meridianAxial t)^2/M.splitR2)
    field_simp [M.splitR2_pos.ne']

private def splitSlope (z:ℝ):ℝ:=
  2*deriv M.meridianAxial (transverseAreaInverse z)/M.meridianSpatialSpeed (transverseAreaInverse z)

private theorem splitSlope_continuousAt (hη:0<η)(z:ℝ):ContinuousAt M.splitSlope z:=by
  have ht:=transverseAreaInverse_closed z
  have hD:ContinuousAt (deriv M.meridianAxial) (transverseAreaInverse z):=
    ((M.meridianAxial_smoothAt hη ht).derivWithin (m:=∞) (by simp)).continuousAt
  exact (((hD.const_mul 2).div (M.meridianSpatialSpeed_smoothAt hη ht).continuousAt
    (M.meridianSpatialSpeed_pos ht).ne').comp transverseAreaInverse_continuous.continuousAt)

private theorem meridianAxial_derivative_poles (hη:0<η):
    deriv M.meridianAxial 0=M.meridianProfile 1 0*(deriv M.β 0).2∧
    deriv M.meridianAxial 1= -(M.meridianProfile 1 1*(deriv M.β 1).2):=by
  have H(t:ℝ)(ht:t∈Icc (0:ℝ) 1):HasDerivAt M.meridianAxial
      (deriv (M.meridianProfile 1) t*Real.sin (M.β t).2+
        M.meridianProfile 1 t*(Real.cos (M.β t).2*(deriv M.β t).2)) t:=by
    have dy:HasDerivAt (fun t=>(M.β t).2) (deriv M.β t).2 t:=
      ((M.β_smooth t ht).differentiableAt (by simp)).hasDerivAt.snd
    exact ((M.meridianProfile_smoothAt hη 1 ht).differentiableAt (by simp)).hasDerivAt.mul dy.sin
  constructor
  · rw [(H 0 (by norm_num)).deriv,M.β_zero]
    simp
  · rw [(H 1 (by norm_num)).deriv,M.β_one]
    simp

private theorem splitSlope_poles
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<(δ:ℝ))(hδπ:δ<Real.pi/2)
    (hη:0<η)(hηπ:η≤Real.pi)(ha0:0≤a0):
    M.splitSlope (-1)=2∧M.splitSlope 1= -2:=by
  obtain ⟨_,_,haxis⟩:=actualTranslatedCylinderLimitFamily_boundary hΛ hJ hδ hδπ hη hηπ ha0 M.member
  have e0:M.meridianProfile 1 0=Real.exp (M.meridianSigma 0):=by
    simp only [meridianProfile,meridianSigma,M.β_zero]
    exact (haxis M.x₀).1
  have e1:M.meridianProfile 1 1=Real.exp (M.meridianSigma 1):=by
    simp only [meridianProfile,meridianSigma,M.β_one]
    exact (haxis M.x₁).2
  have s0:M.meridianSpatialSpeed 0=Real.exp (M.meridianSigma 0)*(deriv M.β 0).2:=by
    unfold meridianSpatialSpeed
    rw [M.β_dx0,zero_pow (by norm_num:2≠0),zero_add,Real.sqrt_sq M.β_dy0.le]
  have s1:M.meridianSpatialSpeed 1=Real.exp (M.meridianSigma 1)*(deriv M.β 1).2:=by
    unfold meridianSpatialSpeed
    rw [M.β_dx1,zero_pow (by norm_num:2≠0),zero_add,Real.sqrt_sq M.β_dy1.le]
  constructor
  · rw [splitSlope,transverseAreaInverse_neg_one,(M.meridianAxial_derivative_poles hη).1,e0,s0]
    field_simp [(Real.exp_pos _).ne',M.β_dy0.ne']
  · rw [splitSlope,transverseAreaInverse_one,(M.meridianAxial_derivative_poles hη).2,e1,s1]
    field_simp [(Real.exp_pos _).ne',M.β_dy1.ne']

/-- Actual one-sided conical regularity in area coordinates. This is
not a claim of a smooth unrestricted extension across either pole. -/
theorem splitF_pole_derivatives
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<(δ:ℝ))(hδπ:δ<Real.pi/2)
    (hη:0<η)(hηπ:η≤Real.pi)(ha0:0≤a0):
    HasDerivWithinAt M.splitF 2 (Icc (-1:ℝ) 1) (-1)∧
    HasDerivWithinAt M.splitF (-2) (Icc (-1:ℝ) 1) 1:=by
  have fc(z:ℝ):ContinuousAt M.splitF z:=
    (((M.meridianAxial_smoothAt hη (transverseAreaInverse_closed z)).continuousAt.comp
      transverseAreaInverse_continuous.continuousAt).pow 2).div_const _
  have H(z:ℝ)(hz:z∈Ioo (-1:ℝ) 1):HasDerivAt M.splitF (M.splitSlope z) z:=
    M.splitF_derivative hΛ hJ hδ hδπ hη hηπ ha0 hz
  have hd:DifferentiableOn ℝ M.splitF (Ioo (-1:ℝ) 1):=
    fun z hz=>(H z hz).differentiableAt.differentiableWithinAt
  have hr:Ioo (-1:ℝ) 1∈𝓝[>] (-1:ℝ):=Ioo_mem_nhdsGT (by norm_num)
  have hl:Ioo (-1:ℝ) 1∈𝓝[<] (1:ℝ):=Ioo_mem_nhdsLT (by norm_num)
  obtain ⟨e0,e1⟩:=M.splitSlope_poles hΛ hJ hδ hδπ hη hηπ ha0
  have rlim:Tendsto (deriv M.splitF) (𝓝[>] (-1:ℝ)) (𝓝 2):=by
    rw [←e0]
    apply ((M.splitSlope_continuousAt hη (-1)).tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [hr] with z hz
    exact (H z hz).deriv.symm
  have llim:Tendsto (deriv M.splitF) (𝓝[<] (1:ℝ)) (𝓝 (-2)):=by
    rw [←e1]
    apply ((M.splitSlope_continuousAt hη 1).tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [hl] with z hz
    exact (H z hz).deriv.symm
  exact ⟨(hasDerivWithinAt_Ici_of_tendsto_deriv hd (fc (-1)).continuousWithinAt hr rlim).mono Icc_subset_Ici_self,
    (hasDerivWithinAt_Iic_of_tendsto_deriv hd (fc 1).continuousWithinAt hl llim).mono Icc_subset_Iic_self⟩

end ActualTranslatedCylinderMinimumMeridian
end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
