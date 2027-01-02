/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeTwistLevelTopology
public import TruthMines.Results.KerrDeSitterUniqueness.NativeAlternatingRayPaths
import Mathlib.Tactic

/-! # True meridional sign paths, including both reflected horizons -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Metric
open scoped Topology ContDiff
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

def meridianCoordinate (S:Space)(right:Bool)(p:OrbitPlane):E₂:=
  meridianVector2 (S.μ*(if right then Real.pi-p.1 else p.1)) p.2

theorem meridianVector2_eq_basis (r y:ℝ):
    meridianVector2 r y=r•EuclideanSpace.single (0:Fin 2) 1+y•EuclideanSpace.single (1:Fin 2) 1:=by
  ext i
  fin_cases i <;> simp [meridianVector2]

theorem meridianCoordinate_continuous (S:Space)(right:Bool):Continuous (meridianCoordinate S right):=by
  have E:meridianCoordinate S right=fun p:OrbitPlane=>
      (S.μ*(if right then Real.pi-p.1 else p.1))•EuclideanSpace.single (0:Fin 2) 1+
          p.2•EuclideanSpace.single (1:Fin 2) 1:=by
    funext p
    exact meridianVector2_eq_basis _ _
  rw [E]
  cases right
  · exact (continuous_const.mul continuous_fst).smul continuous_const |>.add
      (continuous_snd.smul continuous_const)
  · exact (continuous_const.mul (continuous_const.sub continuous_fst)).smul continuous_const |>.add
      (continuous_snd.smul continuous_const)

theorem meridianCoordinate_first (S:Space)(right:Bool)(p:OrbitPlane):
    meridianCoordinate S right p 0=S.μ*(if right then Real.pi-p.1 else p.1):=rfl

theorem meridianCoordinate_last (S:Space)(right:Bool)(p:OrbitPlane):
    meridianCoordinate S right p 1=p.2:=rfl

theorem meridianCoordinate_leftInv (S:Space)(right:Bool)(p:OrbitPlane):
    horizonOrbit S right (euclideanPlane (meridianCoordinate S right p))=p:=by
  unfold meridianCoordinate
  rw [meridianVector2_apply]
  cases right <;> ext <;> simp [horizonOrbit,S.μ_pos.ne']

theorem meridianCoordinate_rightInv (S:Space)(right:Bool)(z:E₂):
    meridianCoordinate S right (horizonOrbit S right (euclideanPlane z))=z:=by
  ext i
  fin_cases i
  · change meridianCoordinate S right (horizonOrbit S right (euclideanPlane z)) 0=z 0
    rw [meridianCoordinate_first]
    cases right <;> simp [horizonOrbit,euclideanPlane_apply] <;> field_simp [S.μ_pos.ne']
  · change meridianCoordinate S right (horizonOrbit S right (euclideanPlane z)) 1=z 1
    rw [meridianCoordinate_last]
    rfl

def meridianTwist (S:Space)(Q:GlobalTwist S)(right:Bool):E₂→ℝ:=
  horizonTwist S Q right∘euclideanPlane

def meridianStrip (S:Space)(doubled:Bool):Set E₂:=
  {z|z 0∈Icc (if doubled then -(S.μ*Real.pi) else 0) (S.μ*Real.pi)∧
    z 1∈Icc (0:ℝ) Real.pi}

theorem meridianCoordinate_mem (S:Space)(right:Bool){p:OrbitPlane}(hp:p∈closedOrbitRect2):
    meridianCoordinate S right p∈meridianStrip S false:=by
  change meridianCoordinate S right p 0∈Icc 0 (S.μ*Real.pi)∧
    meridianCoordinate S right p 1∈Icc (0:ℝ) Real.pi
  rw [meridianCoordinate_first,meridianCoordinate_last]
  refine ⟨?_,hp.2⟩
  cases right
  · exact ⟨mul_nonneg S.μ_pos.le hp.1.1,mul_le_mul_of_nonneg_left hp.1.2 S.μ_pos.le⟩
  · exact ⟨mul_nonneg S.μ_pos.le (sub_nonneg.mpr hp.1.2),
      mul_le_mul_of_nonneg_left (sub_le_self _ hp.1.1) S.μ_pos.le⟩

theorem meridianStrip_closed (S:Space)(right:Bool){z:E₂}(hz:z∈meridianStrip S false):
    horizonOrbit S right (euclideanPlane z)∈closedOrbitRect2:=by
  exact horizonOrbit_closed S right hz.1 hz.2

theorem meridianSign_image (S:Space)(Q:GlobalTwist S)(right:Bool)(T:Set ℝ):
    meridianCoordinate S right '' (closedOrbitRect2∩Q.Y⁻¹' T)=
      meridianStrip S false∩(meridianTwist S Q right)⁻¹' T:=by
  ext z
  constructor
  · rintro ⟨p,hp,rfl⟩
    refine ⟨meridianCoordinate_mem S right hp.1,?_⟩
    change Q.Y (horizonOrbit S right (euclideanPlane (meridianCoordinate S right p)))∈T
    rw [meridianCoordinate_leftInv]
    exact hp.2
  · intro hz
    refine ⟨horizonOrbit S right (euclideanPlane z),⟨meridianStrip_closed S right hz.1,hz.2⟩,?_⟩
    exact meridianCoordinate_rightInv S right z

def meridianReflection (z:E₂):E₂:=meridianVector2 (-z 0) (z 1)

theorem meridianReflection_first (z:E₂):meridianReflection z 0= -z 0:=rfl
theorem meridianReflection_last (z:E₂):meridianReflection z 1=z 1:=rfl
theorem meridianReflection_continuous:Continuous meridianReflection:=by
  have E:meridianReflection=fun z:E₂=>(-z 0)•EuclideanSpace.single (0:Fin 2) 1+
      (z 1)•EuclideanSpace.single (1:Fin 2) 1:=by
    funext z
    exact meridianVector2_eq_basis _ _
  rw [E]
  exact ((EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 2)).continuous.neg.smul continuous_const).add
    ((EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).continuous.smul continuous_const)

theorem meridianReflection_involutive:Function.Involutive meridianReflection:=by
  intro z
  ext i
  fin_cases i
  · change meridianReflection (meridianReflection z) 0=z 0
    rw [meridianReflection_first,meridianReflection_first,neg_neg]
  · change meridianReflection (meridianReflection z) 1=z 1
    rw [meridianReflection_last,meridianReflection_last]

theorem meridianTwist_reflected (S:Space)(Q:GlobalTwist S)(right:Bool)(z:E₂):
    meridianTwist S Q right (meridianReflection z)=meridianTwist S Q right z:=by
  change horizonTwist S Q right (euclideanPlane (meridianVector2 (-z 0) (z 1)))=
    horizonTwist S Q right (euclideanPlane z)
  rw [meridianVector2_apply,euclideanPlane_apply]
  exact horizonTwist_even S Q right _ _

theorem meridianSign_reflected_union (S:Space)(Q:GlobalTwist S)(right:Bool)(T:Set ℝ):
    let A:=meridianStrip S false∩(meridianTwist S Q right)⁻¹' T
    A∪meridianReflection '' A=meridianStrip S true∩(meridianTwist S Q right)⁻¹' T:=by
  dsimp only
  ext z
  constructor
  · rintro (h|⟨w,hw,rfl⟩)
    · exact ⟨⟨⟨by change -(S.μ*Real.pi)≤z 0;exact (neg_nonpos.mpr (mul_pos S.μ_pos Real.pi_pos).le).trans h.1.1.1,h.1.1.2⟩,h.1.2⟩,h.2⟩
    · refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
      · rw [meridianReflection_first];exact neg_le_neg hw.1.1.2
      · rw [meridianReflection_first];exact (neg_nonpos.mpr hw.1.1.1).trans (mul_pos S.μ_pos Real.pi_pos).le
      · exact hw.1.2
      · change meridianTwist S Q right (meridianReflection w)∈T
        rw [meridianTwist_reflected]
        exact hw.2
  · intro h
    by_cases hr:0≤z 0
    · exact Or.inl ⟨⟨⟨hr,h.1.1.2⟩,h.1.2⟩,h.2⟩
    · refine Or.inr ⟨meridianReflection z,⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,meridianReflection_involutive z⟩
      · rw [meridianReflection_first];exact neg_nonneg.mpr (le_of_not_ge hr)
      · rw [meridianReflection_first];have hh:-(S.μ*Real.pi)≤z 0:=h.1.1.1;linarith
      · exact h.1.2
      · change meridianTwist S Q right (meridianReflection z)∈T
        rw [meridianTwist_reflected]
        exact h.2

theorem meridianSign_paths (S:Space)(Q:GlobalTwist S)(right doubled:Bool)(T:Set ℝ)
    (hp:IsPathConnected (closedOrbitRect2∩Q.Y⁻¹' T))
    (haxis:∃y∈Icc (0:ℝ) Real.pi,Q.Y (horizonOrbit S right (0,y))∈T):
    IsPathConnected (meridianStrip S doubled∩(meridianTwist S Q right)⁻¹' T):=by
  have H:IsPathConnected (meridianStrip S false∩(meridianTwist S Q right)⁻¹' T):=by
    rw [←meridianSign_image]
    exact hp.image (meridianCoordinate_continuous S right)
  cases doubled
  · exact H
  · rw [←meridianSign_reflected_union]
    apply H.union (H.image meridianReflection_continuous)
    obtain ⟨y,hy,hT⟩:=haxis
    let z:=meridianVector2 0 y
    have hz:z∈meridianStrip S false∩(meridianTwist S Q right)⁻¹'T:=by
      refine ⟨⟨⟨le_rfl,(mul_pos S.μ_pos Real.pi_pos).le⟩,hy⟩,?_⟩
      change Q.Y (horizonOrbit S right (euclideanPlane z))∈T
      rwa [meridianVector2_apply]
    exact ⟨z,hz,⟨z,hz,by ext i;fin_cases i <;> simp [z,meridianReflection,meridianVector2]⟩⟩

theorem nativeMeridian_signPaths (S:Space)(Q:GlobalTwist S)(right doubled:Bool)
    (hJ:Q.J≠0){τ:ℝ}(hτ:-4*|Q.J|<τ)(hτ':τ<4*|Q.J|):
    IsPathConnected (meridianStrip S doubled∩{z|τ<meridianTwist S Q right z})∧
    IsPathConnected (meridianStrip S doubled∩{z|meridianTwist S Q right z<τ}):=by
  have H:=nativeTwist_signPaths S Q hJ hτ hτ'
  refine ⟨meridianSign_paths S Q right doubled (Ioi τ) H.1 ?_,
    meridianSign_paths S Q right doubled (Iio τ) H.2 ?_⟩
  · rcases lt_or_gt_of_ne hJ with hj|hj
    · refine ⟨0,⟨le_rfl,Real.pi_pos.le⟩,?_⟩
      change τ<Q.Y ((horizonOrbit S right (0,0)).1,0)
      rw [Q.axisLeft]
      rw [abs_of_neg hj] at hτ'
      linarith
    · refine ⟨Real.pi,⟨Real.pi_pos.le,le_rfl⟩,?_⟩
      change τ<Q.Y ((horizonOrbit S right (0,Real.pi)).1,Real.pi)
      rw [Q.axisRight]
      rwa [abs_of_pos hj] at hτ'
  · rcases lt_or_gt_of_ne hJ with hj|hj
    · refine ⟨Real.pi,⟨Real.pi_pos.le,le_rfl⟩,?_⟩
      change Q.Y ((horizonOrbit S right (0,Real.pi)).1,Real.pi)<τ
      rw [Q.axisRight]
      rw [abs_of_neg hj] at hτ
      linarith
    · refine ⟨0,⟨le_rfl,Real.pi_pos.le⟩,?_⟩
      change Q.Y ((horizonOrbit S right (0,0)).1,0)<τ
      rw [Q.axisLeft]
      rwa [abs_of_pos hj] at hτ

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
