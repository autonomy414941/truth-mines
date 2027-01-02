/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeGaugeDisplacementKernel
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLongitudinalGaugeIndex
import Mathlib.Tactic

/-! # Native gauge-fixed kernel modulo radius rescaling

With the genuine geometric index bound and conformal trace
equations, the translation-orthogonal bulk square kills the
target fields, eliminates both horizon displacements, and leaves
only constant rescaling of the Einstein radius. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff BigOperators Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

theorem nativeGauge_displacement_zero_of_cases (S:Space)(Q:GlobalTwist S)(L:RegularVariation)
    {D0 Dπ:ℝ→ℝ}
    (hcases:((S.horizonAreaLeft<S.horizonAreaRight∧horizonGraphIndex S Real.pi (fun _=>1)<0)∨
      (S.horizonAreaRight<S.horizonAreaLeft∧horizonGraphIndex S 0 (fun _=>1)<0))∨(NativeLongitudinal S Q∧D0 0=0))
    (h0:HorizonGaugeTrace S L 0 D0)(hπ:HorizonGaugeTrace S L Real.pi Dπ)
    (ht0:HorizonTwistNormalTrace S Q 0 D0)(htπ:HorizonTwistNormalTrace S Q Real.pi Dπ)
    (hy0:∀y∈Ioo (0:ℝ) Real.pi,d S.μ 1 Q.Y (0,y)≠0)
    (hyπ:∀y∈Ioo (0:ℝ) Real.pi,d S.μ 1 Q.Y (Real.pi,y)≠0)
    (hTarget:∀p∈Exterior,L.P p=0∧L.s p=0)
    (hEq:∀p∈Exterior,EquationsAt S.μ (L.fields (actualTargetBackground S Q)) p):
    (∀y∈Icc (0:ℝ) Real.pi,D0 y=0)∧(∀y∈Icc (0:ℝ) Real.pi,Dπ y=0):=by
  have dd:∀p∈Exterior,d S.μ 0 L.s p=0:=by
    intro p hp
    have E:L.s=ᶠ[𝓝 p] fun _=>0:=by
      filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp] with q hq
      exact (hTarget q hq).2
    rw [d_local_eq S.μ 0 E]
    simp [d,directional_const]
  have ddAll:∀p∈closedOrbitRect2,d S.μ 0 L.s p=0:=
    continuousOn_orbitRect_eq_of_Ioo_eq Real.pi_pos Real.pi_pos
      (regularVariation_d_smooth S.μ 0 L.s_smooth).continuous.continuousOn
      continuous_const.continuousOn dd
  have r0:∀y∈Icc (0:ℝ) Real.pi,graphJacobiResidual S 0 D0 y=0:=by
    intro y hy
    have H:=h0.normal y hy
    rw [ddAll (0,y) ⟨⟨le_rfl,Real.pi_pos.le⟩,hy⟩,mul_zero,Real.cos_zero,one_mul] at H
    exact H.symm
  have rπ:∀y∈Icc (0:ℝ) Real.pi,graphJacobiResidual S Real.pi Dπ y=0:=by
    intro y hy
    have H:=hπ.normal y hy
    rw [ddAll (Real.pi,y) ⟨⟨Real.pi_pos.le,le_rfl⟩,hy⟩,mul_zero,Real.cos_pi,neg_one_mul] at H
    linarith
  have B:=nativeGauge_radius_boundary_balance S Q L h0 hπ hTarget hEq
  have I(x:ℝ)(D:ℝ→ℝ)(Hz:∀y∈Icc (0:ℝ) Real.pi,D y=0):
      (∫y in (0:ℝ)..Real.pi,(meridianDensity S (x,y))^2*D y)=0:=by
    calc _=∫y in (0:ℝ)..Real.pi,(0:ℝ):=by
          apply intervalIntegral.integral_congr
          intro y hy
          change (meridianDensity S (x,y))^2*D y=0
          rw [Hz y (by simpa [uIcc_of_le Real.pi_pos.le] using hy),mul_zero]
      _=0:=intervalIntegral.integral_zero
  rcases hcases with (H|H)|H
  · have Zπ:=unstable_displacement_zero S Q Real.pi hπ.smooth hyπ htπ rπ H.2
    rw [I Real.pi Dπ Zπ,mul_zero,add_zero] at B
    have E: (∫y in (0:ℝ)..Real.pi,(meridianDensity S (0,y))^2*D0 y)=0:=
      (mul_eq_zero.mp B).resolve_left (pow_ne_zero 2 (surfaceGravityProfile_pos S (0,0)).ne')
    exact ⟨displacement_zero_of_weighted_integral S Q 0 h0.smooth hy0 ht0 E,Zπ⟩
  · have Z0:=unstable_displacement_zero S Q 0 h0.smooth hy0 ht0 r0 H.2
    rw [I 0 D0 Z0,mul_zero,zero_add] at B
    have E: (∫y in (0:ℝ)..Real.pi,(meridianDensity S (Real.pi,y))^2*Dπ y)=0:=
      (mul_eq_zero.mp B).resolve_left (pow_ne_zero 2 (surfaceGravityProfile_pos S (Real.pi,0)).ne')
    exact ⟨Z0,displacement_zero_of_weighted_integral S Q Real.pi hπ.smooth hyπ htπ E⟩
  · have Z0 : ∀y∈Icc (0:ℝ) Real.pi,D0 y=0 := by
      intro y hy
      exact (nativeLongitudinal_displacement_constant S Q H.1
        ⟨le_rfl,Real.pi_pos.le⟩ h0.smooth r0 y hy).trans H.2
    rw [I 0 D0 Z0,mul_zero,zero_add] at B
    have E:(∫y in (0:ℝ)..Real.pi,(meridianDensity S (Real.pi,y))^2*Dπ y)=0:=
      (mul_eq_zero.mp B).resolve_left (pow_ne_zero 2 (surfaceGravityProfile_pos S (Real.pi,0)).ne')
    have Dc:=nativeLongitudinal_displacement_constant S Q H.1
      ⟨Real.pi_pos.le,le_rfl⟩ hπ.smooth rπ
    have Iconst : (∫ y in (0:ℝ)..Real.pi,(meridianDensity S (Real.pi,y))^2*Dπ y)=
        Dπ 0*(∫ y in (0:ℝ)..Real.pi,(meridianDensity S (Real.pi,y))^2) := by
      rw [←intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro y hy
      change (meridianDensity S (Real.pi,y))^2*Dπ y=Dπ 0*(meridianDensity S (Real.pi,y))^2
      rw [Dc y (by simpa [uIcc_of_le Real.pi_pos.le] using hy),mul_comm]
    have hpositive := positiveDensity_displacement_integral S Real.pi
      (D:=fun _=>1) contDiff_const (fun _ _=>one_pos)
    simp only [mul_one] at hpositive
    rw [Iconst] at E
    have Dπ0 := (mul_eq_zero.mp E).resolve_right hpositive.ne'
    exact ⟨Z0,fun y hy=>(Dc y hy).trans Dπ0⟩

theorem nativeGauge_displacement_zero (S:Space)(Q:GlobalTwist S)(L:RegularVariation)
    (hn:¬IsModel S){D0 Dπ:ℝ→ℝ}(h0:HorizonGaugeTrace S L 0 D0)(hπ:HorizonGaugeTrace S L Real.pi Dπ)
    (ht0:HorizonTwistNormalTrace S Q 0 D0)(htπ:HorizonTwistNormalTrace S Q Real.pi Dπ)
    (hy0:∀y∈Ioo (0:ℝ) Real.pi,d S.μ 1 Q.Y (0,y)≠0)
    (hyπ:∀y∈Ioo (0:ℝ) Real.pi,d S.μ 1 Q.Y (Real.pi,y)≠0)
    (hTarget:∀p∈Exterior,L.P p=0∧L.s p=0)
    (hEq:∀p∈Exterior,EquationsAt S.μ (L.fields (actualTargetBackground S Q)) p):
    (∀y∈Icc (0:ℝ) Real.pi,D0 y=0)∧(∀y∈Icc (0:ℝ) Real.pi,Dπ y=0):=by
  exact nativeGauge_displacement_zero_of_cases S Q L (Or.inl (nonmodel_strict_area_order S hn))
    h0 hπ ht0 htπ hy0 hyπ hTarget hEq

theorem nativeGauge_kernel (S:Space)(Q:GlobalTwist S)(L:RegularVariation)
    (hn:¬IsModel S)(hidx:HorizonIndexAtMostOne S)
    {D0 Dπ:ℝ→ℝ}(h0:HorizonGaugeTrace S L 0 D0)(hπ:HorizonGaugeTrace S L Real.pi Dπ)
    (ht0:HorizonTwistNormalTrace S Q 0 D0)(htπ:HorizonTwistNormalTrace S Q Real.pi Dπ)
    (hy0:∀y∈Ioo (0:ℝ) Real.pi,d S.μ 1 Q.Y (0,y)≠0)
    (hyπ:∀y∈Ioo (0:ℝ) Real.pi,d S.μ 1 Q.Y (Real.pi,y)≠0)
    (hAxis:∀x∈Icc (0:ℝ) Real.pi,∀y,y=0∨y=Real.pi→L.s (x,y)=2*L.P (x,y))
    (hEq:∀p∈Exterior,EquationsAt S.μ (L.fields (actualTargetBackground S Q)) p)
    (horth:translationIndexCross S D0 Dπ=0):
    (∀p∈Exterior,L.P p=0∧L.Z p=0∧L.s p=0)∧
    (∀y∈Icc (0:ℝ) Real.pi,D0 y=0)∧(∀y∈Icc (0:ℝ) Real.pi,Dπ y=0)∧
    ∃c:ℝ,∀p∈closedOrbitRect2,L.v p=c*(nativeRegularFields S Q).rho p:=by
  have hJ:=weightedIndex_translation_orthogonal_nonneg S hidx (translationIndex_neg S hn)
    h0.smooth hπ.smooth horth
  have H:=nativeGauge_target_vanish S Q L h0 hπ hAxis hEq hJ
  have T:∀p∈Exterior,L.P p=0∧L.s p=0:=fun p hp=>⟨(H p hp).1,(H p hp).2.2⟩
  obtain ⟨Z0,Zπ⟩:=nativeGauge_displacement_zero S Q L hn h0 hπ ht0 htπ hy0 hyπ T hEq
  have B:∀y∈Icc (0:ℝ) Real.pi,L.v (0,y)=0∧L.v (Real.pi,y)=0:=by
    intro y hy
    rw [h0.v_value y hy,hπ.v_value y hy,Z0 y hy,Zπ y hy,mul_zero,mul_zero]
    exact ⟨rfl,rfl⟩
  exact ⟨H,Z0,Zπ,nativeRadius_dirichlet_kernel S Q L B T hEq⟩

/-- Bordered gauge kernel for a general background, including the
longitudinal branch. The gauge choice is the actual nonnegative index
condition, with one fixed pole displacement in the longitudinal case. -/
theorem nativeGauge_kernel_of_choice (S:Space)(Q:GlobalTwist S)(L:RegularVariation)
    {D0 Dπ:ℝ→ℝ}(h0:HorizonGaugeTrace S L 0 D0)(hπ:HorizonGaugeTrace S L Real.pi Dπ)
    (ht0:HorizonTwistNormalTrace S Q 0 D0)(htπ:HorizonTwistNormalTrace S Q Real.pi Dπ)
    (hy0:∀y∈Ioo (0:ℝ) Real.pi,d S.μ 1 Q.Y (0,y)≠0)
    (hyπ:∀y∈Ioo (0:ℝ) Real.pi,d S.μ 1 Q.Y (Real.pi,y)≠0)
    (hAxis:∀x∈Icc (0:ℝ) Real.pi,∀y,y=0∨y=Real.pi→L.s (x,y)=2*L.P (x,y))
    (hEq:∀p∈Exterior,EquationsAt S.μ (L.fields (actualTargetBackground S Q)) p)
    (hchoice:NativeGaugeBoundaryChoice S Q D0 Dπ):
    (∀p∈Exterior,L.P p=0∧L.Z p=0∧L.s p=0)∧
    (∀y∈Icc (0:ℝ) Real.pi,D0 y=0)∧(∀y∈Icc (0:ℝ) Real.pi,Dπ y=0)∧
    ∃c:ℝ,∀p∈closedOrbitRect2,L.v p=c*(nativeRegularFields S Q).rho p:=by
  have H:=nativeGauge_target_vanish S Q L h0 hπ hAxis hEq hchoice.1
  have T:∀p∈Exterior,L.P p=0∧L.s p=0:=fun p hp=>⟨(H p hp).1,(H p hp).2.2⟩
  have hc : ((S.horizonAreaLeft<S.horizonAreaRight∧horizonGraphIndex S Real.pi (fun _=>1)<0)∨
      (S.horizonAreaRight<S.horizonAreaLeft∧horizonGraphIndex S 0 (fun _=>1)<0))∨(NativeLongitudinal S Q∧D0 0=0) := by
    by_cases hlong:NativeLongitudinal S Q
    · exact Or.inr ⟨hlong,hchoice.2 hlong⟩
    · exact Or.inl (nativeTranslation_strict_area_order S Q hlong)
  obtain ⟨Z0,Zπ⟩:=nativeGauge_displacement_zero_of_cases S Q L hc h0 hπ ht0 htπ hy0 hyπ T hEq
  have B:∀y∈Icc (0:ℝ) Real.pi,L.v (0,y)=0∧L.v (Real.pi,y)=0:=by
    intro y hy
    rw [h0.v_value y hy,hπ.v_value y hy,Z0 y hy,Zπ y hy,mul_zero,mul_zero]
    exact ⟨rfl,rfl⟩
  exact ⟨H,Z0,Zπ,nativeRadius_dirichlet_kernel S Q L B T hEq⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
