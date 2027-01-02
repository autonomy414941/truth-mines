/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.HorizonIndexTranslationComplement
import Mathlib.Tactic

/-! # Actual translation index and longitudinal horizon null directions

The longitudinal Nariai branch has zero graph Jacobi potential, and
therefore a nonnegative index form. A regular null displacement is
constant there. The actual translation freedom can be fixed at one
endpoint instead of dividing by its zero index. In the nonlongitudinal
case the previously proved strictly negative translation direction
gives the original orthogonal shift.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- The actual longitudinal derivative condition on the native fields. -/
def NativeLongitudinal (S:Space)(T:GlobalTwist S) : Prop :=
  ∀p∈Exterior,dxConformal S.V p=0∧dxConformal S.a p=0∧dxConformal T.Y p=0

theorem nativeLongitudinal_graphPotential_zero (S:Space)(T:GlobalTwist S)
    (h:NativeLongitudinal S T) {x y:ℝ}(hx:x∈Icc (0:ℝ) Real.pi)
    (hy:y∈Icc (0:ℝ) Real.pi) : graphJacobiPotential S x y=0 := by
  have D : ∀p∈Exterior,orbD 0 (meridianDensity S) p=0 := by
    intro p hp
    have H:=h p hp
    change orbD 0 S.V p=0∧orbD 0 S.a p=0∧_ at H
    unfold meridianDensity
    rw [orbD_mul (V_smooth S) S.a_smooth.exp,orbD_exp S.a_smooth,H.1,H.2.1]
    ring
  have DD : ∀p∈Exterior,orbD 0 (orbD 0 (meridianDensity S)) p=0 := by
    intro p hp
    have he : orbD 0 (meridianDensity S)=ᶠ[𝓝 p] fun _=>0 := by
      filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp] with z hz
      exact D z hz
    unfold orbD
    rw [he.fderiv_eq]
    simp
  have H : ∀p∈closedOrbitRect2,orbD 0 (orbD 0 (meridianDensity S)) p=0 :=
    continuousOn_orbitRect_eq_of_Ioo_eq Real.pi_pos Real.pi_pos
      (orbD_smooth (orbD_smooth (meridianDensity_smooth S) 0) 0).continuous.continuousOn
      continuous_const.continuousOn DD
  unfold graphJacobiPotential
  rw [H (x,y) ⟨hx,hy⟩,mul_zero]

theorem nativeLongitudinal_index_nonneg (S:Space)(T:GlobalTwist S)
    (h:NativeLongitudinal S T){x:ℝ}(hx:x∈Icc (0:ℝ) Real.pi)(D:ℝ→ℝ) :
    0≤horizonGraphIndex S x D := by
  unfold horizonGraphIndex
  apply intervalIntegral.integral_nonneg Real.pi_pos.le
  intro y hy
  have hp:=nativeLongitudinal_graphPotential_zero S T h hx hy
  change 0≤meridianDensity S (x,y)*(deriv D y)^2+graphJacobiPotential S x y*(D y)^2
  rw [hp,zero_mul,add_zero]
  unfold meridianDensity TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V
  exact mul_nonneg (mul_nonneg (mul_nonneg
    (Real.sin_nonneg_of_nonneg_of_le_pi hy.1 hy.2) (S.quotient_pos (x,y) ⟨hx,hy⟩).2.le)
    (Real.exp_nonneg _)) (sq_nonneg _)

theorem nativeLongitudinal_weightedIndex_nonneg (S:Space)(T:GlobalTwist S)
    (h:NativeLongitudinal S T)(D0 Dπ:ℝ→ℝ) : 0≤weightedHorizonIndex S D0 Dπ := by
  unfold weightedHorizonIndex
  exact add_nonneg
    (mul_nonneg (surfaceGravityProfile_pos S (0,0)).le
      (nativeLongitudinal_index_nonneg S T h ⟨le_rfl,Real.pi_pos.le⟩ D0))
    (mul_nonneg (surfaceGravityProfile_pos S (Real.pi,0)).le
      (nativeLongitudinal_index_nonneg S T h ⟨Real.pi_pos.le,le_rfl⟩ Dπ))

theorem nativeLongitudinal_indexAtMostOne (S:Space)(T:GlobalTwist S)
    (h:NativeLongitudinal S T) : HorizonIndexAtMostOne S := by
  intro D0 Dπ E0 Eπ _ _ _ _
  exact ⟨1,0,Or.inl one_ne_zero,nativeLongitudinal_weightedIndex_nonneg S T h _ _⟩

theorem nativeNonLongitudinal_translationIndex_neg (S:Space)(T:GlobalTwist S)
    (h:¬NativeLongitudinal S T):translationIndex S<0 := by
  have N:=nativeTranslation_weightedIndex_negative S T h
  unfold translationIndex weightedHorizonIndex
  rw [graphIndex_const S Real.pi (-1)]
  simpa using N

/-- The genuine two-ended gauge choice: nonnegative weighted index,
and zero lower displacement at the north pole in the longitudinal
case. -/
def NativeGaugeBoundaryChoice (S:Space)(T:GlobalTwist S)(D0 Dπ:ℝ→ℝ) : Prop :=
  0≤weightedHorizonIndex S D0 Dπ ∧ (NativeLongitudinal S T→D0 0=0)

theorem exists_nativeGaugeBoundaryChoice_shift (S:Space)(T:GlobalTwist S)
    (hidx:HorizonIndexAtMostOne S){D0 Dπ:ℝ→ℝ}
    (hs0:ContDiff ℝ ∞ D0)(hsπ:ContDiff ℝ ∞ Dπ):
    ∃t:ℝ,NativeGaugeBoundaryChoice S T (fun y=>D0 y+t) (fun y=>Dπ y-t):=by
  by_cases h:NativeLongitudinal S T
  · exact ⟨-D0 0,nativeLongitudinal_weightedIndex_nonneg S T h _ _,
      fun _=>add_neg_cancel _⟩
  · have hneg:=nativeNonLongitudinal_translationIndex_neg S T h
    let t:ℝ:= -translationIndexCross S D0 Dπ/translationIndex S
    have horth:translationIndexCross S (fun y=>D0 y+t) (fun y=>Dπ y-t)=0:=by
      rw [translationCross_shift S hs0 hsπ t]
      dsimp [t]
      rw [div_mul_cancel₀ _ hneg.ne,add_neg_cancel]
    exact ⟨t,weightedIndex_translation_orthogonal_nonneg S hidx hneg
      (hs0.add contDiff_const) (hsπ.sub contDiff_const) horth,fun H=>(h H).elim⟩

/-- Regular longitudinal graph-Jacobi null displacements are constants.
No eigenfunction expansion or unstable-horizon hypothesis is used. -/
theorem nativeLongitudinal_displacement_constant (S:Space)(T:GlobalTwist S)
    (h:NativeLongitudinal S T){x:ℝ}(hx:x∈Icc (0:ℝ) Real.pi)
    {D:ℝ→ℝ}(ds:ContDiff ℝ ∞ D)
    (hres:∀y∈Icc (0:ℝ) Real.pi,graphJacobiResidual S x D y=0):
    ∀y∈Icc (0:ℝ) Real.pi,D y=D 0 := by
  let g:=fun y=>graphJacobiWeight S x y*deriv D y
  have gs:ContDiff ℝ ∞ g:=(graphJacobiWeight_smooth S x).mul
    (contDiff_infty_iff_deriv.mp ds).2
  have g0:g 0=0:=by simp [g,(graphJacobiWeight_poles S x).1]
  have gd:∀y∈Icc (0:ℝ) Real.pi,deriv g y=0:=by
    intro y hy
    have H:=hres y hy
    unfold graphJacobiResidual at H
    rw [nativeLongitudinal_graphPotential_zero S T h hx hy,zero_mul,zero_sub,neg_eq_zero] at H
    exact H
  have I:Convex ℝ (Icc (0:ℝ) Real.pi):=convex_Icc _ _
  have gmono:MonotoneOn g (Icc (0:ℝ) Real.pi):=
    monotoneOn_of_deriv_nonneg I gs.continuous.continuousOn
      (fun y _=>(gs.differentiable (by simp) y).differentiableWithinAt)
      (fun y hy=>by rw [gd y (interior_subset hy)])
  have ganti:AntitoneOn g (Icc (0:ℝ) Real.pi):=
    antitoneOn_of_deriv_nonpos I gs.continuous.continuousOn
      (fun y _=>(gs.differentiable (by simp) y).differentiableWithinAt)
      (fun y hy=>by rw [gd y (interior_subset hy)])
  have gzero (y:ℝ)(hy:y∈Icc (0:ℝ) Real.pi):g y=0:=by
    rw [←g0]
    exact le_antisymm (ganti ⟨le_rfl,Real.pi_pos.le⟩ hy hy.1)
      (gmono ⟨le_rfl,Real.pi_pos.le⟩ hy hy.1)
  have dz (y:ℝ)(hy:y∈Ioo (0:ℝ) Real.pi):deriv D y=0:=by
    have wpos:0<graphJacobiWeight S x y:=by
      unfold graphJacobiWeight meridianDensity TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V
      exact mul_pos (mul_pos (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2)
        (S.quotient_pos (x,y) ⟨hx,Ioo_subset_Icc_self hy⟩).2) (Real.exp_pos _)
    exact (mul_eq_zero.mp (gzero y (Ioo_subset_Icc_self hy))).resolve_left wpos.ne'
  have dm:MonotoneOn D (Icc (0:ℝ) Real.pi):=
    monotoneOn_of_deriv_nonneg I ds.continuous.continuousOn
      (fun y _=>(ds.differentiable (by simp) y).differentiableWithinAt)
      (fun y hy=>by rw [interior_Icc] at hy;rw [dz y hy])
  have da:AntitoneOn D (Icc (0:ℝ) Real.pi):=
    antitoneOn_of_deriv_nonpos I ds.continuous.continuousOn
      (fun y _=>(ds.differentiable (by simp) y).differentiableWithinAt)
      (fun y hy=>by rw [interior_Icc] at hy;rw [dz y hy])
  intro y hy
  exact le_antisymm (da ⟨le_rfl,Real.pi_pos.le⟩ hy hy.1)
    (dm ⟨le_rfl,Real.pi_pos.le⟩ hy hy.1)

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
