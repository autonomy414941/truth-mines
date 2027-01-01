/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderLocalAreaStep
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHorizonIndexReversal
public import TruthMines.Results.KerrDeSitterUniqueness.NativeAreaSector
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderLinearPromotion
import Mathlib.Tactic

/-! # Local charge continuation for either choice of the smaller horizon

Both smoothness bootstraps, the true bordered Fredholm inverse, and
the actual first law enter the same local proof. Reversal carries the
actual model predicate and weighted index, and its signed Komar change
is reversed back at the output.

The resulting exterior has strictly improved areas at the fixed
charges. The separate global no-bifurcation and compactness
arguments are not hypotheses of this local construction.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 350000
open Set
open scoped NNReal ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients
open TruthMines.Results.KerrDeSitterUniqueness.HorizonReversal

namespace TruthMines.Results.KerrDeSitterUniqueness

theorem native_local_left_area_step (S:Space)(T:GlobalTwist S)
    (hn:¬IsModel S)(hidx:HorizonIndexAtMostOne S)(hJ:T.J≠0)
    (hgap:S.horizonAreaLeft<S.horizonAreaRight):
    ∃ S':Space,S'.Λ=S.Λ∧
      (∀x∈Ioo (0:ℝ) Real.pi,S'.komarAngularMomentumSlice x=T.J)∧
      S.horizonAreaLeft<S'.horizonAreaLeft∧
      S'.horizonAreaLeft<S'.horizonAreaRight∧
      S'.horizonAreaRight<S.horizonAreaRight:=by
  let α:ℝ≥0:=1/2
  have hα:0<α:=by norm_num [α]
  have ha:α<1:=by norm_num [α]
  let C:(j:Fin 3)→HolderCornerFixedData (nativeRegularFields S T) S.μ j.succ:=
    fun j=>Classical.choice (holderCornerFixedData_exists (nativeRegularFields S T) S.μ_pos.ne' j.succ)
  apply nativeHolder_local_area_step_of_smooth_tangents (m:=3) (by decide) hα ha S T C hn hidx hJ hgap
  intro v hv
  exact nativeHolder_fieldBorder_contDiff_infty (m:=3) hα ha S T C v hv

theorem swapped_actualSpin (S:Space):actualSpin (swap S)= -actualSpin S:=by
  unfold actualSpin
  rw [swapped_komar]
  congr 1
  ring

theorem swapped_smallerArea (S:Space):smallerArea (swap S)=smallerArea S:=by
  unfold smallerArea
  rw [swapped_areaLeft,swapped_areaRight,min_comm]

theorem swapped_largerArea (S:Space):largerArea (swap S)=largerArea S:=by
  unfold largerArea
  rw [swapped_areaLeft,swapped_areaRight,max_comm]

/-- The actual local area improvement, with either horizon initially
smaller. This assertion does not claim that the new exterior is also
non-model. -/
theorem native_local_smaller_area_step (S:Space)(hn:¬IsModel S)
    (hidx:HorizonIndexAtMostOne S)(hJ:actualSpin S≠0):
    ∃ S':Space,S'.Λ=S.Λ∧actualSpin S'=actualSpin S∧
      smallerArea S<smallerArea S'∧largerArea S'<largerArea S:=by
  have mid:Real.pi/2∈Ioo (0:ℝ) Real.pi:=⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩
  rcases nonmodel_strict_area_order S hn with hL|hR
  · obtain ⟨T⟩:=globalTwist_exists S
    have hT:actualSpin S=T.J:=T.komar _ mid
    have hJT:T.J≠0:=by rw [←hT]; exact hJ
    obtain ⟨S',hΛ,hJ',hinc,hord,hdec⟩:=
      native_local_left_area_step S T hn hidx hJT hL.1
    have hJT':actualSpin S'=T.J:=hJ' _ mid
    refine ⟨S',hΛ,hJT'.trans hT.symm,?_,?_⟩
    · simpa [smallerArea,min_eq_left hL.1.le,min_eq_left hord.le] using hinc
    · simpa [largerArea,max_eq_right hL.1.le,max_eq_right hord.le] using hdec
  · let S₁:=swap S
    have hn₁:¬IsModel S₁:=fun h=>hn ((swapped_model_iff S).mp h)
    have hi₁:=swapped_horizonIndexAtMostOne S hidx
    have hgap:S₁.horizonAreaLeft<S₁.horizonAreaRight:=by
      simpa only [S₁,swapped_areaLeft,swapped_areaRight] using hR.1
    obtain ⟨T⟩:=globalTwist_exists S₁
    have hT:actualSpin S₁=T.J:=T.komar _ mid
    have hJ₁:actualSpin S₁≠0:=by
      rw [show S₁=swap S from rfl,swapped_actualSpin,neg_ne_zero]
      exact hJ
    have hJT:T.J≠0:=by rw [←hT];exact hJ₁
    obtain ⟨S₂,hΛ,hJ₂,hinc,hord,hdec⟩:=
      native_local_left_area_step S₁ T hn₁ hi₁ hJT hgap
    have hJT₂:actualSpin S₂=T.J:=hJ₂ _ mid
    let S':=swap S₂
    have hJ':actualSpin S'=actualSpin S:=by
      change actualSpin (swap S₂)=actualSpin S
      rw [swapped_actualSpin,hJT₂,←hT,show S₁=swap S from rfl,swapped_actualSpin,neg_neg]
    refine ⟨S',hΛ,hJ',?_,?_⟩
    · change smallerArea S<smallerArea (swap S₂)
      rw [swapped_smallerArea,←swapped_smallerArea S]
      change smallerArea S₁<smallerArea S₂
      simpa [smallerArea,min_eq_left hgap.le,min_eq_left hord.le] using hinc
    · change largerArea (swap S₂)<largerArea S
      rw [swapped_largerArea,←swapped_largerArea S]
      change largerArea S₂<largerArea S₁
      simpa [largerArea,max_eq_right hgap.le,max_eq_right hord.le] using hdec

end TruthMines.Results.KerrDeSitterUniqueness
