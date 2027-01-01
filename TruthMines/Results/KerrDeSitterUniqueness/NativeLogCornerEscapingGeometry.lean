/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerWidePatchBounds
public import TruthMines.Results.KerrDeSitterUniqueness.NativePolarWindowCaseSelection
import Mathlib.Tactic

/-! # Geometry of the escaping selected corner windows

The selected time translations act on the true logarithmic
cylinder. A fixed disk with an explicit angular margin lies in
the corresponding time interval of the original cylinder, whose
length is fixed and whose left end eventually exceeds one.
The three normalized fields below use exactly the selected
individual normalizations. No subsequence extraction is asserted. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Function
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

theorem cornerShift_closedBall_rectangle (t:ℝ)(c:E₂){R l u:ℝ}
    (hl:l≤c 1-R)(hu:c 1+R≤u):
    closedBall c R⊆cornerShiftEquiv t ⁻¹'
      (Icc (t+c 0-R) (t+c 0+R)×ˢ Icc l u):=by
  intro z hz
  have hnorm:‖z-c‖≤R:=by simpa only [mem_closedBall,dist_eq_norm] using hz
  have h0:|z 0-c 0|≤R:=by
    have H:= (microscopic_coordinate_abs_le (z-c) 0).trans hnorm
    simpa only [PiLp.sub_apply] using H
  have h1:|z 1-c 1|≤R:=by
    have H:= (microscopic_coordinate_abs_le (z-c) 1).trans hnorm
    simpa only [PiLp.sub_apply] using H
  obtain ⟨h0L,h0R⟩:=abs_le.mp h0
  obtain ⟨h1L,h1R⟩:=abs_le.mp h1
  change cornerShiftEquiv t z∈Icc (t+c 0-R) (t+c 0+R)×ˢ Icc l u
  rw [cornerShiftEquiv_apply]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem cornerEscaping_translated_interval_eventually (t:ℕ→ℝ)
    (ht:Tendsto t atTop atTop)(c:E₂){R:ℝ}(hR:0≤R):
    ∀ᶠ n in atTop,
      1≤t n+c 0-4*R ∧ t n+c 0-4*R≤t n+c 0+4*R ∧
      (t n+c 0+4*R)-(t n+c 0-4*R)=8*R:=by
  filter_upwards [tendsto_atTop.1 ht (1-c 0+4*R)] with n hn
  exact ⟨by linarith,by linarith,by ring⟩

def nativeCornerSequenceNormalization (S:ℕ→Space)(T:∀n,GlobalTwist (S n))
    (r0 δ B d:ℝ)(n:ℕ):ℝ:=nativePolarNormalization (S n) (T n) r0 δ B d

def nativeCornerNormalizedSigmaFamily (S:ℕ→Space)(T:∀n,GlobalTwist (S n))
    (left north:Bool)(r0 δ B d:ℝ)(t:ℕ→ℝ)(n:ℕ):E₂→ℝ:=
  cornerNormalizedPull (nativeCornerSequenceNormalization S T r0 δ B d n) (t n)
    (logCornerSigma (S n) left north r0)

def nativeCornerNormalizedAxisFamily (S:ℕ→Space)(T:∀n,GlobalTwist (S n))
    (left north:Bool)(r0 δ B d:ℝ)(t:ℕ→ℝ)(n:ℕ):E₂→ℝ:=
  cornerNormalizedPull (nativeCornerSequenceNormalization S T r0 δ B d n) (t n)
    (logCornerW (S n) (T n) left north r0 (axisSquareEta B))

def nativeCornerNormalizedHorizonFamily (S:ℕ→Space)(T:∀n,GlobalTwist (S n))
    (left north:Bool)(r0 δ B d:ℝ)(t:ℕ→ℝ)(n:ℕ):E₂→ℝ:=
  cornerNormalizedPull (nativeCornerSequenceNormalization S T r0 δ B d n) (t n)
    (logCornerw (S n) (T n) left north r0)

theorem nativeCornerSequenceNormalization_ge_one (S:ℕ→Space)(T:∀n,GlobalTwist (S n))
    (r0 δ B d:ℝ)(n:ℕ):
    1≤nativeCornerSequenceNormalization S T r0 δ B d n:=
  nativePolarNormalization_pos (S n) (T n) r0 δ B d

theorem nativeCornerNormalizedSigmaFamily_smooth (S:ℕ→Space)(T:∀n,GlobalTwist (S n))
    (left north:Bool){r0:ℝ}(hr:0<r0)(δ B d:ℝ)(t:ℕ→ℝ)(n:ℕ):
    ContDiff ℝ ∞ (nativeCornerNormalizedSigmaFamily S T left north r0 δ B d t n):=by
  rw [contDiff_iff_contDiffAt]
  intro z
  exact cornerNormalizedPull_smoothAt _ _ (logCornerSigma_smooth_reflected _ _ _ hr).contDiffAt

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
