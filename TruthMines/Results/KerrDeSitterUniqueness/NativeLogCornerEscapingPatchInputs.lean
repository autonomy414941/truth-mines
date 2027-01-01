/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerReflectedWindowBounds
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerDiskCover
import Mathlib.Tactic

/-! # Actual patch inputs along escaping selected corner times

The wide reflected mass bound applies on the exact enclosing
rectangle of every named disk, eventually because the selected
time tends to infinity. The interval cost is constant along the
sequence. This supplies the actual source and gradient defect
inputs to the local compactness estimate, not its limiting result. -/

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

theorem nativeCornerEscaping_patch_inputs (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(left north:Bool)
    {r0 δ B d:ℝ}(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)
    (hB:0≤B)(hd:0<d)
    (hparam:∀n,r0≤(S n).μ*Real.pi/2 ∧
      ∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S n) (T n) north p|≤B)
    (t:ℕ→ℝ)(ht:Tendsto t atTop atTop)
    (A:NativeCornerStripDiskCover (-(5*Real.pi/12)) (5*Real.pi/12))
    (H:NativeCornerStripDiskCover (Real.pi/12) (11*Real.pi/12)):
    (∀j,∃K≥0,∀ᶠ n in atTop,
      let a:=t n+A.center j 0-4*A.radius j
      let b:=t n+A.center j 0+4*A.radius j
      ReflectedCornerPatchBounds (nativeCornerSequenceNormalization S T r0 δ B d n) K
        (axisDefectConstant B) (nativeCornerAxisWideRect a b)
        (logCornerW (S n) (T n) left north r0 (axisSquareEta B)) (logCornerSigma (S n) left north r0)∧
      closedBall (A.center j) (4*A.radius j)⊆cornerShiftEquiv (t n) ⁻¹'(nativeCornerAxisWideRect a b))∧
    (∀j,∃K≥0,∀ᶠ n in atTop,
      let a:=t n+H.center j 0-4*H.radius j
      let b:=t n+H.center j 0+4*H.radius j
      ReflectedCornerPatchBounds (nativeCornerSequenceNormalization S T r0 δ B d n) K
        1 (nativeCornerHorizonWideRect a b)
        (logCornerw (S n) (T n) left north r0) (logCornerSigma (S n) left north r0)∧
      closedBall (H.center j) (4*H.radius j)⊆cornerShiftEquiv (t n) ⁻¹'(nativeCornerHorizonWideRect a b)):=by
  obtain ⟨C,hC,hWide⟩:=nativeLogCorner_wide_reflected_window_bounds hB
  constructor
  · intro j
    let K:=2*(C*((⌈8*A.radius j⌉₊:ℝ)+1))
    have hK:0≤K:=by dsimp [K];positivity
    refine ⟨K,hK,?_⟩
    filter_upwards [cornerEscaping_translated_interval_eventually t ht (A.center j) (A.positive j).le] with n hn
    let a:=t n+A.center j 0-4*A.radius j
    let b:=t n+A.center j 0+4*A.radius j
    have ha:1≤a:=hn.1
    have hab:a≤b:=hn.2.1
    have hlen:b-a=8*A.radius j:=hn.2.2
    have h:= (hWide (S n) (T n) left north hr (hparam n).1 hry hrδ hδ hδπ hd
      (hparam n).2 a b ha hab).1
    rw [hlen] at h
    refine ⟨h,?_⟩
    exact cornerShift_closedBall_rectangle (t n) (A.center j)
      (A.lowerMargin j).le (A.upperMargin j).le
  · intro j
    let K:=2*(C*((⌈8*H.radius j⌉₊:ℝ)+1))
    have hK:0≤K:=by dsimp [K];positivity
    refine ⟨K,hK,?_⟩
    filter_upwards [cornerEscaping_translated_interval_eventually t ht (H.center j) (H.positive j).le] with n hn
    let a:=t n+H.center j 0-4*H.radius j
    let b:=t n+H.center j 0+4*H.radius j
    have ha:1≤a:=hn.1
    have hab:a≤b:=hn.2.1
    have hlen:b-a=8*H.radius j:=hn.2.2
    have h:= (hWide (S n) (T n) left north hr (hparam n).1 hry hrδ hδ hδπ hd
      (hparam n).2 a b ha hab).2
    rw [hlen] at h
    refine ⟨h,?_⟩
    exact cornerShift_closedBall_rectangle (t n) (H.center j)
      (H.lowerMargin j).le (H.upperMargin j).le

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
