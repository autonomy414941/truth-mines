/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerNormalizedWindows
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerWidePatchBounds
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerReflectedPatchBounds
import Mathlib.Tactic

/-! # Actual normalized mass bounds on both reflected corner patches

The linear interval cost is the cost of a finite collection of true
unit windows. Reflection doubles the one-sided integrals. The source
and gradient densities retain their actual smooth and coercive
definitions, including the appropriate regular edge. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Function
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- The literal two chart patches of (3.1), with their normalized
source and common gradient bounds. -/
theorem nativeLogCorner_reflected_window_bounds (S:Space)(T:GlobalTwist S)(left north:Bool)
    {r0 δ B d:ℝ}(hr:0<r0)(hrx:r0≤S.μ*Real.pi/2)(hry:r0≤Real.pi/2)
    (hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)
    (hb:∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B)
    {a b:ℝ}(ha:0≤a)(hab:a≤b):
    let M:=nativePolarNormalization S T r0 δ B d
    let K:=2*((⌈b-a⌉₊:ℝ)+1)
    ReflectedCornerPatchBounds M K (axisDefectConstant B) (nativeCornerAxisReflectedRect a b)
      (logCornerW S T left north r0 (axisSquareEta B)) (logCornerSigma S left north r0) ∧
    ReflectedCornerPatchBounds M K 1 (nativeCornerHorizonReflectedRect a b)
      (logCornerw S T left north r0) (logCornerSigma S left north r0):=by
  let M:=nativePolarNormalization S T r0 δ B d
  let K:ℝ:=(⌈b-a⌉₊:ℝ)+1
  let F:=fun z=>Real.sqrt (conformalDot 1 (logCornerSigma S left north r0) (logCornerSigma S left north r0) z)
  have hM:1≤M:=nativePolarNormalization_pos S T r0 δ B d
  have hMp:0<M:=by linarith
  have hX:r0<S.μ*Real.pi:=by nlinarith [mul_pos S.μ_pos Real.pi_pos]
  have hY:r0<Real.pi:=by linarith [Real.pi_pos]
  have hK:0≤K:=by dsimp [K];positivity
  have hb' : ∀p∈relativeAxisCollar north r0,|nativeAxisNormalizedTwist S T north p|≤B:=by
    intro p hp
    apply hb north p
    cases north
    · change p∈Icc 0 Real.pi×ˢ Icc (Real.pi-r0) Real.pi at hp
      change p∈Icc 0 Real.pi×ˢ Icc (Real.pi-δ) Real.pi
      exact ⟨hp.1,by linarith [hp.2.1],hp.2.2⟩
    · change p∈Icc 0 Real.pi×ˢ Icc 0 r0 at hp
      exact ⟨hp.1,hp.2.1,hp.2.2.trans hrδ⟩
  obtain ⟨⟨hF,hF0,hFM⟩,⟨hH,_,hHM⟩,⟨hG,_,hGM⟩⟩:=
    nativeLogCorner_normalized_window_bounds S T left north hr hrx hry hrδ hδ hδπ hB hd hb ha hab
  have hsubA:Icc a b×ˢ Icc 0 (Real.pi/3)⊆Icc a b×ˢ Icc 0 (Real.pi/2):=by
    intro p hp
    exact ⟨hp.1,hp.2.1,by linarith [hp.2.2,Real.pi_pos]⟩
  obtain ⟨hFA,hFAM⟩:=normalized_mass_subset hMp hF hF0 hsubA hFM
  have hsubH:Icc a b×ˢ Icc (Real.pi/6) (Real.pi/2)⊆Icc a b×ˢ Icc 0 (Real.pi/2):=by
    intro p hp
    exact ⟨hp.1,(by positivity:0≤Real.pi/6).trans hp.2.1,hp.2.2⟩
  obtain ⟨hFH,hFHM⟩:=normalized_mass_subset hMp hF hF0 hsubH hFM
  refine ⟨logCornerAxis_reflected_patch_of_half S T left north hr hX hY hB hb' hM hK ha
    (by positivity) (by linarith [Real.pi_pos]) hFA hH hFAM hHM,?_⟩
  have H:=logCornerHorizon_reflected_patch_of_half S T left north hr hX hY hM hK ha
    (by positivity:0<Real.pi/6) (by linarith [Real.pi_pos]) hFH hG hFHM hGM
  rw [show Real.pi-Real.pi/6=5*Real.pi/6 by ring] at H
  exact H

/-- Actual wider patches for every selected translated window whose
left endpoint is at least one. Both the original masses and the
middle-density mass are now supplied by their actual theorems. -/
theorem nativeLogCorner_wide_reflected_window_bounds {B:ℝ}(hB:0≤B):
    ∃C≥1,∀(S:Space)(T:GlobalTwist S)(left north:Bool){r0 δ d:ℝ},
      0<r0 → r0≤S.μ*Real.pi/2 → r0≤Real.pi/2 → r0≤δ → 0<δ → δ<Real.pi → 0<d →
      (∀north p,p∈relativeAxisCollar north δ → |nativeAxisNormalizedTwist S T north p|≤B) →
      ∀a b:ℝ,1≤a → a≤b →
      let M:=nativePolarNormalization S T r0 δ B d
      let K:=2*(C*((⌈b-a⌉₊:ℝ)+1))
      ReflectedCornerPatchBounds M K (axisDefectConstant B) (nativeCornerAxisWideRect a b)
        (logCornerW S T left north r0 (axisSquareEta B)) (logCornerSigma S left north r0) ∧
      ReflectedCornerPatchBounds M K 1 (nativeCornerHorizonWideRect a b)
        (logCornerw S T left north r0) (logCornerSigma S left north r0):=by
  obtain ⟨C0,hC0,hC⟩:=logCornerMiddle_density_window_bound
  let C:=cornerWideMassFactor B C0
  have hC1:1≤C:=by
    unfold C cornerWideMassFactor
    exact le_add_of_nonneg_right (mul_nonneg
      ((show 0≤40*(11+8*B^2) by positivity).trans (le_max_left _ _)) (by linarith))
  refine ⟨C,hC1,?_⟩
  intro S T left north r0 δ d hr hrx hry hrδ hδ hδπ hd hb a b ha hab
  let M:=nativePolarNormalization S T r0 δ B d
  let N:ℝ:=(⌈b-a⌉₊:ℝ)+1
  have hM:1≤M:=nativePolarNormalization_pos S T r0 δ B d
  have hN:0≤N:=by dsimp [N];positivity
  have ha0:0≤a:=by linarith
  have hX:r0<S.μ*Real.pi:=by nlinarith [mul_pos S.μ_pos Real.pi_pos]
  have hY:r0<Real.pi:=by linarith [Real.pi_pos]
  have hb' : ∀p∈relativeAxisCollar north r0,|nativeAxisNormalizedTwist S T north p|≤B:=by
    intro p hp
    apply hb north p
    cases north
    · change p∈Icc 0 Real.pi×ˢ Icc (Real.pi-r0) Real.pi at hp
      change p∈Icc 0 Real.pi×ˢ Icc (Real.pi-δ) Real.pi
      exact ⟨hp.1,by linarith [hp.2.1],hp.2.2⟩
    · change p∈Icc 0 Real.pi×ˢ Icc 0 r0 at hp
      exact ⟨hp.1,hp.2.1,hp.2.2.trans hrδ⟩
  exact logCorner_wide_reflected_patch_of_masses S T left north hr hX hY hB hb' hM hN hC0 ha0
    (nativeLogCorner_normalized_window_bounds S T left north hr hrx hry hrδ hδ hδπ hB hd hb ha0 hab)
    (hC S T left north hr hX hY a b ha hab)

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
