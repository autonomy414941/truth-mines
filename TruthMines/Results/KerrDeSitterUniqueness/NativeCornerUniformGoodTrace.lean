/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerRawCompactBandMoments
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerFixedBandGoodTrace
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerEscapingTraceGeometry
import Mathlib.Tactic

/-! # Actual fixed-band good edge under the normalization ceiling

The verified raw band moments supply the true fixed-band trace
theorem for either edge, with a common reference and uniform
constants chosen before the individual background and time.
The actual normalization ceiling is kept explicit. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- For any fixed interval, both actual edges admit a good measurable
subset of at least half its length, with a uniform logarithmic
trace bound relative to the same native corner reference. -/
theorem nativeCorner_uniform_fixed_band_goodTrace
    {r0 δ B d Mmax a b : ℝ} (hr : 0<r0) (hry : r0≤Real.pi/2) (hrδ : r0≤δ)
    (hδ : 0<δ) (hδπ : δ<Real.pi) (hB : 0≤B) (hd : 0<d) (hMmax : 0≤Mmax) (hab : a<b) :
    ∃tmin≥1,∃C≥0,∀ (S:Space) (T:GlobalTwist S) (left north upper:Bool) (t_ref:ℝ)
      (_ht:tmin≤t_ref) (_hrx:r0≤S.μ*Real.pi/2)
      (_hb:∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B)
      (_hM:nativePolarNormalization S T r0 δ B d≤Mmax),
      ∃ good:Set ℝ,MeasurableSet good ∧ good⊆Icc a b ∧ (b-a)/2≤volume.real good ∧
        ∀s∈good,|Real.log |orbD 1 (logCornerR S T left north r0)
          (t_ref+s,cornerNormalOffset upper)|-
          nativeCornerRetainedReference S T left north r0 t_ref|≤C := by
  let h₀:=Real.pi/32
  have hh₀:0<h₀ := by dsimp [h₀];positivity
  have hsmall:h₀<Real.pi/16 := by dsimp [h₀];linarith [Real.pi_pos]
  obtain ⟨t0,ht0,N0,hN0,H0⟩ := nativeCorner_raw_band_moments (a:=a) (b:=b)
    hr hry hrδ hδ hδπ hB hd hMmax false hsmall
  obtain ⟨t1,ht1,N1,hN1,H1⟩ := nativeCorner_raw_band_moments (a:=a) (b:=b)
    hr hry hrδ hδ hδπ hB hd hMmax true hsmall
  let N:=max N0 N1
  let tmin:=max (max t0 t1) (max (Real.pi/2) (Real.pi/2-a))
  have hN:0≤N := hN0.trans (le_max_left _ _)
  obtain ⟨h,hh,hhle,C,hC,H⟩ := actualCorner_fixed_band_goodTrace hB hN hN hab hh₀ hsmall
  refine ⟨tmin,(ht0.trans (le_max_left _ _)).trans (le_max_left _ _),C,hC,?_⟩
  intro S T left north upper t_ref ht hrx hb hM
  have ht0' : t0≤t_ref := ((le_max_left t0 t1).trans (le_max_left _ _)).trans ht
  have ht1' : t1≤t_ref := ((le_max_right t0 t1).trans (le_max_left _ _)).trans ht
  have htr : Real.pi/2≤t_ref :=
    ((le_max_left (Real.pi/2) (Real.pi/2-a)).trans (le_max_right _ _)).trans ht
  have hta : Real.pi/2-a≤t_ref :=
    ((le_max_right (Real.pi/2) (Real.pi/2-a)).trans (le_max_right _ _)).trans ht
  have hts : ∀s∈Icc a b,Real.pi/2≤t_ref+s := by
    intro s hs
    linarith [hs.1,hta]
  have hrx' : r0<S.μ*Real.pi := by nlinarith [mul_pos S.μ_pos Real.pi_pos]
  have hry' : r0<Real.pi := by linarith [Real.pi_pos]
  have htwist : ∀p∈relativeAxisCollar north r0,|nativeAxisNormalizedTwist S T north p|≤B := by
    intro p hp
    apply hb north p
    cases north
    · change p∈Icc 0 Real.pi×ˢ Icc (Real.pi-r0) Real.pi at hp
      change p∈Icc 0 Real.pi×ˢ Icc (Real.pi-δ) Real.pi
      exact ⟨hp.1,by linarith [hp.2.1],hp.2.2⟩
    · change p∈Icc 0 Real.pi×ˢ Icc 0 r0 at hp
      change p∈Icc 0 Real.pi×ˢ Icc 0 δ
      exact ⟨hp.1,hp.2.1,hp.2.2.trans hrδ⟩
  cases upper
  · obtain ⟨⟨iF,bF⟩,⟨iG,_⟩,⟨iP,bP⟩⟩ := H0 S T left north t_ref ht0' hrx hb hM
    simpa only [nativeCornerRetainedReference] using
      H S T left north false r0 t_ref hr hrx' hry' htr hts htwist iF iG iP
        (bF.trans (le_max_left _ _)) (bP.trans (le_max_left _ _))
  · obtain ⟨⟨iF,bF⟩,⟨iG,_⟩,⟨iP,bP⟩⟩ := H1 S T left north t_ref ht1' hrx hb hM
    simpa only [nativeCornerRetainedReference] using
      H S T left north true r0 t_ref hr hrx' hry' htr hts htwist iF iG iP
        (bF.trans (le_max_right _ _)) (bP.trans (le_max_right _ _))

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
