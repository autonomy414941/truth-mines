/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerRawRectangleAnchor
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerUniformGoodTrace
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerRawRectangleAnchor
import Mathlib.Tactic

/-! # Uniform actual raw anchored corner rectangle moments

The actual compact gradient estimate and fixed-band good trace supply
the existing genuine edge-anchor theorem on each of the two
overlapping rectangles. The common constants precede the background
and reference time; the normalization ceiling remains explicit. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory
open scoped ContDiff Topology
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- On each actual fixed edge rectangle, both raw gradient moments
and the value moment of the raw potential relative to the shared
reference are bounded by one uniform constant. -/
theorem nativeCorner_uniform_raw_rectangle_anchor
    {r0 δ B d Mmax a b : ℝ} (hr : 0<r0) (hry : r0≤Real.pi/2) (hrδ : r0≤δ)
    (hδ : 0<δ) (hδπ : δ<Real.pi) (hB : 0≤B) (hd : 0<d) (hMmax : 0≤Mmax) (hab : a<b) :
    ∃tmin≥1,∃N≥0,∀ (S:Space) (T:GlobalTwist S) (left north upper:Bool) (t_ref:ℝ)
      (_ht:tmin≤t_ref) (_hrx:r0≤S.μ*Real.pi/2)
      (_hb:∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B)
      (_hM:nativePolarNormalization S T r0 δ B d≤Mmax),
      let K:=cornerPackedRect a b (cornerAnchorLower upper) (cornerAnchorLower upper+cornerAnchorWidth upper)
      let q:=cornerNormalizedPull 1 t_ref (cornerRetainedOrbitW S T left north upper r0 B)
      let s:=cornerNormalizedPull 1 t_ref (logCornerSigma S left north r0)
      let m:=nativeCornerRetainedReference S T left north r0 t_ref
      (IntegrableOn (fun z=>‖planarGradient q z‖^(3/2:ℝ)) K volume ∧
        (∫z in K,‖planarGradient q z‖^(3/2:ℝ))≤N) ∧
      (IntegrableOn (fun z=>‖planarGradient s z‖^(3/2:ℝ)) K volume ∧
        (∫z in K,‖planarGradient s z‖^(3/2:ℝ))≤N) ∧
      (IntegrableOn (fun z=>|q z-m|^(3/2:ℝ)) K volume ∧
        (∫z in K,|q z-m|^(3/2:ℝ))≤N) := by
  let K (upper:Bool) := cornerPackedRect a b (cornerAnchorLower upper)
    (cornerAnchorLower upper+cornerAnchorWidth upper)
  have hK (upper:Bool) : IsCompact (K upper) := cornerPackedRect_compact _ _ _ _
  obtain ⟨t0,ht0,E0,hE0,H0⟩ := nativeCorner_raw_compact_moments
    hr hry hrδ hδ hδπ hB hd hMmax (hK false) (cornerAnchor_rect_in_patch false a b)
  obtain ⟨t1,ht1,E1,hE1,H1⟩ := nativeCorner_raw_compact_moments
    hr hry hrδ hδ hδπ hB hd hMmax (hK true) (cornerAnchor_rect_in_patch true a b)
  obtain ⟨t2,ht2,C,hC,HG⟩ := nativeCorner_uniform_fixed_band_goodTrace hr hry hrδ hδ hδπ hB hd hMmax hab
  let E := max E0 E1
  have hE:0≤E := hE0.trans (le_max_left _ _)
  have hm0:0<(b-a)/2 := by linarith
  obtain ⟨A0,hA0,HA0⟩ := nativeCorner_raw_rectangle_anchor false hab hE hC hm0
  obtain ⟨A1,hA1,HA1⟩ := nativeCorner_raw_rectangle_anchor true hab hE hC hm0
  let tmin:=max (max t0 t1) (max t2 (1-a))
  let N:=max E (max A0 A1)
  refine ⟨tmin,(ht0.trans (le_max_left _ _)).trans (le_max_left _ _),N,hE.trans (le_max_left _ _),?_⟩
  intro S T left north upper t_ref ht hrx hb hM
  have ht0' : t0≤t_ref := ((le_max_left t0 t1).trans (le_max_left _ _)).trans ht
  have ht1' : t1≤t_ref := ((le_max_right t0 t1).trans (le_max_left _ _)).trans ht
  have ht2' : t2≤t_ref := ((le_max_left t2 (1-a)).trans (le_max_right _ _)).trans ht
  have ht3' : 1-a≤t_ref := ((le_max_right t2 (1-a)).trans (le_max_right _ _)).trans ht
  have hta : 0<t_ref+a := by linarith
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
  obtain ⟨good,hgm,hgs,hgv,hgt⟩ := HG S T left north upper t_ref ht2' hrx hb hM
  cases upper
  · obtain ⟨_,_,⟨iQ,bQ⟩,⟨iS,bS⟩⟩ := H0 S T left north t_ref ht0' hrx hb hM
    obtain ⟨iV,bV⟩ := HA0 S T left north r0 B t_ref hr hrx' hry' hB htwist hta iQ
      (bQ.trans (le_max_left _ _)) good hgm hgs hgv hgt
    have hEN:E0≤N := (le_max_left E0 E1).trans (le_max_left _ _)
    have hAN:A0≤N := (le_max_left A0 A1).trans (le_max_right _ _)
    exact ⟨⟨iQ,bQ.trans hEN⟩,⟨iS,bS.trans hEN⟩,⟨iV,bV.trans hAN⟩⟩
  · obtain ⟨_,_,⟨iQ,bQ⟩,⟨iS,bS⟩⟩ := H1 S T left north t_ref ht1' hrx hb hM
    obtain ⟨iV,bV⟩ := HA1 S T left north r0 B t_ref hr hrx' hry' hB htwist hta iQ
      (bQ.trans (le_max_right _ _)) good hgm hgs hgv hgt
    have hEN:E1≤N := (le_max_right E0 E1).trans (le_max_left _ _)
    have hAN:A1≤N := (le_max_right A0 A1).trans (le_max_right _ _)
    exact ⟨⟨iQ,bQ.trans hEN⟩,⟨iS,bS.trans hEN⟩,⟨iV,bV.trans hAN⟩⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
