/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerIndividualWindows
public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisWindowFiniteness
public import TruthMines.Results.KerrDeSitterUniqueness.NativeAwayAxisAxialBounds
import Mathlib.Tactic

/-! # The actual polar-window contradiction normalization

The supremum is taken over the genuine physical open-axis intervals
and the four actual logarithmic corner cylinders. Each individual
supremum is finite. Failure of a uniform bound supplies an actual
fixed-spin sequence with diverging normalizations and a chosen
window attaining a positive fraction of its own normalization.
No convergence or uniform estimate for that sequence is asserted. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- The actual chart and interval used in the polar-window
energy expression. The corner coordinate is logarithmic time;
the two endpoints of an axis interval are physical coordinates. -/
inductive NativePolarWindow where
  | corner (left north:Bool) (t:ℝ)
  | axis (north:Bool) (a b:ℝ)

def NativePolarWindow.Valid (S:Space)(d:ℝ):NativePolarWindow→Prop
  | .corner _ _ t => 0≤t
  | .axis _ a b => d≤a ∧ a≤b ∧ b≤S.μ*Real.pi-d ∧ b-a≤1

/-- Actual (3.1) or (3.2) energy, using ordinary Lebesgue integrals
on the corresponding true window. -/
def nativePolarWindowEnergy (S:Space)(T:GlobalTwist S)(r0 δ B:ℝ):NativePolarWindow→ℝ
  | .corner left north t =>
      let sigma:=logCornerSigma S left north r0
      let W:=logCornerW S T left north r0 (axisSquareEta B)
      let w:=logCornerw S T left north r0
      (∫z in Icc t (t+1)×ˢ Icc 0 (Real.pi/2),
        Real.sqrt (conformalDot 1 sigma sigma z))+
      (∫z in Icc t (t+1)×ˢ Icc 0 (Real.pi/3),-conformalLaplacian 1 W z)+
      (∫z in Icc t (t+1)×ˢ Icc (Real.pi/6) (Real.pi/2),-conformalLaplacian 1 w z)
  | .axis north a b =>
      let K:=nativeOpenAxisWindow S north δ a b
      let P:=physicalTargetPoint S ⁻¹' K
      let G:=nativeOpenAxisGradient S
      let H:=nativeOpenAxisSquareDensity S T north B
      (∫z in P,G (physicalTargetPoint S z))+(∫z in P,H (physicalTargetPoint S z))

def nativePolarWindowValues (S:Space)(T:GlobalTwist S)(r0 δ B d:ℝ):Set ℝ:=
  {e|∃w:NativePolarWindow,w.Valid S d∧nativePolarWindowEnergy S T r0 δ B w=e}

/-- One plus the finite supremum (with zero included to avoid a
negative normalization before nonnegativity is used). -/
def nativePolarNormalization (S:Space)(T:GlobalTwist S)(r0 δ B d:ℝ):ℝ:=
  1+max 0 (sSup (nativePolarWindowValues S T r0 δ B d))

private theorem nativePolarWindowValues_nonempty (S:Space)(T:GlobalTwist S)(r0 δ B d:ℝ):
    (nativePolarWindowValues S T r0 δ B d).Nonempty:=
  ⟨nativePolarWindowEnergy S T r0 δ B (.corner true true 0),.corner true true 0,le_rfl,rfl⟩

private theorem relativeAxisCollar_mono' (north:Bool){r0 δ:ℝ}(h:r0≤δ):
    relativeAxisCollar north r0⊆relativeAxisCollar north δ:=by
  intro p hp
  cases north
  · change p∈Icc 0 Real.pi×ˢ Icc (Real.pi-r0) Real.pi at hp
    change p∈Icc 0 Real.pi×ˢ Icc (Real.pi-δ) Real.pi
    exact ⟨hp.1,by linarith [hp.2.1],hp.2.2⟩
  · change p∈Icc 0 Real.pi×ˢ Icc 0 r0 at hp
    change p∈Icc 0 Real.pi×ˢ Icc 0 δ
    exact ⟨hp.1,hp.2.1,hp.2.2.trans h⟩

/-- Finiteness for one actual background follows from the true
corner and open-axis window bounds, not from a uniform estimate
over a family. -/
theorem nativePolarWindowValues_bddAbove (S:Space)(T:GlobalTwist S)
    {r0 δ B d:ℝ}(hr:0<r0)(hrx:r0≤S.μ*Real.pi/2)(hry:r0≤Real.pi/2)
    (hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)
    (hb:∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B):
    BddAbove (nativePolarWindowValues S T r0 δ B d):=by
  have hcorn(left north:Bool):∃C≥0,∀t:ℝ,0≤t→
      nativePolarWindowEnergy S T r0 δ B (.corner left north t)≤C:=by
    obtain ⟨C,hC,H⟩:=logCornerIndividual_window_finite S T left north hr hrx hry hB
      (fun p hp=>hb north p (relativeAxisCollar_mono' north hrδ hp))
    exact ⟨C,hC,fun t ht=>(H t ht).2.2.2⟩
  have haxis(north:Bool):∃ C≥0,∀a b:ℝ,d≤a→a≤b→b≤S.μ*Real.pi-d→b-a≤1→
      nativePolarWindowEnergy S T r0 δ B (.axis north a b)≤C:=by
    obtain ⟨C,hC,H⟩:=native_openAxis_unitWindow_individual_bound S T north hd hδ hδπ hB (hb north)
    exact ⟨C,hC,fun a b ha hab hB hlen=>(H a b ha hab hB hlen).2.2.2⟩
  choose Cc hCc HCc using hcorn
  choose Ca hCa HCa using haxis
  let C0:=max (Cc false false) (Cc false true)
  let C1:=max (Cc true false) (Cc true true)
  let CA:=max (Ca false) (Ca true)
  let C:=max C0 (max C1 CA)
  refine ⟨C,?_⟩
  rintro e ⟨w,hw,rfl⟩
  cases w with
  | corner left north t =>
      have H:=HCc left north t hw
      cases left <;> cases north
      · exact H.trans ((le_max_left _ _).trans (le_max_left _ _))
      · exact H.trans ((le_max_right _ _).trans (le_max_left _ _))
      · exact H.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
      · exact H.trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
  | axis north a b =>
      have H:=HCa north a b hw.1 hw.2.1 hw.2.2.1 hw.2.2.2
      cases north
      · exact H.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      · exact H.trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

theorem nativePolarNormalization_pos (S:Space)(T:GlobalTwist S)(r0 δ B d:ℝ):
    1≤nativePolarNormalization S T r0 δ B d:=by
  unfold nativePolarNormalization
  exact le_add_of_nonneg_right (le_max_left _ _)

theorem nativePolarWindowEnergy_le_normalization (S:Space)(T:GlobalTwist S)
    {r0 δ B d:ℝ}(hbd:BddAbove (nativePolarWindowValues S T r0 δ B d))
    {w:NativePolarWindow}(hw:w.Valid S d):
    nativePolarWindowEnergy S T r0 δ B w≤nativePolarNormalization S T r0 δ B d:=by
  have H:=le_csSup hbd (show nativePolarWindowEnergy S T r0 δ B w∈nativePolarWindowValues S T r0 δ B d
    from ⟨w,hw,rfl⟩)
  unfold nativePolarNormalization
  exact H.trans ((le_max_right _ _).trans (le_add_of_nonneg_left (by norm_num)))

/-- A diverging individual normalization gives a genuine window
with at least a fixed positive fraction of that normalization. -/
theorem nativePolarWindow_select_large (S:Space)(T:GlobalTwist S)
    {r0 δ B d:ℝ}(hM:4≤nativePolarNormalization S T r0 δ B d):
    ∃w:NativePolarWindow,w.Valid S d∧
      nativePolarNormalization S T r0 δ B d/4<nativePolarWindowEnergy S T r0 δ B w:=by
  by_contra! hn
  have hs:sSup (nativePolarWindowValues S T r0 δ B d)≤nativePolarNormalization S T r0 δ B d/4:=by
    apply csSup_le (nativePolarWindowValues_nonempty S T r0 δ B d)
    rintro e ⟨w,hw,rfl⟩
    exact hn w hw
  have H:max 0 (sSup (nativePolarWindowValues S T r0 δ B d))≤nativePolarNormalization S T r0 δ B d/4:=
    max_le (by linarith) hs
  unfold nativePolarNormalization at hM H
  linarith

/-- Common geometric radii and the already proved actual collar
twist bound in the fixed-spin, bounded-area family. -/
theorem exists_nativePolarWindow_parameters {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδ':δ<Real.pi/2):
    ∃ r0>0,∃ d>0,∃ B≥0,r0≤δ∧r0≤Real.pi/2∧d=r0/4∧
      ∀ (S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
        S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
        r0≤S.μ*Real.pi/2 ∧
        ∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B:=by
  obtain ⟨ε,hε,hfloor⟩:=fixedSpin_modulus_floor hΛ hJ
  obtain ⟨B,hB,HB⟩:=fixedSpin_axisNormalizedTwist_collar_bound (A:=A) hΛ hJ hδ hδ'
  let r0:=min (δ/2) (ε/4)
  have hr:0<r0:=lt_min (by positivity) (by positivity)
  have hrδ:r0≤δ/2:=min_le_left _ _
  have hrε:r0≤ε/4:=min_le_right _ _
  refine ⟨r0,hr,r0/4,by positivity,B,hB,by linarith,by linarith,rfl,?_⟩
  intro S T hS hT hLe hRi
  have hSpin:actualSpin S=T.J:=T.komar _ ⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩
  have hwidth:=hfloor S hS (hSpin.trans hT)
  exact ⟨by linarith,HB S T hS hT hLe hRi⟩

/-- The exact failure-sequence selection at fixed positive
cosmological constant, nonzero spin and bounded areas. The input
is failure of a uniform actual window energy bound; the conclusion
is only the sequence and window selection. -/
theorem exists_nativePolarWindow_failure_sequence {Λ J A δ r0 d B:ℝ}
    (hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)
    (hB:0≤B)(hd:0<d)
    (hparam:∀ (S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      S.horizonAreaLeft≤A→S.horizonAreaRight≤A→ r0≤S.μ*Real.pi/2 ∧
      ∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B)
    (hbad:∀K≥0,∃ (S:Space)(T:GlobalTwist S)(w:NativePolarWindow),
      S.Λ=Λ∧T.J=J∧S.horizonAreaLeft≤A∧S.horizonAreaRight≤A∧w.Valid S d∧
      K<nativePolarWindowEnergy S T r0 δ B w):
    ∃ (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(w:ℕ→NativePolarWindow),
      (∀n,(S n).Λ=Λ∧(T n).J=J∧(S n).horizonAreaLeft≤A∧(S n).horizonAreaRight≤A)∧
      Tendsto (fun n=>nativePolarNormalization (S n) (T n) r0 δ B d) atTop atTop∧
      ∀n,(w n).Valid (S n) d ∧
      nativePolarNormalization (S n) (T n) r0 δ B d/4<
        nativePolarWindowEnergy (S n) (T n) r0 δ B (w n):=by
  have H(n:ℕ):∃(S:Space)(T:GlobalTwist S),
      S.Λ=Λ∧T.J=J∧S.horizonAreaLeft≤A∧S.horizonAreaRight≤A∧
        (n:ℝ)+4<nativePolarNormalization S T r0 δ B d:=by
    obtain ⟨S,T,w,hS,hT,hLe,hRi,hw,he⟩:=hbad ((n:ℝ)+4) (by positivity)
    obtain ⟨hrx,hb⟩:=hparam S T hS hT hLe hRi
    have Hbd:=nativePolarWindowValues_bddAbove S T hr hrx hry hrδ hδ hδπ hB hd hb
    exact ⟨S,T,hS,hT,hLe,hRi,he.trans_le (nativePolarWindowEnergy_le_normalization S T Hbd hw)⟩
  choose S T hS hT hLe hRi hM using H
  have Hwin(n:ℕ):∃w:NativePolarWindow,w.Valid (S n) d∧
      nativePolarNormalization (S n) (T n) r0 δ B d/4<
        nativePolarWindowEnergy (S n) (T n) r0 δ B w:=
    nativePolarWindow_select_large (S n) (T n) (by linarith [hM n,Nat.cast_nonneg (α:=ℝ) n])
  choose w hw hE using Hwin
  refine ⟨S,T,w,fun n=>⟨hS n,hT n,hLe n,hRi n⟩,?_,fun n=>⟨hw n,hE n⟩⟩
  apply tendsto_atTop.2
  intro x
  obtain ⟨N,hN⟩:=exists_nat_gt x
  filter_upwards [eventually_ge_atTop N] with n hn
  exact hN.le.trans ((Nat.cast_le.mpr hn).trans (by linarith [hM n]))

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
