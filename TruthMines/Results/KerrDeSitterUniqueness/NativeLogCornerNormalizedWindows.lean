/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativePolarWindowNormalization
public import TruthMines.Results.KerrDeSitterUniqueness.NativeFiniteWindowCover
import Mathlib.Tactic

/-! # Normalized energies on actual bounded logarithmic corner windows

The genuine individual polar-window normalization controls each of the
three nonnegative corner quantities on an arbitrary bounded time
interval. Integrability follows from a finite union of genuine full unit
windows. The estimates use the actual supremum normalization, not the
individual-background constant in the proof of finiteness.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.WindowEnergy

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem integrable_rectangle_of_unit_windows (A : Set ℝ) (f : OrbitPlane → ℝ)
    {a b : ℝ} (ha : 0≤a) (_hab : a≤b)
    (hunit : ∀ t≥0, IntegrableOn f (Icc t (t+1)×ˢ A) volume) :
    IntegrableOn f (Icc a b×ˢ A) volume := by
  have H (n : ℕ) : IntegrableOn f (Icc a (a+(n:ℝ))×ˢ A) volume := by
    induction n with
    | zero =>
        exact (hunit a ha).mono_set fun p hp => ⟨⟨hp.1.1,by
          have h := hp.1.2
          simp at h
          linarith⟩,hp.2⟩
    | succ n ih =>
        have hcast : (0:ℝ)≤n := Nat.cast_nonneg n
        have hleft : a≤a+(n:ℝ) := by linarith
        have hright : a+(n:ℝ)≤a+(n:ℝ)+1 := by linarith
        have U := ih.union (hunit (a+(n:ℝ)) (ha.trans hleft))
        rw [←Set.union_prod,Icc_union_Icc_eq_Icc hleft hright] at U
        simpa only [Nat.cast_succ, ←add_assoc] using U
  let n := ⌈b-a⌉₊
  have hlen : b≤a+(n:ℝ) := by
    have J : b-a≤(n:ℝ) := Nat.le_ceil _
    linarith
  exact (H n).mono_set fun p hp => ⟨⟨hp.1.1,hp.1.2.trans hlen⟩,hp.2⟩

private theorem normalized_rectangle_of_unit_windows (A : Set ℝ) (f : OrbitPlane → ℝ)
    {a b M : ℝ} (hA : MeasurableSet A) (ha : 0≤a) (hab : a≤b) (hM : 0<M)
    (hn : 0≤ᵐ[volume.restrict (Icc a b×ˢ A)] f)
    (hunit : ∀ t≥0, IntegrableOn f (Icc t (t+1)×ˢ A) volume ∧
      (0≤ᵐ[volume.restrict (Icc t (t+1)×ˢ A)] f) ∧
      (∫ z in Icc t (t+1)×ˢ A,f z)≤M) :
    IntegrableOn f (Icc a b×ˢ A) volume ∧
      (0≤ᵐ[volume.restrict (Icc a b×ˢ A)] f) ∧
      (∫z in Icc a b×ˢ A,f z)/M≤(⌈b-a⌉₊:ℝ)+1 := by
  have hI := integrable_rectangle_of_unit_windows A f ha hab
    (fun t ht => (hunit t ht).1)
  have J := rectangle_integral_le_full_unit_windows A f hA ha hab
    (L:=b-a) le_rfl hM.le hI hunit
  exact ⟨hI,hn,(div_le_iff₀ hM).2 J⟩

private theorem corner_rect_ae_nonneg_of_interior {f : OrbitPlane → ℝ}
    {a b l u : ℝ} (h : ∀z∈Icc a b×ˢ Ioo l u,0≤f z) :
    0≤ᵐ[volume.restrict (Icc a b×ˢ Icc l u)] f := by
  have E : (Icc a b×ˢ Ioo l u : Set OrbitPlane)=ᵐ[volume] Icc a b×ˢ Icc l u := by
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Filter.EventuallyEq.rfl Ioo_ae_eq_Icc
  rw [←Measure.restrict_congr_set E]
  exact (ae_restrict_mem (measurableSet_Icc.prod measurableSet_Ioo)).mono h

/-- The actual three individual quantities of (3.1) divided by their
own positive polar-window normalization are integrable, nonnegative
almost everywhere and bounded on every actual bounded logarithmic
corner window by its finite unit-cover count. -/
theorem nativeLogCorner_normalized_window_bounds (S : Space) (T : GlobalTwist S)
    (left north : Bool) {r0 δ B d : ℝ} (hr : 0<r0) (hrx : r0≤S.μ*Real.pi/2)
    (hry : r0≤Real.pi/2) (hrδ : r0≤δ) (hδ : 0<δ) (hδπ : δ<Real.pi)
    (hB : 0≤B) (hd : 0<d)
    (hb : ∀north p,p∈relativeAxisCollar north δ→
      |nativeAxisNormalizedTwist S T north p|≤B)
    {a b : ℝ} (ha : 0≤a) (hab : a≤b) :
    let M := nativePolarNormalization S T r0 δ B d
    let sigma := logCornerSigma S left north r0
    let W := logCornerW S T left north r0 (axisSquareEta B)
    let w := logCornerw S T left north r0
    let F := fun z => Real.sqrt (conformalDot 1 sigma sigma z)
    let H := fun z => -conformalLaplacian 1 W z
    let G := fun z => -conformalLaplacian 1 w z
    (IntegrableOn F (Icc a b×ˢ Icc 0 (Real.pi/2)) volume ∧
      (0≤ᵐ[volume.restrict (Icc a b×ˢ Icc 0 (Real.pi/2))] F) ∧
      (∫z in Icc a b×ˢ Icc 0 (Real.pi/2),F z)/M≤(⌈b-a⌉₊:ℝ)+1) ∧
    (IntegrableOn H (Icc a b×ˢ Icc 0 (Real.pi/3)) volume ∧
      (0≤ᵐ[volume.restrict (Icc a b×ˢ Icc 0 (Real.pi/3))] H) ∧
      (∫z in Icc a b×ˢ Icc 0 (Real.pi/3),H z)/M≤(⌈b-a⌉₊:ℝ)+1) ∧
    (IntegrableOn G (Icc a b×ˢ Icc (Real.pi/6) (Real.pi/2)) volume ∧
      (0≤ᵐ[volume.restrict (Icc a b×ˢ Icc (Real.pi/6) (Real.pi/2))] G) ∧
      (∫z in Icc a b×ˢ Icc (Real.pi/6) (Real.pi/2),G z)/M≤(⌈b-a⌉₊:ℝ)+1) := by
  let M := nativePolarNormalization S T r0 δ B d
  let sigma := logCornerSigma S left north r0
  let W := logCornerW S T left north r0 (axisSquareEta B)
  let w := logCornerw S T left north r0
  let F : OrbitPlane→ℝ := fun z => Real.sqrt (conformalDot 1 sigma sigma z)
  let H : OrbitPlane→ℝ := fun z => -conformalLaplacian 1 W z
  let G : OrbitPlane→ℝ := fun z => -conformalLaplacian 1 w z
  have hM : 0<M := (by norm_num : (0:ℝ)<1).trans_le
    (nativePolarNormalization_pos S T r0 δ B d)
  have hb0 : ∀p∈relativeAxisCollar north r0,|nativeAxisNormalizedTwist S T north p|≤B := by
    intro p hp
    apply hb north p
    cases north
    · change p∈Icc 0 Real.pi×ˢ Icc (Real.pi-r0) Real.pi at hp
      change p∈Icc 0 Real.pi×ˢ Icc (Real.pi-δ) Real.pi
      exact ⟨hp.1,by linarith [hp.2.1],hp.2.2⟩
    · change p∈Icc 0 Real.pi×ˢ Icc 0 r0 at hp
      change p∈Icc 0 Real.pi×ˢ Icc 0 δ
      exact ⟨hp.1,hp.2.1,hp.2.2.trans hrδ⟩
  obtain ⟨_,_,hpt⟩ := logCornerIndividual_pointwise_bound S T left north hr hrx hry hB hb0
  obtain ⟨_,_,hI⟩ := logCornerIndividual_window_finite S T left north hr hrx hry hB hb0
  have hbd := nativePolarWindowValues_bddAbove S T hr hrx hry hrδ hδ hδπ hB hd hb
  have nnF (s t : ℝ) : 0≤ᵐ[volume.restrict (Icc s t×ˢ Icc 0 (Real.pi/2))] F :=
    Eventually.of_forall (fun _ => Real.sqrt_nonneg _)
  have nnH (s t : ℝ) (hs : 0≤s) :
      0≤ᵐ[volume.restrict (Icc s t×ˢ Icc 0 (Real.pi/3))] H := by
    apply corner_rect_ae_nonneg_of_interior
    intro z hz
    exact ((hpt z (hs.trans hz.1.1) ⟨hz.2.1,by linarith [hz.2.2,Real.pi_pos]⟩).2.1
      hz.2.2.le).1
  have nnG (s t : ℝ) (hs : 0≤s) :
      0≤ᵐ[volume.restrict (Icc s t×ˢ Icc (Real.pi/6) (Real.pi/2))] G := by
    apply corner_rect_ae_nonneg_of_interior
    intro z hz
    exact ((hpt z (hs.trans hz.1.1) ⟨by linarith [hz.2.1,Real.pi_pos],hz.2.2⟩).2.2
      hz.2.1.le).1
  have unit (t : ℝ) (ht : 0≤t) :
      (IntegrableOn F (Icc t (t+1)×ˢ Icc 0 (Real.pi/2)) volume ∧
        (0≤ᵐ[volume.restrict (Icc t (t+1)×ˢ Icc 0 (Real.pi/2))] F) ∧
        (∫z in Icc t (t+1)×ˢ Icc 0 (Real.pi/2),F z)≤M) ∧
      (IntegrableOn H (Icc t (t+1)×ˢ Icc 0 (Real.pi/3)) volume ∧
        (0≤ᵐ[volume.restrict (Icc t (t+1)×ˢ Icc 0 (Real.pi/3))] H) ∧
        (∫z in Icc t (t+1)×ˢ Icc 0 (Real.pi/3),H z)≤M) ∧
      (IntegrableOn G (Icc t (t+1)×ˢ Icc (Real.pi/6) (Real.pi/2)) volume ∧
        (0≤ᵐ[volume.restrict (Icc t (t+1)×ˢ Icc (Real.pi/6) (Real.pi/2))] G) ∧
        (∫z in Icc t (t+1)×ˢ Icc (Real.pi/6) (Real.pi/2),G z)≤M) := by
    obtain ⟨iF,iH,iG,_⟩ := hI t ht
    have nF := nnF t (t+1)
    have nH := nnH t (t+1) ht
    have nG := nnG t (t+1) ht
    have xF := setIntegral_nonneg_of_ae_restrict nF
    have xH := setIntegral_nonneg_of_ae_restrict nH
    have xG := setIntegral_nonneg_of_ae_restrict nG
    have E := nativePolarWindowEnergy_le_normalization S T hbd
      (w := .corner left north t) ht
    change (∫z in Icc t (t+1)×ˢ Icc 0 (Real.pi/2),F z)+
      (∫z in Icc t (t+1)×ˢ Icc 0 (Real.pi/3),H z)+
      (∫z in Icc t (t+1)×ˢ Icc (Real.pi/6) (Real.pi/2),G z)≤M at E
    exact ⟨⟨iF,nF,by linarith only [E,xH,xG]⟩,
      ⟨iH,nH,by linarith only [E,xF,xG]⟩,
      ⟨iG,nG,by linarith only [E,xF,xH]⟩⟩
  exact ⟨normalized_rectangle_of_unit_windows _ F measurableSet_Icc ha hab hM
      (nnF a b) (fun t ht => (unit t ht).1),
    normalized_rectangle_of_unit_windows _ H measurableSet_Icc ha hab hM
      (nnH a b ha) (fun t ht => (unit t ht).2.1),
    normalized_rectangle_of_unit_windows _ G measurableSet_Icc ha hab hM
      (nnG a b ha) (fun t ht => (unit t ht).2.2)⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
