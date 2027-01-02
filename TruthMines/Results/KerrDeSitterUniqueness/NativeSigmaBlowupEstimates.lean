/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeSigmaBlowupSelection
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskPositivePotentialHarnack
import Mathlib.Tactic

/-! # Actual fields and Harnack estimates in the first blow-up

The normalized lapse has a uniformly bounded nonnegative potential
and value one at the origin. The genuine local Harnack estimate
therefore gives bounds for the lapse and its logarithmic drift. The
same physical interior windows give an actual uniform energy integral
on every fixed rescaled disk.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff BigOperators Laplacian
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift.NativeSigmaBlowup

variable {Λ J L c d : ℝ} (B : NativeSigmaBlowup Λ J L c d)

theorem fields_smoothAt (n : ℕ) (z : E₂)
    (hz : blowupAffine (B.center n) (B.scale n) z∈interiorDomain2 (B.space n)) :
    ContDiffAt ℝ ∞ (B.ρ n) z ∧ ContDiffAt ℝ ∞ (B.p n) z ∧
    ContDiffAt ℝ ∞ (B.q n) z ∧ ContDiffAt ℝ ∞ (B.Y n) z ∧
    ContDiffAt ℝ ∞ (B.σ n) z := by
  have hs (i : Fin 4) :=
    (physicalCoord_smoothOn (B.space n) (B.twist n) i).contDiffAt
      ((interiorDomain2_open (B.space n)).mem_nhds hz)
  have h0 : ContDiffAt ℝ ∞ (B.ρ n) z := blowupScalar_smoothAt (hs 0)
  have h1 : ContDiffAt ℝ ∞ (B.p n) z := blowupScalar_smoothAt (hs 1)
  have h2 : ContDiffAt ℝ ∞ (B.q n) z := blowupScalar_smoothAt (hs 2)
  have h3 : ContDiffAt ℝ ∞ (B.Y n) z := blowupScalar_smoothAt (hs 3)
  refine ⟨h0,h1,h2,h3,?_⟩
  exact h2.sub h1

theorem fields_smoothOn (n : ℕ) {R : ℝ}
    (hw : ball (B.center n) (B.scale n*R)⊆interiorDomain2 (B.space n)) :
    ContDiffOn ℝ ∞ (B.ρ n) (ball 0 R) ∧ ContDiffOn ℝ ∞ (B.p n) (ball 0 R) ∧
    ContDiffOn ℝ ∞ (B.q n) (ball 0 R) ∧ ContDiffOn ℝ ∞ (B.Y n) (ball 0 R) ∧
    ContDiffOn ℝ ∞ (B.σ n) (ball 0 R) := by
  have H (z : E₂) (hz : z∈ball 0 R) :=
    B.fields_smoothAt n z (hw (blowupAffine_mem_ball (B.scalePos n) hz))
  exact ⟨fun z hz=>(H z hz).1.contDiffWithinAt,
    fun z hz=>(H z hz).2.1.contDiffWithinAt,
    fun z hz=>(H z hz).2.2.1.contDiffWithinAt,
    fun z hz=>(H z hz).2.2.2.1.contDiffWithinAt,
    fun z hz=>(H z hz).2.2.2.2.contDiffWithinAt⟩

/-- The actual normalized logarithmic drift, not an auxiliary field. -/
def drift (n : ℕ) (z : E₂) (i : Fin 2) : ℝ := partialDeriv i (B.ρ n) z/B.ρ n z

theorem equations (n : ℕ) (z : E₂)
    (hz : blowupAffine (B.center n) (B.scale n) z∈interiorDomain2 (B.space n)) :
    Δ (B.ρ n) z= -2*B.potential n z*B.ρ n z ∧
    Δ (B.p n) z= -(∑ i : Fin 2,B.drift n z i*partialDeriv i (B.p n) z)-
      2*(∑ i : Fin 2,(hyperbolicZ (B.p n) (B.Y n) i z)^2)-B.potential n z ∧
    Δ (B.q n) z= -physicalGradientDot (B.p n) (B.p n) z-
      (∑ i : Fin 2,(hyperbolicZ (B.p n) (B.Y n) i z)^2)-B.potential n z ∧
    Δ (B.Y n) z= -(∑ i : Fin 2,B.drift n z i*partialDeriv i (B.Y n) z)+
      4*physicalGradientDot (B.p n) (B.Y n) z := by
  have H := nativeBlowupEquations (B.space n) (B.twist n) (B.scalePos n)
    (B.centerInterior n) hz
  dsimp only at H
  rw [B.fixedLambda n] at H
  have he (f : E₂→ℝ) :
      physicalGradientDot (B.ρ n) f z/B.ρ n z=
      ∑ i : Fin 2,B.drift n z i*partialDeriv i f z := by
    unfold physicalGradientDot drift
    simp only [Fin.sum_univ_two]
    ring
  change _∧_∧_∧_ at H
  refine ⟨H.1,?_,H.2.2.1,?_⟩
  · rw [←he,←neg_div]
    exact H.2.1
  · rw [←he,←neg_div]
    exact H.2.2.2

theorem local_equations {R : ℝ} (hR : 0<R) :
    ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (B.p n) (ball 0 R) ∧
      ContDiffOn ℝ ∞ (B.Y n) (ball 0 R) ∧
      ∀z∈ball (0:E₂) R,
        Δ (B.p n) z= -(∑ i : Fin 2,B.drift n z i*partialDeriv i (B.p n) z)-
          2*(∑ i : Fin 2,(hyperbolicZ (B.p n) (B.Y n) i z)^2)-B.potential n z ∧
        Δ (B.Y n) z= -(∑ i : Fin 2,B.drift n z i*partialDeriv i (B.Y n) z)+
          4*physicalGradientDot (B.p n) (B.Y n) z := by
  filter_upwards [B.windows R hR] with n hn
  have hs := B.fields_smoothOn n hn.1
  refine ⟨hs.2.1,hs.2.2.2.1,?_⟩
  intro z hz
  have H := B.equations n z (hn.1 (blowupAffine_mem_ball (B.scalePos n) hz))
  exact ⟨H.2.1,H.2.2.2⟩

theorem potential_bound (hΛ : 0<Λ) {R : ℝ} (hR : 0<R) :
    ∀ᶠ n in atTop,∀z∈ball (0:E₂) R,0≤B.potential n z ∧ B.potential n z≤4*Λ := by
  filter_upwards [B.sigmaBound R hR] with n hn
  intro z hz
  have hh : Real.exp (B.σ n z)≤2 :=
    (Real.le_log_iff_exp_le (by norm_num : (0:ℝ)<2)).1 (hn z hz)
  have hp := Real.exp_pos (B.σ n z)
  unfold potential
  rw [two_mul,Real.exp_add]
  have hsq : Real.exp (B.σ n z)*Real.exp (B.σ n z)≤4 := by nlinarith
  exact ⟨by positivity,by nlinarith only [mul_le_mul_of_nonneg_left hsq hΛ.le]⟩

theorem lapse_harnack (hΛ : 0<Λ) {R : ℝ} (hR : 0<R) :
    ∃ C≥1,∀ᶠ n in atTop,∀z∈closedBall (0:E₂) R,
      1/C≤B.ρ n z ∧ B.ρ n z≤C ∧ ‖fderiv ℝ (B.ρ n) z‖≤C ∧
      ‖fderiv ℝ (fun w=>Real.log (B.ρ n w)) z‖≤C := by
  have hR' : 0<2*R := by positivity
  obtain ⟨C,hC,HC⟩ := positive_potential_harnack_gradient hR
    (show 0≤8*Λ by positivity)
  refine ⟨C,hC,?_⟩
  filter_upwards [B.windows (2*R) hR',B.potential_bound hΛ hR'] with n hn hv
  have hs := B.fields_smoothOn n hn.1
  have hV : ContDiffOn ℝ ∞ (fun z=>2*B.potential n z) (ball 0 (2*R)) := by
    exact contDiffOn_const.mul
      (contDiffOn_const.mul ((Real.contDiff_exp.comp_contDiffOn
        (contDiffOn_const.mul hs.2.2.2.2))))
  have hE (z : E₂) (hz : z∈ball 0 (2*R)) :
      0<B.ρ n z ∧ 0≤2*B.potential n z ∧ 2*B.potential n z≤8*Λ ∧
      Δ (B.ρ n) z= -(2*B.potential n z*B.ρ n z) := by
    have hw := hn.1 (blowupAffine_mem_ball (B.scalePos n) hz)
    have H := B.equations n z hw
    have hp := hv z hz
    exact ⟨blowupRho_pos (B.space n) (B.twist n) (B.centerInterior n) hw,
      by linarith,by linarith,by linarith only [H.1]⟩
  have hc := (B.center_values n).1
  intro z hz
  simpa only [hc,div_one,mul_one] using HC 0 (B.ρ n) (fun z=>2*B.potential n z)
    hs.1 hV hE z hz

theorem local_drift_force (hΛ : 0<Λ) {R : ℝ} (hR : 0<R) :
    ∃D≥0,∀ᶠ n in atTop,∀z∈ball (0:E₂) R,
      (∀i : Fin 2,|B.drift n z i|≤D) ∧ |B.potential n z|≤D := by
  obtain ⟨C,hC,hHC⟩ := B.lapse_harnack hΛ hR
  let D := max (C*C) (4*Λ)
  have hc : 0<C := by linarith
  refine ⟨D,(mul_nonneg hc.le hc.le).trans (le_max_left _ _),?_⟩
  filter_upwards [hHC,B.potential_bound hΛ hR] with n hn hp
  intro z hz
  have hh := hn z (ball_subset_closedBall hz)
  have hpos : 0<B.ρ n z := (one_div_pos.mpr hc).trans_le hh.1
  refine ⟨?_,?_⟩
  · intro i
    have hD : |partialDeriv i (B.ρ n) z|≤C := by
      unfold partialDeriv
      rw [←Real.norm_eq_abs]
      have h := (fderiv ℝ (B.ρ n) z).le_opNorm (stdBasis i)
      have he : ‖(stdBasis i : E₂)‖=1 := by simp [stdBasis]
      rw [he,mul_one] at h
      exact h.trans hh.2.2.1
    unfold drift
    rw [abs_div,abs_of_pos hpos]
    apply (div_le_iff₀ hpos).2
    have H := (div_le_iff₀ hc).1 hh.1
    have H' : C≤C*C*B.ρ n z := by
      have hh' := mul_le_mul_of_nonneg_left H hc.le
      nlinarith only [hh']
    exact hD.trans (H'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos.le))
  · rw [abs_of_nonneg (hp z hz).1]
    exact (hp z hz).2.trans (le_max_right _ _)

theorem local_energy_bound (hΛ : 0<Λ) (hJ : J≠0)
    (hc : 0<c) (hcd : c≤d) (hd : d<Real.pi) :
    ∃ M≥0,∀R>0,∀ᶠ n in atTop,
      IntegrableOn (hyperbolicEnergy (B.p n) (B.Y n)) (ball 0 R) volume ∧
      (∫ z in ball (0:E₂) R, hyperbolicEnergy (B.p n) (B.Y n) z)≤M := by
  obtain ⟨C,hC,hbound⟩ := nativeBlowupEnergy_unit_window hΛ hJ hc hcd hd
  have hL : 0≤L := by
    obtain ⟨n,a,b,_,hab,_,hw,_⟩:=(B.windowWidth 1 one_pos).exists
    exact (mul_nonneg (B.space n).μ_pos.le (sub_nonneg.mpr hab)).trans hw
  refine ⟨C*(1+L),by positivity,?_⟩
  intro R hR
  filter_upwards [B.windows R hR,B.windowWidth R hR] with n hn hw
  obtain ⟨a,b,ha,hab,hb,hL',hband⟩:=hw
  refine ⟨nativeBlowupEnergy_integrableOn_window (B.space n) (B.twist n)
    ha hb hc hd (B.center n) (r:=B.scale n) (R:=R) (B.scalePos n) hn.1 hband,?_⟩
  have H := hbound (B.space n) (B.twist n) (B.fixedLambda n) (B.fixedSpin n)
    a b ha hab hb (B.center n) (B.scale n) R (B.scalePos n) hn.1 hband
  exact H.trans (mul_le_mul_of_nonneg_left (show 1+(B.space n).μ*(b-a)≤1+L by linarith) hC.le)

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift.NativeSigmaBlowup
end
