/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeSigmaBlowupGradientClosure
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskSecondBlowupWeakLimit
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskHyperbolicWeakRigidity
public import TruthMines.Results.KerrDeSitterUniqueness.NativeModulusFloor
import Mathlib.Tactic

/-! # Fixed-spin interior conformal factor upper bound

The proof is the actual two-scale interior argument of §5.1. Failure
of the first-scale gradient bound gives real weak harmonic map
coordinates with finite energy and normalized nonzero energy at the
origin. The genuine semilinear Schauder bootstrap and Bochner
Liouville theorem contradict these facts. The first normalized lapse
then contradicts the finite-radius logarithmic mean inequality. There
is no assertion here about boundary/corner concentration or the
upper conformal modulus.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff BigOperators Laplacian NNReal
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift.NativeSigmaBlowup

variable {Λ J L c d : ℝ} (B : NativeSigmaBlowup Λ J L c d)

/-- The second-scale actual finite-energy weak limit would have
energy one at zero, which is impossible by true smooth regularity and
the finite-energy Bochner argument. -/
theorem local_gradient_bound (hΛ : 0<Λ) (hJ : J≠0)
    (hc : 0<c) (hcd : c≤d) (hd : d<Real.pi) :
    ∀R>0,∃K≥0,∀ᶠ n in atTop,∀z∈ball (0:E₂) R,
      hyperbolicEnergy (B.p n) (B.Y n) z≤K := by
  obtain ⟨M,hM,hMass⟩ := B.local_energy_bound hΛ hJ hc hcd hd
  let A : ExhaustedHalfPlaneSequence M := {
    p := B.p
    Y := B.Y
    d := B.drift
    V := B.potential
    smooth := by
      intro R hR
      filter_upwards [B.local_equations (show 0<4*R by positivity)] with n hn
      exact ⟨hn.1,hn.2.1⟩
    equations := by
      intro R hR
      filter_upwards [B.local_equations (show 0<4*R by positivity)] with n hn
      intro z hz
      exact hn.2.2 z hz
    coefficients := fun R hR=>B.local_drift_force hΛ (show 0<4*R by positivity)
    mass := hMass }
  intro R hR
  have hclosed : ∃K≥0,∀ᶠ n in atTop,∀z∈closedBall (0:E₂) R,
      hyperbolicEnergy (B.p n) (B.Y n) z≤K := by
    by_contra hbad
    obtain ⟨W⟩ := exists_secondHalfPlaneWeakLimit hM A hR hbad
    have hlocal (r : ℝ) (hr : 0<r) : ∃ Cp CY : ℝ≥0,
        HolderOnWith Cp (1/3:ℝ≥0) (fderiv ℝ W.P) (closedBall 0 r)∧
        HolderOnWith CY (1/3:ℝ≥0) (fderiv ℝ W.Y) (closedBall 0 r) := by
      obtain ⟨Cp,hp⟩ := W.p_holder r hr
      obtain ⟨CY,hY⟩ := W.Y_holder r hr
      exact ⟨Cp,CY,hp,hY⟩
    have H := hyperbolic_weak_finite_energy_zero W.p_C1 W.Y_C1
      (α:=1/3) (by norm_num) (by norm_num) hlocal W.weak_p W.weak_Y W.energy_integrable 0
    rw [W.energy_origin] at H
    norm_num at H
  obtain ⟨K,hK,H⟩ := hclosed
  refine ⟨K,hK,H.mono ?_⟩
  intro n hn z hz
  exact hn z (ball_subset_closedBall hz)

/-- No first sigma blow-up exists for a fixed nonzero spin and a
uniform bound on the physical length of the local integration windows. -/
theorem impossible (B₀ : NativeSigmaBlowup Λ J L c d) (hΛ : 0<Λ) (hJ : J≠0)
    (hc : 0<c) (hcd : c≤d) (hd : d<Real.pi) : False :=
  B₀.impossible_of_gradient_bound hΛ (B₀.local_gradient_bound hΛ hJ hc hcd hd)

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift.NativeSigmaBlowup

namespace TruthMines.Results.KerrDeSitterUniqueness

/-- Actual interior upper bound for the conformal factor at fixed
positive cosmological constant and nonzero physical angular momentum,
on every fixed closed normalized rectangle strictly away from all four
sides, for all original conformal widths bounded above by L. The
positive lower width is furnished by the proved fixed-spin modulus
floor, so it is not an extra hypothesis of this theorem. -/
theorem fixedSpin_interior_sigma_upper {Λ J L δ : ℝ}
    (hΛ : 0<Λ) (hJ : J≠0) (hδ : 0<δ) (hδπ : δ<Real.pi/2) :
    ∃ C : ℝ,∀ S : Space,S.Λ=Λ→actualSpin S=J→S.μ*Real.pi≤L→
      ∀p∈Icc δ (Real.pi-δ) ×ˢ Icc δ (Real.pi-δ),S.a p≤C := by
  obtain ⟨ε,hε,hfloor⟩ := fixedSpin_modulus_floor hΛ hJ
  let μ₀ := ε/Real.pi
  have hμ₀ : 0<μ₀ := div_pos hε Real.pi_pos
  by_contra! h
  have hbad (C : ℝ) : ∃ (S : Space) (T : GlobalTwist S) (p : OrbitPlane),
      S.Λ=Λ ∧ T.J=J ∧ μ₀≤S.μ ∧ S.μ*Real.pi≤L ∧
      p∈Icc δ (Real.pi-δ) ×ˢ Icc δ (Real.pi-δ) ∧ C<S.a p := by
    obtain ⟨S,hS,hSpin,hL,p,hp,hC⟩ := h C
    obtain ⟨T⟩ := globalTwist_exists S
    have hJ' : actualSpin S=T.J := T.komar _ ⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩
    have hμ : μ₀≤S.μ := (div_le_iff₀ Real.pi_pos).2 (hfloor S hS hSpin)
    exact ⟨S,T,p,hS,hJ'.symm.trans hSpin,hμ,hL,hp,hC⟩
  obtain ⟨B⟩ := exists_nativeSigmaBlowup_of_normalized hμ₀ hδ hbad
  exact B.impossible hΛ hJ (by positivity) (by linarith) (by linarith)

/-- The same true first and second blowup argument gives an interior
upper bound in physical coordinates without an upper bound on the
original modulus. All four sides remain a positive physical distance
away, and only a uniformly bounded local interval is integrated. -/
theorem fixedSpin_interior_sigma_upper_physical {Λ J δ : ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2):
    ∃ C:ℝ,∀S:Space,S.Λ=Λ→actualSpin S=J→∀z:E₂,
      z 0∈Icc δ (S.μ*Real.pi-δ)→z 1∈Icc δ (Real.pi-δ)→
      physicalTargetScalar S S.a z≤C := by
  by_contra! hn
  let b:=δ/4
  have hb:0<b:=by dsimp [b];positivity
  have hbad(C:ℝ):∃(S:Space)(T:GlobalTwist S)(x:E₂)(a u:ℝ),
      S.Λ=Λ ∧ T.J=J ∧ 0≤a ∧ a≤u ∧ u≤Real.pi ∧ S.μ*(u-a)≤4*b ∧
      ball x (2*b)⊆interiorDomain2 S ∧ ball x (2*b)⊆
        physicalTargetPoint S ⁻¹' (Icc a u ×ˢ Icc (δ/2) (Real.pi-δ/2)) ∧
      C<physicalTargetScalar S S.a x := by
    obtain ⟨S,hS,hSpin,z,hx,hy,hC⟩:=hn C
    obtain ⟨T⟩:=globalTwist_exists S
    have hT:actualSpin S=T.J:=T.komar _ ⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩
    obtain ⟨a,u,ha,hau,hu,hw,hInt,hBand⟩:=
      nativeInterior_physical_window S hδ hb (by dsimp [b];linarith) hx hy
    exact ⟨S,T,z,a,u,hS,hT.symm.trans hSpin,ha,hau,hu,hw,hInt,hBand,hC⟩
  obtain ⟨B⟩:=exists_nativeSigmaBlowup_of_window hb hbad
  exact B.impossible hΛ hJ (by positivity) (by linarith) (by linarith)

end TruthMines.Results.KerrDeSitterUniqueness
end
