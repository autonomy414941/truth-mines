/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskSecondBlowupSelection
import Mathlib.Tactic

/-! # The genuine normalized second rescaled sequence

A locally smooth sequence with the actual drifting half-plane equations,
bounded local drift/force, and a true finite energy bound is rescaled
using the doubling selection. All expanding-disk estimates below are
derived from these original hypotheses.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff Laplacian
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

structure ExhaustedHalfPlaneSequence (M : ℝ) where
  p : ℕ→Plane→ℝ
  Y : ℕ→Plane→ℝ
  d : ℕ→Plane→Fin 2→ℝ
  V : ℕ→Plane→ℝ
  smooth : ∀R:ℝ,0<R→∀ᶠ n in atTop,ContDiffOn ℝ ∞ (p n) (ball 0 (4*R))∧
    ContDiffOn ℝ ∞ (Y n) (ball 0 (4*R))
  equations : ∀R:ℝ,0<R→∀ᶠ n in atTop,∀ z∈ball (0:Plane) (4*R),
    Δ (p n) z=halfPlanePSource (p n) (Y n) (d n) (V n) z∧
    Δ (Y n) z=halfPlaneYSource (p n) (Y n) (d n) z
  coefficients : ∀R:ℝ,0<R→∃ D≥0,∀ᶠ n in atTop,∀ z∈ball (0:Plane) (4*R),
    (∀ i,|d n z i|≤D)∧|V n z|≤D
  mass : ∀R:ℝ,0<R→∀ᶠ n in atTop,
    IntegrableOn (hyperbolicEnergy (p n) (Y n)) (ball 0 R) volume∧
    (∫ z in ball (0:Plane) R,hyperbolicEnergy (p n) (Y n) z)≤M

structure NormalizedHalfPlaneSequence (M : ℝ) extends ExhaustedHalfPlaneSequence M where
  origin : ∀ n,p n 0=0∧Y n 0=0
  center_energy : ∀ᶠ n in atTop,hyperbolicEnergy (p n) (Y n) 0=1
  energy_bound : ∀ R:ℝ,0<R→∀ᶠ n in atTop,∀ z∈closedBall (0:Plane) R,
    hyperbolicEnergy (p n) (Y n) z≤4
  coefficients_vanish : ∀R ε:ℝ,0<R→0<ε→∀ᶠ n in atTop,∀ z∈closedBall (0:Plane) R,
    (∀ i,|d n z i|≤ε)∧|V n z|≤ε

theorem eventually_index_radius (R : ℝ) : ∀ᶠ n : ℕ in atTop,R≤(n:ℝ)+1 := by
  obtain ⟨N,hN⟩ := exists_nat_gt R
  refine eventually_atTop.2 ⟨N,fun n hn=>?_⟩
  have h : (N:ℝ)≤(n:ℝ) := by exact_mod_cast hn
  linarith

namespace SecondDoublingSelection

theorem physicalBall_subset {Q : ℕ→Plane→ℝ} {R : ℝ} (S : SecondDoublingSelection Q R)
    (n : ℕ) {L : ℝ} (hL : L≤(n:ℝ)+1) :
    ball (S.center n) (S.scale n*L)⊆ball 0 (R+2) := by
  intro w hw
  let z := (S.scale n)⁻¹ • (w-S.center n)
  have he : blowupAffine (S.center n) (S.scale n) z=w := by
    unfold blowupAffine z
    rw [smul_smul,mul_inv_cancel₀ (S.scale_pos n).ne',one_smul,sub_add_cancel]
  have hz : z∈ball (0:Plane) L :=
    (blowupAffine_mem_ball_iff (S.center n) z (S.scale_pos n) L).1 (by rwa [he])
  rw [←he]
  exact S.image_mem n z (closedBall_subset_closedBall hL (ball_subset_closedBall hz))

end SecondDoublingSelection

/-- Actual second rescaled sequence with a genuine global energy budget.
Only local smoothness on expanding disks and failure of a local
eventual energy bound are needed. -/
theorem exists_normalized_secondHalfPlaneSequence {M : ℝ} (A : ExhaustedHalfPlaneSequence M)
    {R : ℝ} (hR : 0<R)
    (hbad : ¬∃ C≥0,∀ᶠ n in atTop,∀ z∈closedBall (0:Plane) R,
      hyperbolicEnergy (A.p n) (A.Y n) z≤C) :
    Nonempty (NormalizedHalfPlaneSequence M) := by
  let U := ball (0:Plane) (R+2)
  have hU : IsOpen U := isOpen_ball
  have hR' : 0<R+2 := by linarith
  have hsub : U⊆ball (0:Plane) (4*(R+2)) := ball_subset_ball (by linarith)
  have hs : ∀ᶠ n in atTop,ContDiffOn ℝ ∞ (A.p n) U∧ContDiffOn ℝ ∞ (A.Y n) U :=
    (A.smooth (R+2) hR').mono (fun n hn=>⟨hn.1.mono hsub,hn.2.mono hsub⟩)
  obtain ⟨S⟩ := exists_hyperbolicSecondSelection hR hs hbad
  let p (n : ℕ) := halfPlaneP (A.p (S.index n)) (S.center n) (S.scale n)
  let Y (n : ℕ) := halfPlaneY (A.p (S.index n)) (A.Y (S.index n)) (S.center n) (S.scale n)
  let d (n : ℕ) := halfPlaneDrift (A.d (S.index n)) (S.center n) (S.scale n)
  let V (n : ℕ) := halfPlaneForce (A.V (S.index n)) (S.center n) (S.scale n)
  have hS := S.index_mono.tendsto_atTop
  have hSmooth := hS.eventually hs
  have hEq := hS.eventually (A.equations (R+2) hR')
  have hmaps (L : ℝ) : ∀ᶠ n in atTop,
      MapsTo (blowupAffine (S.center n) (S.scale n)) (closedBall 0 L) U := by
    filter_upwards [eventually_index_radius L] with n hn z hz
    exact S.image_mem n z (closedBall_subset_closedBall hn hz)
  have he : ∀ L:ℝ,0<L→∀ᶠ n in atTop,ContDiffOn ℝ ∞ (p n) (ball 0 (4*L))∧
      ContDiffOn ℝ ∞ (Y n) (ball 0 (4*L)) := by
    intro L hL
    filter_upwards [hSmooth,hmaps (4*L)] with n hn hm
    exact ⟨(halfPlaneP_smoothOn hU hn.1 _ _).mono (fun z hz=>hm (ball_subset_closedBall hz)),
      (halfPlaneY_smoothOn (p:=A.p (S.index n)) hU hn.2 _ _).mono
        (fun z hz=>hm (ball_subset_closedBall hz))⟩
  have hpe : ∀ L:ℝ,0<L→∀ᶠ n in atTop,∀ z∈ball (0:Plane) (4*L),
      Δ (p n) z=halfPlanePSource (p n) (Y n) (d n) (V n) z∧
      Δ (Y n) z=halfPlaneYSource (p n) (Y n) (d n) z := by
    intro L hL
    filter_upwards [hSmooth,hEq,hmaps (4*L)] with n hn heq hm z hz
    have hw := hm (ball_subset_closedBall hz)
    exact halfPlaneRescale_equations hU hn.1 hn.2 _ _ hw
      (heq _ (hsub hw)).1 (heq _ (hsub hw)).2
  obtain ⟨D,hD,hDB⟩ := A.coefficients (R+2) hR'
  have hcoeff := hS.eventually hDB
  have hvanish : ∀ L ε:ℝ,0<L→0<ε→∀ᶠ n in atTop,∀ z∈closedBall (0:Plane) L,
      (∀ i,|d n z i|≤ε)∧|V n z|≤ε := by
    intro L ε hL hε
    have hr₁ : ∀ᶠ n in atTop,S.scale n≤1 :=
      (S.scale_tendsto_zero.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))).mono fun _ h=>h.le
    have hrD : Tendsto (fun n=>S.scale n*D) atTop (𝓝 0) := by
      simpa using S.scale_tendsto_zero.mul_const D
    have hrε := (hrD.eventually (gt_mem_nhds hε)).mono (fun _ h=>h.le)
    filter_upwards [hmaps L,hcoeff,hr₁,hrε] with n hm hD' hrn hrεn z hz
    have hq := hD' _ (hsub (hm hz))
    constructor
    · intro i
      change |S.scale n*A.d (S.index n) (blowupAffine (S.center n) (S.scale n) z) i|≤ε
      rw [abs_mul,abs_of_pos (S.scale_pos n)]
      exact (mul_le_mul_of_nonneg_left (hq.1 i) (S.scale_pos n).le).trans hrεn
    · change |S.scale n^2*A.V (S.index n) (blowupAffine (S.center n) (S.scale n) z)|≤ε
      rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
      have hsq : S.scale n^2≤S.scale n := by nlinarith [mul_nonneg (S.scale_pos n).le (sub_nonneg.mpr hrn)]
      exact ((mul_le_mul_of_nonneg_left hq.2 (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hsq hD)).trans hrεn
  have hbounded : ∀ L:ℝ,0<L→∃ B≥0,∀ᶠ n in atTop,∀ z∈ball (0:Plane) (4*L),
      (∀ i,|d n z i|≤B)∧|V n z|≤B := by
    intro L hL
    exact ⟨1,by norm_num,(hvanish (4*L) 1 (by positivity) (by norm_num)).mono
      (fun n hn z hz=>hn z (ball_subset_closedBall hz))⟩
  have hCE : ∀ᶠ n in atTop,hyperbolicEnergy (p n) (Y n) 0=1 := by
    filter_upwards [hSmooth] with n hn
    have hw := S.center_mem n
    have hP' := (hn.1.contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp)
    have hY' := (hn.2.contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp)
    have hp' : DifferentiableAt ℝ (A.p (S.index n)) (blowupAffine (S.center n) (S.scale n) 0) := by
      rwa [blowupAffine_zero]
    have hy' : DifferentiableAt ℝ (A.Y (S.index n)) (blowupAffine (S.center n) (S.scale n) 0) := by
      rwa [blowupAffine_zero]
    change hyperbolicEnergy (halfPlaneP _ _ _) (halfPlaneY _ _ _ _) 0=1
    rw [hyperbolicEnergy_halfPlane hp' hy',blowupAffine_zero]
    exact S.energy_center n
  have hEB : ∀ L:ℝ,0<L→∀ᶠ n in atTop,∀ z∈closedBall (0:Plane) L,
      hyperbolicEnergy (p n) (Y n) z≤4 := by
    intro L hL
    filter_upwards [hSmooth,eventually_index_radius L] with n hn hL' z hz
    have hz' := closedBall_subset_closedBall hL' hz
    have hw := S.image_mem n z hz'
    change hyperbolicEnergy (halfPlaneP _ _ _) (halfPlaneY _ _ _ _) z≤4
    rw [hyperbolicEnergy_halfPlane ((hn.1.contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp))
      ((hn.2.contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp))]
    exact S.energy_bound n hz'
  have hMass := hS.eventually (A.mass (R+2) hR')
  have hm : ∀ L:ℝ,0<L→∀ᶠ n in atTop,
      IntegrableOn (hyperbolicEnergy (p n) (Y n)) (ball 0 L) volume∧
      (∫ z in ball (0:Plane) L,hyperbolicEnergy (p n) (Y n) z)≤M := by
    intro L hL
    filter_upwards [hSmooth,hMass,eventually_index_radius L] with n hn hI hL'
    have hball := S.physicalBall_subset n hL'
    refine ⟨hyperbolicEnergy_halfPlane_integrableOn hU hn.1 hn.2 _ (S.scale_pos n) hball
      (hI.1.mono_set hball),?_⟩
    change (∫ z in ball (0:Plane) L,hyperbolicEnergy (halfPlaneP _ _ _) (halfPlaneY _ _ _ _) z)≤M
    rw [hyperbolicEnergy_halfPlane_integral hU hn.1 hn.2 _ (S.scale_pos n) hball]
    exact (setIntegral_mono_set hI.1 (Eventually.of_forall (hyperbolicEnergy_nonneg _ _))
      hball.eventuallySubset).trans hI.2
  refine ⟨{ toExhaustedHalfPlaneSequence := ⟨p,Y,d,V,he,hpe,hbounded,hm⟩
            origin := fun n=>⟨halfPlaneP_center _ _ _,halfPlaneY_center _ _ _ _⟩
            center_energy := hCE
            energy_bound := hEB
            coefficients_vanish := hvanish }⟩

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
