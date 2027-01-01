/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeMoserPositiveMeasureLower3
import Mathlib.Tactic

/-! # Finite propagation of a positive lower bound through overlapping balls

The quantitative local supersolution estimate can be iterated across
a finite fixed-radius chain. The next radius-R ball is an actual
positive-volume subset of the current radius-2R ball. A terminal
pointwise estimate is used only after it has been proved on a whole
ball; a single positive point is not treated as a positive-measure
hypothesis. This is the fixed-chart argument needed in §6.3.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set MeasureTheory Metric
open scoped ContDiff ENNReal
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
namespace TruthMines.Results.KerrDeSitterUniqueness.MoserLocal

/-- Consecutive centers at distance at most R give a genuine inclusion
of the open radius-R ball into the preceding open radius-2R ball. -/
theorem ball_chain_overlap {R : ℝ} {x y : E}
    (hxy : dist x y≤R) : ball y R⊆ball x (2*R) := by
  intro z hz
  rw [mem_ball] at hz ⊢
  have hl := dist_triangle z y x
  linarith [dist_comm y x]

/-- The lower bound depends only on the original positive-measure
threshold, the fixed radius and ellipticity bound, and the number of
steps. All coefficient and supersolution conditions hold on the actual
outer ball for every center in the chain. -/
theorem weighted_supersolution_finite_ball_chain_lower {R κ δ μ : ℝ}
    (hR : 0<R) (hκ : 1≤κ) (hδ : 0<δ) (hδ1 : δ≤1) (hμ : 0<μ)
    (N : ℕ) :
    ∃ b>0,∀ (c : ℕ→E) (a h : E→ℝ),
      (∀ j<N,dist (c j) (c (j+1))≤R)→
      (∀ j≤N,ContDiffOn ℝ ∞ a (ball (c j) (4*R)) ∧
        ContDiffOn ℝ ∞ h (ball (c j) (4*R)) ∧
        (∀ z∈ball (c j) (4*R),
          1/κ≤a z ∧ a z≤κ ∧ 0<h z ∧ h z≤1 ∧ conductivityDiv a h z≤0))→
      ∀ K : Set E,MeasurableSet K→K⊆ball (c N) (2*R)→
        μ≤volume.real K→(∀ z∈K,δ≤h z)→∀ z∈closedBall (c 0) R,b≤h z := by
  induction N with
  | zero =>
    obtain ⟨b,hb,H⟩ :=
      weighted_supersolution_positive_measure_lower hR hκ hδ hδ1 hμ
    refine ⟨b,hb,?_⟩
    intro c a h _hlinks hlocal K hK hsub hvol hgood
    obtain ⟨ha,hh,hp⟩ := hlocal 0 le_rfl
    exact H (c 0) a h ha hh hp K hK hsub hvol hgood
  | succ N ih =>
    obtain ⟨bN,hbN,HN⟩ := ih
    let d := min bN 1
    let v := volume.real (ball (0:E) R)
    have hd : 0<d := lt_min hbN (by norm_num)
    have hd1 : d≤1 := min_le_right _ _
    have hv : 0<v :=
      ENNReal.toReal_pos (measure_ball_pos volume _ hR).ne' measure_ball_lt_top.ne
    obtain ⟨b,hb,H⟩ :=
      weighted_supersolution_positive_measure_lower hR hκ hd hd1 hv
    refine ⟨b,hb,?_⟩
    intro c a h hlinks hlocal K hK hsub hvol hgood
    let c' : ℕ→E := fun j=>c (j+1)
    have htail_links : ∀ j<N,dist (c' j) (c' (j+1))≤R := by
      intro j hj
      exact hlinks (j+1) (by omega)
    have htail_local : ∀ j≤N,ContDiffOn ℝ ∞ a (ball (c' j) (4*R)) ∧
        ContDiffOn ℝ ∞ h (ball (c' j) (4*R)) ∧
        (∀ z∈ball (c' j) (4*R),
          1/κ≤a z ∧ a z≤κ ∧ 0<h z ∧ h z≤1 ∧ conductivityDiv a h z≤0) := by
      intro j hj
      exact hlocal (j+1) (by omega)
    have htail : ∀ z∈closedBall (c 1) R,bN≤h z :=
      HN c' a h htail_links htail_local K hK hsub hvol hgood
    have hstep : dist (c 0) (c 1)≤R := hlinks 0 (by omega)
    have hnext : ball (c 1) R⊆ball (c 0) (2*R) := ball_chain_overlap hstep
    have hnext_vol : volume.real (ball (c 1) R)=v := by
      unfold v
      rw [measureReal_def,Measure.addHaar_ball_center volume (c 1),measureReal_def]
    have hnext_good : ∀ z∈ball (c 1) R,d≤h z := by
      intro z hz
      exact (min_le_left bN 1).trans (htail z (ball_subset_closedBall hz))
    obtain ⟨ha,hh,hp⟩ := hlocal 0 (Nat.zero_le _)
    exact H (c 0) a h ha hh hp (ball (c 1) R) measurableSet_ball hnext
      hnext_vol.ge hnext_good

end TruthMines.Results.KerrDeSitterUniqueness.MoserLocal
