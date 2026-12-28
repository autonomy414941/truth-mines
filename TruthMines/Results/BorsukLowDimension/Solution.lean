module

public import TruthMines.Results.BorsukLowDimension.Statement
import TruthMines.Results.BorsukLowDimension.AcuteChebyshevCore
import TruthMines.Results.BorsukLowDimension.ChebyshevJungStaircase
import TruthMines.Results.BorsukLowDimension.DoubleTriangleFiveCover
import TruthMines.Results.BorsukLowDimension.FourContactHyperplaneFiveCover
import TruthMines.Results.BorsukLowDimension.FourContactJungDeficit
import TruthMines.Results.BorsukLowDimension.PlaneTwoRotationallyInvariantSplit
import TruthMines.Results.BorsukLowDimension.PolarCapAdaptiveSplit
import TruthMines.Results.BorsukLowDimension.ThreeContactContinuousObstruction
import TruthMines.Results.BorsukLowDimension.TwoContactFrameBlocker

/-!
# Proofs for Four-Dimensional Borsuk Bounds, Four-Contact Strip, and Three-Contact Adaptive Frames
-/

set_option autoImplicit false

namespace TruthMines.Results.BorsukLowDimension

open TruthMines.BorsukLowDimension
open PlaneTwoRotationallyInvariantSplit (forall_angle_exists_frameSplits_of_planeTwoRotInvariant)
open ChebyshevJungStaircase (admissible_exists_plane2_chebyshev_disk chebyshev_disk_pythagorean_le)
open AcuteChebyshevCore (acute_chebyshev_jung_le)
open PolarCapAdaptiveSplit (exists_frameSplits_of_chebyshev_radius_ge_23_40)
open ThreeContactContinuousObstruction (
  admissible_connected_cell_arc_lt_8_arctan_inv_3
  not_admissible_two_chords_cover_circle_by_connected_arcs
  unsplit_angle_multi_chord_or_diagonal_pinhole
  admissible_five_part_cover_of_chebyshev_or_rotInvariant)
open FourContactJungDeficit (
  exists_minimal_circumball
  exists_minimal_circumball_contacts_of_isMinimalCircumball
  jung_four_dim_rad_sq_le_2_over_5)
open FourContactHyperplaneFiveCover (
  four_contact_3_over_8_five_cover
  four_contact_strip_93_250_five_cover
  minimal_circumball_strip_93_250_five_cover_or_five_contacts)

/-- Proof of `Claim.fourContactHyperplaneStripFiveCover`. -/
public theorem fourContactHyperplaneStripFiveCover :
    Claim.fourContactHyperplaneStripFiveCover :=
  fun _ _ _ _ _ hcfg =>
    ⟨fun hR => four_contact_3_over_8_five_cover hcfg hR,
     fun hR => four_contact_strip_93_250_five_cover hcfg hR⟩

/-- Proof of `Claim.minimalCircumballFourContactStripFiveContactReduction`. -/
public theorem minimalCircumballFourContactStripFiveContactReduction :
    Claim.minimalCircumballFourContactStripFiveContactReduction := by
  intro S hne hdiam
  have hdiam_norm : ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ 1 := by
    intro x hx y hy; simpa [dist_eq_norm] using hdiam x hx y hy
  obtain ⟨c0, R, hmin⟩ := exists_minimal_circumball hne hdiam_norm
  refine ⟨c0, R, hmin, jung_four_dim_rad_sq_le_2_over_5 hne hdiam_norm hmin,
    exists_minimal_circumball_contacts_of_isMinimalCircumball hne hdiam_norm hmin,
    fun hlo hhi =>
      minimal_circumball_strip_93_250_five_cover_or_five_contacts hne hdiam hmin hlo hhi⟩

/-- Proof of `Claim.planeTwoRotInvariantAllAngleAdaptiveSplit`. -/
public theorem planeTwoRotInvariantAllAngleAdaptiveSplit :
    Claim.planeTwoRotInvariantAllAngleAdaptiveSplit :=
  fun _ hK hrot θ => forall_angle_exists_frameSplits_of_planeTwoRotInvariant hK hrot θ

/-- Proof of `Claim.polarAcuteCapThreeContactAdaptiveSplit`. -/
public theorem polarAcuteCapThreeContactAdaptiveSplit :
    Claim.polarAcuteCapThreeContactAdaptiveSplit :=
  fun _ hK _ _ _ hcheb hrho => exists_frameSplits_of_chebyshev_radius_ge_23_40 hK hcheb hrho

/-- Proof of `Claim.equilateralThreeContactChebyshevAndUnifiedFiveCover`. -/
public theorem equilateralThreeContactChebyshevAndUnifiedFiveCover :
    Claim.equilateralThreeContactChebyshevAndUnifiedFiveCover := by
  intro K hK
  refine ⟨?_, fun _ _ _ hcheb hcond =>
    admissible_five_part_cover_of_chebyshev_or_rotInvariant hK hcheb hcond⟩
  obtain ⟨c2, c3, rho, hcheb⟩ := admissible_exists_plane2_chebyshev_disk hK
  exact ⟨c2, c3, rho, hcheb, chebyshev_disk_pythagorean_le hK hcheb,
    fun hrho => acute_chebyshev_jung_le hK hcheb hrho⟩

/-- Proof of `Claim.equilateralThreeContactConnectedArcAndPinholeObstruction`. -/
public theorem equilateralThreeContactConnectedArcAndPinholeObstruction :
    Claim.equilateralThreeContactConnectedArcAndPinholeObstruction :=
  fun _ hK =>
    ⟨fun k j => admissible_connected_cell_arc_lt_8_arctan_inv_3 hK k j,
     fun k₁ k₂ j₁ j₂ θ₀ a₁ a₂ b₁ b₂ =>
      not_admissible_two_chords_cover_circle_by_connected_arcs hK k₁ k₂ j₁ j₂ θ₀ a₁ a₂ b₁ b₂,
     fun hunsplit => unsplit_angle_multi_chord_or_diagonal_pinhole hK hunsplit⟩

/-- Proof of `Claim.equilateralThreeContactTwoContactObstruction`. -/
public theorem equilateralThreeContactTwoContactObstruction :
    Claim.equilateralThreeContactTwoContactObstruction :=
  TwoContactFrameBlocker.counterexample

/-- Proof of `Claim.orthogonalDoubleTriangleEnlargedFiveCover`. -/
public theorem orthogonalDoubleTriangleEnlargedFiveCover :
    Claim.orthogonalDoubleTriangleEnlargedFiveCover :=
  DoubleTriangleFiveCover.five_cover

end TruthMines.Results.BorsukLowDimension
