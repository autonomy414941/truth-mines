/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.SweepBoundedTransform
import Mathlib.Tactic

/-! # Fourteen-color Dirichlet comparison (Hilbert space scope)

An ordered fourteen-layer schedule is supplied as actual projections,
partitioned into commuting blocks. The individual projections have
at most eighteen noncommuting neighbors in each direction.
The physical Wilson schedule and its realization as these Hilbert
space operators are separate geometric/probability inputs.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Finset ContinuousLinearMap
open scoped InnerProductSpace

namespace TruthMines.Results.YangMills4DMassGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Exact data for one fourteen-color projection sweep. The layer sizes
may depend on the finite lattice; none enter the final constants. -/
structure FourteenColorSweep (H:Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] where
  projection : ℕ→H→L[ℂ]H
  size : ℕ→ℕ
  adjacent : ℕ→ℕ→Bool
  starProjection : ∀j<sweepOffset size 14,IsStarProjection (projection j)
  layerCommutes : ∀j<14,∀i<size j,∀k<size j,
    Commute (projection (sweepOffset size j+i)) (projection (sweepOffset size j+k))
  nonneighborCommutes : ∀e<sweepOffset size 14,∀j<sweepOffset size 14,
    ¬(adjacent e j=true)→Commute (projection e) (projection j)
  neighborRow : ∀e<sweepOffset size 14,
    ((range (sweepOffset size 14)).filter (fun j=>adjacent e j=true)).card≤18
  neighborColumn : ∀j<sweepOffset size 14,
    ((range (sweepOffset size 14)).filter (fun e=>adjacent e j=true)).card≤18

namespace FourteenColorSweep

def operator (S:FourteenColorSweep H):H→L[ℂ]H:=
  projectionSweep S.projection (sweepOffset S.size 14)

def dirichlet (S:FourteenColorSweep H):H→L[ℂ]H:=
  linkDirichlet S.projection (sweepOffset S.size 14)

def loss (S:FourteenColorSweep H)(f:H):ℝ:=‖f‖^2-‖S.operator f‖^2

def colorEnergy (S:FourteenColorSweep H)(f:H):ℝ:=
  ∑j∈range 14,‖f-sweepLayer S.projection S.size j f‖^2

theorem dirichlet_nonneg (S:FourteenColorSweep H):0≤S.dirichlet:=
  linkDirichlet_nonneg _ _ S.starProjection

theorem loss_nonneg (S:FourteenColorSweep H)(f:H):0≤S.loss f:=
  sweep_loss_nonneg _ _ S.starProjection f

theorem operator_contract (S:FourteenColorSweep H)(f:H):‖S.operator f‖≤‖f‖:=by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have H:=S.loss_nonneg f
  dsimp [loss] at H
  linarith

private theorem loss_eq_layers (S:FourteenColorSweep H)(f:H):
    S.loss f=sweepLoss (sweepLayer S.projection S.size) 14 f:=by
  unfold loss operator sweepLoss
  rw [projectionSweep_layers_eq_refined]

theorem loss_le_four (S:FourteenColorSweep H)(f:H):
    S.loss f≤4*sweepQuadratic S.dirichlet f:=by
  rw [S.loss_eq_layers,show sweepQuadratic S.dirichlet f=
    ∑j∈range (sweepOffset S.size 14),‖f-S.projection j f‖^2 from
      linkDirichlet_form _ _ S.starProjection f]
  exact (sweep_loss_le_four_color_energy _ _
    (sweep_layers_starProjections _ _ _ S.starProjection S.layerCommutes) f).trans
      (mul_le_mul_of_nonneg_left (sweep_layer_energy_le_refined _ _ _ S.starProjection S.layerCommutes f) (by norm_num))

theorem color_le_105 (S:FourteenColorSweep H)(f:H):
    S.colorEnergy f≤105*S.loss f:=by
  unfold colorEnergy
  rw [S.loss_eq_layers]
  have H:=sweep_color_energy_le (sweepLayer S.projection S.size) 14
    (sweep_layers_starProjections _ _ _ S.starProjection S.layerCommutes) f
  have hsum:(∑j∈range 14,((j:ℝ)+1))=105:=by norm_num [Finset.sum_range_succ]
  rwa [hsum] at H

theorem distance_le_14 (S:FourteenColorSweep H)(f:H):
    ‖f-S.operator f‖^2≤14*S.loss f:=by
  rw [S.loss_eq_layers,show S.operator=projectionSweep (sweepLayer S.projection S.size) 14 by
    unfold operator;rw [projectionSweep_layers_eq_refined]]
  simpa only [Nat.cast_ofNat] using sweep_dist_sq_le (sweepLayer S.projection S.size) 14
    (sweep_layers_starProjections _ _ _ S.starProjection S.layerCommutes) f

theorem final_energy_le_324 (S:FourteenColorSweep H)(f:H):
    sweepQuadratic S.dirichlet (S.operator f)≤324*S.loss f:=by
  unfold dirichlet operator loss
  rw [linkDirichlet_form _ _ S.starProjection]
  have H:=sweep_final_energy_le_degree_sq S.projection (fun e j=>S.adjacent e j=true)
    (sweepOffset S.size 14) 18 S.starProjection S.nonneighborCommutes
    S.neighborRow S.neighborColumn f
  simpa only [Nat.cast_ofNat,show (18:ℝ)^2=324 by norm_num,sweepLoss,operator] using H

theorem boundedTransform_le_338_loss (S:FourteenColorSweep H)(f:H):
    sweepQuadratic (sweepBoundedTransform S.dirichlet) f≤338*S.loss f:=by
  have hVar:=(sweepBoundedTransform_variational S.dirichlet_nonneg f).2 (S.operator f)
  linarith only [hVar,S.distance_le_14 f,S.final_energy_le_324 f]

end FourteenColorSweep

/-- Quadratic form of the lazy two-palindrome defect. This is (5.1). -/
theorem fourteen_color_two_sweep_form (S0 S1:FourteenColorSweep H)(f:H):
    sweepQuadratic (twoSweepDefect S0.operator S1.operator) f=(S0.loss f+S1.loss f)/4:=
  twoSweepDefect_form _ _ _

/-- The bounded-transform comparison (5.2). Equality of the summed
link Dirichlet operators is the explicit common-link input for the
two orders. It holds for a genuine reordering of the same projections. -/
theorem fourteen_color_bounded_transform (S0 S1:FourteenColorSweep H)
    (hD:S0.dirichlet=S1.dirichlet)(f:H):
    (1/676)*sweepQuadratic (sweepBoundedTransform S0.dirichlet) f≤
      sweepQuadratic (twoSweepDefect S0.operator S1.operator) f ∧
    sweepQuadratic (twoSweepDefect S0.operator S1.operator) f≤
      (5/2)*sweepQuadratic (sweepBoundedTransform S0.dirichlet) f:=by
  constructor
  · rw [fourteen_color_two_sweep_form]
    have h0:=S0.boundedTransform_le_338_loss f
    have h1:=S1.boundedTransform_le_338_loss f
    rw [←hD] at h1
    linarith only [h0,h1]
  · apply boundedTransform_upper_of_forms S0.dirichlet_nonneg
      (twoSweepDefect_nonneg_of_contract _ _ S0.operator_contract S1.operator_contract)
    · intro g
      rw [fourteen_color_two_sweep_form]
      have h0:=S0.loss_le_four g
      have h1:=S1.loss_le_four g
      rw [←hD] at h1
      linarith only [h0,h1]
    · intro g
      rw [fourteen_color_two_sweep_form]
      unfold FourteenColorSweep.loss
      linarith [sq_nonneg ‖S0.operator g‖,sq_nonneg ‖S1.operator g‖]

/-- The average color energy of the two sweeps is bounded with the
constant 210. If the color families are the same up to reordering,
this is the single common color energy of (5.8). -/
theorem fourteen_color_average_energy_bound (S0 S1:FourteenColorSweep H)(f:H):
    (S0.colorEnergy f+S1.colorEnergy f)/2≤
      210*sweepQuadratic (twoSweepDefect S0.operator S1.operator) f:=by
  rw [fourteen_color_two_sweep_form]
  linarith only [S0.color_le_105 f,S1.color_le_105 f]

theorem fourteen_color_common_energy_bound (S0 S1:FourteenColorSweep H)(f:H)
    (hcolor:S0.colorEnergy f=S1.colorEnergy f):
    S0.colorEnergy f≤210*sweepQuadratic (twoSweepDefect S0.operator S1.operator) f:=by
  linarith only [fourteen_color_average_energy_bound S0 S1 f,hcolor]

end TruthMines.Results.YangMills4DMassGap
