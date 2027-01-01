/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.TreeGaugeFixing.BlockedHessianActivePaths
public import TruthMines.Core.MeasureTheory.GaugeTheory.TreeGaugeFixing.BlockedHessianTreeGauge

/-! # The original 633-path tree-fixed quadratic Hessian

The final opening is stated in the genuine active-path sum, so the
coercivity does not rest on an assumed equivalence with a simplified
block symbol. It is a stabilized, flat-background, base-scale
quadratic form on 49 literal chord coordinates. The direct-sum
version applies componentwise to every finite-dimensional Lie
algebra with an orthonormal coordinate basis.

No all-scale RG precision recursion or unstabilized Wilson
coercivity is asserted here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open scoped BigOperators
namespace TruthMines.Core.MeasureTheory.GaugeTheory.BalancedCell

def genuineCellBlock (z : FourierLink) (v : FourierCell) : FourierLink :=
  ∑ l,genuinePathBlock (aliasPhase z l) (v l)

theorem genuineCellBlock_eq {z : FourierLink} (hz : ∀ i,‖z i‖=1) (v : FourierCell) :
    genuineCellBlock z v=cellBlock z v := by
  unfold genuineCellBlock cellBlock
  exact Finset.sum_congr rfl (fun l _=>genuinePathBlock_eq (aliasPhase_unit hz l) (v l))

def genuineTreeFixedHessian (z : FourierLink) (u : Chord→ℂ) : ℝ :=
  cellCurl z (aliasForward z (chordEmbed u))+
    2*fourierEnergy (genuineCellBlock z (aliasForward z (chordEmbed u)))

theorem genuineTreeFixedHessian_eq {z : FourierLink} (hz : ∀ i,‖z i‖=1) (u : Chord→ℂ) :
    genuineTreeFixedHessian z u=treeFixedHessian z u := by
  unfold genuineTreeFixedHessian treeFixedHessian stabilizedHessian
  rw [genuineCellBlock_eq hz]

/-- The exact strictly positive lower bound on all 49 chord coordinates
of the original 633-active-path stabilized Hessian, at all unit phases
in the coarse Brillouin zone, including the zero momentum. -/
theorem genuineTreeFixedHessian_floor {z : FourierLink} (hz : ∀ i,‖z i‖=1)
    (hRe : ∀ i,0≤(z i).re) (u : Chord→ℂ) :
    (2449657403584/189749368072665:ℝ)*indexedEnergy u≤genuineTreeFixedHessian z u := by
  rw [genuineTreeFixedHessian_eq hz]
  exact treeFixedHessian_floor hz hRe u

/-- Direct sum of the same genuine Hessian over arbitrary finitely
many orthonormal Lie-algebra components. -/
theorem genuineTreeFixedHessian_directSum {ι : Type*} [Fintype ι] {z : FourierLink}
    (hz : ∀ i,‖z i‖=1) (hRe : ∀ i,0≤(z i).re) (u : ι→Chord→ℂ) :
    (2449657403584/189749368072665:ℝ)*(∑ i,indexedEnergy (u i))≤
      ∑ i,genuineTreeFixedHessian z (u i) := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _=>genuineTreeFixedHessian_floor hz hRe (u i))

end TruthMines.Core.MeasureTheory.GaugeTheory.BalancedCell
end
