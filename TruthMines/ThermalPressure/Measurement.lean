module

public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances

/-!
# Joint measurements for commuting cells
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open scoped InnerProductSpace ComplexConjugate
open ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {X Y : Type} [Fintype X] [Fintype Y]

/-- A finite measurement on a single copy of the physical Hilbert space.
Unlike a matrix `FinitePOVM` it acts on the original, possibly infinite
space. We form the joint effects before taking finite spectral sections. -/
structure Measurement (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (X : Type) [Fintype X] where
  op : X → H →L[ℂ] H
  pos : ∀ x, 0 ≤ op x
  total : ∑ x, op x = 1

namespace Measurement

variable (E : Measurement H X) (F : Measurement H Y)

/-- The operator corresponding to a classical readout. -/
def readout (g : X → ℂ) : H →L[ℂ] H := ∑ x, g x • E.op x

theorem readout_apply (g : X → ℂ) (v : H) :
    E.readout g v = ∑ x, g x • E.op x v := by
  simp [readout]

theorem positive (x : X) : (E.op x).IsPositive :=
  nonneg_iff_isPositive.mp (E.pos x)

theorem sum_on (v : H) : ∑ x, E.op x v = v := by
  rw [← _root_.sum_apply, E.total]
  rfl

variable [CompleteSpace H]

/-- Joint measurement in commuting subalgebras. No tensor decomposition
of the physical space is assumed. -/
def joint (hc : ∀ x y, Commute (E.op x) (F.op y)) : Measurement H (X × Y) where
  op xy := E.op xy.1 * F.op xy.2
  pos xy := Commute.mul_nonneg (E.pos _) (F.pos _) (hc _ _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, F.total, mul_one, E.total]

theorem joint_sum (hc : ∀ x y, Commute (E.op x) (F.op y)) (x : X) :
    ∑ y, (E.joint F hc).op (x,y) = E.op x := by
  simp only [joint, ← Finset.mul_sum, F.total, mul_one]

theorem joint_readout (hc : ∀ x y, Commute (E.op x) (F.op y))
    (f : X → ℂ) (g : Y → ℂ) :
    (E.joint F hc).readout (fun xy => g xy.2 - f xy.1) =
      F.readout g - E.readout f := by
  simp only [readout, Fintype.sum_prod_type, sub_smul, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [joint, ← Finset.smul_sum, ← Finset.sum_mul, E.total, one_mul]
  · simp only [← Finset.smul_sum, E.joint_sum F hc]

end Measurement

end TruthMines.ThermalPressure
