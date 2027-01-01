module

public import TruthMines.Results.NullFaceAttachment.Statement.Spacetime
public import TruthMines.Results.NullFaceAttachment.Basic
public import TruthMines.Results.BlackHoleCauchyHorizonInextendibility.SphericalCollarChart
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Product coordinates for a four-dimensional maximal-atlas chart -/

@[expose] public noncomputable section

open Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology
open TruthMines.Results.WeakNullPatchEnergy

namespace TruthMines.Results.NullFaceAttachment

open TruthMines.Core.Geometry.Lorentzian.TimeSpatialCoordinates4 (joinTimeSpatial4)

open scoped Manifold
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.AsymptoticallyKasnerInextendibility
open TruthMines.Results.BlackHoleCauchyHorizonInextendibility

local notation "I₄" => 𝓘(ℝ, Vec4)
local notation "Iₑ" => 𝓘(ℝ, Event)

namespace Atlas

open Chart
attribute [local instance] Chart.formSpace Chart.formGroup

def pack : Event ≃L[ℝ] Vec4 :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := fun p => WithLp.toLp 2 ![p.1,p.2.1.1,p.2.1.2,p.2.2]
    invFun := fun y => (y 0,(y 1,y 2),y 3)
    left_inv := fun _ => rfl
    right_inv := by intro y; ext i; fin_cases i <;> rfl
    map_add' := by intro x y; ext i;fin_cases i <;> rfl
    map_smul' := by intro c y; ext i;fin_cases i <;> rfl }

def scaled (r : ℝ) (hr : 0 < r) : Event ≃L[ℝ] Vec4 :=
  pack.trans (LinearEquiv.smulOfNeZero ℝ Vec4 r hr.ne').toContinuousLinearEquiv

lemma scaled_apply {r : ℝ} (hr : 0 < r) (x : Event) : scaled r hr x = r • pack x := rfl

lemma scaled_axis {r : ℝ} (hr : 0 < r) (t : ℝ) :
    scaled r hr (axis t) = joinTimeSpatial4 (r*t) 0 := by
  rw [scaled_apply]
  ext i
  fin_cases i
  · rfl
  all_goals change r * (0:ℝ) = 0;ring

def coeff (k : Event ≃L[ℝ] Vec4) (i : Fin 4) : Event →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp k.toContinuousLinearMap

def mono (k : Event ≃L[ℝ] Vec4) (i j : Fin 4) : Form :=
  (coeff k i).smulRight (coeff k j)

def matrixForm (k : Event ≃L[ℝ] Vec4) (B : Matrix (Fin 4) (Fin 4) ℝ) : Form :=
  ∑ i, ∑ j, B i j • mono k i j

lemma matrix_eval (k : Event ≃L[ℝ] Vec4) (B : Matrix (Fin 4) (Fin 4) ℝ) (X Z : Event) :
    matrixForm k B X Z = ∑ i, ∑ j, B i j * k X i * k Z j := by
  simp only [matrixForm,sum_apply,smul_apply,smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change B i j * (k X i * k Z j) = _
  ring

lemma matrix_symmetric (k : Event ≃L[ℝ] Vec4) {B : Matrix (Fin 4) (Fin 4) ℝ}
    (h : ∀ i j, B i j = B j i) (X Z : Event) :
    matrixForm k B X Z = matrixForm k B Z X := by
  rw [matrix_eval,matrix_eval,Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [h j i]
  ring

lemma matrix_scale {r : ℝ} (hr : 0 < r) (B : Matrix (Fin 4) (Fin 4) ℝ) (X Z : Event) :
    matrixForm (scaled r hr) B X Z = r^2 * matrixForm pack B X Z := by
  rw [matrix_eval,matrix_eval,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [scaled_apply,PiLp.smul_apply,smul_eq_mul]
  ring

lemma initial (X : Event) : matrixForm pack minkowskiMat4 X X =
    -X.1^2 + X.2.1.1^2 + X.2.1.2^2 + X.2.2^2 := by
  rw [matrix_eval]
  simp only [Fin.sum_univ_four]
  norm_num [minkowskiMat4,show pack X 0 = X.1 from rfl,show pack X 1 = X.2.1.1 from rfl,
    show pack X 2 = X.2.1.2 from rfl,show pack X 3 = X.2.2 from rfl]
  ring

end Atlas

end TruthMines.Results.NullFaceAttachment
