/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.GramIwasawa
public import TruthMines.Core.LinearAlgebra.GeneralLinear.Basic

import TruthMines.Core.NumberTheory.Automorphic.LocalMeasure
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The real spherical inducing section

The Gram-flag diagonal gives the normalized right-orthogonal invariant
section and its standard left upper-Borel equivariance. The algebraic
section is the shared real Whittaker construction from Truth Mines
commit 71d869b0502fca73dc63a928e20e9e1183920103. The positive Gram ratios
give continuity of the complex powers without a branch cut.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open Matrix
open TruthMines.Core.LinearAlgebra.GeneralLinear
open scoped Matrix

namespace TruthMines.Core.NumberTheory.Automorphic.RealWhittaker

variable {n : ℕ}
local notation "Ix" => Fin n
local notation "Mat" => Matrix Ix Ix ℝ
local notation "GL" => Gn n ℝ

/-- Half the sum of the positive roots at coordinate i (indexed starting from zero). -/
def rootShift (i:Ix):ℂ:=((n:ℂ)-1)/2-(i.val:ℂ)

def sphericalVector (a:Ix→ℂ)(g:GL):ℂ:=
  ∏i:Ix,(diagonalCoordinate g i:ℂ)^(a i+rootShift i)
@[simp] theorem sphericalVector_one (a:Ix→ℂ):sphericalVector a (1:GL)=1:=by simp [sphericalVector]

theorem sphericalVector_right_orthogonal (a:Ix→ℂ)(g k:GL)(hk:(k:Mat)∈Matrix.orthogonalGroup Ix ℝ):
    sphericalVector a (g*k)=sphericalVector a g:=by
  unfold sphericalVector diagonalCoordinate
  simp only [flagVolume_right_orthogonal _ g k hk]

theorem sphericalVector_left_upper (a:Ix→ℂ)(b g:GL)(upper:(b:Mat).IsUpperTriangular):
    sphericalVector a (b*g)=(∏i:Ix,((|(b:Mat) i i|:ℝ):ℂ)^(a i+rootShift i))*sphericalVector a g:=by
  unfold sphericalVector
  rw [←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [diagonalCoordinate_upper _ _ upper]
  rw [Complex.ofReal_mul]
  exact Complex.mul_cpow_ofReal_nonneg (abs_nonneg _) (diagonalCoordinate_pos _ _).le _

theorem continuous_flagVolume (s : Finset Ix) : Continuous (flagVolume (n := n) s) := by
  have hv : Continuous (fun g : GL => g.val) :=
    (TruthMines.Core.NumberTheory.Automorphic.generalLinearGroup_val_isEmbedding (F := ℝ) n).continuous
  exact Real.continuous_sqrt.comp <|
    ((hv.matrix_mul hv.matrix_transpose).matrix_submatrix (fun i : s => i.val)
      (fun i : s => i.val)).matrix_det

theorem continuous_diagonalCoordinate (i : Ix) : Continuous (fun g : GL => diagonalCoordinate g i) :=
  (continuous_flagVolume (Finset.Ici i)).div (continuous_flagVolume (Finset.Ioi i))
    (fun g => (flagVolume_pos _ g).ne')

theorem continuous_ofReal_cpow_pos {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) (hp : ∀ x, 0 < f x) (z : ℂ) :
    Continuous (fun x => (f x : ℂ)^z) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have hz : ContinuousAt (fun u : ℂ => u^z) (f x : ℂ) :=
    continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.2 (hp x))
  change ContinuousAt ((fun u : ℂ => u^z) ∘ (fun y : X => (f y : ℂ))) x
  have hfc : Continuous (fun y : X => (f y : ℂ)) := Complex.continuous_ofReal.comp hf
  have hfcx : ContinuousAt (fun y : X => (f y : ℂ)) x := hfc.continuousAt
  exact ContinuousAt.comp (f := fun y : X => (f y : ℂ)) (g := fun u : ℂ => u ^ z) hz hfcx

theorem sphericalVector_continuous (a : Ix → ℂ) : Continuous (sphericalVector a) := by
  unfold sphericalVector
  exact continuous_finsetProd _ (fun i _ => continuous_ofReal_cpow_pos
    (continuous_diagonalCoordinate i) (fun g => diagonalCoordinate_pos g i) _)

end TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
