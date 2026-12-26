/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.MirabolicGeometry
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Ring.Units

/-! # Actual upper-left block embeddings in an ambient unit algebra

For local mirabolic induction we retain smoothness in the original
ambient general linear group. The genuine upper-left block inclusions
are affine-linear in matrix entries. Last-column units and their
inverses therefore have linear growth in the additive coordinates.
-/
@[expose] public noncomputable section
set_option autoImplicit false
open Matrix Topology
open scoped Matrix Matrix.Norms.Operator
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {F R : Type*} [NormedField F] [NormedAlgebra ℝ F] [FiniteDimensional ℝ F]
  [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- A map of the true matrix unit group into a real Banach algebra's
unit group whose actual matrix-coordinate formula is affine. The
identity map and all nested block inclusions have this property. -/
structure AffineGLMap (m : ℕ) (F R : Type*) [NormedField F] [NormedAlgebra ℝ F]
    [FiniteDimensional ℝ F] [NormedRing R] [NormedAlgebra ℝ R] where
  action : Gn m F →* Rˣ
  linear : Matrix (Fin m) (Fin m) F→L[ℝ] R
  offset : R
  val_eq : ∀ g,(action g:R)=linear g.val+offset

def AffineGLMap.identity (m : ℕ) : AffineGLMap m F (Matrix (Fin m) (Fin m) F) where
  action := MonoidHom.id _
  linear := (LinearMap.id : Matrix (Fin m) (Fin m) F→ₗ[ℝ] Matrix (Fin m) (Fin m) F).toContinuousLinearMap
  offset := 0
  val_eq := by
    intro g
    change g.val=g.val+0
    exact (add_zero _).symm

/-- The linear upper-left matrix embedding, with a zero final row and
column. -/
def upperLeftLinear (m : ℕ) :
    Matrix (Fin m) (Fin m) F→L[ℝ] Matrix (Fin (m+1)) (Fin (m+1)) F :=
  ({ toFun := fun M=>Matrix.of fun i j=>Fin.lastCases 0
      (fun i' => Fin.lastCases 0 (fun j'=>M i' j') j) i
     map_add' := by
       intro M N
       ext i j
       induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp
     map_smul' := by
       intro c M
       ext i j
       induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp } :
      Matrix (Fin m) (Fin m) F→ₗ[ℝ] Matrix (Fin (m+1)) (Fin (m+1)) F).toContinuousLinearMap

/-- The affine term in the upper-left embedding of invertible matrices. -/
def lowerRightIdentity (m : ℕ) : Matrix (Fin (m+1)) (Fin (m+1)) F :=
  Matrix.single (Fin.last m) (Fin.last m) 1

theorem mirabolicLevi_val_eq_affine {m : ℕ} (g : Gn m F) :
    (mirabolicLevi m F g).val.val=upperLeftLinear m g.val+lowerRightIdentity m := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [mirabolicLevi,upperLeftLinear,lowerRightIdentity,Matrix.single_apply,Fin.castSucc_ne_last,Ne.symm (Fin.castSucc_ne_last _)]

/-- Restriction to the genuine upper-left block preserves the affine
matrix-coordinate interface. -/
def AffineGLMap.levi {m : ℕ} (i : AffineGLMap (m+1) F R) : AffineGLMap m F R where
  action := i.action.comp ((mirabolicSubgroup (m+1) F).subtype.comp (mirabolicLevi m F))
  linear := i.linear.comp (upperLeftLinear m)
  offset := i.linear (lowerRightIdentity m)+i.offset
  val_eq := by
    intro g
    change (i.action (mirabolicLevi m F g).val:R)=_
    rw [i.val_eq,mirabolicLevi_val_eq_affine,map_add,add_assoc]
    rfl

/-- The linear additive last-column perturbation of the identity
matrix. -/
def lastColumnLinear (m : ℕ) :
    (Fin m→F)→L[ℝ] Matrix (Fin (m+1)) (Fin (m+1)) F :=
  ({ toFun := fun b=>Matrix.of fun i j=>Fin.lastCases 0
      (fun i' => Fin.lastCases (b i') (fun _=>0) j) i
     map_add' := by
       intro a b
       ext i j
       induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp
     map_smul' := by
       intro c b
       ext i j
       induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp } :
      (Fin m→F)→ₗ[ℝ] Matrix (Fin (m+1)) (Fin (m+1)) F).toContinuousLinearMap

theorem mirabolicColumn_val_eq_affine {m : ℕ} (b : Fin m→F) :
    (mirabolicColumn m F (Multiplicative.ofAdd b)).val.val=1+lastColumnLinear m b := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [mirabolicColumn,lastColumnLinear,Matrix.one_apply,Fin.castSucc_ne_last,Ne.symm (Fin.castSucc_ne_last _)]

/-- The actual last-column group in the ambient unit algebra. -/
def AffineGLMap.column {m : ℕ} (i : AffineGLMap (m+1) F R) :
    Multiplicative (Fin m→F)→*Rˣ :=
  i.action.comp ((mirabolicSubgroup (m+1) F).subtype.comp (mirabolicColumn m F))

theorem AffineGLMap.column_val_eq {m : ℕ} (i : AffineGLMap (m+1) F R) (b : Fin m→F) :
    (i.column (Multiplicative.ofAdd b):R) =
      i.linear 1 + i.offset + (i.linear.comp (lastColumnLinear m)) b := by
  change (i.action (mirabolicColumn m F (Multiplicative.ofAdd b)).val:R)=_
  rw [i.val_eq,mirabolicColumn_val_eq_affine,map_add]
  simp only [ContinuousLinearMap.comp_apply]
  abel

/-- Exact ambient continuity and linear norm growth of every last-column
translate and its inverse, for any continuous-linear row coordinate map. -/
theorem AffineGLMap.column_growth {m : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (i : AffineGLMap (m+1) F R) (d : V→L[ℝ](Fin m→F)) :
    Continuous (fun u=>i.column (Multiplicative.ofAdd (d u))) ∧
    ∃ C≥0,∀ u,(‖(i.column (Multiplicative.ofAdd (d u)):R)‖≤C*(1+‖u‖)) ∧
      ‖(((i.column (Multiplicative.ofAdd (d u)))⁻¹:Rˣ):R)‖≤C*(1+‖u‖) := by
  let a := i.linear 1+i.offset
  let L := (i.linear.comp (lastColumnLinear m)).comp d
  have he (u : V) : (i.column (Multiplicative.ofAdd (d u)):R)=a+L u :=
    i.column_val_eq (d u)
  have hInv (u : V) : (((i.column (Multiplicative.ofAdd (d u)))⁻¹:Rˣ):R)=a-L u := by
    rw [←map_inv]
    change (i.column (Multiplicative.ofAdd (-d u)):R)=_
    rw [i.column_val_eq,map_neg]
    simp only [a,L,sub_eq_add_neg,ContinuousLinearMap.comp_apply]
  refine ⟨?_,‖a‖+‖L‖,by positivity,fun u=>⟨?_,?_⟩⟩
  · apply Units.isOpenEmbedding_val.isInducing.continuous_iff.mpr
    change Continuous (fun u=>(i.column (Multiplicative.ofAdd (d u)):R))
    simp_rw [he]
    exact continuous_const.add L.continuous
  · rw [he]
    calc
      _≤‖a‖+‖L u‖ := norm_add_le _ _
      _≤‖a‖+‖L‖*‖u‖ := add_le_add_right (L.le_opNorm u) _
      _≤_ := by nlinarith [norm_nonneg a,norm_nonneg L,norm_nonneg u,
        mul_nonneg (norm_nonneg a) (norm_nonneg u)]
  · rw [hInv]
    calc
      _≤‖a‖+‖L u‖ := norm_sub_le _ _
      _≤‖a‖+‖L‖*‖u‖ := add_le_add_right (L.le_opNorm u) _
      _≤_ := by nlinarith [norm_nonneg a,norm_nonneg L,norm_nonneg u,
        mul_nonneg (norm_nonneg a) (norm_nonneg u)]

end TruthMines.Core.NumberTheory.Automorphic.Global
end
