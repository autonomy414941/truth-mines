module

public import TruthMines.QuinticMass.Frame
public import TruthMines.QuinticMass.Action
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.Tactic.Linarith

/-!
# Comparison of the real symplectic determinant and the lattice determinant
-/

@[expose] public section

namespace TruthMines.QuinticMass

noncomputable section

open TruthMines.Core.Geometry.Hodge
open scoped ComplexConjugate
open Module
open TorusLefschetzFrame TorusHodgeRiemann

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  [IsScalarTower ℝ ℂ V]


open LinearMap

namespace Standard
def J : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of (fun i j => if Axis i j then 1 else if Axis j i then -1 else 0)

def mate : Fin 8 → Fin 8 := ![1,0,3,2,5,4,7,6]

theorem orthogonal : J * J.transpose = 1 := by
  have p : ∀ i j : Fin 8, j = mate i ∨ J i j = 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  have q : ∀ i j, J i (mate i) * J j (mate i) = if i = j then 1 else 0 := by decide
  ext i j
  rw [Matrix.mul_apply,Finset.sum_eq_single (mate i),Matrix.transpose_apply,q,Matrix.one_apply]
  · intro k _ hk
    rw [(p i k).resolve_left hk,zero_mul]
  · exact fun h => False.elim (h (Finset.mem_univ _))

theorem square : J.det ^ 2 = 1 := by
  have e := congrArg Matrix.det orthogonal
  rw [Matrix.det_mul,Matrix.det_transpose,← pow_two,Matrix.det_one] at e
  exact e

end Standard

namespace Blocks.Adapted
variable {s : Blocks V} {θ : V → V → ℝ} {B : Basis (Fin 4) ℂ V} {L : Submodule ℤ V}
  (f : s.Adapted θ B) (pol : s.Polarized L θ)
include f pol

theorem standard_form :
    (Int.castRingHom ℝ).mapMatrix Standard.J =
    BilinForm.toMatrix (realFrame B) pol.form.bilinear := by
  ext i j
  rw [BilinForm.toMatrix_apply]
  change ((if Axis i j then 1 else if Axis j i then -1 else 0 : ℤ) : ℝ) =
    θ (frame B i) (frame B j)
  rcases lt_trichotomy i j with e|e|e
  · have q : ¬Axis j i := by unfold Axis; omega
    rw [f.matrix i j e,ite_eq_right q]
    split <;> simp
  · subst j
    have q : ¬Axis i i := by unfold Axis; omega
    rw [pol.diag_zero,ite_eq_right q,ite_eq_right q,Int.cast_zero]
  · have q : ¬Axis i j := by unfold Axis; omega
    rw [pol.form.skew (frame B j),f.matrix j i e,ite_eq_right q]
    split <;> simp

theorem real_det :
    |(BilinForm.toMatrix (realFrame B) pol.form.bilinear).det| = 1 := by
  rw [← f.standard_form pol,← RingHom.map_det]
  have e : ((Int.castRingHom ℝ) Standard.J.det) ^ 2 = 1 := by
    rw [← map_pow,Standard.square,map_one]
  rw [← sq_abs] at e
  nlinarith [abs_nonneg ((Int.castRingHom ℝ) Standard.J.det)]

variable [FiniteDimensional ℝ V] [DiscreteTopology L] [IsZLattice ℝ L]
  (v : Basis (Fin 8) ℤ L)

omit f [IsScalarTower ℝ ℂ V] in
theorem gram_real :
    (Int.castRingHom ℝ).mapMatrix (pol.form.gram v) =
    (BilinForm.toMatrix (v.ofZLatticeBasis ℝ L) pol.form.bilinear).transpose := by
  ext i j
  rw [Matrix.transpose_apply,BilinForm.toMatrix_apply,
    Basis.ofZLatticeBasis_apply,Basis.ofZLatticeBasis_apply]
  exact pol.form.cast_pair (v j) (v i)

theorem gram_abs : ((pol.form.gram v).det.natAbs : ℝ) =
    TorusIntegration.cellVolume L B v ^ 2 := by
  rw [Nat.cast_natAbs,Int.cast_abs]
  change |(Int.castRingHom ℝ) (pol.form.gram v).det| = _
  rw [RingHom.map_det,gram_real pol v,Matrix.det_transpose,
    ← BilinForm.toMatrix_mul_basis_toMatrix (realFrame B) (v.ofZLatticeBasis ℝ L),
    Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,abs_mul,abs_mul,f.real_det pol,
    mul_one,TorusIntegration.cellVolume,Basis.det_apply,pow_two]

end Blocks.Adapted

end

end TruthMines.QuinticMass
