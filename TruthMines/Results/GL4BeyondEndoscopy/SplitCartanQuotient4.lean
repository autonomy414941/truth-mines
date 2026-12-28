-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.SplitCartanIwasawa4

/-! # Genuine split-Cartan quotient from the actual Iwasawa shell

The positive diagonal of the native NAK factorization transforms by the
absolute value of the left split torus element. Its sign is absorbed into
the orthogonal factor. Consequently the shell condition, which is
insensitive to signs, has the true normalized Haar fibre mass. -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix MeasureTheory MeasureTheory.Measure Set Filter Topology
open scoped Classical BigOperators Matrix Matrix.Norms.Operator ENNReal Topology
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet
open TruthMines.Core.LinearAlgebra
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.MeasureTheory.InverseCoset
open TruthMines.Core.MeasureTheory.Weil

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "V4" => Fin 4 → ℝ
local notation "M4" => Matrix (Fin 4) (Fin 4) ℝ
local notation "N4" => UpperCoordinates 4

def absRealUnit4 (d : ℝˣ) : ℝˣ := Units.mk0 |(d:ℝ)| (abs_ne_zero.mpr d.ne_zero)
def signRealUnit4 (d : ℝˣ) : ℝˣ := (absRealUnit4 d)⁻¹*d

theorem absRealUnit_sign_mul4 (d : ℝˣ) : absRealUnit4 d*signRealUnit4 d = d := by
  simp [signRealUnit4]

theorem signRealUnit_abs4 (d : ℝˣ) : |(signRealUnit4 d:ℝ)| = 1 := by
  change abs ((abs (d:ℝ))⁻¹ * (d:ℝ)) = 1
  rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr (abs_nonneg _)),
    inv_mul_cancel₀ (abs_ne_zero.mpr d.ne_zero)]

/-- The true signs of the diagonal matrix belong to the orthogonal factor. -/
def splitSignOrth4 (d : Fin 4 → ℝˣ) : orthInGL 4 :=
  ⟨Gn.diag (fun i => signRealUnit4 (d i)),
    (orthInGL_iff 4 _).mpr (by
      rw [Matrix.mem_orthogonalGroup_iff,Gn.val_diag,Matrix.diagonal_transpose,Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i=j
      · subst j
        rw [Matrix.diagonal_apply_eq,Matrix.one_apply_eq]
        have h := signRealUnit_abs4 (d i)
        nlinarith [sq_abs ((signRealUnit4 (d i)):ℝ)]
      · simp [Matrix.diagonal_apply_ne _ hij,Matrix.one_apply_ne hij])⟩

def positiveDiagMultiply4 (d : Fin 4 → ℝˣ) (a : positiveDiagonal 4) : positiveDiagonal 4 :=
  ⟨fun i => abs (d i:ℝ) * a.val i,fun i => mul_pos (abs_pos.mpr (d i).ne_zero) (a.property i)⟩

private theorem splitDiag_eq_Gn4 (d : Fin 4 → ℝˣ) : splitTorusHom4 d = Gn.diag d := by
  apply Units.ext
  rfl

private theorem splitDiag_mul_positive4 (d : Fin 4 → ℝˣ) (a : positiveDiagonal 4) :
    Gn.diag d * positiveDiagonalGL a =
      positiveDiagonalGL (positiveDiagMultiply4 d a) * (splitSignOrth4 d).val := by
  rw [positiveDiagonalGL_eq4,positiveDiagonalGL_eq4]
  change Gn.diag d*Gn.diag (positiveDiagonalUnits4 a) =
    Gn.diag (positiveDiagonalUnits4 (positiveDiagMultiply4 d a))*Gn.diag (fun i => signRealUnit4 (d i))
  rw [← map_mul,← map_mul]
  congr 1
  funext i
  apply Units.ext
  change (d i:ℝ)*a.val i = abs (d i:ℝ) * a.val i * (signRealUnit4 (d i):ℝ)
  have hh : abs (d i:ℝ) * (signRealUnit4 (d i):ℝ) = d i :=
    congrArg Units.val (absRealUnit_sign_mul4 (d i))
  rw [mul_right_comm,hh]

/-- Its actual positive diagonal is continuous and transforms by the
absolute value of each left split-torus coordinate. -/
def positiveIwasawaCoordinate4 (g : RealGL4) : positiveDiagonal 4 :=
  ((realIwasawaHomeomorph 4).symm g).1

theorem continuous_positiveIwasawaCoordinate4 : Continuous positiveIwasawaCoordinate4 :=
  continuous_fst.comp (realIwasawaHomeomorph 4).symm.continuous

theorem positiveIwasawaCoordinate4_mul (d : Fin 4 → ℝˣ) (g : RealGL4) :
    positiveIwasawaCoordinate4 (splitTorusHom4 d*g) =
      positiveDiagMultiply4 d (positiveIwasawaCoordinate4 g) := by
  obtain ⟨⟨a,u,k⟩,rfl⟩ := (realIwasawaHomeomorph 4).surjective g
  let v := rescaleEntries d⁻¹ u
  let k' : orthInGL 4 := splitSignOrth4 d*k
  have hu : Gn.diag d*(rootChart 4 u).val = (rootChart 4 v).val*Gn.diag d := by
    dsimp [v]
    rw [rescaleEntries_group,map_inv,inv_inv]
    group
  have h : splitTorusHom4 d*realIwasawaHomeomorph 4 (a,u,k) =
      realIwasawaHomeomorph 4 (positiveDiagMultiply4 d a,v,k') := by
    simp only [realIwasawaHomeomorph_apply,realIwasawaMap,splitDiag_eq_Gn4]
    rw [← mul_assoc,← mul_assoc,hu,mul_assoc (rootChart 4 v).val,splitDiag_mul_positive4]
    change _ = (rootChart 4 v).val * positiveDiagonalGL (positiveDiagMultiply4 d a) *
      ((splitSignOrth4 d).val*k.val)
    group
  unfold positiveIwasawaCoordinate4
  rw [h,(realIwasawaHomeomorph 4).symm_apply_apply,(realIwasawaHomeomorph 4).symm_apply_apply]

theorem positiveIwasawaCoordinate4_AN (a : positiveDiagonal 4) (u : N4) (k : orthInGL 4) :
    positiveIwasawaCoordinate4 (positiveDiagonalGL a*(rootChart 4 u).val*k.val) = a := by
  let d := positiveDiagonalUnits4 a
  let v := rescaleEntries d⁻¹ u
  have hv : (rootChart 4 v).val * positiveDiagonalGL a =
      positiveDiagonalGL a*(rootChart 4 u).val := by
    dsimp [v]
    rw [rescaleEntries_group,positiveDiagonalGL_eq4,map_inv,inv_inv]
    change Gn.diag d*(rootChart 4 u).val*(Gn.diag d)⁻¹*Gn.diag d = Gn.diag d*(rootChart 4 u).val
    group
  rw [← hv,← show realIwasawaHomeomorph 4 (a,v,k) =
      (rootChart 4 v).val*positiveDiagonalGL a*k.val from realIwasawaHomeomorph_apply 4 (a,v,k)]
  unfold positiveIwasawaCoordinate4
  rw [(realIwasawaHomeomorph 4).symm_apply_apply]

/-- The shell coordinate is measurable in the actual split torus. -/
def splitIwasawaShellCoordinate4 (g : RealGL4) : splitTorus4 :=
  ⟨positiveDiagonalGL (positiveIwasawaCoordinate4 g),
    positiveDiagonalGL_splitTorus4 (positiveIwasawaCoordinate4 g)⟩

theorem measurable_splitIwasawaShellCoordinate4 : Measurable splitIwasawaShellCoordinate4 := by
  exact (continuous_positiveDiagonalGL4.measurable.comp continuous_positiveIwasawaCoordinate4.measurable).subtype_mk

theorem splitIwasawaShellCoordinate4_mem (h : splitTorus4) (g : RealGL4) :
    splitIwasawaShellCoordinate4 (h.val*g) ∈ splitShell4 ↔
      h*splitIwasawaShellCoordinate4 g ∈ splitShell4 := by
  rcases h with ⟨_,d,rfl⟩
  let a := positiveIwasawaCoordinate4 g
  change (∀ i : Fin 4, |(positiveDiagonalGL (positiveIwasawaCoordinate4 (splitTorusHom4 d*g))).val i i| ∈
      Icc (1:ℝ) (Real.exp 1)) ↔
    (∀ i : Fin 4, |((splitTorusHom4 d).val*(positiveDiagonalGL a).val) i i| ∈ Icc (1:ℝ) (Real.exp 1))
  rw [positiveIwasawaCoordinate4_mul]
  change (∀ i : Fin 4, |(Matrix.diagonal (fun j => abs (d j:ℝ) * a.val j)) i i| ∈
      Icc (1:ℝ) (Real.exp 1)) ↔
    (∀ i : Fin 4, |(Matrix.diagonal (fun j => (d j:ℝ))*Matrix.diagonal a.val) i i| ∈
      Icc (1:ℝ) (Real.exp 1))
  rw [Matrix.diagonal_mul_diagonal]
  simp only [Matrix.diagonal_apply_eq,abs_mul,abs_abs]

end TruthMines.Results.GL4BeyondEndoscopy
