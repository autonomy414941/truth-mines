/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNHaar
public import TruthMines.Core.Geometry.QuaternionRotation
import Mathlib.Tactic

/-! # Native special-unitary two-by-two quaternion coordinates

The coordinate convention is the one already used by the SU(2) Haar
sphere law. It reverses Hamilton quaternion multiplication; conjugating
the quaternion switches to the multiplicative convention. These pure
coordinate identities are shared by the Haar/block-spin proofs and the
quaternionic rotation cover.
-/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory Set Finset Matrix Filter
open scoped BigOperators Matrix Topology ENNReal

/-- Entrywise quaternion conjugation relations for `A ∈ SU(2)`:
`A₁₁ = star A₀₀` and `A₁₀ = -star A₀₁`. -/
theorem su2_entries_conj (A : SUN 2) :
    A.1 1 1 = star (A.1 0 0) ∧ A.1 1 0 = -star (A.1 0 1) := by
  rcases Matrix.mem_specialUnitaryGroup_iff.mp A.2 with ⟨hU, hdet⟩
  have hstar_mul : A.1ᴴ * A.1 = 1 := (Matrix.mem_unitaryGroup_iff'.mp hU)
  rw [Matrix.det_fin_two] at hdet
  let B : Matrix (Fin 2) (Fin 2) ℂ := !![A.1 1 1, -A.1 0 1; -A.1 1 0, A.1 0 0]
  have hAB : A.1 * B = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, Matrix.mul_apply, Fin.sum_univ_two]
    · exact hdet
    · ring
    · ring
    · linear_combination hdet
  have hEq : B = A.1ᴴ := calc
    B = (A.1ᴴ * A.1) * B := by rw [hstar_mul, Matrix.one_mul]
    _ = A.1ᴴ * (A.1 * B) := Matrix.mul_assoc _ _ _
    _ = A.1ᴴ := by rw [hAB, Matrix.mul_one]
  have h00 := congrFun (congrFun hEq 0) 0
  have h10 := congrFun (congrFun hEq 1) 0
  simp only [B, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.conjTranspose_apply] at h00 h10
  exact ⟨h00, by linear_combination -h10⟩

/-- Antipodal center element `-I₂ ∈ SUN 2` (`(-I₂)(-I₂)ᴴ = I₂`, `det(-I₂) = (-1)² = 1`). -/
def su2NegOne : SUN 2 :=
  ⟨-(1 : Matrix (Fin 2) (Fin 2) ℂ), by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff]
      simp
    · simp [Matrix.det_fin_two]⟩

/-- The original SU(2) sphere-coordinate matrix map, reversing Hamilton multiplication. -/
def quatMat (q : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(q 0 : ℂ) + Complex.I * (q 3 : ℂ), (q 2 : ℂ) + Complex.I * (q 1 : ℂ);
    -(q 2 : ℂ) + Complex.I * (q 1 : ℂ), (q 0 : ℂ) - Complex.I * (q 3 : ℂ)]

/-- The real coordinates extracting the inverse of the original matrix convention. -/
def quatOfMat (M : Matrix (Fin 2) (Fin 2) ℂ) : Fin 4 → ℝ :=
  ![(M 0 0).re, (M 0 1).im, (M 0 1).re, (M 0 0).im]

def quatNormSq (q : Fin 4 → ℝ) : ℝ :=
  ∑ i : Fin 4, (q i) ^ 2

theorem quatNormSq_eq (q : Fin 4 → ℝ) :
    quatNormSq q = (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 + (q 3) ^ 2 := by
  simp only [quatNormSq, Fin.sum_univ_four]

theorem quatMat_mul_conjTranspose (q : Fin 4 → ℝ) :
    quatMat q * (quatMat q)ᴴ = (quatNormSq q : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [quatNormSq_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] <;>
    apply Complex.ext <;> simp [sq] <;> ring

theorem det_quatMat (q : Fin 4 → ℝ) :
    (quatMat q).det = (quatNormSq q : ℂ) := by
  rw [quatNormSq_eq, Matrix.det_fin_two]
  simp only [quatMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  apply Complex.ext <;> simp [sq] <;> ring

theorem quatMat_quatOfMat_su2 (g : SUN 2) :
    quatMat (quatOfMat g.1) = g.1 := by
  rcases su2_entries_conj g with ⟨h11, h10⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatMat, quatOfMat, h11, h10] <;>
    apply Complex.ext <;> simp

theorem quatMat_mem_SUN_of_normSq_eq_one {q : Fin 4 → ℝ} (hq : quatNormSq q = 1) :
    quatMat q ∈ SUN 2 := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      quatMat_mul_conjTranspose, hq]
    simp
  · rw [det_quatMat, hq]
    simp

theorem quatMat_qmul_swap (p q : EuclideanSpace ℝ (Fin 4)) :
    quatMat (TruthMines.Core.Geometry.QuaternionRotation.qmul q p).ofLp =
      quatMat p.ofLp * quatMat q.ofLp := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatMat, TruthMines.Core.Geometry.QuaternionRotation.qmul, TruthMines.Core.Geometry.QuaternionRotation.mk4,
      Matrix.mul_apply, Fin.sum_univ_two] <;>
    apply Complex.ext <;> simp <;> ring

/-- Original SU(2) sphere coordinates as a Euclidean vector. -/
noncomputable def quatVecOfSU2 (g : SUN 2) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (quatOfMat g.1)

theorem norm_quatVecOfSU2 (g : SUN 2) :
    ‖quatVecOfSU2 g‖ = 1 := by
  have hdet_g : g.1.det = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp g.2).2
  have hsqC : ((‖quatVecOfSU2 g‖ ^ 2 : ℝ) : ℂ) = 1 := by
    have hnorm : ‖quatVecOfSU2 g‖ ^ 2 = quatNormSq (quatOfMat g.1) :=
      (TruthMines.Core.Geometry.QuaternionRotation.norm_sq_eq_four _).trans
        (quatNormSq_eq _).symm
    rw [hnorm, ← det_quatMat, quatMat_quatOfMat_su2, hdet_g]
  have hsq : ‖quatVecOfSU2 g‖ ^ 2 = 1 := by exact_mod_cast hsqC
  nlinarith [norm_nonneg (quatVecOfSU2 g)]

theorem continuous_quatMat : Continuous quatMat := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;>
    dsimp only [quatMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact (Complex.continuous_ofReal.comp (continuous_apply 0)).add
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply 3)))
  · exact (Complex.continuous_ofReal.comp (continuous_apply 2)).add
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply 1)))
  · exact (Complex.continuous_ofReal.comp (continuous_apply 2)).neg.add
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply 1)))
  · exact (Complex.continuous_ofReal.comp (continuous_apply 0)).sub
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply 3)))

/-- Quaternion coordinates on the actual unit three-sphere, in the
matrix convention used by the radial SU(2) construction. -/
noncomputable def su2SphereCoordinate (g : SUN 2) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨WithLp.toLp 2 ![(g.1 0 0).re, (g.1 0 1).im, (g.1 0 1).re, (g.1 0 0).im], by
    rw [Metric.mem_sphere, dist_zero_right]
    exact norm_quatVecOfSU2 g⟩

theorem su2SphereCoordinate_apply (g : SUN 2) (i : Fin 4) :
    (su2SphereCoordinate g).1 i =
      (![(g.1 0 0).re, (g.1 0 1).im, (g.1 0 1).re, (g.1 0 0).im] : Fin 4 → ℝ) i := rfl

theorem continuous_su2SphereCoordinate : Continuous su2SphereCoordinate := by
  apply continuous_induced_rng.mpr
  change Continuous (fun g : SUN 2 => quatVecOfSU2 g)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  have h00 : Continuous (fun g : SUN 2 => g.1 0 0) :=
    (continuous_apply (0 : Fin 2)).comp ((continuous_apply (0 : Fin 2)).comp continuous_subtype_val)
  have h01 : Continuous (fun g : SUN 2 => g.1 0 1) :=
    (continuous_apply (1 : Fin 2)).comp ((continuous_apply (0 : Fin 2)).comp continuous_subtype_val)
  fin_cases i
  · exact Complex.continuous_re.comp h00
  · exact Complex.continuous_im.comp h01
  · exact Complex.continuous_re.comp h01
  · exact Complex.continuous_im.comp h00

end TruthMines.Core.MeasureTheory.GaugeTheory
end
