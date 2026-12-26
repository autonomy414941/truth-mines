module

public import TruthMines.Results.BinarySidon.Frobenius

/-!
# Orthogonal projections, support and Frobenius mass
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BinarySidon

open Finset Function Real
open scoped Classical

open Matrix

variable {ι : Type} [Fintype ι] {P Q : Mat ι}

structure Proj (P : Mat ι) : Prop where
  symm : Pᵀ = P
  idem : P * P = P

theorem Proj.mul (hP : Proj P) (hQ : Proj Q) (hc : P * Q = Q * P) : Proj (P * Q) := by
  constructor
  · rw [transpose_mul, hP.symm, hQ.symm, hc]
  · rw [← Matrix.mul_assoc, Matrix.mul_assoc P Q P, ← hc, ← Matrix.mul_assoc,
      hP.idem, Matrix.mul_assoc, hQ.idem]

theorem Proj.right {A : Mat ι} (hP : Proj P) (hA : Aᵀ = A) (ha : P * A = A) :
    A * P = A := by
  simpa only [transpose_mul, hA, hP.symm] using congrArg Matrix.transpose ha

theorem Proj.psd (hP : Proj P) {A : Mat ι} (hA : A.PosSemidef) :
    (P * A * P).PosSemidef := by
  simpa only [hP.symm] using sandwich_psd hA P

theorem Proj.energy (hP : Proj P) (A : Mat ι) : mass (P * A) = pair A (P * A) := by
  rw [mass, pair, pair, transpose_mul, hP.symm, Matrix.mul_assoc, ← Matrix.mul_assoc P P,
    hP.idem]

theorem Proj.pythagoras (hP : Proj P) (A : Mat ι) :
    mass (A - P * A) = mass A - mass (P * A) := by
  rw [mass_sub, hP.energy]
  ring

theorem Proj.contract (hP : Proj P) (A : Mat ι) : mass (P * A) ≤ mass A :=
  sub_nonneg.mp ((hP.pythagoras A) ▸ mass_nonneg (A - P * A))

theorem Proj.contract_right (hP : Proj P) (A : Mat ι) : mass (A * P) ≤ mass A := by
  rw [← mass_transpose, transpose_mul, hP.symm]
  exact (hP.contract _).trans_eq (mass_transpose A)

theorem Proj.traced (hP : Proj P) (A : Mat ι) :
    mass (P * A) = (P * (A * Aᵀ)).trace := by
  rw [hP.energy, pair, trace_mul_comm, Matrix.mul_assoc]

theorem Proj.trace_sq (hP : Proj P) {A : Mat ι} (ha : P * A = A) :
    A.trace ^ 2 ≤ P.trace * mass A := by
  have h := pair_sq P A
  rwa [pair, hP.symm, ha, mass, pair, hP.symm, hP.idem] at h

theorem Proj.move (hP : Proj P) (A B : Mat ι) :
    pair (P * A * P) B = pair A (P * B * P) := by
  rw [pair, pair, transpose_mul, transpose_mul, hP.symm, Matrix.mul_assoc,
    trace_mul_comm P, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

theorem Proj.loss (hP : Proj P) (Q A : Mat ι) :
    mass (A - P * Q * A) ≤ 2 * (mass (A - P * A) + mass (A - Q * A)) := by
  have e : A - P * Q * A = A - P * A + P * (A - Q * A) := by
    rw [mul_sub, ← Matrix.mul_assoc, sub_add_sub_cancel]
  rw [e]
  exact (mass_add_le _ _).trans (by linarith [hP.contract (A - Q * A)])

theorem Proj.double_loss (hP : Proj P) {A : Mat ι} (hs : Aᵀ = A) :
    mass (A - P * A * P) ≤ 4 * mass (A - P * A) := by
  have e : A - P * A * P = A - P * A + P * (A - A * P) := by
    rw [mul_sub, ← Matrix.mul_assoc, sub_add_sub_cancel]
  have h : mass (A - A * P) = mass (A - P * A) := by
    rw [← mass_transpose, transpose_sub, transpose_mul, hs, hP.symm]
  rw [e]
  exact (mass_add_le _ _).trans (by linarith [hP.contract (A - A * P)])

variable [DecidableEq ι]

theorem Proj.residual (hP : Proj P) {A : Mat ι} (hA : A.PosSemidef)
    (hc : P * A = A * P) : (A - P * A * P).PosSemidef := by
  have e : A - P * A * P = (1-P) * A * (1-P)ᵀ := by
    have ep : P * A * P = P * A := by
      rw [Matrix.mul_assoc, ← hc, ← Matrix.mul_assoc, hP.idem]
    rw [transpose_sub, transpose_one, hP.symm, sub_mul, one_mul, mul_sub, mul_one, sub_mul,
      ep, ← hc, sub_self, sub_zero]
  rw [e]
  exact sandwich_psd hA _

theorem proj_diag (p : ι → Prop) [DecidablePred p] :
    Proj (diagonal (fun i ↦ if p i then (1:ℝ) else 0)) := by
  constructor
  · exact diagonal_transpose _
  · rw [diagonal_mul_diagonal]
    congr 1
    funext i
    split <;> norm_num

theorem proj_rotate {U D : Mat ι} (hU : Uᵀ * U = 1) (hD : Proj D) :
    Proj (U * D * Uᵀ) := by
  constructor
  · rw [transpose_mul, transpose_mul, transpose_transpose, hD.symm, Matrix.mul_assoc]
  · simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᵀ U, hU, one_mul, ← Matrix.mul_assoc D D, hD.idem]

end TruthMines.Results.BinarySidon
