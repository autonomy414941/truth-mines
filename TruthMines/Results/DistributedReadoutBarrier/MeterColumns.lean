module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Source
public import TruthMines.Results.DistributedReadoutBarrier.SharpAngle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! The block Gram identities and the contracted coordinates of a signed readout. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  {M : Frame α β} {f g : Op β}


namespace Frame

variable {z : Fin M.symbols → ℂ}

@[expose] public def align (M : Frame α β) (U : Op β) : Prop :=
  Uᴴ * U = 1 ∧ ∀ y, M.P * (M.B true y * U) = M.P * M.B false y

omit [Fintype β] [DecidableEq α] in
public theorem raw_gram (h : M.valid) (hz : (∑ y, star (z y) * z y) = 1) (b c : Bool) :
    (M.raw z b)ᴴ * M.raw z c = if b = c then 1 else 0 := by
  rw [raw, raw, Matrix.conjTranspose_sum, Matrix.sum_mul]
  by_cases hbc : b = c
  · subst c
    simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.mul_smul,
      h.gram, true_and, smul_ite, smul_zero, sum_ite_eq, mem_univ, ite_true, smul_smul,
      ← sum_smul]
    have hw : (∑ i, z i * star (z i)) = 1 := by simp_rw [mul_comm (z _), hz]
    rw [hw, one_smul]
  · simp [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.mul_smul,
      h.gram, hbc]

omit [DecidableEq α] in
public theorem contracted (hf : M.align f) (z : Fin M.symbols → ℂ) :
    M.P * (M.raw z true * f) = M.P * M.raw z false := by
  simp only [raw, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    hf.2]

omit [DecidableEq α] in
public theorem raw_isometry (h : M.valid) (hz : (∑ y, star (z y) * z y) = 1)
    (b : Bool) (v : β → ℂ) :
    vectorNormSq (M.raw z b *ᵥ v) = vectorNormSq v := by
  rw [← norm_self, ← norm_self]
  unfold overlap
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, raw_gram h hz,
    ite_eq_left rfl, Matrix.one_mulVec]

omit [DecidableEq α] in
public theorem phase_isometry (hf : M.align f) (v : β → ℂ) :
    vectorNormSq (f *ᵥ v) = vectorNormSq v := by
  rw [← norm_self, ← norm_self]
  unfold overlap
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hf.1,
    Matrix.one_mulVec]

end Frame

namespace Meter

@[expose] public def frame (M : Meter α β) : Frame α β :=
  ⟨M.symbols,M.B,M.P⟩

variable {M : Meter α β} {f : β → ℂ}

omit [Fintype β] [DecidableEq α] in
public theorem raw_valid (h : M.valid) : M.frame.valid := ⟨h.project,h.idem,h.gram⟩

omit [Fintype α] [DecidableEq α] in
public theorem phase_inverse (hf : M.ports.fits f) :
    (Matrix.diagonal f)ᴴ * (Matrix.diagonal f) = 1 := by
  apply Matrix.mulVec_injective
  funext v i
  have he : star (f i) * f i = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hf.1, Complex.ofReal_one, one_pow]
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec, Matrix.diagonal_conjTranspose,
    Matrix.mulVec_diagonal, Matrix.mulVec_diagonal, Pi.star_apply, ← mul_assoc, he, one_mul]

omit [Fintype α] [DecidableEq α] in
public theorem phase_inverse' (hf : M.ports.fits f) :
    (Matrix.diagonal f) * (Matrix.diagonal f)ᴴ = 1 :=
  mul_eq_one_comm.mp (phase_inverse hf)

omit [DecidableEq α] in
public theorem columns (h : M.valid) (hf : M.ports.fits f) (y : Fin M.symbols) :
    M.P * (M.B true y * Matrix.diagonal f) = M.P * M.B false y := by
  rw [← Matrix.mul_assoc]
  ext a j
  rw [Matrix.mul_diagonal]
  rcases h.span y a j with ⟨hp,e⟩ | ⟨hn,e⟩ | ⟨h1,h2⟩
  · rw [e,hf.2.1 j hp,mul_one]
  · rw [e,hf.2.2 j hn,neg_mul_neg,mul_one]
  · rw [h1,h2,zero_mul]

omit [DecidableEq α] in
public theorem diagonal_align (h : M.valid) (hf : M.ports.fits f) :
    M.frame.align (Matrix.diagonal f) :=
  ⟨phase_inverse hf,columns h hf⟩

end Meter

end
end TruthMines.Results.DistributedReadoutBarrier
