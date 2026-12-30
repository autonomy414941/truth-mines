module
public import TruthMines.Results.DistributedReadoutBarrier.PacketReflection
public import TruthMines.Results.DistributedReadoutBarrier.PhysicalSlices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The same reflection works after any diagonal report tilt. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  {R : ChangeRow α β} {i : Option Bool} {δ : ℝ}


namespace ChangeRow

variable {ρ s t : ℂ}

public theorem turned (h : R.valid) (s t : ℂ) :
    R.unitary * R.tilted s t false = R.tilted s t true * R.route none := by
  rw [tilted, tilted, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    ← Matrix.mul_assoc R.unitary R.Z, phase_commute h, Matrix.mul_assoc R.Z R.unitary, swap h,
    Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc R.Z]

public theorem tilt_contracted (h : R.valid) (s t : ℂ) (i : Option Bool) :
    R.P * (R.tilted s t true * R.route i) = R.P * R.tilted s t false := by
  simp only [tilted, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_smul,
    Matrix.mul_assoc R.Z, ← Matrix.mul_assoc R.P R.Z, h.disjoint,
    contracted h]

omit [Fintype β] in
public theorem tilt_gram (h : R.valid) (ht : star s * s + star t * t = 1) (b c : Bool) :
    (R.tilted s t b)ᴴ * R.tilted s t c = if b = c then 1 else 0 := by
  have he : (R.W b)ᴴ * R.Z * R.W c = 0 := by rw [Matrix.mul_assoc, h.fair]
  have hz : (R.W b)ᴴ * R.Z * (R.Z * R.W c) = (R.W b)ᴴ * R.W c := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc _ R.Z R.Z, h.square, Matrix.mul_one]
  simp only [tilted, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_mul, h.phase.eq, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_add,
    Matrix.mul_smul, he, hz, h.fair, smul_zero, add_zero, zero_add, smul_smul,
    ← add_smul, h.gram]
  rw [mul_comm s, mul_comm t, ht, one_smul]

public theorem tilted_norm (h : R.valid) (ht : star s * s + star t * t = 1) (b : Bool)
    (x : β → ℂ) : vectorNormSq (R.tilted s t b *ᵥ x) = vectorNormSq x := by
  rw [← norm_self, ← norm_self]
  unfold overlap
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, tilt_gram h ht,
    ite_eq_left rfl, Matrix.one_mulVec]

public theorem route_norm (h : R.valid) (i : Option Bool) (x : β → ℂ) :
    vectorNormSq (R.route i *ᵥ x) = vectorNormSq x := by
  rw [← norm_self, ← norm_self]
  unfold overlap
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, (route_herm h i).eq,
    route_self h, Matrix.one_mulVec]

public theorem unitary_overlap (h : R.valid) (x y : α → ℂ) :
    overlap (R.unitary *ᵥ x) (R.unitary *ᵥ y) = overlap x y := by
  unfold overlap
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, (herm h).eq,
    involution h, Matrix.one_mulVec]

public theorem unitary_norm (h : R.valid) (x : α → ℂ) :
    vectorNormSq (R.unitary *ᵥ x) = vectorNormSq x := by
  rw [← norm_self, unitary_overlap h, norm_self]

public theorem unitary_twice (h : R.valid) (x : α → ℂ) :
    R.unitary *ᵥ R.unitary *ᵥ x = x := by
  rw [Matrix.mulVec_mulVec, involution h, Matrix.one_mulVec]

public theorem dressed_swap (h : R.valid) (ρ s t : ℂ) :
    R.unitary * R.dressed ρ s t false = R.dressed ρ s t true * R.route none := by
  rw [dressed, dressed, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, turned h,
    ← Matrix.mul_assoc R.unitary R.P, fix_clean h, Matrix.add_mul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_assoc R.P, tilt_contracted h]

end ChangeRow

end
end TruthMines.Results.DistributedReadoutBarrier
