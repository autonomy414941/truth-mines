module

public import TruthMines.Results.StabilizerEnergy.Density
public import TruthMines.Results.StabilizerEnergy.Dephase
import Mathlib.Tactic.Linarith

/-!
# Coset pinching on operators, effects and density matrices
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StabilizerEnergy

open TruthMines.Core.InformationTheory.Quantum.BinaryWeyl

open Finset TruthMines.Core.InformationTheory
open scoped InnerProductSpace Classical ComplexConjugate

variable {n m : ℕ} {α β : Type}
variable (f : Bits n → α) (k : Bits n → β)

def slit (a : α) : Op n where
  toFun v := mask v f a
  map_add' v w := by
    apply PiLp.ext
    intro x
    by_cases hx : f x = a <;> simp [mask_apply, hx]
  map_smul' c v := by
    apply PiLp.ext
    intro x
    by_cases hx : f x = a <;> simp [mask_apply, hx]

theorem slit_ap (a : α) (v : Vec n) : slit f a v = mask v f a := rfl

theorem slit_symm (a : α) : (slit f a).IsSymmetric := by
  intro v w
  rw [PiLp.inner_apply, PiLp.inner_apply]
  apply sum_congr rfl
  intro x _
  by_cases hx : f x = a <;> simp [slit_ap, mask_apply, hx]

theorem slit_sq (a : α) : slit f a * slit f a = slit f a := by
  apply LinearMap.ext
  intro v
  apply PiLp.ext
  intro x
  by_cases hx : f x = a <;> simp [Module.End.mul_apply, slit_ap, mask_apply, hx]

variable [Fintype α] [Fintype β]

theorem slit_sum : ∑ a, slit f a = 1 := by
  apply LinearMap.ext
  intro v
  apply PiLp.ext
  intro x
  simp [LinearMap.sum_apply, vec_sum_apply, slit_ap, mask_apply]

theorem slit_norm (v : Vec n) : ∑ a, ‖slit f a v‖ ^ 2 = ‖v‖ ^ 2 := by
  simp_rw [EuclideanSpace.norm_sq_eq]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_eq_single (f x)]
  · simp [slit_ap, mask_apply]
  · intro a _ h
    simp [slit_ap, mask_apply, Ne.symm h]
  · simp

def pinch (T : Op n) : Op n := ∑ a, slit f a * T * slit f a

theorem pinch_row (T : Op n) (v : Vec n) (x : Bits n) :
    pinch f T v x = T (mask v f (f x)) x := by
  simp [pinch, LinearMap.sum_apply, vec_sum_apply, Module.End.mul_apply, slit_ap, mask_apply]

theorem pinch_dual (T U : Op n) : rtr (pinch f T * U) = rtr (T * pinch f U) := by
  rw [pinch, pinch, sum_mul, mul_sum, rtr_sum, rtr_sum]
  apply sum_congr rfl
  intro a _
  rw [mul_assoc (slit f a) T, mul_assoc (slit f a), rtr_comm, mul_assoc, mul_assoc, mul_assoc]

theorem pinch_one : pinch f 1 = 1 := by simp [pinch, slit_sq, slit_sum]

theorem pinch_symm {T : Op n} (h : T.IsSymmetric) : (pinch f T).IsSymmetric := by
  intro v w
  simp only [pinch, LinearMap.sum_apply, sum_inner, inner_sum, Module.End.mul_apply]
  apply sum_congr rfl
  intro a _
  rw [slit_symm f a, h, slit_symm f a]

theorem pinch_energy (T : Op n) (v : Vec n) :
    energy (pinch f T) v = ∑ a, energy T (slit f a v) := by
  rw [pinch, energy_sum]
  apply sum_congr rfl
  intro a _
  rw [energy, Module.End.mul_apply, Module.End.mul_apply, ← slit_symm f a]
  rfl

theorem pinch_contraction {T : Op n} (h : ∀ u, ‖T u‖ ≤ ‖u‖) (v : Vec n) :
    ‖pinch f T v‖ ≤ ‖v‖ := by
  have hs : ‖pinch f T v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [← slit_norm f v]
    refine le_trans ?_ (sum_le_sum (s := univ)
      (fun a _ => pow_le_pow_left₀ (norm_nonneg _) (h (slit f a v)) 2))
    simp_rw [EuclideanSpace.norm_sq_eq]
    rw [sum_comm]
    apply sum_le_sum
    intro x _
    rw [pinch_row]
    exact single_le_sum (f := fun a => ‖T (slit f a v) x‖ ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ (f x))
  exact le_of_sq_le_sq hs (norm_nonneg _)

theorem pinch_comm (T : Op n) : pinch f (pinch k T) = pinch k (pinch f T) := by
  apply LinearMap.ext
  intro v
  apply PiLp.ext
  intro x
  simp only [pinch_row]
  suffices mask (mask v f (f x)) k (k x) = mask (mask v k (k x)) f (f x) by rw [this]
  apply PiLp.ext
  intro y
  by_cases hf : f y = f x <;> by_cases hk : k y = k x <;> simp [mask_apply, hf, hk]

theorem pinch_refine (T : Op n) (h : ∀ x y, f x = f y → k x = k y) :
    pinch f (pinch k T) = pinch f T := by
  apply LinearMap.ext
  intro v
  apply PiLp.ext
  intro x
  simp only [pinch_row]
  suffices mask (mask v f (f x)) k (k x) = mask v f (f x) by rw [this]
  apply PiLp.ext
  intro y
  by_cases hf : f y = f x
  · simp [mask_apply, hf, h _ _ hf]
  · simp [mask_apply, hf]

theorem pinches_slit (T : Op n) (a : α) : Commute (pinch f T) (slit f a) := by
  change _ * _ = _ * _
  apply LinearMap.ext
  intro v
  apply PiLp.ext
  intro x
  rw [Module.End.mul_apply, Module.End.mul_apply, pinch_row, slit_ap, slit_ap, mask_apply,
    pinch_row]
  by_cases hf : f x = a
  · rw [ite_eq_left hf]
    suffices mask (mask v f a) f (f x) = mask v f (f x) by rw [this]
    simpa only [Module.End.mul_apply, slit_ap, hf] using
      congrArg (fun U : Op n => U v) (slit_sq f a)
  · rw [ite_eq_right hf]
    suffices mask (mask v f a) f (f x) = 0 by rw [this, map_zero]; rfl
    apply PiLp.ext
    intro y
    by_cases hy : f y = f x <;> simp [mask_apply, hy, hf]

theorem pinch_fixed {T : Op n} (h : ∀ a, Commute T (slit f a)) :
    pinch f T = T := by
  unfold pinch
  simp_rw [← (h _).eq, mul_assoc, slit_sq]
  rw [← mul_sum, slit_sum, mul_one]

theorem fixed_input (S : Model n m) (A : Block n) (i : Fin m) :
    pinch (fiber (A ⊔ S.block i)) (S.term i) = S.term i := by
  apply LinearMap.ext
  intro v
  apply PiLp.ext
  intro x
  rw [pinch_row]
  apply S.term_row
  intro p hp
  simp [mask_apply, fiber_invariant A hp x]

namespace Density

def readout (ρ : Density n) (f : Bits n → α) : Density n where
  op := pinch f ρ.op
  symm := pinch_symm f ρ.symm
  nonneg v := by
    rw [pinch_energy]
    exact sum_nonneg fun _ _ => ρ.nonneg _
  mass := by
    change rtr (pinch f ρ.op) = _
    simpa only [one_mul, pinch_one] using (pinch_dual f 1 ρ.op).symm.trans
      (by rw [pinch_one, one_mul]; exact ρ.mass)

theorem avg_readout (ρ : Density n) (T : Op n) :
    (ρ.readout f).avg T = ρ.avg (pinch f T) := (pinch_dual f T ρ.op).symm

end Density

end TruthMines.Results.StabilizerEnergy
