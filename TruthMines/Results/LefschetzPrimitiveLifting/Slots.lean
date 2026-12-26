module

public import TruthMines.Results.LefschetzPrimitiveLifting.Statement
public import TruthMines.Results.LefschetzPrimitiveLifting.Orbits
public import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Tactic.NoncommRing

/-!
# The tensor action in coordinates

One distinguished factor carries the initial obstruction. The permutations
of the auxiliary factors commute with the sum of the actions there.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.LefschetzPrimitiveLifting

noncomputable section
open LinearMap Module Equiv
open scoped TensorProduct Matrix

attribute [local instance 100] LieRing.ofAssociativeRing
variable {K ι : Type*} [Field K] {m : ℕ}

theorem slot_apply (i : Fin m) (a : End K (ι → K)) (v : (Fin m → ι) → K) (x : Fin m → ι) :
    slot i a v x = a (fun t => v (Function.update x i t)) (x i) := rfl

theorem slot_mul (i : Fin m) (a b : End K (ι → K)) :
    slot i (a * b) = slot i a * slot i b := by
  ext v x
  simp only [slot_apply, Module.End.mul_apply, Function.update_self, Function.update_idem]

theorem slot_sub (i : Fin m) (a b : End K (ι → K)) :
    slot i (a - b) = slot i a - slot i b := by
  ext v x
  rfl

theorem slot_smul (i : Fin m) (c : K) (a : End K (ι → K)) :
    slot i (c • a) = c • slot i a := by
  ext v x
  rfl

theorem apply_row [Fintype ι] [DecidableEq ι] (a : End K (ι → K)) (y : ι → K) (i : ι) :
    a y i = ∑ j, LinearMap.toMatrix' a i j * y j := by
  have h : a y = (LinearMap.toMatrix' a) *ᵥ y := by
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  exact congrFun h i

theorem slot_commute [Fintype ι] (i j : Fin m) (hij : i ≠ j) (a b : End K (ι → K)) :
    ⁅slot i a, slot j b⁆ = 0 := by
  classical
  rw [Ring.lie_def, sub_eq_zero]
  apply LinearMap.ext
  intro v
  funext x
  simp only [Module.End.mul_apply, slot_apply, Function.update_of_ne hij,
    Function.update_of_ne hij.symm]
  rw [apply_row a, apply_row b]
  simp_rw [apply_row b, apply_row a, Finset.mul_sum, Function.update_comm hij, ← mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun t _ => by rw [mul_comm (LinearMap.toMatrix' a _ _)]

theorem slots_bracket [Fintype ι] (m : ℕ) (a b : End K (ι → K)) :
    ⁅slots m a, slots m b⁆ = slots m ⁅a, b⁆ := by
  unfold slots
  rw [sum_lie]
  apply Finset.sum_congr rfl
  intro i _
  rw [lie_sum, Finset.sum_eq_single i]
  · rw [Ring.lie_def, Ring.lie_def, slot_sub, slot_mul, slot_mul]
  · exact fun j _ hji => slot_commute i j hji.symm a b
  · simp

theorem slots_smul (m : ℕ) (c : K) (a : End K (ι → K)) :
    slots m (c • a) = c • slots m a := by
  simp only [slots, slot_smul, Finset.smul_sum]

theorem place_mul (σ τ : Perm (Fin m)) :
    place K ι σ * place K ι τ = place K ι (σ * τ) := rfl

theorem slot_place (i : Fin m) (σ : Perm (Fin m)) (a : End K (ι → K)) :
    slot (σ i) a * place K ι σ = place K ι σ * slot i a := by
  ext v x
  change a (fun t => v (Function.update x (σ i) t ∘ σ)) (x (σ i)) =
    a (fun t => v (Function.update (x ∘ σ) i t)) (x (σ i))
  simp_rw [Function.update_comp_eq_of_injective x σ.injective]

theorem slots_place (σ : Perm (Fin m)) (a : End K (ι → K)) :
    slots m a * place K ι σ = place K ι σ * slots m a := by
  unfold slots
  rw [Finset.sum_mul, Finset.mul_sum, ← Equiv.sum_comp σ (fun i => slot i a * place K ι σ)]
  exact Finset.sum_congr rfl fun i _ => slot_place i σ a

theorem place_trace [Fintype ι] (σ : Perm (Fin m)) :
    trace K _ (place K ι σ) = (wordCount ι σ : K) := by
  classical
  let p := place K ι σ
  calc
    _ = (LinearMap.toMatrix' p).trace := by
      rw [← Matrix.trace_toLin'_eq, Matrix.toLin'_toMatrix']
    _ = ∑ x : Fin m → ι, if x ∘ σ = x then (1 : K) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      change LinearMap.toMatrix' p x x = _
      rw [LinearMap.toMatrix'_apply]
      exact Pi.single_apply x 1 (x ∘ σ)
    _ = _ := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
        wordCount, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem tensor_sub_l {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] (a b : End K V) (c : End K W) :
    TensorProduct.map (a - b) c = TensorProduct.map a c - TensorProduct.map b c := by
  ext; simp [TensorProduct.sub_tmul]

theorem tensor_sub_r {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] (a : End K V) (b c : End K W) :
    TensorProduct.map a (b - c) = TensorProduct.map a b - TensorProduct.map a c := by
  ext; simp [TensorProduct.tmul_sub]

theorem total_bracket [Fintype ι] (m : ℕ) (a b : End K (ι → K)) :
    ⁅total m a, total m b⁆ = total m ⁅a, b⁆ := by
  change total m a * total m b - total m b * total m a = _
  unfold total
  rw [← slots_bracket m a b, Ring.lie_def, Ring.lie_def]
  simp only [add_mul, mul_add, ← TensorProduct.map_mul, one_mul, mul_one,
    tensor_sub_l, tensor_sub_r]
  abel

theorem total_smul (m : ℕ) (c : K) (a : End K (ι → K)) :
    total m (c • a) = c • total m a := by
  rw [total, total, slots_smul, TensorProduct.map_smul_left,
    TensorProduct.map_smul_right, smul_add]

theorem total_place (a b : End K (ι → K)) (σ : Perm (Fin m)) :
    ⁅total m a, TensorProduct.map b (place K ι σ)⁆ =
      TensorProduct.map ⁅a, b⁆ (place K ι σ) := by
  change total m a * TensorProduct.map b (place K ι σ) -
    TensorProduct.map b (place K ι σ) * total m a = _
  rw [Ring.lie_def, total]
  simp only [add_mul, mul_add, ← TensorProduct.map_mul, one_mul, mul_one,
    slots_place, tensor_sub_l]
  abel

end
end TruthMines.Results.LefschetzPrimitiveLifting
