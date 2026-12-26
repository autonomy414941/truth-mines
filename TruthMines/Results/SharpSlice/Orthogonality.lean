module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Fintype.BigOperators

/-! The sum of the nontrivial additive characters can be used without
choosing complex roots of unity. -/

@[expose] public section

namespace TruthMines.Results.SharpSlice
open Finset
open scoped Classical
noncomputable section

variable {F V : Type} [Field F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype V]

def weight (z : F) : ℤ := (if z = 0 then (Fintype.card F : ℤ) else 0) - 1

@[simp] theorem weight_zero : weight (0 : F) = (Fintype.card F : ℤ) - 1 := by simp [weight]

theorem weight_pos (F : Type) [Field F] [Fintype F] : 0 < weight (0 : F) := by
  rw [weight_zero, sub_pos]
  exact_mod_cast Fintype.one_lt_card

theorem affine_sum (c b : F) (hb : b ≠ 0) : ∑ t : F, weight (c + t*b) = 0 := by
  let e := (Equiv.mulRight₀ b hb).trans (Equiv.addLeft c)
  change ∑ t, weight (e t) = 0
  rw [e.sum_comp]
  simp [weight,sum_sub_distrib]

theorem orthogonal (f : V →ₗ[F] F) {v : V} (hv : f v ≠ 0) :
    ∑ x, weight (f x) = 0 := by
  have hh : (Fintype.card F : ℤ) * (∑ x, weight (f x)) = 0 := by
    calc
      _ = ∑ t : F, ∑ x, weight (f (x + t • v)) := by
        simp_rw [show ∀ t : F, (∑ x, weight (f (x + t • v))) = ∑ x, weight (f x)
          from fun t => Equiv.sum_comp (Equiv.addRight (t • v)) (fun x => weight (f x))]
        simp
      _ = 0 := by
        rw [sum_comm]
        simp only [map_add, map_smul, smul_eq_mul, affine_sum _ _ hv,sum_const_zero]
  exact (mul_eq_zero.mp hh).resolve_left (by positivity)

theorem weight_sum_nonneg (f : V →ₗ[F] F) : 0 ≤ ∑ x, weight (f x) := by
  by_cases h : ∀ x, f x = 0
  · exact sum_nonneg fun x _ => by rw [h]; exact (weight_pos F).le
  push Not at h
  obtain ⟨v,hv⟩ := h
  exact (orthogonal f hv).ge

end
end TruthMines.Results.SharpSlice
