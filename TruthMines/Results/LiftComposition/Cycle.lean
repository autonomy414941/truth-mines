module

public import TruthMines.Results.LiftComposition.Pair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! Comparison on the eight-cycle of groups. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.LiftComposition

open Finset TruthMines.Core TruthMines.Core.InformationTheory
open scoped Classical InnerProductSpace

abbrev Sector := Bool × Bool × Bool

/-- In cyclic order the coordinates are the sheet, the side and
the half of that side. Only one of the four matchings is crossed. -/
def next : Equiv.Perm Sector where
  toFun v := if v.2.1 then (xor v.1 v.2.2, false, !v.2.2) else (v.1,true,v.2.2)
  invFun v := if v.2.1 then (v.1,false,v.2.2) else (xor v.1 (!v.2.2),true,!v.2.2)
  left_inv := by intro v; rcases v with ⟨_|_,_|_,_|_⟩ <;> rfl
  right_inv := by intro v; rcases v with ⟨_|_,_|_,_|_⟩ <;> rfl

private def two := next * next
private def three := two * next
private def four := two * two

private theorem backwards (σ : Equiv.Perm Sector) (g : Sector) : σ⁻¹ g = σ.symm g := rfl

private theorem orbit (g : Sector) (f : Sector → ℝ) :
    (∑ h, f h) =
    f ((next⁻¹ * next) g) + f (next g) + f (two g) + f (three g) +
    f (four g) + f (three⁻¹ g) + f (two⁻¹ g) + f (next⁻¹ g) := by
  rcases g with ⟨_|_,_|_,_|_⟩ <;>
    simp only [Fintype.sum_prod_type,Fintype.sum_bool,two,three,four,Equiv.Perm.mul_apply,
      mul_inv_rev,backwards,next,Equiv.coe_fn_mk,
      Equiv.coe_fn_symm_mk, Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.not_false,
      Bool.xor_true,Bool.xor_false] <;> abel

def travel (d : Sector → Sector → ℝ) (σ : Equiv.Perm Sector) : ℝ :=
  ∑ g, d g (σ g)

private theorem reverse_travel (d : Sector → Sector → ℝ) (h : ∀ a b, d a b = d b a)
    (σ : Equiv.Perm Sector) : travel d σ⁻¹ = travel d σ := by
  rw [travel, ← Equiv.sum_comp σ (fun g => d g (σ⁻¹ g)), travel]
  exact sum_congr rfl fun g _ => by rw [backwards,Equiv.symm_apply_apply,h]

private theorem route (d : Sector → Sector → ℝ)
    (h : ∀ a b c, d a c ≤ 6 * d a b + 3 * d b c) (σ τ : Equiv.Perm Sector) :
    travel d (σ * τ) ≤ 6 * travel d τ + 3 * travel d σ := by
  unfold travel
  conv_rhs => rhs; rhs; rw [← Equiv.sum_comp τ (fun g => d g (σ g))]
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => h i (τ i) (σ (τ i))

theorem cycle_bound (d : Sector → Sector → ℝ)
    (hs : ∀ a b, d a b = d b a) (h : ∀ a b c, d a c ≤ 6 * d a b + 3 * d b c) :
    ∑ g, ∑ k, d g k ≤ 176 * travel d next := by
  have he : ∑ g, ∑ k, d g k = travel d (next⁻¹ * next) + travel d next + travel d two +
      travel d three + travel d four + travel d three⁻¹ + travel d two⁻¹ + travel d next⁻¹ := by
    simp only [travel,← sum_add_distrib]
    exact sum_congr rfl fun g _ => orbit g (d g)
  rw [he,reverse_travel d hs three,reverse_travel d hs two,reverse_travel d hs next]
  have h₀ := route d h next⁻¹ next
  rw [reverse_travel d hs next] at h₀
  have h₂ : travel d two ≤ 6 * travel d next + 3 * travel d next := route d h _ _
  have h₃ : travel d three ≤ 6 * travel d next + 3 * travel d two := route d h _ _
  have h₄ : travel d four ≤ 6 * travel d two + 3 * travel d two := route d h _ _
  linarith

end TruthMines.Results.LiftComposition
