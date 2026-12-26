module

public import TruthMines.Results.StabilizerBarrier.Statement
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Counting the rank at a cut in three identical spectral lists
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.StabilizerBarrier

open Finset
open scoped InnerProductSpace Classical ComplexConjugate

variable {Ω ι ν : Type} [Fintype Ω] [Fintype ι] [Fintype ν]

theorem rank_of_kernel {E J : Type} [AddCommGroup E] [Module ℂ E] [Fintype J]
    (A : E →ₗ[ℂ] (J → ℂ)) (h : ∀ x, A x = 0 → x = 0) :
    Module.finrank ℂ E ≤ Fintype.card J := by
  have hi : Function.Injective A := by
    intro x y e
    exact sub_eq_zero.mp (h _ (by rw [map_sub,e,sub_self]))
  simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hi

def weight (e : ι → ℝ) (z : Fin 3 × ι → ℂ) :=
  ∑ i, e i.2 * ‖z i‖ ^ 2

def mass (z : Fin 3 × ι → ℂ) := ∑ i, ‖z i‖ ^ 2

/-- Low coordinates separate points on P. High coordinates together with
the exterior separate points on the orthogonal complement. -/
theorem triple_cut (P : Submodule ℂ (Vec Ω)) (e : ι → ℝ)
    (A : Vec Ω →ₗ[ℂ] (Fin 3 × ι → ℂ)) (B : Vec Ω →ₗ[ℂ] (ν → ℂ))
    (hcard : Fintype.card Ω = 3 * Fintype.card ι + Fintype.card ν)
    (hl : ∀ x ∈ P, x ≠ 0 → weight e (A x) < 1/2 * mass (A x))
    (hh : ∀ x ∈ Pᗮ, B x = 0 → x ≠ 0 → 1/2 * mass (A x) < weight e (A x)) :
    3 ∣ Module.finrank ℂ P := by
  let Low := {i : ι // e i < 1/2}
  let High := {i : ι // ¬ e i < 1/2}
  let lo : P →ₗ[ℂ] (Fin 3 × Low → ℂ) := {
    toFun := fun x p => A x (p.1,p.2.val)
    map_add' := fun x y => by ext p; simp
    map_smul' := fun c x => by ext p; simp
  }
  have h₁ : Module.finrank ℂ P ≤ 3 * Fintype.card Low := by
    have h : ∀ x, lo x = 0 → x = 0 := by
      intro x hx
      apply Subtype.ext
      change (x : Vec Ω) = 0
      by_contra hn
      apply (hl x x.property hn).not_ge
      rw [mass,weight,mul_sum]
      refine sum_le_sum fun p _ => ?_
      by_cases hp : e p.2 < 1/2
      · have h₀ : A x p = 0 := congrFun hx (p.1,⟨p.2,hp⟩)
        simp [h₀]
      · exact mul_le_mul_of_nonneg_right (le_of_not_gt hp) (sq_nonneg _)
    simpa only [Fintype.card_prod,Fintype.card_fin] using rank_of_kernel lo h
  let hi : Pᗮ →ₗ[ℂ] ((Fin 3 × High) ⊕ ν → ℂ) := {
    toFun := fun x => Sum.elim (fun p => A x (p.1,p.2.val)) (B x)
    map_add' := fun x y => by ext p; cases p <;> simp
    map_smul' := fun c x => by ext p; cases p <;> simp
  }
  have h₂ : Module.finrank ℂ Pᗮ ≤ 3 * Fintype.card High + Fintype.card ν := by
    have h : ∀ x, hi x = 0 → x = 0 := by
      intro x hx
      have hb : B x = 0 := funext fun i => congrFun hx (.inr i)
      apply Subtype.ext
      change (x : Vec Ω) = 0
      by_contra hn
      apply (hh x x.property hb hn).not_ge
      rw [mass,weight,mul_sum]
      refine sum_le_sum fun p _ => ?_
      by_cases hp : e p.2 < 1/2
      · exact mul_le_mul_of_nonneg_right hp.le (sq_nonneg _)
      · have h₀ : A x p = 0 := congrFun hx (.inl (p.1,⟨p.2,hp⟩))
        simp [h₀]
    simpa only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] using rank_of_kernel hi h
  have hs : Fintype.card Low + Fintype.card High = Fintype.card ι := by
    simpa only [Fintype.card_sum] using Fintype.card_congr (Equiv.sumCompl fun i => e i < 1/2)
  have hr := P.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace,hcard] at hr
  exact ⟨Fintype.card Low,by omega⟩

end TruthMines.Results.StabilizerBarrier
