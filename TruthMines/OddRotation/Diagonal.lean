module

public import TruthMines.OddRotation.Trace

/-!
# Trace forms with one indefinite and one definite real place
-/

@[expose] public section

namespace TruthMines.OddRotation

noncomputable section

open Module

variable {E : Type*} [Field E] [CharZero E]

def diagonal (a x y : Quad E) : E :=
  a 0 * x 0 * y 0 + a 1 * x 1 * y 1 + a 2 * x 2 * y 2 + a 3 * x 3 * y 3

def signature (σ τ : E →ₐ[ℚ] ℝ) (a : Quad E) : Prop :=
  0 < σ (a 0) ∧ 0 < σ (a 1) ∧ 0 < σ (a 2) ∧ σ (a 3) < 0 ∧ ∀ i, τ (a i) < 0

variable {σ τ : E →ₐ[ℚ] ℝ} {a : Quad E}

theorem coeff_ne (h : signature σ τ a) (i : Fin 4) : a i ≠ 0 := by
  intro he
  have hh := h.2.2.2.2 i
  rw [he, map_zero] at hh
  exact lt_irrefl _ hh

theorem coord_product (σ : E →ₐ[ℚ] ℝ) (a x y : Quad E) (i : Fin 4) :
    atPlace σ a x i * atPlace σ a y i = |σ (a i)| * σ (x i) * σ (y i) := by
  change (Real.sqrt |σ (a i)| * σ (x i)) * (Real.sqrt |σ (a i)| * σ (y i)) = _
  rw [mul_mul_mul_comm, Real.mul_self_sqrt (abs_nonneg _), mul_assoc]

theorem indefinite (hs : signature σ τ a) (x y : Quad E) :
    lorentz (atPlace σ a x) (atPlace σ a y) = σ (diagonal a x y) := by
  obtain ⟨h₀, h₁, h₂, h₃, _⟩ := hs
  simp only [lorentz_apply, coord_product, abs_of_pos h₀, abs_of_pos h₁, abs_of_pos h₂,
    abs_of_neg h₃, diagonal, map_add, map_mul]
  ring

theorem definite (hs : signature σ τ a) (x y : Quad E) :
    negative (atPlace τ a x) (atPlace τ a y) = τ (diagonal a x y) := by
  have hm (i : Fin 4) : |τ (a i)| = -τ (a i) := abs_of_neg (hs.2.2.2.2 i)
  simp only [negative_apply, coord_product, hm, diagonal, map_add, map_mul]
  ring

theorem real_trace [FiniteDimensional ℚ E] (hd : finrank ℚ E = 2)
    (hne : σ ≠ τ) (hs : signature σ τ a) (b : E) (x y : Quad E) :
    realForm (σ b) (τ b) (realPoint σ τ a x) (realPoint σ τ a y) =
      algebraMap ℚ ℝ (Algebra.trace ℚ E (b * diagonal a x y)) := by
  rw [trace_real hd hne, map_mul, map_mul]
  change σ b * lorentz (atPlace σ a x) (atPlace σ a y) +
    τ b * negative (atPlace τ a x) (atPlace τ a y) = _
  rw [indefinite hs, definite hs]

end

end TruthMines.OddRotation
