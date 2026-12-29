module

public import TruthMines.Results.PowerMoment.Signed

/-! # The coefficient-uniform six-variable diagonal bound -/

@[expose] public section

open Finset Filter Real
open scoped Classical
noncomputable section
namespace PowerMoment

/-- All six coefficients are arbitrary nonzero integers. The constant is
independent of them and of the right-hand side. Zero and negative inputs
and all of the linear spaces on the hypersurface are included. -/
theorem diagonal {ℓ : ℕ} (hℓ : 3 ≤ ℓ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, 0 < B → ∀ c : Fin 6 → ℤ, (∀ i, c i ≠ 0) →
      ∀ r : ℤ, ∀ s : Finset (Fin 6 → ℤ),
      (∀ x ∈ s, (∀ i, (x i).natAbs ≤ B) ∧ (∑ i, c i * (x i)^ℓ) = r) →
      (#s : ℝ) ≤ C * (B:ℝ)^(3+ε) := by
  obtain ⟨C,hC,h⟩ := sixth_moment hℓ hε
  have hp := Fintype.card_pos (α := Signs)
  refine ⟨Fintype.card Signs * C,by positivity,?_⟩
  intro B hB c hc r s hs
  have hm : Set.MapsTo signs (↑s) (↑(univ : Finset Signs)) := fun _ _ => mem_univ _
  rw [card_eq_sum_card_fiberwise hm,Nat.cast_sum]
  calc
    _ ≤ ∑ _e : Signs, C * (B:ℝ)^(3+ε) :=
      sum_le_sum fun e _ => (sign_count (by omega : 0 < ℓ) hB hc (r := r) (s := s) hs e).trans (h B hB)
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,mul_assoc]

end PowerMoment
