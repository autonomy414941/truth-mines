import TruthMines.SquarefulTriples.Geometric

/-!
# Comparing each large block with its own auxiliary height

For labels with product in `[D,2D]` compare with height `(2D)^144`.
The fixed-label estimate is good there, and the radical estimate at
both heights controls the total mass.
-/

open Finset Real

noncomputable section

namespace SquarefulTriples

variable {C η T D : ℝ} {S : Finset Form}

lemma MassBound.block (h : MassBound C η) (hC : 0 < C) (hη : 0 < η)
    (hT : 1 ≤ T) (hD : 1 ≤ D) (htd : T ≤ 2*D)
    (hS : ∀ f ∈ S, D ≤ f.weight) :
    ∑ f ∈ S, mass (T^36) f ≤ C * (2*D)^η / √D := by
  have ht := zero_lt_one.trans_le hT
  have he := h (T^36) D (one_le_pow₀ hT) hD S hS
  have hp : (T^36)^(η/36) = T^η := by
    rw [← Real.rpow_natCast_mul ht.le,show (↑(36 : ℕ) : ℝ) * (η/36) = η by norm_num; ring]
  rw [hp] at he
  exact he.trans (by gcongr)

lemma sqrt_loss (hD : 1 ≤ D) (hη : 0 < η) :
    Form.cost / (2*D) ≤ Form.cost * (2*D)^η / √D := by
  have hc := Form.cost_pos
  have hd := zero_lt_one.trans_le hD
  have he := Real.one_le_rpow (by linarith : 1 ≤ 2*D) hη.le
  have hs : √D ≤ 2*D := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt hd.le]
    nlinarith
  have h₁ := le_mul_of_one_le_right hc.le he
  gcongr

lemma block_error (h : MassBound C η) (hC : 0 < C) (hη : 0 < η)
    (hT : 1 ≤ T) (hD : T ≤ D) (hS : ∀ f ∈ S, D ≤ f.weight ∧ (f.weight : ℝ) ≤ 2*D) :
    ∑ f ∈ S, |mass (T^36) f - f.coefficient| ≤ (2*C + Form.cost) * (2*D)^η / √D := by
  have hd := hT.trans hD
  have h₀ : 1 ≤ 2*D := by linarith
  have hl (f) (hf : f ∈ S) := (hS f hf).1
  have h₁ := h.block hC hη hT hd (by linarith) hl
  have h₂ := h.block hC hη h₀ hd le_rfl hl
  have h₃ := (small h₀ (fun f hf => (hS f hf).2)).trans (sqrt_loss hd hη)
  have he : ∑ f ∈ S, |mass (T^36) f - f.coefficient| ≤
      ∑ f ∈ S, (mass (T^36) f + mass ((2*D)^36) f +
        |mass ((2*D)^36) f - f.coefficient|) := by
    apply sum_le_sum
    intro f _
    have ha := mass_nonneg (T^36) f
    have hb := mass_nonneg ((2*D)^36) f
    have hc := f.coefficient_nonneg
    have h₄ := neg_le_abs (mass ((2*D)^36) f - f.coefficient)
    rw [abs_le]
    constructor <;> linarith
  rw [sum_add_distrib,sum_add_distrib] at he
  exact he.trans ((add_le_add (add_le_add h₁ h₂) h₃).trans_eq (by ring))

end SquarefulTriples
