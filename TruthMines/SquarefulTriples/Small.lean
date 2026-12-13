import TruthMines.SquarefulTriples.Uniform
import TruthMines.SquarefulTriples.Tail

/-!
# Summing the local errors for small labels

Take the height to be `T^144`. Up to product `T` even a cubic bound on
the number of labels suffices for a normalized error of order `1/T`.
-/

open Finset Real

noncomputable section

namespace SquarefulTriples

variable {S : Finset Form} {T : ℝ}

lemma labels_bound (hT : 1 ≤ T) (hS : ∀ f ∈ S, (f.weight : ℝ) ≤ T) :
    (#S : ℝ) ≤ T^3 := by
  let t := Icc 1 ⌊T⌋₊
  have he : #S ≤ #(t ×ˢ t ×ˢ t) := by
    apply card_le_card_of_injOn (fun f => (f.a,f.b,f.c))
    · intro f hf
      have hw := Nat.le_floor (hS f hf)
      obtain ⟨ha,hb,hc⟩ := f.weight_dvd
      exact mem_product.mpr ⟨mem_Icc.mpr ⟨f.ha,(Nat.le_of_dvd f.weight_pos ha).trans hw⟩,
        mem_product.mpr ⟨mem_Icc.mpr ⟨f.hb,(Nat.le_of_dvd f.weight_pos hb).trans hw⟩,
          mem_Icc.mpr ⟨f.hc,(Nat.le_of_dvd f.weight_pos hc).trans hw⟩⟩⟩
    · intro f _ g _ he
      simp only [Prod.mk.injEq] at he
      exact Form.ext he.1 he.2.1 he.2.2
  simp only [card_product,t,Nat.card_Icc,Nat.add_sub_cancel] at he
  have he' : #S ≤ ⌊T⌋₊^3 := he.trans_eq (by ring)
  refine le_trans (Nat.cast_le.mpr he') ?_
  rw [Nat.cast_pow]
  gcongr; exact Nat.floor_le (zero_le_one.trans hT)

lemma single_small (hT : 1 ≤ T) (f : Form) (hf : (f.weight : ℝ) ≤ T) :
    |mass (T^36) f - f.coefficient| ≤ Form.cost / T^4 := by
  have ht := zero_lt_one.trans_le hT
  have h := f.uniform (X := T^36) (one_le_pow₀ hT)
  have he : (T^36) ^ (3/2 : ℝ) = T^54 := by
    rw [← Real.rpow_natCast_mul ht.le,show (↑(36 : ℕ) : ℝ) * (3/2) = ↑(54 : ℕ) by norm_num,
      Real.rpow_natCast]
  rw [he] at h
  have hc := Form.cost_pos
  unfold mass
  rw [div_sub' (by positivity),mul_comm _ f.coefficient,abs_div,abs_of_pos (by positivity : 0 < (T^36)^2)]
  calc
    _ ≤ (Form.cost * T^14 * T^54) / (T^36)^2 := by
      exact div_le_div_of_nonneg_right (h.trans (by gcongr)) (sq_nonneg _)
    _ = _ := by field_simp

lemma small (hT : 1 ≤ T) (hS : ∀ f ∈ S, (f.weight : ℝ) ≤ T) :
    ∑ f ∈ S, |mass (T^36) f - f.coefficient| ≤ Form.cost / T := by
  have ht := zero_lt_one.trans_le hT
  have hc := Form.cost_pos
  refine (sum_le_sum (fun f hf => single_small hT f (hS f hf))).trans ?_
  rw [sum_const,nsmul_eq_mul]
  calc
    _ ≤ T^3 * (Form.cost / T^4) := mul_le_mul_of_nonneg_right (labels_bound hT hS) (by positivity)
    _ = _ := by field_simp

end SquarefulTriples
