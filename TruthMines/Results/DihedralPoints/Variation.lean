module

public import TruthMines.Results.DihedralPoints.Distribution

/-!
# Weighted total variation at the original height
-/

@[expose] public section

open Finset TruthMines.Core.NumberTheory.Campana Real

noncomputable section

namespace DihedralPoints

variable {k : ℕ} {σ B δ : ℝ}

def error (k : ℕ) (σ B : ℝ) (f : Form) :=
  (f.weight : ℝ)^σ * |(#(slice k B f) : ℝ) - coefficient k f * B^(1/(k : ℝ))|

lemma error_nonneg (k : ℕ) (σ B : ℝ) (f : Form) : 0 ≤ error k σ B f := by
  unfold error
  positivity

lemma scaled_height (hk : 0 < k) (hB : 1 ≤ B) :
    ((B^(heightPower k : ℝ)⁻¹)^radiusPower k)^2 = B^(1/(k : ℝ)) := by
  have hb := zero_lt_one.trans_le hB
  have hr := radiusPower_pos k
  rw [← pow_mul,← Real.rpow_mul_natCast hb.le]
  congr 1
  unfold heightPower
  push_cast
  field_simp

lemma change_height (hk : 0 < k) (hB : 1 ≤ B) (σ : ℝ) (f : Form) :
    error k σ B f = B^(1/(k : ℝ)) * ((f.weight : ℝ)^σ *
      |normalized k (B^(heightPower k : ℝ)⁻¹) f - coefficient k f|) := by
  have hb := zero_lt_one.trans_le hB
  have hp := heightPower_pos hk
  rw [error,normalized,Real.rpow_inv_natCast_pow hb.le hp.ne',scaled_height hk hB,
      div_sub' (by positivity),abs_div,mul_comm _ (coefficient k f),
      abs_of_pos (by positivity : 0 < B^(1/(k : ℝ)))]
  field_simp

theorem finite_error (hk : 2 ≤ k) (hσ : 0 ≤ σ) (hδ : 0 < δ)
    (he : σ + heightPower k * δ < gain k) :
    ∃ K : ℝ, 0 < K ∧ ∀ B : ℝ, 1 ≤ B → ∀ S : Finset Form,
      ∑ f ∈ S, error k σ B f ≤ K * B^(1/(k : ℝ)-δ) := by
  let η := gain k - σ - heightPower k * δ
  have hη : 0 < η := by unfold η; linarith
  have hn : 0 < k := by omega
  have hp := heightPower_pos hn
  have hd : 0 < (heightPower k : ℝ) * δ := by positivity
  obtain ⟨K,hK,h⟩ := distribution hk hσ hη (by unfold η; linarith)
  refine ⟨K,hK,?_⟩
  intro B hB S
  have hb := zero_lt_one.trans_le hB
  have ht := Real.one_le_rpow hB (by positivity : (0 : ℝ) ≤ (heightPower k : ℝ)⁻¹)
  simp_rw [change_height hn hB]
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (h _ ht S) (by positivity :
    0 ≤ B^(1/(k : ℝ)))).trans_eq ?_
  rw [← Real.rpow_mul hb.le,mul_left_comm,← Real.rpow_add hb]
  congr 2
  unfold η
  field_simp
  ring

theorem variation (hk : 2 ≤ k) (hσ : 0 ≤ σ) (hδ : 0 < δ)
    (he : σ + heightPower k * δ < gain k) :
    ∃ K : ℝ, 0 < K ∧ ∀ B : ℝ, 1 ≤ B →
      Summable (error k σ B) ∧ (∑' f : Form, error k σ B f) ≤ K * B^(1/(k : ℝ)-δ) := by
  obtain ⟨K,hK,h⟩ := finite_error hk hσ hδ he
  exact ⟨K,hK,fun B hB => ⟨summable_of_sum_le (error_nonneg k σ B) (h B hB),
    Real.tsum_le_of_sum_le (error_nonneg k σ B) (h B hB)⟩⟩

end DihedralPoints
