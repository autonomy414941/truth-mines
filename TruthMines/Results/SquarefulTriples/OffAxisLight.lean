module

public import TruthMines.Results.SquarefulTriples.OffAxisBlock

/-!
# Summing the blocks of light conics away from the axes
-/

open Filter Finset Real

@[expose] public noncomputable section

namespace SquarefulTriples

variable {σ η : ℝ}

lemma off_axis_light (hσ : 0 ≤ σ) (hη : 0 < η) (he : η ≤ 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ X D : ℝ, 1 ≤ X → 1 ≤ D → ∀ S : Finset Form,
      (∀ f ∈ S, f.Regular ∧ (f.weight : ℝ) ≤ D) →
      ∑ f ∈ S, error σ (X^4) f ≤ C * D^(1/4+σ+4*η) * X^(1+η) := by
  classical
  obtain ⟨K,hK,h⟩ := off_axis_block hσ hη he
  refine ⟨2*K,by positivity,?_⟩
  intro X D hX hD S hh
  have hx := zero_lt_one.trans_le hX
  have low (d : ℝ) (hd : 1 ≤ d) (hd' : d ≤ 16) (T : Finset Form)
      (ht : ∀ f ∈ T, f.Regular ∧ (f.weight : ℝ) ≤ d) :
      ∑ f ∈ T, error σ (X^4) f ≤ 2*K * d^(1/4+σ+4*η) * X^(1+η) := by
    have := zero_lt_one.trans_le hd
    refine (h X d hX hd T ?_).trans (by gcongr; linarith)
    intro f hf
    have hw : (1:ℝ) ≤ f.weight := by exact_mod_cast f.weight_pos
    exact ⟨(ht f hf).1,by linarith,(ht f hf).2⟩
  have h16 : 2 ≤ (16:ℝ)^(1/4+σ+4*η) := by
    calc
      _ = (16:ℝ)^((1:ℝ)/4) := by
        rw [show (16:ℝ) = 2^4 by norm_num,← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
        norm_num
      _ ≤ _ := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt D (by norm_num : (1:ℝ) < 16)
  induction n generalizing D S with
  | zero => exact low D hD (by norm_num at hn; linarith) S hh
  | succ n ih =>
    by_cases hd' : D ≤ 16
    · exact low D hD hd' S hh
    have hd := zero_lt_one.trans_le hD
    have hD' : 1 ≤ D/16 := by linarith
    have hn' : D/16 < 16^n := by rw [pow_succ] at hn; linarith
    let P (f : Form) := (f.weight : ℝ) ≤ D/16
    rw [← sum_filter_add_sum_filter_not S P,
      show 2*K * D^(1/4+σ+4*η) * X^(1+η) =
        K * D^(1/4+σ+4*η) * X^(1+η) + K * D^(1/4+σ+4*η) * X^(1+η) by ring]
    apply add_le_add
    · refine (ih (D/16) hD' (S.filter P)
        (fun f hf => ⟨(hh f (mem_filter.mp hf).1).1,(mem_filter.mp hf).2⟩) hn').trans ?_
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [div_rpow hd.le (by norm_num),← mul_div_assoc,div_le_iff₀ (by positivity)]
      exact (show 2*K * D^(1/4+σ+4*η) = K * D^(1/4+σ+4*η) * 2 by ring).trans_le
        (mul_le_mul_of_nonneg_left h16 (by positivity))
    · apply h X D hX hD
      intro f hf
      obtain ⟨hf,hu⟩ := mem_filter.mp hf
      exact ⟨(hh f hf).1,(lt_of_not_ge hu).le,(hh f hf).2⟩

end SquarefulTriples
