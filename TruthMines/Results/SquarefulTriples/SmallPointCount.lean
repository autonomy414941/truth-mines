module

public import TruthMines.Results.SquarefulTriples.OffAxis
public import TruthMines.Results.SquarefulTriples.WeightedCut

/-!
# Counting labels with small minima

Below radius D^(3/4) we bound the number of labels in a dyadic range of
weights by the number of distinct primitive ABC triples they give.
-/

open Filter Finset TruthMines.Core.NumberTheory ABC.Effective TruthMines.Core.NumberTheory.AbcCounting Real

@[expose] public noncomputable section

namespace SquarefulTriples

variable {η : ℝ}

def Form.Regular (f : Form) := f.OffAxis ∧ f.Reduced ∧ f.Coprime

theorem small_point_count (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ D R : ℝ, 1 ≤ D → 1 ≤ R → R ≤ D^((3:ℝ)/4) →
      ∀ S : Finset Form, (∀ f ∈ S, f.Regular ∧ D/16 ≤ (f.weight : ℝ) ∧ ¬ f.Minimum R) →
        (#S : ℝ) ≤ C * D^(3*η) / √D * R^2 := by
  classical
  obtain ⟨C,hC,h⟩ := ratio_count hη
  refine ⟨4*C,by positivity,?_⟩
  intro D R hD hR hr S hh
  have hd := zero_lt_one.trans_le hD
  have hm := zero_lt_one.trans_le hR
  have ht : ∀ f ∈ S, ∃ t : RawTriple, key t = f ∧ Admissible t ∧ (t.2.2 : ℝ) ≤ R^4 ∧
      (rad t : ℝ) ≤ R^2 / √(D/16) * t.2.2 := by
    intro f hf
    obtain ⟨⟨ho,ha,hc⟩,hw,hn⟩ := hh f hf
    exact ho.reduction ha hc hn (by positivity) hw
  choose! u hu using ht
  have hi : Set.InjOn u S := by
    intro f hf g hg he
    exact (hu f hf).1.symm.trans ((congrArg key he).trans (hu g hg).1)
  have he : (#(S.image u) : ℝ) ≤ C * (R^4)^η * (R^2 / √(D/16)) := by
    refine h _ _ (one_le_pow₀ hR) (by positivity) _ ?_
    intro t ht
    obtain ⟨f,hf,rfl⟩ := mem_image.mp ht
    exact (hu f hf).2
  rw [card_image_of_injOn hi,sqrt_div hd.le,show √(16:ℝ) = 4 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num] at he
  have hp : (R^4)^η ≤ D^(3*η) := by
    have hu : R^4 ≤ D^(3:ℝ) := by
      apply (pow_le_pow_left₀ hm.le hr 4).trans_eq
      rw [← rpow_mul_natCast hd.le]
      norm_num
    rw [rpow_mul hd.le]
    exact rpow_le_rpow (by positivity) hu hη.le
  refine he.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp hC.le) (by positivity)).trans_eq ?_)
  ring

end SquarefulTriples
