module

public import TruthMines.Results.SquarefulTriples.Samples

/-!
# The leading term for the signed conic count

The main coefficient is a finite sum of primitive lattice densities
times the areas of the corresponding ellipses.
-/

open Finset Real

@[expose] public noncomputable section

namespace SquarefulTriples.Form.Seed

variable {f : Form} (s : Seed f) {X : ℝ}

def main (i : s.classes) := density s.period * (f.area * (s.size i / s.period)^2)

lemma main_pos (i : s.classes) : 0 < s.main i := by
  have h := s.size_pos i
  have h' := s.period_pos
  exact mul_pos (density_pos _) (mul_pos f.area_pos (by positivity))

def leading : ℝ := ∑ i : s.classes, s.main i

lemma leading_nonneg : 0 ≤ s.leading := sum_nonneg fun i _ => (s.main_pos i).le

lemma leading_pos (h : s.classes.Nonempty) : 0 < s.leading := by
  obtain ⟨i,hi⟩ := h
  exact sum_pos (fun j _ => s.main_pos j) ⟨⟨i,hi⟩,mem_univ _⟩

lemma size_pow (i : s.classes) : s.size i ^ (3/2 : ℝ) ≤ s.bound := by
  have hb : (1 : ℝ) ≤ s.bound := by exact_mod_cast s.bound_pos
  rcases le_total (s.size i) 1 with h|h
  · exact (Real.rpow_le_one (s.size_pos i).le h (by norm_num : (0 : ℝ) ≤ 3/2)).trans hb
  · apply le_trans _ (s.size_bound i)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h (by norm_num)

lemma sector_error (hX : 0 < X) (i : s.classes) :
    |(#(s.sector X i) : ℝ) - s.main i * X^2| ≤ sieveCost * s.bound * X^(3/2 : ℝ) := by
  have he := f.primitive_error i.val.2 (mul_pos (s.size_pos i) hX) (s.class_coprime i)
  rw [Real.mul_rpow (s.size_pos i).le hX.le] at he
  rw [sector,main,show density s.period * (f.area * (s.size i / s.period)^2) * X^2 =
    density s.period * (f.area * (s.size i * X / s.period)^2) by ring]
  refine he.trans ?_
  rw [← mul_assoc]
  have hc := sieveCost_nonneg
  gcongr
  exact s.size_pow i

lemma sample_error (hX : 0 < X) :
    |(#(s.samples X) : ℝ) - s.leading * X^2| ≤
      (2*(s.period : ℝ)^2) * (sieveCost * s.bound * X^(3/2 : ℝ)) := by
  rw [s.sample_card,Nat.cast_sum,leading,sum_mul,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => s.sector_error hX i)).trans ?_)
  rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
  have hc := sieveCost_nonneg
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast s.card_classes) (by positivity)

theorem signed_error (hX : 0 < X) :
    |(#(f.points X) : ℝ) - s.leading * X^2| ≤
      (2*(s.period : ℝ)^2) * (sieveCost * s.bound * X^(3/2 : ℝ)) + 2 := by
  have hl := (Nat.cast_le (α := ℝ)).mpr (s.sample_lower hX)
  have hu := (Nat.cast_le (α := ℝ)).mpr (s.sample_upper hX)
  push_cast at hu
  obtain ⟨h₁,h₂⟩ := abs_le.mp (s.sample_error hX)
  rw [abs_le]
  constructor <;> linarith

end SquarefulTriples.Form.Seed
