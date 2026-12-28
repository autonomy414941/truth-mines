module

public import TruthMines.Results.SquarefulTriples.MomentEstimate

/-!
# Counting pairs in the triangle
-/

open Filter Finset Real Topology

@[expose] public noncomputable section

namespace SquarefulTriples.Hyperbola

def pairs (P Q : ℕ → Prop) (t : ℝ) :=
  (pop P t ×ˢ pop Q t).filter fun z => (z.1:ℝ)+z.2 ≤ t

variable {P Q : ℕ → Prop} {x y : ℕ} {a b c d L R t : ℝ}

lemma mem_pairs {z : ℕ × ℕ} : z ∈ pairs P Q t ↔
    0 < z.1 ∧ 0 < z.2 ∧ P z.1 ∧ Q z.2 ∧ (z.1:ℝ)+z.2 ≤ t := by
  simp only [pairs,mem_filter,mem_product,mem_pop]
  have hx : 0 ≤ (z.1:ℝ) := Nat.cast_nonneg _
  have hy : 0 ≤ (z.2:ℝ) := Nat.cast_nonneg _
  constructor
  · exact fun ⟨⟨⟨⟨h,_⟩,k⟩,⟨⟨i,_⟩,j⟩⟩,l⟩ => ⟨h,i,k,j,l⟩
  · exact fun ⟨h,i,k,j,l⟩ => ⟨⟨⟨⟨h,by linarith⟩,k⟩,⟨⟨i,by linarith⟩,j⟩⟩,l⟩

lemma pair_count (P Q : ℕ → Prop) (t : ℝ) :
    (#(pairs P Q t):ℝ) = ∑ m ∈ pop P t, total Q (t-m) := by
  classical
  unfold pairs
  rw [← sum_boole,sum_product]
  refine sum_congr rfl fun m _ => ?_
  have hi : (pop Q t).filter (fun n : ℕ => (m:ℝ)+n ≤ t) = pop Q (t-m) := by
    ext n
    simp only [mem_filter,mem_pop]
    constructor
    · exact fun ⟨⟨⟨h,_⟩,hQ⟩,ha⟩ => ⟨⟨h,by linarith⟩,hQ⟩
    · rintro ⟨⟨h,ha⟩,hQ⟩
      exact ⟨⟨⟨h,by linarith [Nat.cast_nonneg (α := ℝ) m]⟩,hQ⟩,by linarith⟩
  simp only [sum_boole,hi,total]

lemma pair_moments (h : Expansion P a b L R) (k : Expansion Q c d L R) (ht : 0 < t) :
    |(#(pairs P Q t):ℝ) - c*moment P 2 t - d*moment P 3 t| ≤ L*R*t^((7:ℝ)/10) := by
  have hr := h.pos.le.trans h.cap
  rw [pair_count,moment,moment,mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  calc
    _ ≤ ∑ _m ∈ pop P t, R*t^((1:ℝ)/5) := by
      refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun m hm => ?_)
      have ht' := sub_nonneg.mpr (mem_pop.mp hm).1.2
      have hk := k.estimate (t-m) ht'
      push_cast
      rw [← one_div,← one_div (3:ℝ)]
      exact hk.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow ht'
        (sub_le_self _ (Nat.cast_nonneg _)) (by norm_num)) hr)
    _ = total P t * (R*t^((1:ℝ)/5)) := by rw [sum_const,nsmul_eq_mul,total]
    _ ≤ L*t^((1:ℝ)/2) * (R*t^((1:ℝ)/5)) :=
      mul_le_mul_of_nonneg_right (h.crude t ht.le) (by positivity)
    _ = _ := by
      rw [show (7:ℝ)/10 = 1/2+1/5 by norm_num,rpow_add ht]
      ring

end SquarefulTriples.Hyperbola
