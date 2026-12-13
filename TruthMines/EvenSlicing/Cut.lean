module

public import TruthMines.EvenSlicing.Drift

/-!
# A Lipschitz cut at the natural length of a potential gap
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.EvenSlicing

variable {d m : ℕ}

namespace Envelope

variable (E : Envelope d m)

def cut (t : ℝ) : Test d :=
  ⟨fun x => min 1 (max 0 (E.gap x / t^(m+1) - 1)), by
    have := E.gap_cont
    fun_prop⟩

lemma cut_eval (t : ℝ) (x : Space d) :
    E.cut t x = min 1 (max 0 (E.gap x / t^(m+1) - 1)) := rfl

lemma cut_bounds (t : ℝ) (x : Space d) : E.cut t x ∈ Icc (0:ℝ) 1 :=
  ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩

lemma cut_zero {t : ℝ} (ht : 0 < t) {x : Space d} (h : E.gap x ≤ t^(m+1)) :
    E.cut t x = 0 := by
  rw [cut_eval, max_eq_left (sub_nonpos.mpr ((div_le_iff₀ (by positivity)).mpr
    (by simpa using h))), min_eq_right (by norm_num)]

lemma cut_one {t : ℝ} (ht : 0 < t) {x : Space d} (h : (2*t)^(m+1) ≤ E.gap x) :
    E.cut t x = 1 := by
  have he : 2 ≤ E.gap x / t^(m+1) :=
    (le_div_iff₀ (by positivity)).mpr ((twice_pow _ ht.le m).trans h)
  rw [cut_eval, min_eq_left (le_max_of_le_right (by linarith))]

lemma cut_vanishes {t : ℝ} (ht : 0 < t) : vanishes (E.cut t) 3 := by
  intro x hx
  exact E.cut_zero ht (by rw [(E.zero_out hx.le).1]; positivity)

private lemma clipped_change (s u : ℝ) :
    |min 1 (max 0 s) - min 1 (max 0 u)| ≤ |s-u| := by
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
  · simp
  · exact (abs_max_sub_max_le_max _ _ _ _).trans (by simp)

private lemma cut_small {t : ℝ} (ht : 0 < t) {x y : Space d} (h : dist x y ≤ t)
    (hx : E.gap x ≤ (2*t)^(m+1)) :
    |E.cut t x - E.cut t y| * t ≤ 272^(m+1) * dist x y := by
  rw [cut_eval, cut_eval]
  refine (mul_le_mul_of_nonneg_right (clipped_change _ _) ht.le).trans ?_
  rw [sub_sub_sub_cancel_right, ← sub_div, abs_div, abs_of_pos (by positivity : 0 < t^(m+1)),
    pow_succ, ← div_div, div_mul_cancel₀ _ ht.ne', div_le_iff₀ (by positivity)]
  exact (E.drift ht.le hx h).1.trans_eq (by ring)

theorem cut_lip {t : ℝ} (ht : 0 < t) (x y : Space d) :
    |E.cut t x - E.cut t y| * t ≤ 272^(m+1) * dist x y := by
  by_cases h : dist x y ≤ t
  · rcases le_total (E.gap x) ((2*t)^(m+1)) with hx|hx
    · exact E.cut_small ht h hx
    rcases le_total (E.gap y) ((2*t)^(m+1)) with hy|hy
    · rw [abs_sub_comm, dist_comm]
      exact E.cut_small ht (by rwa [dist_comm]) hy
    rw [E.cut_one ht hx, E.cut_one ht hy, sub_self, abs_zero, zero_mul]
    positivity
  have a := E.cut_bounds t x
  have b := E.cut_bounds t y
  have he : |E.cut t x - E.cut t y| ≤ 1 :=
    abs_le.mpr ⟨by linarith [a.1,b.2], by linarith [a.2,b.1]⟩
  exact mul_le_mul (he.trans (one_le_pow₀ (by norm_num))) (le_of_not_ge h) ht.le (by positivity)

lemma sandwich {r : ℝ} (b : Disk d) {x : Space d}
    (hx : dist x b.val ≤ r) :
    E.u b - (4*r)^(m+1) + E.gap x / 2 ≤ E.mid x ∧
    E.mid x ≤ E.v b + (4*r)^(m+1) - E.gap x / 2 := by
  have hf : fee m x (some b) ≤ (4*r)^(m+1) :=
    pow_le_pow_left₀ (mul_nonneg (by norm_num) dist_nonneg)
      (mul_le_mul_of_nonneg_left hx (by norm_num)) _
  have a := E.le_L x (some b)
  have c := E.U_le x (some b)
  simp only [upper,lower,left,right] at a c
  change _ ≤ E.midpoint x ∧ E.midpoint x ≤ _
  unfold midpoint gap
  constructor <;> linarith

end Envelope

end TruthMines.EvenSlicing
