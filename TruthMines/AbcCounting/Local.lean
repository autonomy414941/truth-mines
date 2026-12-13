import TruthMines.AbcCounting.Frames
import TruthMines.AbcCounting.Charges

/-!
# Comparing the endpoint and difference frames

At infinity, each satellite contributes the logarithmic precision of the
cluster. At a finite place where all complementary fractions are units,
the difference frame pays at least one local step if any difference is a
nonunit. At all remaining places a single individual radical already
pays a full step. This avoids charging for the entire determinant of
each pair of fractions.
-/

open Real NumberField TruthMines.Core.NumberTheory
open ABC.Effective Transcendence.Arith Transcendence.Arith.Gauge Finset

noncomputable section

namespace AbcCounting

variable {ι : Type}

/-- Ordinary frame with the smaller of the two absolute values in each pair. -/
def endpoints (x : Option ι → ℚ) (v : Place ℚ) : Choice ι :=
  some fun i => decide (v.abv (1 - x i) ≤ v.abv (x i))

def score [Fintype ι] (x : Option ι → ℚ) (v : Place ℚ) (b : Choice ι) : ℝ :=
  ∑ i : Option ι, -log (v.abv (values x (index b (some i))))

private lemma close_ratio {x y L : ℝ} (hx : 0 < x) (hy : 0 < y) (hL : 0 ≤ L)
    (h : |log x - log y| ≤ exp (-L) / 2) : |x - y| ≤ exp (-L) * y := by
  let t := x/y
  have ht : 0 < t := div_pos hx hy
  rw [← log_div hx.ne' hy.ne', abs_le] at h
  have h₁ := log_le_sub_one_of_pos ht
  have h₂ := one_sub_inv_le_log_of_pos ht
  have h₃ : exp (-L) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  change -_ ≤ log t ∧ log t ≤ _ at h
  have hb : (2:ℝ)⁻¹ ≤ t⁻¹ := by linarith
  have ht₂ : t ≤ 2 := (inv_le_inv₀ (by norm_num) ht).mp hb
  have he : |t - 1| ≤ exp (-L) := by
    rw [abs_le]
    constructor
    · linarith [exp_pos (-L)]
    have : (1 - t⁻¹) * t ≤ exp (-L) / 2 * t :=
      mul_le_mul_of_nonneg_right (h₂.trans h.2) ht.le
    rw [sub_mul, one_mul, inv_mul_cancel₀ ht.ne'] at this
    nlinarith only [this, mul_le_mul_of_nonneg_left ht₂ (exp_pos (-L)).le]
  have hw := mul_le_mul_of_nonneg_right he hy.le
  rwa [← abs_of_pos hy, ← abs_mul, sub_mul, one_mul, abs_of_pos hy, show t * y = x from
    div_mul_cancel₀ x hy.ne'] at hw

variable [Fintype ι]

lemma score_star (x : Option ι → ℚ) (v : Place ℚ) :
    score x v none = -log (v.abv (x none)) +
      ∑ i, -log (v.abv (x none - x (some i))) := by
  rw [score, Fintype.sum_option]
  rfl

lemma score_inf {x : Option ι → ℚ} (v : InfinitePlace ℚ)
    (hx : ∀ i, 0 < x i) (ho : ∀ i, x i ≤ 1 - x i)
    (hd : ∀ i, x none ≠ x (some i)) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ i, |log (x none : ℝ) - log (x (some i) : ℝ)| ≤ exp (-L) / 2) :
    score x (.inf v) (endpoints x (.inf v)) + Fintype.card ι * L ≤
      score x (.inf v) none := by
  have hp (i) : 0 < (x i : ℝ) := by exact_mod_cast hx i
  have hsc : score x (.inf v) (endpoints x (.inf v)) =
      ∑ i, -log (x i : ℝ) := by
    unfold score
    refine sum_congr rfl fun i _ => ?_
    have he : (Place.inf v).abv (x i) = (x i : ℝ) := by
      rw [at_infinity, abs_of_pos (hp i)]
    have hle : (Place.inf v).abv (x i) ≤ (Place.inf v).abv (1-x i) := by
      rw [he, at_infinity]
      exact le_trans (by exact_mod_cast ho i) (le_abs_self _)
    rw [endpoints, index]
    by_cases h' : (Place.inf v).abv (1-x i) ≤ (Place.inf v).abv (x i)
    · rw [decide_eq_true h', values, h'.antisymm hle, he]
    · rw [decide_eq_false h', values, he]
  rw [hsc, Fintype.sum_option, score_star, at_infinity, abs_of_pos (hp none), add_assoc]
  apply add_le_add_right
  rw [← nsmul_eq_mul, ← card_univ, ← sum_const, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hn : (x none : ℝ) ≠ x (some i) := by exact_mod_cast hd i
  have hm := log_le_log (abs_pos.mpr (sub_ne_zero.mpr hn))
    (close_ratio (hp none) (hp _) hL (h i))
  rw [log_mul (exp_pos _).ne' (hp _).ne', log_exp] at hm
  rw [at_infinity, Rat.cast_sub]
  linarith

private lemma unit_score {x : Option ι → ℚ} {v : FinPlace ℚ}
    (hu : ∀ i, v.abv (x i) = 1 ∧ v.abv (1 - x i) = 1) :
    score x v.place (endpoints x v.place) = 0 := by
  refine sum_eq_zero fun i _ => ?_
  change -log (v.abv _) = 0
  rw [endpoints, index]
  cases decide (v.place.abv (1 - x i) ≤ v.place.abv (x i)) <;> simp only [values, (hu i).1, (hu i).2, log_one, neg_zero]

private lemma satellite_step {x : Option ι → ℚ} {v : FinPlace ℚ}
    (hu : ∀ i, v.abv (x i) = 1 ∧ v.abv (1 - x i) = 1)
    (hd : ∀ i, x none ≠ x (some i))
    (h : ¬∀ j, v.abv (values x j) = 1) :
    log v.step ≤ score x v.place none := by
  have hle (i : ι) : v.abv (x none - x (some i)) ≤ 1 := by
    rw [sub_eq_add_neg]
    refine (v.isNonarchimedean _ _).trans ?_
    simp [(hu none).1, (hu (some i)).1]
  have he : ∃ i, v.abv (x none - x (some i)) < 1 := by
    by_contra! h'
    apply h
    rintro ((_ | ⟨i, _ | _⟩) | i)
    · exact map_one _
    · exact (hu i).1
    · exact (hu i).2
    · exact (hle i).antisymm (h' i)
  obtain ⟨i, hi⟩ := he
  rw [score_star, show v.place.abv = v.abv from rfl, (hu none).1, log_one, neg_zero, zero_add]
  exact (log_step_le v (sub_ne_zero.mpr (hd i)) hi).trans (single_le_sum
    (f := fun j => -log (v.abv (x none - x (some j))))
    (fun j _ => neg_nonneg.mpr (log_nonpos (v.abv.nonneg _) (hle j))) (mem_univ i))

/-- The extra labels (differences) introduce no unpaid finite-place term. -/
lemma score_fin {y : Option ι → RawTriple} (hy : ∀ i, Admissible (y i))
    (hd : ∀ i, frac (y none) ≠ frac (y (some i))) (v : FinPlace ℚ)
    (r : ℝ) (hr : r ≤ log v.step)
    (hzero : (∀ j, v.abv (values (frac ∘ y) j) = 1) → r = 0) :
    ∃ b, score (frac ∘ y) v.place (endpoints (frac ∘ y) v.place) + r ≤
      score (frac ∘ y) v.place b + ∑ i, bill (y i) v.place := by
  have nn (i : Option ι) := bill_nonneg (y i) v
  by_cases hu : ∀ i, v.abv (rad (y i) : ℚ) = 1
  · have hf := fun i => unit_fractions (hy i) v (hu i)
    by_cases hj : ∀ j, v.abv (values (frac ∘ y) j) = 1
    · exact ⟨_, add_le_add le_rfl ((hzero hj).le.trans (sum_nonneg fun i _ => nn i))⟩
    refine ⟨none, ?_⟩
    rw [unit_score (x := frac ∘ y) hf, zero_add]
    exact (hr.trans (satellite_step hf hd hj)).trans
      (le_add_of_nonneg_right (sum_nonneg fun i _ => nn i))
  push Not at hu
  obtain ⟨i,hi⟩ := hu
  refine ⟨_, add_le_add le_rfl (hr.trans (le_trans ?_ (single_le_sum
    (f := fun j => bill (y j) v.place) (fun j _ => nn j) (mem_univ i))))⟩
  rw [bill_fin]
  exact log_step_le v (Nat.cast_ne_zero.mpr (rad_pos _).ne') ((nat_le v _).lt_of_ne hi)

end AbcCounting
