import TruthMines.IntegralTwists.Rays
import TruthMines.IntegralTwists.Mass

/-!
# The constant in the twist asymptotic

Each complete extraction factor y enlarges the admissible input
interval by y^(k/n). Its density is the inclusion-exclusion series
`mass`. The two rays have identical densities.
-/

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree
open scoped Classical Topology

noncomputable section

namespace IntegralTwists

def momentTerm (F : ℤ[X]) (k : ℕ) (r : ℝ) (y : ℕ) := (y : ℝ)^r * mass F k y

def amplitude (F : ℤ[X]) (k : ℕ) := (1 + back F k) * radius F

/-- Leading constant before restoring the signs in odd degree of the covering. -/
def coefficient (F : ℤ[X]) (k : ℕ) :=
  amplitude F k * ∑' y, momentTerm F k (exponent F k) y

def partialMain (F : ℤ[X]) (k : ℕ) (X T : ℝ) :=
  amplitude F k * X * ∑ y ∈ small T, momentTerm F k (exponent F k) y

variable {F : ℤ[X]} {k : ℕ} {r t : ℝ}

lemma amplitude_pos (hn : 0 < F.natDegree) (k : ℕ) : 0 < amplitude F k :=
  mul_pos (add_pos_of_pos_of_nonneg one_pos (back_bounds F k).1) (radius_pos hn)

lemma term_nonneg (hF : Simple F) (hk : 2 ≤ k) (t : ℝ) (y : ℕ) :
    0 ≤ momentTerm F k t y := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp [momentTerm,mass_zero F hk]
  exact mul_nonneg (by positivity) (mass_bounds hF hk hy).1

lemma moment_pos (hF : Simple F) (hk : 2 ≤ k) (ht : t < (k : ℝ)-1) :
    0 < ∑' y, momentTerm F k t y := by
  obtain ⟨y,hy,h⟩ := some_mass_pos hF hk
  exact (mass_moment hF hk ht).tsum_pos (term_nonneg hF hk t) y (mul_pos (by positivity) h)

lemma coefficient_pos (hF : Simple F) (hn : 0 < F.natDegree) (hk : 2 ≤ k)
    (hg : exponent F k < (k : ℝ)-1) : 0 < coefficient F k :=
  mul_pos (amplitude_pos hn k) (moment_pos hF hk hg)

private lemma moment_tail (hF : Simple F) (hk : 2 ≤ k)
    (hr : r ≤ t) (ht : t < (k : ℝ)-1) {T : ℝ} (hT : 1 ≤ T) :
    ∑' y, momentTerm F k r y ≤ (∑ y ∈ small T, momentTerm F k r y) +
      T^(r-t) * ∑' y, momentTerm F k t y := by
  have hp := zero_lt_one.trans_le hT
  have hs : Summable (momentTerm F k r) := mass_moment hF hk (hr.trans_lt ht)
  have hs' : Summable (momentTerm F k t) := mass_moment hF hk ht
  apply le_of_tendsto hs.hasSum
  apply Eventually.of_forall
  intro s
  rw [← sum_filter_add_sum_filter_not s (· ∈ small T)]
  apply add_le_add
  · exact sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2)
      (fun i _ _ => term_nonneg hF hk r i)
  apply le_trans _ (mul_le_mul_of_nonneg_left (hs'.sum_le_tsum
    (s.filter fun y => y ∉ small T) (fun i _ => term_nonneg hF hk t i)) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro y hy
  rcases Nat.eq_zero_or_pos y with rfl | h
  · simp [momentTerm,mass_zero F hk]
  have hu : T < (y : ℝ) := lt_of_not_ge (fun e => (mem_filter.mp hy).2
    ((mem_small hp.le).mpr ⟨h,e⟩))
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (rpow_le_rpow_of_nonpos hp hu.le (sub_nonpos.mpr hr)) (term_nonneg hF hk t y))
  rw [momentTerm,momentTerm,← mul_assoc,← rpow_add (hp.trans hu),sub_add_cancel]

theorem constant_error (hF : Simple F) (hn : 0 < F.natDegree) (hk : 2 ≤ k)
    (hr : exponent F k ≤ t) (ht : t < (k : ℝ)-1) :
    ∃ C : ℝ, 0 < C ∧ ∀ X T : ℝ, 1 ≤ X → 1 ≤ T →
      |coefficient F k * X - partialMain F k X T| ≤ C * X * T^(exponent F k-t) := by
  have ha := amplitude_pos hn k
  refine ⟨amplitude F k * ∑' y, momentTerm F k t y, mul_pos ha (moment_pos hF hk ht),?_⟩
  intro X T hX hT
  have hs : Summable (momentTerm F k (exponent F k)) := mass_moment hF hk (hr.trans_lt ht)
  have hu := hs.sum_le_tsum (small T) (fun i _ => term_nonneg hF hk _ i)
  rw [coefficient,partialMain,mul_right_comm _ _ X,← mul_sub,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ amplitude F k * X),abs_of_nonneg (sub_nonneg.mpr hu)]
  have he := moment_tail hF hk hr ht hT
  apply (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr he)
    (by positivity : 0 ≤ amplitude F k * X)).trans_eq
  ring

end IntegralTwists
