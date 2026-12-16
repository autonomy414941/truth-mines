module

public import TruthMines.RepeatChannel.Channel

/-!
# Arbitrary copy counts, with finite observation resolutions

An ordinary probability law on all nonnegative integers. Zero means
deletion. At resolution m, the observation reports every run length
capped at m+1, so it suffices to cap the individual positive counts too.
-/

@[expose] public section

namespace TruthMines.RepeatChannel

noncomputable section

open Finset Real LargeAlphabetDeletion

/-- The probability of exactly j copies, including the possibility of none. -/
structure Copies where
  prob : ℕ → ℝ
  nonneg : ∀ j, 0 ≤ prob j
  total : HasSum prob 1
  deletes : 0 < prob 0
  survives : prob 0 < 1

namespace Copies

variable (P : Copies)

/-- The positive support intersects its sumset. -/
def Confusable : Prop :=
  ∃ a b : ℕ, 0 < P.prob (a+1) ∧ 0 < P.prob (b+1) ∧ 0 < P.prob (a+b+2)

def extra (i : ℕ) := P.prob (i+1) / (1 - P.prob 0)

lemma extra_nn (i : ℕ) : 0 ≤ P.extra i :=
  div_nonneg (P.nonneg _) (sub_nonneg.mpr P.survives.le)

lemma remaining (m : ℕ) : ∑ i ∈ range m, P.extra i ≤ 1 := by
  have he := (P.total.summable.sum_le_tsum (range (m+1))
    (fun i _ => P.nonneg i)).trans P.total.tsum_eq.le
  rw [sum_range_succ'] at he
  unfold extra
  simp only [div_eq_mul_inv]
  rw [← sum_mul, ← div_eq_mul_inv, div_le_iff₀ (sub_pos.mpr P.survives), one_mul]
  linarith only [he]

/-- Draw of the excess above one, censored at m. -/
def draw (m : ℕ) : Experiment ℕ where
  E f := (∑ i ∈ range m, P.extra i * f i) + (1 - ∑ i ∈ range m, P.extra i)*f m
  const c := by rw [← sum_mul]; ring
  mono h := add_le_add (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (P.extra_nn i))
    (mul_le_mul_of_nonneg_left (h m) (sub_nonneg.mpr (P.remaining m)))
  add f g := by simp only [mul_add,sum_add_distrib]; ring
  mul c f := by
    simp_rw [mul_left_comm _ c]
    rw [← mul_sum, mul_add]
  finite := by
    refine ⟨insert m (range m), fun f g h => ?_⟩
    rw [h m (mem_insert_self _ _)]
    congr 1
    exact sum_congr rfl fun i hi => by rw [h i (mem_insert_of_mem hi)]

lemma draw_atom (m a : ℕ) : P.extra a ≤ (P.draw m).mass (min a m) := by
  have he : (P.draw m).mass (min a m) =
      (∑ i ∈ range m, P.extra i * (if min a m = i then 1 else 0)) +
      (1-∑ i ∈ range m, P.extra i)*(if min a m = m then (1:ℝ) else 0) := by
    unfold Experiment.mass
    have eq : (fun i : ℕ => @ite ℝ (min a m = i) (Classical.propDecidable _) 1 0) =
        (fun i : ℕ => if min a m = i then 1 else 0) := by
      funext i
      by_cases h : min a m = i <;> simp [h]
    rw [eq]
    rfl
  rw [he]
  by_cases h : a < m
  · simp [min_eq_left h.le,h,h.ne,mul_ite]
  have ha : a ∉ range m := by simp [h]
  have hh : ∑ i ∈ insert a (range m), P.extra i ≤ 1 := by
    apply le_trans _ (P.remaining (a+1))
    apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => P.extra_nn i)
    intro i hi
    simp only [mem_insert, mem_range] at *
    omega
  rw [sum_insert ha] at hh
  rw [min_eq_right (by omega : m ≤ a)]
  simp only [ite_true, mul_one, mul_ite, mul_zero, sum_ite_eq, mem_range, lt_self_iff_false,
    ite_false, zero_add]
  linarith

/-- Total positive length of a run of k+1 survivors, reported at resolution m. -/
def lengths (m : ℕ) : Durations
  | 0 => (P.draw m).bind fun j => .point (j+1)
  | k+1 => (P.draw m).bind fun j => (lengths m k).bind fun l =>
      .point (min (j+1+l) (m+1))

/-- Supremum over finite observation resolutions inside each block. -/
def capacity (q : ℕ) : ℝ := repeatCapacity q P.lengths P.deletes P.survives

end Copies

end

end TruthMines.RepeatChannel
