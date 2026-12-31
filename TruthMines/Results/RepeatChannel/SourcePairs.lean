module

public import TruthMines.Results.RepeatChannel.Source

/-!
# Rare collisions in the input and adjacent repeats after deletion
-/

@[expose] public section

namespace TruthMines.Results.RepeatChannel

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real LargeAlphabetDeletion

variable {q K : ℕ} {d : ℝ}

def crosses (K : ℕ) : Word q → ℝ
  | [] => 0
  | a::x => clash (2*K) a x + crosses K x

lemma chance_max (hk : K < q) (a : Fin q) (x : Word q) :
    chance K a x ≤ ((q:ℝ)-K)⁻¹ :=
  (chance_bound hk _ _).trans (by
    simp only [← one_div]
    exact one_div_le_one_div_of_le
      (sub_pos.mpr (show (K:ℝ) < q by exact_mod_cast hk)) (degree_ge _ _))

lemma average_crosses (hk : K < q) (n : ℕ) :
    (draw hk n).E (crosses K) ≤ n * (((q:ℝ)-K)⁻¹ * (2*K)) := by
  apply draw_additive hk n _ (clash (2*K)) _ rfl (fun _ _ => rfl)
  intro x
  have he := sum_le_sum (s := univ) (fun a : Fin q => fun _ =>
    mul_le_mul_of_nonneg_right (chance_max hk a x) (clash_nn (2*K) a x))
  rw [← mul_sum, clash_sum] at he
  have hc : ((window (2*K) x).card:ℝ) ≤ 2*K := by exact_mod_cast window_card (2*K) x
  have h := sub_pos.mpr (by exact_mod_cast hk : (K:ℝ) < q)
  exact he.trans (mul_le_mul_of_nonneg_left hc (by positivity))

lemma near_drop {a : Fin q} {x : Word q} (h : a ∉ window K x) :
    near d (some a) x = d^K * near d (some a) (x.drop K) := by
  induction K generalizing x with
  | zero => simp
  | succ K ih =>
    cases x with
    | nil => simp [near]
    | cons b x =>
      simp only [window_cons, mem_insert, not_or] at h
      rw [near, ite_eq_right (mt Option.some.inj h.1), zero_add, ih h.2, pow_succ',
        mul_assoc]
      rfl

lemma average_pairs (hk : K < q) (hd : 0 < d) (hd' : d < 1) (n : ℕ) :
    (draw hk n).E (pairs d) ≤ n * (((q:ℝ)-K)⁻¹ * d^K * (1-d)⁻¹) := by
  apply draw_additive hk n _ (fun a => near d (some a)) _ rfl (fun _ _ => rfl)
  intro x
  have h := sub_pos.mpr (by exact_mod_cast hk : (K:ℝ) < q)
  have he (a : Fin q) : chance K a x * near d (some a) x ≤
      ((q:ℝ)-K)⁻¹*d^K * near d (some a) (x.drop K) := by
    by_cases ha : a ∈ window K x
    · simp only [chance, mem_free, ha, not_true, ite_false, zero_mul]
      exact mul_nonneg (by positivity) (near_nonneg hd.le _ _)
    rw [near_drop ha, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (chance_max hk a x) (by positivity)) (near_nonneg hd.le _ _)
  apply (sum_le_sum (s := univ) (fun a _ => he a)).trans
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (near_sum hd.le hd' _) (by positivity)

end

end TruthMines.Results.RepeatChannel
