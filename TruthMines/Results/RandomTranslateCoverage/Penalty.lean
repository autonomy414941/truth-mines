module

public import TruthMines.Results.RandomTranslateCoverage.Counts
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The penalty forcing all shifts to have high private contribution

Here `a` is the buffer αk. The margin on the prefix is uniform over all
minimizers, so a candidate list can be constructed without seeing Q.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace TruthMines.Results.RandomTranslateCoverage

variable {N : ℕ} [NeZero N]
variable (W : ZMod N → ℝ) (P Q B : Finset (ZMod N))

/-- The factor due to already assigned blocks is independent of the current B. -/
noncomputable def penalty (W : ZMod N → ℝ) (P : Finset (ZMod N)) (a ρ : ℝ)
    (B : Finset (ZMod N)) : ℝ :=
  Real.exp ((P.card + a) * B.card / N) * (loss W P B + ρ)

lemma penalty_min (a ρ : ℝ) (T : ℕ) :
    ∃ B : Finset (ZMod N), B.card ≤ T ∧
      ∀ S : Finset (ZMod N), S.card ≤ T → penalty W P a ρ B ≤ penalty W P a ρ S := by
  let Ω := (univ : Finset (ZMod N)).powerset.filter fun S => S.card ≤ T
  have he (S : Finset (ZMod N)) : S ∈ Ω ↔ S.card ≤ T := by simp [Ω]
  obtain ⟨B, hB, h⟩ := Ω.exists_min_image (penalty W P a ρ)
    ⟨∅, (he _).mpr (by simp)⟩
  exact ⟨B, (he _).mp hB, fun S hS => h _ ((he S).mpr hS)⟩

lemma penalty_deletion (hW : ∀ x, W x ∈ Set.Icc (0 : ℝ) 1)
    {a ρ : ℝ} (hρ : 0 ≤ ρ) (b : ZMod N) (hb : b ∈ B)
    (hmin : penalty W P a ρ B ≤ penalty W P a ρ (B.erase b)) :
    (P.card + a) * (loss W P B + ρ) ≤ gain W P (B.erase b) b := by
  have hN := NeZero.pos N
  have he : (B.card : ℝ) = (B.erase b).card + (1 : ℝ) := by
    exact_mod_cast (card_erase_add_one hb).symm
  unfold penalty at hmin
  rw [he, mul_add (↑P.card + a), add_div, mul_one, Real.exp_add, mul_assoc,
    loss_erase W P B b hb, mul_le_mul_iff_right₀ (Real.exp_pos _)] at hmin
  have hn := add_nonneg (loss_nonneg W P B hW) hρ
  have hh := (mul_le_mul_of_nonneg_right
    (Real.add_one_le_exp ((P.card + a) / N)) hn).trans hmin
  rw [add_mul, one_mul, div_mul_eq_mul_div] at hh
  apply (div_le_div_iff_of_pos_right (show (0 : ℝ) < N by positivity)).mp
  linarith

omit [NeZero N] in
lemma gain_remove (hW : ∀ x, W x ∈ Set.Icc (0 : ℝ) 1)
    (hd : Disjoint P Q) (b : ZMod N) :
    gain W (P ∪ Q) B b ≤ gain W P B b + Q.card := by
  unfold gain
  rw [sum_union hd]
  refine add_le_add (sum_le_sum fun x _ => ?_) ?_
  · unfold residual
    simp only [union_add, mem_union]
    by_cases h : x + b ∈ P + B
    · simp [h]
    · simp only [h, false_or, ite_false]
      split
      · exact (hW _).1
      · exact le_rfl
  · simpa using sum_le_card_nsmul Q (fun x => residual W (P ∪ Q) B (x + b))
      (1 : ℝ) fun _ _ => (residual_bound W (P ∪ Q) B hW _).2

lemma loss_remove (hW : ∀ x, W x ∈ Set.Icc (0 : ℝ) 1) :
    loss W P B ≤ loss W (P ∪ Q) B + (Q.card : ℝ) * B.card / N := by
  unfold loss
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have he (x : ZMod N) : residual W P B x ≤ residual W (P ∪ Q) B x +
      if x ∈ Q + B then (1 : ℝ) else 0 := by
    by_cases hx : x ∈ Q + B
    · rw [ite_eq_left hx]
      linarith [(residual_bound W P B hW x).2, (residual_bound W (P ∪ Q) B hW x).1]
    · simp [residual, union_add, hx]
  have h := sum_le_sum (s := univ) (fun x _ => he x)
  rw [sum_add_distrib, sum_boole, filter_mem_eq_inter, univ_inter] at h
  exact h.trans (add_le_add le_rfl (by exact_mod_cast (card_add_le (s := Q) (t := B))))

/-- If the block is small compared with the penalty buffer, every minimizing
set of shifts has the required surplus on the shorter prefix. -/
theorem penalty_prefix_surplus (hW : ∀ x, W x ∈ Set.Icc (0 : ℝ) 1)
    (hd : Disjoint P Q) {T : ℕ} (hB : B.card ≤ T)
    {a ρ g : ℝ} (ha : 0 ≤ a) (hρ : 0 ≤ ρ)
    (hgap : g + Q.card + (P.card : ℝ) * (Q.card * (T : ℝ) / N) ≤ a * ρ)
    (hmin : ∀ S : Finset (ZMod N), S.card ≤ T →
      penalty W (P ∪ Q) a ρ B ≤ penalty W (P ∪ Q) a ρ S) :
    PrivateSurplus W P B g := by
  intro b hb
  have hl := penalty_deletion W (P ∪ Q) B hW hρ b hb
    (hmin _ ((card_le_card (erase_subset ..)).trans hB))
  have hu := gain_remove W P Q (B.erase b) hW hd b
  have hpc : (P.card : ℝ) ≤ (P ∪ Q).card :=
    Nat.cast_le.mpr (card_le_card subset_union_left)
  have hn := loss_nonneg W (P ∪ Q) B hW
  have hb' : (P.card : ℝ) * loss W (P ∪ Q) B + a * ρ ≤ gain W (P ∪ Q) (B.erase b) b := by
    apply le_trans _ hl
    nlinarith [mul_le_mul_of_nonneg_right hpc hn,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) (P ∪ Q).card) hρ, mul_nonneg ha hn]
  have hr : loss W P B ≤ loss W (P ∪ Q) B + (Q.card : ℝ) * T / N := by
    apply le_trans (loss_remove W P Q B hW)
    gcongr
  linarith [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) P.card)]

end TruthMines.Results.RandomTranslateCoverage
