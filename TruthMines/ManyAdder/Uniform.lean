module

public import TruthMines.ManyAdder.Words

/-!
# Attainment by uniform input words
-/

@[expose] public section

noncomputable section

namespace TruthMines.ManyAdder

open Finset Function Real
open scoped Classical

open TruthMines.Core.InformationTheory

abbrev Laws (h n : ℕ) := Fin h → Law (Word n)

variable {h n : ℕ}

def weights (p : Laws h n) : Weights h n := fun i ↦ (p i).w

theorem weights_valid (p : Laws h n) : Valid (weights p) :=
  ⟨fun i ↦ (p i).nonneg, fun i ↦ (p i).total⟩

def fair (h n : ℕ) : Laws h n := fun _ ↦ Law.uniform _

private def countEquiv (k : Count h) :
    {b : Word h // count b = k} ≃ {s : Finset (Fin h) // s.card = k.val} where
  toFun b := ⟨univ.filter (fun i ↦ b.val i), congrArg Fin.val b.property⟩
  invFun s := ⟨fun i ↦ decide (i ∈ s.val), by
    apply Fin.ext
    have he : univ.filter (fun i ↦ decide (i ∈ s.val) = true) = s.val := by ext; simp
    simpa only [count, he] using s.property⟩
  left_inv b := by
    apply Subtype.ext
    funext i
    simp
  right_inv s := by
    apply Subtype.ext
    ext
    simp

theorem count_ways (k : Count h) (r : ℝ) :
    ∑ b : Word h, (if count b = k then r else 0) = ways k * r := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← Fintype.card_subtype,
    Fintype.card_congr (countEquiv k), Fintype.card_finset_len, Fintype.card_fin]
  rfl

theorem fair_cons (k : Count h) (s : Output h n) :
    mass (weights (fair h (n+1))) (Fin.cons k s) =
      bin (1/2) k * mass (weights (fair h n)) s := by
  have hw (i : Fin h) (b : Bool) (x : Word n) :
      weights (fair h (n+1)) i (Fin.cons b x) = 1/2 * weights (fair h n) i x := by
    simp [weights, fair, Law.uniform, Word, pow_succ]
  have hb : bin (1/2) k = ways k * (1/2)^h := by
    rw [bin, term, show (1:ℝ) - 1/2 = 1/2 by norm_num, ← pow_add,
      Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)]
  rw [mass_cons, hb, mul_assoc, ← count_ways]
  apply sum_congr rfl
  intro b _
  by_cases hk : count b = k
  · simp only [hk, true_and, ite_true, hw, prod_mul_distrib, prod_const,
      card_univ, Fintype.card_fin, mass, mul_sum, mul_ite, mul_zero]
  · simp [hk]

theorem fair_mass_pos (s : Output h n) : 0 < mass (weights (fair h n)) s := by
  induction n with
  | zero =>
    have ht := mass_total (weights_valid (fair h 0))
    rw [Fintype.sum_unique] at ht
    have he : mass (weights (fair h 0)) s = 1 :=
      (congrArg (mass (weights (fair h 0))) (Subsingleton.elim s _)).trans ht
    exact zero_lt_one.trans_eq he.symm
  | succ n ih =>
    rw [← Fin.cons_self_tail s, fair_cons]
    exact mul_pos (bin_pos _ (by norm_num) (by norm_num)) (ih _)

theorem fair_power_sum (h n : ℕ) (a : ℝ) :
    ∑ s, mass (weights (fair h n)) s ^ a = binPowers h a (1/2) ^ n := by
  induction n with
  | zero =>
    have ht := mass_total (weights_valid (fair h 0))
    rw [Fintype.sum_unique] at ht
    rw [Fintype.sum_unique, ht, one_rpow, pow_zero]
  | succ n ih =>
    rw [sum_cons, pow_succ']
    have hb (k : Count h) : 0 ≤ bin (1/2) k := bin_nonneg k (by norm_num) (by norm_num)
    simp only [fair_cons, mul_rpow (hb _) (fair_mass_pos _).le, ← mul_sum, ih, ← sum_mul]
    rfl

end TruthMines.ManyAdder
