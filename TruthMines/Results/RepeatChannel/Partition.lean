module

public import TruthMines.Results.RepeatChannel.Window

/-!
# A normalized test for missing repeats at short distances
-/

@[expose] public section

namespace TruthMines.Results.RepeatChannel

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real LargeAlphabetDeletion

variable {q J : ℕ} {r t B : ℝ}

def saving (B : ℝ) := 1 - exp (-B)

lemma saving_bounds (hB : 0 ≤ B) : 0 ≤ saving B ∧ saving B ≤ 1 :=
  ⟨sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith)), sub_le_self _ (exp_pos _).le⟩

def spread (t : ℝ) := exp ((1-t)⁻¹) * (1-t)⁻¹

def fee (q J : ℕ) (B t : ℝ) :=
  log q - saving B * J / q + spread t / q

def tax (J : ℕ) (B r : ℝ) := (B+1)*(r^J)⁻¹

def pattern (J : ℕ) (B r t : ℝ) (y : Word q) :=
  -(y.length:ℝ)*fee q J B t + pairs t y - tax J B r * pairs r y +
    saving B/q * (debt J y - debt J ([] : Word q))

lemma clash_sum (J : ℕ) (y : Word q) : ∑ a : Fin q, clash J a y = (window J y).card := by
  simp [clash]

lemma pattern_local (ht : 0 ≤ t) (ht' : t < 1) (hB : 0 ≤ B) (J : ℕ) (y : Word q) :
    ∑ a : Fin q, exp (near t (some a) y - B*clash J a y) ≤
      q - saving B * (window J y).card + spread t := by
  have he (a : Fin q) : exp (near t (some a) y - B*clash J a y) ≤
      1 - saving B * clash J a y + exp ((1-t)⁻¹) * near t (some a) y := by
    let x := near t (some a) y
    have hx : 0 ≤ x := near_nonneg ht _ _
    have hl := mul_le_mul_of_nonneg_right (exp_le_exp.mpr (near_le ht ht' (some a) y)) hx
    have hm := mul_le_mul_of_nonneg_left (add_one_le_exp (-x)) (exp_pos x).le
    rw [← exp_add, add_neg_cancel, exp_zero] at hm
    have hu : exp x - 1 ≤ exp ((1-t)⁻¹) * x := by linarith only [hm,hl]
    change exp (x - B * clash J a y) ≤ _ + exp _ * x
    unfold clash
    split
    · have h₁ := exp_le_one_iff.mpr (by linarith : -B ≤ 0)
      have h₂ := one_le_exp_iff.mpr hx
      rw [mul_one, mul_one, sub_eq_add_neg, exp_add, saving]
      nlinarith only [hu, mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
    simp only [mul_zero, sub_zero]
    linarith
  apply (sum_le_sum (s := univ) (fun a _ => he a)).trans
  rw [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← mul_sum, ← mul_sum, clash_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (near_sum ht ht' y) (exp_pos _).le)

lemma pattern_inc (hq : 2 ≤ q) (hJ : J ≤ q) (hr : 0 < r) (hr' : r < 1)
    (hB : 0 ≤ B) (a : Fin q) (y : Word q) :
    pattern J B r t (a::y) ≤ pattern J B r t y - log q +
      (saving B * (window J y).card - spread t)/q + (near t (some a) y - B*clash J a y) := by
  have hqr : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  obtain ⟨hs,hs'⟩ := saving_bounds hB
  have hu := mul_le_mul_of_nonneg_left (debt_step J a y) (div_nonneg hs hqr.le)
  unfold deficit at hu
  have hc : saving B/q*J ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hqr, one_mul]
    exact (mul_le_of_le_one_left (by positivity) hs').trans (by exact_mod_cast hJ)
  have he := mul_le_mul_of_nonneg_right hc (clash_nn J a y)
  have hh := mul_le_mul_of_nonneg_left (near_window hr hr' J a y)
    (add_nonneg hB zero_le_one)
  simp only [pattern, pairs, List.length_cons, Nat.cast_add, Nat.cast_one, fee, tax]
  simp only [div_eq_mul_inv] at *
  linarith only [hu,he,hh]

lemma pattern_step (hq : 2 ≤ q) (hJ : J ≤ q) (hr : 0 < r) (hr' : r < 1)
    (ht : 0 ≤ t) (ht' : t < 1) (hB : 0 ≤ B) (y : Word q) :
    ∑ a : Fin q, exp (pattern J B r t (a::y)) ≤ exp (pattern J B r t y) := by
  have hqr : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  let c := (saving B * (window J y).card - spread t)/q
  let v := pattern J B r t y - log q + c
  have he (a : Fin q) :
      exp (pattern J B r t (a::y)) ≤ exp v * exp (near t (some a) y - B*clash J a y) := by
    rw [← exp_add]
    exact exp_le_exp.mpr (pattern_inc hq hJ hr hr' hB a y)
  apply (sum_le_sum (s := univ) (fun a _ => he a)).trans
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (pattern_local ht ht' hB J y) (exp_pos v).le).trans
  have hh : q - saving B * (window J y).card + spread t ≤ (q:ℝ) * exp (-c) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp (-c)) hqr.le)
    unfold c
    exact le_of_eq (by field_simp; ring)
  apply (mul_le_mul_of_nonneg_left hh (exp_pos v).le).trans
  conv_lhs => arg 2; arg 1; rw [← exp_log hqr]
  rw [← exp_add, ← exp_add]
  exact le_of_eq (congrArg exp (by unfold v; ring))

theorem pattern_kraft (hq : 2 ≤ q) (hJ : J ≤ q) (hr : 0 < r) (hr' : r < 1)
    (ht : 0 ≤ t) (ht' : t < 1) (hB : 0 ≤ B) (n : ℕ) :
    ∑ y ∈ traces q n, exp (pattern J B r t y) ≤ (n:ℝ) + 1 :=
  kraft_of_step _ (by simp [pattern,pairs]) (pattern_step hq hJ hr hr' ht ht' hB) n

end

end TruthMines.Results.RepeatChannel
