module

public import TruthMines.Results.RandomTranslateCoverage.Window
public import TruthMines.Results.RandomTranslateCoverage.PrivateCount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dyadic thinning with uniform log cost
-/

@[expose] public section

namespace TruthMines.Results.RandomTranslateCoverage

open Finset Real
open scoped BigOperators Pointwise

noncomputable section

namespace Window
variable {N : ℕ} [NeZero N] {k L h C T u : ℝ}
variable (w : Window N k L h C T u)
include w

omit [NeZero N] in
lemma budget_exp : T ≤ exp (2 * L) := by
  rw [two_mul, exp_add, w.ek]
  exact w.budget.2.trans (mul_le_mul_of_nonneg_left w.sizes.2.2.2.2.2.2.2.2.2.1 w.kp.le)

omit [NeZero N] in
private lemma label_tail {x : ℝ} (hx : L ≤ x) (hxu : x ^ 8 ≤ u) :
    4 * T * exp (-((1 / x ^ 4) ^ 2) / (16 * T * (4 * L ^ 2 / k) ^ 2)) < 1 / 2 := by
  obtain ⟨_,_,hl,h16,_,_,hu,he,_,_,_⟩ := w.sizes
  have ht := w.tp
  have hk := w.kp
  have hL := w.lp
  have hx' := hL.trans_le hx
  have h7 : 2048 * L ^ 7 ≤ u := by
    calc
      _ ≤ L ^ 2 * L ^ 7 := by gcongr; nlinarith
      _ = L ^ 9 := by ring
      _ ≤ u := (pow_le_pow_right₀ (by linarith : 1 ≤ L) (by decide : 9 ≤ (16 : ℕ))).trans h16
  have hf : 2048 * x ^ 8 * L ^ 7 ≤ k := by
    rw [show 2048 * x ^ 8 * L ^ 7 = x ^ 8 * (2048 * L ^ 7) by ring, ← he]
    exact (mul_le_mul hxu h7 (by positivity) w.up.le).trans (by
      rw [← sq]; exact pow_le_pow_right₀ (by linarith) (by decide))
  have hdiv : 8 * L ≤ (1 / x ^ 4) ^ 2 / (16 * T * (4 * L ^ 2 / k) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    apply le_trans (b := 8 * L * (16 * (k * L ^ 2) * (4 * L ^ 2 / k) ^ 2))
      (by have := w.budget.2; gcongr)
    field_simp
    linarith only [hf]
  rw [neg_div, exp_neg, ← div_eq_mul_inv, div_lt_div_iff₀ (exp_pos _) (by norm_num),
    one_mul]
  have h8 : 8 < exp (6 * L) := by linarith [add_one_le_exp (6*L)]
  apply lt_of_lt_of_le _ (exp_le_exp.mpr hdiv)
  rw [show 8 * L = 6 * L + 2 * L by ring, exp_add]
  exact (show 4 * T * 2 = 8 * T by ring).trans_lt
    (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos h8 w.budget_exp (by norm_num) (exp_pos _))

private lemma mesh {x : ℝ} (hx : L ≤ x) :
    (T * L ^ 2 + k * (T * k / N)) / k * (1 / x ^ 10) ≤ 1 / x ^ 4 := by
  have hl := w.sizes.2.2.1
  have hk := w.kp
  have ht := w.tp
  have hL := w.lp
  have hx' := hL.trans_le hx
  have hn := NeZero.pos N
  have htr : k * (T * k / N) ≤ T := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left w.hN ht.le]
  have htop : (T * L ^ 2 + k * (T * k / N)) / k ≤ x ^ 6 := by
    rw [div_le_iff₀ hk]
    calc
      _ ≤ T * x ^ 2 + T * x ^ 2 :=
        add_le_add (by gcongr) (htr.trans (le_mul_of_one_le_right ht.le
          (one_le_pow₀ (by linarith : 1 ≤ x))))
      _ = 2 * T * x ^ 2 := by ring
      _ ≤ x ^ 2 * (k * x ^ 2) * x ^ 2 := by
        have h := w.budget.2.trans (show k * L ^ 2 ≤ k * x ^ 2 by gcongr)
        gcongr; nlinarith
      _ = _ := by ring
  apply (mul_le_mul_of_nonneg_right htop (by positivity : 0 ≤ 1 / x ^ 10)).trans_eq
  field_simp

omit [NeZero N] in
private lemma list_size {x D : ℝ} (hd : 2 ≤ D) (hx : L ≤ x) :
    2 * T / D + (4 / (1 / x ^ 10) + 1) ^ 2 *
      ((√k * L) ^ 2 * N / (2 * (1 / x ^ 4) * k) ^ 2) ≤ T * x ^ 64 := by
  have hl := w.sizes.2.2.1
  have hk := w.kp
  have ht := w.tp
  have hL := w.lp
  have hx' := hL.trans_le hx
  have h1 : 1 ≤ x := by linarith
  have hn : (N : ℝ) ≤ T * k := by
    rw [w.ht, div_mul_cancel₀ _ hk.ne']
    exact le_mul_of_one_le_left (by positivity) w.hc
  have hA : (√k * L) ^ 2 * N / (2 * (1 / x ^ 4) * k) ^ 2 ≤ T * x ^ 10 := by
    rw [mul_pow, sq_sqrt hk.le]
    apply le_trans (b := k * x ^ 2 * (T * k) / (2 * (1 / x ^ 4) * k) ^ 2) (by gcongr)
    field_simp; nlinarith
  have hB : 4 / (1 / x ^ 10) + 1 ≤ x ^ 11 := by
    rw [one_div, div_inv_eq_mul, pow_succ _ 10]
    nlinarith [one_le_pow₀ h1 (n := 10)]
  have hm : 2 * T / D ≤ T := by rw [div_le_iff₀ (by linarith)]; nlinarith
  calc
    _ ≤ T + (x ^ 11) ^ 2 * (T * x ^ 10) := by gcongr
    _ ≤ T * x ^ 32 + (x ^ 11) ^ 2 * (T * x ^ 10) :=
      add_le_add_left (le_mul_of_one_le_right ht.le (one_le_pow₀ h1)) _
    _ = T * x ^ 32 * 2 := by ring
    _ ≤ T * x ^ 32 * x ^ 32 := by
      have hh := le_self_pow₀ h1 (by decide : (32 : ℕ) ≠ 0)
      gcongr; linarith
    _ = T * x ^ 64 := by ring


private lemma scale {D : ℕ} (hd : 2 ≤ (D : ℝ)) (hd' : D * h ^ 2 ≤ L) :
    ScaleBudget N k L (L ^ 2) (√k * L) T (4 * L ^ 2 / k) (2 * T / D)
      (T * exp (4 * h ^ 2 * D)) := by
  let x := exp (h * D)
  have hh := w.hh
  have hl := w.sizes.2.2.1
  have hL := w.lp
  have hk := w.kp
  have ht := w.tp
  have hp := w.hp
  have hx : L ≤ x := by rw [← w.el]; exact exp_le_exp.mpr (by nlinarith)
  have hx' := hL.trans_le hx
  have hD : 0 < (D : ℝ) := by linarith
  have hxu : x ^ 8 ≤ u := by
    rw [← w.eu]
    unfold x
    rw [← exp_nat_mul, exp_le_exp]
    norm_num
    nlinarith only [hd', mul_nonneg (show 0 ≤ h * D by positivity)
      (show 0 ≤ h - 64 by linarith)]
  refine ⟨D, 1 / x ^ 4, 1 / x ^ 10, by exact_mod_cast hD, by positivity, by positivity,
    one_div_le_one_div_of_le (by norm_num) hd, by exact le_of_eq (by field_simp),
    ?_, ?_, w.label_tail hx hxu, w.mesh hx, (w.list_size hd hx).trans ?_⟩
  · have hh' : 1 / x ^ 4 ≤ 1 := (div_le_one (by positivity)).mpr
      (one_le_pow₀ (by linarith : 1 ≤ x))
    calc
      _ ≤ 1 := by linarith
      _ ≤ 2 * k * (4 * L ^ 2 / k) := by field_simp; nlinarith
      _ ≤ _ := by have := w.budget.1; gcongr
  · rw [one_div_one_div, rpow_natCast]
    have hg : (2 * L) ^ D ≤ x ^ 2 := by
      have hxl : x = L ^ D := by unfold x; rw [mul_comm, exp_nat_mul, w.el]
      rw [hxl, ← pow_mul, mul_comm D, pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
    rw [one_div_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show 4 * x ^ 2 ≤ x ^ 4 from by
      rw [show (4 : ℕ) = 2+2 by decide, pow_add]; gcongr; nlinarith]
  · apply mul_le_mul_of_nonneg_left _ ht.le
    unfold x
    rw [← exp_nat_mul, exp_le_exp]
    norm_num
    nlinarith only [mul_nonneg (show 0 ≤ h * D by positivity)
      (show 0 ≤ h - 16 by linarith)]

omit [NeZero N] in
private lemma stages : ∃ n : ℕ, (n : ℝ) + 1 ≤ 3 * h ∧
    (2 : ℝ)^n * h^2 ≤ L ∧ L ≤ 2^(n+1) * h^2 := by
  have hp := w.hp
  have hh := w.hh
  obtain ⟨n,h₁,h₂⟩ := exists_nat_pow_near ((one_le_div (by positivity : 0 < h ^ 2)).mpr w.hl)
    (by norm_num : (1 : ℝ) < 2)
  rw [le_div_iff₀ (by positivity)] at h₁
  rw [div_lt_iff₀ (by positivity)] at h₂
  have he : exp (1/2) ≤ 2 := by
    have hu := add_one_le_exp (-(1/2))
    rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _)] at hu
    linarith
  have hs : exp ((n : ℝ) * (1/2)) ≤ exp h := by
    rw [exp_nat_mul, w.el]
    exact (pow_le_pow_left₀ (exp_pos _).le he n).trans
      ((le_mul_of_one_le_right (by positivity) (by nlinarith : 1 ≤ h ^ 2)).trans h₁)
  exact ⟨n, by linarith [exp_le_exp.mp hs], h₁, h₂.le⟩


/-- Naming a private candidate costs at most T h^4 in natural logarithms.
The same bound applies at every cut, with any fixed remaining weight. -/
theorem private_bound (W : ZMod N → ℝ) (P : Finset (ZMod N))
    (hP : P.card ≤ k) (hW : ∀ x, W x ∈ Set.Icc (0 : ℝ) 1) (hp : Regular P k L)
    (F : Finset (Finset (ZMod N))) (hF : ∀ B ∈ F, B.card ≤ T ∧ PrivateSurplus W P B (k / L)) :
    (F.card : ℝ) ≤ exp (T * h ^ 4) := by
  obtain ⟨n,hn,h₁,h₂⟩ := w.stages
  let D (i : ℕ) := (2 : ℝ) ^ (n-i)
  let a (i : ℕ) := 8 * h ^ 2 * D i
  let M (i : ℕ) := T * exp (a i)
  let m (i : ℕ) := 2 * T / D i
  have hh := w.hh
  have hl := w.sizes.2.2.1
  have hk := w.kp
  have hL := w.lp
  have ht := w.tp
  have hn' := NeZero.pos N
  refine (private_family_count W P hk hP (by linarith) (sq_nonneg _) hW hp.1
    (by positivity) hp.2 ht (by positivity : 0 < 4 * L ^ 2 / k) ?_ n M m a ?_ ?_ ?_ ?_
    F hF).trans (exp_le_exp.mpr ?_)
  · have hg : k * (2 * k / N) ≤ 2 := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith only [w.hN]
    apply div_le_div_of_nonneg_right _ hk.le
    nlinarith
  · have ht' : 1 ≤ T := by linarith [w.lk,w.budget.1]
    apply w.logN.trans
    apply le_trans _ (le_mul_of_one_le_left (exp_pos (a 0)).le ht')
    apply exp_le_exp.mpr
    simp only [a, D, tsub_zero]
    rw [pow_succ] at h₂
    linarith
  · simp [m,D]
    linarith
  · intro i _
    unfold a D
    positivity
  · intro i hi
    have he : D i = (↑((2 : ℕ) ^ (n-i)) : ℝ) := by simp [D]
    have hd : 2 ≤ D i := le_self_pow₀ (by norm_num) (by omega)
    have hd' : D i * h ^ 2 ≤ L :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        (Nat.sub_le n i)) (sq_nonneg _)).trans h₁
    have hd2 : D i = D (i+1) * 2 := by
      unfold D
      rw [show n - i = n - (i+1) + 1 by omega, pow_succ]
    have ha : a (i+1) = 4 * h ^ 2 * D i := by unfold a; rw [hd2]; ring
    rw [he] at hd hd'
    unfold m M
    rw [ha, he]
    exact w.scale hd hd'
  · have hpt (i : ℕ) : a i * m i + M i * exp (-a i) = 16 * T * h ^ 2 + T := by
      unfold M
      rw [mul_assoc T, ← exp_add, add_neg_cancel, exp_zero]
      have hd : 0 < D i := by unfold D; positivity
      unfold m a
      field_simp
      ring
    simp_rw [hpt]
    rw [sum_const, nsmul_eq_mul, card_range, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ 3 * h * (16 * T * h ^ 2 + T * h ^ 2) := by
        gcongr; exact le_mul_of_one_le_right ht.le (by nlinarith)
      _ = T * h ^ 3 * 51 := by ring
      _ ≤ T * h ^ 3 * h := by gcongr; linarith
      _ = _ := by ring

end Window

end

end TruthMines.Results.RandomTranslateCoverage
