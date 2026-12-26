module

public import TruthMines.Results.SymmetricTensor.Characters
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

/-! # A common bound for the characters on the tensor side -/

noncomputable section

namespace TruthMines.Results.SymmetricTensor

private theorem invariant (t : ℝ) (i : ℕ) :
    V t (i+1)^2 - t * V t (i+1) * V t i + V t i^2 = 1 := by
  induction i with
  | zero => simp [V]; ring
  | succ i ih =>
    rw [recurrence t i]
    linarith only [ih]

public theorem character_bound (t : ℝ) (n : ℕ) : (4-t^2)*V t n^2 ≤ 4 := by
  cases n with
  | zero => rw [V]; nlinarith [sq_nonneg t]
  | succ i =>
    nlinarith only [invariant t i, sq_nonneg (t*V t (i+1) - 2*V t i)]

private lemma two_factors (b c : ℝ) (n l : ℕ) :
    (4-b^2-c^2)*(V b n^2 * V c l^2) ≤ 4 := by
  by_cases h : 4-b^2-c^2 ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg h (by positivity)).trans (by norm_num)
  have hi := mul_le_mul (character_bound b n) (character_bound c l)
    (mul_nonneg (by nlinarith [sq_nonneg b]) (sq_nonneg _)) (by norm_num)
  have he := mul_nonneg (mul_nonneg (sq_nonneg b) (sq_nonneg c))
    (mul_nonneg (sq_nonneg (V b n)) (sq_nonneg (V c l)))
  linarith only [hi,he]

private lemma penalty {p q z r v : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hv : 0 ≤ v)
    (hz : z^2 ≤ p*q) (hr : (2-r)*q ≤ 4) (ha : 0 ≤ r+2) :
    0 ≤ 16384*(p+q+2*z) + v*p*r - 2*v*(p-2) + v^2*p/1024 := by
  let d := p+q+2*z
  have hd : 0 ≤ d := by
    unfold d
    by_contra! h
    have hn := mul_neg_of_neg_of_pos h (show 0 < p+q-2*z by linarith)
    nlinarith only [hn,hz,sq_nonneg (p-q)]
  by_cases h : (2-r)*p ≤ 4
  · have he := mul_le_mul_of_nonneg_left h hv
    have hn := mul_nonneg (sq_nonneg v) hp
    unfold d at hd
    linarith only [hn,hd,he]
  have hr' : 0 < 2-r := by
    by_contra! h'
    linarith [mul_nonpos_of_nonpos_of_nonneg h' hp]
  have hpq : q < p := by
    by_contra! h'
    linarith [mul_le_mul_of_nonneg_left h' hr'.le]
  have hb : (2-r)*p-4 ≤ 4*(p-q) := by
    linarith only [hr,mul_nonneg ha (sub_nonneg.mpr hpq.le)]
  have he : (p-q)^2 ≤ 4*p*d := by
    have h' := mul_nonneg (sub_nonneg.mpr hpq.le) hd
    unfold d at *
    nlinarith only [h',hz,sq_nonneg (p+q+2*z)]
  have ht : 4*v*(p-q) ≤ 16384*d+v^2*p/1024 := by
    have hsq : (4*v*(p-q))^2 ≤ (16384*d+v^2*p/1024)^2 := by
      linarith only [sq_nonneg (16384*d-v^2*p/1024),mul_le_mul_of_nonneg_left he (sq_nonneg v)]
    by_contra! h'
    nlinarith only [hsq,h',show 0 ≤ 16384*d+v^2*p/1024 by positivity]
  unfold d at ht
  linarith only [ht,mul_le_mul_of_nonneg_left hb hv]

/-- The nonnegative expression before correcting the two top coefficients. -/
public lemma local_bound {ι : Type} {m n l : ℕ} {a b c z : ι → ℝ}
    (hz : ∀ j, z j ^ 2 ≤ P m a j * Q n l b c j) (j : ι) :
    0 ≤ 16384*(P m a j + Q n l b c j + 2*z j) + a j ^ 4 * P m a j * A b c j -
      2*(a j ^ 4 * (P m a j-2)) + a j ^ 8 * P m a j / 1024 := by
  have ht : (2-A b c j)*Q n l b c j ≤ 4 := by
    unfold A Q
    linarith only [two_factors (b j) (c j) n l]
  have ha : 0 ≤ A b c j + 2 := by
    unfold A
    nlinarith [sq_nonneg (b j),sq_nonneg (c j)]
  have h := penalty (v := a j ^ 4) (by unfold P; positivity)
    (by unfold Q; positivity) (by positivity) (hz j) ht ha
  linarith only [h]

end TruthMines.Results.SymmetricTensor
