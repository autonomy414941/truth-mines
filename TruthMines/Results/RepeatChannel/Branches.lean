module

public import TruthMines.Results.RepeatChannel.Decoder

/-!
# Following the true guesses through the decoder
-/

@[expose] public section

namespace TruthMines.Results.RepeatChannel

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real LargeAlphabetDeletion

variable {q K : ℕ} {d ε : ℝ} {a : Fin q} {b : Option (Fin q)}
  {w : Counters q} {x : Word q}

def same (b : Option (Fin q)) (a : Fin q) : ℝ := if b = some a then 1 else 0

def odds (b : Option (Fin q)) (a : Fin q) : ℝ :=
  if b = some a then (q:ℝ)⁻¹ else 1-(q:ℝ)⁻¹

lemma odds_pos (hq : 2 ≤ q) (b : Option (Fin q)) (a : Fin q) : 0 < odds b a := by
  obtain ⟨hu,hu'⟩ := inv_prob hq
  unfold odds
  split <;> linarith

lemma log_odds (hq : 2 ≤ q) (b : Option (Fin q)) (a : Fin q) :
    -(2/(q:ℝ)) - log q * same b a ≤ log (odds b a) := by
  obtain ⟨hu,hu'⟩ := inv_prob hq
  unfold same odds
  split
  · rw [log_inv,mul_one,div_eq_mul_inv]
    linarith
  rw [mul_zero,sub_zero]
  have hv : 0 < 1-(q:ℝ)⁻¹ := by linarith
  have he := log_le_sub_one_of_pos (inv_pos.mpr hv)
  rw [log_inv] at he
  have hg : (1-(q:ℝ)⁻¹)⁻¹ ≤ 1 + 2*(q:ℝ)⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ hv]
    nlinarith
  rw [div_eq_mul_inv]
  linarith only [he,hg]

lemma hidden_branch (hq : 2 ≤ q) (hd : 0 < d) (hd' : d < 1)
    (b : Option (Fin q)) (K : ℕ) (h : allowed w (a::x)) (y : Word q) :
    (d * exp (credit K w x/q)) * guess K d b (tick w) x y ≤
      guess K d b w (a::x) y := by
  obtain ⟨hu,hu'⟩ := inv_prob hq
  rw [guess, hidden, ite_eq_left (allowed_head h), mul_assoc]
  apply le_add_of_nonneg_right
  exact mul_nonneg (sub_nonneg.mpr hd'.le) (mul_nonneg (Nat.cast_nonneg _)
    (add_nonneg (mul_nonneg hu.le (read_nn _ _ (guess_nn hq hd hd' ..)))
      (mul_nonneg (by linarith) (read_nn _ _ (guess_nn hq hd hd' ..)))))

lemma kept_branch (hq : 2 ≤ q) (hd : 0 < d) (hd' : d < 1)
    (b : Option (Fin q)) (K : ℕ) (w : Counters q) (a : Fin q) (x y : Word q) :
    ((1-d)*choices K x*odds b a) *
      guess K d (some a) (setFor (tick w) a K) x (collapse (some a) y) ≤
      guess K d b w (a::x) (collapse b (a::y)) := by
  obtain ⟨hu,hu'⟩ := inv_prob hq
  rw [guess, mul_assoc, mul_assoc]
  apply le_add_of_nonneg_of_le
  · exact mul_nonneg hd.le (mul_nonneg (hidden_nn ..) (guess_nn hq hd hd' ..))
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hd'.le)
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ choices K x from Nat.cast_nonneg _)
  by_cases h : b = some a
  · rw [collapse, ite_eq_left h, odds, ite_eq_left h, readOne, ite_eq_left h]
    exact le_add_of_nonneg_right
      (mul_nonneg (by linarith) (read_nn _ _ (guess_nn hq hd hd' ..)))
  rw [collapse, ite_eq_right h, odds, ite_eq_right h, List.head?_cons, List.tail_cons]
  simp [readOne,h]

def signal (K : ℕ) (d ε : ℝ) (b : Option (Fin q)) (w : Counters q)
    (x : Word q) (y : Word q) :=
  log (guess K d b w x (collapse b y) + ε)

lemma log_branch {f g c : ℝ} (hc : 0 < c) (hf : 0 ≤ f)
    (he : 0 < ε) (h : c*f ≤ g) :
    log c + log (f + ε/c) ≤ log (g + ε) := by
  have ht := add_pos_of_nonneg_of_pos hf (div_pos he hc)
  rw [← log_mul hc.ne' ht.ne']
  apply log_le_log (mul_pos hc ht)
  rw [mul_add,mul_div_cancel₀ _ hc.ne']
  exact add_le_add h le_rfl

lemma step_signal (hq : 2 ≤ q) (hk : K < q) (hd : 0 < d) (hd' : d < 1)
    (he : 0 < ε) (b : Option (Fin q)) (h : allowed w (a::x)) :
    ∃ η ξ : ℝ, 0 < η ∧ 0 < ξ ∧
      noise d + d*(credit K w x/q + avg d x (signal K d η b (tick w) x)) +
      (1-d)*(log (choices K x) + log (odds b a) +
        avg d x (signal K d ξ (some a) (setFor (tick w) a K) x)) ≤
      avg d (a::x) (signal K d ε b w (a::x)) := by
  let c := d*exp (credit K w x/q)
  let e := (1-d)*choices K x*odds b a
  have hc : 0 < c := mul_pos hd (exp_pos _)
  have he' : 0 < e := mul_pos (mul_pos (sub_pos.mpr hd') (degree_pos hk x)) (odds_pos hq _ _)
  refine ⟨ε/c, ε/e, div_pos he hc, div_pos he he', ?_⟩
  have h₁ (y : Word q) :
      log c + signal K d (ε/c) b (tick w) x y ≤ signal K d ε b w (a::x) y :=
    log_branch hc (guess_nn hq hd hd' ..) he (hidden_branch hq hd hd' b K h _)
  have h₂ (y : Word q) :
      log e + signal K d (ε/e) (some a) (setFor (tick w) a K) x y ≤
        signal K d ε b w (a::x) (a::y) :=
    log_branch he' (guess_nn hq hd hd' ..) he (kept_branch hq hd hd' b K w a x y)
  have u := avg_le hd hd' x (fun y _ => h₁ y)
  have v := avg_le hd hd' x (fun y _ => h₂ y)
  rw [avg_add, avg_const] at u v
  have h₃ : log c = log d + credit K w x/q := by
    unfold c
    rw [log_mul hd.ne' (exp_pos _).ne', log_exp]
  have h₄ : log e = log (1-d) + log (choices K x) + log (odds b a) := by
    have := sub_pos.mpr hd'
    have := degree_pos hk x
    unfold e
    rw [log_mul (by positivity) (odds_pos hq _ _).ne',
      log_mul (sub_pos.mpr hd').ne' (degree_pos hk x).ne']
  rw [h₃] at u
  rw [h₄] at v
  rw [avg_cons]
  unfold noise phi
  linarith only [mul_le_mul_of_nonneg_left u hd.le,
    mul_le_mul_of_nonneg_left v (sub_nonneg.mpr hd'.le)]

end

end TruthMines.Results.RepeatChannel
