module

public import TruthMines.Results.Autoconvolution.Annuli

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace TruthMines.Results.Autoconvolution

variable {f g h : ℝ → ℝ} {x R S d M p : ℝ}

variable {s u v K : ℝ}

private lemma choose_factor {A B : ℝ} (ha : 0 < A) (hb : 0 < B) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ A*t^2 ≤ B := by
  obtain ⟨t, ht, hu⟩ := exists_between (lt_min zero_lt_one (div_pos hb ha))
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hu
  refine ⟨t, ht, h₁, ?_⟩
  have he := (lt_div_iff₀ ha).mp h₂
  exact (mul_le_mul_of_nonneg_left (show t^2 ≤ t by nlinarith) ha.le).trans
    ((mul_comm _ _).le.trans he.le)

private lemma radius_pos (hd : 0 < d) (hs : 0 < s) (hs₁ : s ≤ 1/2) :
    0 < 1+d-s^2 := by nlinarith

private lemma outer_lower (hp : 2 < p) (hd : 0 < d) (hf : Prob f (1+d))
    (hf₀ : energy p f ≤ base p + d) (hK : (∫ x, f x ^ 2) ≤ K)
    (hu : 0 < u) (hu₁ : u < 1) (hu₂ : 16*loss p K*u^2 ≤ rate p/4)
    (hs : 0 < s) (hs₁ : s ≤ 1/2) (hs₂ : (2+2*rate p)*d ≤ rate p/4*s^2) :
    u*s ≤ ∫ x, tail f (1+d-s^2) x := by
  by_contra! h
  have e := strip_price hp hd hf hf₀ hK (radius_pos hd hs hs₁)
    (mul_pos hu hs) (by nlinarith : u*s ≤ 1/2) h.le
  linarith only [e, hs₂, mul_le_mul_of_nonneg_right hu₂ (sq_nonneg s),
    mul_pos (rate_pos hp) (sq_pos_of_pos hs)]

private lemma shell_lower (hp : 2 < p) (hd : 0 < d) (hf : Prob f (1+d))
    (hf₀ : energy p f ≤ base p + d) (hK : (∫ x, f x ^ 2) ≤ K)
    (hu : 0 < u) (hu₁ : u < 1) (hu₂ : 16*loss p K*u^2 ≤ rate p/4)
    (hv : 0 < v) (hv₁ : v < 1) (hv₂ : 2*K*v^2 ≤ u^2/4)
    (hs : 0 < s) (hs₁ : s ≤ 1/2) (hs₂ : (2+2*rate p)*d ≤ rate p/4*s^2) :
    u^2/8 ≤ (∫ x, tail f (1+d-s^2) x ^ 2) - ∫ x, tail f (1+d-(s*v)^2) x ^ 2 := by
  have lo := outer_lower hp hd hf hf₀ hK hu hu₁ hu₂ hs hs₁ hs₂
  have sv : s*v < s := mul_lt_of_lt_one_right hs hv₁
  have sv₀ := mul_pos hs hv
  have hr := radius_pos hd sv₀ (sv.le.trans hs₁)
  have he := outer_sq hf hr.le (show 1+d-(s*v)^2 < 1+d by nlinarith)
  have he₁ : (∫ x, tail f (1+d-(s*v)^2) x)^2 ≤ (u*s/2)^2 := by
    refine he.trans ?_
    linarith only [mul_le_mul_of_nonneg_left hK (sq_nonneg (s*v)),
      mul_le_mul_of_nonneg_right hv₂ (sq_nonneg s)]
  have he₂ : (∫ x, tail f (1+d-(s*v)^2) x) ≤ u*s/2 := by
    nlinarith [mul_pos hu hs]
  have hshell := shell_sq hf.toGood (radius_pos hd hs hs₁).le
    (show 1+d-s^2 < 1+d-(s*v)^2 by nlinarith)
  have hmid := (pow_le_pow_left₀ (show 0 ≤ u*s/2 by positivity)
    (show u*s/2 ≤ (∫ x, tail f (1+d-s^2) x) - ∫ x, tail f (1+d-(s*v)^2) x by
      linarith only [lo, he₂]) 2).trans hshell
  apply le_of_mul_le_mul_left _ (show 0 < 2*((1+d-(s*v)^2)-(1+d-s^2)) by nlinarith)
  linarith only [hmid, mul_nonneg (sq_nonneg (s*v)) (sq_nonneg u)]

private lemma many_shells (hp : 2 < p) (hd : 0 < d) (hf : Prob f (1+d))
    (hf₀ : energy p f ≤ base p + d) (hK : (∫ x, f x ^ 2) ≤ K)
    (hu : 0 < u) (hu₁ : u < 1) (hu₂ : 16*loss p K*u^2 ≤ rate p/4)
    (hv : 0 < v) (hv₁ : v < 1) (hv₂ : 2*K*v^2 ≤ u^2/4)
    (n : ℕ) (hs : 0 < s) (hs₁ : s ≤ 1/2)
    (hs₂ : (2+2*rate p)*d ≤ rate p/4*(s*v^n)^2) :
    n * (u^2/8) ≤ ∫ x, tail f (1+d-s^2) x ^ 2 := by
  induction n generalizing s with
  | zero =>
    simp only [Nat.cast_zero, zero_mul]
    exact integral_nonneg (fun _ => sq_nonneg _)
  | succ n ih =>
    have sv : s*v < s := mul_lt_of_lt_one_right hs hv₁
    have hr : (2+2*rate p)*d ≤ rate p/4*s^2 := by
      apply hs₂.trans
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (mul_le_of_le_one_right hs.le (pow_le_one₀ hv.le hv₁.le)) 2)
        (by have := rate_pos hp; positivity)
    rw [pow_succ' v n, ← mul_assoc s] at hs₂
    have h₁ := ih (mul_pos hs hv) (sv.le.trans hs₁) hs₂
    have h₂ := shell_lower hp hd hf hf₀ hK hu hu₁ hu₂ hv hv₁ hv₂ hs hs₁ hr
    rw [Nat.cast_succ]
    linarith only [h₁, h₂]

/-- At every sufficiently fine scale the L² mass of any bounded near-minimizer
on the slightly enlarged interval must exceed the prescribed bound. -/
lemma large_L2 (hp : 2 < p) (hk : 0 < K) :
    ∃ D : ℝ, 0 < D ∧ ∀ {d : ℝ}, 0 < d → d ≤ D → ∀ {f : ℝ → ℝ},
      Prob f (1+d) → energy p f ≤ base p + d → K < ∫ x, f x ^ 2 := by
  have rp := rate_pos hp
  obtain ⟨u, hu, hu₁, hu₂⟩ := choose_factor (mul_pos (by norm_num : (0:ℝ) < 16)
    (loss_pos hp hk)) (show 0 < rate p/4 by positivity)
  obtain ⟨v, hv, hv₁, hv₂⟩ := choose_factor (show 0 < 2*K by positivity)
    (show 0 < u^2/4 by positivity)
  obtain ⟨n, hn⟩ := exists_nat_gt (K / (u^2/8))
  refine ⟨rate p/4*(1/2*v^n)^2 / (2+2*rate p), by positivity, ?_⟩
  intro d hd hu' f hf he
  by_contra! h
  rw [le_div_iff₀ (by positivity), mul_comm d] at hu'
  have lo := many_shells hp hd hf he h hu hu₁ hu₂ hv hv₁ hv₂ n
    (by norm_num : (0:ℝ) < 1/2) le_rfl hu'
  apply (not_lt_of_ge h) (((div_lt_iff₀ (by positivity)).mp hn).trans_le (lo.trans ?_))
  refine integral_mono (hf.toGood.tail _).sq.int hf.sq.int ?_
  intro t
  dsimp
  rw [tail_eq]
  split <;> simp [sq_nonneg]

end TruthMines.Results.Autoconvolution
