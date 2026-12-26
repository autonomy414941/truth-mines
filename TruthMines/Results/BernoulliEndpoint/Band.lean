module

public import TruthMines.Results.BernoulliEndpoint.Schedule
public import TruthMines.Results.BernoulliEndpoint.Unwrap
public import TruthMines.Results.BernoulliEndpoint.Readings

/-!
# Charging failures by the first missed power
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BernoulliEndpoint

open Finset Real TruthMines.Results.FiniteSums
open scoped Classical

variable {G ι : Type} [AddCommGroup G] [Fintype G]

def loss (χ : AddChar G ℂ) (b : ℝ) (x : G) := err χ x ^ 2 / (32*b)

def payment (p : Law G) (j r : ℕ) :=
  5 * ((noise p r (j+3)).H - (noise p r j).H)

def weightAt (D : ℝ) (r : ℕ) (b : ℝ) := factor r / (D^r)^2 / (32*b)

lemma cost_bound {D b a : ℝ} (hd : 2 ≤ D) (hb : 0 < b) (hu : D^8*b ≤ 16)
    (r : ℕ) (he : factor r * a^3 ≤ rate r * D^(r+2) * b^3) :
    weightAt D r b * (10 * (D^2*a)^3) ≤ (5 * (rate r / (2:ℝ)^r))*b := by
  have hh : 0 < D := by linarith
  have hr : 0 < rate r := by linarith [rate_pos r]
  have h1 : D^6 * (factor r * a^3) ≤ rate r * D^r * (D^8*b) * b^2 := by
    refine (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq ?_
    rw [pow_add]
    ring
  have h2 := h1.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu (show 0 ≤ rate r * D^r by positivity))
    (sq_nonneg _))
  have h3 := mul_le_mul h2 (pow_le_pow_left₀ (by norm_num) hd r)
    (by positivity) (by positivity)
  unfold weightAt
  field_simp
  linarith

lemma band_step (p : Law G) (χ : ι → AddChar G ℂ) (b : ι → ℝ)
    (s : Finset ι) (j : ℕ) (hb : ∀ i ∈ s, 0 < b i)
    (he : ∀ i ∈ s, energy p (χ i) ≤ b i)
    (hu : ∀ i ∈ s, (base j : ℝ)^8*b i ≤ 16) (r : ℕ) :
    Price p (fun x ↦ ∑ i ∈ s, weightAt (base j) r (b i) * miss (χ i) (base j) (base j ^ r) x)
      (payment p j r + (5 * (rate r / (2:ℝ)^r))*∑ i ∈ s, b i) := by
  have hw (i) (hi : i ∈ s) : 0 ≤ weightAt (base j) r (b i) :=
    div_nonneg (div_nonneg (factor_nn _) (sq_nonneg _)) (mul_nonneg (by norm_num) (hb i hi).le)
  apply (readings p (noise p r j) χ s (base j) (base j ^ r) _ hw).mono
  · intro; exact le_rfl
  · rw [payment, noise_three, mul_sum]
    exact add_le_add le_rfl (sum_le_sum fun i hi ↦
      cost_bound (base_cast j) (hb i hi) (hu i hi) r (energy_noise p (χ i) r j (he i hi)))

lemma first_miss (χ : AddChar G ℂ) (x : G) (j : ℕ)
    (h : ∃ r : ℕ, r ≤ 16 ∧ 2 < base j * err χ (base j ^ r • x)) :
    ∃ r ∈ range 17, miss χ (base j) (base j ^ r) x = 1 ∧
      (base j : ℝ)^r * err χ x ≤ √(factor r) := by
  let r := Nat.find h
  have hr : r ≤ 16 ∧ 2 < base j * err χ (base j ^ r • x) := Nat.find_spec h
  have hp (i : ℕ) (hi : i < r) : base j * err χ (base j ^ i • x) ≤ 2 :=
    not_lt.mp fun hi' ↦ Nat.find_min h hi ⟨hi.le.trans hr.1,hi'⟩
  refine ⟨r, mem_range.mpr (by omega), ite_eq_left hr.2, ?_⟩
  generalize r = k at hp ⊢
  cases k with
  | zero =>
    rw [pow_zero, one_mul, show factor 0 = (2:ℝ)^2 by norm_num [factor],
      sqrt_sq (by norm_num)]
    exact err_le ..
  | succ k =>
    rw [show factor (k+1) = (4:ℝ)^2 by norm_num [factor], sqrt_sq (by norm_num)]
    exact resolve χ x (base_two j) ⟨2^j,rfl⟩ k fun i hi ↦ hp i (by omega)

lemma loss_bound (χ : AddChar G ℂ) (x : G) (j : ℕ) {b : ℝ}
    (hb : 0 < b) (hl : 16 ≤ (base j : ℝ)^16*b) :
    loss χ b x ≤ b + ∑ r ∈ range 17,
      weightAt (base j) r b * miss χ (base j) (base j^r) x := by
  have hd := base_cast j
  have hp : (0:ℝ) < base j := by linarith
  have hn (r : ℕ) (_ : r ∈ range 17) :
      0 ≤ weightAt (base j) r b * miss χ (base j) (base j^r) x :=
    mul_nonneg (div_nonneg (div_nonneg (factor_nn _) (by positivity)) (by positivity)) (flag_nn _)
  by_cases h : ∀ r ≤ 16, (base j : ℝ) * err χ (base j^r • x) ≤ 2
  · have hh := resolve χ x (base_two j) ⟨2^j,rfl⟩ 16 h
    have hu : (base j : ℝ)^16 * err χ x ≤ 4 := by
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith : 1 ≤ (base j : ℝ))
        (show 16 ≤ 16+1 by omega)) (err_nn ..)).trans hh
    have he : err χ x ≤ b := (mul_le_mul_iff_right₀
      (pow_pos hp 16)).mp (hu.trans ((by norm_num : (4:ℝ) ≤ 16).trans hl))
    refine le_trans ?_ (le_add_of_nonneg_right (sum_nonneg hn))
    rw [loss, div_le_iff₀ (by positivity)]
    nlinarith [err_nn χ x]
  · push Not at h
    obtain ⟨r,hr,hm,hu⟩ := first_miss χ x j h
    refine le_trans ?_ (le_add_of_nonneg_left hb.le)
    refine le_trans ?_ (single_le_sum hn hr)
    rw [hm, mul_one, loss, weightAt]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [le_div_iff₀ (by positivity), mul_comm, ← mul_pow]
    exact (pow_le_pow_left₀ (mul_nonneg (by positivity) (err_nn ..)) hu _).trans_eq
      (sq_sqrt (factor_nn _))

lemma rate_sum (n : ℕ) : ∑ r ∈ range n, (5 * (rate r / (2:ℝ)^r)) ≤ 15 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [sum_range_succ']
    have h : ∀ m : ℕ, (∑ i ∈ range m, (5 * (rate (i+1) / (2:ℝ)^(i+1)))) =
        10 - 10 / (2:ℝ)^m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [sum_range_succ, ih, pow_succ]
        simp only [rate, Nat.succ_ne_zero, ite_false]
        field_simp
        ring
    rw [h]
    norm_num [rate]
    linarith [show 0 ≤ (10:ℝ)/2^n by positivity]

lemma band (p : Law G) (χ : ι → AddChar G ℂ) (b : ι → ℝ)
    (s : Finset ι) (j : ℕ) (hb : ∀ i ∈ s, 0 < b i)
    (he : ∀ i ∈ s, energy p (χ i) ≤ b i)
    (hu : ∀ i ∈ s, (base j : ℝ)^8*b i ≤ 16)
    (hl : ∀ i ∈ s, 16 ≤ (base j : ℝ)^16*b i) :
    Price p (fun x ↦ ∑ i ∈ s, loss (χ i) (b i) x)
      ((∑ r ∈ range 17, payment p j r) + 16 * ∑ i ∈ s, b i) := by
  have h := Price.sum (p := p) (range 17) _ _
    (fun r _ ↦ band_step p χ b s j hb he hu r)
  have hs : 0 ≤ ∑ i ∈ s, b i := sum_nonneg fun i hi ↦ (hb i hi).le
  apply ((Price.fixed p hs).add h).mono
  · intro x
    rw [sum_comm (s := range 17), ← sum_add_distrib]
    exact sum_le_sum fun i hi ↦ loss_bound _ _ j (hb i hi) (hl i hi)
  · rw [sum_add_distrib, ← sum_mul]
    linarith [mul_le_mul_of_nonneg_right (rate_sum 17) hs]

end TruthMines.Results.BernoulliEndpoint
