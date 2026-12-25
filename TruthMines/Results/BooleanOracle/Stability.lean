-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.BooleanOracle.Exchange

/-!
# A common assignment for many tests under adaptive resampling

Each test has an additive approximation of bounded block degree. A nonnegative
cost bounds all errors needed to interpolate, including the derivative error.
This gives a simultaneous deterministic choice under an explicit aggregate
budget, with no conditioning on a low-overlap event.
-/

@[expose] public section

namespace TruthMines.Results.BooleanOracle
open Finset Polynomial
open scoped BigOperators
noncomputable section

variable {A I : Type*} {V : A → Type*} [Fintype A] [DecidableEq A]
  [∀ a, Fintype (V a)] [∀ a, Nonempty (V a)] [Fintype I] [DecidableEq I]

def defect (p f : Board V → ℝ) (x : Board V) : ℝ := |p x - f x|

def shock (m : Masks V I) (f : Board V → ℝ) (x : Board V) (i : I) : ℝ :=
  |meanOn m f x {i} - f x|

def gridError (m : Masks V I) (e : Board V → ℝ) (n : ℕ) (x : Board V) (j : ℕ) : ℝ :=
  eval (grid n j) (bias univ (meanOn m e x))

def slopeError (m : Masks V I) (e : Board V → ℝ) (x : Board V) : ℝ :=
  ∑ i : I, (meanOn m e x {i} + e x)

def cost (m : Masks V I) (e : Board V → ℝ) (n : ℕ) (x : Board V) : ℝ :=
  (∑ j ∈ range (n + 1), gridError m e n x j) + slopeError m e x

variable {m : Masks V I} {f p e : Board V → ℝ} {x : Board V} {n : ℕ}

omit [Fintype I] [∀ a, Nonempty (V a)] in
lemma meanOn_nonneg (m : Masks V I) (he : ∀ a, 0 ≤ e a) (x : Board V) (s : Finset I) :
    0 ≤ meanOn m e x s := expect_nonneg (fun _ _ ↦ he _)

omit [Fintype I] in
lemma meanOn_interval {l u : ℝ} (m : Masks V I) (hf : ∀ a, l ≤ f a ∧ f a ≤ u)
    (x : Board V) (s : Finset I) : l ≤ meanOn m f x s ∧ meanOn m f x s ≤ u := by
  constructor
  · exact le_expect univ_nonempty (fun _ _ ↦ (hf _).1)
  · exact expect_le univ_nonempty (fun _ _ ↦ (hf _).2)

omit [Fintype I] [∀ a, Nonempty (V a)] in
lemma meanOn_error (m : Masks V I) (p f : Board V → ℝ) (x : Board V) (s : Finset I) :
    |meanOn m p x s - meanOn m f x s| ≤ meanOn m (defect p f) x s := by
  unfold meanOn defect
  rw [← expect_sub_distrib]
  exact abs_expect_le _ _

lemma Triangular.cost_mean (hm : Triangular m) (e : Board V → ℝ) (n : ℕ) :
    (𝔼 x, cost m e n x) =
      ((n : ℝ) + 1 + 2 * Fintype.card I) * 𝔼 x, e x := by
  unfold cost gridError slopeError
  rw [expect_add_distrib, expect_sum_comm, expect_sum_comm]
  simp only [hm.bias_uniform, expect_add_distrib, meanOn, hm.uniform, sum_const,
    card_range, card_univ, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  ring

omit [∀ a, Nonempty (V a)] in
lemma gridError_nonneg (m : Masks V I) (he : ∀ a, 0 ≤ e a) (x : Board V)
    (j : ℕ) (hj : j ∈ range (n+1)) : 0 ≤ gridError m e n x j := by
  obtain ⟨h0,h1⟩ := grid_mem (Nat.le_of_lt_succ (mem_range.mp hj))
  have h := bias_mono (univ : Finset I) (f := fun _ ↦ 0) (g := meanOn m e x)
    h0 h1 (fun s _ ↦ meanOn_nonneg m he x s)
  rwa [bias_const, eval_C] at h

omit [∀ a, Nonempty (V a)] in
lemma slopeError_nonneg (m : Masks V I) (he : ∀ a, 0 ≤ e a) (x : Board V) :
    0 ≤ slopeError m e x :=
  sum_nonneg (fun _ _ ↦ add_nonneg (meanOn_nonneg m he x _) (he _))

omit [∀ a, Nonempty (V a)] in
lemma cost_nonneg (m : Masks V I) (he : ∀ a, 0 ≤ e a) (n : ℕ) (x : Board V) :
    0 ≤ cost m e n x :=
  add_nonneg (sum_nonneg (gridError_nonneg m he x)) (slopeError_nonneg m he x)

omit [∀ a, Nonempty (V a)] in
lemma gridError_bound (he : ∀ a, 0 ≤ e a) (hc : cost m e n x ≤ 1)
    {j : ℕ} (hj : j ≤ n) : gridError m e n x j ≤ 1 := by
  have h := single_le_sum (gridError_nonneg m he x) (mem_range.mpr (Nat.lt_succ_of_le hj))
  exact h.trans ((le_add_of_nonneg_right (slopeError_nonneg _ he _)).trans hc)

lemma grid_value_bound (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1)
    (hc : cost m (defect p f) n x ≤ 1) (j : ℕ) (hj : j ≤ n) :
    -1 ≤ (bias univ (meanOn m p x)).eval (grid n j) ∧
    (bias univ (meanOn m p x)).eval (grid n j) ≤ 2 := by
  obtain ⟨h0,h1⟩ := grid_mem hj
  have he := gridError_bound (e := defect p f) (fun _ ↦ abs_nonneg _) hc hj
  unfold gridError at he
  have hd := fun s ↦ abs_le.mp (meanOn_error m p f x s)
  have hb := fun s ↦ meanOn_interval m hf x s
  have hlow := bias_mono (univ : Finset I) (f := fun _ ↦ 0)
    (g := fun s ↦ meanOn m p x s + meanOn m (defect p f) x s) h0 h1 (by
      intro s _
      linarith [(hd s).1, (hb s).1])
  have hupp := bias_mono (univ : Finset I) (f := meanOn m p x)
    (g := fun s ↦ 1 + meanOn m (defect p f) x s) h0 h1 (by
      intro s _
      linarith [(hd s).2, (hb s).2])
  rw [bias_const, eval_C, bias_add, eval_add] at hlow
  rw [bias_add, bias_const, eval_add, eval_C] at hupp
  constructor <;> linarith

omit [∀ a, Nonempty (V a)] in
lemma slope_comparison (m : Masks V I) (p f : Board V → ℝ) (x : Board V) :
    |(∑ i : I, (meanOn m p x {i} - p x)) - ∑ i : I, (meanOn m f x {i} - f x)| ≤
    slopeError m (defect p f) x := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i _
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add (meanOn_error _ _ _ _ _) le_rfl)

lemma shock_sum_eq (mf : Masks V I) (hf : ∀ a, f a = 0 ∨ f a = 1) (x : Board V) :
    (∑ i, shock mf f x i) = |∑ i : I, (meanOn mf f x {i} - f x)| := by
  have h01 : ∀ a, 0 ≤ f a ∧ f a ≤ 1 := fun a ↦ by rcases hf a with h|h <;> simp [h]
  unfold shock
  rcases hf x with hz|hz
  · have hn : ∀ i : I, 0 ≤ meanOn mf f x {i} - f x := fun i ↦ by
      rw [hz, sub_zero]
      exact (meanOn_interval mf h01 _ _).1
    rw [abs_of_nonneg (sum_nonneg (fun i _ ↦ hn i))]
    exact sum_congr rfl (fun i _ ↦ abs_of_nonneg (hn i))
  · have hn : ∀ i : I, meanOn mf f x {i} - f x ≤ 0 := fun i ↦ by
      rw [hz]
      exact sub_nonpos.mpr (meanOn_interval mf h01 _ _).2
    rw [abs_of_nonpos (sum_nonpos (fun i _ ↦ hn i)), ← sum_neg_distrib]
    exact sum_congr rfl (fun i _ ↦ abs_of_nonpos (hn i))

/-- A pointwise form of the resampling lemma. The nonnegative cost has small
mean by triangularity. The degree and overlap are needed only at this point. -/
theorem sum_shock_le {d l : ℕ} (hf : ∀ a, f a = 0 ∨ f a = 1)
    (hp : LocalSum V d p) (hn : 0 < d*l) (hl : Overlap m x l)
    (hc : cost m (defect p f) (d*l) x ≤ 1) :
    ∑ i : I, shock m f x i ≤ 6 * ((d*l : ℕ) : ℝ)^3 + 1 := by
  have h01 : ∀ a, 0 ≤ f a ∧ f a ≤ 1 := fun a ↦ by rcases hf a with h|h <;> simp [h]
  have hpol := endpoint_bound hn (hp.mean_degree hl univ) (grid_value_bound h01 hc)
  rw [coeff_one_bias, meanOn_empty] at hpol
  have herror : slopeError m (defect p f) x ≤ 1 :=
    (le_add_of_nonneg_left (sum_nonneg (gridError_nonneg m (e := defect p f)
      (fun _ ↦ abs_nonneg _) x))).trans hc
  rw [shock_sum_eq m hf]
  have hd := (slope_comparison m p f x).trans herror
  rw [abs_le] at hd hpol ⊢
  constructor <;> linarith

/-- Many tests, possibly with different masking rules, have a common good
assignment as soon as the sum of their error budgets is at most one. -/
theorem simultaneous_resampling {J : Type*} [Fintype J]
    (m : J → Masks V I) (f p : J → Board V → ℝ) (d l : J → ℕ)
    (hm : ∀ j, Triangular (m j)) (hf : ∀ j x, f j x = 0 ∨ f j x = 1)
    (hp : ∀ j, LocalSum V (d j) (p j)) (hn : ∀ j, 0 < d j * l j)
    (budget : ∑ j, (((d j * l j : ℕ) : ℝ) + 1 + 2 * Fintype.card I) *
        (𝔼 x, |p j x - f j x|) ≤ 1) :
    ∃ x : Board V, ∀ j, Overlap (m j) x (l j) →
      ∑ i : I, shock (m j) (f j) x i ≤ 6 * ((d j * l j : ℕ) : ℝ)^3 + 1 := by
  let b (j : J) := cost (m j) (defect (p j) (f j)) (d j * l j)
  have h : (𝔼 x, ∑ j, b j x) ≤ 1 := by
    rw [expect_sum_comm]
    simp only [b, fun j ↦ (hm j).cost_mean]
    exact budget
  obtain ⟨x, _, hx⟩ := exists_le_of_expect_le univ_nonempty h
  refine ⟨x, fun j hl ↦ sum_shock_le (hf j) (hp j) (hn j) hl ?_⟩
  exact (single_le_sum (f := fun k ↦ b k x) (fun k _ ↦ cost_nonneg (m k)
    (e := defect (p k) (f k)) (fun _ ↦ abs_nonneg _) _ _) (mem_univ j)).trans hx

end
end TruthMines.Results.BooleanOracle
