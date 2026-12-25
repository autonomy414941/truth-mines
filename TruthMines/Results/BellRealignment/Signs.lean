module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Low-order coefficients of sparse responses

A dual exponential-moment argument controls the first sign coefficients by the
mean absolute response times a cutoff, up to an exponentially small error.
Applying it twice gives a bound for two independent sign vectors.
-/

@[expose] public section


noncomputable section
namespace TruthMines.Results.BellRealignment
open Finset Real
open scoped BigOperators

variable {A B : Type} [Fintype A] [Fintype B] {K : Type} [RCLike K]

def len (g : A → K) : ℝ := √(∑ i, ‖g i‖ ^ 2)

lemma len_nonneg (g : A → K) : 0 ≤ len g := sqrt_nonneg _

lemma len_sq (g : A → K) : len g ^ 2 = ∑ i, ‖g i‖ ^ 2 :=
  sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

lemma len_real (g : A → ℝ) : len g = √(∑ i, g i ^ 2) := by
  simp [len, Real.norm_eq_abs]

lemma len_euclid (g : A → K) : len g = ‖(WithLp.toLp 2 g : EuclideanSpace K A)‖ :=
  (EuclideanSpace.norm_eq _).symm

lemma len_expect_le (g : B → A → K) :
    len (fun i => 𝔼 b, g b i) ≤ 𝔼 b, len (g b) := by
  have he : (fun i => 𝔼 b, g b i) = 𝔼 b, g b := by ext i; rw [expect_apply]
  rw [he, len_euclid, expect, WithLp.toLp_smul, WithLp.toLp_sum, ← NNRat.cast_smul_eq_nnqsmul ℝ,
    norm_smul_of_nonneg (by positivity), expect, NNRat.smul_def]
  simp only [len_euclid]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact norm_sum_le _ _

lemma len_affine (g : A → ℝ) {t e : ℝ} (ht : 0 ≤ t) (he : 0 ≤ e) :
    len (fun i => t * g i + e) ≤ t * len g + (Fintype.card A : ℝ) * e := by
  have h : len (fun _ : A => e) ≤ (Fintype.card A : ℝ) * e := by
    rw [len_real, sum_const, card_univ, nsmul_eq_mul, sqrt_le_iff, mul_pow]
    refine ⟨by positivity, mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)⟩
    exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) _
  have hx : (fun i => t * g i + e) = t • g + (fun _ => e) := rfl
  rw [hx, len_euclid, WithLp.toLp_add, WithLp.toLp_smul]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, ← len_euclid, ← len_euclid]
  gcongr

lemma len_mono {g h : A → ℝ} (hg : ∀ i, 0 ≤ g i) (hgh : ∀ i, g i ≤ h i) :
    len g ≤ len h := by
  rw [len_real, len_real]
  exact sqrt_le_sqrt (sum_le_sum fun i _ => pow_le_pow_left₀ (hg i) (hgh i) _)

lemma avg_pair {M : Type} [AddCommMonoid M] [Module ℚ≥0 M] (f : A × B → M) :
    𝔼 p, f p = 𝔼 a, 𝔼 b, f (a,b) := by
  rw [← univ_product_univ, expect_product]

abbrev Signs (A : Type) := A → Bool

def bit (b : Bool) : ℝ := if b then 1 else -1

@[simp] lemma abs_bit (b : Bool) : |bit b| = 1 := by cases b <;> simp [bit]

variable [DecidableEq A]

lemma sign_exp (a : A → ℝ) (ha : ∑ i, a i ^ 2 = 1) :
    (𝔼 x : Signs A, exp (∑ i, a i * bit (x i))) ≤ exp (1/2) := by
  calc
    _ = ∏ i, cosh (a i) := by
      simp only [Fintype.expect_eq_sum_div_card, exp_sum, cosh_eq, prod_div_distrib,
        prod_const, card_univ, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
      rw [← Fintype.prod_sum (κ := fun _ : A => Bool)
        (fun i b => exp (a i * bit b))]
      simp [bit]
    _ ≤ ∏ i, exp (a i ^ 2 / 2) :=
      prod_le_prod₀ (fun _ _ => (cosh_pos _).le) (fun _ _ => cosh_le_exp_half_sq _)
    _ = _ := by rw [← exp_sum, ← sum_div, ha]

def error (t : ℝ) : ℝ := 2 * exp (1/2 - t)

lemma error_nonneg (t : ℝ) : 0 ≤ error t := by unfold error; positivity

private lemma truncate (s t u : ℝ) (hu : |u| ≤ 1) :
    s * u ≤ t * |u| + (exp s + exp (-s)) * exp (-t) := by
  have h : |s| - t ≤ (exp s + exp (-s)) * exp (-t) := by
    rw [add_mul, ← exp_add, ← exp_add]
    rcases le_total 0 s with hs | hs
    · rw [abs_of_nonneg hs]
      linarith [add_one_le_exp (s + -t), exp_pos (-s + -t)]
    · rw [abs_of_nonpos hs]
      linarith [add_one_le_exp (-s + -t), exp_pos (s + -t)]
  calc
    _ ≤ |s| * |u| := by rw [← abs_mul]; exact le_abs_self _
    _ ≤ (t + (exp s + exp (-s)) * exp (-t)) * |u| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ ≤ _ := by rw [add_mul]; exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity) hu)

def first (g : Signs A → ℝ) (i : A) := 𝔼 x, bit (x i) * g x

lemma first_bound (g : Signs A → ℝ) (hg : ∀ x, |g x| ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    len (first g) ≤ t * (𝔼 x, |g x|) + error t := by
  rcases (len_nonneg (first g)).eq_or_lt with he | hp
  · rw [← he]
    exact add_nonneg (mul_nonneg ht (expect_nonneg fun _ _ => abs_nonneg _)) (error_nonneg _)
  let a := fun i => first g i / len (first g)
  have ha : ∑ i, a i ^ 2 = 1 := by
    simp only [a, div_pow, ← sum_div]
    refine (div_eq_iff (by positivity : len (first g) ^ 2 ≠ 0)).2 ?_
    simp [len_sq, Real.norm_eq_abs]
  let S := fun x : Signs A => ∑ i, a i * bit (x i)
  have hS : len (first g) = 𝔼 x, S x * g x := by
    simp only [S, sum_mul, mul_assoc, expect_sum_comm, ← mul_expect]
    change _ = ∑ i, (first g i / len (first g)) * first g i
    simp only [div_mul_eq_mul_div, ← sum_div, ← sq]
    rw [eq_div_iff hp.ne', ← sq, len_sq]
    simp [Real.norm_eq_abs]
  have hneg : (𝔼 x, exp (-S x)) ≤ exp (1/2) := by
    simpa only [S, neg_mul, sum_neg_distrib] using
      sign_exp (fun i => -a i) (by simpa using ha)
  rw [hS]
  refine (expect_le_expect (s := univ) (fun x _ => truncate (S x) t (g x) (hg x))).trans ?_
  rw [expect_add_distrib, ← mul_expect, ← expect_mul, expect_add_distrib]
  have hpos : (𝔼 x, exp (S x)) ≤ exp (1/2) := sign_exp a ha
  unfold error
  rw [sub_eq_add_neg, exp_add]
  linarith [mul_le_mul_of_nonneg_right (add_le_add hpos hneg) (exp_pos (-t)).le]



def second (f : Signs A → Signs A → ℝ) (ij : A × A) : ℝ :=
  𝔼 x, 𝔼 y, bit (x ij.1) * bit (y ij.2) * f x y

lemma second_bound (f : Signs A → Signs A → ℝ)
    (hf : ∀ x y, 0 ≤ f x y) (hf' : ∀ x y, f x y ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    len (second f) ≤ t^2 * (𝔼 x, 𝔼 y, f x y) + (t + Fintype.card A) * error t := by
  let c := fun x => first (f x)
  let r := fun j => first (fun x => c x j)
  have hc (x : Signs A) (j : A) : |c x j| ≤ 1 := by
    refine (abs_expect_le _ _).trans (expect_le univ_nonempty ?_)
    intro y _
    simpa [abs_mul, abs_of_nonneg (hf x y)] using hf' x y
  have hr (j : A) := first_bound _ (fun x => hc x j) ht
  have hid : len (second f) = len (fun j => len (r j)) := by
    have e (i j : A) : second f (i,j) = r j i := by
      simp only [second, r, first, c, mul_expect, mul_assoc]
    simp only [len, Fintype.sum_prod_type, e, Real.norm_eq_abs, sq_abs,
      sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
    rw [sum_comm]
  have hmid : len (fun j => 𝔼 x, |c x j|) ≤ t * (𝔼 x, 𝔼 y, f x y) + error t := by
    refine (len_expect_le (fun x j => |c x j|)).trans ?_
    rw [mul_expect, ← Fintype.expect_const (ι := Signs A) (error t), ← expect_add_distrib]
    refine expect_le_expect fun x _ => ?_
    have h := first_bound (f x) (fun y => by rw [abs_of_nonneg (hf x y)]; exact hf' x y) ht
    simpa [len_real, c, abs_of_nonneg (hf x _)] using h
  rw [hid]
  refine (len_mono (fun _ => len_nonneg _) hr).trans ?_
  refine (len_affine _ ht (error_nonneg t)).trans ?_
  linarith [mul_le_mul_of_nonneg_left hmid ht]

end TruthMines.Results.BellRealignment
