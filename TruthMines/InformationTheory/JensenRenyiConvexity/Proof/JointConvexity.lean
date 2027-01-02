module

public import TruthMines.InformationTheory.JensenRenyiConvexity.Statement
import TruthMines.InformationTheory.JensenRenyiConvexity.Proof.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Algebra.BigOperators.Field

/-!
# Joint convexity of the classical Jensen–Rényi entropy difference

Theorem 1 of `experiments/jensen-renyi-convexity/README.md` for classical distributions: on an
alphabet with at least three symbols and for `α > 0`, the equal-weight entropy difference `J_α` is
jointly convex on pairs of probability vectors exactly when `α = 1`.

* At `α = 1`, `J_1(p, q) = ½ D(p ‖ m) + ½ D(q ‖ m)` with `m = (p + q) / 2`, and each term is jointly
  convex by the log-sum inequality (`jensenRenyi_one_convexOn`, valid on every alphabet).
* For `0 < α < 1`, averaging `(e_a, e_b)` and `(e_a, e_c)` with equal weights raises the value from
  `log 2` to `log 2 + L_{1-α}(2)`. The first argument stays fixed, and the averaged pair beats every
  pair of point masses, contradicting the maximum claim of Ben Hamza and Krim.
* For `α > 1`, averaging `(e_a, e_b)` with weight `2/3` and `(e_c, e_c)` with weight `1/3` gives
  `log 3 - H_α(2/3, 1/3) > ⅔ log 2`, the average input value.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.InformationTheory.JensenRenyiConvexity

open Real Finset

variable {ι : Type*} [Fintype ι]

/-! ### Order one -/

/-- The coordinate summand `negMulLog ((p + q) / 2) - (negMulLog p + negMulLog q) / 2` of `J_1`. -/
noncomputable def shannonGap (p q : ℝ) : ℝ :=
  negMulLog ((p + q) / 2) - (negMulLog p + negMulLog q) / 2

lemma jensenRenyi_one_eq (p q : ι → ℝ) :
    jensenRenyi 1 p q = ∑ i, shannonGap (p i) (q i) := by
  simp only [jensenRenyi, renyiEntropy, shannonGap, ↓reduceIte]
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib]

lemma mul_log_div_eq {m : ℝ} (hm : m ≠ 0) (x : ℝ) :
    x * log (x / m) = x * log x - x * log m := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [log_div hx hm]
    ring

/-- Each coordinate of `J_1` is half the sum of the relative-entropy terms against the midpoint. -/
lemma shannonGap_eq {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    shannonGap p q = (p * log (p / ((p + q) / 2)) + q * log (q / ((p + q) / 2))) / 2 := by
  rcases eq_or_lt_of_le (add_nonneg hp hq) with h | h
  · have hp0 : p = 0 := by linarith
    have hq0 : q = 0 := by linarith
    subst hp0
    subst hq0
    simp [shannonGap]
  · have hm : (p + q) / 2 ≠ 0 := by positivity
    rw [mul_log_div_eq hm, mul_log_div_eq hm]
    simp only [shannonGap, negMulLog]
    ring

/-- The two-term log-sum inequality for positive denominators. -/
lemma logSum_two_of_pos {x₁ x₂ y₁ y₂ : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hy₁ : 0 < y₁)
    (hy₂ : 0 < y₂) :
    (x₁ + x₂) * log ((x₁ + x₂) / (y₁ + y₂)) ≤ x₁ * log (x₁ / y₁) + x₂ * log (x₂ / y₂) := by
  have hY : 0 < y₁ + y₂ := add_pos hy₁ hy₂
  have hy₁' := hy₁.ne'
  have hy₂' := hy₂.ne'
  have hY' := hY.ne'
  have h := Real.convexOn_mul_log.2 (Set.mem_Ici.mpr (div_nonneg hx₁ hy₁.le))
    (Set.mem_Ici.mpr (div_nonneg hx₂ hy₂.le)) (div_nonneg hy₁.le hY.le) (div_nonneg hy₂.le hY.le)
    (by rw [← add_div, div_self hY'])
  simp only [smul_eq_mul] at h
  have hu : y₁ / (y₁ + y₂) * (x₁ / y₁) + y₂ / (y₁ + y₂) * (x₂ / y₂) =
      (x₁ + x₂) / (y₁ + y₂) := by
    field_simp
  rw [hu] at h
  set L := log ((x₁ + x₂) / (y₁ + y₂))
  set L₁ := log (x₁ / y₁)
  set L₂ := log (x₂ / y₂)
  have h2 := mul_le_mul_of_nonneg_left h hY.le
  have e1 : (y₁ + y₂) * ((x₁ + x₂) / (y₁ + y₂) * L) = (x₁ + x₂) * L := by
    field_simp
  have e2 : (y₁ + y₂) * (y₁ / (y₁ + y₂) * (x₁ / y₁ * L₁) + y₂ / (y₁ + y₂) * (x₂ / y₂ * L₂)) =
      x₁ * L₁ + x₂ * L₂ := by
    field_simp
  linarith

/-- The two-term log-sum inequality when each numerator is at most twice its denominator. -/
lemma logSum_two {x₁ x₂ y₁ y₂ : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (h₁ : x₁ ≤ 2 * y₁)
    (h₂ : x₂ ≤ 2 * y₂) :
    (x₁ + x₂) * log ((x₁ + x₂) / (y₁ + y₂)) ≤ x₁ * log (x₁ / y₁) + x₂ * log (x₂ / y₂) := by
  rcases eq_or_lt_of_le (show 0 ≤ y₁ by linarith) with hy₁ | hy₁
  · have hx : x₁ = 0 := by linarith
    subst hx
    subst hy₁
    simp
  rcases eq_or_lt_of_le (show 0 ≤ y₂ by linarith) with hy₂ | hy₂
  · have hx : x₂ = 0 := by linarith
    subst hx
    subst hy₂
    simp
  exact logSum_two_of_pos hx₁ hx₂ hy₁ hy₂

/-- Joint convexity of `x log (x / y)` on the cone `0 ≤ x ≤ 2 y`. -/
lemma relEntropyTerm_convex {x₁ x₂ y₁ y₂ a b : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂)
    (h₁ : x₁ ≤ 2 * y₁) (h₂ : x₂ ≤ 2 * y₂) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a * x₁ + b * x₂) * log ((a * x₁ + b * x₂) / (a * y₁ + b * y₂)) ≤
      a * (x₁ * log (x₁ / y₁)) + b * (x₂ * log (x₂ / y₂)) := by
  have hom : ∀ {c x y : ℝ}, 0 ≤ c → c * x * log (c * x / (c * y)) = c * (x * log (x / y)) := by
    intro c x y hc
    rcases eq_or_lt_of_le hc with rfl | hc
    · simp
    · rw [mul_div_mul_left _ _ hc.ne']
      ring
  rw [← hom ha, ← hom hb]
  exact logSum_two (mul_nonneg ha hx₁) (mul_nonneg hb hx₂) (by nlinarith) (by nlinarith)

lemma shannonGap_convex {p₁ q₁ p₂ q₂ a b : ℝ} (hp₁ : 0 ≤ p₁) (hq₁ : 0 ≤ q₁) (hp₂ : 0 ≤ p₂)
    (hq₂ : 0 ≤ q₂) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    shannonGap (a * p₁ + b * p₂) (a * q₁ + b * q₂) ≤
      a * shannonGap p₁ q₁ + b * shannonGap p₂ q₂ := by
  rw [shannonGap_eq (add_nonneg (mul_nonneg ha hp₁) (mul_nonneg hb hp₂))
      (add_nonneg (mul_nonneg ha hq₁) (mul_nonneg hb hq₂)), shannonGap_eq hp₁ hq₁,
    shannonGap_eq hp₂ hq₂]
  have hm : (a * p₁ + b * p₂ + (a * q₁ + b * q₂)) / 2 =
      a * ((p₁ + q₁) / 2) + b * ((p₂ + q₂) / 2) := by ring
  rw [hm]
  have k₁ := relEntropyTerm_convex (y₁ := (p₁ + q₁) / 2) (y₂ := (p₂ + q₂) / 2) hp₁ hp₂
    (by linarith) (by linarith) ha hb
  have k₂ := relEntropyTerm_convex (y₁ := (p₁ + q₁) / 2) (y₂ := (p₂ + q₂) / 2) hq₁ hq₂
    (by linarith) (by linarith) ha hb
  linarith

/-- **Order one.** `J_1` is jointly convex on pairs of probability vectors, on every alphabet. -/
theorem jensenRenyi_one_convexOn :
    ConvexOn ℝ (ProbVec ι ×ˢ ProbVec ι) (fun x => jensenRenyi 1 x.1 x.2) := by
  refine ⟨convex_probVec.prod convex_probVec, ?_⟩
  rintro ⟨p₁, q₁⟩ ⟨hp₁, hq₁⟩ ⟨p₂, q₂⟩ ⟨hp₂, hq₂⟩ a b ha hb -
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, jensenRenyi_one_eq, Pi.add_apply,
    Pi.smul_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ =>
    shannonGap_convex (hp₁.1 i) (hq₁.1 i) (hp₂.1 i) (hq₂.1 i) ha hb

/-! ### Below order one -/

section Witnesses

variable [DecidableEq ι]

omit [Fintype ι] in
lemma uniformOn_pair_eq {b c : ι} (hbc : b ≠ c) :
    (1 / 2 : ℝ) • uniformOn {b} + (1 / 2 : ℝ) • uniformOn {c} = uniformOn ({b, c} : Finset ι) := by
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, uniformOn, Finset.mem_singleton,
    Finset.mem_insert, Finset.card_singleton, Finset.card_pair hbc]
  by_cases hb : i = b
  · norm_num [hb, hbc]
  · by_cases hc : i = c
    · norm_num [hc, hbc.symm]
    · simp [hb, hc]

/-- Two distinct point masses have value `log 2` for every order `α > 0`, `α ≠ 1`. -/
lemma jensenRenyi_point_point {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) {a b : ι} (hab : a ≠ b) :
    jensenRenyi α (uniformOn {a}) (uniformOn {b}) = log 2 := by
  rw [jensenRenyi_point_uniform hα0 hα1 (by simpa using hab) (Finset.singleton_nonempty b)]
  simp

/-- Below order one, a point mass against the uniform distribution on two other symbols has value
`log 2 + L_{1-α}(2) > log 2`. -/
lemma log_two_lt_jensenRenyi_point_pair {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {a b c : ι}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    log 2 < jensenRenyi α (uniformOn {a}) (uniformOn {b, c}) := by
  rw [jensenRenyi_point_uniform hα0 hα1.ne (by simp [hab, hac]) (Finset.insert_nonempty _ _),
    Finset.card_pair hbc, Nat.cast_ofNat]
  have hb : 0 < 1 - α := by linarith
  have hl : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hc : 0 < log (cosh ((1 - α) / 2 * log 2)) :=
    log_pos (one_lt_cosh.mpr (mul_pos (div_pos hb two_pos) hl).ne')
  have := div_pos hc hb
  linarith

end Witnesses

/-- **Below order one, joint convexity fails** on every alphabet with at least three symbols. -/
theorem not_convexOn_jensenRenyi_of_lt_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hι : 3 ≤ Fintype.card ι) :
    ¬ ConvexOn ℝ (ProbVec ι ×ˢ ProbVec ι) (fun x => jensenRenyi α x.1 x.2) := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.mp hι
  intro h
  have ea := uniformOn_mem (Finset.singleton_nonempty a)
  have eb := uniformOn_mem (Finset.singleton_nonempty b)
  have ec := uniformOn_mem (Finset.singleton_nonempty c)
  have key := h.2 (show (uniformOn {a}, uniformOn {b}) ∈ ProbVec ι ×ˢ ProbVec ι from ⟨ea, eb⟩)
    (show (uniformOn {a}, uniformOn {c}) ∈ ProbVec ι ×ˢ ProbVec ι from ⟨ea, ec⟩)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at key
  rw [uniformOn_pair_eq hbc, ← add_smul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul,
    jensenRenyi_point_point hα0 hα1.ne hab, jensenRenyi_point_point hα0 hα1.ne hac] at key
  have := log_two_lt_jensenRenyi_point_pair hα0 hα1 hab hac hbc
  linarith

/-- Below order one, convexity fails already with the first argument fixed at a point mass. -/
theorem exists_not_convexOn_jensenRenyi_fixed_left {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hι : 3 ≤ Fintype.card ι) :
    ∃ p ∈ ProbVec ι, ¬ ConvexOn ℝ (ProbVec ι) (fun q => jensenRenyi α p q) := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.mp hι
  refine ⟨uniformOn {a}, uniformOn_mem (Finset.singleton_nonempty a), fun h => ?_⟩
  have key := h.2 (uniformOn_mem (Finset.singleton_nonempty b))
    (uniformOn_mem (Finset.singleton_nonempty c))
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at key
  rw [uniformOn_pair_eq hbc, jensenRenyi_point_point hα0 hα1.ne hab,
    jensenRenyi_point_point hα0 hα1.ne hac] at key
  have := log_two_lt_jensenRenyi_point_pair hα0 hα1 hab hac hbc
  linarith

/-- Below order one, the maximum of `J_α` is not attained at point masses: some pair of
probability vectors strictly exceeds `J_α` of every pair of point masses (refuting Proposition 2
of Ben Hamza–Krim and of He–Ben Hamza–Krim for two inputs with equal weights). -/
theorem exists_gt_jensenRenyi_point_masses [DecidableEq ι] {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hι : 3 ≤ Fintype.card ι) :
    ∃ p ∈ ProbVec ι, ∃ q ∈ ProbVec ι, ∀ i j : ι,
      jensenRenyi α (uniformOn {i}) (uniformOn {j}) < jensenRenyi α p q := by
  obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.mp hι
  refine ⟨uniformOn {a}, uniformOn_mem (Finset.singleton_nonempty a), uniformOn {b, c},
    uniformOn_mem (Finset.insert_nonempty _ _), fun i j => ?_⟩
  have hgt := log_two_lt_jensenRenyi_point_pair hα0 hα1 hab hac hbc
  have hl : 0 < log (2 : ℝ) := log_pos (by norm_num)
  rcases eq_or_ne i j with rfl | hij
  · rw [jensenRenyi_self]
    linarith
  · rw [jensenRenyi_point_point hα0 hα1.ne hij]
    exact hgt

/-! ### Above order one -/

section ThreePoint

variable [DecidableEq ι]

/-- The vector with entries `x, y, z` at the symbols `a, b, c` and zero elsewhere. -/
noncomputable def threePoint (a b c : ι) (x y z : ℝ) : ι → ℝ :=
  fun i => (if i = a then x else 0) + (if i = b then y else 0) + (if i = c then z else 0)

variable {a b c : ι}

omit [Fintype ι] in
lemma threePoint_combo (s t x y z x' y' z' : ℝ) :
    s • threePoint a b c x y z + t • threePoint a b c x' y' z' =
      threePoint a b c (s * x + t * x') (s * y + t * y') (s * z + t * z') := by
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, threePoint]
  split_ifs <;> ring

omit [Fintype ι] in
lemma threePoint_midpoint (x y z x' y' z' : ℝ) :
    (fun i => (threePoint a b c x y z i + threePoint a b c x' y' z' i) / 2) =
      threePoint a b c ((x + x') / 2) ((y + y') / 2) ((z + z') / 2) := by
  funext i
  simp only [threePoint]
  split_ifs <;> ring

lemma sum_threePoint (x y z : ℝ) : ∑ i, threePoint a b c x y z i = x + y + z := by
  simp [threePoint, Finset.sum_add_distrib]

lemma threePoint_mem {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (h : x + y + z = 1) :
    threePoint a b c x y z ∈ ProbVec ι := by
  refine ⟨fun i => ?_, by rw [sum_threePoint, h]⟩
  simp only [threePoint]
  split_ifs <;> linarith

lemma powerSum_threePoint {α : ℝ} (hα : α ≠ 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (x y z : ℝ) : ∑ i, threePoint a b c x y z i ^ α = x ^ α + y ^ α + z ^ α := by
  have h : ∀ i, threePoint a b c x y z i ^ α = (if i = a then x ^ α else 0) +
      (if i = b then y ^ α else 0) + (if i = c then z ^ α else 0) := by
    intro i
    by_cases ha : i = a
    · subst ha
      simp [threePoint, hab, hac]
    · by_cases hb : i = b
      · subst hb
        simp [threePoint, ha, hbc]
      · by_cases hc : i = c
        · subst hc
          simp [threePoint, ha, hb]
        · simp [threePoint, ha, hb, hc, zero_rpow hα]
  simp [h, Finset.sum_add_distrib]

lemma renyiEntropy_threePoint {α : ℝ} (hα0 : α ≠ 0) (hα1 : α ≠ 1) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (x y z : ℝ) :
    renyiEntropy α (threePoint a b c x y z) = log (x ^ α + y ^ α + z ^ α) / (1 - α) := by
  rw [renyiEntropy_of_ne_one hα1, powerSum_threePoint hα0 hab hac hbc]

end ThreePoint

/-- **Above order one, joint convexity fails** on every alphabet with at least three symbols. -/
theorem not_convexOn_jensenRenyi_of_one_lt {α : ℝ} (hα1 : 1 < α) (hι : 3 ≤ Fintype.card ι) :
    ¬ ConvexOn ℝ (ProbVec ι ×ˢ ProbVec ι) (fun x => jensenRenyi α x.1 x.2) := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.mp hι
  have hα0 : α ≠ 0 := by positivity
  have hne : α ≠ 1 := hα1.ne'
  have h1 : 1 - α ≠ 0 := sub_ne_zero.mpr hne.symm
  have H := renyiEntropy_threePoint hα0 hne hab hac hbc
  -- the input values
  have hJ₁ : jensenRenyi α (threePoint a b c 1 0 0) (threePoint a b c 0 1 0) = log 2 := by
    have hm : (fun i => (threePoint a b c 1 0 0 i + threePoint a b c 0 1 0 i) / 2) =
        threePoint a b c (1 / 2) (1 / 2) 0 := by
      rw [threePoint_midpoint]
      norm_num
    rw [jensenRenyi, hm, H, H, H]
    simp only [zero_rpow hα0, one_rpow, add_zero, zero_add, log_one, zero_div, sub_zero]
    have h2 : (1 / 2 : ℝ) ^ α + (1 / 2) ^ α = 2 ^ (1 - α) := by
      rw [rpow_sub two_pos, rpow_one, div_rpow zero_le_one zero_le_two, one_rpow]
      ring
    rw [h2, log_rpow two_pos]
    field_simp
  -- the averaged pair
  have hP : (2 / 3 : ℝ) • threePoint a b c 1 0 0 + (1 / 3 : ℝ) • threePoint a b c 0 0 1 =
      threePoint a b c (2 / 3) 0 (1 / 3) := by
    rw [threePoint_combo]
    norm_num
  have hQ : (2 / 3 : ℝ) • threePoint a b c 0 1 0 + (1 / 3 : ℝ) • threePoint a b c 0 0 1 =
      threePoint a b c 0 (2 / 3) (1 / 3) := by
    rw [threePoint_combo]
    norm_num
  set F := log ((2 / 3 : ℝ) ^ α + (1 / 3) ^ α) with hF
  have hJ₂ : jensenRenyi α (threePoint a b c (2 / 3) 0 (1 / 3))
      (threePoint a b c 0 (2 / 3) (1 / 3)) = log 3 - F / (1 - α) := by
    have hm : (fun i => (threePoint a b c (2 / 3) 0 (1 / 3) i +
        threePoint a b c 0 (2 / 3) (1 / 3) i) / 2) = threePoint a b c (1 / 3) (1 / 3) (1 / 3) := by
      rw [threePoint_midpoint]
      norm_num
    rw [jensenRenyi, hm, H, H, H]
    simp only [zero_rpow hα0, add_zero, zero_add]
    have h3 : (1 / 3 : ℝ) ^ α + (1 / 3) ^ α + (1 / 3) ^ α = 3 ^ (1 - α) := by
      rw [rpow_sub (by norm_num : (0 : ℝ) < 3), rpow_one, div_rpow zero_le_one (by norm_num),
        one_rpow]
      ring
    rw [h3, log_rpow (by norm_num : (0 : ℝ) < 3), ← hF]
    field_simp
    ring
  -- convexity would bound the averaged value by `⅔ log 2`
  have mem := fun {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (h : x + y + z = 1) =>
    threePoint_mem (a := a) (b := b) (c := c) hx hy hz h
  intro h
  have key := h.2
    (show (threePoint a b c 1 0 0, threePoint a b c 0 1 0) ∈ ProbVec ι ×ˢ ProbVec ι from
      ⟨mem zero_le_one le_rfl le_rfl (by norm_num), mem le_rfl zero_le_one le_rfl (by norm_num)⟩)
    (show (threePoint a b c 0 0 1, threePoint a b c 0 0 1) ∈ ProbVec ι ×ˢ ProbVec ι from
      ⟨mem le_rfl le_rfl zero_le_one (by norm_num), mem le_rfl le_rfl zero_le_one (by norm_num)⟩)
    (show (0 : ℝ) ≤ 2 / 3 by norm_num) (show (0 : ℝ) ≤ 1 / 3 by norm_num) (by norm_num)
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at key
  rw [hP, hQ, hJ₁, jensenRenyi_self, hJ₂] at key
  have hneg : 1 - α < 0 := by linarith
  have hkey : F ≤ (log 3 - 2 / 3 * log 2) * (1 - α) := by
    rw [← le_div_iff_of_neg hneg]
    linarith
  -- strict concavity of `log` at `(2/3)^(α-1) ≠ (1/3)^(α-1)` gives the opposite strict bound
  have hu : (0 : ℝ) < (2 / 3) ^ (α - 1) := by positivity
  have hv : (0 : ℝ) < (1 / 3) ^ (α - 1) := by positivity
  have huv : (1 / 3 : ℝ) ^ (α - 1) < (2 / 3) ^ (α - 1) :=
    rpow_lt_rpow (by norm_num) (by norm_num) (by linarith)
  have hs := strictConcaveOn_log_Ioi.2 (Set.mem_Ioi.mpr hu) (Set.mem_Ioi.mpr hv) huv.ne'
    (show (0 : ℝ) < 2 / 3 by norm_num) (show (0 : ℝ) < 1 / 3 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hs
  have e₁ : (2 / 3 : ℝ) * (2 / 3) ^ (α - 1) = (2 / 3) ^ α := by
    rw [rpow_sub_one (by norm_num)]
    field_simp
  have e₂ : (1 / 3 : ℝ) * (1 / 3) ^ (α - 1) = (1 / 3) ^ α := by
    rw [rpow_sub_one (by norm_num)]
    field_simp
  rw [e₁, e₂, ← hF, log_rpow (by norm_num), log_rpow (by norm_num),
    log_div (by norm_num) (by norm_num), log_div (by norm_num) (by norm_num), log_one] at hs
  nlinarith

/-- **Theorem 1 (classical).** For `α > 0` on an alphabet with at least three symbols, the
Jensen–Rényi entropy difference `J_α` is jointly convex on pairs of probability vectors if and
only if `α = 1`. -/
theorem jensenRenyi_convexOn_iff {α : ℝ} (hα : 0 < α) (hι : 3 ≤ Fintype.card ι) :
    ConvexOn ℝ (ProbVec ι ×ˢ ProbVec ι) (fun x => jensenRenyi α x.1 x.2) ↔ α = 1 := by
  constructor
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact not_convexOn_jensenRenyi_of_lt_one hα hlt hι h
    · exact not_convexOn_jensenRenyi_of_one_lt hgt hι h
  · rintro rfl
    exact jensenRenyi_one_convexOn

end TruthMines.InformationTheory.JensenRenyiConvexity
