module

public import TruthMines.Results.SphericalSlicing.Homogeneous

/-!
# Even and odd components of a dual test
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalSlicing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "η" => NormedSpace.normalize

omit [InnerProductSpace ℝ E] in
lemma unit_test_lip (f : Tests E) (x y : E) : |f.val x - f.val y| ≤ ‖x-y‖ :=
  (unit_lipschitz_iff _).mp f.property.2 x y

lemma normalize_le (g : E) : ‖η g‖ ≤ 1 := by
  by_cases hg : g = 0
  · simp [hg]
  · exact (NormedSpace.norm_normalize hg).le

lemma extended_test {p : E → ℝ} (hb : ∀ x, ‖x‖ = 1 → |p x| ≤ 1)
    (hl : ∀ x y, ‖x‖ = 1 → ‖y‖ = 1 → |p x - p y| ≤ 2 * ‖x-y‖)
    (ho : ∀ x, p (-x) = -p x) : OddTest (extendUnit p) where
  bound x := by simpa using extend_bound hb x
  lip x y := by convert extend_lip (by norm_num : (0:ℝ) ≤ 2) hb hl x y using 2; norm_num
  hom := extend_hom ho

def oddPart (f : Tests E) (x : E) := (f.val x - f.val (-x)) / 2

def evenPart (f : Tests E) (x : E) := (f.val x + f.val (-x)) / 2

def twist (f : Tests E) (g x : E) := ⟪x,η g⟫ * evenPart f x

variable (f : Tests E)

omit [InnerProductSpace ℝ E] in
lemma parts_sum (x : E) : oddPart f x + evenPart f x = f.val x := by
  unfold oddPart evenPart
  ring

omit [InnerProductSpace ℝ E] in
lemma even_bound (x : E) : |evenPart f x| ≤ ‖x‖ := by
  have hn := test_bound f (-x)
  rw [norm_neg] at hn
  rw [evenPart, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2), div_le_iff₀ (by norm_num)]
  linarith [abs_add_le (f.val x) (f.val (-x)), test_bound f x]

omit [InnerProductSpace ℝ E] in
lemma odd_bound (x : E) : |oddPart f x| ≤ ‖x‖ := by
  have hn := test_bound f (-x)
  rw [norm_neg] at hn
  rw [oddPart, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2), div_le_iff₀ (by norm_num)]
  linarith [abs_sub (f.val x) (f.val (-x)), test_bound f x]

omit [InnerProductSpace ℝ E] in
lemma even_lip (x y : E) : |evenPart f x - evenPart f y| ≤ ‖x-y‖ := by
  have h := unit_test_lip f (-x) (-y)
  rw [neg_sub_neg, norm_sub_rev] at h
  rw [evenPart, evenPart, ← sub_div, add_sub_add_comm, abs_div, abs_of_pos (by norm_num :
    (0:ℝ) < 2), div_le_iff₀ (by norm_num)]
  exact (abs_add_le ..).trans (by linarith [unit_test_lip f x y])

lemma odd_test : OddTest (extendUnit (oddPart f)) := by
  refine extended_test (fun x hx => (odd_bound f x).trans hx.le) (fun x y _ _ => ?_)
    (by intro x; simp only [oddPart, neg_neg]; ring)
  have h := unit_test_lip f (-x) (-y)
  rw [neg_sub_neg, norm_sub_rev] at h
  rw [oddPart, oddPart, ← sub_div, sub_sub_sub_comm, abs_div,
    abs_of_pos (by norm_num : (0:ℝ) < 2), div_le_iff₀ (by norm_num)]
  exact (abs_sub ..).trans (by linarith [unit_test_lip f x y, norm_nonneg (x-y)])

lemma twist_test (g : E) : OddTest (extendUnit (twist f g)) := by
  have hi (x : E) : |⟪x,η g⟫| ≤ ‖x‖ :=
    (abs_real_inner_le_norm ..).trans (mul_le_of_le_one_right (norm_nonneg _) (normalize_le g))
  apply extended_test
  · intro x hx
    rw [twist, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) ((even_bound f _).trans hx.le)).trans
      ((hi x).trans hx.le)
  · intro x y hx hy
    rw [twist, twist, show ∀ a b c d : ℝ, a*b-c*d = a*(b-d) + (a-c)*d by intros; ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_mul, ← inner_sub_left, two_mul]
    exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) ((hi x).trans hx.le)).trans
      (even_lip f x y)) ((mul_le_of_le_one_right (abs_nonneg _)
        ((even_bound f _).trans hy.le)).trans (hi _))
  · intro x
    simp only [twist, evenPart, inner_neg_left, neg_neg, neg_mul, add_comm]

lemma twist_product (g : E) (x : sphere (0:E) 1) :
    ‖g‖ * (hemi g x * extendUnit (twist f g) x) = |⟪(x:E),g⟫| * evenPart f x := by
  rw [extend_unit _ (by simp), hemi, twist]
  rw [show ∀ a b c d : ℝ, a*(b*(c*d)) = b*(a*c)*d by intros; ring,
    ← real_inner_smul_right, NormedSpace.norm_smul_normalize, sign_mul_eq_abs]

end TruthMines.SphericalSlicing
