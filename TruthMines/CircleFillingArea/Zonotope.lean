module

public import TruthMines.CircleFillingArea.Rectangles
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# The cost of the image of a zonotope

For rows in the Euclidean unit disk we will use a polygon inscribed in the
unit circle. Its half-edge vectors serve as the generators of a zonotope.
The sum of their unsigned pairwise determinants is at most `π / 4`.
-/

@[expose] public noncomputable section

open Real Finset

namespace TruthMines.CircleFillingArea.Rectangles

namespace Budget

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {B : Budget E} {u v : E} {d : ℝ}

private lemma append_nonzero (h : B.Pair u v d) (w : E) (x y : ℝ) (hx : x ≠ 0) :
    B.Pair (u + x • w) (v + y • w) (d + ‖w‖ * ‖x • v - y • u‖) := by
  have ha := ((h.shear (-(y / x))).add
    (B.product (x • w) (v + (-(y / x)) • u))).shear (y / x)
  have he : v + (-(y / x)) • u + (y / x) • (u + x • w) = v + y • w := by
    rw [smul_add, smul_smul, div_mul_cancel₀ _ hx, neg_smul]
    abel
  rw [he] at ha
  have hscale : x • v - y • u = x • (v + (-(y / x)) • u) := by
    rw [smul_add, smul_smul, mul_neg, mul_div_cancel₀ _ hx, neg_smul, sub_eq_add_neg]
  rw [hscale, norm_smul, mul_left_comm]
  rw [norm_smul, mul_assoc] at ha
  exact ha

lemma Pair.append (h : B.Pair u v d) (w : E) (x y : ℝ) :
    B.Pair (u + x • w) (v + y • w) (d + ‖w‖ * ‖x • v - y • u‖) := by
  by_cases hx : x = 0
  · subst x
    by_cases hy : y = 0
    · simpa [hy] using h
    · rw [norm_sub_rev]
      exact (append_nonzero h.swap w y 0 hy).swap
  · exact append_nonzero h w x y hx

lemma Pair.linear (h : B.Pair u v d) (x y a b : ℝ) :
    B.Pair (x • u + y • v) (a • u + b • v) (|x * b - y * a| * d) := by
  by_cases hx : x = 0
  · subst x
    have hh := ((h.swap.scale y).swap.scale a).swap
    by_cases hy : y = 0
    · simpa [hy] using B.product (0 : E) (a • u + b • v)
    have ht := hh.shear (b / y)
    rw [smul_smul, div_mul_cancel₀ _ hy] at ht
    simpa [abs_mul, mul_left_comm, mul_assoc] using ht
  have hz : B.Pair (x • u + y • v) v (|x| * d) := by
    simpa using ((h.scale x).swap.shear y).swap
  have hk := ((hz.swap.scale (b - a / x * y)).swap).shear (a / x)
  have he : (b - a / x * y) • v + (a / x) • (x • u + y • v) = a • u + b • v := by
    rw [smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ hx, sub_smul]
    abel
  have hm : (b - a / x * y) * x = x * b - y * a := by field_simp
  rw [he, ← mul_assoc, ← abs_mul, hm] at hk
  exact hk

private lemma minors_norm (w : ℕ → E) (hw : ∀ i, ‖w i‖ ≤ 1) (p q : ℕ → ℝ)
    (n : ℕ) (x y : ℝ) :
    ‖w n‖ * ‖x • (∑ i ∈ range n, q i • w i) - y • (∑ i ∈ range n, p i • w i)‖ ≤
      ∑ i ∈ range n, |p i * y - q i * x| := by
  refine (mul_le_of_le_one_left (norm_nonneg _) (hw n)).trans ?_
  rw [smul_sum, smul_sum, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ ?_)
  rw [smul_smul, smul_smul, ← sub_smul, norm_smul, Real.norm_eq_abs, mul_comm x,
    mul_comm y, abs_sub_comm]
  exact mul_le_of_le_one_right (abs_nonneg _) (hw i)

theorem minors (B : Budget E) (w : ℕ → E) (hw : ∀ i, ‖w i‖ ≤ 1) (p q : ℕ → ℝ)
    (n : ℕ) :
    B.Pair (∑ i ∈ range n, p i • w i) (∑ i ∈ range n, q i • w i)
      (∑ j ∈ range n, ∑ i ∈ range j, |p i * q j - q i * p j|) := by
  induction n with
  | zero => simpa using B.diagonal (0 : E)
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ (fun i ↦ q i • w i),
      sum_range_succ (fun j ↦ ∑ i ∈ range j, |p i * q j - q i * p j|)]
    exact (ih.append (w n) (p n) (q n)).mono (by gcongr; exact minors_norm w hw p q n _ _)

end Budget

/-- Half the increment of a scalar coordinate of the unit circle. -/
def chord (θ : ℕ → ℝ) (f : ℝ → ℝ) (i : ℕ) : ℝ :=
  (f (θ (i+1)) - f (θ i)) / 2

lemma sum_chord (θ : ℕ → ℝ) (f : ℝ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, chord θ f i = (f (θ n) - f (θ 0)) / 2 := by
  unfold chord
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [sum_range_sub (fun i ↦ f (θ i))]

private lemma cos_chord (a b : ℝ) :
    (cos b - cos a) / 2 = -sin ((a + b) / 2) * sin ((b - a) / 2) := by
  have hb := cos_add ((a + b) / 2) ((b - a) / 2)
  have ha := cos_sub ((a + b) / 2) ((b - a) / 2)
  rw [show (a + b) / 2 + (b - a) / 2 = b by ring] at hb
  rw [show (a + b) / 2 - (b - a) / 2 = a by ring] at ha
  rw [ha, hb]
  ring

private lemma sin_chord (a b : ℝ) :
    (sin b - sin a) / 2 = cos ((a + b) / 2) * sin ((b - a) / 2) := by
  have hb := sin_add ((a + b) / 2) ((b - a) / 2)
  have ha := sin_sub ((a + b) / 2) ((b - a) / 2)
  rw [show (a + b) / 2 + (b - a) / 2 = b by ring] at hb
  rw [show (a + b) / 2 - (b - a) / 2 = a by ring] at ha
  rw [ha, hb]
  ring

private lemma chord_sign {θ : ℕ → ℝ} {n i j : ℕ} (hm : Monotone θ)
    (h₀ : θ 0 = 0) (hn : θ n = π) (hi : i < j) (hj : j < n) :
    0 ≤ chord θ cos i * chord θ sin j - chord θ sin i * chord θ cos j := by
  have hi₀ := hm (Nat.zero_le i)
  have hij := hm (show i + 1 ≤ j from hi)
  have hii := hm (Nat.le_succ i)
  have hjj := hm (Nat.le_succ j)
  have hjn := hm (show j + 1 ≤ n from hj)
  have hw (r : ℝ) (hl : 0 ≤ r) (hu : r ≤ π) := sin_nonneg_of_nonneg_of_le_pi hl hu
  let a := (θ i + θ (i+1)) / 2
  let b := (θ j + θ (j+1)) / 2
  have ha := hw ((θ (i+1) - θ i) / 2) (by linarith) (by linarith)
  have hb := hw ((θ (j+1) - θ j) / 2) (by linarith) (by linarith)
  have hc := hw (b - a) (by unfold b a; linarith) (by unfold b a; linarith)
  unfold chord
  rw [cos_chord, sin_chord, sin_chord, cos_chord]
  convert mul_nonneg (mul_nonneg ha hb) hc using 1
  unfold b a
  rw [sin_sub ((θ j + θ (j+1)) / 2)]
  ring

private lemma chord_row (θ : ℕ → ℝ) (h₀ : θ 0 = 0) (j : ℕ) :
    (∑ i ∈ range j,
      (chord θ cos i * chord θ sin j - chord θ sin i * chord θ cos j)) =
        (sin (θ (j+1) - θ j) - (sin (θ (j+1)) - sin (θ j))) / 4 := by
  rw [sum_sub_distrib, ← sum_mul, ← sum_mul, sum_chord, sum_chord, h₀, cos_zero, sin_zero]
  unfold chord
  rw [sin_sub]
  ring

theorem chord_area {θ : ℕ → ℝ} {n : ℕ} (hm : Monotone θ) (h₀ : θ 0 = 0) (hn : θ n = π) :
    (∑ j ∈ range n, ∑ i ∈ range j,
      |chord θ cos i * chord θ sin j - chord θ sin i * chord θ cos j|) ≤ π / 4 := by
  calc
    _ ≤ ∑ j ∈ range n, ((θ (j+1) - θ j) - (sin (θ (j+1)) - sin (θ j))) / 4 := by
      refine sum_le_sum fun j hj ↦ ?_
      have he (i : ℕ) (hi : i ∈ range j) := abs_of_nonneg
        (chord_sign hm h₀ hn (mem_range.mp hi) (mem_range.mp hj))
      rw [sum_congr rfl he, chord_row θ h₀]
      gcongr
      exact Real.sin_le (sub_nonneg.mpr (hm (Nat.le_succ j)))
    _ = _ := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul]
      rw [sum_sub_distrib, sum_range_sub, sum_range_sub (fun i ↦ sin (θ i)), hn, h₀]
      simp

end TruthMines.CircleFillingArea.Rectangles
