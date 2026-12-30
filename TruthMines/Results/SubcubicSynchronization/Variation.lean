module

public import TruthMines.Results.SubcubicSynchronization.Fibers

/-!
# From mean dispersion to a simultaneous estimate

The design controls a square by a second moment. To recover that
moment from the tangent gaps we have to pay a factor linear in the
largest load. The design itself bounds the load. Substitution gives
a linear inequality in the moment, which we can solve on a sufficiently
short quadratic time interval.
-/

@[expose] public section

open Finset TruthMines.Core.Automata

namespace TruthMines.Results.SubcubicSynchronization

variable {I : Type*} [Fintype I]

private lemma shift_moment {μ x : I → ℝ} (hm : ∀ i, 0 ≤ μ i) (hu : ∑ i, μ i = 1)
    (o : I) (ho : 1/2 ≤ μ o) (y : ℝ) :
    ∑ i, μ i * (x i - x o)^2 ≤ 6 * ∑ i, μ i * (x i - y)^2 := by
  let V := ∑ i, μ i * (x i - y)^2
  have he : μ o * (x o - y)^2 ≤ V :=
    single_le_sum (f := fun i => μ i * (x i - y)^2)
      (fun i _ => mul_nonneg (hm i) (sq_nonneg _)) (mem_univ _)
  have hl : (x o - y)^2 ≤ 2 * V := by
    linarith only [he, mul_le_mul_of_nonneg_right ho (sq_nonneg (x o - y))]
  calc
    _ ≤ ∑ i, (2 * (μ i * (x i - y)^2) + μ i * (2 * (x o - y)^2)) := by
      refine sum_le_sum fun i _ => ?_
      have h : (x i - x o)^2 ≤ 2 * (x i - y)^2 + 2 * (x o - y)^2 := by
        linarith only [sq_nonneg (x i + x o - 2*y)]
      linarith only [mul_le_mul_of_nonneg_left h (hm i)]
    _ ≤ _ := by
      rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hu]
      unfold V at hl
      linarith only [hl]

private lemma absorb {H R t Z : ℝ} (hH : 1 ≤ H) (hR : 0 ≤ R) (ht : 0 < t)
    (hZ : 0 ≤ Z) (hl : 400 * H^3 * R * t ≤ 1)
    (hb : Z ≤ t + 12 * ((2*H + 2*R*Z) * H^2 * t)) : Z ≤ 50 * H^3 * t := by
  have h₃ : 1 ≤ H^3 := one_le_pow₀ hH
  have h₂ : H^2 ≤ H^3 := by
    rw [pow_succ H 2]
    exact le_mul_of_one_le_right (sq_nonneg _) hH
  have he : 48 * H^2 * R * t ≤ 1 := by
    refine le_trans ?_ hl
    have h₀ : 0 < H := by linarith
    gcongr
    norm_num
  linarith only [hb, mul_le_mul_of_nonneg_right he hZ, mul_le_mul_of_nonneg_right h₃ ht.le]

private lemma moment {x μ : I → ℝ} (hx : ∀ i, 0 ≤ x i) (hm : ∀ i, 0 ≤ μ i)
    (hu : ∑ i, μ i = 1) (o : I) (ho : 1/2 ≤ μ o)
    {H R t y : ℝ} (hH : 1 ≤ H) (hR : 0 ≤ R) (ht : 0 < t)
    (he : ∑ i, μ i * x i = y) (hy : 1 + y ≤ H)
    (hl : 400 * H^3 * R * t ≤ 1) (hg : ∑ i, μ i * gap (x i) y ≤ t)
    (hd : ∀ i, (x i - x o)^2 ≤ 2*R*(t + 2 * ∑ j, μ j * (x j - x o)^2)) :
    t + 2 * ∑ j, μ j * (x j - x o)^2 ≤ 50 * H^3 * t := by
  let Z := t + 2 * ∑ j, μ j * (x j - x o)^2
  have hz : 0 ≤ Z := add_nonneg ht.le (mul_nonneg (by norm_num)
    (sum_nonneg fun j _ => mul_nonneg (hm j) (sq_nonneg _)))
  have hy₀ : 0 ≤ y := he ▸ sum_nonneg fun i _ => mul_nonneg (hm i) (hx i)
  have h₀ : x o ≤ 2*y := by
    have h : μ o * x o ≤ y := (single_le_sum (f := fun i => μ i * x i)
      (fun i _ => mul_nonneg (hm i) (hx i)) (mem_univ o)).trans he.le
    linarith only [h, mul_le_mul_of_nonneg_right ho (hx o)]
  have hH₀ : 0 < H := by linarith
  have hs : ∑ i, μ i * (x i - y)^2 ≤ (2*H + 2*R*Z) * H^2 * t := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hg (by positivity))
    rw [Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    have hi : 1 + x i ≤ 2*H + 2*R*Z := by
      have hh : (x i - x o)^2 ≤ 2*R*Z := hd i
      linarith only [hh, hy, h₀, sq_nonneg (x i - x o - 1/2)]
    have hi₀ := hx i
    have hi' : (1 + x i) * (1+y)^2 ≤ (2*H + 2*R*Z) * H^2 := by gcongr
    have heq : (1 + x i) * (1+y)^2 * gap (x i) y = (x i-y)^2 := by
      unfold gap
      field_simp
    rw [← heq, mul_left_comm (μ i)]
    exact mul_le_mul_of_nonneg_right hi' (mul_nonneg (hm i) (gap_nonneg (hx i)))
  refine absorb hH hR ht hz hl ?_
  unfold Z at hs
  linarith only [hs, shift_moment (x := x) hm hu o ho y]


variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
  {p : Q → ℝ} {k L : ℕ} {t ρ : ℝ} {P : Probe A p L ρ} {w : List α} {j : Q}

/-- Uniform estimate depending on the actual prefix length. -/
theorem Quiet.variation (H : Quiet P k t w j) (hp : ∀ x, 0 ≤ p x) (ht : 0 < t)
    (hρ : ρ * Fintype.card Q = t)
    (hl : 400 * (1 + 1000 * (k:ℝ))^3 * (Fintype.card Q * ((L:ℝ)+1)) * t ≤ 1)
    (v : List α) (hv : v.length ≤ L) :
    (A.pushMap (v ++ w) p j - A.pushMap w p j)^2 ≤
      100 * (1 + 1000 * (k:ℝ))^3 * Fintype.card Q * t * ((v.length:ℝ)+1) := by
  let x (i : Samples Q) := A.pushMap (P.word i ++ w) p j
  have hx (i) : 0 ≤ x i := A.pushMap_nonneg hp _ _
  have he : x none = A.pushMap w p j := by simp [x, P.nil]
  have hs : t + 2 * ∑ i, P.weight i * (x i - x none)^2 ≤
      50 * (1 + 1000 * (k:ℝ))^3 * t := by
    refine moment hx P.nonneg P.unit none P.heavy (by simp) (by positivity)
      ht (P.push_mix_eq w j).symm (by linarith only [H.upper]) hl H.low ?_
    intro i
    have hu := P.test _ (P.short i) w j
    rw [hρ] at hu
    rw [he]
    refine hu.trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · rw [← mul_assoc]
      have h := P.short i
      gcongr
    · exact add_nonneg ht.le (mul_nonneg (by norm_num)
        (sum_nonneg fun l _ => mul_nonneg (P.nonneg l) (sq_nonneg _)))
  rw [he] at hs
  have hu := P.test _ hv w j
  rw [hρ] at hu
  refine hu.trans ((mul_le_mul_of_nonneg_left hs (by positivity)).trans ?_)
  exact le_of_eq (by ring)

/-- The initial load, before any prefix, is also bounded above and
bounded away from zero. -/
theorem Quiet.load (H : Quiet P k t w j) (hp : ∀ x, 0 ≤ p x) (ht : 0 < t)
    (hρ : ρ * Fintype.card Q = t)
    (hl : 400 * (1 + 1000 * (k:ℝ))^3 * (Fintype.card Q * ((L:ℝ)+1)) * t ≤ 1) :
    1/2 < A.pushMap w p j ∧ A.pushMap w p j ≤ 1000 * k + 1/2 := by
  let x (i : Samples Q) := A.pushMap (P.word i ++ w) p j
  have h (i) : (x i - A.pushMap w p j)^2 ≤ 1/4 := by
    refine (H.variation hp ht hρ hl _ (P.short i)).trans ?_
    apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 4)
    rw [show (4 : ℝ) * (1/4) = 1 by norm_num]
    refine le_trans ?_ hl
    have hh := P.short i
    calc
      _ = 400 * (1+1000*(k:ℝ))^3 * (Fintype.card Q * (((P.word i).length:ℝ)+1)) * t :=
        by ring
      _ ≤ _ := by gcongr
  have hl' : A.pushMap w P.mix j ≤ A.pushMap w p j + 1/2 := by
    rw [P.push_mix_eq]
    have hb (i) : x i ≤ A.pushMap w p j + 1/2 := by
      nlinarith only [h i, sq_nonneg (x i - A.pushMap w p j - 1/2)]
    refine (sum_le_sum (s := univ) (fun i _ =>
      mul_le_mul_of_nonneg_left (hb i) (P.nonneg i))).trans ?_
    rw [← Finset.sum_mul, P.unit, one_mul]
  have hr' : A.pushMap w p j - 1/2 ≤ A.pushMap w P.mix j := by
    rw [P.push_mix_eq]
    have hb (i) : A.pushMap w p j - 1/2 ≤ x i := by
      nlinarith only [h i, sq_nonneg (x i - A.pushMap w p j + 1/2)]
    refine le_trans ?_ (sum_le_sum (s := univ) (fun i _ =>
      mul_le_mul_of_nonneg_left (hb i) (P.nonneg i)))
    rw [← Finset.sum_mul, P.unit, one_mul]
  constructor <;> linarith only [hl', hr', H.lower, H.upper]

end TruthMines.Results.SubcubicSynchronization
