module

public import TruthMines.Results.Witsenhausen.Problem
import Mathlib.MeasureTheory.Function.Floor

/-!
# Shifted lattice policies

Use the same nearest-point rule at both stages. The second-stage error
then depends only on the observation noise. For the first-stage cost we
average over a finite set of shifts. A cubic primitive sums the rounding
errors, including the step that crosses the boundary of a cell.
-/

@[expose] public section

noncomputable section

open MeasureTheory Finset

namespace TruthMines.Results.Witsenhausen

def snap (D x : ℝ) : ℝ := D * (⌊x / D + 1/2⌋ : ℝ)

/-- The policy with reconstruction alphabet Dℤ − t. -/
def lattice (D t x : ℝ) : ℝ := snap D (x+t) - t

lemma snap_measurable (D : ℝ) : Measurable (snap D) := by
  unfold snap
  fun_prop

lemma lattice_measurable (D t : ℝ) : Measurable (lattice D t) :=
  ((snap_measurable D).comp (measurable_id.add_const t)).sub_const t

lemma cell {D : ℝ} (hd : 0 < D) (x : ℝ) :
    -D/2 ≤ x - snap D x ∧ x - snap D x < D/2 := by
  have ha := mul_le_mul_of_nonneg_left (Int.floor_le (x / D + 1/2)) hd.le
  have hb := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (x / D + 1/2)) hd
  rw [mul_add, mul_div_cancel₀ _ hd.ne'] at ha hb
  unfold snap
  constructor <;> linarith

lemma snap_zero {D x : ℝ} (hd : 0 < D) (hx : |x| < D/2) : snap D x = 0 := by
  have h : ⌊x / D + 1/2⌋ = 0 := by
    obtain ⟨hl, hr⟩ := abs_lt.mp hx
    rw [Int.floor_eq_iff, Int.cast_zero]
    constructor
    · have h1 : -1/2 ≤ x / D := (le_div_iff₀ hd).mpr (by linarith)
      linarith
    · have h1 : x / D < 1/2 := (div_lt_iff₀ hd).mpr (by linarith)
      linarith
  rw [snap, h, Int.cast_zero, mul_zero]

private lemma snap_add {D : ℝ} (hd : 0 < D) (x : ℝ) (i : ℤ) :
    snap D (x + D * i) = snap D x + D * i := by
  have he : (x + D * i) / D + 1/2 = x / D + 1/2 + i := by field_simp; ring
  unfold snap
  rw [he, Int.floor_add_intCast, Int.cast_add, mul_add]

lemma lattice_error {D : ℝ} (hd : 0 < D) (t x z : ℝ) :
    (lattice D t x - lattice D t (z + lattice D t x))^2 = (snap D z)^2 := by
  unfold lattice
  rw [show z + (snap D (x+t) - t) + t = z + snap D (x+t) by ring]
  rw [show snap D (z + snap D (x+t)) = snap D z + snap D (x+t) from snap_add hd z _]
  ring

private def rem (D x : ℝ) : ℝ := x - snap D x

private lemma rem_period {D : ℝ} (hd : 0 < D) (x : ℝ) : rem D (x+D) = rem D x := by
  have h := snap_add hd x 1
  simp only [Int.cast_one, mul_one] at h
  unfold rem
  rw [h]; ring

private lemma rem_step {D h : ℝ} (hd : 0 < D) (hh : 0 ≤ h) (hle : h ≤ D) (x : ℝ) :
    rem D (x+h) = rem D x + h ∨ rem D (x+h) = rem D x + h - D := by
  let i := ⌊x / D + 1/2⌋
  let j := ⌊(x+h) / D + 1/2⌋
  have h0 := cell hd x
  have h1 := cell hd (x+h)
  change -D/2 ≤ x-D*(i : ℝ) ∧ x-D*(i : ℝ) < D/2 at h0
  change -D/2 ≤ x+h-D*(j : ℝ) ∧ x+h-D*(j : ℝ) < D/2 at h1
  have hl : i ≤ j := by
    by_contra! hji
    have hc : (j : ℝ) + 1 ≤ i := by exact_mod_cast (show j+1 ≤ i by omega)
    linarith [mul_le_mul_of_nonneg_left hc hd.le]
  have hr : j ≤ i+1 := by
    by_contra! hij
    have hc : (i : ℝ) + 2 ≤ j := by exact_mod_cast (show i+2 ≤ j by omega)
    linarith [mul_le_mul_of_nonneg_left hc hd.le]
  unfold rem snap
  rcases (show j = i ∨ j = i+1 by omega) with he|he
  · left; dsimp only [j, i] at he; rw [he]; ring
  · right; dsimp only [j, i] at he; rw [he, Int.cast_add, Int.cast_one]; ring

private def primitive (D h r : ℝ) : ℝ := r^3/3 - h*r^2/2 - D^2*r/12

private lemma step_bound {D h : ℝ} (hd : 0 < D) (hh : 0 ≤ h) (hle : h ≤ D) (x : ℝ) :
    h * ((rem D x)^2 - (D^2/12 + h^2/6)) ≤
      primitive D h (rem D (x+h)) - primitive D h (rem D x) := by
  have he : h * ((rem D x)^2 - (D^2/12 + h^2/6)) =
      primitive D h (rem D x + h) - primitive D h (rem D x) := by unfold primitive; ring
  rw [he]
  refine sub_le_sub ?_ le_rfl
  rcases rem_step hd hh hle x with hr|hr
  · rw [hr]
  · have hl : D/2 ≤ rem D x + h := by
      have ht : -D/2 ≤ rem D (x+h) := (cell hd _).1
      linarith
    have hu : rem D x < D/2 := (cell hd _).2
    rw [hr]
    unfold primitive
    linarith only [mul_nonneg hd.le (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu.le))]

lemma lattice_grid {D h : ℝ} {n : ℕ} (hd : 0 < D) (hh : 0 < h) (heq : D = n * h)
    (x : ℝ) :
    (∑ i ∈ range n, (lattice D (i*h) x - x)^2) ≤ n * (D^2/12 + h^2/6) := by
  have hn : 0 < n := by
    by_contra! hc
    rw [show n = 0 by omega, Nat.cast_zero, zero_mul] at heq
    linarith
  have hle : h ≤ D := by
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [mul_le_mul_of_nonneg_right h1 hh.le]
  let P := fun i : ℕ => primitive D h (rem D (x+i*h))
  have hs : (∑ i ∈ range n, h * ((lattice D (i*h) x - x)^2 - (D^2/12 + h^2/6))) ≤
      ∑ i ∈ range n, (P (i+1) - P i) := by
    apply sum_le_sum
    intro i _
    have hl : (lattice D (i*h) x - x)^2 = (rem D (x+i*h))^2 := by unfold lattice rem; ring
    dsimp only [P]
    rw [hl, Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc]
    exact step_bound hd hh.le hle _
  have hcycle : P n = P 0 := by
    unfold P
    rw [← heq, rem_period hd, Nat.cast_zero, zero_mul, add_zero]
  rw [sum_range_sub, hcycle, sub_self, ← mul_sum, sum_sub_distrib,
    sum_const, card_range, nsmul_eq_mul] at hs
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hs hh)

end TruthMines.Results.Witsenhausen
