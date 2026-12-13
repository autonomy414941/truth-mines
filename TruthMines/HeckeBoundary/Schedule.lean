module

public import TruthMines.HeckeBoundary.Packing

/-!
# Table size versus the middle activation step

The second inequality in the conclusion of `eventually_middle` in
`Activation/High/ScheduleProof.lean` has the form
`C * √L + gain + 2 ≤ A * L / d`, with `L = log m` and
`A = (radius P).inner * P.c`. Here we test the numerical condition
itself and allow all parameters and tables to vary. This only rules out
a proposed use of that specific sufficient condition.
-/

@[expose] public noncomputable section

namespace TruthMines.HeckeBoundary

open Fintype

variable {I G : Type} [Fintype I] [Fintype G]

private theorem half {E : ℝ} (hE : 0 < E) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h : ∑ i, w i ≤ card I * E) :
    (card I : ℝ) ≤ 2 * card {i // w i ≤ 2 * E} := by
  let p := fun i => w i ≤ 2 * E
  have cnt : (card {i // p i} : ℝ) + card {i // ¬p i} = card I := by
    simpa using sum_subtype_add_sum_subtype p (fun _ => (1:ℝ))
  have a : ∑ i : {i // ¬p i}, 2 * E ≤ ∑ i : {i // ¬p i}, w i.val :=
    Finset.sum_le_sum fun i _ => le_of_not_ge i.property
  have b : 0 ≤ ∑ i : {i // p i}, w i.val := Finset.sum_nonneg fun _ _ => hw _
  rw [← sum_subtype_add_sum_subtype p w] at h
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at a
  change (card I : ℝ) ≤ 2 * (card {i // p i} : ℝ)
  apply (mul_le_mul_iff_left₀ hE).mp
  linarith only [a,b,h,congrArg (· * E) cnt]

/-- Even a bound for the mean absolute table error forces many labels. -/
theorem mean_error (x : I → Point) (inj : Function.Injective fun i => (x i).p)
    (g : I → G) (f : G → ℂ) {X E : ℝ} (hX : 0 ≤ X) (hE : 0 < E)
    (small : ∀ i, ((x i).p : ℝ) ≤ X)
    (err : ∑ i, ‖(x i).ratio - f (g i)‖ ≤ card I * E) :
    (card I : ℝ) ≤ 8 * card G * (4 * X * E + 1) := by
  let w (i : I) := ‖(x i).ratio - f (g i)‖
  let J := {i // w i ≤ 2 * E}
  have h := packing (fun j : J => x j.val) (fun _ _ he => Subtype.ext (inj he))
    (fun j => g j.val) f hX (fun j => small j.val) (R := 2*E) (fun j => j.property)
  have he : (card J:ℝ) ≤ 4 * (card G:ℝ) * (⌊2 * X * (2 * E)⌋₊ + (1:ℝ)) := by
    exact_mod_cast h
  have hf := Nat.floor_le (by positivity : 0 ≤ 2 * X * (2 * E))
  have ha : (card I:ℝ) ≤ 2 * card J := half hE w (fun _ => norm_nonneg _) err
  linarith only [ha,he,mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (α := ℝ) (card G))]

theorem middle_cap {A C L d gain : ℝ} (hL : 0 < L) (hd : 0 < d) (hg : 2 ≤ gain)
    (middle : C * √L + gain + 2 ≤ A * L / d) : C * d ≤ A * √L := by
  apply (mul_le_mul_iff_left₀ (Real.sqrt_pos.mpr hL)).mp
  rw [mul_assoc A, ← sq, Real.sq_sqrt hL.le]
  have h := (le_div_iff₀ hd).mp middle
  linarith only [h,hd,mul_le_mul_of_nonneg_right hg hd.le]

/-- Necessary bound for the joint use of a finite lookup table with
mean absolute error at most `E` and the unmodified middle inequality. -/
theorem table_schedule_bound
    (x : I → Point) (inj : Function.Injective fun i => (x i).p)
    (g : I → G) (f : G → ℂ) {X E A C L gain : ℝ} (hX : 0 ≤ X) (hE : 0 < E)
    (small : ∀ i, ((x i).p : ℝ) ≤ X)
    (err : ∑ i, ‖(x i).ratio - f (g i)‖ ≤ card I * E)
    (hC : 0 ≤ C) (hL : 0 < L) (hd : 0 < (card G:ℝ)) (hg : 2 ≤ gain)
    (middle : C * √L + gain + 2 ≤ A * L / card G) :
    C * card I ≤ 8 * A * √L * (4 * X * E + 1) := by
  have m := middle_cap hL hd hg middle
  have h := mean_error x inj g f hX hE small err
  linarith only [mul_le_mul_of_nonneg_left h hC,
    mul_le_mul_of_nonneg_right m (by positivity : 0 ≤ 8 * (4 * X * E + 1))]

end TruthMines.HeckeBoundary
