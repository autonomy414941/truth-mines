module

public import TruthMines.Results.WilsonWeakCoupling.Motion

/-!
# Quadratic distance and transport around a rectangle
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.WilsonWeakCoupling

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory SU2WilsonBessel

abbrev Site (L : ℕ) := Fin 3 → ZMod L
abbrev Field (L : ℕ) := Fin 3 → Site L → SUN 2
abbrev Frame (L : ℕ) := Site L → SUN 2
abbrev Directions := Fin 3 → SUN 2

variable {L : ℕ}

def axis (L : ℕ) (i : Fin 3) : Site L := Pi.single i 1

@[simp] theorem axis_apply (i : Fin 3) : axis L i i = 1 := Pi.single_eq_same _ _

theorem axis_ne {i j : Fin 3} (h : j ≠ i) : axis L i j = 0 := Pi.single_eq_of_ne h _

@[simp] theorem sites (L : ℕ) [NeZero L] : Fintype.card (Site L) = L^3 := by
  simp [Site, ZMod.card]

theorem axis_period (i : Fin 3) : L • axis L i = 0 := by
  funext j
  simp [nsmul_eq_mul]

variable [NeZero L]

def delta (F G : Frame L) : ℝ := √(∑ x, chord (F x) (G x)^2)

theorem delta_nonneg (F G : Frame L) : 0 ≤ delta F G := Real.sqrt_nonneg _

theorem delta_sq (F G : Frame L) : delta F G ^ 2 = ∑ x, chord (F x) (G x)^2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

@[simp] theorem delta_self (F : Frame L) : delta F F = 0 := by simp [delta]

theorem delta_comm (F G : Frame L) : delta F G = delta G F := by
  simp only [delta, chord_comm (F _) (G _)]

theorem delta_tri (F G H : Frame L) : delta F H ≤ delta F G + delta G H := by
  apply le_of_sq_le_sq _ (add_nonneg (delta_nonneg _ _) (delta_nonneg _ _))
  let a x := chord (F x) (G x)
  let b x := chord (G x) (H x)
  have hi : ∑ x, a x * b x ≤ delta F G * delta G H :=
    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ a b
  rw [delta_sq]
  calc
    _ ≤ ∑ x, (a x ^ 2 + 2 * (a x * b x) + b x ^ 2) := by
      apply Finset.sum_le_sum
      intro x _
      exact (pow_le_pow_left₀ (chord_nonneg _ _) (chord_tri _ (G x) _) 2).trans_eq
        (by unfold a b; ring)
    _ = delta F G ^ 2 + 2 * (∑ x, a x * b x) + delta G H ^ 2 := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, delta_sq, delta_sq]
    _ ≤ _ := by linarith only [hi]

def IsMotion (P : Frame L → Frame L) : Prop :=
  ∀ F G, delta (P F) (P G) = delta F G

theorem IsMotion.iter {P : Frame L → Frame L} (h : IsMotion P) (n : ℕ) :
    IsMotion (P^[n]) := by
  intro F G
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h, ih]

theorem swap_power {P Q : Frame L → Frame L} {r : ℝ} (hP : IsMotion P)
    (h : ∀ F, delta (P (Q F)) (Q (P F)) ≤ r) (n : ℕ) (F : Frame L) :
    delta (P^[n] (Q F)) (Q (P^[n] F)) ≤ n * r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Nat.cast_succ, add_mul,
      one_mul]
    refine (delta_tri _ (P (Q (P^[n] F))) _).trans ?_
    rw [hP]
    exact add_le_add ih (h _)

theorem swap_powers {P Q : Frame L → Frame L} {r : ℝ} (hP : IsMotion P) (hQ : IsMotion Q)
    (h : ∀ F, delta (P (Q F)) (Q (P F)) ≤ r) (n m : ℕ) (F : Frame L) :
    delta (P^[n] (Q^[m] F)) (Q^[m] (P^[n] F)) ≤ m * (n * r) := by
  rw [delta_comm]
  exact swap_power hQ (fun G => (delta_comm _ _).le.trans
    (swap_power hP h n G)) m F

theorem moved_error {P Q : Frame L → Frame L} {r : ℝ} (hP : IsMotion P)
    (h : ∀ F, delta (P (Q F)) (Q (P F)) ≤ r) (n : ℕ) (F : Frame L) :
    delta (P^[n] F) (Q (P^[n] F)) ≤ delta F (Q F) + n * r := by
  refine (delta_tri _ (P^[n] (Q F)) _).trans ?_
  rw [hP.iter n]
  exact add_le_add le_rfl (swap_power hP h n F)

theorem swap_inverse {P Q : Frame L → Frame L} {r : ℝ} (hP : IsMotion P)
    (h : ∀ F, delta (P (Q F)) (Q (P F)) ≤ r)
    {D : Frame L → Frame L} (hD : Function.RightInverse D P) (F : Frame L) :
    delta (D (Q F)) (Q (D F)) ≤ r := by
  rw [← hP, hD (Q F), delta_comm]
  simpa only [hD F] using h (D F)

end TruthMines.WilsonWeakCoupling
