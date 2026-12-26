module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.NumberTheory.Padics.RingHoms
public import TruthMines.Results.ThreeAdic.Dense

/-!
# Certifying divisibility on a whole p-adic disk

If an integer polynomial of degree at most D takes values divisible by M
at 0 through D, so does its first difference at 0 through D−1. Induction
and summation propagate the divisibility to all nonnegative integers.
Continuity then gives the p-adic estimate.
-/

@[expose] public section

namespace TruthMines.Results.ThreeAdic

open Polynomial

private lemma all_multiples (M : ℤ) (f : ℤ → ℤ) (d : ℕ)
    (hz : (fwdDiff 1)^[d] f = 0)
    (h : ∀ i : ℕ, i < d → M ∣ f i) (n : ℕ) : M ∣ f n := by
  induction d generalizing f n with
  | zero =>
    rw [Function.iterate_zero_apply] at hz
    simp [hz]
  | succ d ih =>
    rw [Function.iterate_succ_apply] at hz
    have hh (i : ℕ) (hi : i < d) : M ∣ fwdDiff 1 f i := by
      unfold fwdDiff
      rw [← Nat.cast_succ]
      exact dvd_sub (h (i+1) (by omega)) (h i (by omega))
    induction n with
    | zero => exact h 0 (Nat.succ_pos d)
    | succ i hi =>
      have ht := dvd_add (ih _ hz hh i) hi
      simpa only [fwdDiff, sub_add_cancel, Nat.cast_succ] using ht

namespace Dense

private noncomputable def asPoly : List ℤ → ℤ[X]
  | [] => 0
  | a :: t => C a + X * asPoly t

private lemma eval_asPoly (x : ℤ) (s : List ℤ) :
    (asPoly s).eval x = atPoint x s := by
  induction s with
  | nil => simp [asPoly, atPoint]
  | cons a t ih => simp [asPoly, atPoint, ih]

private lemma degree_asPoly (s : List ℤ) (hs : s ≠ []) :
    (asPoly s).natDegree < s.length := by
  induction s with
  | nil => contradiction
  | cons a s ih =>
    by_cases h : s = []
    · simp [asPoly, h]
    rw [asPoly, natDegree_C_add, List.length_cons]
    refine lt_of_le_of_lt (natDegree_mul_le ..) ?_
    rw [natDegree_X]
    have := ih h
    omega

/-- Evaluate the positive and negative parts separately so kernel checking
of the modular identities uses natural number arithmetic. -/
def horner (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: t => a + x * horner x t

private lemma horner_eq (s : List ℤ) (x : ℕ) :
    atPoint (x:ℤ) s = (horner x (s.map Int.toNat) : ℤ) -
      horner x (s.map fun a ↦ (-a).toNat) := by
  induction s with
  | nil => simp [atPoint,horner]
  | cons a t ih =>
    rw [atPoint, ih, List.map_cons, List.map_cons, horner, horner]
    push_cast
    linear_combination -(Int.toNat_sub_toNat_neg a)

/-- Since F(X²) is even, testing 0 through d covers −d through d. -/
def test (s : List ℤ) (m d : ℕ) : Bool :=
  (List.range (d+1)).all fun i ↦
    horner (i^2) (s.map Int.toNat) % (3^m) == horner (i^2) (s.map fun a ↦ (-a).toNat) % (3^m)

private lemma checked {s : List ℤ} {m d : ℕ} (h : test s m d)
    (j : ℕ) (hj : j ≤ d) : (3:ℤ)^m ∣ atPoint ((j:ℤ)^2) s := by
  have he := (beq_iff_eq.mp (List.all_eq_true.mp h j (List.mem_range.mpr
    (Nat.lt_succ_of_le hj)))).symm
  rw [← Nat.cast_pow, horner_eq]
  have hv := Nat.ModEq.dvd he
  push_cast at hv
  exact hv

lemma test_all {s : List ℤ} {m d : ℕ} (h : test s m d)
    (hs : s.length = d+1) (i : ℕ) : (3:ℤ)^m ∣ atPoint ((i:ℤ)^2) s := by
  let P := (asPoly s).comp ((X-C (d:ℤ))^2)
  have he (j : ℕ) : P.eval (j:ℤ) = atPoint (((j:ℤ)-d)^2) s := by
    unfold P
    rw [eval_comp, eval_pow, eval_sub, eval_X, eval_C, eval_asPoly]
  have hd : P.natDegree < 2*d+1 := by
    have := degree_asPoly s (by intro h'; rw [h'] at hs; simp at hs)
    unfold P
    rw [natDegree_comp, natDegree_pow, natDegree_X_sub_C]
    omega
  have hinit (j : ℕ) (hj : j < 2*d+1) : (3:ℤ)^m ∣ P.eval (j:ℤ) := by
    rw [he, ← Int.natAbs_sq]
    exact checked h _ (by omega)
  have hu := all_multiples _ P.eval _ (fwdDiff_iter_eq_zero_of_degree_lt hd) hinit (i+d)
  rwa [he, Nat.cast_add, add_sub_cancel_right] at hu

private lemma continuous_atPoint (s : List ℤ) :
    Continuous (fun x : ℤ_[3] ↦ atPoint (x^2) s) := by
  induction s with
  | nil => exact continuous_const
  | cons a t ih => exact continuous_const.add ((continuous_id.pow 2).mul ih)

lemma disk {s : List ℤ} {m d : ℕ} (h : test s m d) (hs : s.length = d+1) (x : ℤ_[3]) :
    ‖atPoint (x^2) s‖ ≤ ((3:ℝ)^m)⁻¹ := by
  refine PadicInt.denseRange_natCast.induction_on
    (p := fun z : ℤ_[3] ↦ ‖atPoint (z^2) s‖ ≤ ((3:ℝ)^m)⁻¹) x
      (isClosed_le (continuous_atPoint s).norm continuous_const) ?_
  intro n
  obtain ⟨y,hy⟩ := test_all h hs n
  have he := congrArg (Int.castRingHom ℤ_[3]) hy
  rw [map_atPoint, map_mul, map_pow, map_pow] at he
  simp only [Int.coe_castRingHom, Int.cast_natCast, Int.cast_ofNat] at he
  rw [he, norm_mul, norm_pow]
  have hp := PadicInt.norm_p (p := 3)
  norm_num at hp
  rw [hp, one_div, inv_pow]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)

end Dense

end TruthMines.Results.ThreeAdic
