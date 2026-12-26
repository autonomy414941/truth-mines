module

public import TruthMines.Results.SharpDualVC.Chain
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Encoding increasing chains by nonnegative vectors

Assign each point a weight decreasing geometrically with its first time of
appearance. The sum of the weights lies between one and the number of points.
There is enough separation between successive scales that containment and
noncontainment each give linear inequalities with room to spare.
-/

@[expose] public section

namespace TruthMines.Results.SharpDualVC

open Finset

variable {m n : ℕ}

/-- Sum of the vector coordinates. -/
def mass (v : Fin m → ℚ) : ℚ := ∑ p, v p

/-- Ratio of consecutive scales. -/
def scaleBase (m : ℕ) : ℚ := (m : ℚ) ^ 2 + 2

private theorem base_one (m : ℕ) : 1 ≤ scaleBase m := by
  unfold scaleBase
  linarith [sq_nonneg (m : ℚ)]

/-- Scale at which to read the `i`th set. -/
def scale (m : ℕ) (i : Fin n) : ℚ := ((m : ℚ) ^ 2 + 1) * scaleBase m ^ i.val

theorem scale_mono (m : ℕ) : Monotone (scale (n := n) m) := by
  intro i j hij
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (base_one m) hij) (by positivity)

theorem lt_scale (m : ℕ) (i : Fin n) : (m : ℚ) < scale m i := by
  have hm : (m : ℚ) < (m : ℚ)^2 + 1 := by
    linarith [sq_nonneg ((m : ℚ) - 1), sq_nonneg (m : ℚ)]
  exact hm.trans_le (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (base_one m)))

private def times (s : Fin n → Finset (Fin m)) (p : Fin m) :=
  insert n ((univ.filter fun i => p ∈ s i).image Fin.val)

private def first (s : Fin n → Finset (Fin m)) (p : Fin m) : ℕ :=
  (times s p).min' ⟨n, mem_insert_self ..⟩

private theorem first_le {s : Fin n → Finset (Fin m)} (hs : Monotone s)
    (p : Fin m) (i : Fin n) : first s p ≤ i.val ↔ p ∈ s i := by
  constructor
  · intro h
    have hu : first s p ∈ times s p := min'_mem _ _
    rcases mem_insert.mp hu with he | he
    · exact (i.isLt.not_ge (he.ge.trans h)).elim
    · obtain ⟨j, hj, hj'⟩ := mem_image.mp he
      exact hs (show j ≤ i from hj'.le.trans h) (mem_filter.mp hj).2
  · intro h
    exact min'_le _ _ (mem_insert_of_mem
      (mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩))

private def weights (s : Fin n → Finset (Fin m)) (p : Fin m) : ℚ :=
  (scaleBase m ^ first s p)⁻¹

private theorem weights_nonneg (s : Fin n → Finset (Fin m)) (p : Fin m) :
    0 ≤ weights s p := by
  have hb : 0 < scaleBase m := lt_of_lt_of_le zero_lt_one (base_one m)
  unfold weights
  positivity

private theorem mass_bounds (hn : 0 < n) {s : Fin n → Finset (Fin m)}
    (hs : Monotone s) (hne : ∀ i, (s i).Nonempty) :
    1 ≤ mass (weights s) ∧ mass (weights s) ≤ m := by
  constructor
  · obtain ⟨a, ha⟩ := hne ⟨0, hn⟩
    have ht : first s a = 0 := Nat.eq_zero_of_le_zero ((first_le hs _ _).mpr ha)
    have hw : weights s a = 1 := by simp [weights, ht]
    exact hw.ge.trans (single_le_sum (fun p _ => weights_nonneg s p) (mem_univ a))
  · have h := sum_le_card_nsmul univ (weights s) 1 fun p _ =>
      inv_le_one_of_one_le₀ (one_le_pow₀ (base_one m))
    simpa [mass] using h

/-- If the chain contains a point by time `i`, its scaled weight exceeds
`m` times the total mass. Otherwise it is below the total mass. -/
private theorem separated (hn : 0 < n) {s : Fin n → Finset (Fin m)}
    (hs : Monotone s) (hne : ∀ i, (s i).Nonempty) (i : Fin n) (p : Fin m) :
    (p ∈ s i → (m : ℚ) * mass (weights s) < scale m i * weights s p) ∧
    (p ∉ s i → scale m i * weights s p < mass (weights s)) := by
  obtain ⟨hl, hu⟩ := mass_bounds hn hs hne
  have hb := base_one m
  have hp : 0 < scaleBase m := zero_lt_one.trans_le hb
  have hpow : 0 < scaleBase m ^ first s p := pow_pos hp _
  constructor
  · intro hx
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)) ?_
    rw [weights, ← div_eq_mul_inv, lt_div_iff₀ hpow]
    calc
      _ < ((m : ℚ) ^ 2 + 1) * scaleBase m ^ first s p :=
        mul_lt_mul_of_pos_right (by rw [sq]; exact lt_add_one _) hpow
      _ ≤ scale m i := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hb ((first_le hs p i).mpr hx)) (by positivity)
  · intro hx
    apply lt_of_lt_of_le _ hl
    have ht : i.val + 1 ≤ first s p := lt_of_not_ge (mt (first_le hs p i).mp hx)
    rw [weights, ← div_eq_mul_inv, div_lt_iff₀ hpow, one_mul]
    refine lt_of_lt_of_le ?_ (pow_le_pow_right₀ hb ht)
    rw [scale, pow_succ' (scaleBase m) i.val]
    have hlt : (m : ℚ) ^ 2 + 1 < scaleBase m := by unfold scaleBase; linarith
    exact mul_lt_mul_of_pos_right hlt (pow_pos hp _)

/-- The inequalities needed of the vector encoding of one row. -/
def Encodes (A : Fin n → Finset (Fin m)) (O r : Finset (Fin n))
    (v : Fin m → ℚ) : Prop :=
  (∀ p, 0 ≤ v p) ∧ 0 < mass v ∧
    ∀ i, (test O r i → ∀ p ∉ A i, scale m i * v p < mass v) ∧
      (¬test O r i → (m : ℚ) * mass v < scale m i * ∑ p ∈ (A i)ᶜ, v p)

/-- The scaled weight outside an accepted test set is small term by term.
A rejected test has large total scaled weight outside it. -/
theorem exists_encoding (hn : 0 < n) {A : Fin n → Finset (Fin m)} {O r : Finset (Fin n)}
    (hr : r ∈ chainClass A O) :
    ∃ v : Fin m → ℚ, Encodes A O r v := by
  unfold Encodes
  obtain ⟨s, hs, hne, rfl⟩ := (mem_chainClass A O).mp hr
  refine ⟨weights s, weights_nonneg s, zero_lt_one.trans_le (mass_bounds hn hs hne).1,
    fun i => ?_⟩
  rw [test_write]
  constructor
  · exact fun h p hp => (separated hn hs hne i p).2 fun h' => hp (h h')
  · intro h
    obtain ⟨p, hp, hx⟩ := not_subset.mp h
    exact (separated hn hs hne i p).1 hp |>.trans_le
      (mul_le_mul_of_nonneg_left
        (single_le_sum (fun q _ => weights_nonneg s q) (mem_compl.mpr hx))
        ((Nat.cast_nonneg _).trans (lt_scale m i).le))

end TruthMines.Results.SharpDualVC
