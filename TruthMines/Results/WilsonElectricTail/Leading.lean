module

public import TruthMines.Results.WilsonElectricTail.Degree

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonElectricTail

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory SU2WilsonBessel

/-- The highest nonzero character coefficient has the indicated degree
and is one. This is used both in a vanishing test and in a lower bound. -/
structure Leading (k : ℕ) (f : G → ℝ) : Prop where
  cont : Continuous f
  coeff : ∀ n ≥ k, (∫ x, f x * χ n x ∂dg) = if n = k then 1 else 0

namespace Leading

variable {k l : ℕ} {f g : G → ℝ}

theorem one : Leading 0 (fun _ => 1) := by
  refine ⟨continuous_const, fun n _ => ?_⟩
  simpa only [spinCharacter_zero, χ, eq_comm (a := 0)] using integral_spinCharacter_mul 0 n

theorem raise (h : Leading k f) : Leading (k+1) (fun x => f x * χ 1 x) := by
  have hf := h.cont
  refine ⟨by fun_prop, fun n hn => ?_⟩
  obtain _ | n := n
  · omega
  have he (x : G) : f x * χ 1 x * χ (n+1) x =
      f x * χ (n+2) x + f x * χ n x := by rw [χ_rec]; ring
  simp_rw [he]
  rw [integral_add (cInt (by fun_prop)) (cInt (by fun_prop)),
    h.coeff (n+2) (by omega), h.coeff n (by omega), ite_eq_right (by omega : n+2 ≠ k), zero_add]
  simp

theorem adjust (h : Leading k f) (j : Leading l g) (hk : l < k) (a : ℝ) :
    Leading k (fun x => f x + a * g x) := by
  have hf := h.cont
  have hg := j.cont
  refine ⟨by fun_prop, fun n hn => ?_⟩
  simp_rw [add_mul, mul_assoc]
  rw [integral_add (cInt (by fun_prop)) (cInt (by fun_prop)), integral_const_mul,
    h.coeff n hn, j.coeff n (by omega), ite_eq_right (by omega : n ≠ l), mul_zero, add_zero]

theorem spin (h : Leading k f) (m : ℕ) :
    Leading (k+m) (fun x => f x * χ m x) := by
  induction m using Nat.twoStepInduction with
  | zero => simpa [χ, spinCharacter_zero] using h
  | one => exact h.raise
  | more m ih ij =>
    convert ij.raise.adjust ih (by omega) (-1) using 1
    funext x
    rw [χ_rec]
    ring

theorem weight (k : ℕ) : Leading k (fun x => (1 + χ 1 x)^k) := by
  induction k with
  | zero => simpa using one
  | succ k ih =>
    convert ih.raise.adjust ih (by omega) 1 using 1
    funext x
    rw [pow_succ]
    ring

theorem tensor {ι : Type*} (s : Finset ι) (m : ι → ℕ) :
    Leading (∑ i ∈ s, m i) (fun x => ∏ i ∈ s, χ (m i) x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi, Finset.prod_insert hi, add_comm (m i), mul_comm (χ (m i) _)]
    exact ih.spin _

end Leading

end TruthMines.Results.WilsonElectricTail
