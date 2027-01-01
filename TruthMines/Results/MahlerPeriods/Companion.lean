module

public import TruthMines.Results.MahlerPeriods.Scalar
public import TruthMines.Results.MahlerPeriods.SingularValues

/-!
# From a scalar equation to a finite system

If the first nonzero coefficient has index n, the first function in
the companion system is f(z^(q^n)). To recover f at an algebraic
point we evaluate at an algebraic q^n-th root of that point.
-/

public section
noncomputable section

namespace TruthMines.MahlerPeriods.IsMahler
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.RadixActions
open TruthMines.Core.Combinatorics.Words (Sampling)

open Core.NumberTheory.Transcendence Filter Topology Polynomial Finset

variable {q : ℕ} {f : ℂ → ℂ} {a : qbar}

private theorem shift (z : ℂ) (n i : ℕ) :
    (z ^ q) ^ (q ^ (n + i)) = z ^ (q ^ (n + 1 + i)) := by
  rw [← pow_mul, ← pow_succ', show n + 1 + i = n + i + 1 by omega]

theorem companion (h : IsMahler q f) :
    ∃ n m : ℕ, MahlerSystem q (fun (i : Fin (m + 1)) (z : ℂ) => f (z ^ (q ^ (n + i.val)))) := by
  classical
  obtain ⟨n, m, P, hn, he⟩ := h.first_term
  let R : Fin (m + 1) → Fin (m + 1) → Polynomial qbar :=
    Fin.cases (motive := fun _ => Fin (m + 1) → Polynomial qbar)
      (Fin.lastCases (motive := fun _ => Polynomial qbar) 0 (fun j => -P (n + 1 + j.val)))
      (fun i j => if j = i.castSucc then 1 else 0)
  let S : Fin (m + 1) → Fin (m + 1) → Polynomial qbar :=
    Fin.cases (motive := fun _ => Fin (m + 1) → Polynomial qbar)
      (fun _ => P n) (fun _ _ => 1)
  have hq := Nat.zero_lt_of_lt h.base
  refine ⟨n, m, h.base, fun _ => h.taylor.power (pow_pos hq _),
    fun _ => power_meromorphic h.meromorphic (pow_pos hq _), R, S, ?_, ?_⟩
  · intro i j
    cases i using Fin.cases <;> simp [S, hn]
  · intro i
    cases i using Fin.cases with
    | zero =>
      filter_upwards [he.filter_mono nhdsWithin_le_nhds, eventually_aeval_ne hn 0] with z hz hne
      rw [Fin.sum_univ_castSucc]
      simp only [R, S, Fin.cases_zero, Fin.lastCases_castSucc, Fin.lastCases_last,
        Fin.val_castSucc, Fin.val_zero, map_zero, zero_div, zero_mul,
        add_zero, map_neg, shift]
      apply (mul_left_cancel₀ hne)
      rw [mul_sum]
      simp_rw [← mul_assoc, mul_div_cancel₀ _ hne, neg_mul]
      rw [sum_neg_distrib]
      exact eq_neg_of_add_eq_zero_left hz
    | succ i =>
      refine Eventually.of_forall fun z => ?_
      rw [sum_eq_single (i.castSucc)]
      · simp [R, S, shift, Nat.add_assoc, Nat.add_comm 1]
      · intro j _ hj
        simp [R, hj]
      · simp

/-- All well-defined Mahler values belong to the approximation field. -/
theorem value_finite [Sampling] (h : IsMahler q f) (ha : ‖(a : ℂ)‖ < 1)
    (hf : AnalyticAt ℂ f a) : f a ∈ finiteApproximationField := by
  obtain ⟨n, m, hs⟩ := h.companion
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq a (pow_pos (Nat.zero_lt_of_lt h.base) n)
  have hb' : (b : ℂ) ^ (q ^ n) = a := by rw [← IntermediateField.coe_pow, hb]
  have hbn : ‖(b : ℂ)‖ < 1 := by
    by_contra! hle
    exact ha.not_ge (by rw [← hb', norm_pow]; exact one_le_pow₀ hle)
  have hg : AnalyticAt ℂ (fun z : ℂ => f (z ^ (q ^ n))) b :=
    (show AnalyticAt ℂ f ((b : ℂ) ^ (q ^ n)) by rw [hb']; exact hf).comp
      (f := fun z => z ^ (q ^ n)) (analyticAt_id.pow _)
  have hm := hs.value_finite hbn 0 (by simpa using hg)
  simpa [hb'] using hm
theorem value [Sampling] (h : IsMahler q f) (ha : ‖(a : ℂ)‖ < 1)
    (hf : AnalyticAt ℂ f a) : f a ∈ approximationField :=
  finiteApproximationField_le (h.value_finite ha hf)

end TruthMines.MahlerPeriods.IsMahler
