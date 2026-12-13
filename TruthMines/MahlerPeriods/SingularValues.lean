module

public import TruthMines.MahlerPeriods.RegularTail

/-!
# Values on arbitrary orbits in the open unit disk

Propagate quotients of germs backwards, evaluating only at the end.
The other components and every intermediate orbit point may have poles.
-/

public section
noncomputable section

namespace TruthMines.MahlerPeriods.MahlerSystem

open Core.NumberTheory.Transcendence Filter Topology Polynomial

variable {I : Type} [Fintype I] {f : I → ℂ → ℂ} {q : ℕ} {a : qbar}

theorem backward [Sampling] (h : MahlerSystem q f) (ha : ‖(a : ℂ)‖ < 1)
    (ht : ∀ i, QuotientOver approximationField.toSubfield ((a : ℂ) ^ q) (f i)) (i : I) :
    QuotientOver approximationField.toSubfield a (f i) := by
  obtain ⟨P, Q, hQ, he⟩ := h.equation
  let G (j : I) (z : ℂ) := aeval z (P i j) / aeval z (Q i j) * f j (z ^ q)
  have hg (j : I) : QuotientOver approximationField.toSubfield a (G j) :=
    (quotientOver_ratio (P i j) (Q i j) (hQ i j) a).mul
      ((ht j).comp (taylorOver_power (fun b => approximationField.algebraMap_mem b) q a)
        (punctured_pow (Nat.zero_lt_of_lt h.base) a))
  apply (QuotientOver.sum Finset.univ (fun j _ => hg j)).congr
  filter_upwards [h.continuation i (he i) ha] with z hz
  rw [Finset.sum_apply]
  exact hz.symm

theorem quotient [Sampling] (h : MahlerSystem q f) (ha : ‖(a : ℂ)‖ < 1) (i : I) :
    QuotientOver approximationField.toSubfield a (f i) := by
  by_cases ha' : (a : ℂ) = 0
  · rw [ha']
    have ht := algebraicTaylor_iff.mp (h.taylor i)
    exact TaylorOver.quotient ⟨ht.analytic, fun n =>
      approximationField.algebraMap_mem (⟨_, ht.coeff n⟩ : qbar)⟩
  obtain ⟨k, hk⟩ := h.regular_tail ha ha'
  have hind (n : ℕ) (hn : ∀ j, QuotientOver approximationField.toSubfield
      ((a : ℂ) ^ (q ^ n)) (f j)) :
      ∀ j, QuotientOver approximationField.toSubfield a (f j) := by
    induction n with
    | zero => simpa using hn
    | succ n ih =>
      apply ih
      rw [← IntermediateField.coe_pow]
      apply h.backward
      · rw [IntermediateField.coe_pow, norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) ha (pow_ne_zero _ (Nat.zero_lt_of_lt h.base).ne')
      · rw [IntermediateField.coe_pow, ← pow_mul, ← pow_succ]
        exact hn
  exact hind k (fun j => (hk j).quotient) i

/-- At every algebraic point in the disk where the chosen component is
analytic, its value belongs to the field disjoint from curve periods. -/
theorem value [Sampling] (h : MahlerSystem q f) (ha : ‖(a : ℂ)‖ < 1) (i : I)
    (hi : AnalyticAt ℂ (f i) a) : f i a ∈ approximationField :=
  (h.quotient ha i).value hi

end TruthMines.MahlerPeriods.MahlerSystem
