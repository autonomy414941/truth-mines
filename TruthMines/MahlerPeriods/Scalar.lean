module

public import TruthMines.MahlerPeriods.Systems

/-!
# Scalar Mahler functions

We require only a nontrivial polynomial relation on the germ at zero.
It can start at any iterate, and the leading coefficient may vanish at
the evaluation point or any point of its orbit.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MahlerPeriods

open Core.NumberTheory.Transcendence Filter Topology Polynomial Finset

/-- A meromorphic realization on the open unit disk of a Mahler
power series over the algebraic numbers. -/
structure IsMahler (q : ℕ) (f : ℂ → ℂ) : Prop where
  base : 1 < q
  taylor : AlgebraicTaylor f
  meromorphic : MeromorphicOn f (Metric.ball (0 : ℂ) 1)
  equation : ∃ (m : ℕ) (P : ℕ → Polynomial qbar), (∃ i < m, P i ≠ 0) ∧
    ∀ᶠ z in 𝓝 (0 : ℂ), (∑ i ∈ range m, aeval z (P i) * f (z ^ (q ^ i))) = 0

variable {q : ℕ} {f : ℂ → ℂ}

theorem AlgebraicTaylor.power (h : AlgebraicTaylor f) (hq : 0 < q) :
    AlgebraicTaylor (fun z => f (z ^ q)) := by
  have ht : TaylorOver qbar.toSubfield 0 (fun z => z ^ q) := by
    simpa using taylorOver_power (K := qbar.toSubfield) (fun a => a.property) q 0
  have hh : TaylorOver qbar.toSubfield ((0 : ℂ) ^ q) f := by
    rw [zero_pow hq.ne']
    exact algebraicTaylor_iff.mp h
  exact algebraicTaylor_iff.mpr (hh.comp ht)

namespace IsMahler

theorem first_term (h : IsMahler q f) :
    ∃ (n m : ℕ) (P : ℕ → Polynomial qbar), P n ≠ 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ),
        aeval z (P n) * f (z ^ (q ^ n)) +
          (∑ j : Fin m, aeval z (P (n + 1 + j.val)) * f (z ^ (q ^ (n + 1 + j.val)))) = 0 := by
  classical
  obtain ⟨k, P, hn, he⟩ := h.equation
  let n := Nat.find hn
  have hk : n < k := (Nat.find_spec hn).1
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
  refine ⟨n, m, P, (Nat.find_spec hn).2, ?_⟩
  filter_upwards [he] with z hz
  let g (i : ℕ) := aeval z (P i) * f (z ^ (q ^ i))
  have hs : ∑ i ∈ range n, g i = 0 := by
    apply sum_eq_zero
    intro i hi
    have hi' := mem_range.mp hi
    have hp : P i = 0 := by
      by_contra hp
      exact Nat.find_min hn hi' ⟨hi'.trans hk, hp⟩
    simp [g, hp]
  change ∑ i ∈ range k, g i = 0 at hz
  rw [hm, sum_range_add, sum_range_succ, hs, zero_add,
    ← Fin.sum_univ_eq_sum_range] at hz
  exact hz

end IsMahler

end TruthMines.MahlerPeriods
