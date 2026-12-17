module

public import TruthMines.BetaExpansions.Orbits

/-!
# Deterministic expansions

A return suffices when the digit is determined by the current state.
This applies to a common expanding slope and any finite collection of
translations in the field of definition.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BetaExpansions

open Core.NumberTheory.Transcendence.CurvePeriods Core.Combinatorics.Words Filter
open scoped Classical

/-- Some suffix has a positive period. -/
def HasPeriodicTail (d : ℕ → ℤ) : Prop :=
  ∃ N P : ℕ, 0 < P ∧ Function.Periodic (fun k : ℕ => d (N+k)) P

variable {K : IntermediateField ℚ ℂ} [NumberField K]
  {α : K} {f : ℤ → K} {d : ℕ → ℤ} {y : ℕ → ℂ}

/-- For a nonperiodic bounded deterministic expansion, the number of
distinct blocks divided by their length tends to infinity if the initial
state is algebraic over curve periods. -/
theorem deterministic_growth (ha : α ≠ 0) (hα : ‖algebraMap K ℂ α‖ < 1)
    (hd : (Set.range d).Finite)
    (hy : ∀ i, y i = algebraMap K ℂ (f (d i)) + algebraMap K ℂ α * y (i+1))
    (hb : ∃ D : ℝ, ∀ i, ‖y i‖ ≤ D) (hdet : ∀ i j, y i = y j → d i = d j)
    (hz : IsAlgebraic PeriodComplex (y 0)) (hp : ¬ HasPeriodicTail d) :
    Tendsto (fun n : ℕ => (words d n : ℝ) / n) atTop atTop := by
  by_contra hs
  obtain ⟨i,j,hij,he⟩ := orbit_return ha hα hd hy hb hz hs
  have h (k : ℕ) : y (i+k) = y (j+k) := by
    induction k with
    | zero => exact he
    | succ k ih =>
      have heq := (hy (i+k)).symm.trans (ih.trans (hy (j+k)))
      rw [hdet _ _ ih, add_right_inj] at heq
      exact mul_left_cancel₀ ((map_ne_zero_iff _ (algebraMap K ℂ).injective).mpr ha) heq
  apply hp
  refine ⟨i,j-i,Nat.sub_pos_of_lt hij,fun k => ?_⟩
  change d (i+(k+(j-i))) = d (i+k)
  rw [show i+(k+(j-i)) = j+k by omega]
  exact (hdet _ _ (h k)).symm

/-- A finite kernel gives a linear bound in the kernel base. -/
theorem not_automatic_of_growth {q : ℕ} (hq : 1 < q)
    (hg : Tendsto (fun n : ℕ => (words d n : ℝ) / n) atTop atTop) :
    ¬ IsAutomatic q d := by
  intro h
  let B := q * ((Set.range d).ncard ^ (kernel q d).ncard) ^ 2
  obtain ⟨n,hn,hn'⟩ := ((hg.eventually (eventually_gt_atTop (B : ℝ))).and
    (eventually_gt_atTop 0)).exists
  have hh : (words d n : ℝ) / n ≤ B := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast h.words_le hq n hn'
  exact hn.not_ge hh

end TruthMines.BetaExpansions
