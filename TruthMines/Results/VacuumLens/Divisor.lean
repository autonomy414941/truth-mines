module

public import TruthMines.Results.VacuumLens.Principal
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Clearing the denominator for the explicit examples
-/

public section

namespace TruthMines.Results.VacuumLens

open Finset


open Filter Topology Polynomial

namespace Clears

variable {s : Finset ℝ} {h a : ℝ}

private theorem one (ha : a ∈ s) (c : ℝ) (h : ℝ) : Clears s h (fun x => c/(x-a)) := by
  refine ⟨mult h * divisor (s.erase a) * C c,fun x hx => ?_⟩
  have hn : x-a ≠ 0 := sub_ne_zero.mpr fun he => hx (he.symm ▸ ha)
  rw [← mul_prod_erase _ (fun i => x-i) ha,eval_mul,eval_mul,eval_C,mult_eval,eval_divisor]
  field_simp

theorem sum (s : Finset ℝ) (h : ℝ) (r : ℝ → ℝ) :
    Clears s h (fun x => ∑ a ∈ s, r a/(x-a)) := by
  have hs (u : Finset ℝ) (hu : u ⊆ s) :
      Clears s h (fun x => ∑ a ∈ u, r a/(x-a)) := by
    induction u using Finset.induction_on with
    | empty => simpa using polynomial s h 0
    | @insert a u ha ih =>
      simp only [sum_insert ha]
      exact (one (hu (mem_insert_self a u)) (r a) h).add
        (ih ((subset_insert a u).trans hu))
  exact hs s (Subset.refl _)

theorem square (hz : 0 ∈ s) {c : ℝ} (hc : h ≠ 0 → c=0) :
    Clears s h (fun x => c/x^2) := by
  by_cases hh : h=0
  · refine ⟨divisor (s.erase 0)*C c,fun x hx => ?_⟩
    have hn : x≠0 := fun he => hx (he.symm ▸ hz)
    rw [ite_eq_left hh,← mul_prod_erase _ (fun i => x-i) hz,sub_zero,
      eval_mul,eval_C,eval_divisor]
    field_simp
  simpa [hc hh] using polynomial s h 0

end Clears

namespace Expansion
variable {s : Finset ℝ} {h b : ℝ} {F : ℝ → Mat} (p : Expansion s h b F)
include p

theorem clears (hz : 0 ∈ s) (i j : Fin 3) : Clears s h (fun x => F x i j) := by
  have hc : Clears s h (fun x => p.D i j/x^2) :=
    Clears.square hz fun hh => by rw [p.extra hh]; rfl
  obtain ⟨q,hq⟩ := ((Clears.part s h b i j).add (Clears.sum s h (fun a => p.R a i j))).add hc
  exact ⟨q,fun x hx => by dsimp only; rw [p.value x hx]; exact hq x hx⟩

theorem infinity (i j : Fin 3) :
    Tendsto (fun x => F x i j - affine b x i j) atTop (𝓝 0) := by
  refine (Clears.small s (fun a => p.R a i j) (p.D i j)).congr' ?_
  filter_upwards [Clears.avoid s _ eventually_ne_atTop] with x hx
  rw [p.value x hx]
  ring

end Expansion

end TruthMines.Results.VacuumLens
