module

public import TruthMines.Results.SparseFractions.Homogeneous
import Mathlib.Tactic.LinearCombination

/-!
# Recovering polynomial vanishing from the independent parameters

A nonsingular two by two matrix sends the moving first column to all
projective directions except one. On an infinite Cartesian grid this
tests the whole polynomial.
-/

@[expose] public section
noncomputable section

namespace TruthMines.SparseFractions

open TruthMines.Core.NumberTheory.ContinuedFractions
open Filter Finset
open scoped Classical Topology

open MvPolynomial

variable {I K : Type} [Fintype I] [Field K] [Infinite K]

private theorem many (G : Mat K) (hg : G.det ≠ 0) :
    {x : K | G 1 1 - x * G 0 1 ≠ 0}.Infinite := by
  refine (Set.finite_singleton (G 1 1 / G 0 1)).infinite_compl.mono ?_
  intro x hx he
  have heq : G 1 1 = x * G 0 1 := sub_eq_zero.mp he
  have hv : G 0 1 ≠ 0 := by
    intro h
    apply hg
    simp [Matrix.det_fin_two,heq,h]
  exact hx ((eq_div_iff hv).mpr heq.symm)

omit [Infinite K] in
private theorem choose_line (G : Mat K) (hg : G.det ≠ 0) (x : K)
    (hx : G 1 1 - x * G 0 1 ≠ 0) :
    ∃ t : K, let M := G * (1 + lower t)
             M 0 0 ≠ 0 ∧ M 1 0 / M 0 0 = x := by
  let t := (x * G 0 0 - G 1 0) / (G 1 1 - x * G 0 1)
  have he : t * (G 1 1 - x * G 0 1) = x * G 0 0 - G 1 0 := div_mul_cancel₀ _ hx
  have hn : G 0 0 + G 0 1 * t ≠ 0 := by
    intro h
    apply hg
    rw [Matrix.det_fin_two]
    linear_combination (G 1 1 - x * G 0 1) * h - G 0 1 * he
  refine ⟨t,?_⟩
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply,lower]
  simp
  exact ⟨hn,(div_eq_iff hn).mpr (by linear_combination he)⟩

theorem form_detects (P : MvPolynomial I K) (G : I → Mat K) (hg : ∀ i, (G i).det ≠ 0)
    (hf : ∀ w : I → K, form P (assembled P.totalDegree
        (fun i => G i * (1 + lower (w i)))) = 0) : P = 0 := by
  refine funext_set (fun i => {x | G i 1 1 - x * G i 0 1 ≠ 0}) (fun i => many _ (hg i)) ?_
  intro x hx
  choose t ht using fun i => choose_line (G i) (hg i) (x i) (hx i (Set.mem_univ _))
  let M (i : I) := G i * (1 + lower (t i))
  have he : form P (assembled P.totalDegree M) = 0 := hf t
  have hv : (fun i => M i 1 0 / M i 0 0) = x := funext fun i => (ht i).2
  rw [form_zero P M (fun i => (ht i).1),hv] at he
  rw [map_zero,he]

end TruthMines.SparseFractions
