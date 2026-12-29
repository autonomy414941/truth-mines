module

public import TruthMines.Results.SymplecticTorus.Standard
public import TruthMines.Results.SymplecticTorus.Fixed
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Group
import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section
noncomputable section

open Module
open scoped RealInnerProductSpace

namespace TruthMines.Results.SymplecticTorus.SumZero

lemma normal : action.normal s = LinearMap.range root := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact ⟨_,(difference x).symm⟩
  · rintro _ ⟨x,rfl⟩
    refine ⟨(1/2 : ℝ) • root x, ?_⟩
    rw [map_smul]
    change (1/2 : ℝ) • (root x - perm s (root x)) = root x
    rw [difference,root_rows]
    change (1/2 : ℝ) • root (x - -x) = root x
    rw [map_sub,map_neg]
    module

lemma zero_sector : action.sector s 0 := by
  have hi : Function.Injective root := by
    intro x y he
    exact congrArg (fun u : T => u.val 1) he
  constructor
  · rw [normal,← (LinearEquiv.ofInjective root hi).finrank_eq, finrank_euclideanSpace_fin]
  · change perm s 0 + 0 - 0 ∈ lattice
    simp

def tangent : T := chart.symm (basis 0, - (2:ℝ) • basis 0)

lemma tangent_rows (k : Fin 3) : tangent.val k =
    if k = 2 then -(2:ℝ) • basis 0 else basis 0 := by
  fin_cases k
  · change -(basis 0) - (-(2:ℝ)) • basis 0 = basis 0
    module
  · rfl
  · rfl

lemma tangent_fixed (h : P) (hc : Commute h s) : perm h tangent = tangent := by
  have e : s (h⁻¹ 2) = h⁻¹ 2 := congrArg (fun g : P => g 2) hc.inv_left.eq.symm
  have hn : h⁻¹ 2 = 2 := by
    generalize h⁻¹ 2 = i at *
    fin_cases i <;> first | rfl | exact ((by decide : s 0 ≠ 0) e).elim | exact ((by decide : s 1 ≠ 1) e).elim
  apply Subtype.ext
  apply PiLp.ext
  intro i
  have he : h⁻¹ i = 2 ↔ i = 2 :=
    ⟨fun hi => (h⁻¹).injective (hi.trans hn.symm),fun hi => hi.symm ▸ hn⟩
  change tangent.val (h⁻¹ i) = tangent.val i
  simp only [tangent_rows,he]

end TruthMines.Results.SymplecticTorus.SumZero
