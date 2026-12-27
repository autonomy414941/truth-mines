module

public import TruthMines.Results.SymplecticTorus.Standard
public import TruthMines.Results.SymplecticTorus.Gain
public import TruthMines.Results.SymplecticTorus.Minors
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
  simp only [perm_apply,tangent_rows,he]

lemma positive : action.hasThird := by
  right
  refine ⟨s,0,tangent,zero_sector,?_,tangent_fixed s (Commute.refl s),
    fun h hc _ => tangent_fixed h hc⟩
  intro he
  have h : basis 0 = 0 := congrArg (fun v : T => v.val 1) he
  exact basis.ne_zero 0 h

theorem attained : Attained := by
  obtain ⟨_,h₂,_⟩ := Action.exact_dimensions positive zero_sector
  obtain ⟨_,h₃,_⟩ := Action.third_dim positive zero_sector
  exact ⟨T,inferInstance,inferInstance,inferInstance,lattice,inferInstance,inferInstance,
    action,dim,⟨s,0,zero_sector⟩,h₂,h₃⟩

end TruthMines.Results.SymplecticTorus.SumZero
