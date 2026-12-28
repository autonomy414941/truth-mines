module

public import TruthMines.Results.VacuumHarmonicContinuation.ComponentBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! # Vacuum recovery from the components with one time index -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open TruthMines.Results.VacuumCumulativeContinuation.Polar
namespace Clock

private theorem skew_bound {v : Fin 6 → ℝ} {x : ℝ} (h : ∀ i, |v i| ≤ x) (i j : Idx) :
    |Polar.skew v i j| ≤ x := by
  have hx := (abs_nonneg _).trans (h 0)
  fin_cases i <;> fin_cases j <;> simp [Polar.skew] <;> first | exact h _ | exact hx

private theorem spatial_block {M : Blocks} (hm : ∀ i j, M i j = M j i)
    (h : ∀ i j, Polar.trace (expand M) i j = 0) :
    M 3 3 = -M 0 0 ∧ M 4 4 = -M 1 1 ∧ M 5 5 = -M 2 2 ∧
    M 3 4 = -M 0 1 ∧ M 3 5 = -M 0 2 ∧ M 4 5 = -M 1 2 := by
  have h₀ := h 0 0
  have h₁ := h 1 1
  have h₂ := h 2 2
  have h₃ := h 3 3
  have e₁ := h 1 2
  have e₂ := h 1 3
  have e₃ := h 2 3
  norm_num [Polar.trace,expand,Polar.skew] at h₀ h₁ h₂ h₃ e₁ e₂ e₃
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
    linarith only [h₀,h₁,h₂,h₃,e₁,e₂,e₃,hm 3 4,hm 3 5,hm 4 5]

private theorem table_bound {W : Entries} {x : ℝ}
    (hs : ∀ i j k l, W i j k l = -W j i k l) (he : ∀ i j k l, W i j k l = W k l i j)
    (hr : ∀ i j, Polar.trace W i j = 0)
    (h : ∀ i j k, |W 0 i j k| ≤ x) : ∀ i j, |Polar.take W i j| ≤ x := by
  have hm := take_symmetric he
  obtain ⟨a,b,c,d,e,f⟩ := spatial_block hm (by rwa [rebuild hs he])
  have via {u v : ℝ} (e' : u = -v) (h' : |v| ≤ x) : |u| ≤ x := by rwa [e',abs_neg]
  intro i j
  fin_cases i <;> fin_cases j
  all_goals first
    | exact h _ _ _
    | rw [hm]; exact h _ _ _
    | exact via a (h _ _ _)
    | exact via b (h _ _ _)
    | exact via c (h _ _ _)
    | exact via d (h _ _ _)
    | exact via e (h _ _ _)
    | exact via f (h _ _ _)
    | exact via (hm 4 3 |>.trans d) (h _ _ _)
    | exact via (hm 5 3 |>.trans e) (h _ _ _)
    | exact via (hm 5 4 |>.trans f) (h _ _ _)

theorem recover_fits {W : Arr 4} {x : ℝ}
    (hs : Symmetries W) (hr : crossTr W = 0)
    (h : ∀ i j k, |entries W 0 i j k| ≤ x) : Fits W x := by
  have ht (i j : Idx) : Polar.trace (entries W) i j = 0 := by
    have hh : ∑ a, sign a * entries W a i a j = 0 := congrFun hr ![i,j]
    norm_num [sign,Fin.sum_univ_four] at hh
    exact hh
  have hu := table_bound hs.left hs.pair_eq ht h
  have hx (i j k l : Idx) : |entries W i j k l| ≤ x := by
    rw [← rebuild hs.left hs.pair_eq]
    exact skew_bound (fun a => skew_bound (hu a) k l) i j
  intro I
  have hi : I = ![I 0,I 1,I 2,I 3] := by funext k; fin_cases k <;> rfl
  rw [hi]
  exact hx _ _ _ _

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
