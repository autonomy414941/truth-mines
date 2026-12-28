/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.FrameTopology

/-!
# Local persistence of normalized row and fiber orders

An incompatible alignment stays impossible near the given pair.
At a compatible alignment six open spheres fix all signed orders.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical
open Finset

variable {v}

open Matrix
open scoped Matrix

namespace Geometry

open Filter Topology IsUltrametricDist
variable {X : Type} [TopologicalSpace X]

private lemma locally_fixed {f : X → LocalField v} (hf : Continuous f)
    {x : X} {m : ℤ} (hx : ‖f x‖ = v.step ^ (-m)) :
    ∀ᶠ y in 𝓝 x, ‖f y‖ = v.step ^ (-m) := by
  have hs := isOpen_sphere (0 : LocalField v) (zpow_pos v.step_pos (-m)).ne'
  have h := (hs.preimage hf).mem_nhds (x := x) (by simpa using hx)
  simpa only [Filter.eventually_iff,Set.preimage,Metric.sphere,Set.mem_ofPred_eq,dist_zero_right] using h

public lemma fixed_levels {p : X → Ambient v} (hp : Continuous p) (x : X)
    (hx : p x ∈ openOrbit v) :
    ∃ T κ : Levels, ∀ᶠ y in 𝓝 x, ∀ (T' κ' : Levels) w d,
      p y = coordinates v T' κ' w d → T' = T ∧ κ' = κ := by
  obtain ⟨T,κ,w,d,r,h⟩ := hx
  refine ⟨T,κ,?_⟩
  have hc (i : B) (j : Fin 2) : Continuous (fun y => (p y).1 i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hp.fst)
  by_cases he : ∀ i, (p x).1 i 1 = 0
  swap
  · push Not at he
    obtain ⟨i,hi⟩ := he
    filter_upwards [(hc i 1).continuousAt.eventually_ne hi] with y hy
    intro T' κ' w' d' he'
    exact (hy (by rw [he']; rfl)).elim
  rw [h] at he
  have hr := aligned_of_row he
  have he₁ : ∀ᶠ y in 𝓝 x, ∀ i : B, ‖(p y).1 i 0‖ = v.step ^ (-(T i)) := by
    refine eventually_all.mpr fun i => locally_fixed (hc i 0) ?_
    rw [h,hr.row_norm]
  have he₂ : ∀ᶠ y in 𝓝 x, ∀ i : B, ‖(p y).2 (tip i)‖ = v.step ^ (-(κ i)) := by
    refine eventually_all.mpr fun i => locally_fixed ((continuous_apply (tip i)).comp hp.snd) ?_
    simp only [Function.comp_apply,h,hr.tip_norm]
  filter_upwards [he₁,he₂] with y h₁ h₂
  intro T' κ' w' d' hy
  rw [hy] at h₁ h₂
  constructor
  · funext i
    have ht : ‖power v (T' i)‖ = v.step ^ (-(T i)) := h₁ i
    rw [norm_power] at ht
    exact neg_injective ((zpow_right_strictMono₀ v.one_lt_step).injective ht)
  · funext i
    have hk := h₂ i
    rw [coordinate_tip,norm_entry] at hk
    exact neg_injective ((zpow_right_strictMono₀ v.one_lt_step).injective hk)

end Geometry

end TruthMines.Results.TripleProductBasic
