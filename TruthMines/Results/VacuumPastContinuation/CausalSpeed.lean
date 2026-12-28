module

public import TruthMines.Results.VacuumPastContinuation.Speed
public import TruthMines.Results.VacuumPastContinuation.FuturePart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform coordinate speeds on the entire future portion of the past set -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumPastContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCurvatureContinuation
open TruthMines.Results.VacuumCurvatureContinuation.Fermi
open TruthMines.Results.VacuumCurvatureContinuation.Frame
open Travel
namespace Geometry

theorem Pinch.coordinate {m : Mat} {K : ℝ} (hp : Pinch m K) (hm : Block m) (hk : 1 ≤ K)
    {v : V} (hv : 0 < v 0) (hc : quad m v ≤ 0) (i : Idx) : |v i| ≤ K * v 0 := by
  cases i using Fin.cases with
  | zero =>
    rw [abs_of_pos hv]
    exact le_mul_of_one_le_left hv.le hk
  | succ j =>
    have ht := hp.fast hm hk ((hm.test _ hv).mp hc)
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_neg,abs_of_pos hv,inv_mul_le_iff₀ hv,
      mul_comm] at ht
    have hi := PiLp.norm_apply_le (space v) j
    rw [Real.norm_eq_abs] at hi
    exact hi.trans ht

variable {X : Type*} [TopologicalSpace X] {P : Presentation X} {S₀ : Set X} {c : Chart X}
  {D : Set X} {A : ℝ → ℝ} (B : Bounds P S₀ c D A)

include B

theorem Bounds.pinched : ∃ K : ℝ, 1 ≤ K ∧
    ∀ p ∈ futurePart P S₀ D, Pinch (form P c.symm (c p)) K := by
  obtain ⟨L,hL,h⟩ := B.heights
  refine ⟨_,Real.one_le_exp_iff.mpr hL,?_⟩
  intro p hp
  obtain ⟨hs,hx⟩ := B.coordinates hp
  apply (B.block (B.negative p)).pinch
  simpa only [neg_neg,reassemble] using h _ hs _ hx

theorem Bounds.speed {K : ℝ} (hk : 1 ≤ K)
    (h : ∀ p ∈ futurePart P S₀ D, Pinch (form P c.symm (c p)) K)
    {a b : ℝ} {γ : ℝ → X}
    (hγ : IsFutureCausalSegmentAtlas4 (asDevelopment P B.marked).atlas
      (asDevelopment P B.marked).gChart (asDevelopment P B.marked).timeVec a b γ)
    (hp : γ a ∈ futurePart P S₀ D) (hq : γ b ∈ D) :
    ∀ᵐ s : ℝ, s ∈ Ioo a b → ∀ i : Idx, |deriv (fun t => c (γ t) i) s| ≤
      K * deriv (fun t => c (γ t) 0) s := by
  have hd := (compatible_chart_props_of_isFutureCausalSegment
    (asDevelopment P B.marked) ((compatible_iff P).mp B.ok) hγ le_rfl hγ.le_ab le_rfl
    (fun t _ => B.source (γ t))).2
  filter_upwards [hd] with t ht hs
  have ha : reaches P (γ a) (γ t) := (reaches_iff P B.marked).mpr
    ⟨a,t,γ,hs.1,hγ.restrict le_rfl hs.1.le hs.2.le,rfl,rfl⟩
  have hb : reaches P (γ t) (γ b) := (reaches_iff P B.marked).mpr
    ⟨t,b,γ,hs.2,hγ.restrict hs.1.le hs.2.le le_rfl,rfl,rfl⟩
  have hx : γ t ∈ futurePart P S₀ D :=
    ⟨B.prior _ _ hb hq,B.above.mp ((B.above.mpr hp.2).trans (B.increasing ha).le)⟩
  have hh := (B.oriented (c.map_source (B.source _)) (ht hs).1).mp (ht hs).2
  exact (h _ hx).coordinate (B.block (B.negative _)) hk
    (v := Radial.vec (fun i => deriv (fun r => c (γ r) i) t)) hh (ht hs).1

end Geometry

end TruthMines.Results.VacuumPastContinuation
