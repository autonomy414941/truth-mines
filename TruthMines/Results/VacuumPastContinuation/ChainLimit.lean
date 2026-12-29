module

public import TruthMines.Results.VacuumPastContinuation.CausalDistance
public import TruthMines.Results.VacuumPastContinuation.CompactVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Convergence of every future causal chain in a compact future portion -/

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

open TruthMines.Results.VacuumCurvatureContinuation.Radial

theorem monotone_limit {X : Type*} [TopologicalSpace X] {Z : Set X}
    (hc : IsCompact (closure Z)) {γ : ℝ → X} (hγ : ∀ t, 0 ≤ t → γ t ∈ Z)
    {f : X → ℝ} (hf : Continuous f)
    (hm : ∀ a b, 0 ≤ a → a < b → f (γ a) ≤ f (γ b)) :
    ∃ l : ℝ, Tendsto (f ∘ γ) atTop (𝓝 l) := by
  let g (t : ℝ) := f (γ (max 0 t))
  have hg : Monotone g := by
    intro a b h
    rcases (max_le_max (le_refl 0) h).eq_or_lt with e|e
    · simp only [g,e,le_refl]
    exact hm _ _ (le_max_left _ _) e
  have hb : BddAbove (range g) := by
    refine (hc.bddAbove_image hf.continuousOn).mono ?_
    rintro _ ⟨t,rfl⟩
    exact ⟨_,subset_closure (hγ _ (le_max_left 0 t)),rfl⟩
  refine ⟨_,(tendsto_atTop_ciSup hg hb).congr' ?_⟩
  filter_upwards [eventually_ge_atTop 0] with t ht
  simp [g,max_eq_right ht]

variable {X : Type*} [TopologicalSpace X] {P : Presentation X} {S₀ : Set X} {c : Chart X}
  {D : Set X} {A : ℝ → ℝ} (B : Bounds P S₀ c D A)

include B

theorem Bounds.chains (hc : IsCompact (closure (futurePart P S₀ D))) : chainsClose P S₀ D := by
  intro γ hγ hr
  obtain ⟨K,hK,h⟩ := B.pinched
  have he (i : Idx) : Continuous (fun p : X => c p i) :=
    (EuclideanSpace.proj i : V →L[ℝ] ℝ).continuous.comp B.continuous
  obtain ⟨t,ht⟩ := monotone_limit hc hγ (he 0) (fun a b ha hab =>
    (B.increasing (hr a b ha hab)).le)
  have hv (i : Idx) : ∃ z : ℝ, Tendsto (fun r => c (γ r) i) atTop (𝓝 z) := by
    have hm : Continuous (fun p : X => c p i + K * c p 0) := (he i).add
      (continuous_const.mul (he 0))
    have hl (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) :
        c (γ a) i + K * c (γ a) 0 ≤ c (γ b) i + K * c (γ b) 0 := by
      have hd := B.distance hK h (hγ a ha) (hγ b (ha.trans hab.le)).1 (hr a b ha hab) i
      linarith [(abs_le.mp hd).1]
    obtain ⟨z,hz⟩ := monotone_limit hc hγ hm hl
    refine ⟨z-K*t,?_⟩
    simpa only [Function.comp_def,add_sub_cancel_right] using hz.sub (ht.const_mul K)
  choose v hu using hv
  have hv' : Tendsto (c ∘ γ) atTop (𝓝 (vec v)) :=
    (vec.continuous.tendsto v).comp
      (show Tendsto (fun r i => c (γ r) i) atTop (𝓝 v) from tendsto_pi_nhds.mpr hu)
  have hm : vec v ∈ c '' closure (futurePart P S₀ D) := by
    apply (hc.image B.continuous).isClosed.mem_of_tendsto hv'
    filter_upwards [eventually_ge_atTop 0] with r hr' using ⟨_,subset_closure (hγ r hr'),rfl⟩
  obtain ⟨p,_,heq⟩ := hm
  have hx : vec v ∈ c.target := heq ▸ c.map_source (B.source p)
  refine ⟨_,((c.continuousOn_symm.continuousAt (c.open_target.mem_nhds hx)).tendsto.comp hv').congr' ?_⟩
  exact Eventually.of_forall fun _ => c.left_inv (B.source _)

end Geometry

end TruthMines.Results.VacuumPastContinuation
