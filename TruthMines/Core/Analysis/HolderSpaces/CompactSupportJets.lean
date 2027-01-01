/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Analysis.HolderSpaces.CompactJets
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # Compactness of bounded Hölder jets with common compact support -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Filter Metric
open scoped NNReal Topology BoundedContinuousFunction

namespace TruthMines.Core.Analysis.HolderSpaces

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {m : ℕ} {α : ℝ≥0}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem BoundedHolder.jet_eq_zero_off_closed (u : BoundedHolder E F m α)
    {K : Set E} (hK : IsClosed K) (hu : ∀ x ∉ K,u x=0)
    (j : Fin (m+1)) {x : E} (hx : x ∉ K) :
    u.val.1 j x = 0 := by
  have he : (u : E→F) =ᶠ[𝓝 x] (fun _=>0) := by
    filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
    exact hu y hy
  rw [← BoundedHolder.iteratedFDeriv_eq_jet]
  rw [(he.iteratedFDeriv ℝ j.val).eq_of_nhds,iteratedFDeriv_fun_zero]
  rfl

/-- Sequential compactness in the uniform topology of all stored jets,
with the limit retaining its original big Hölder bound. -/
theorem exists_subseq_compactSupportJets [CompleteSpace F] (hα : 0<α) (hα₁ : α≤1)
    (u : ℕ→BoundedHolder E F m α) (C : ℝ≥0) (hu : ∀ n,‖u n‖≤(C:ℝ))
    (K : Set E) (hK : IsCompact K) (hs : ∀ n x,x∉K → u n x=0) :
    ∃ (v : BoundedHolder E F m α) (φ : ℕ→ℕ),StrictMono φ ∧ ‖v‖≤(C:ℝ) ∧
      ∀ j,Tendsto (fun n=>(u (φ n)).val.1 j) atTop (𝓝 (v.val.1 j)) := by
  apply exists_subseq_uniformJets hα hα₁ u C hu (insert 0 K) (hK.insert 0)
  intro a b j x
  by_cases hx : x∈K
  · exact ⟨x,mem_insert_of_mem _ hx,le_rfl⟩
  · refine ⟨0,mem_insert _ _,?_⟩
    rw [(u a).jet_eq_zero_off_closed hK.isClosed (hs a) j hx,
      (u b).jet_eq_zero_off_closed hK.isClosed (hs b) j hx,dist_self]
    exact dist_nonneg

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem BoundedHolder.tendsto_eval_from_zeroJet
    {u : ℕ→BoundedHolder E F m α} {v : BoundedHolder E F m α}
    (h : Tendsto (fun n=>(u n).val.1 0) atTop (𝓝 (v.val.1 0))) (x : E) :
    Tendsto (fun n=>u n x) atTop (𝓝 (v x)) := by
  have hh := (continuous_eval_const x).continuousAt.tendsto.comp h
  exact (continuousMultilinearCurryFin0 ℝ E F).continuous.continuousAt.tendsto.comp hh

end TruthMines.Core.Analysis.HolderSpaces
end
