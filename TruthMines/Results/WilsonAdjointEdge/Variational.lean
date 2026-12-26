module
public import TruthMines.Results.WilsonAdjointEdge.Quadratic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Maximal dimensions of low-energy subspaces and the restriction principle. -/

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory Matrix
open MeasureTheory Metric Filter Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace

namespace TruthMines.Results.WilsonAdjointEdge
@[expose] public section
noncomputable section


variable {L : ℕ+} {U : Config L} {E : ℝ}

def Low (U : Config L) (E : ℝ) (W : Submodule ℝ (Field L)) : Prop :=
  ∀ v ∈ W, energy U v ≤ E * mass v

def levels (U : Config L) (E : ℝ) : Set ℕ :=
  {n | ∃ W : Submodule ℝ (Field L), Module.finrank ℝ W = n ∧ Low U E W}

theorem levels_bound {n : ℕ} (h : n ∈ levels U E) : n ≤ Module.finrank ℝ (Field L) := by
  obtain ⟨W,rfl,-⟩ := h
  exact W.finrank_le

theorem levels_bdd (U : Config L) (E : ℝ) : BddAbove (levels U E) :=
  ⟨_, fun _ h => levels_bound h⟩

theorem zero_level (U : Config L) (E : ℝ) : 0 ∈ levels U E := by
  refine ⟨⊥, by simp, ?_⟩
  intro v hv
  rw [Submodule.mem_bot] at hv
  simp [hv]

theorem count_attained (U : Config L) (E : ℝ) : count U E ∈ levels U E :=
  Nat.sSup_mem ⟨0, zero_level U E⟩ (levels_bdd U E)

theorem count_bounded (U : Config L) (E : ℝ) : count U E ≤ Module.finrank ℝ (Field L) :=
  levels_bound (count_attained U E)

theorem count_lower {n : ℕ} (h : n ∈ levels U E) : n ≤ count U E :=
  le_csSup (levels_bdd U E) h

theorem count_restrict {ι : Type} [Fintype ι] (p : ι → Vertex L)
    (h : ∀ v : Field L, energy U v ≤ E * mass v → (∀ i, v (p i) = 0) → v = 0) :
    count U E ≤ Fintype.card ι * 3 := by
  obtain ⟨W,hw,he⟩ := count_attained U E
  let T : W →ₗ[ℝ] (ι → Fin 3 → ℝ) :=
    { toFun := fun v i => v.val (p i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun v hv => Subtype.ext (h _ (he _ v.property) (fun i => congrFun hv i))
  rw [← hw]
  apply (LinearMap.finrank_le_finrank_of_injective hi).trans
  simp [Module.finrank_pi_fintype]

end
end
end TruthMines.Results.WilsonAdjointEdge
