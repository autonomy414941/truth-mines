module

public import TruthMines.Results.VacuumPastContinuation.Statement
import TruthMines.Results.VacuumPastContinuation.Supremum
import TruthMines.Results.VacuumPastContinuation.ChainLimit
import TruthMines.Results.VacuumPastContinuation.Escape
import TruthMines.Results.VacuumPastContinuation.Exclusion
import Mathlib.Tactic.TFAE
import TruthMines.Results.VacuumPastContinuation.PointPast
import TruthMines.Results.VacuumPastContinuation.KasnerSplitting

/-! # An integral continuation criterion on arbitrary causal past sets -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumPastContinuation

open TruthMines.VacuumShrinkingEndContinuation

/-- Joint realization on a nonflat maximal vacuum development. The past
contains both a point on the marking and a strict causal successor. -/
private theorem realized :
    ∃ (P : Presentation V) (S₀ : Set V), maximal P S₀ ∧
      (∃ c : Chart V, Splitting P S₀ c ∧ ∃ D, past P D ∧ IsCompact (closure (D ∩ S₀)) ∧
        integrated P c D < ⊤ ∧ ∃ p ∈ S₀, p ∈ D ∧ ∃ q ∈ D, reaches P p q) ∧
      ∃ e ∈ P.charts, e.target = univ ∧
        ∀ q : V, Coordinate.riemann dx (Coordinate.christoffel dx (P.metric e)) q 0 1 0 1 ≠ 0 := by
  have hm : maximal Example.P Example.initial := present_maximal kasnerDevelopment4_isMaximal
  have H : Geometry.Slice Example.P Example.initial Example.chart := ⟨Example.splitting,hm.1⟩
  refine ⟨_,_,hm,⟨_,Example.splitting,H.realization⟩,OpenPartialHomeomorph.refl V,?_,rfl,
    fun q => (riemann4_kasnerLogMetric4_0101 q).2⟩
  exact Set.mem_singleton _

open Geometry

/-- The infimal dimensionless variation and the single-splitting integral
detect exactly whether a compact-trace past set admits a future chain
without an endpoint in the given maximal vacuum development. -/
public theorem pastContinuation.{u} : Claim.pastContinuation.{u} := by
  intro X _ _ _ _ P S₀ hm c h D hp ht
  have H : Slice P S₀ c := ⟨h,hm.1⟩
  have B : Origin P S₀ c D := ⟨H,hp,ht⟩
  tfae_have 1 → 2 := fun hi =>
    lt_of_le_of_lt (iInf_le_of_le c (iInf_le_of_le h le_rfl)) hi
  tfae_have 2 → 3 := by
    intro hi
    unfold variation at hi
    obtain ⟨e,he⟩ := iInf_lt_iff.mp hi
    obtain ⟨hs,hv⟩ := iInf_lt_iff.mp he
    have G : Origin P S₀ e D := ⟨⟨hs,hm.1⟩,hp,ht⟩
    rw [G.part]
    exact G.precompact hm hp ht (G.realize hv)
  tfae_have 3 → 1 := by
    intro hc
    rw [H.part] at hc
    exact H.finite_cost (H.compact_finite hc)
  tfae_have 3 → 4 := by
    intro hc
    have hc' := hc
    rw [H.part] at hc'
    obtain ⟨A,ha,hi,hb⟩ := H.compact_finite hc'
    have hA : Bounds P S₀ c D A := ⟨B,ha,hi,fun _ hs => (hb _ hs).1,fun _ hs => (hb _ hs).2⟩
    exact hA.chains hc
  tfae_have 4 → 3 := B.chain_escape
  tfae_finish

end TruthMines.Results.VacuumPastContinuation
