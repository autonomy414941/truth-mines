module

public import TruthMines.Results.VacuumCumulativeContinuation.Statement
import TruthMines.Results.VacuumCumulativeContinuation.Bridge
import TruthMines.Results.VacuumCumulativeContinuation.Continuation
import TruthMines.Results.VacuumShrinkingEndContinuation.ModelChecks
import Mathlib.Tactic.Linarith

/-! # Cumulative normal deformation at a shrinking end of a maximal vacuum spacetime -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCumulativeContinuation

open TruthMines.VacuumShrinkingEndContinuation

/-- Joint nonvacuity in a nonflat maximal development, with the same
predicates and the same observer as in the public statement. -/
private theorem realized (ε : ℝ) (hε : 0 < ε) :
    ∃ (P : Presentation V) (S₀ : Set V), maximal P S₀ ∧
      (∃ Φ : V → V, Nonempty (Window P S₀ 1 32 Φ) ∧ smallGrowth (form P Φ) 1 ε) ∧
      ∃ e ∈ P.charts, e.target = univ ∧
        ∀ q : V, Coordinate.riemann dx (Coordinate.christoffel dx (P.metric e)) q 0 1 0 1 ≠ 0 := by
  let D := kasnerDevelopment4
  let Φ := kasnerWindowMap4
  refine ⟨present D,D.cauchySlice,present_maximal kasnerDevelopment4_isMaximal,
    ⟨Φ,⟨fromCone kasnerWindow4⟩,?_⟩,OpenPartialHomeomorph.refl V,?_,rfl,
      fun q => (riemann4_kasnerLogMetric4_0101 q).2⟩
  · have h (t : ℝ) (ht : t ∈ times 1) : high (D.pullbackMetric Φ) t ≤ 1 := by
      refine csSup_le ⟨_,0,Metric.mem_closedBall_self (neg_nonneg.mpr ht.2.le),rfl⟩ ?_
      rintro _ ⟨x,_,rfl⟩
      dsimp only [D,Φ,observerDeformationNorm4]
      rw [observerDeformationNormSq4_kasnerWindow]
      apply Real.sqrt_le_iff.mpr
      rw [one_pow]
      exact ⟨zero_le_one,Real.exp_le_one_iff.mpr (by change -6 * (1/2+1/30*t) ≤ 0;linarith [ht.1])⟩
    refine ⟨1,fun a ha => ?_⟩
    have ht : -a ∈ times 1 := ⟨neg_le_neg ha.2,neg_lt_zero.mpr ha.1⟩
    have hi := intervalIntegral.integral_mono_on ht.1
      ((high_cont kasnerWindow4 ht).intervalIntegrable_of_Icc ht.1 (μ := volume))
      intervalIntegrable_const (fun _ hs => h _ (in_past ht hs))
    rw [intervalIntegral.integral_const,smul_eq_mul] at hi
    have hn := mul_nonneg hε.le (Real.log_nonneg ((le_div_iff₀ ha.1).mpr
      (by simpa using ha.2 : 1*a ≤ 1)))
    exact hi.trans (by linarith [ha.1])
  · exact Set.mem_singleton _

public theorem cumulativeContinuation.{u} : Claim.cumulativeContinuation.{u} := by
  intro Λ hΛ
  refine ⟨threshold (4*Λ),threshold_pos (by linarith),?_⟩
  intro X _ _ _ _ P S₀ hm R hR Φ W hb
  apply endpoint (maximal_dev hm) hR hΛ (W.toCone hm.1)
  obtain ⟨C,hc⟩ := hb
  rw [peak_eq hm.1] at hc
  refine ⟨C,fun t ht => ?_⟩
  have hi := hc (-t) ⟨neg_pos.mpr ht.2,neg_le.mpr ht.1⟩
  rw [neg_neg] at hi
  exact hi

end TruthMines.Results.VacuumCumulativeContinuation
