module

public import TruthMines.Results.VacuumPastContinuation.Signal
public import TruthMines.Results.VacuumPastContinuation.DelayIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite integral of the actual supremum suffices even when the sections jump -/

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

variable {X : Type*} [TopologicalSpace X] {P : Presentation X} {S₀ : Set X} {c : Chart X}
  {D : Set X} (B : Origin P S₀ c D)

include B

theorem Origin.rising : Rising (signal P c D) := by
  constructor
  · obtain ⟨M,hM,h⟩ := B.upper (by norm_num : (0:ℝ) < 1/4)
    exact ⟨M,fun t ht => (ENNReal.toReal_mono ENNReal.ofReal_ne_top (h t ht)).trans_eq
      (ENNReal.toReal_ofReal hM)⟩
  intro a ha
  have hc := (B.comp_strip a).uniformContinuousOn_of_continuous (B.cont_strip ha)
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp hc 1 zero_lt_one
  refine ⟨δ,hδ,?_⟩
  intro t ht u hs htu
  have hp := ha.trans_le ht.1
  have hn := add_nonneg (signal_nn (P := P) (c := c) (D := D) u) zero_le_one
  apply (ENNReal.le_ofReal_iff_toReal_le (B.finite ⟨hp,ht.2⟩) hn).mp
  apply density_bound
  intro x hx w hw v hv
  have hx' : x ∈ closure (labels c D 1) := subset_closure (B.vertical hp ht.2 hx)
  have he : dist (t,x,w,v) (u,x,w,v) < δ := by
    rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg,dist_comm,Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr hs.1)]
    exact htu
  have hd := hu (t,x,w,v) ⟨ht,hx',hw,hv⟩ (u,x,w,v) ⟨⟨ht.1.trans hs.1,hs.2⟩,hx',hw,hv⟩ he
  rw [Real.dist_eq] at hd
  have hu' := B.compare ⟨hp.trans_le hs.1,hs.2⟩ (B.vertical hp hs.1 hx) hw hv
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans hd.le) |>.trans (add_le_add_left hu' _)

theorem Origin.realize (hi : integrated P c D < ⊤) : finiteVariation P c D := by
  obtain ⟨A,hc,ha,h⟩ := B.rising.majorant
    (fun s hs => ENNReal.ofReal_toReal (B.finite hs)) (fun _ _ => signal_nn _) hi
  refine ⟨A,hc,ha,fun s hs => ⟨(signal_nn _).trans (h s hs),?_⟩⟩
  intro x hx
  exact B.test_all (q := event (-s) x) (neg_lt_zero.mpr hs.1)
    (fun _ hw _ hv => (B.compare hs hx hw hv).trans (h s hs))

omit B in
theorem Slice.finite_cost (H : Slice P S₀ c) (h : finiteVariation P c D) :
    integrated P c D < ⊤ := by
  obtain ⟨A,_,hi,hA⟩ := h
  have hn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] A :=
    (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun _ hs => (hA _ hs).1)
  apply lt_of_le_of_lt _ ((hasFiniteIntegral_iff_ofReal hn).mp hi.2)
  refine setLIntegral_mono' measurableSet_Ioc fun s hs => density_bound ?_
  intro x hx w hw v hv
  have ht := H.block (q := event (-s) x) (neg_lt_zero.mpr hs.1)
  exact (test_iff ht hw hv).mpr ((hA _ hs).2 x hx w v)

end Geometry

end TruthMines.Results.VacuumPastContinuation
