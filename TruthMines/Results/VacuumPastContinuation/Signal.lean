module

public import TruthMines.Results.VacuumPastContinuation.Trace
public import TruthMines.Results.VacuumPastContinuation.TestContinuity
public import TruthMines.Results.VacuumPastContinuation.LocalMajorant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The actual observer norm supremum is bounded on each regular strip -/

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

open scoped ENNReal

variable {X : Type*} [TopologicalSpace X] {P : Presentation X} {S₀ : Set X} {c : Chart X}
  {D : Set X} (B : Origin P S₀ c D)

def signal (P : Presentation X) (c : Chart X) (D : Set X) (s : ℝ) := (density P c D s).toReal

theorem signal_nn (s : ℝ) : 0 ≤ signal P c D s := ENNReal.toReal_nonneg

theorem density_bound {s M : ℝ} (h : ∀ x ∈ labels c D s, ∀ w ∈ unit, ∀ v ∈ unit,
    test (form P c.symm) (event (-s) x) w v ≤ M) :
    density P c D s ≤ ENNReal.ofReal M := by
  unfold density
  exact iSup_le fun x => iSup_le fun hx => iSup_le fun w => iSup_le fun hw =>
    iSup_le fun v => iSup_le fun hv => ENNReal.ofReal_le_ofReal
      (h x hx w (mem_sphere_zero_iff_norm.mpr hw) v (mem_sphere_zero_iff_norm.mpr hv))

theorem probe_le {s : ℝ} {x : Space} (hx : x ∈ labels c D s) {w v : V}
    (hw : w ∈ unit) (hv : v ∈ unit) :
    ENNReal.ofReal (test (form P c.symm) (event (-s) x) w v) ≤ density P c D s := by
  unfold density
  refine le_iSup_of_le x (le_iSup_of_le hx (le_iSup_of_le w (le_iSup_of_le
    (mem_sphere_zero_iff_norm.mp hw) (le_iSup_of_le v (le_iSup_of_le
    (mem_sphere_zero_iff_norm.mp hv) le_rfl)))))

abbrev FieldPoint := ℝ × Space × V × V

def stripSet (c : Chart X) (D : Set X) (a : ℝ) : Set FieldPoint :=
  Icc a 1 ×ˢ closure (labels c D 1) ×ˢ unit ×ˢ unit

def reading (g : Tensor) (p : FieldPoint) := test g (event (-p.1) p.2.1) p.2.2.1 p.2.2.2

include B

theorem Origin.comp_strip (a : ℝ) : IsCompact (stripSet c D a) :=
  isCompact_Icc.prod (B.first.prod (unit_compact.prod unit_compact))

theorem Origin.cont_strip {a : ℝ} (ha : 0 < a) :
    ContinuousOn (reading (form P c.symm)) (stripSet c D a) := by
  let f (p : FieldPoint) := (event (-p.1) p.2.1,p.2.2)
  have hf : Continuous f := by simp only [f,event_sum]; fun_prop
  intro p hp
  have hn : (f p).1 0 < 0 := neg_lt_zero.mpr (ha.trans_le hp.1.1)
  exact ((B.test_cont hn hp.2.2.1 hp.2.2.2).comp (f := f) hf.continuousAt).continuousWithinAt

theorem Origin.upper {a : ℝ} (ha : 0 < a) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc a 1, density P c D t ≤ ENNReal.ofReal M := by
  obtain ⟨M,h⟩ := (B.comp_strip a).exists_bound_of_continuousOn (B.cont_strip ha)
  refine ⟨max M 0,le_max_right _ _,fun t ht => density_bound ?_⟩
  intro x hx w hw v hv
  exact (le_abs_self _).trans ((h (t,x,w,v)
    ⟨ht,subset_closure (B.vertical (ha.trans_le ht.1) ht.2 hx),hw,hv⟩).trans (le_max_left _ _))

theorem Origin.finite {s : ℝ} (hs : s ∈ horizon) : density P c D s ≠ ⊤ := by
  obtain ⟨M,_,h⟩ := B.upper hs.1
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h _ (left_mem_Icc.mpr hs.2))

theorem Origin.compare {s : ℝ} (hs : s ∈ horizon) {x : Space} (hx : x ∈ labels c D s)
    {w v : V} (hw : w ∈ unit) (hv : v ∈ unit) :
    test (form P c.symm) (event (-s) x) w v ≤ signal P c D s := by
  apply (ENNReal.ofReal_le_ofReal_iff (signal_nn _)).mp
  rw [signal,ENNReal.ofReal_toReal (B.finite hs)]
  exact probe_le hx hw hv

end Geometry

end TruthMines.Results.VacuumPastContinuation
