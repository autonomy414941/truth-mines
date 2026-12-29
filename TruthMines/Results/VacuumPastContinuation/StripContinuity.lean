module

public import TruthMines.Results.VacuumPastContinuation.Distortion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A stripwise radius uniform over all labels and unit test directions -/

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

abbrev Strip := ℝ × Space × V × V

def probe (g : Tensor) (A : ℝ → ℝ) (L : ℝ) (p : Strip) : ℝ :=
  let q := event (-p.1) p.2.1
  max (|height (g q) p.2.2.2| - L) (test g q p.2.2.1 p.2.2.2 - A p.1)

def move (p : Strip) (d : ℝ × Space) : Strip :=
  (p.1+d.1,p.2.1+d.2,p.2.2)

variable {X : Type*} [TopologicalSpace X] {P : Presentation X} {S₀ : Set X} {c : Chart X}
  {D : Set X} {A : ℝ → ℝ} (B : Bounds P S₀ c D A)

include B

theorem Bounds.probe_cont (L : ℝ) {p : Strip} (ht : p.1 ∈ Ioo (0 : ℝ) 1)
    (hw : p.2.2.1 ∈ unit) (hv : p.2.2.2 ∈ unit) :
    ContinuousAt (probe (form P c.symm) A L) p := by
  let q (p : Strip) := event (-p.1) p.2.1
  have hq : Continuous q := by simp only [q,event_sum]; fun_prop
  have hn : q p 0 < 0 := neg_lt_zero.mpr ht.1
  have h₁ := (B.height_cont hn hv).comp (f := fun y : Strip => (q y,y.2.2.2))
    (by fun_prop : ContinuousAt (fun y : Strip => (q y,y.2.2.2)) p)
  have h₂ := (B.test_cont hn hw hv).comp (f := fun y : Strip => (q y,y.2.2))
    (by fun_prop : ContinuousAt (fun y : Strip => (q y,y.2.2)) p)
  have ha := B.cont.continuousAt (Ioc_mem_nhds ht.1 ht.2)
  exact (h₁.abs.sub continuousAt_const).max (h₂.sub (ha.comp continuousAt_fst))

theorem Bounds.probe_radius (L : ℝ) {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ d : ℝ × Space, ‖d‖ < δ →
      ∀ p ∈ Icc a b ×ˢ closure (labels c D 1) ×ˢ unit ×ˢ unit,
        (move p d).1 ∈ Ioo (0 : ℝ) 1 ∧
        probe (form P c.symm) A L (move p d) < probe (form P c.symm) A L p + 1 := by
  let K := Icc a b ×ˢ closure (labels c D 1) ×ˢ unit ×ˢ unit
  let f := probe (form P c.symm) A L
  have hc : IsCompact K := isCompact_Icc.prod (B.first.prod (unit_compact.prod unit_compact))
  have hm : Continuous (fun p : Strip × (ℝ × Space) => move p.1 p.2) := by
    unfold move; fun_prop
  have h : ∀ᶠ d in 𝓝 (0 : ℝ × Space), ∀ p ∈ K, (move p d).1 ∈ Ioo (0 : ℝ) 1 ∧
      f (move p d) < f p + 1 := by
    apply compact_tube hc
    intro p hp
    have ht : p.1 ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans_le hp.1.1,hp.1.2.trans_lt hb⟩
    have hf : ContinuousAt f p := B.probe_cont L ht hp.2.2.1 hp.2.2.2
    have he : move p 0 = p := by simp [move]
    have ht' : (move p 0).1 ∈ Ioo (0 : ℝ) 1 := by rwa [he]
    have hm' := hm.continuousAt (x := (p,0))
    refine ((hm'.fst).eventually (isOpen_Ioo.mem_nhds ht')).and ?_
    have h₁ : ContinuousAt (fun y : Strip × (ℝ × Space) => f (move y.1 y.2)) (p,0) :=
      ContinuousAt.comp (g := f) (f := fun y : Strip × (ℝ × Space) => move y.1 y.2)
        (x := (p,0)) (by change ContinuousAt f (move p 0); rwa [he]) hm'
    have h₂ : ContinuousAt (fun y : Strip × (ℝ × Space) => f y.1 + 1) (p,0) :=
      (ContinuousAt.comp (g := f) (f := Prod.fst) (x := (p,(0 : ℝ × Space))) hf
        continuousAt_fst).add (continuousAt_const (y := (1 : ℝ)))
    exact (h₁.eventually_lt h₂
      (show f (move p 0) < f p + 1 by rw [he]; linarith))
  simpa only [Metric.eventually_nhds_iff,dist_zero_right] using h

end Geometry

end TruthMines.Results.VacuumPastContinuation
