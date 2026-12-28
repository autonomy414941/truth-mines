module

public import TruthMines.Results.VacuumPastContinuation.OpticalRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.MeanValue

/-! # Differentiation of optical speeds along spatial chords -/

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

theorem axial (m : Mat) : quad m (event 1 0) = m 0 0 := by
  have h : event 1 0 = Frame.d 0 := vec_ext (by simp [Frame.d]) fun i => by simp [Frame.d]
  rw [h]
  exact Model.entry m 0 0

theorem planar (m : Mat) (x : Space) : quad m (event 0 x) = lengthSq m x :=
  Model.horizontal m x

variable {X : Type*} [TopologicalSpace X] {P : Presentation X} {S₀ : Set X} {c : Chart X}
  (H : Slice P S₀ c)

include H

theorem Slice.optical_deriv {f : ℝ → V} {s : ℝ} {u : V}
    (hf : HasDerivAt f u s) (hs : f s 0 < 0) (v : Space) :
    HasDerivAt (fun r => optical (form P c.symm (f r)) v)
      (opticalRate (form P c.symm) (f s) u v) s := by
  let g := form P c.symm
  have hd (x : V) : HasDerivAt (fun r => quad (g (f r)) x) (rate g (f s) u x) s := by
    have h : DifferentiableAt ℝ (fun y => quad (g y) x) (f s) :=
      (H.quad_smooth contDiffAt_id hs contDiffAt_const).differentiableAt (by simp)
    exact h.hasFDerivAt.comp_hasDerivAt s hf
  have h₁ := hd (event 0 v)
  have h₂ := (hd (event 1 0)).neg
  simp only [planar] at h₁
  simp only [axial] at h₂
  exact h₁.div h₂ (H.block hs).time.ne'

theorem Slice.chord {t : ℝ} (ht : 0 < t) (x y z v : Space) :
    ∃ r ∈ Ioo (0 : ℝ) 1,
      (H.sound z).F t y v - (H.sound z).F t x v =
        opticalRate (form P c.symm) (atLabel z t (x+r • (y-x))) (includeSpace (y-x)) v := by
  let q (r : ℝ) := atLabel z t (x+r • (y-x))
  have hq (r : ℝ) : HasDerivAt q (includeSpace (y-x)) r := by
    have he : HasDerivAt (fun s : ℝ => x+s • (y-x)+z) (y-x) r := by
      simpa using ((((hasDerivAt_id' r).smul_const (y-x)).const_add x).add_const z)
    unfold q atLabel
    simp only [event_sum]
    exact (includeSpace.hasFDerivAt.comp_hasDerivAt r he).const_add _
  have hd (r : ℝ) := H.optical_deriv (hq r) (neg_lt_zero.mpr ht) v
  obtain ⟨r,hr,he⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one
    (fun r _ => (hd r).continuousAt.continuousWithinAt) (fun r _ => hd r)
  refine ⟨r,hr,?_⟩
  simpa [q,Slice.sound] using he.symm

end Geometry

end TruthMines.Results.VacuumPastContinuation
