module

public import TruthMines.Results.VacuumPastContinuation.StripContinuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Extend the estimates slightly beyond the past set on each compact strip -/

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

structure Safe (g : Tensor) (A : ℝ → ℝ) (K s : ℝ) (x : Space) : Prop where
  time : s ∈ Ioo (0 : ℝ) 1
  metric : Pinch (g (event (-s) x)) K
  variation : variationLe g (event (-s) x) (A s + 1)

structure Buffer {X : Type*} [TopologicalSpace X] (P : Presentation X) (S₀ : Set X)
    (c : Chart X) (D : Set X) (A : ℝ → ℝ) (K : ℝ) : Prop extends Bounds P S₀ c D A where
  large : 1 ≤ K
  thick : ∀ a b : ℝ, 0 < a → b < 1 → ∃ δ : ℝ, 0 < δ ∧
    ∀ t ∈ Icc a b, ∀ x ∈ labels c D t, ∀ s y,
      |s-t| < δ → ‖y-x‖ < δ → Safe (form P c.symm) A K s y

variable {X : Type*} [TopologicalSpace X] {P : Presentation X} {S₀ : Set X} {c : Chart X}
  {D : Set X} {A : ℝ → ℝ} (B : Bounds P S₀ c D A)

include B

theorem Bounds.buffer : ∃ K : ℝ, Buffer P S₀ c D A K := by
  obtain ⟨L,hL,hb⟩ := B.heights
  refine ⟨Real.exp (L+1),B,Real.one_le_exp_iff.mpr (by linarith),?_⟩
  intro a b ha hb'
  obtain ⟨δ,hδ,hd⟩ := B.probe_radius L ha hb'
  refine ⟨δ,hδ,?_⟩
  intro t ht x hx s y hs hy
  have hu : t ∈ Ioc (0 : ℝ) 1 := ⟨ha.trans_le ht.1,ht.2.trans hb'.le⟩
  let d := (s-t,y-x)
  have hn : ‖d‖ < δ := by rw [Prod.norm_def,Real.norm_eq_abs]; exact max_lt hs hy
  let g := form P c.symm
  have aux (w : V) (hw : w ∈ unit) (v : V) (hv : v ∈ unit) :
      s ∈ Ioo (0 : ℝ) 1 ∧ |height (g (event (-s) y)) v| ≤ L+1 ∧
        test g (event (-s) y) w v ≤ A s + 1 := by
    have he := hd d hn (t,x,w,v) ⟨ht,subset_closure (B.vertical hu.1 hu.2 hx),hw,hv⟩
    have hp : probe g A L (t,x,w,v) ≤ 0 :=
      max_le (sub_nonpos.mpr (hb t hu x hx v hv))
        (sub_nonpos.mpr ((test_iff (B.block (q := event (-t) x) (neg_lt_zero.mpr hu.1))
          hw hv).mpr (B.bound _ hu x hx w v)))
    have he' := he.2.trans_le (add_le_add_left hp _)
    have em : move (t,x,w,v) d = (s,y,w,v) := by simp [move,d]
    rw [em,zero_add] at he'
    change max (|height (g (event (-s) y)) v| - L) (test g (event (-s) y) w v - A s) < 1 at he'
    exact ⟨by simpa only [em] using he.1,by linarith [(max_lt_iff.mp he').1],
      by linarith [(max_lt_iff.mp he').2]⟩
  have hc : event 1 0 ∈ unit := mem_sphere_zero_iff_norm.mpr (by
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simp [norm_event]))
  have hs' := (aux _ hc _ hc).1
  have hh : event (-s) y 0 < 0 := neg_lt_zero.mpr hs'.1
  exact ⟨hs',(B.block hh).pinch (fun v hv => (aux _ hc v hv).2.1),
    B.test_all hh (fun w hw v hv => (aux w hw v hv).2.2)⟩

end Geometry

end TruthMines.Results.VacuumPastContinuation
