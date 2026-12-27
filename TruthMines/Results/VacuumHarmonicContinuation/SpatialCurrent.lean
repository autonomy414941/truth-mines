module

public import TruthMines.Results.VacuumHarmonicContinuation.Loss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Spatial integration current and its principal derivative -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open TruthMines.Results.VacuumCumulativeContinuation.Polar
namespace Clock

variable {g : Sym2Field4} {U : Set V} {p : V} {r : ℕ} {d : Idx}

def tangent (x : Direction) := joinTime 0 1 x

theorem tangent_zero (x : Direction) : tangent x 0 = 0 := rfl

theorem tangent_succ (x : Direction) (i : J) : tangent x i.succ = x i.succ := by
  simp [tangent,joinTime]

theorem VecStep.tangent {F : Current} {X : Direction} (h : VecStep g p d F X) :
    VecStep g p d (fun q => tangent (F q)) (tangent X) :=
  h.joinRate (Rate.const g p d 0) 1

def spatialFlow (g : Sym2Field4) (r : ℕ) (p : V) :=
  tangent (probe (T g r p) (T g (r+1) p))

def spatialD (g : Sym2Field4) (r : ℕ) (p : V) (d : Idx) :=
  tangent (probe (delta g r p d) (T g (r+1) p) + probe (T g r p) (delta g (r+1) p d))

theorem spatial_step (h : Region g U) (hp : p ∈ U) (r : ℕ) (d : Idx) :
    VecStep g p d (spatialFlow g r) (spatialD g r p d) :=
  ((spinT h hp r d).probeRate (spinT h hp (r+1) d) h hp).tangent

theorem spatial_zero (g : Sym2Field4) (p : V) (r : ℕ) : spatialFlow g r p 0 = 0 := rfl

theorem spatial_bound (g : Sym2Field4) (p : V) (r : ℕ) (i : Idx) :
    |spatialFlow g r p i| ≤ mag g r p * side (T g (r+1) p) := by
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [spatial_zero,abs_zero]
    exact mul_nonneg (mag_nn _ _ _) (side_nn _)
  rw [spatialFlow,tangent_succ]
  exact (ip_size _ _).trans (mul_le_mul_of_nonneg_left (cut_spatial _ _) (size_nn _))

theorem trace_spatial (g : Sym2Field4) (p : V) (r : ℕ) :
    traceDir (spatialD g r p) = side (T g (r+1) p)^2 +
      ∑ i : J, (ip (shiftTerm g r p i.succ) (row (T g (r+1) p) i.succ) +
        ip (T g r p) (row (delta g (r+1) p i.succ) i.succ)) := by
  rw [traceDir,Fin.sum_univ_succ,side_sq,← Finset.sum_add_distrib]
  simp only [spatialD,tangent_zero,zero_add,tangent_succ,Pi.add_apply,probe]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [delta,ip_add,ip_self,add_assoc]

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
