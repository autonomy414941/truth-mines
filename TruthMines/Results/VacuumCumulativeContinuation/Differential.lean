module

public import TruthMines.Results.VacuumCumulativeContinuation.Adapted
import Mathlib.Tactic.Ring

/-! # First-order calculus along the tetrad -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCumulativeContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation.Polar

/-- A scalar with one continuous derivative and the indicated frame derivative. -/
structure Rate (g : Sym2Field4) (p : V) (a : Idx) (f : V → ℝ) (v : ℝ) : Prop where
  regular : ContDiffAt ℝ 1 f p
  rate : derivAlong g p a f = v

variable {g : Sym2Field4} {p : V} {a : Idx} {f h : V → ℝ} {v w : ℝ}

theorem Rate.diff (hf : Rate g p a f v) : DifferentiableAt ℝ f p :=
  hf.regular.differentiableAt one_ne_zero

theorem Rate.congr (hf : Rate g p a f v) (e : v = w) : Rate g p a f w :=
  e ▸ hf

theorem Rate.const (g : Sym2Field4) (p : V) (a : Idx) (c : ℝ) :
    Rate g p a (fun _ => c) 0 :=
  ⟨contDiffAt_const,by simp [derivAlong,pderivE4_const]⟩

theorem Rate.add (hf : Rate g p a f v) (hh : Rate g p a h w) :
    Rate g p a (fun q => f q + h q) (v + w) := by
  refine ⟨hf.regular.add hh.regular,?_⟩
  rw [← hf.rate,← hh.rate]
  simp only [derivAlong,pderivE4_add hf.diff hh.diff,mul_add,Finset.sum_add_distrib]

theorem Rate.sub (hf : Rate g p a f v) (hh : Rate g p a h w) :
    Rate g p a (fun q => f q - h q) (v - w) := by
  refine ⟨hf.regular.sub hh.regular,?_⟩
  rw [← hf.rate,← hh.rate]
  simp only [derivAlong,pderivE4_sub hf.diff hh.diff,mul_sub,Finset.sum_sub_distrib]

theorem Rate.neg (hf : Rate g p a f v) :
    Rate g p a (fun q => - f q) (-v) := by
  simpa only [zero_sub] using (Rate.const g p a 0).sub hf

theorem Rate.mul (hf : Rate g p a f v) (hh : Rate g p a h w) :
    Rate g p a (fun q => f q * h q) (v * h p + f p * w) := by
  refine ⟨hf.regular.mul hh.regular,?_⟩
  rw [← hf.rate,← hh.rate]
  simp only [derivAlong,pderivE4_mul hf.diff hh.diff,Finset.mul_sum,Finset.sum_mul,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem Rate.scale (hf : Rate g p a f v) (c : ℝ) :
    Rate g p a (fun q => c * f q) (c * v) :=
  ((Rate.const g p a c).mul hf).congr (by ring)

theorem Rate.sum {ι : Type*} [Fintype ι] {F : ι → V → ℝ} {d : ι → ℝ}
    (h : ∀ i, Rate g p a (F i) (d i)) :
    Rate g p a (fun q => ∑ i, F i q) (∑ i, d i) := by
  refine ⟨ContDiffAt.sum fun i _ => (h i).regular,?_⟩
  simp_rw [fun i => (h i).rate.symm]
  unfold derivAlong
  simp_rw [pderivE4_finset_sum _ (fun i _ => (h i).diff),Finset.mul_sum]
  rw [Finset.sum_comm]

def MatRate (g : Sym2Field4) (p : V) (a : Idx) (X : V → A3) (D : A3) : Prop :=
  ∀ i j, Rate g p a (fun q => X q i j) (D i j)

structure PairRate (g : Sym2Field4) (p : V) (a : Idx) (X : V → Pair) (D : Pair) : Prop where
  electric : MatRate g p a (fun q => (X q).1) D.1
  magnetic : MatRate g p a (fun q => (X q).2) D.2

end TruthMines.Results.VacuumCumulativeContinuation
