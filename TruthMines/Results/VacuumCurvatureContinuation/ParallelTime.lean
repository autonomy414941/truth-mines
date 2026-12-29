module

public import TruthMines.Results.VacuumCurvatureContinuation.Induction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Differentiating the observer length on vertical lines has no connection loss -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open Average
open TruthMines.Results.VacuumCurvatureContinuation.Frame
open TruthMines.Results.VacuumCurvatureContinuation.Energy
namespace Estimates

variable {g : Tensor} {E : Tetrad} {R Λ : ℝ} {p : V}

theorem zero_drift (h : Data g E R Λ) (hp : p ∈ cone R)
    {n : ℕ} (A B : GenTensorVal4 n) :
    observerInnerDrift4 g (ref E) p 0 A B = 0 := by
  have he (i : Idx) : covDerivVec4 g (ref E) p 0 i = 0 := h.frame.along p hp 0 i
  induction n with
  | zero => rfl
  | succ n ih => simp only [observerInnerDrift4_succ,he,ih,mul_zero,zero_mul,add_zero,
      Finset.sum_const_zero]

theorem time_component (h : Data g E R Λ) (hp : p ∈ cone R) (j : ℕ) :
    genObserverNorm4 g p (E p 0)
      (fun I : Fin (j+4) → Idx => covDerivGen4 g (iteratedCovRiemannGen4 g j) p (Fin.cons 0 I)) ≤
        scale Λ * amplitude g E (j+1) p := by
  have he := h.take_bound hp (h.length_coord hp 0) (covDerivGen4 g (iteratedCovRiemannGen4 g j) p)
  have hb (A : GenTensorVal4 (j+4+1)) :
      Frame.take (e 0) A = fun I => A (Fin.cons 0 I) := funext (take_e _ _)
  rw [hb] at he
  exact he

theorem time_gradient (h : Data g E R Λ) (hp : p ∈ cone R) (j : ℕ) :
    |pderivE4 0 (square g E j) p| ≤
      2 * amplitude g E j p * (scale Λ * amplitude g E (j+1) p) := by
  let A := iteratedCovRiemannGen4 g j
  let T : GenTensorVal4 (j+4) := fun I => covDerivGen4 g A p (Fin.cons 0 I)
  have hl := h.reg.vacuum.lorentzian
  have hd := pderivE4_genObserverInner4_eq h.reg.domain
    (fun i k => (h.reg.smooth i k).of_le (by simp)) hl
    (u := ref E) (h.sub hp) (at_index (h.reference hp).smooth) 0 (A := A) (B := A)
    (h.reg.diff_jet (h.sub hp) j) (h.reg.diff_jet (h.sub hp) j)
  have he : pderivE4 0 (square g E j) p = 2 * genObserverInner4 g p (E p 0) T (A p) := by
    refine hd.trans ?_
    rw [zero_drift h hp,add_zero,genObserverInner4_symm (hl.symm _ (h.sub hp)) (A p) T,two_mul]
    rfl
  rw [he,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hc := (abs_genObserverInner4_le hl (h.sub hp) (h.unit hp) T (A p)).trans
    (mul_le_mul_of_nonneg_right (time_component h hp j) (amp_nn g E j p))
  refine (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  change 2 * (scale Λ * amplitude g E (j+1) p * amplitude g E j p) = _
  ring

end Estimates

end TruthMines.Results.VacuumCurvatureContinuation
