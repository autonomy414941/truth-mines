module

public import TruthMines.Results.VacuumCurvatureContinuation.RaysInside
public import TruthMines.Results.VacuumCumulativeContinuation.Exchange
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Ordinary derivatives of the Riemann tensor in the parallel frame -/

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
namespace Radial

open TruthMines.Results.VacuumCumulativeContinuation.Polar

def table (g : Tensor) (E : Tetrad) (p : V) := view (E p) (riemannGen4 g p)
def rotation (g : Tensor) (E : Tetrad) (p : V) (μ : Idx) : Axes :=
  fun a b => gauge g E p (d μ) (e a) b

variable {g : Tensor} {E : Tetrad} {R Λ M : ℝ} {p : V}

theorem rotation_eq (h : Data g E R Λ) (hp : p ∈ cone R) (μ a i : Idx) :
    pderivE4 μ (fun q => E q a i) p + (∑ k, conn g p μ k i * E p a k) =
      ∑ k, rotation g E p μ a k * E p k i := by
  have he : legs E p (gauge g E p (d μ) (e a)) i =
      fderiv ℝ (legs E) p (d μ) (e a) i + symbol g p (d μ) (legs E p (e a)) i :=
    congrFun (DFunLike.congr_fun (h.transform hp μ) (e a)) i
  rw [h.deriv_leg hp,legs_e,symbol_apply,legs,columns_apply] at he
  exact he.symm

theorem table_diff (h : Data g E R Λ) (hp : p ∈ cone R) :
    DifferentiableAt ℝ (table g E) p :=
  differentiableAt_pi.mpr fun I => diff_view (e := E) (A := riemannGen4 g)
    (fun a i => (h.axes hp a i).differentiableAt (by simp)) (h.reg.diff_jet (h.sub hp) 0) I

theorem table_rate (h : Data g E R Λ) (hp : p ∈ cone R) (μ : Idx) (I : Fin 4 → Idx) :
    fderiv ℝ (table g E) p (d μ) I =
      view (E p) (row (covDerivGen4 g (riemannGen4 g) p) μ) I +
      slots (rotation g E p μ) (table g E p) I := by
  have he := vary_view (e := E) (A := riemannGen4 g)
    (fun a i => (h.axes hp a i).differentiableAt (by simp)) (h.reg.diff_jet (h.sub hp) 0)
    μ (rotation g E p μ) (conn g p μ) (rotation_eq h hp μ) I
  have hd : fderiv ℝ (table g E) p (d μ) I = pderivE4 μ (fun q => table g E q I) p :=
    (DFunLike.congr_fun (((ContinuousLinearMap.proj I : GenTensorVal4 4 →L[ℝ] ℝ).hasFDerivAt.comp
      p (table_diff h hp).hasFDerivAt).fderiv) (d μ)).symm
  rw [hd,cov_as_slots,view_sub]
  unfold table
  rw [he]
  ring

theorem view_le (h : Data g E R Λ) (hp : p ∈ cone R) {n : ℕ}
    (T : GenTensorVal4 n) (I : Fin n → Idx) :
    |view (E p) T I| ≤ genObserverNorm4 g p (E p 0) T := by
  apply le_of_sq_le_sq _ (genObserverNorm4_nonneg _ _ _ _)
  rw [sq_abs,genObserverNorm4_sq h.reg.vacuum.lorentzian (h.sub hp) (h.unit hp)]
  rw [(lorentzOrthonormalFrame_props h.reg.vacuum.lorentzian (h.sub hp)
    (ortho h.frame hp)).2.2.2.2.2.2 T]
  exact Finset.single_le_sum (f := fun J => view (E p) T J ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ I)

end Radial

end TruthMines.Results.VacuumCurvatureContinuation
