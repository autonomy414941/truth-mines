module

public import TruthMines.Results.VacuumCurvatureContinuation.Lorentz
import Mathlib.Tactic.Ring

/-! # Metric compatibility at a single event -/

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
namespace Frame

variable {g : Tensor} {E : Tetrad} {R Λ : ℝ} {p : V} {w : V → Col}

theorem at_index (hw : ContDiffAt ℝ 1 w p) (i : Idx) :
    DifferentiableAt ℝ (fun q => w q i) p :=
  (contDiffAt_pi.mp hw i).differentiableAt one_ne_zero

theorem Data.lowered (h : Data g E R Λ) (hp : p ∈ cone R) (hw : ContDiffAt ℝ 1 w p)
    (μ i : Idx) :
    pderivE4 μ (fun q => loweredVecField4 g w q i) p =
      (∑ j, g p i j * covDerivVec4 g w p μ j) +
      ∑ j, christoffel4 g p j μ i * loweredVecField4 g w p j := by
  let S := {q | ContDiffAt ℝ 1 w q}
  have ho : IsOpen S := isOpen_iff_mem_nhds.mpr fun q hq =>
    (show ContDiffAt ℝ 1 w q from hq).eventually (by simp)
  have hm := h.reg.vacuum.lorentzian
  have hl : IsLorentzianMetric4 g (h.domain ∩ S) :=
    ⟨fun q hq => hm.symm q hq.1,fun q hq => hm.det_neg q hq.1,
      fun q hq => hm.exists_timelike q hq.1,fun q hq => hm.spatial_posDef q hq.1⟩
  have hd (j : Idx) : DifferentiableOn ℝ (fun q => w q j) (h.domain ∩ S) :=
    fun _ hq => (at_index hq.2 j).differentiableWithinAt
  exact sub_eq_iff_eq_add.mp (covDerivCovec4_lowered_eq (h.reg.domain.inter ho)
    (fun a b => ((h.reg.smooth a b).of_le (by simp)).mono inter_subset_left)
    hl hd ⟨h.sub hp,hw⟩ μ i)

theorem Data.inner_smooth (h : Data g E R Λ) (hp : p ∈ cone R) (hw : ContDiffAt ℝ 1 w p) :
    ContDiffAt ℝ 1 (fun q => inner g q (w q) (w q)) p := by
  simp only [inner_eq]
  exact ContDiffAt.sum fun i _ => (contDiffAt_pi.mp hw i).mul (ContDiffAt.sum fun j _ =>
    ((h.smooth hp i j).of_le (by simp)).mul (contDiffAt_pi.mp hw j))

theorem Data.inner_deriv (h : Data g E R Λ) (hp : p ∈ cone R) (hw : ContDiffAt ℝ 1 w p)
    (μ : Idx) :
    pderivE4 μ (fun q => inner g q (w q) (w q)) p =
      2 * inner g p (w p) (covDerivVec4 g w p μ) := by
  have hd (i : Idx) : DifferentiableAt ℝ (fun q => loweredVecField4 g w q i) p :=
    DifferentiableAt.fun_sum (u := Finset.univ) fun j _ =>
      ((h.smooth hp i j).differentiableAt (by simp)).fun_mul (at_index hw j)
  have he (i : Idx) := (at_index hw i).fun_mul (hd i)
  change pderivE4 μ (fun q => ∑ i, w q i * loweredVecField4 g w q i) p = _
  rw [pderivE4_finset_sum _ (fun i _ => he i)]
  simp_rw [fun i => pderivE4_mul (at_index hw i) (hd i) μ, h.lowered hp hw μ,
    mul_add,Finset.sum_add_distrib]
  rw [two_mul, h.symm hp (w p) (covDerivVec4 g w p μ)]
  have hs : (∑ i, w p i * ∑ j, christoffel4 g p j μ i * loweredVecField4 g w p j) =
      ∑ j, (∑ i, christoffel4 g p j μ i * w p i) * loweredVecField4 g w p j := by
    simp_rw [Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hs,add_comm (∑ i, w p i * ∑ j, g p i j * covDerivVec4 g w p μ j),
    ← add_assoc]
  have hv : (∑ i, w p i * ∑ j, g p i j * covDerivVec4 g w p μ j) =
      inner g p (covDerivVec4 g w p μ) (w p) := h.symm hp _ _
  rw [hv,← Finset.sum_add_distrib]
  exact congrArg (· + inner g p (covDerivVec4 g w p μ) (w p))
    (Finset.sum_congr rfl fun i _ => (add_mul _ _ _).symm)

end Frame

end TruthMines.Results.VacuumCurvatureContinuation
