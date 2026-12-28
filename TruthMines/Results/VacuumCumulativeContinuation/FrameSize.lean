module

public import TruthMines.Results.VacuumCumulativeContinuation.NormalForm
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! # Componentwise control by the geometric observer norms -/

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

variable {g : Sym2Field4} {U : Set V} {p : V} {r : ℕ}

theorem Region.square_norm (h : Region g U) (hp : p ∈ U)
    (A : GenTensorVal4 r) :
    genObserverNormSq4 g p (admObserverVec4 g p) A =
      ∑ K, view (adapted g p) A K ^ 2 :=
  (lorentzOrthonormalFrame_props h.vacuum.lorentzian hp
    (h.ortho p hp)).2.2.2.2.2.2 A

theorem Region.component_le (h : Region g U) (hp : p ∈ U)
    (A : GenTensorField4 r) (K : Fin r → Idx) :
    |components g A p K| ≤ genObserverNorm4 g p (admObserverVec4 g p) (A p) := by
  unfold genObserverNorm4
  rw [h.square_norm hp,← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun I => view (adapted g p) (A p) I ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ K))

theorem Region.jet_le (h : Region g U) (hp : p ∈ U) (j : ℕ) (K : Fin (j+4) → Idx) :
    |field g j p K| ≤ curvNorm4 g j p :=
  h.component_le hp (jet g j) K

theorem deform_eval (g : Sym2Field4) (p : V) (a b : Idx) :
    deform g p (Fin.cons a (Fin.cons b Fin.elim0)) =
      covDerivCovec4 g (loweredVecField4 g (admObserverVec4 g)) p a b := by
  rw [deform,covDerivGen4_cons,Fin.sum_univ_one]
  simp only [Fin.cons_zero,Fin.update_cons_zero,normalForm]
  rfl

theorem Region.deform_norm (h : Region g U) (hp : p ∈ U) :
    genObserverNorm4 g p (admObserverVec4 g p) (deform g p) =
      observerDeformationNorm4 g p := by
  have hd (i : Idx) : DifferentiableOn ℝ (fun q => admObserverVec4 g q i) U :=
    (h.axes 0 i).differentiableOn (by simp)
  have hu : dotProduct (admObserverVec4 g p) ((g p).mulVec (admObserverVec4 g p)) = -1 := by
    have he := h.ortho p hp 0 0
    simpa [minkowskiMetric4] using he
  have eq := observerDeformationNormSq_eq_covecNormSq4 h.domain
    (fun i j => (h.smooth i j).of_le (by simp)) h.vacuum.lorentzian hd hp hu
  unfold genObserverNorm4 observerDeformationNorm4
  apply congrArg Real.sqrt
  refine Eq.trans ?_ eq.symm
  simp only [genObserverNormSq4,genObserverInner4,genMatrixInner4,Finset.mul_sum,deform_eval,
    mul_assoc]

theorem Region.shape_le (h : Region g U) (hp : p ∈ U) (i j : Idx) :
    |shape g p i j| ≤ observerDeformationNorm4 g p :=
  (h.component_le hp (deform g) (Fin.cons i ![j])).trans_eq (h.deform_norm hp)

theorem Region.push_le (h : Region g U) (hp : p ∈ U) (a : Idx) (j : J) :
    |pushAt g p a j| ≤ observerDeformationNorm4 g p := by
  rw [← h.shape_push hp]
  exact h.shape_le hp _ _

end TruthMines.Results.VacuumCumulativeContinuation
