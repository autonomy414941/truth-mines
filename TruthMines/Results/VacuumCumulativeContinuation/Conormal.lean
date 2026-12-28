module

public import TruthMines.Results.VacuumCumulativeContinuation.NullCubic
public import TruthMines.Results.VacuumCumulativeContinuation.WorkEstimate
public import TruthMines.Results.VacuumShrinkingEndContinuation.CollarReduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Normalization of an outflowing face, including null faces -/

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

abbrev Sphere := Metric.sphere (0 : Vec3) 1
def lateral (om : Sphere) (X : Idx → ℝ) :=
  X 0 + ∑ i : J, (om : Vec3) i * X i.succ

def inChart (g : Sym2Field4) (p : V) (x : Idx → ℝ) (μ : Idx) :=
  ∑ a, adapted g p a μ * x a

theorem lateral_chart (g : Sym2Field4) (p : V) (om : Sphere) (X : Idx → ℝ) :
    lateral om (inChart g p X) = ∑ a, lateral om (adapted g p a) * X a := by
  unfold lateral inChart
  simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm (f := fun i a => (om : Vec3) i * (adapted g p a i.succ * X a))]

theorem inChart_time (g : Sym2Field4) (p : V) (x : Idx → ℝ) :
    inChart g p x 0 = (admLapse4 g p)⁻¹ * x 0 := by
  have he (i : J) : adapted g p i.succ 0 = 0 :=
    (congrFun (initLorentzFrame4_spatialIdx4 g p i) 0).trans (spatialEmbed4_zero _)
  unfold inChart
  rw [Fin.sum_univ_succ]
  simp [he,admObserverVec4]

variable {g : Sym2Field4} {U : Set V} {p : V}

theorem Region.inChart_norm (h : Region g U) (hp : p ∈ U) (x : Idx → ℝ) :
    dotProduct (inChart g p x) ((g p).mulVec (inChart g p x)) =
      -(x 0)^2 + ∑ i : J, (x i.succ)^2 := by
  let E : Matrix Idx Idx ℝ := fun μ a => adapted g p a μ
  have he : E.transpose * g p * E = minkowskiMetric4 p :=
    (lorentzOrthonormalFrame_props h.vacuum.lorentzian hp (h.ortho p hp)).1
  change dotProduct (E.mulVec x) ((g p).mulVec (E.mulVec x)) = _
  rw [dotProduct_comm,Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose, dotProduct_comm,
    Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,he]
  unfold minkowskiMetric4
  norm_num [Matrix.mulVec,dotProduct,Matrix.diagonal_apply,Fin.sum_univ_four,
    Fin.sum_univ_three]
  ring

theorem normalize_future {L : Idx → ℝ}
    (hn : ∀ x : Idx → ℝ, 0 < x 0 → -(x 0)^2 + (∑ i : J, (x i.succ)^2) ≤ 0 →
      0 ≤ ∑ a, L a * x a) :
    ∃ n : Triple, norm3 n ≤ 1 ∧ ∀ i, L i.succ = L 0 * n i := by
  let y : Triple := fun i => L i.succ
  have hs := norm3_nonneg y
  by_cases h0 : norm3 y = 0
  · refine ⟨0,by simp [norm3,dot3],fun i => ?_⟩
    have hh : y i ^ 2 ≤ 0 := (norm3_entry y i).trans_eq h0
    change y i = _
    rw [Pi.zero_apply,mul_zero]
    nlinarith
  have hpos := lt_of_le_of_ne hs (Ne.symm h0)
  let r := Real.sqrt (norm3 y)
  have hr : 0 < r := Real.sqrt_pos.mpr hpos
  have hr2 : r^2 = norm3 y := Real.sq_sqrt hs
  let x : Idx → ℝ := Fin.cases r (fun i => -y i)
  have hh : -(x 0)^2 + (∑ i : J, (x i.succ)^2) ≤ 0 := by
    simp only [x,Fin.cases_zero,Fin.cases_succ,neg_mul_neg,hr2,norm3,dot3,sq,neg_add_cancel,le_refl]
  have hx := hn x hr hh
  rw [Fin.sum_univ_succ] at hx
  have hu : 0 ≤ L 0 * r - norm3 y := by
    simpa only [x,Fin.cases_zero,Fin.cases_succ,mul_neg,Finset.sum_neg_distrib,sub_eq_add_neg,
      norm3,dot3,y] using hx
  have hl : r ≤ L 0 := le_of_mul_le_mul_right (by linarith only [hu,hr2] : r*r ≤ L 0*r) hr
  have ht' := hr.trans_le hl
  refine ⟨fun i => y i / L 0,?_,fun i => ?_⟩
  · change (∑ i, (y i / L 0) * (y i / L 0)) ≤ 1
    simp_rw [div_mul_div_comm,← Finset.sum_div]
    exact (div_le_one (mul_pos ht' ht')).mpr (by
      change norm3 y ≤ _
      rw [← hr2, sq]
      exact mul_self_le_mul_self hr.le hl)
  · exact (mul_div_cancel₀ (y i) ht'.ne').symm

end TruthMines.Results.VacuumCumulativeContinuation
