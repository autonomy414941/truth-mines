module

public import TruthMines.Results.VacuumCumulativeContinuation.FrameTrace
import Mathlib.Tactic.Ring

/-! # The alternating equation and divergence equation survive covariant differentiation -/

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

/-- At rank four these are the algebraic Bianchi and Einstein equations.
At rank five they are the two differential Bianchi equations. -/
structure Equations (G : Axes) (A : GenTensorVal4 (r+3)) : Prop where
  alt : ∀ I, cyclic A I = 0
  div : ∀ K, contract G A K = 0

theorem Region.equations_view (h : Region g U) (hp : p ∈ U)
    {A : GenTensorVal4 (r+3)} (ha : Equations (inverseForm g p) A) :
    Equations eta (view (adapted g p) A) := by
  constructor
  · intro I
    rw [← view_cyclic,show cyclic A = fun _ => 0 from funext ha.alt]
    exact genFrameTransform4_zero _ _
  · intro K
    rw [← h.view_contract hp,show contract (inverseForm g p) A = fun _ => 0 from funext ha.div]
    exact genFrameTransform4_zero _ _

theorem Region.equations_row (h : Region g U) (hp : p ∈ U)
    {A : GenTensorField4 (r+3)}
    (ha : ∀ q ∈ U, Equations (inverseForm g q) (A q))
    (hd : ∀ I, DifferentiableAt ℝ (fun q => A q I) p) (μ : Idx) :
    Equations (inverseForm g p) (row (covDerivGen4 g A p) μ) := by
  constructor
  · intro I
    exact (covDerivGen4_curlLastGen4 g hd μ I).symm.trans
      (h.deriv_zero hp (A := fun q => cyclic (A q)) (fun q hq => (ha q hq).alt) μ I)
  · intro K
    exact (covDerivGen4_divLastGen4 h.domain (fun i j => (h.smooth i j).of_le (by simp))
      h.vacuum.lorentzian hp hd μ K).symm.trans
      (h.deriv_zero hp (A := fun q => contract (inverseForm g q) (A q))
        (fun q hq => (ha q hq).div) μ K)

theorem equations_sum {G : Axes} (c : Idx → ℝ) (A : Idx → GenTensorVal4 (r+3))
    (ha : ∀ μ, Equations G (A μ)) :
    Equations G (fun I => ∑ μ, c μ * A μ I) := by
  constructor
  · intro I
    trans ∑ μ, c μ * cyclic (A μ) I
    · refine (curlLastGen4_eq_reindex_sum (r := r) (fun K => ∑ μ, c μ * A μ K) I).trans ?_
      unfold cyclic row
      simp only [curlLastGen4_eq_reindex_sum,reindexVal4,mul_add,Finset.sum_add_distrib]
    · simp only [fun μ => (ha μ).alt I,mul_zero,Finset.sum_const_zero]
  · intro K
    unfold contract row
    rw [divLastGen4_finset_sum _ G (fun μ a I => c μ * A μ (Fin.cons a I))]
    refine Finset.sum_eq_zero fun μ _ => ?_
    exact (divLastGen4_smul G (r := r) (c μ) (row (A μ)) K).trans
      (mul_eq_zero_of_right _ ((ha μ).div K))

theorem Region.equations_next (h : Region g U) (hp : p ∈ U)
    {A : GenTensorField4 (r+3)}
    (ha : ∀ q ∈ U, Equations (inverseForm g q) (A q))
    (hd : ∀ I, DifferentiableAt ℝ (fun q => A q I) p) (a : Idx) :
    Equations eta (row (components g (covDerivGen4 g A) p) a) := by
  let B (μ : Idx) := row (covDerivGen4 g A p) μ
  have eq : row (components g (covDerivGen4 g A) p) a =
      fun I => ∑ μ, adapted g p a μ * view (adapted g p) (B μ) I :=
    funext (view_cons _ _ a)
  rw [eq]
  exact equations_sum _ _ fun μ => h.equations_view hp (h.equations_row hp ha hd μ)

end TruthMines.Results.VacuumCumulativeContinuation
