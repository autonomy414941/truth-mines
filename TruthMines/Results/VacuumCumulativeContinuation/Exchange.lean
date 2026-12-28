module

public import TruthMines.Results.VacuumCumulativeContinuation.AxisBend
import Mathlib.Tactic.Ring

/-! # Interchange of the two covariant derivatives of Riemann -/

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

theorem weigh_view (e : Axes) (u : Idx → ℝ) (A : Idx → GenTensorVal4 r)
    (I : Fin r → Idx) :
    weigh u (fun i => view e (A i) I) =
      view e (fun K => weigh u (fun i => A i K)) I := by
  unfold view weigh
  rw [genFrameTransform4_finset_sum]
  simp_rw [genFrameTransform4_smul]

theorem weigh_slots (u : Idx → ℝ) (C : Idx → Axes) (A : GenTensorVal4 r)
    (I : Fin r → Idx) :
    weigh u (fun i => slots (C i) A I) =
      slots (fun j k => weigh u (fun i => C i j k)) A I := by
  unfold slots weigh
  simp_rw [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

theorem exchange_view (e : Axes) (T : GenTensorVal4 (r+2)) (a b : Idx)
    (I : Fin r → Idx) :
    row (row (view e T) a) b I - row (row (view e T) b) a I =
      view e (fun K => weigh (e a) (fun μ => weigh (e b) (fun ν =>
        row (row T μ) ν K - row (row T ν) μ K))) I := by
  let f (μ ν : Idx) := view e (row (row T μ) ν) I
  change weigh (e a) (fun μ => weigh (e b) (f μ)) -
    weigh (e b) (fun ν => weigh (e a) (f ν)) = _
  rw [weigh_swap (e b) (e a) f,← weigh_sub]
  simp_rw [← weigh_sub]
  have h (μ ν : Idx) : f μ ν - f ν μ =
      view e (fun K => row (row T μ) ν K - row (row T ν) μ K) I :=
    (view_sub _ _ _ _).symm
  simp_rw [h]
  rw [← weigh_view e (e a) (fun μ K => weigh (e b) (fun ν =>
    row (row T μ) ν K - row (row T ν) μ K))]
  exact congrArg (weigh (e a)) (funext fun μ => weigh_view _ _ _ _)

private theorem chart_commute (h : Region g U) (hp : p ∈ U) {A : GenTensorField4 r}
    (ha : ∀ I, ContDiffOn ℝ 2 (fun q => A q I) U) (u v : Idx → ℝ)
    (K : Fin r → Idx) :
    weigh u (fun μ => weigh v (fun ν =>
      row (row (covDerivGen4 g (covDerivGen4 g A) p) μ) ν K - row (row (covDerivGen4 g (covDerivGen4 g A) p) ν) μ K)) =
    slots (riemannAct g p u v) (A p) K := by
  let C (μ ν : Idx) : Axes := fun i j => -riemann4 g p j i μ ν
  have hx (μ ν : Idx) :
      row (row (covDerivGen4 g (covDerivGen4 g A) p) μ) ν K -
        row (row (covDerivGen4 g (covDerivGen4 g A) p) ν) μ K =
      slots (C μ ν) (A p) K := by
    simp only [slots,C,neg_mul,Finset.sum_neg_distrib]
    exact covDerivGen4_comm_eq h.domain (fun i j => (h.smooth i j).of_le (by simp))
      h.vacuum.lorentzian hp μ ν ha K
  simp_rw [hx,fun μ => weigh_slots v (C μ) (A p) K]
  rw [weigh_slots u (fun μ i j => weigh v (fun ν => C μ ν i j))]
  simp only [C,weigh_neg]
  rfl

theorem Region.commute_slots (h : Region g U) (hp : p ∈ U)
    {A : GenTensorField4 r} (ha : ∀ I, ContDiffOn ℝ 2 (fun q => A q I) U)
    (a b : Idx) (I : Fin r → Idx) :
    let T := components g (covDerivGen4 g (covDerivGen4 g A)) p
    row (row T a) b I - row (row T b) a I =
      slots (bend (wedge g p) a b) (components g A p) I := by
  dsimp only [components]
  rw [exchange_view]
  simp_rw [chart_commute h hp ha]
  exact h.bend_slots hp a b _ I

theorem Region.exchange (h : Region g U) (hp : p ∈ U)
    (a b : Idx) (I : Fin 4 → Idx) :
    row (row (field g 2 p) a) b I - row (row (field g 2 p) b) a I =
      slots (bend (wedge g p) a b) (field g 0 p) I :=
  h.commute_slots hp (h.reg 0 2) a b I


end TruthMines.Results.VacuumCumulativeContinuation
