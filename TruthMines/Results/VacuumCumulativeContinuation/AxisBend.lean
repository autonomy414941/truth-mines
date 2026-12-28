module

public import TruthMines.Results.VacuumCumulativeContinuation.VacuumModes
public import TruthMines.Results.VacuumCumulativeContinuation.Principal
import Mathlib.Tactic.Ring

/-! # Identifying the curvature endomorphism in the adapted frame -/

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

variable {g : Sym2Field4} {U : Set V} {p : V}

def weigh (u z : Idx → ℝ) := ∑ i, u i * z i

theorem weigh_sub (x y z : Idx → ℝ) :
    weigh x (fun i => y i - z i) = weigh x y - weigh x z := by
  simp only [weigh,mul_sub,Finset.sum_sub_distrib]

theorem weigh_neg (x y : Idx → ℝ) :
    weigh x (fun i => -y i) = -weigh x y := by
  simp only [weigh,mul_neg,Finset.sum_neg_distrib]

theorem weigh_swap (x y : Idx → ℝ) (A : Axes) :
    weigh x (fun i => weigh y (A i)) = weigh y (fun j => weigh x (fun i => A i j)) := by
  unfold weigh
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Negative curvature operator on a covariant slot, in coordinate components. -/
def riemannAct (g : Sym2Field4) (p : V) (u v : Idx → ℝ) : Axes := fun i j =>
  -weigh u (fun μ => weigh v (riemann4 g p j i μ))

theorem Region.bend_coeff (h : Region g U) (hp : p ∈ U) (a b i j : Idx) :
    let e := adapted g p
    let D := riemannAct g p (e a) (e b)
    coeff g p j (fun ν => ∑ σ, D σ ν * e i σ) = bend (wedge g p) a b i j := by
  intro e D
  let z (ν : Idx) := ∑ σ, D σ ν * e i σ
  have hv (ν : Idx) : z ν =
      -weigh (e i) (fun σ => weigh (e a) (fun μ => weigh (e b) (riemann4 g p ν σ μ))) := by
    unfold z D riemannAct
    simp only [neg_mul,Finset.sum_neg_distrib]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
  have hs (τ : Idx) : (g p).mulVec z τ =
      -weigh (e i) (fun σ => weigh (e a) (fun μ => weigh (e b) (riemannCov4 g p τ σ μ))) := by
    change weigh (g p τ) z = _
    rw [show z = _ from funext hv,weigh_neg]
    congr 1
    rw [weigh_swap (g p τ) (e i) (fun ν σ =>
      weigh (e a) (fun μ => weigh (e b) (riemann4 g p ν σ μ)))]
    congr 1
    funext σ
    rw [weigh_swap (g p τ) (e a) (fun ν μ => weigh (e b) (riemann4 g p ν σ μ))]
    congr 1
    funext μ
    exact weigh_swap _ _ (fun ν => riemann4 g p ν σ μ)
  change sign j * dotProduct z ((g p).mulVec (e j)) = -sign j * wedge g p j i a b
  rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,(h.vacuum.lorentzian.symm p hp).eq,
    dotProduct_comm]
  change sign j * weigh (e j) ((g p).mulVec z) = _
  rw [show (g p).mulVec z = _ from funext hs,weigh_neg,mul_neg,neg_mul]
  rfl

theorem Region.bend_slots (h : Region g U) (hp : p ∈ U) (a b : Idx)
    {r : ℕ} (A : GenTensorVal4 r) (I : Fin r → Idx) :
    let e := adapted g p
    view e (slots (riemannAct g p (e a) (e b)) A) I =
      slots (bend (wedge g p) a b) (view e A) I := by
  intro e
  refine slots_intertwine _ _ _ A (fun i j => ?_) I
  have eq := h.recover hp (fun ν => ∑ σ, riemannAct g p (e a) (e b) σ ν * e i σ) j
  simp_rw [show ∀ k, coeff g p k (fun ν => ∑ σ, riemannAct g p (e a) (e b) σ ν * e i σ) =
    bend (wedge g p) a b i k from h.bend_coeff hp a b i] at eq
  exact eq

end TruthMines.Results.VacuumCumulativeContinuation
