module

public import TruthMines.Results.VacuumCumulativeContinuation.Slots
import Mathlib.Tactic.Ring

/-! # First variation in a moving frame of any tensor rank -/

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

variable {r : ℕ} {p : V} {e : V → Axes} {A : GenTensorField4 r}

theorem smooth_view {s : Set V} {n : ℕ∞ω}
    (he : ∀ i j, ContDiffOn ℝ n (fun q => e q i j) s)
    (ha : ∀ I, ContDiffOn ℝ n (fun q => A q I) s)
    (I : Fin r → Idx) : ContDiffOn ℝ n (fun q => view (e q) (A q) I) s := by
  induction r with
  | zero => exact ha Fin.elim0
  | succ r ih =>
    rw [← Fin.cons_self_tail I]
    simp only [view_cons]
    exact ContDiffOn.sum fun i _ => (he _ i).mul
      (ih (A := fun q => row (A q) i) (fun K => ha (Fin.cons i K)) _)

theorem diff_view
    (he : ∀ i j, DifferentiableAt ℝ (fun q => e q i j) p)
    (ha : ∀ I, DifferentiableAt ℝ (fun q => A q I) p)
    (I : Fin r → Idx) : DifferentiableAt ℝ (fun q => view (e q) (A q) I) p := by
  induction r with
  | zero => exact ha Fin.elim0
  | succ r ih =>
    rw [← Fin.cons_self_tail I]
    simp only [view_cons]
    exact DifferentiableAt.fun_sum fun i _ => (he _ i).fun_mul
      (ih (A := fun q => row (A q) i) (fun K => ha (Fin.cons i K)) _)

private theorem vary_head (d z t s b : Idx → ℝ) (C D E : Axes) (i : Idx)
    (h : ∀ j, d j + (∑ k, D k j * E i k) = ∑ k, C i k * E k j) :
    ∑ j, (d j * z j + E i j * (t j + s j - b j)) =
      (∑ j, E i j * t j) + ((∑ k, C i k * (∑ j, E k j * z j)) + ∑ j, E i j * s j)
      - ∑ j, E i j * ((∑ k, D j k * z k) + b j) := by
  have aux : ∑ j, d j * z j =
      (∑ k, C i k * ∑ j, E k j * z j) - ∑ j, E i j * ∑ k, D j k * z k := by
    simp_rw [fun j => eq_sub_of_add_eq (h j), sub_mul, Finset.sum_sub_distrib,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun j k => D k j * E i k * z j)]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_ <;> ring
  simp only [mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [aux]
  ring

/-- The same calculation covers the ordinary covariant derivative and
intertwining the curvature endomorphisms, with the frame held fixed. -/
theorem vary_view
    (he : ∀ i j, DifferentiableAt ℝ (fun q => e q i j) p)
    (ha : ∀ I, DifferentiableAt ℝ (fun q => A q I) p)
    (μ : Idx) (C D : Axes)
    (h : ∀ i j, pderivE4 μ (fun q => e q i j) p + (∑ k, D k j * e p i k) =
      ∑ k, C i k * e p k j)
    (I : Fin r → Idx) :
    pderivE4 μ (fun q => view (e q) (A q) I) p =
      view (e p) (fun K => pderivE4 μ (fun q => A q K) p) I +
      slots C (view (e p) (A p)) I - view (e p) (slots D (A p)) I := by
  induction r with
  | zero =>
    simp [view,genFrameTransform4,slots]
  | succ r ih =>
    rw [← Fin.cons_self_tail I]
    generalize I 0 = a
    generalize Fin.tail I = K
    let U (i : Idx) (q : V) := row (A q) i
    have hu (i : Idx) (L : Fin r → Idx) :
        DifferentiableAt ℝ (fun q => U i q L) p := ha _
    have hd (i : Idx) := diff_view he (hu i) K
    rw [view_slots_cons]
    simp only [slots_cons,view_cons]
    rw [pderivE4_finset_sum _ (fun i _ => (he a i).fun_mul (hd i))]
    simp_rw [fun i => pderivE4_mul (he a i) (hd i) μ, fun i => ih (hu i) K]
    have eq : slots C (row (view (e p) (A p)) a) K =
        ∑ i, e p a i * slots C (view (e p) (U i p)) K := by
      simp only [slots,row,view_cons,U,Finset.mul_sum]
      rw [Finset.sum_comm (f := fun i k => ∑ j, e p a i * (C (K k) j *
        view (e p) (row (A p) i) (Function.update K k j)))]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
    rw [eq]
    exact vary_head _ (fun x => view (e p) (U x p) K)
      (fun x => view (e p) (fun L => pderivE4 μ (fun q => U x q L) p) K)
      (fun x => slots C (view (e p) (U x p)) K)
      (fun x => view (e p) (slots D (U x p)) K) C D (e p) a (h a)

end TruthMines.Results.VacuumCumulativeContinuation
