module

public import TruthMines.Results.VacuumCumulativeContinuation.Bend
public import TruthMines.Results.VacuumShrinkingEndContinuation.NormalFrameExtension
import Mathlib.Tactic.Ring

/-! # Covariant tensor components and the connection on all slots -/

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

variable {r : ℕ}

/-- The first index of an axis array labels the frame vectors. -/
def view (e : Axes) (A : GenTensorVal4 r) : GenTensorVal4 r :=
  genFrameTransform4 (fun μ a => e a μ) A

def row (A : GenTensorVal4 (r+1)) (a : Idx) : GenTensorVal4 r :=
  fun I => A (Fin.cons a I)

theorem view_cons (e : Axes) (A : GenTensorVal4 (r+1)) (a : Idx) (I : Fin r → Idx) :
    view e A (Fin.cons a I) = ∑ μ, e a μ * view e (row A μ) I :=
  genFrameTransform4_cons _ A a I

def slots (C : Axes) (A : GenTensorVal4 r) : GenTensorVal4 r := fun I =>
  ∑ k, ∑ j, C (I k) j * A (Function.update I k j)

theorem slots_cons (C : Axes) (A : GenTensorVal4 (r+1)) (a : Idx) (I : Fin r → Idx) :
    slots C A (Fin.cons a I) =
      (∑ j, C a j * A (Fin.cons j I)) + slots C (row A a) I := by
  unfold slots row
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,Fin.update_cons_zero,Fin.cons_update]

theorem view_add (e : Axes) (A B : GenTensorVal4 r) (I : Fin r → Idx) :
    view e (fun K => A K + B K) I = view e A I + view e B I :=
  genFrameTransform4_add _ A B I

theorem view_sub (e : Axes) (A B : GenTensorVal4 r) (I : Fin r → Idx) :
    view e (fun K => A K - B K) I = view e A I - view e B I := by
  unfold view
  simp_rw [sub_eq_add_neg, ← neg_one_mul (B _),genFrameTransform4_add,genFrameTransform4_smul,
    neg_one_mul]

theorem view_sum {ι : Type*} [Fintype ι] (e : Axes) (f : ι → GenTensorVal4 r)
    (I : Fin r → Idx) :
    view e (fun K => ∑ j, f j K) I = ∑ j, view e (f j) I :=
  genFrameTransform4_finset_sum _ _ f I

theorem view_smul (e : Axes) (c : ℝ) (A : GenTensorVal4 r) (I : Fin r → Idx) :
    view e (fun K => c * A K) I = c * view e A I :=
  genFrameTransform4_smul _ c A I

theorem view_slots_cons (e C : Axes) (A : GenTensorVal4 (r+1)) (a : Idx) (I : Fin r → Idx) :
    view e (slots C A) (Fin.cons a I) =
      ∑ i, e a i * ((∑ j, C i j * view e (row A j) I) +
        view e (slots C (row A i)) I) := by
  rw [view_cons]
  refine Finset.sum_congr rfl fun i _ => ?_
  have eq : row (slots C A) i = fun K =>
      (∑ j, C i j * row A j K) + slots C (row A i) K := funext (slots_cons C A i)
  rw [eq,view_add,view_sum e (fun j K => C i j * row A j K)]
  simp_rw [view_smul]

def conn (g : Sym2Field4) (p : V) (μ : Idx) : Axes :=
  fun i j => christoffel4 g p j μ i

theorem cov_as_slots (g : Sym2Field4) (A : GenTensorField4 r)
    (p : V) (μ : Idx) : row (covDerivGen4 g A p) μ =
    fun I => pderivE4 μ (fun q => A q I) p - slots (conn g p μ) (A p) I :=
  funext (covDerivGen4_cons g A p μ)

end TruthMines.Results.VacuumCumulativeContinuation
