module

public import TruthMines.Results.VacuumHarmonicContinuation.HessianWave
public import TruthMines.Results.VacuumCumulativeContinuation.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Component bounds for the observer norm and algebraic curvature action -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open TruthMines.Results.VacuumCumulativeContinuation.Polar
namespace Clock

variable {g : Sym2Field4} {U : Set V} {p : V} {r : ℕ} {d : Idx}

def size (A : Arr r) := Real.sqrt (∑ I, A I ^ 2)

def Fits (A : Arr r) (c : ℝ) := ∀ I, |A I| ≤ c

variable {A B : Arr r} {x y : ℝ}

theorem size_nn (A : Arr r) : 0 ≤ size A := Real.sqrt_nonneg _

theorem size_sq (A : Arr r) : size A ^ 2 = ∑ I, A I ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem fits_size (A : Arr r) : Fits A (size A) := by
  intro I
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun K => A K ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ I))

theorem Fits.nn (h : Fits A x) : 0 ≤ x :=
  (abs_nonneg _).trans (h (fun _ => 0))

theorem Fits.le (h : Fits A x) (he : x ≤ y) : Fits A y := fun I => (h I).trans he

theorem Fits.cut {C : Arr (r+1)} (h : Fits C x) (i : Idx) :
    Fits (row C i) x := fun I => h (Fin.cons i I)

theorem Fits.add (h : Fits A x) (h' : Fits B y) : Fits (A+B) (x+y) :=
  fun I => bound_add (h I) (h' I)

theorem Fits.sub (h : Fits A x) (h' : Fits B y) : Fits (A-B) (x+y) :=
  fun I => bound_sub (h I) (h' I)

theorem Fits.swap {A : Arr (r+2)} (h : Fits A x) : Fits (curl A) (2*x) := by
  have ht : Fits (transpose A) x := fun _ => h _
  exact (h.sub ht).le (by linarith)

theorem fits_cons {A : Arr (r+1)} (h : ∀ i, Fits (row A i) x) : Fits A x := by
  intro K
  simpa only [row,Fin.cons_self_tail] using h (K 0) (Fin.tail K)

theorem abs_sign_mul (i : Idx) (x : ℝ) : |sign i * x| = |x| := by
  unfold sign
  split <;> simp

theorem Fits.cross {C : Arr (r+3)} (h : Fits C x) : Fits (crossTr C) (4*x) := by
  intro I
  exact sum_abs4 fun a => by rw [abs_sign_mul]; exact h _

theorem sum_cap {n : ℕ} {f : Fin n → ℝ} (h : ∀ i, |f i| ≤ x) :
    |∑ i, f i| ≤ n*x := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)).trans_eq (by simp)

theorem Fits.slotsBound (h : Fits A x) {C : Axes} (hc : ∀ i j, |C i j| ≤ y) :
    Fits (slots C A) (r*(4*(y*x))) :=
  fun _ => sum_cap fun _ => sum_abs4 fun _ => bound_mul (hc _ _) (h _)

theorem Fits.act {W : Arr 4} (hw : Fits W x) (ha : Fits A y) :
    Fits (twist W A) (r*(4*(x*y))) := by
  intro I
  apply ha.slotsBound (C := bend (entries W) (I 0) (I 1))
  intro i j
  rw [bend,neg_mul,abs_neg,abs_sign_mul]
  exact hw _

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
