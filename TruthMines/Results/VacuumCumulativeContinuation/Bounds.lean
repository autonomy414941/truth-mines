module

public import TruthMines.Results.VacuumCumulativeContinuation.Measurement
public import TruthMines.Results.VacuumCumulativeContinuation.MagneticIdentity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Elementary estimates for the electric and magnetic components -/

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

def cap (A : A3) (x : ℝ) := ∀ i j, |A i j| ≤ x
structure Caps (X : Pair) (x : ℝ) : Prop where
  left : cap X.1 x
  right : cap X.2 x

theorem cap.nonneg {A : A3} {x : ℝ} (h : cap A x) : 0 ≤ x :=
  (abs_nonneg _).trans (h 0 0)

theorem Region.cap_X (h : Region g U) (hp : p ∈ U) :
    Caps (modes g p) (curvNorm4 g 0 p) :=
  ⟨fun _ _ => h.jet_le hp 0 _,fun _ _ => h.jet_le hp 0 _⟩

theorem Region.cap_D (h : Region g U) (hp : p ∈ U) (d : Idx) :
    Caps (modesD g p d) (curvNorm4 g 1 p) :=
  ⟨fun _ _ => h.jet_le hp 1 _,fun _ _ => h.jet_le hp 1 _⟩

def magnitude (B : A3) := Real.sqrt (mag2 B)

theorem mag_squared (B : A3) : magnitude B ^ 2 = mag2 B := by
  apply Real.sq_sqrt
  unfold mag2 inn
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg (B i j)

theorem cap_magnitude (B : A3) : cap B (magnitude B) := by
  intro i j
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  rw [sq]
  have h (a b : J) := mul_self_nonneg (B a b)
  exact (Finset.single_le_sum (f := fun b => B i b * B i b)
    (fun b _ => h i b) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun a => ∑ b, B a b * B a b)
      (fun a _ => Finset.sum_nonneg fun b _ => h a b) (Finset.mem_univ i))

theorem sum_abs3 {f : J → ℝ} {x : ℝ} (hf : ∀ i, |f i| ≤ x) : |∑ i, f i| ≤ 3*x := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hf i)).trans_eq (by simp)

theorem sum_abs4 {f : Idx → ℝ} {x : ℝ} (hf : ∀ i, |f i| ≤ x) : |∑ i, f i| ≤ 4*x := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hf i)).trans_eq (by simp)

theorem bound_add {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) : |x+y| ≤ a+b :=
  (abs_add_le x y).trans (add_le_add hx hy)

theorem bound_sub {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) : |x-y| ≤ a+b :=
  (abs_sub x y).trans (add_le_add hx hy)

theorem bound_mul {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) : |x*y| ≤ a*b := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

variable {A B C : A3} {x y z : ℝ}

theorem cap.inn_le (ha : cap A x) (hb : cap B y) : |inn A B| ≤ 9*x*y := by
  refine (sum_abs3 fun i => sum_abs3 fun j => bound_mul (ha i j) (hb i j)).trans_eq ?_
  ring

theorem cap.cycle_le (ha : cap A x) (hb : cap B y) (hc : cap C z) :
    |cycle A B C| ≤ 27*x*y*z := by
  refine (sum_abs3 fun i => sum_abs3 fun j => sum_abs3 fun k =>
    bound_mul (bound_mul (ha i j) (hb j k)) (hc k i)).trans_eq ?_
  ring

theorem cap.cross_le (ha : cap A x) (hb : cap B y) (i j : J) :
    |cross (column A j) (column B j) i| ≤ 2*x*y := by
  refine (bound_sub (bound_mul (ha (i+1) j) (hb (i+2) j))
    (bound_mul (ha (i+2) j) (hb (i+1) j))).trans_eq ?_
  ring

theorem cap.comm_le (ha : cap A x) (hb : cap B y) (i : J) :
    |comm A B i| ≤ 6*x*y :=
  (sum_abs3 fun j => ha.cross_le hb i j).trans_eq (by ring)

theorem cap.spin_le (ha : cap A x) {u : Triple} (hu : ∀ j, |u j| ≤ y) :
    cap (spin u A) (4*y*x) := by
  have ho (i j : J) : |oneSide u A i j| ≤ y*x + y*x :=
    bound_sub (bound_mul (hu _) (ha _ j)) (bound_mul (hu _) (ha _ j))
  exact fun i j => (bound_add (ho i j) (ho j i)).trans_eq (by ring)

end TruthMines.Results.VacuumCumulativeContinuation
