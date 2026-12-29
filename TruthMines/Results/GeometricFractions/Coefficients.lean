module

public import TruthMines.Results.GeometricFractions.Growth
public import TruthMines.Results.GeometricFractions.Projective

/-!
# Coefficient bounds for moving projective substitutions
-/

@[expose] public section
noncomputable section

namespace TruthMines.GeometricFractions

open Filter Finset
open scoped Polynomial
open scoped Classical Topology
open TruthMines.SparseFractions

open MvPolynomial

variable {a : ℤ} {K I J : Type} [Field K] {r : Root a K} {U : ℕ → ℝ}
  {F G : ℕ → MvPolynomial I K}

def ModerateCoeffs (r : Root a K) (U : ℕ → ℝ) (F : ℕ → MvPolynomial I K) :=
  ∀ s, Moderate r U (fun n => (F n).coeff s)

namespace ModerateCoeffs

theorem fixed (hr : Generated r) (P : MvPolynomial I K) :
    ModerateCoeffs r U (fun _ => P) := fun _ => Moderate.const hr _ _

theorem constants (hr : Generated r) {f : ℕ → K} (h : Moderate r U f) :
    ModerateCoeffs r U (fun n => (C (f n) : MvPolynomial I K)) := by
  intro s
  simp only [coeff_C]
  by_cases he : 0 = s
  · simpa [he] using h
  · simp only [he]
    exact Moderate.const hr _ _

theorem add (h : ModerateCoeffs r U F) (h' : ModerateCoeffs r U G) (hu : ∀ n, 1 ≤ U n) :
    ModerateCoeffs r U (fun n => F n + G n) := by
  intro s
  exact (h s).add (h' s) hu

theorem mul (h : ModerateCoeffs r U F) (h' : ModerateCoeffs r U G) (hu : ∀ n, 1 ≤ U n) :
    ModerateCoeffs r U (fun n => F n * G n) := by
  intro s
  simp only [coeff_mul]
  exact Moderate.sum hu _ fun i => (h i.1).mul (h' i.2)

theorem pow (h : ModerateCoeffs r U F) (hr : Generated r) (hu : ∀ n, 1 ≤ U n) (k : ℕ) :
    ModerateCoeffs r U (fun n => F n ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact fixed hr _
  | succ k ih => simp only [pow_succ]; exact ih.mul h hu

theorem sum (hu : ∀ n, 1 ≤ U n) (S : Finset J) {A : ℕ → J → MvPolynomial I K}
    (h : ∀ j, ModerateCoeffs r U (fun n => A n j)) :
    ModerateCoeffs r U (fun n => ∑ j ∈ S, A n j) := by
  intro s
  simp only [coeff_sum]
  exact Moderate.sum hu _ fun j => h j s

theorem prod (hr : Generated r) (hu : ∀ n, 1 ≤ U n) (S : Finset J)
    {A : ℕ → J → MvPolynomial I K} (h : ∀ j, ModerateCoeffs r U (fun n => A n j)) :
    ModerateCoeffs r U (fun n => ∏ j ∈ S, A n j) := by
  induction S using Finset.induction_on with
  | empty => simp only [prod_empty]; exact fixed hr _
  | @insert j S hj ih => simp only [prod_insert hj]; exact (h j).mul ih hu

end ModerateCoeffs

structure ModerateFrame (r : Root a K) (U : ℕ → ℝ) (A : ℕ → Frame K) : Prop where
  a : Moderate r U (fun n => (A n).a)
  b : Moderate r U (fun n => (A n).b)
  c : Moderate r U (fun n => (A n).c)
  e : Moderate r U (fun n => (A n).e)

theorem moderate_pull [Fintype I] (hr : Generated r) (hu : ∀ n, 1 ≤ U n)
    {A : ℕ → I → Frame K} (ha : ∀ i, ModerateFrame r U (fun n => A n i))
    (d : I → ℕ) (P : MvPolynomial I K) :
    ModerateCoeffs r U (fun n => pull d (A n) P) := by
  unfold pull
  apply ModerateCoeffs.sum hu
  intro s
  refine (ModerateCoeffs.fixed hr _).mul (ModerateCoeffs.prod hr hu _ ?_) hu
  intro i
  have hx := ModerateCoeffs.fixed (U := U) hr (X i)
  have hc {f : ℕ → K} (h : Moderate r U f) := ModerateCoeffs.constants (I := I) hr h
  exact (((hc (ha i).c).add ((hc (ha i).e).mul hx hu) hu).pow hr hu _).mul
    (((hc (ha i).a).add ((hc (ha i).b).mul hx hu) hu).pow hr hu _) hu

end TruthMines.GeometricFractions
