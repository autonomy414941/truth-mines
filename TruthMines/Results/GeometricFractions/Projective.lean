module

public import TruthMines.Results.GeometricFractions.Box
public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Clearing denominators in a product of projective lines

Apply a fractional linear change in each variable and clear the maximum
allowed power of each denominator. This keeps the original box of degrees.
-/

@[expose] public section
noncomputable section

namespace TruthMines.GeometricFractions

open Filter Finset
open scoped Polynomial PowerSeries
open scoped Classical Topology

open MvPolynomial

variable {R S I : Type} [CommRing R] [CommRing S]

structure Frame (R : Type) where
  a : R
  b : R
  c : R
  e : R

namespace Frame

def map (f : R →+* S) (A : Frame R) : Frame S := ⟨f A.a,f A.b,f A.c,f A.e⟩

def low (A : Frame R) (z : R) := A.a + A.b * z
def high (A : Frame R) (z : R) := A.c + A.e * z
def det (A : Frame R) := A.a * A.e - A.b * A.c

def step (t : R) : Frame R := ⟨1+t,t,-t,1-t⟩

@[simp] theorem det_step (t : R) : (step t).det = 1 := by
  simp only [step,det]
  ring

@[simp] theorem map_step (f : R →+* S) (t : R) : (step t).map f = step (f t) := by
  simp [map,step]

end Frame

variable [Fintype I] {d : I → ℕ}

def pull (d : I → ℕ) (A : I → Frame R) (P : MvPolynomial I R) : MvPolynomial I R :=
  ∑ s ∈ P.support, C (P.coeff s) * ∏ i,
    ((A i).map C).high (X i) ^ s i * ((A i).map C).low (X i) ^ (d i - s i)

theorem pull_box [Nontrivial R] (A : I → Frame R) {P : MvPolynomial I R} (hp : InBox d P) :
    InBox d (pull d A P) := by
  refine InBox.sum _ fun s hs i => (degreeOf_mul_le ..).trans ?_
  rw [degreeOf_C,zero_add]
  refine (degreeOf_prod_le ..).trans ?_
  have hl (j : I) (a b : R) :
      degreeOf i (C a + C b * X j) ≤ if i = j then 1 else 0 := by
    refine (degreeOf_add_le ..).trans (max_le ?_ ((degreeOf_mul_le ..).trans ?_))
    · simp
    · simp [degreeOf_X]
  calc
    _ ≤ ∑ j : I, if i = j then d j else 0 := by
      refine sum_le_sum fun j _ => (degreeOf_mul_le ..).trans
        ((Nat.add_le_add ((degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ (hl j _ _)))
          ((degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ (hl j _ _)))).trans ?_)
      have hf := inBox_iff.mp hp s hs j
      split <;> simp [hf]
    _ = _ := by simp

theorem eval_pull (f : R →+* S) (A : I → Frame R) (v w : I → S)
    (hv : ∀ i, ((A i).map f).low (v i) * w i = ((A i).map f).high (v i))
    {P : MvPolynomial I R} (hp : InBox d P) :
    eval₂Hom f v (pull d A P) =
      (∏ i, ((A i).map f).low (v i) ^ d i) * eval₂Hom f w P := by
  have he (i : I) (x : MvPolynomial I R) :
      eval₂Hom f v (((A i).map C).high x) = ((A i).map f).high (eval₂Hom f v x) ∧
      eval₂Hom f v (((A i).map C).low x) = ((A i).map f).low (eval₂Hom f v x) := by
    simp [Frame.low,Frame.high,Frame.map]
  rw [pull,map_sum,show eval₂Hom f w P = _ from eval₂_eq' f w P,mul_sum]
  refine sum_congr rfl fun s hs => ?_
  simp only [map_mul,map_prod,map_pow,eval₂Hom_C,(he _ _).1,(he _ _).2,eval₂Hom_X']
  rw [mul_left_comm _ (f _),← prod_mul_distrib]
  refine congrArg (f (P.coeff s) * ·) (prod_congr rfl fun i _ => ?_)
  rw [← hv,mul_pow,mul_right_comm,← pow_add,Nat.add_sub_of_le (inBox_iff.mp hp s hs i)]

end TruthMines.GeometricFractions
