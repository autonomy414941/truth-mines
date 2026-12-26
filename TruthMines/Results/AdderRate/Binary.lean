module

public import TruthMines.Results.IntegerAdder.Endpoints

/-!
# Signed disagreements and output imbalance for independent inputs
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AdderRate

open Finset Function Real
open scoped Classical

open IntegerAdder TruthMines.Core.InformationTheory

variable {I A B : Type} [Fintype A] [Fintype B]

/-- Factorization of a mixed moment, without normalizing the two factors separately. -/
private theorem mixed (p : Law (A × B)) (hind : Independent p.w)
    (u : A → ℝ) (v : B → ℝ) :
    p.mean (fun z ↦ u z.1 * v z.2) =
      p.mean (fun z ↦ u z.1) * p.mean (fun z ↦ v z.2) := by
  obtain ⟨f,g,h⟩ := hind
  have fac (a : A → ℝ) (b : B → ℝ) : p.mean (fun z ↦ a z.1 * b z.2) =
      (∑ i, f i*a i) * (∑ i, g i*b i) := by
    rw [Law.mean, Fintype.sum_prod_type, sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ ↦ by rw [h]; dsimp; ring
  have h₁ := fac u (fun _ ↦ 1)
  have h₂ := fac (fun _ ↦ 1) v
  have h₃ := fac (fun _ ↦ 1) (fun _ ↦ 1)
  simp only [one_mul, mul_one, Law.const] at h₁ h₂ h₃
  rw [fac,h₁,h₂]
  linear_combination ((∑ i, f i*u i) * (∑ i, g i*v i)) * h₃

def changeBit (x y : Letter 0) : ℝ := x.val - (y.val : ℝ)

def field (b : ℝ) (x y : Letter 0) : ℝ := 2*b*changeBit x y - b^2

private theorem skew_bit (x y : Letter 0) :
    skew (addLetter x y) = 1 - (x.val : ℝ) - y.val := by
  fin_cases x <;> fin_cases y <;> norm_num [skew,point,lo,hi,addLetter,Fin.ext_iff]

private theorem diff_bit (x y : Letter 0) :
    center (addLetter x y) = x.val + (y.val : ℝ) - 2*((x.val : ℝ)*y.val) := by
  fin_cases x <;> fin_cases y <;> norm_num [center,point,mid,addLetter,Fin.ext_iff]

theorem center_reflect (x y : Letter 0) :
    center (addLetter x (flipLetter y)) = 1-center (addLetter x y) := by
  fin_cases x <;> fin_cases y <;>
    norm_num [center,point,mid,flipLetter,addLetter,Fin.ext_iff]

theorem change_reflect (x y : Letter 0) :
    changeBit x (flipLetter y) = -skew (addLetter x y) := by
  fin_cases x <;> fin_cases y <;>
    norm_num [skew,point,lo,hi,flipLetter,changeBit,addLetter,Fin.ext_iff]

variable (X : A → I → Letter 0) (Y : B → I → Letter 0)

def change (i : I) (z : A × B) := changeBit (X z.1 i) (Y z.2 i)
def imbalance (i : I) (z : A × B) := skew (output X Y z i)
def disagreement (i : I) (z : A × B) := center (output X Y z i)
def fields [Fintype I] (b : I → ℝ) (z : A × B) := ∑ i, field (b i) (X z.1 i) (Y z.2 i)

theorem mean_identity (p : Law (A × B)) (hind : Independent p.w) (i : I) :
    p.mean (imbalance X Y i)^2 = 1-2*p.mean (disagreement X Y i)+p.mean (change X Y i)^2 := by
  have h := mixed p hind (fun a ↦ ((X a i).val : ℝ)) (fun b ↦ ((Y b i).val : ℝ))
  unfold imbalance disagreement change
  simp only [output, changeBit, skew_bit, diff_bit,
    p.add, p.sub, p.const, p.mul, h]
  ring

/-- A score with a lower bound on its mean and an exponential counting bound.
The first stage constructs these scores letter by letter. The second uses
a bound on the partition sum for the reflected code. -/
def Line (base slope C r : ℝ) : Prop :=
  ∀ {I A B : Type} [Fintype I] [Fintype A] [Fintype B]
    (X : A → I → Letter 0) (Y : B → I → Letter 0), Decodes X Y →
    ∀ (b : I → ℝ) (p : Law (A × B)), Independent p.w → ∃ F : A × B → ℝ,
      p.mean (fun z ↦ r*fields X Y b z - slope*centers X Y z) ≤ p.mean F ∧
      ∑ z, exp (F z) ≤ ∏ i, exp (base+(r^2/C-r)*(b i)^2)

end TruthMines.Results.AdderRate
