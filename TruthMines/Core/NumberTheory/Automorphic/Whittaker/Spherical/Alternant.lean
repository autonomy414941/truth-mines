module

public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth.Parameters
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.SchurTriangular

/-! # Alternant -/

@[expose] public section

open TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth (descentExponents)

open Matrix
open scoped BigOperators

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical

variable {n : ℕ} (α : Fin n → ℂˣ)

def alternantMatrix (m : Fin n → ℤ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => (α i : ℂ) ^ m j

def alternant (m : Fin n → ℤ) : ℂ := (alternantMatrix α m).det

def staircase (i : Fin n) : ℤ := (descentExponents i : ℤ)

private theorem staircase_eq (i : Fin n) : staircase i = (n : ℤ) - 1 - i.val := by
  have hi := i.isLt
  simp only [staircase,descentExponents]
  omega

def centeredAlternant (m : Fin n → ℤ) : ℂ := alternant α (m+staircase)

private theorem coeff_invariant (σ : Equiv.Perm (Fin n)) (r : ℕ) :
    minusculeEulerCoefficient (α ∘ σ) r = minusculeEulerCoefficient α r := by
  unfold minusculeEulerCoefficient
  rw [eulerPolynomial_ofInducingValues,eulerPolynomial_ofInducingValues]
  have hp : (∏ i, (1-Polynomial.C (α (σ i) : ℂ)*Polynomial.X)) =
      ∏ i, (1-Polynomial.C (α i : ℂ)*Polynomial.X) :=
    σ.prod_comp Finset.univ (fun i => 1 - Polynomial.C (α i : ℂ)*Polynomial.X)
      (by intro i _; exact Finset.mem_univ i)
  change (-1 : ℂ)^r * (∏ i, (1-Polynomial.C (α (σ i) : ℂ)*Polynomial.X)).coeff r =
    (-1 : ℂ)^r * (∏ i, (1-Polynomial.C (α i : ℂ)*Polynomial.X)).coeff r
  rw [hp]

private theorem coeff_subset_after_perm (σ : Equiv.Perm (Fin n)) (r : ℕ) :
    (∑ J : StripSet (n := n) r, ∏ i ∈ J.val, (α (σ i) : ℂ)) = minusculeEulerCoefficient α r := by
  rw [← coeff_invariant α σ, minusculeEulerCoefficient_eq_sum]
  exact (Finset.sum_subtype _ (by intro J; simp [Finset.mem_powersetCard])
    (fun J => ∏ i ∈ J, (α (σ i) : ℂ))).symm

private theorem product_add_step (σ : Equiv.Perm (Fin n)) (m : Fin n → ℤ)
    (I : Finset (Fin n)) :
    (∏ i, (α (σ i) : ℂ)^(m i + stepTuple I i)) =
      (∏ i, (α (σ i) : ℂ)^m i) * ∏ i ∈ I, (α (σ i) : ℂ) := by
  simp only [zpow_add₀ (α (σ _)).ne_zero,Finset.prod_mul_distrib]
  congr 1
  have h (i : Fin n) : (α (σ i) : ℂ)^stepTuple I i = if i∈I then (α (σ i) : ℂ) else 1 := by
    by_cases hi : i ∈ I <;> simp [stepTuple,hi]
  simp only [h,← Finset.prod_filter]
  simp

theorem alternant_pieri (m : Fin n → ℤ) (r : ℕ) :
    minusculeEulerCoefficient α r * alternant α m =
    ∑ J : StripSet (n := n) r, alternant α (m+stepTuple J.val) := by
  classical
  let E := minusculeEulerCoefficient α r
  let c (σ : Equiv.Perm (Fin n)) : ℂ := ((Equiv.Perm.sign σ : ℤ) : ℂ)
  let term (σ : Equiv.Perm (Fin n)) (x : Fin n → ℤ) : ℂ :=
    c σ * ∏ i, (α (σ i) : ℂ)^x i
  have hd (x : Fin n → ℤ) : alternant α x = ∑ σ : Equiv.Perm (Fin n), term σ x :=
    Matrix.det_apply' _
  change E * alternant α m = _
  calc
    _ = ∑ σ, E * term σ m := by rw [hd,Finset.mul_sum]
    _ = ∑ σ, ∑ J : StripSet (n := n) r, term σ (m+stepTuple J.val) := by
      apply Finset.sum_congr rfl
      intro σ _
      have hterm (J : StripSet (n := n) r) : term σ (m+stepTuple J.val) =
          term σ m * (∏ i ∈ J.val, (α (σ i) : ℂ)) := by
        unfold term
        rw [mul_assoc]
        exact congrArg (c σ * ·) (product_add_step α σ m J.val)
      simp only [hterm]
      rw [← Finset.mul_sum,coeff_subset_after_perm α σ r]
      exact mul_comm _ _
    _ = ∑ J : StripSet (n := n) r, ∑ σ, term σ (m+stepTuple J.val) := Finset.sum_comm
    _ = _ := by simp only [hd]

theorem centeredAlternant_pieri (m : Fin n → ℤ) (r : ℕ) :
    minusculeEulerCoefficient α r * centeredAlternant α m =
    ∑ J : StripSet (n := n) r, centeredAlternant α (m+stepTuple J.val) := by
  unfold centeredAlternant
  rw [alternant_pieri]
  apply Finset.sum_congr rfl
  intro J _
  congr 1
  abel

theorem centeredAlternant_add_eq_zero_of_ascent (m : Fin n → ℤ) (hm : Antitone m)
    (J : Finset (Fin n)) {i j : Fin n} (h : i.val+1=j.val)
    (ha : (m+stepTuple J) i < (m+stepTuple J) j) :
    centeredAlternant α (m+stepTuple J) = 0 := by
  have hij : i < j := by change i.val < j.val; omega
  have hm' := hm hij.le
  have hs (x : Fin n) : 0 ≤ stepTuple J x ∧ stepTuple J x ≤ 1 := by
    by_cases hx : x ∈ J <;> simp [stepTuple,hx]
  change m i + stepTuple J i < m j + stepTuple J j at ha
  have he : ((m + stepTuple J)+staircase (n := n)) i = ((m+stepTuple J)+staircase (n := n)) j := by
    simp only [Pi.add_apply,staircase_eq]
    have hi' := hs i
    have hj' := hs j
    omega
  apply Matrix.det_zero_of_column_eq hij.ne
  intro x
  change (α x : ℂ)^(((m+stepTuple J)+staircase (n := n)) i) =
    (α x : ℂ)^(((m+stepTuple J)+staircase (n := n)) j)
  rw [he]

end Spherical
