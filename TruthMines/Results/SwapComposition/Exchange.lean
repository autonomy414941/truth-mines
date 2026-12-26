module

public import TruthMines.Results.SwapComposition.Product
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The logical path gap and its exact local witnesses. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.SwapComposition

open Finset TruthMines.Core TruthMines.Core.InformationTheory
open scoped Classical InnerProductSpace

variable {A B Q E T J : Type} [Fintype A] [Fintype B] [Fintype Q] [Fintype E]
  [Fintype T] [Fintype J]

private theorem rotate (f : Triple A → ℝ) :
    ∑ i : Triple A, f (i.2.2,i.1,i.2.1) = ∑ i, f i :=
  Equiv.sum_comp
    (⟨fun i => (i.2.2,i.1,i.2.1),fun i => (i.2.1,i.2.2,i.1),
      fun _ => rfl,fun _ => rfl⟩ : Triple A ≃ Triple A) f

private theorem flip12 (f : Triple A → ℝ) :
    ∑ i : Triple A, f (i.2.1,i.1,i.2.2) = ∑ i, f i :=
  Equiv.sum_comp
    (⟨fun i => (i.2.1,i.1,i.2.2),fun i => (i.2.1,i.1,i.2.2),
      fun _ => rfl,fun _ => rfl⟩ : Triple A ≃ Triple A) f

private theorem triangle_sq (a b c : ℂ) :
    ‖a-b‖^2 + ‖b-c‖^2 + ‖c-a‖^2 ≤ 3 * (‖a‖^2 + ‖b‖^2 + ‖c‖^2) := by
  have h := sq_nonneg ‖a+b+c‖
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im] at h ⊢
  linarith

theorem path_bound (w : Vec (Triple A)) (hw : ‖w‖ = 1) :
    (2 - Real.sqrt 3)/4 ≤ logical w := by
  let f := fun i : Triple A => ‖w i - w (i.2.2,i.1,i.2.1)‖^2
  let g := fun i : Triple A => ‖w i‖^2
  let r := fun i : Triple A => (i.2.2,i.1,i.2.1)
  have h : ∑ i, (f i + f (r i) + f (r (r i))) ≤
      ∑ i, 3 * (g i + g (r i) + g (r (r i))) :=
    sum_le_sum fun i _ => triangle_sq (w i) (w (r i)) (w (r (r i)))
  rw [← Finset.mul_sum, sum_add_distrib, sum_add_distrib, sum_add_distrib,
    sum_add_distrib, rotate (fun i => f (r i)), rotate f, rotate (fun i => g (r i)),
    rotate g] at h
  have hg : ∑ i, g i = 1 := (EuclideanSpace.norm_sq_eq w).symm.trans (by rw [hw,one_pow])
  let z := exchange false w - exchange true w
  have hz : ‖z‖^2 = ∑ i, f i := by
    rw [EuclideanSpace.norm_sq_eq, ← flip12 f]
    rfl
  have hn : ‖z‖ ≤ Real.sqrt 3 :=
    (Real.le_sqrt (norm_nonneg _) (by norm_num)).mpr (by linarith only [h,hg,hz])
  have hl := (Complex.re_le_norm ⟪w,z⟫_ℂ).trans (norm_inner_le_norm _ _)
  rw [hw, one_mul] at hl
  exact div_le_div_of_nonneg_right (sub_le_sub_left (hl.trans hn) _) (by norm_num)

theorem pair_good (b : Bool) (j : J) : good b (pair b j) := by
  have h := atom_on J
  refine ⟨?_,?_⟩
  · unfold pair
    rw [Complex.ofReal_inv]
    apply equal_norm
    · rw [prod_norm,h.norm_eq_one,h.norm_eq_one,one_mul]
    · rw [norm_smul,prod_norm,h.norm_eq_one,h.norm_eq_one]
      cases b <;> simp
    rw [inner_smul_right,prod_inner,orthonormal_iff_ite.mp h none (some j)]
    simp
  intro i k
  cases b <;> simp [pair,prodVec] <;> ring

theorem pair_first (b : Bool) (j : J) :
    prob (atom none) (pair b j) = 1/2 := by
  have h := atom_on J
  rw [prob, pair, record_smul,record_add,record_smul,record_prod,record_prod,
    orthonormal_iff_ite.mp h none none,orthonormal_iff_ite.mp h none (some j)]
  simp only [reduceCtorEq, ↓reduceIte, zero_smul, one_smul, smul_zero, add_zero, norm_smul,
    h.norm_eq_one, mul_one]
  rw [Complex.ofReal_inv]
  change ‖half‖^2 = _
  rw [half_norm, half_sq, one_div]

theorem pair_second (b : Bool) (j : J) :
    prob (atom (some j)) (pair b j) = 1/2 := by
  have h := atom_on J
  rw [prob, pair, record_smul,record_add,record_smul,record_prod,record_prod,
    orthonormal_iff_ite.mp h (some j) none, orthonormal_iff_ite.mp h (some j) (some j)]
  simp only [reduceCtorEq, ↓reduceIte, zero_smul, one_smul, zero_add, norm_smul, h.norm_eq_one,
    mul_one]
  have he : ‖(if b then -1 else 1 : ℂ)‖ = 1 := by cases b <;> simp
  rw [he, mul_one]
  rw [Complex.ofReal_inv]
  change ‖half‖^2 = _
  rw [half_norm, half_sq, one_div]

end TruthMines.Results.SwapComposition
