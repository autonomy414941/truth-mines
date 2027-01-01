module

public import TruthMines.Results.FractionalSpectrum.Orientation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sparsity after marking. At most two original orderings can
contribute per coordinate to a row of the tensor majorant. -/

@[expose] public noncomputable section

open scoped Classical Matrix
open Finset Matrix
open TruthMines.Core.LinearAlgebra.PSDProducts TruthMines.Core.Combinatorics.Pentagon TruthMines.Core.Combinatorics.PentagonKernel
namespace TruthMines.Results.FractionalSpectrum

variable {d n a b : ℕ}

def embed (f : Input d a n → Output d b n) (x : Input d a n) :=
  (x.1,mark f x)

def sparse (f : Input d a n → Output d b n) : Mat (Input d a n) :=
  (blocked a (tensor (limit d) n)).submatrix (embed f) (embed f)

variable (f : Input d a n → Output d b n)

theorem sparse_apply (x y : Input d a n) :
    sparse f x y = if x.1 = y.1 then
      ∏ i, limit d (mark f x i) (mark f y i) else 0 := by
  simp only [sparse,submatrix_apply,blocked_apply,embed,tensor_apply]

theorem sparse_nonneg (x y : Input d a n) : 0 ≤ sparse f x y := by
  rw [sparse_apply]
  split
  · exact prod_nonneg fun _ _ => limit_nonneg _ _
  · exact le_rfl

theorem sparse_symm (x y : Input d a n) : sparse f x y = sparse f y x := by
  rw [sparse_apply,sparse_apply]
  by_cases e : x.1 = y.1
  · rw [ite_eq_left e, ite_eq_left e.symm]
    exact prod_congr rfl fun _ _ => limit_symm _ _
  · simp [e, Ne.symm e]

private theorem sparse_le (hd : 0 < d) (x y : Input d a n) :
    sparse f x y ≤ price d ^ n := by
  rw [sparse_apply]
  split
  · have h := prod_le_prod₀ (s := univ) (f := fun i =>
      limit d (mark f x i) (mark f y i)) (fun _ _ => limit_nonneg _ _)
      (fun i _ => limit_le hd _ _ (orient_ne _ _))
    simpa using h
  · exact pow_nonneg (price_pos hd).le _

private theorem sparse_support {x y : Input d a n} (h : sparse f x y ≠ 0) :
    x.1 = y.1 ∧ outer x = outer y ∧
      ∀ i, (inner y i).val ∈ both (mark f x i).2.1 (mark f x i).2.2 := by
  rw [sparse_apply] at h
  split at h
  next he =>
    have hl (i : Fin n) : limit d (mark f x i) (mark f y i) ≠ 0 :=
      fun e => h (prod_eq_zero (mem_univ i) e)
    refine ⟨he, funext fun i => (limit_support (hl i)).1, fun i => ?_⟩
    have ep : (mark f y i).2 = (inner y i).val ∨
        (mark f y i).2 = (inner y i).val.swap := orient_cases _ _
    rcases (limit_support (hl i)).2 with e|e <;> rcases ep with k|k <;>
      simp [both,e,k]
  next => contradiction

private theorem support_size (x : Input d a n) :
    #(univ.filter fun y => sparse f x y ≠ 0) ≤ 2^n := by
  let s := univ.filter fun y => sparse f x y ≠ 0
  let g (y : Input d a n) (i : Fin n) := (inner y i).val
  have hi : Set.InjOn g ↑s := by
    intro y hy z hz e
    obtain ⟨ey,py,_⟩ := sparse_support f (mem_filter.mp hy).2
    obtain ⟨ez,pz,_⟩ := sparse_support f (mem_filter.mp hz).2
    exact Prod.ext (ey.symm.trans ez) (funext fun i => Prod.ext
      (congrFun (py.symm.trans pz) i) (Subtype.ext (congrFun e i)))
  refine (size_product hi).trans ?_
  have h (i : Fin n) : #(s.image fun y => g y i) ≤ 2 := by
    refine le_trans (card_le_card ?_) (both_le (mark f x i).2.1 (mark f x i).2.2)
    intro v hv
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    exact (sparse_support f (mem_filter.mp hy).2).2.2 i
  simpa only [prod_const,card_univ,Fintype.card_fin] using
    prod_le_prod (s := univ) fun i _ => h i

theorem sparse_row (hd : 0 < d) (x : Input d a n) :
    ∑ y, sparse f x y ≤ (2 * price d)^n := by
  let s := univ.filter fun y => sparse f x y ≠ 0
  have e : ∑ y, sparse f x y = ∑ y ∈ s, sparse f x y := by
    simp [s,sum_filter]
    apply sum_congr rfl
    intro y _
    split <;> simp_all
  rw [e,mul_pow]
  refine (sum_le_card_nsmul _ _ _ (fun y _ => sparse_le f hd x y)).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast support_size f x)
    (pow_nonneg (price_pos hd).le _)

theorem form_row {I : Type} [Fintype I] {M : Mat I} {r : ℝ} (hs : ∀ i j, M i j = M j i)
    (hn : ∀ i j, 0 ≤ M i j) (hr : ∀ i, ∑ j, M i j ≤ r) (x : I → ℝ) :
    form M x ≤ r * ∑ i, x i ^ 2 := by
  have left : ∑ i, ∑ j, M i j * x i ^ 2 ≤ r * ∑ i, x i ^ 2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hr i) (sq_nonneg _)
  have right : ∑ i, ∑ j, M i j * x j ^ 2 ≤ r * ∑ i, x i ^ 2 := by
    rw [sum_comm]
    convert left using 2
    rename_i i _
    exact sum_congr rfl fun j _ => by rw [hs i j]
  have h (i j : I) : x i * M i j * x j ≤ (M i j * x i ^ 2 + M i j * x j ^ 2) / 2 := by
    nlinarith [mul_nonneg (hn i j) (sq_nonneg (x i - x j))]
  refine (sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => h i j).trans ?_
  simp only [← sum_div,sum_add_distrib]
  linarith

end TruthMines.Results.FractionalSpectrum
