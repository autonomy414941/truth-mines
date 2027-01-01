module

public import Mathlib.Analysis.Matrix.Order
public import TruthMines.Core.LinearAlgebra.Matrix.TensorPower
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Quadratic form bounds that tensorize, including two-sided bounds
for matrices which need not be positive semidefinite. -/

@[expose] public noncomputable section

open scoped Classical Matrix
open Finset Matrix
namespace TruthMines.Core.LinearAlgebra.PSDProducts

abbrev Mat (I : Type) := Matrix I I ℝ

variable {I J : Type} {A B C D : Mat I}

/-- Constant-entry matrix, in Mathlib row-replication coordinates. -/
abbrev flat (I : Type) (c : ℝ) : Mat I := Matrix.replicateRow I (fun _ : I => c)
/-- Natural-number slot count for the shared tensor power. -/
abbrev tensor (A : Mat I) (n : ℕ) : Mat (Fin n → I) :=
  TruthMines.Core.LinearAlgebra.TensorPower.tmat (Fin n) A

/-- Native identity matrix. -/
abbrev IdK (I : Type) : Mat I := 1

theorem IdK_psd (I : Type) : (IdK I).PosSemidef :=
  Matrix.PosSemidef.one (n := I) (R := ℝ)

theorem flat_apply (I : Type) (c : ℝ) (i j : I) : flat I c i j = c := rfl

theorem tensor_apply (A : Mat I) (n : ℕ) (x y : Fin n → I) :
    tensor A n x y = ∏ i, A (x i) (y i) := rfl

def Sandwich (A B : Mat I) := (B-A).PosSemidef ∧ (B+A).PosSemidef

theorem flat_psd {c : ℝ} (hc : 0 ≤ c) : (flat I c).PosSemidef := by
  let f : I → Unit := fun _ => ()
  convert (PosSemidef.one (n := Unit) (R := ℝ)).submatrix f |>.smul hc using 1
  ext i j
  simp [f]

theorem Sandwich.pull (h : Sandwich A B) (f : J → I) :
    Sandwich (A.submatrix f f) (B.submatrix f f) := ⟨h.1.submatrix f, h.2.submatrix f⟩

theorem Sandwich.times (h : Sandwich A B) (k : Sandwich C D) :
    Sandwich (A ⊙ C) (B ⊙ D) := by
  constructor
  · convert ((h.1.hadamard k.2).add (h.2.hadamard k.1)).smul
      (by norm_num : (0 : ℝ) ≤ 1/2) using 1
    ext
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hadamard_apply]
    ring
  · convert ((h.1.hadamard k.1).add (h.2.hadamard k.2)).smul
      (by norm_num : (0 : ℝ) ≤ 1/2) using 1
    ext
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hadamard_apply]
    ring

theorem Sandwich.power (h : Sandwich A B) (n : ℕ) :
    Sandwich (tensor A n) (tensor B n) := by
  induction n with
  | zero =>
    constructor
    · convert (PosSemidef.zero (n := (Fin 0 → I)) (R := ℝ)) using 1
      ext
      simp [tensor_apply]
    · convert (flat_psd (I := (Fin 0 → I)) (by norm_num : (0 : ℝ) ≤ 2)) using 1
      ext
      simp [tensor_apply]
      norm_num
  | succ n ih =>
    convert (h.pull fun x : (Fin (n+1) → I) => x 0).times
      (ih.pull fun x i => x i.succ) using 1 <;> ext x y <;>
      simp only [tensor_apply, Fin.prod_univ_succ, hadamard_apply, submatrix_apply]

theorem tensor_psd (h : A.PosSemidef) (n : ℕ) : (tensor A n).PosSemidef := by
  induction n with
  | zero =>
    convert (flat_psd (I := (Fin 0 → I)) (show (0 : ℝ) ≤ 1 by norm_num)) using 1
    ext; simp [tensor_apply]
  | succ n ih =>
    convert (h.submatrix fun x : (Fin (n+1) → I) => x 0).hadamard
      (ih.submatrix fun (x : (Fin (n+1) → I)) i => x i.succ) using 1
    ext x y
    simp only [tensor_apply, Fin.prod_univ_succ, hadamard_apply, submatrix_apply]

theorem tensor_le (ha : A.PosSemidef) (h : (B-A).PosSemidef) (n : ℕ) :
    (tensor B n - tensor A n).PosSemidef := by
  have hb : B.PosSemidef := by simpa using h.add ha
  exact (Sandwich.power ⟨h,hb.add ha⟩ n).1

theorem tensor_smul (A : Mat I) (n : ℕ) (c : ℝ) :
    tensor (c • A) n = c^n • tensor A n := by
  simpa [tensor] using TruthMines.Core.LinearAlgebra.TensorPower.tmat_smul (Fin n) c A

theorem tensor_flat (I : Type) (n : ℕ) (c : ℝ) :
    tensor (flat I c) n = flat _ (c^n) := by
  ext
  simp [tensor_apply]

variable [Fintype I]

def form (A : Mat I) (x : I → ℝ) := ∑ i, ∑ j, x i * A i j * x j

theorem psd (hs : ∀ i j, A i j = A j i) (hf : ∀ x, 0 ≤ form A x) : A.PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨IsHermitian.ext fun i j => by
    simpa using hs j i, ?_⟩
  intro x
  simpa only [form, dotProduct, mulVec, star_trivial, mul_sum, mul_assoc] using hf x

theorem form_nonneg (h : A.PosSemidef) (x : I → ℝ) : 0 ≤ form A x := by
  simpa only [form, dotProduct, mulVec, star_trivial, mul_sum, mul_assoc] using
    (posSemidef_iff_dotProduct_mulVec.mp h).2 x

theorem form_sub (A B : Mat I) (x : I → ℝ) :
    form (A-B) x = form A x - form B x := by
  simp [form, mul_sub, sub_mul, sum_sub_distrib]

theorem form_le (h : (B-A).PosSemidef) (x : I → ℝ) : form A x ≤ form B x :=
  sub_nonneg.mp (by rw [← form_sub]; exact form_nonneg h _)

def total (A : Mat I) : ℝ := ∑ i, ∑ j, A i j

theorem total_le (h : (B-A).PosSemidef) : total A ≤ total B := by
  simpa [form,total] using form_le h (fun _ => 1)

theorem weighted_le (h : (B-A).PosSemidef) (hc : C.PosSemidef) :
    total (C ⊙ A) ≤ total (C ⊙ B) := by
  apply total_le
  convert hc.hadamard h using 1
  ext
  simp [mul_sub]

theorem form_IdK (x : I → ℝ) : form (IdK I) x = ∑ i, x i ^ 2 := by
  simp [form, IdK, Matrix.one_apply, mul_ite, ite_mul, sq]

theorem form_flat (c : ℝ) (x : I → ℝ) : form (flat I c) x = c * (∑ i, x i) ^ 2 := by
  simp only [form, flat_apply, sq, sum_mul, mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem form_smul (A : Mat I) (x : I → ℝ) (c : ℝ) :
    form (c • A) x = c * form A x := by
  simp only [form, Matrix.smul_apply, smul_eq_mul, mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

omit [Fintype I] in
theorem IdK_symm (i j : I) : IdK I i j = IdK I j i := by
  simp [IdK, Matrix.one_apply, eq_comm]

theorem variance (I : Type) [Fintype I] [Nonempty I] :
    (IdK I - flat I (1 / Fintype.card I)).PosSemidef := by
  apply psd
  · intro i j
    simp [IdK, Matrix.one_apply, eq_comm]
  intro x
  rw [form_sub, form_IdK, form_flat, sub_nonneg, div_mul_eq_mul_div, one_mul]
  have h : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  apply (div_le_iff₀ h).mpr
  simpa using sum_mul_sq_le_sq_mul_sq univ x (fun _ => 1)

/-- The upper bound on the quadratic form, allowing signs on entries. -/
theorem regular_upper {A B : Mat I} {r : ℝ}
    (hs : ∀ i j, A i j = A j i) (hs' : ∀ i j, B i j = B j i)
    (hr : ∀ i, ∑ j, B i j = r)
    (le : ∀ i j a b, a * A i j * b ≤ B i j * (a^2 + b^2) / 2) :
    (r • IdK I - A).PosSemidef := by
  apply psd
  · intro i j
    simp only [Matrix.sub_apply,Matrix.smul_apply,hs i j,IdK_symm i j]
  intro x
  rw [form_sub,form_smul,form_IdK,sub_nonneg]
  have left : ∑ i, ∑ j, B i j * x i ^ 2 = r * ∑ i, x i ^ 2 := by
    simp_rw [← sum_mul, hr]
    rw [mul_sum]
  have right : ∑ i, ∑ j, B i j * x j ^ 2 = r * ∑ i, x i ^ 2 := by
    rw [sum_comm]
    convert left using 2
    rename_i i _
    exact sum_congr rfl fun j _ => by rw [hs' i j]
  refine le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ => le i j (x i) (x j)) ?_
  simp only [mul_add, ← sum_div, sum_add_distrib, left, right]
  linarith

theorem regular {A : Mat I} {r : ℝ}
    (hs : ∀ i j, A i j = A j i) (hp : ∀ i j, 0 ≤ A i j)
    (hr : ∀ i, ∑ j, A i j = r) : Sandwich A (r • IdK I) := by
  constructor
  · apply regular_upper hs hs hr
    intro i j a b
    nlinarith [mul_nonneg (hp i j) (sq_nonneg (a-b))]
  · rw [← sub_neg_eq_add]
    apply regular_upper (by intro i j; simp only [Matrix.neg_apply, hs i j]) hs hr
    intro i j a b
    rw [Matrix.neg_apply]
    nlinarith [mul_nonneg (hp i j) (sq_nonneg (a+b))]

theorem tensor_IdK (I : Type) (n : ℕ) : tensor (IdK I) n = IdK _ := by
  let : DecidableEq I := fun a b => Classical.propDecidable (a = b)
  convert (TruthMines.Core.LinearAlgebra.TensorPower.tmat_one (d := Fin n) (ι := I) (R := ℝ)) using 1
  ext x y
  simp [IdK, Matrix.one_apply]

end TruthMines.Core.LinearAlgebra.PSDProducts
