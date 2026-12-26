module

public import Mathlib.Analysis.Matrix.Order
public import TruthMines.Results.FractionalSpectrum.Graphs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Quadratic form bounds that tensorize, including two-sided bounds
for matrices which need not be positive semidefinite. -/

@[expose] public noncomputable section

open scoped Classical Matrix
open Finset Matrix
namespace TruthMines.Results.FractionalSpectrum

abbrev Mat (I : Type) := Matrix I I ℝ

variable {I J : Type} {A B C D : Mat I}

def flat (I : Type) (c : ℝ) : Mat I := of fun _ _ => c
def tensor (A : Mat I) (n : ℕ) : Mat (Word I n) :=
  of fun x y => ∏ i, A (x i) (y i)

def Sandwich (A B : Mat I) := (B-A).PosSemidef ∧ (B+A).PosSemidef

theorem flat_psd {c : ℝ} (hc : 0 ≤ c) : (flat I c).PosSemidef := by
  let f : I → Unit := fun _ => ()
  convert (PosSemidef.one (n := Unit) (R := ℝ)).submatrix f |>.smul hc using 1
  ext i j
  simp [flat, f]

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
    · convert (PosSemidef.zero (n := Word I 0) (R := ℝ)) using 1
      ext
      simp [tensor]
    · convert (flat_psd (I := Word I 0) (by norm_num : (0 : ℝ) ≤ 2)) using 1
      ext
      simp [tensor, flat]
      norm_num
  | succ n ih =>
    convert (h.pull fun x : Word I (n+1) => x 0).times
      (ih.pull fun x i => x i.succ) using 1 <;> ext x y <;>
      simp only [tensor, of_apply, Fin.prod_univ_succ, hadamard_apply, submatrix_apply]

theorem tensor_psd (h : A.PosSemidef) (n : ℕ) : (tensor A n).PosSemidef := by
  induction n with
  | zero =>
    convert (flat_psd (I := Word I 0) (show (0 : ℝ) ≤ 1 by norm_num)) using 1
    ext; simp [tensor,flat]
  | succ n ih =>
    convert (h.submatrix fun x : Word I (n+1) => x 0).hadamard
      (ih.submatrix fun (x : Word I (n+1)) i => x i.succ) using 1
    ext x y
    simp only [tensor, of_apply, Fin.prod_univ_succ, hadamard_apply, submatrix_apply]

theorem tensor_le (ha : A.PosSemidef) (h : (B-A).PosSemidef) (n : ℕ) :
    (tensor B n - tensor A n).PosSemidef := by
  have hb : B.PosSemidef := by simpa using h.add ha
  exact (Sandwich.power ⟨h,hb.add ha⟩ n).1

theorem tensor_smul (A : Mat I) (n : ℕ) (c : ℝ) :
    tensor (c • A) n = c^n • tensor A n := by
  ext
  simp [tensor, prod_mul_distrib]

theorem tensor_flat (I : Type) (n : ℕ) (c : ℝ) :
    tensor (flat I c) n = flat _ (c^n) := by
  ext
  simp [tensor, flat]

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

end TruthMines.Results.FractionalSpectrum
