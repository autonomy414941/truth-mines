/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.Reduction.ChamberComparison
public import TruthMines.Core.NumberTheory.Automorphic.Global.Reduction.AdelicCompact

/-! # Archimedean matrix estimates for Siegel intersections -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Matrix
open scoped Classical BigOperators Matrix
open TruthMines.Core.LinearAlgebra.GeneralLinear

namespace TruthMines.Core.NumberTheory.Automorphic.Global.Reduction

variable {n : ℕ}

/-- The positive diagonal in an archimedean completion. -/
def archScale (s : Fin n→ℝ) : Gn n ℂ :=
  Gn.diag (fun i=>Units.mk0 (Real.exp (s i):ℂ) (by exact_mod_cast Real.exp_ne_zero (s i)))

@[simp] theorem archScale_val (s : Fin n→ℝ) :
    (archScale s).val=Matrix.diagonal (fun i=>(Real.exp (s i):ℂ)) := rfl

/-- The matrix product comparing two chambers, with the actual ambient
unitary factor between the two positive diagonal factors. -/
def archFactor (U W V : Gn n ℂ) (s t : Fin n→ℝ) : Gn n ℂ :=
  U*archScale t*W*archScale (-s)*V

private theorem archFactor_entry (U W V : Gn n ℂ) (s t : Fin n→ℝ) (i j : Fin n) :
    (archFactor U W V s t).val i j =
      ∑ l : Fin n, ∑ r : Fin n,
        U.val i r*(Real.exp (t r):ℂ)*W.val r l*(Real.exp (-s l):ℂ)*V.val l j := by
  have hmid (r l : Fin n) :
      (Matrix.diagonal (fun x : Fin n=>(Real.exp (t x):ℂ))*W.val*
        Matrix.diagonal (fun x=>(Real.exp (-s x):ℂ))) r l =
      (Real.exp (t r):ℂ)*W.val r l*(Real.exp (-s l):ℂ) := by
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  change (U.val*(Matrix.diagonal (fun x : Fin n=>(Real.exp (t x):ℂ)))*W.val*
    Matrix.diagonal (fun x=>(Real.exp (-s x):ℂ))*V.val) i j=_
  rw [mul_assoc U.val, mul_assoc U.val, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro l _
  rw [Matrix.mul_apply,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  rw [hmid]
  ring

/-- A uniform archimedean bound for all terms whose three compact
matrix entries are nonzero. -/
theorem archFactor_norm_le (U W V : Gn n ℂ) (s t : Fin n→ℝ) (M B : ℝ)
    (hM : 0 ≤ M)
    (hU : ∀ i j,‖U.val i j‖ ≤ M)
    (hW : ∀ i j,‖W.val i j‖ ≤ 1)
    (hV : ∀ i j,‖V.val i j‖ ≤ M)
    (i j : Fin n)
    (h : ∀ r l, U.val i r ≠ 0 → W.val r l ≠ 0 → V.val l j ≠ 0 → t r-s l ≤ B) :
    ‖(archFactor U W V s t).val i j‖ ≤ (n:ℝ)^2*M^2*Real.exp B := by
  rw [archFactor_entry]
  calc
    _ ≤ ∑ l : Fin n,‖∑ r : Fin n,
          U.val i r*(Real.exp (t r):ℂ)*W.val r l*(Real.exp (-s l):ℂ)*V.val l j‖ :=
      norm_sum_le _ _
    _ ≤ ∑ l : Fin n,∑ r : Fin n, M^2*Real.exp B := by
      apply Finset.sum_le_sum
      intro l _
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _=>?_)
      by_cases hu : U.val i r=0
      · simp [hu]; positivity
      by_cases hw : W.val r l=0
      · simp [hw]; positivity
      by_cases hv : V.val l j=0
      · simp [hv]; positivity
      have he := Real.exp_le_exp.mpr (h r l hu hw hv)
      calc
        _ = ‖U.val i r‖*‖W.val r l‖*‖V.val l j‖*Real.exp (t r-s l) := by
          simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,
            abs_of_pos (Real.exp_pos _),sub_eq_add_neg,Real.exp_add]
          ring
        _ ≤ M*1*M*Real.exp B := by
          exact mul_le_mul (mul_le_mul (mul_le_mul (hU i r) (hW r l) (norm_nonneg _) hM)
            (hV l j) (norm_nonneg _) (by positivity)) he (Real.exp_pos _).le (by positivity)
        _ = _ := by ring
    _ = _ := by simp; ring

/-- Before matching the two ordered chambers, a nonzero rational entry
has an upper bound depending on its row and column exponents. -/
theorem archFactor_entry_chamber_bound (U W V : Gn n ℂ) (s t : Fin n→ℝ)
    (M A : ℝ) (hM : 0 ≤ M)
    (hU : ∀ i j,‖U.val i j‖ ≤ M) (hV : ∀ i j,‖V.val i j‖ ≤ M)
    (hW : ∀ i j,‖W.val i j‖ ≤ 1)
    (hu : U.val.IsUpperTriangular) (hv : V.val.IsUpperTriangular)
    (hs : ∀ i j : Fin n,i ≤ j → s j-s i ≤ A)
    (ht : ∀ i j : Fin n,i ≤ j → t j-t i ≤ A)
    (i j : Fin n) :
    ‖(archFactor U W V s t).val i j‖ ≤
      ((n:ℝ)^2*M^2*Real.exp (2*A))*Real.exp (t i-s j) := by
  have h := archFactor_norm_le U W V s t M (t i-s j+2*A) hM hU hW hV i j
    (fun r l hur _ hvl=>by
      have hir : i ≤ r := le_of_not_gt fun h=>hur (hu h)
      have hlj : l ≤ j := le_of_not_gt fun h=>hvl (hv h)
      linarith [ht i r hir,hs l j hlj])
  rw [Real.exp_add] at h
  convert h using 1; ring

private theorem units_inv_blockTriangular {G : Gn n ℂ} {b : Fin n→ℕ}
    (h : G.val.BlockTriangular b) : G⁻¹.val.BlockTriangular b := by
  let := G.invertible
  rw [Matrix.coe_units_inv]
  exact Matrix.blockTriangular_inv_of_blockTriangular h

/-- If the comparing matrix preserves a given coordinate flag, so does
its middle compact factor. For a unitary matrix, the orthogonal
complement is then preserved as well. -/
theorem archFactor_unitary_respectsCut (U W V G : Gn n ℂ) (s t : Fin n→ℝ)
    (hG : G=archFactor U W V s t)
    (hU : U.val.IsUpperTriangular) (hV : V.val.IsUpperTriangular)
    (hW : W.val∈Matrix.unitaryGroup (Fin n) ℂ)
    (a b : Fin n) (hab : a.val+1=b.val)
    (hcut : ∀ i j : Fin n,b ≤ i → j ≤ a → G.val i j=0) :
    ∀ i j : Fin n,i ≤ a → b ≤ j → W.val i j=0 := by
  let f : Fin n→ℕ := fun i=>if i ≤ a then 0 else 1
  have hf {i j : Fin n} (h : f j < f i) : b ≤ i ∧ j ≤ a := by
    dsimp [f] at h
    split_ifs at h with hj hi <;> try omega
  have hGb : G.val.BlockTriangular f := fun _ _ h=>
    hcut _ _ (hf h).1 (hf h).2
  have hUb : U.val.BlockTriangular f := fun i j h=>hU (by change j < i; have hh := hf (i:=i) (j:=j) h; omega)
  have hVb : V.val.BlockTriangular f := fun i j h=>hV (by change j < i; have hh := hf (i:=i) (j:=j) h; omega)
  have hd (x : Fin n→ℝ) : (archScale x).val.BlockTriangular f := by
    rw [archScale_val]
    exact Matrix.blockTriangular_diagonal _
  have hEq : W=(U*archScale t)⁻¹*G*(archScale (-s)*V)⁻¹ := by
    rw [hG,archFactor]
    group
  have hWb : W.val.BlockTriangular f := by
    rw [hEq]
    exact ((units_inv_blockTriangular (hUb.mul (hd t))).mul hGb).mul
      (units_inv_blockTriangular ((hd (-s)).mul hVb))
  have hWi := units_inv_blockTriangular hWb
  have hstar : W⁻¹.val=star W.val := by
    rw [Matrix.mem_unitaryGroup_iff] at hW
    calc
      _ = W⁻¹.val*1 := by simp
      _ = W⁻¹.val*(W.val*star W.val) := by rw [hW]
      _ = _ := by rw [← mul_assoc,show W⁻¹.val*W.val=1 from W.inv_val,one_mul]
  intro i j hi hj
  have hlt : f i < f j := by simp [f,hi,show ¬j ≤ a by omega]
  have hz := hWi hlt
  rw [hstar] at hz
  simpa [Matrix.star_apply] using hz

end TruthMines.Core.NumberTheory.Automorphic.Global.Reduction
