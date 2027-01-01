module

public import TruthMines.Core.NumberTheory.ContinuedFractions.Expansion
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Integral binary quadratic forms on the convergent bases

Conjugating a form vanishing on (1,α) into every convergent
basis gives only finitely many forms. The entries are bounded
since each is a sum of products of an entry and an error.
-/

public section
noncomputable section

namespace TruthMines.Core.NumberTheory.ContinuedFractions

open Matrix Set

variable {b : ℕ} {d : ℕ → ℤ} {x : ℕ → ℝ} {a s t : ℤ}

private def form (a s t : ℤ) := (!![a, s; s, t] : Mat ℤ)

private def changeBasis (d : ℕ → ℤ) (a s t : ℤ) (k : ℕ) :=
  (word d 0 k)ᵀ * form a s t * word d 0 k

private theorem symmetric (k : ℕ) :
    changeBasis d a s t k 0 1 = changeBasis d a s t k 1 0 := by
  simp [changeBasis, form, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private theorem nonzero (h : ¬(a = 0 ∧ s = 0 ∧ t = 0)) (k : ℕ) :
    changeBasis d a s t k ≠ 0 := by
  have hw : IsUnit (word d 0 k).det := by rw [word_det]; exact isUnit_one.neg.pow _
  have hu := (isUnit_iff_isUnit_det (word d 0 k)).mpr hw
  have hv := (isUnit_iff_isUnit_det (word d 0 k)ᵀ).mpr (by rwa [det_transpose])
  intro he
  have hz : form a s t = 0 := hv.mul_left_cancel (hu.mul_right_cancel (by
    rw [mul_zero, zero_mul]; exact he))
  exact h ⟨congrFun (congrFun hz 0) 0, congrFun (congrFun hz 0) 1, congrFun (congrFun hz 1) 1⟩

private theorem roots_finite (B : Mat ℤ) (hs : B 0 1 = B 1 0) (hn : B ≠ 0) :
    {y : ℝ | (B 0 0 : ℝ) + 2*B 0 1*y + B 1 1*y^2 = 0}.Finite := by
  by_cases hh : ∃ z : ℝ, (B 0 0 : ℝ) + 2*B 0 1*z + B 1 1*z^2 = 0
  · obtain ⟨z,hz⟩ := hh
    apply (Set.finite_singleton (-(2*(B 0 1 : ℝ))/(B 1 1 : ℝ) - z) |>.insert z).subset
    intro y hy
    change (B 0 0 : ℝ) + 2*B 0 1*y + B 1 1*y^2 = 0 at hy
    have he : (y-z)*(2*B 0 1 + (B 1 1 : ℝ)*(y+z)) = 0 := by linear_combination hy - hz
    rcases mul_eq_zero.mp he with h | h
    · exact .inl (sub_eq_zero.mp h)
    · apply Or.inr
      change y = _
      by_cases ht : B 1 1 = 0
      · have hb : B 0 1 = 0 := by simpa [ht] using h
        have ha : B 0 0 = 0 := by simpa [ht,hb] using hz
        exfalso
        apply hn
        ext i j
        fin_cases i <;> fin_cases j <;> simp [ha,hb,ht,← hs]
      · rw [eq_sub_iff_add_eq, eq_div_iff (by exact_mod_cast ht)]
        linear_combination h
  · simp only [not_exists] at hh
    simp [hh]

namespace Expansion

variable (hx : Expansion d x) (hd : Alphabet d b)
    (he : (a : ℝ) + 2*s*x 0 + t*(x 0)^2 = 0)
include hx he

private theorem root (k : ℕ) :
    (changeBasis d a s t k 0 0 : ℝ) + 2 * changeBasis d a s t k 0 1 * x k +
      changeBasis d a s t k 1 1 * (x k)^2 = 0 := by
  have h := hx.transfer 0 k
  rw [zero_add] at h
  simp [changeBasis, form, Matrix.mul_apply, Fin.sum_univ_two]
  let q := (word d 0 k 0 0 : ℝ) + word d 0 k 0 1 * x k
  let p := (word d 0 k 1 0 : ℝ) + word d 0 k 1 1 * x k
  linear_combination q^2 * he - (2*(s : ℝ)*q + t*(p + x 0*q))*h

include hd

private theorem size (k : ℕ) (i j : Fin 2) :
    |(changeBasis d a s t k i j : ℝ)| ≤ |(s : ℝ) + t*x 0| + |(s : ℝ)| + |(t : ℝ)| := by
  let w (i j : Fin 2) := (word d 0 k i j : ℝ)
  let e (i : Fin 2) := x 0 * w 0 i - w 1 i
  have hm (r l m : Fin 2) (u : ℝ) : |u * (w r l * e m)| ≤ |u| := by
    have hq : 0 < (word d 0 k 0 0 : ℝ) := by exact_mod_cast hd.pos 0 k
    have hw : |w r l| ≤ (word d 0 k 0 0 : ℝ) := by
      change |(word d 0 k r l : ℝ)| ≤ _
      rw [abs_of_nonneg (by exact_mod_cast hd.nonneg 0 k r l)]
      exact_mod_cast hd.entry_le 0 k r l
    have herr : |e m| ≤ (word d 0 k 0 0 : ℝ)⁻¹ := by
      have hqr : (q d 0 k : ℝ) = (word d 0 k 0 0 : ℝ) := by simp [q, product]
      have hm : m = 0 ∨ m = 1 := by omega
      rcases hm with rfl | rfl
      · simpa only [e, w, hqr] using (hx.errors hd 0 k).1
      · simpa only [e, w, hqr] using (hx.errors hd 0 k).2
    rw [abs_mul, abs_mul]
    refine (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)).trans_eq (mul_one _)
    exact (mul_le_mul hw herr (abs_nonneg _) hq.le).trans_eq (mul_inv_cancel₀ hq.ne')
  have hh : (changeBasis d a s t k i j : ℝ) = -(((s : ℝ) + t*x 0) * (w 0 j * e i) +
      s * (w 0 i * e j) + t * (w 1 i * e j)) := by
    simp [changeBasis, form, Matrix.mul_apply, Fin.sum_univ_two, w, e]
    linear_combination (word d 0 k 0 i : ℝ) * word d 0 k 0 j * he
  rw [hh, abs_neg]
  exact (abs_add_le ..).trans (add_le_add
    ((abs_add_le ..).trans (add_le_add (hm ..) (hm ..))) (hm ..))

theorem finite_of_quadratic (hne : ¬(a = 0 ∧ s = 0 ∧ t = 0)) :
    (Set.range x).Finite := by
  obtain ⟨N,hN⟩ := exists_nat_gt (|(s : ℝ) + t*x 0| + |(s : ℝ)| + |(t : ℝ)|)
  have hf : (Set.range (changeBasis d a s t)).Finite := by
    apply (Set.Finite.pi' (fun _ : Fin 2 => Set.Finite.pi' (fun _ : Fin 2 =>
      Set.finite_Icc (-(N : ℤ)) (N : ℤ)))).subset
    rintro _ ⟨k,rfl⟩ i j
    apply abs_le.mp
    exact_mod_cast ((size hx) hd he k i j).trans hN.le
  apply (hf.biUnion (t := fun B => {y : ℝ | (B 0 0 : ℝ) + 2*B 0 1*y + B 1 1*y^2 = 0})
    (by rintro _ ⟨k,rfl⟩; exact roots_finite _ (symmetric k) (nonzero hne k))).subset
  rintro _ ⟨k,rfl⟩
  exact mem_biUnion (mem_range_self k) ((root hx) he k)

end Expansion
end TruthMines.Core.NumberTheory.ContinuedFractions
