module

public import TruthMines.Results.UniformSquarefree.Residue
public import Mathlib.Algebra.BigOperators.Field

/-! # A pointwise error estimate with no dependence on bad reduction -/

@[expose] public section

open Finset Polynomial TruthMines.Core.NumberTheory.PowerFree
open scoped Classical
noncomputable section
namespace UniformSquarefree

lemma Classes.raw {f : ℤ[X]} {q B : ℕ} (h : Classes f q B) (hq : 0 < q) (N : ℕ) :
    |rawCount f q N - N * (rho f q / q)| ≤ B := by
  obtain ⟨ι,_,r,d,hi,hd,he⟩ := h
  have H (Y : ℕ) : rawCount f q Y = ∑ i, oneCount (r i) (d i) Y := by
    simp only [rawCount,he,oneCount]
    rw [sum_comm]
  have hq' := (Nat.cast_pos (α := ℝ)).mpr hq
  have ha (i : ι) : (N : ℝ) * (oneCount (r i) (d i) q / q) = N / (d i : ℝ) := by
    rw [oneCount_exact (r i) hq (hd i),div_right_comm,div_self hq'.ne',← mul_div_assoc,mul_one]
  rw [H,rho,H,sum_div,mul_sum,← sum_sub_distrib]
  calc
    _ ≤ _ := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : ι, (1 : ℝ) := sum_le_sum (fun i _ => by
      rw [ha]; exact oneCount_error _ (Nat.pos_of_dvd_of_pos (hd i) hq) _)
    _ ≤ _ := by simpa using Nat.cast_le (α := ℝ) |>.mpr hi

theorem local_error {f : ℤ[X]} (hf : f ≠ 0) (k N : ℕ) {m : ℕ} (hm : 0 < m) :
    discrepancy f k N m ≤ (f.natDegree + (1 : ℝ))^#m.primeFactors + f.natDegree := by
  have he := (classes f hm k).raw (pow_pos hm _) N
  push_cast at he
  obtain ⟨ha,hb⟩ := raw_compare hf k N m
  obtain ⟨hc,hd⟩ := abs_sub_le_iff.mp he
  unfold discrepancy frequency
  exact abs_sub_le_iff.mpr ⟨by linarith [(Nat.cast_nonneg (α := ℝ) f.natDegree)], by linarith⟩

end UniformSquarefree
