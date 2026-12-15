module

public import TruthMines.Cobham.GrowthCriterion
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-!
# The spectral-radius formulation

Use rows for starting letters. All letters must be reachable from
the start when using the spectral radius on the whole alphabet.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Cobham.Morphism

open Finset
open scoped Classical

variable {A : Type} [Fintype A] (σ : A → List A)

/-- Incidence matrix with a row for each letter's image. -/
def incidence : Matrix A A ℂ := Matrix.of fun b c => ((σ b).count c : ℂ)

theorem incidence_pow (n : ℕ) (b c : A) :
    (incidence σ ^ n) b c = ((word σ n b).count c : ℂ) := by
  induction n generalizing b c with
  | zero => simp [Matrix.one_apply,List.count_singleton]
  | succ n ih =>
    rw [pow_succ,Matrix.mul_apply,count_add,Nat.cast_sum]
    simp only [ih]
    simp [incidence,word]

variable {σ}

private theorem geometric (μ : ℂ) (v : A → ℂ) (hv : v ≠ 0)
    (he : (incidence σ).mulVec v = μ • v) :
    ∃ b, ∀ n : ℕ, ‖μ‖ ^ n ≤ (len σ b n : ℝ) := by
  have ha : ∃ a, v a ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,_,hmax⟩ := univ.exists_max_image (fun b => ‖v b‖) ⟨a,mem_univ _⟩
  have hb : 0 < ‖v b‖ := (norm_pos_iff.mpr ha).trans_le (hmax _ (mem_univ _))
  have hp (n : ℕ) : (incidence σ ^ n).mulVec v = μ ^ n • v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,← Matrix.mulVec_mulVec,he,Matrix.mulVec_smul,ih,
        smul_smul,pow_succ']
  refine ⟨b,fun n => (mul_le_mul_iff_left₀ hb).mp ?_⟩
  calc
    _ = ‖(incidence σ ^ n).mulVec v b‖ := by rw [hp,Pi.smul_apply,norm_smul,norm_pow]
    _ ≤ ∑ c, ‖(incidence σ ^ n) b c * v c‖ := norm_sum_le _ _
    _ ≤ ∑ c, ((word σ n b).count c : ℝ) * ‖v b‖ := by
      refine Finset.sum_le_sum fun c _ => ?_
      rw [norm_mul,incidence_pow,Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (hmax c (mem_univ _)) (Nat.cast_nonneg _)
    _ = _ := by rw [← sum_mul,← Nat.cast_sum,sum_count]; rfl

theorem exponential_of_spectralRadius {a : A} (ha : ∀ b, Reach σ a b)
    (h : 1 < spectralRadius ℂ (incidence σ)) : Exponential σ a := by
  rw [spectralRadius_eq_of_unital,lt_iSup_iff] at h
  obtain ⟨μ,hμ⟩ := h
  obtain ⟨hm,hgt⟩ := lt_iSup_iff.mp hμ
  have hg : 1 < ‖μ‖ := NNReal.one_lt_coe.mpr (ENNReal.one_lt_coe_iff.mp hgt)
  rw [← Matrix.spectrum_toLin',← Module.End.hasEigenvalue_iff_mem_spectrum] at hm
  obtain ⟨v,hv⟩ := hm.exists_hasEigenvector
  obtain ⟨b,hb⟩ := geometric (σ := σ) μ v hv.2 hv.apply_eq_smul
  obtain ⟨C,hC⟩ := (ha b).compare
  apply exponential_of_stride (m := 1) zero_lt_one hg C
  intro n
  rw [Nat.mul_one]
  exact (hb n).trans (by exact_mod_cast hC n)

end TruthMines.Cobham.Morphism
