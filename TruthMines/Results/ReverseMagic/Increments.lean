module

public import TruthMines.Core.InformationTheory.Quantum.DensityAndPartialTrace
import Mathlib.Tactic.Linarith

/-!
# Orthogonal increments in the local twirl argument

An estimate in Hilbert-Schmidt geometry that loses no factor for the length
of the chain. The increments of the orthogonal projections are orthogonal.
The remainder from concavity of the positive square root has one sign.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ReverseMagic

open Matrix TruthMines.Core TruthMines.Core.InformationTheory.Quantum
open scoped ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem plus_sq (A B : Matrix ι ι ℂ) :
    hsNormSq (A + B) = hsNormSq A + hsNormSq B +
      (hsInner A B).re + (hsInner B A).re := by
  have eq := congrArg Complex.re (hsInner_self_eq_hsNormSq (A + B))
  rw [hsInner_add_left, hsInner_add_right, hsInner_add_right,
    hsInner_self_eq_hsNormSq, hsInner_self_eq_hsNormSq] at eq
  simp only [Complex.add_re, Complex.ofReal_re] at eq
  linarith

private theorem sub_sq (A B : Matrix ι ι ℂ) :
    hsNormSq (A - B) = hsNormSq A + hsNormSq B -
      (hsInner A B).re - (hsInner B A).re := by
  have h := plus_sq (A - B) B
  have h₁ := hsInner_add_left (A - B) B B
  have h₂ := hsInner_add_right B (A - B) B
  rw [sub_add_cancel] at h h₁ h₂
  rw [hsInner_self_eq_hsNormSq] at h₁ h₂
  have e₁ := congrArg Complex.re h₁
  have e₂ := congrArg Complex.re h₂
  simp only [Complex.add_re, Complex.ofReal_re] at e₁ e₂
  linarith

/-- X is the initial square root, F the final one, Y the array of orthogonal
increments, and Z the sum of the positive remainders. -/
theorem orthogonal_increment_bound {α : Type} [Fintype α]
    (X F Z : Matrix ι ι ℂ) (Y : α → Matrix ι ι ℂ)
    (hX : X.PosSemidef) (hZ : Z.PosSemidef)
    (hunit : hsNormSq X = hsNormSq F)
    (hchain : X + Z = F + ∑ i, Y i)
    (hfinal : ∀ i, hsInner F (Y i) = 0)
    (horth : ∀ i j, i ≠ j → hsInner (Y i) (Y j) = 0) :
    hsNormSq (X - F) ≤ 4 * ∑ i, hsNormSq (Y i) := by
  classical
  let T := ∑ i, Y i
  have hFT : hsInner F T = 0 := by
    unfold T
    rw [hsInner_sum_right]
    simp [hfinal]
  have hTF : hsInner T F = 0 := by rw [← hsInner_conj_symm, hFT, star_zero]
  have hT : hsNormSq T = ∑ i, hsNormSq (Y i) := by
    apply Complex.ofReal_injective
    rw [← hsInner_self_eq_hsNormSq]
    unfold T
    rw [hsInner_sum_left, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsInner_sum_right, Finset.sum_eq_single i, hsInner_self_eq_hsNormSq]
    · exact fun j _ hji => horth i j (Ne.symm hji)
    · simp
  have hZle : hsNormSq Z ≤ hsNormSq T := by
    change X + Z = F + T at hchain
    have h := congrArg hsNormSq hchain
    rw [plus_sq, plus_sq, hFT, hTF, Complex.zero_re] at h
    linarith [(hsInner_posSemidef_nonneg hX hZ).1, (hsInner_posSemidef_nonneg hZ hX).1]
  have hdiff : X - F = T - Z := by
    rw [sub_eq_sub_iff_add_eq_add]
    exact hchain.trans (add_comm F T)
  have hsum := hsNormSq_nonneg (T + Z)
  rw [plus_sq] at hsum
  rw [hdiff, sub_sq, ← hT]
  linarith

end TruthMines.Results.ReverseMagic
