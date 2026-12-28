/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
public import Mathlib.Analysis.Complex.Basic

/-! # A uniform lower bound for the first power traces

Newton's identities and a determinant of modulus one force at least
one of the first degree many power traces to have modulus at least
one. No bound on the largest eigenvalue is required.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open scoped Classical
open Finset MvPolynomial
namespace TruthMines.Core.NumberTheory.Automorphic.RankinSelberg

theorem exists_norm_power_sum_ge_one_of_det_unit
    {ι : Type*} [Fintype ι] [Nonempty ι] (a : ι→ℂ)
    (hd : ‖∏ i,a i‖=1) :
    ∃ k : ℕ,0<k ∧ k≤Fintype.card ι ∧ 1≤‖∑ i,a i^k‖ := by
  by_contra! h
  let N := Fintype.card ι
  have hN : 0<N := Fintype.card_pos
  let e (k : ℕ) := MvPolynomial.eval a (MvPolynomial.esymm ι ℂ k)
  let p (k : ℕ) := ∑ i,a i^k
  have he₀ : e 0=1 := by simp [e,MvPolynomial.esymm_zero]
  have heN : e N=∏ i,a i := by
    simp [e,N,MvPolynomial.esymm,←Finset.card_univ,Finset.powersetCard_self]
  have hrec (k : ℕ) :
      (k:ℂ)*e k = (-1)^(k+1) *
        ∑ u ∈ (Finset.antidiagonal k).filter (fun u=>u.1<k),
          (-1)^u.1 * e u.1 * p u.2 := by
    have h' := congrArg (MvPolynomial.eval a) (MvPolynomial.mul_esymm_eq_sum ι ℂ k)
    simpa [e,p,MvPolynomial.psum] using h'
  have he : ∀ k≤N, ‖e k‖≤1 ∧ (0<k→‖e k‖<1) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      by_cases hk0 : k=0
      · subst k; simp [he₀]
      have hkp : 0<k := Nat.pos_of_ne_zero hk0
      let B := (Finset.antidiagonal k).filter (fun u=>u.1<k)
      have hB : B.Nonempty := ⟨(0,k),by simp [B,hkp]⟩
      have hcard : B.card=k := by
        have heq : B=(Finset.antidiagonal k).erase (k,0) := by
          ext u
          constructor
          · intro hu
            obtain ⟨hu,hu'⟩ := Finset.mem_filter.mp hu
            refine Finset.mem_erase.mpr ⟨?_,hu⟩
            intro h
            rw [h] at hu'
            exact (lt_irrefl _ hu')
          · intro hu
            obtain ⟨hne,hu⟩ := Finset.mem_erase.mp hu
            refine Finset.mem_filter.mpr ⟨hu,?_⟩
            have hs := Finset.mem_antidiagonal.mp hu
            by_contra hn
            have h₁ : u.1=k := by omega
            have h₂ : u.2=0 := by omega
            exact hne (Prod.ext h₁ h₂)
        rw [heq,Finset.card_erase_of_mem (by simp),Finset.Nat.card_antidiagonal]
        omega
      have hlt (u : ℕ×ℕ) (hu : u∈B) :
          ‖(-1:ℂ)^u.1*e u.1*p u.2‖<1 := by
        have hu' := Finset.mem_filter.mp hu
        have hadd := Finset.mem_antidiagonal.mp hu'.1
        have h₂ : 0<u.2 := by omega
        have h₂N : u.2≤N := by omega
        have h₁ : ‖e u.1‖≤1 := (ih u.1 hu'.2 (hu'.2.le.trans hk)).1
        have h₂' : ‖p u.2‖<1 := h u.2 h₂ h₂N
        simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
        calc ‖e u.1‖*‖p u.2‖≤‖p u.2‖ := by nlinarith [norm_nonneg (p u.2)]
             _<1 := h₂'
      have hsum : ‖∑ u∈B,(-1:ℂ)^u.1*e u.1*p u.2‖<(k:ℝ) := by
        refine (norm_sum_le _ _).trans_lt ?_
        calc _ < ∑ _u∈B,(1:ℝ) := Finset.sum_lt_sum_of_nonempty hB hlt
             _ = _ := by simp [hcard]
      have hrec' := congrArg norm (hrec k)
      simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,Complex.norm_natCast] at hrec'
      change (k:ℝ)*‖e k‖=‖∑ u∈B,(-1:ℂ)^u.1*e u.1*p u.2‖ at hrec'
      have hnow : ‖e k‖<1 := by
        have h := hrec'.trans_lt hsum
        exact (mul_lt_mul_iff_of_pos_left (by exact_mod_cast hkp : (0:ℝ)<k)).mp (by simpa only [mul_one] using h)
      exact ⟨hnow.le,fun _=>hnow⟩
  have hlt := (he N le_rfl).2 hN
  rw [heN,hd] at hlt
  exact (lt_irrefl _ hlt)

end TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
end
