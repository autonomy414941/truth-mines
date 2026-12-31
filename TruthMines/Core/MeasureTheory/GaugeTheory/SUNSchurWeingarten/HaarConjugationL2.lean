/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.HaarConjugationBound
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.TraceContractionAlgebra

/-! # The centered Haar conjugation square-mean estimate

The conjugate product is another actual alternating trace contraction
of twice the degree. A single exact Gram estimate bounds its second
moment after normalization by N².
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped BigOperators Matrix Topology Matrix.Norms.Frobenius
open Matrix Finset Equiv MeasureTheory Filter
namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten

open TruthMines.Core.LinearAlgebra
open TraceContraction

variable {N k : ℕ}

theorem star_mixedPermTrace (A B : Fin k→Matrix (Fin N) (Fin N) ℂ)
    (U : Matrix (Fin N) (Fin N) ℂ) (γ : Equiv.Perm (Fin k)) :
    star (mixedPermTrace A B U γ)=
      mixedPermTrace (fun t => (A t)ᴴ) (fun t => (B (γ.symm t))ᴴ) U γ⁻¹ := by
  unfold mixedPermTrace
  rw [star_permTrace]
  have he : (fun t => (A (γ.symm t)*U*B (γ.symm t)*Uᴴ)ᴴ)=
      fun t => (U*(B (γ.symm t))ᴴ*Uᴴ)*(A (γ.symm t))ᴴ := by
    funext t
    simp [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [he,permTrace_swapProduct]
  congr 1
  funext t
  change (A (γ.symm (γ t)))ᴴ*(U*(B (γ.symm t))ᴴ*Uᴴ)=_
  simp [Matrix.mul_assoc]

/-- The doubled label set for the trace times its conjugate. -/
def doubleA (A : Fin k→Matrix (Fin N) (Fin N) ℂ) : Fin (k+k)→Matrix (Fin N) (Fin N) ℂ :=
  Sum.elim A (fun t => (A t)ᴴ) ∘ finSumFinEquiv.symm

def doubleB (B : Fin k→Matrix (Fin N) (Fin N) ℂ) (γ : Equiv.Perm (Fin k)) :
    Fin (k+k)→Matrix (Fin N) (Fin N) ℂ :=
  Sum.elim B (fun t => (B (γ.symm t))ᴴ) ∘ finSumFinEquiv.symm

def doubleGamma (γ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k+k)) :=
  finSumFinEquiv.permCongr (Equiv.sumCongr γ γ⁻¹)

theorem mixedPermTrace_norm_sq (A B : Fin k→Matrix (Fin N) (Fin N) ℂ)
    (U : Matrix (Fin N) (Fin N) ℂ) (γ : Equiv.Perm (Fin k)) :
    ((‖mixedPermTrace A B U γ‖^2:ℝ):ℂ)=
      mixedPermTrace (doubleA A) (doubleB B γ) U (doubleGamma γ) := by
  rw [← complex_star_mul_eq_norm_sq,mul_comm,star_mixedPermTrace]
  unfold mixedPermTrace
  rw [← permTrace_sum,permTrace_relabel _ _ finSumFinEquiv]
  unfold doubleGamma
  congr 1
  funext t
  unfold doubleA doubleB
  cases h : finSumFinEquiv.symm t <;> simp [Function.comp_def,h]

theorem doubleA_centered (A : Fin k→Matrix (Fin N) (Fin N) ℂ)
    (hA : ∀ t, (A t).trace=0) (t : Fin (k+k)) : (doubleA A t).trace=0 := by
  unfold doubleA
  cases h : finSumFinEquiv.symm t <;> simp [Function.comp_def,h,hA,Matrix.trace_conjTranspose]

theorem doubleB_centered (B : Fin k→Matrix (Fin N) (Fin N) ℂ) (γ : Equiv.Perm (Fin k))
    (hB : ∀ t, (B t).trace=0) (t : Fin (k+k)) : (doubleB B γ t).trace=0 := by
  unfold doubleB
  cases h : finSumFinEquiv.symm t <;> simp [Function.comp_def,h,hB,Matrix.trace_conjTranspose]

theorem doubleA_norm_prod (A : Fin k→Matrix (Fin N) (Fin N) ℂ) :
    (∏ t,‖doubleA A t‖)=(∏ t,‖A t‖)^2 := by
  unfold doubleA
  have he :
      (∏ t : Fin (k+k),‖(Sum.elim A (fun t => (A t)ᴴ) ∘ finSumFinEquiv.symm) t‖)=
      ∏ t : Fin k⊕Fin k, ‖Sum.elim A (fun t => (A t)ᴴ) t‖ :=
    Fintype.prod_equiv finSumFinEquiv.symm _ _ (fun _ => rfl)
  rw [he,Fintype.prod_sum_type]
  simp_rw [Sum.elim_inl,Sum.elim_inr,Matrix.frobenius_norm_conjTranspose]
  ring

theorem doubleB_norm_prod (B : Fin k→Matrix (Fin N) (Fin N) ℂ) (γ : Equiv.Perm (Fin k)) :
    (∏ t,‖doubleB B γ t‖)=(∏ t,‖B t‖)^2 := by
  unfold doubleB
  have he :
      (∏ t : Fin (k+k),‖(Sum.elim B (fun t => (B (γ.symm t))ᴴ) ∘ finSumFinEquiv.symm) t‖)=
      ∏ t : Fin k⊕Fin k, ‖Sum.elim B (fun t => (B (γ.symm t))ᴴ) t‖ :=
    Fintype.prod_equiv finSumFinEquiv.symm _ _ (fun _ => rfl)
  rw [he,Fintype.prod_sum_type]
  simp_rw [Sum.elim_inl,Sum.elim_inr,Matrix.frobenius_norm_conjTranspose]
  rw [γ.symm.prod_comp (fun t => ‖B t‖)]
  ring

theorem eventually_mixedPermTrace_sq_le (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ (A B : Fin k→Matrix (Fin N) (Fin N) ℂ)
      (γ : Equiv.Perm (Fin k)), (∀ t, (A t).trace=0) → (∀ t, (B t).trace=0) →
      (N:ℝ)^(k+k)*(∫ U : UN N, ‖mixedPermTrace A B U.val γ‖^2 ∂unHaar N)≤
        2*((k+k).factorial:ℝ)^2*(∏ t,‖A t‖)^2*(∏ t,‖B t‖)^2 := by
  filter_upwards [eventually_mixedPermTrace_integral_le (k+k)] with N hN
  intro instN A B γ hA hB
  have hh := hN (doubleA A) (doubleB B γ) (doubleGamma γ)
    (doubleA_centered A hA) (doubleB_centered B γ hB)
  have he : (∫ U : UN N, mixedPermTrace (doubleA A) (doubleB B γ) U.val (doubleGamma γ) ∂unHaar N)=
      Complex.ofReal (∫ U : UN N, ‖mixedPermTrace A B U.val γ‖^2 ∂unHaar N) := by
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    exact ae_of_all _ fun U => (mixedPermTrace_norm_sq A B U.val γ).symm
  have hn : 0≤∫ U : UN N, ‖mixedPermTrace A B U.val γ‖^2 ∂unHaar N :=
    integral_nonneg (fun _ => sq_nonneg _)
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn,doubleA_norm_prod,doubleB_norm_prod] at hh
  exact hh

/-- The actual rank-normalized contraction. In particular the cyclic
wiring is the usual rank-normalized trace. -/
def normalizedMixedTrace (A B : Fin k→Matrix (Fin N) (Fin N) ℂ)
    (U : Matrix (Fin N) (Fin N) ℂ) (γ : Equiv.Perm (Fin k)) : ℂ :=
  (N:ℂ)⁻¹*mixedPermTrace A B U γ

private theorem frobenius_prod_sq_le {C : ℝ} (hC : 0≤C)
    (A : Fin k→Matrix (Fin N) (Fin N) ℂ) (hA : ∀ t, ‖A t‖^2≤C*N) :
    (∏ t,‖A t‖)^2≤(C*N)^k := by
  rw [← Finset.prod_pow]
  calc
    _ ≤ ∏ _ : Fin k, C*N := Finset.prod_le_prod₀ (fun t _ => sq_nonneg _) (fun t _ => hA t)
    _ = _ := by simp

/-- Uniform inverse-square mean estimate for all centered blocks with
bounded normalized squared Frobenius norms. -/
theorem eventually_normalizedMixedTrace_sq_bound (k : ℕ) (C : ℝ) (hC : 0≤C) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], ∀ (A B : Fin k→Matrix (Fin N) (Fin N) ℂ)
      (γ : Equiv.Perm (Fin k)), (∀ t, (A t).trace=0) → (∀ t, (B t).trace=0) →
      (∀ t, ‖A t‖^2≤C*N) → (∀ t, ‖B t‖^2≤C*N) →
      (∫ U : UN N, ‖normalizedMixedTrace A B U.val γ‖^2 ∂unHaar N)≤
        (2*((k+k).factorial:ℝ)^2*C^(k+k))/(N:ℝ)^2 := by
  filter_upwards [eventually_mixedPermTrace_sq_le k] with N hN
  intro instN A B γ hA hB hAn hBn
  have hNp : 0<(N:ℝ) := by exact_mod_cast NeZero.pos N
  have hprodA := frobenius_prod_sq_le hC A hAn
  have hprodB := frobenius_prod_sq_le hC B hBn
  have hh := hN A B γ hA hB
  have hmul :
      2*((k+k).factorial:ℝ)^2*(∏ t,‖A t‖)^2*(∏ t,‖B t‖)^2≤
        2*((k+k).factorial:ℝ)^2*(C*N)^k*(C*N)^k :=
    mul_le_mul (mul_le_mul_of_nonneg_left hprodA (by positivity)) hprodB
      (sq_nonneg _) (by positivity)
  have hBnd : (∫ U : UN N, ‖mixedPermTrace A B U.val γ‖^2 ∂unHaar N)≤
      2*((k+k).factorial:ℝ)^2*C^(k+k) := by
    have he : 2*((k+k).factorial:ℝ)^2*(C*N)^k*(C*N)^k =
        (N:ℝ)^(k+k)*(2*((k+k).factorial:ℝ)^2*C^(k+k)) := by
      rw [mul_pow,pow_add,pow_add]
      ring
    exact le_of_mul_le_mul_left (hh.trans (hmul.trans_eq he)) (pow_pos hNp (k+k))
  simp_rw [normalizedMixedTrace,norm_mul,norm_inv,Complex.norm_natCast,mul_pow,integral_const_mul]
  rw [inv_pow]
  exact (mul_le_mul_of_nonneg_left hBnd (inv_nonneg.mpr (sq_nonneg _))).trans_eq (by rw [div_eq_mul_inv,mul_comm])

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten
