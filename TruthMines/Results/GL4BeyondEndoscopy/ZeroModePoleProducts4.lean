-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.ZeroModeVerticalGrowth4
public import TruthMines.Results.GL4BeyondEndoscopy.ZeroFrequencyCentralCoefficients4
public import TruthMines.Core.Combinatorics.GaussianBinomial
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-! # Canonical analytic pole products for the exact arithmetic mean -/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Complex Filter MeasureTheory Polynomial
open scoped Classical BigOperators Topology

namespace TruthMines.Results.GL4BeyondEndoscopy

open TruthMines.Core.Combinatorics.GaussianBinomial

def intermediateAbscissae4 : Finset ℝ := {1/2,1/3,1/4}

def zetaRegularNumerator4 (p k : ℕ) (w : ℂ) : ℂ :=
  ((riemannZeta₁ (2*w)*riemannZeta₁ (3*w)*riemannZeta₁ (4*w)/24) /
    (riemannZeta (w+1)*riemannZeta (2*w+1)*riemannZeta (3*w+1))) *
    qBinom k 3 ((p:ℂ)^(-w))

theorem zetaRegularNumerator4_differentiableOn (p k : ℕ) (hp : p.Prime) :
    DifferentiableOn ℂ (zetaRegularNumerator4 p k) {w : ℂ|0<w.re} := by
  intro w hw
  have h : 0<w.re := hw
  have hd (j : ℕ) (hj : 0<j) : DifferentiableAt ℂ (fun z : ℂ=>riemannZeta ((j:ℂ)*z+1)) w := by
    have hp : 1<((j:ℂ)*w+1).re := by
      simp [Complex.add_re,Complex.mul_re]
      exact mul_pos (Nat.cast_pos.mpr hj) h
    exact (differentiableAt_riemannZeta (fun he=>by rw [he,one_re] at hp; linarith)).comp w (by fun_prop)
  have hn (j : ℕ) (hj : 0<j) : riemannZeta ((j:ℂ)*w+1)≠0 := by
    apply riemannZeta_ne_zero_of_one_lt_re
    simp [Complex.add_re,Complex.mul_re]
    exact mul_pos (Nat.cast_pos.mpr hj) h
  have hR (j : ℕ) : DifferentiableAt ℂ (fun z : ℂ=>riemannZeta₁ ((j:ℂ)*z)) w :=
    differentiable_riemannZeta₁.differentiableAt.comp w (by fun_prop)
  have hQ : DifferentiableAt ℂ (fun z : ℂ=>qBinom k 3 ((p:ℂ)^(-z))) w := by
    simp_rw [←eval_qBinomPoly]
    apply (qBinomPoly ℂ k 3).differentiable.differentiableAt.comp w
    exact differentiableAt_id.neg.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hp.ne_zero))
  have h2 := hd 2 (by decide)
  have h3 := hd 3 (by decide)
  have h1 := hd 1 (by decide)
  have hr2 := hR 2
  have hr3 := hR 3
  have hr4 := hR 4
  have hn1 := hn 1 (by decide)
  have hn2 := hn 2 (by decide)
  have hn3 := hn 3 (by decide)
  simp only [Nat.cast_one,Nat.cast_ofNat,one_mul] at h1 h2 h3 hr2 hr3 hr4 hn1 hn2 hn3
  exact (((((hr2.mul hr3).mul hr4).div_const 24).div ((h1.mul h2).mul h3)
    (mul_ne_zero (mul_ne_zero hn1 hn2) hn3)).mul hQ).differentiableWithinAt

theorem intermediateAbscissae4_prod (w : ℂ) :
    realPoleProduct4 intermediateAbscissae4 w=(w-1/2)*(w-1/3)*(w-1/4) := by
  rw [realPoleProduct4,intermediateAbscissae4,Finset.prod_insert (by norm_num : (1/2:ℝ)∉({1/3,1/4}:Finset ℝ)),
    Finset.prod_insert (by norm_num : (1/3:ℝ)∉({1/4}:Finset ℝ)),Finset.prod_singleton]
  push_cast
  ring

theorem zetaRegularNumerator4_eq (p k : ℕ) (w : ℂ)
    (h2 : w≠1/2) (h3 : w≠1/3) (h4 : w≠1/4) :
    zetaRegularNumerator4 p k w=zeroFreqZetaSeries4 p k w*realPoleProduct4 intermediateAbscissae4 w := by
  have h₂ : 2*w≠1 := fun h=>h2 (by linear_combination h/2)
  have h₃ : 3*w≠1 := fun h=>h3 (by linear_combination h/3)
  have h₄ : 4*w≠1 := fun h=>h4 (by linear_combination h/4)
  rw [intermediateAbscissae4_prod]
  unfold zetaRegularNumerator4 zeroFreqZetaSeries4
  rw [((eq_inv_mul_iff_mul_eq₀ (sub_ne_zero.mpr h₂)).mp
        (riemannZeta_eq_inv_sub_mul h₂)).symm,
      ((eq_inv_mul_iff_mul_eq₀ (sub_ne_zero.mpr h₃)).mp
        (riemannZeta_eq_inv_sub_mul h₃)).symm,
      ((eq_inv_mul_iff_mul_eq₀ (sub_ne_zero.mpr h₄)).mp
        (riemannZeta_eq_inv_sub_mul h₄)).symm]
  simp only [div_eq_mul_inv]
  ring

theorem zetaRegularNumerator4_atPole (p k m : ℕ) (hm : m∈Finset.Icc 2 4) :
    zetaRegularNumerator4 p k (1/(m:ℂ))=zeroFreqResidueKappa4 p k m*
      realPoleProduct4 (intermediateAbscissae4.erase (1/(m:ℝ))) (1/(m:ℂ)) := by
  have hm' : m=2∨m=3∨m=4 := by have h:=Finset.mem_Icc.mp hm; omega
  rcases hm' with rfl|rfl|rfl
  · unfold zetaRegularNumerator4 zeroFreqResidueKappa4 realPoleProduct4
    norm_num only [Nat.cast_ofNat]
    rw [show Finset.Icc (2:ℕ) 4={2,3,4} by decide,
      show ({2,3,4}:Finset ℕ).erase 2={3,4} by decide,
      show intermediateAbscissae4.erase (1/2)={1/3,1/4} by
        ext x
        simp only [intermediateAbscissae4,Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
        constructor
        · rintro ⟨hn,hx⟩
          rcases hx with hx|hx|hx <;> subst x <;> first | exact (hn rfl).elim | norm_num
        · rintro (rfl|rfl) <;> norm_num]
    norm_num [Finset.prod_insert,riemannZeta₁_one]
    rw [((eq_inv_mul_iff_mul_eq₀ (sub_ne_zero.mpr (by norm_num : (3/2:ℂ)≠1))).mp
          (riemannZeta_eq_inv_sub_mul (by norm_num : (3/2:ℂ)≠1))).symm,
        ((eq_inv_mul_iff_mul_eq₀ (sub_ne_zero.mpr (by norm_num : (2:ℂ)≠1))).mp
          (riemannZeta_eq_inv_sub_mul (by norm_num : (2:ℂ)≠1))).symm]
    simp only [div_eq_mul_inv]
    ring
  · unfold zetaRegularNumerator4 zeroFreqResidueKappa4 realPoleProduct4
    norm_num only [Nat.cast_ofNat]
    rw [show Finset.Icc (2:ℕ) 4={2,3,4} by decide,
      show ({2,3,4}:Finset ℕ).erase 3={2,4} by decide,
      show intermediateAbscissae4.erase (1/3)={1/2,1/4} by
        ext x
        simp only [intermediateAbscissae4,Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
        constructor
        · rintro ⟨hn,hx⟩
          rcases hx with hx|hx|hx <;> subst x <;> first | exact (hn rfl).elim | norm_num
        · rintro (rfl|rfl) <;> norm_num]
    norm_num [Finset.prod_insert,riemannZeta₁_one]
    rw [((eq_inv_mul_iff_mul_eq₀ (sub_ne_zero.mpr (by norm_num : (2/3:ℂ)≠1))).mp
          (riemannZeta_eq_inv_sub_mul (by norm_num : (2/3:ℂ)≠1))).symm,
        ((eq_inv_mul_iff_mul_eq₀ (sub_ne_zero.mpr (by norm_num : (4/3:ℂ)≠1))).mp
          (riemannZeta_eq_inv_sub_mul (by norm_num : (4/3:ℂ)≠1))).symm]
    simp only [div_eq_mul_inv]
    ring
  · unfold zetaRegularNumerator4 zeroFreqResidueKappa4 realPoleProduct4
    norm_num only [Nat.cast_ofNat]
    rw [show Finset.Icc (2:ℕ) 4={2,3,4} by decide,
      show ({2,3,4}:Finset ℕ).erase 4={2,3} by decide,
      show intermediateAbscissae4.erase (1/4)={1/2,1/3} by
        ext x
        simp only [intermediateAbscissae4,Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
        constructor
        · rintro ⟨hn,hx⟩
          rcases hx with hx|hx|hx <;> subst x <;> first | exact (hn rfl).elim | norm_num
        · rintro (rfl|rfl) <;> norm_num]
    norm_num [Finset.prod_insert,riemannZeta₁_one]
    rw [((eq_inv_mul_iff_mul_eq₀ (sub_ne_zero.mpr (by norm_num : (1/2:ℂ)≠1))).mp
          (riemannZeta_eq_inv_sub_mul (by norm_num : (1/2:ℂ)≠1))).symm,
        ((eq_inv_mul_iff_mul_eq₀ (sub_ne_zero.mpr (by norm_num : (3/4:ℂ)≠1))).mp
          (riemannZeta_eq_inv_sub_mul (by norm_num : (3/4:ℂ)≠1))).symm]
    simp only [div_eq_mul_inv]
    ring

end TruthMines.Results.GL4BeyondEndoscopy
