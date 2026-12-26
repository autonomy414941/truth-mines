/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.Ring

/-! # Andréief determinant integration identity for finite product measures -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Equiv
open scoped BigOperators
namespace TruthMines.Core.MeasureTheory.Andreief

variable {X : Type*} [MeasurableSpace X] {N : ℕ}

def detEvaluation (f : Fin N→X→ℂ) (x : Fin N→X) : ℂ :=
  (Matrix.of fun i j=>f i (x j)).det

def detSign (σ : Perm (Fin N)) : ℂ := ((Perm.sign σ : ℤ):ℂ)

def detPairTerm (f g : Fin N→X→ℂ) (σ τ : Perm (Fin N)) (x : Fin N→X) : ℂ :=
  detSign σ * detSign τ * ∏ i, f (σ i) (x i) * g (τ i) (x i)

theorem detEvaluation_product (f g : Fin N→X→ℂ) (x : Fin N→X) :
    detEvaluation f x*detEvaluation g x=∑ τ : Perm (Fin N),∑ σ : Perm (Fin N),detPairTerm f g σ τ x := by
  unfold detEvaluation detPairTerm detSign
  rw [det_apply',det_apply',mul_sum]
  apply sum_congr rfl
  intro τ _
  rw [sum_mul]
  apply sum_congr rfl
  intro σ _
  rw [prod_mul_distrib]
  simp only [Matrix.of_apply]
  ring

theorem integrable_detEvaluation_product (μ : Measure X) [SigmaFinite μ] (f g : Fin N→X→ℂ)
    (hfg : ∀ i j,Integrable (fun x=>f i x*g j x) μ) :
    Integrable (fun x=>detEvaluation f x*detEvaluation g x) (Measure.pi (fun _ : Fin N=>μ)) := by
  simp_rw [detEvaluation_product]
  apply integrable_finsetSum
  intro τ _
  apply integrable_finsetSum
  intro σ _
  exact (Integrable.fintype_prod (fun i=>hfg (σ i) (τ i))).const_mul _

theorem andreief_integral (μ : Measure X) [SigmaFinite μ] (f g : Fin N→X→ℂ)
    (hfg : ∀ i j,Integrable (fun x=>f i x*g j x) μ) :
    (∫ x,detEvaluation f x*detEvaluation g x ∂Measure.pi (fun _ : Fin N=>μ))=
      (N.factorial:ℂ)*(Matrix.of fun i j=>∫ x,f i x*g j x ∂μ).det := by
  classical
  let K : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j=>∫ x,f i x*g j x ∂μ
  have hI (σ τ : Perm (Fin N)) : Integrable (detPairTerm f g σ τ) (Measure.pi (fun _ : Fin N=>μ)) := by
    unfold detPairTerm
    exact (Integrable.fintype_prod (fun i=>hfg (σ i) (τ i))).const_mul _
  simp_rw [detEvaluation_product]
  rw [integral_finsetSum _ (fun τ _=>integrable_finsetSum _ (fun σ _=>hI σ τ))]
  have hterm (σ τ : Perm (Fin N)) :
      (∫ x,detPairTerm f g σ τ x ∂Measure.pi (fun _ : Fin N=>μ))=
        detSign σ*detSign τ*∏ i,K (σ i) (τ i) := by
    unfold detPairTerm K
    rw [integral_const_mul]
    change _=detSign σ*detSign τ*∏ i,∫ x,f (σ i) x*g (τ i) x ∂μ
    rw [integral_fintype_prod_eq_prod (fun i x=>f (σ i) x*g (τ i) x)]
  have hτ (τ : Perm (Fin N)) :
      (∫ x,∑ σ : Perm (Fin N),detPairTerm f g σ τ x ∂Measure.pi (fun _ : Fin N=>μ))=K.det := by
    rw [integral_finsetSum _ (fun σ _=>hI σ τ)]
    simp_rw [hterm]
    rw [det_apply']
    let e : Perm (Fin N) ≃ Perm (Fin N) :=
      ⟨fun σ=>σ*τ⁻¹,fun ρ=>ρ*τ,fun σ=>by simp,fun ρ=>by simp⟩
    apply Fintype.sum_equiv e
    intro σ
    have he : detSign (e σ)=detSign σ*detSign τ := by
      simp [e,detSign,Perm.sign_mul,Perm.sign_inv]
    change detSign σ*detSign τ*∏ i,K (σ i) (τ i)=detSign (e σ)*∏ i,K ((e σ) i) i
    rw [he]
    congr 1
    apply Fintype.prod_equiv τ
    intro i
    change K (σ i) (τ i)=K ((σ*τ⁻¹) (τ i)) (τ i)
    rw [Perm.mul_apply]; simp
  simp_rw [hτ]
  rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]

end TruthMines.Core.MeasureTheory.Andreief
