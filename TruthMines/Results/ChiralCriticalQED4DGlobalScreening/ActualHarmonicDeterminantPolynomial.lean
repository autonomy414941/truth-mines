/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.HarmonicPolynomialAverages
public import TruthMines.Results.ChiralCriticalQED4DGlobalScreening.HalfGlobalHarmonicSplit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The true lattice fermion determinants are finite harmonic Fourier polynomials

Under a common transverse harmonic shift, every forward link is
a fixed unit phase times an integer character, and every backward
link has the opposite frequency. The actual matrix entries and
Leibniz determinant are consequently in the finite group algebra.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ChiralCriticalQED4DGlobalScreening

open Finset Matrix
open scoped ComplexConjugate
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

def transverseAngleLinks (α : Fin 4) (e₀ : ℝ) (A : NoncompactGaugeConfig L)
    (θ : TransverseDirection α → ℝ) : Link4D L → ℂ :=
  periodicLinks e₀ (A+harmonicEmbedding L (transverseHarmonicExtend α (fun μ ↦ θ μ/e₀)))

def transverseLinkFrequency (α : Fin 4) (p : Link4D L) : TransverseDirection α → ℤ :=
  fun j ↦ if j.val=p.2 then 1 else 0

theorem transverseAngleLinks_factor (α : Fin 4) (e₀ : ℝ) (he : 0<e₀)
    (A : NoncompactGaugeConfig L) (p : Link4D L) (θ : TransverseDirection α → ℝ) :
    transverseAngleLinks α e₀ A θ p = periodicLinks e₀ A p *
      boundaryCharacter (fun j ↦ (transverseLinkFrequency α p j : ℝ)) θ := by
  unfold transverseAngleLinks periodicLinks
  rw [linkU1_add]
  congr 1
  unfold linkU1 boundaryCharacter
  push_cast
  congr 1
  by_cases h : p.2=α
  · have hz (j : TransverseDirection α) : j.val≠p.2 := h.symm ▸ j.property
    simp [harmonicEmbedding,transverseHarmonicExtend,h,transverseLinkFrequency,hz]
  · let j : TransverseDirection α := ⟨p.2,h⟩
    have hz (k : TransverseDirection α) : k.val=p.2 ↔ k=j :=
      ⟨fun hk ↦ Subtype.ext hk,fun hk ↦ congrArg Subtype.val hk⟩
    have hs : (∑ k : TransverseDirection α, (transverseLinkFrequency α p k : ℝ)*θ k)=θ j := by
      simp [transverseLinkFrequency,hz]
    change ((e₀ * harmonicEmbedding L (transverseHarmonicExtend α (fun μ ↦ θ μ/e₀)) p : ℝ) : ℂ)*Complex.I =
      ((∑ k : TransverseDirection α, (transverseLinkFrequency α p k : ℝ)*θ k : ℝ) : ℂ)*Complex.I
    rw [hs]
    simp only [harmonicEmbedding,LinearMap.coe_mk,AddHom.coe_mk,transverseHarmonicExtend,dif_neg h]
    push_cast
    field_simp [he.ne']

theorem boundaryCharacter_star_neg {ι : Type*} [Fintype ι] (k x : ι → ℝ) :
    star (boundaryCharacter k x)=boundaryCharacter (-k) x := by
  unfold boundaryCharacter
  change (starRingEnd ℂ) (Complex.exp _) = _
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib,
    Complex.ofReal_neg,mul_neg]

theorem transverseAngleLinks_mem (α : Fin 4) (e₀ : ℝ) (he : 0<e₀)
    (A : NoncompactGaugeConfig L) (p : Link4D L) :
    (fun θ ↦ transverseAngleLinks α e₀ A θ p) ∈ harmonicPolynomialSpace := by
  have h := (harmonicPolynomialSpace (ι := TransverseDirection α)).mul_mem
    (harmonicPolynomial_constant (periodicLinks e₀ A p))
    (harmonicPolynomial_character (transverseLinkFrequency α p))
  simpa only [Pi.mul_apply,← transverseAngleLinks_factor α e₀ he A p] using h

theorem transverseAngleLinks_star_mem (α : Fin 4) (e₀ : ℝ) (he : 0<e₀)
    (A : NoncompactGaugeConfig L) (p : Link4D L) :
    (fun θ ↦ star (transverseAngleLinks α e₀ A θ p)) ∈ harmonicPolynomialSpace := by
  have h := (harmonicPolynomialSpace (ι := TransverseDirection α)).mul_mem
    (harmonicPolynomial_character (-transverseLinkFrequency α p))
    (harmonicPolynomial_constant (star (periodicLinks e₀ A p)))
  have heq : (fun θ ↦ star (transverseAngleLinks α e₀ A θ p)) =
      boundaryCharacter (fun j ↦ ((-transverseLinkFrequency α p) j : ℝ)) *
        (fun _ ↦ star (periodicLinks e₀ A p)) := by
    funext θ
    rw [transverseAngleLinks_factor α e₀ he A p,star_mul,boundaryCharacter_star_neg]
    simp only [Pi.mul_apply,Pi.neg_apply,Int.cast_neg]
  rwa [heq]

private theorem harmonicPolynomial_det_mem {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq J]
    (D : (ι → ℝ) → Matrix J J ℂ)
    (hD : ∀ p q, (fun θ ↦ D θ p q) ∈ harmonicPolynomialSpace) :
    (fun θ ↦ (D θ).det) ∈ harmonicPolynomialSpace := by
  classical
  let S := harmonicPolynomialSpace (ι := ι)
  have hterm (σ : Equiv.Perm J) :
      (fun θ ↦ (Equiv.Perm.sign σ : ℂ)*∏ i, D θ (σ i) i) ∈ S := by
    have hprod := S.prod_mem (s := Finset.univ) (f := fun i θ ↦ D θ (σ i) i)
      (fun i _ ↦ hD _ _)
    have h := S.mul_mem (harmonicPolynomial_constant (Equiv.Perm.sign σ : ℂ)) hprod
    simpa only [Pi.mul_apply,Finset.prod_apply] using h
  have h := S.sum_mem (s := Finset.univ) (f := fun σ θ ↦ (Equiv.Perm.sign σ : ℂ)*∏ i, D θ (σ i) i)
    (fun σ _ ↦ hterm σ)
  simpa only [Finset.sum_apply,Matrix.det_apply] using h

theorem wilsonHarmonicDet_mem (α : Fin 4) (e₀ : ℝ) (he : 0<e₀) (κ : ℝ)
    (A : NoncompactGaugeConfig L) :
    (fun θ ↦ (wilsonLinkMatrix κ (transverseAngleLinks α e₀ A θ)).det) ∈ harmonicPolynomialSpace := by
  classical
  apply harmonicPolynomial_det_mem
  intro p q
  let S := harmonicPolynomialSpace (ι := TransverseDirection α)
  have hterm (μ : Fin 4) :
      (fun θ ↦ (if q.1=shiftSite p.1 μ then
        transverseAngleLinks α e₀ A θ (p.1,μ)*(1+euclideanGamma μ) p.2 q.2 else 0)+
        (if p.1=shiftSite q.1 μ then
        star (transverseAngleLinks α e₀ A θ (q.1,μ))*(1-euclideanGamma μ) p.2 q.2 else 0)) ∈ S := by
    apply S.add_mem
    · by_cases h : q.1=shiftSite p.1 μ
      · simp only [h,ite_true]
        exact S.mul_mem (transverseAngleLinks_mem α e₀ he A _) (harmonicPolynomial_constant _)
      · simp only [h,ite_false]
        exact S.zero_mem
    · by_cases h : p.1=shiftSite q.1 μ
      · simp only [h,ite_true]
        exact S.mul_mem (transverseAngleLinks_star_mem α e₀ he A _) (harmonicPolynomial_constant _)
      · simp only [h,ite_false]
        exact S.zero_mem
  unfold wilsonLinkMatrix
  apply S.sub_mem (harmonicPolynomial_constant _)
  apply S.mul_mem (harmonicPolynomial_constant _)
  exact S.sum_mem (fun μ _ ↦ hterm μ)

theorem staggeredHarmonicDet_mem (α : Fin 4) (e₀ : ℝ) (he : 0<e₀) (m : ℝ)
    (A : NoncompactGaugeConfig L) :
    (fun θ ↦ (staggeredLinkMatrix m (transverseAngleLinks α e₀ A θ)).det) ∈ harmonicPolynomialSpace := by
  classical
  apply harmonicPolynomial_det_mem
  intro p q
  let S := harmonicPolynomialSpace (ι := TransverseDirection α)
  unfold staggeredLinkMatrix
  apply S.add_mem (harmonicPolynomial_constant _)
  apply S.mul_mem (harmonicPolynomial_constant _)
  apply S.sum_mem
  intro μ _
  apply S.mul_mem (harmonicPolynomial_constant _)
  apply S.sub_mem
  · by_cases h : q=shiftSite p μ
    · simp only [h,ite_true]
      exact transverseAngleLinks_mem α e₀ he A _
    · simp only [h,ite_false]
      exact S.zero_mem
  · by_cases h : p=shiftSite q μ
    · simp only [h,ite_true]
      exact transverseAngleLinks_star_mem α e₀ he A _
    · simp only [h,ite_false]
      exact S.zero_mem

end TruthMines.Results.ChiralCriticalQED4DGlobalScreening
