/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.PhaseContinuity

/-!
# Pullback and multiplication on the direct integral

For the nested L² spaces first act in the Mellin coordinate and then
invert the inducing labels. Track both almost-everywhere statements in
the proof that this operation squares to the identity.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction

open MeasureTheory
open scoped ComplexConjugate

variable {Y : Type} [MeasurableSpace Y] {ν : Measure Y} {μ : Measure Label}

private lemma invert_both [InvolutiveInv Y]
    (hp : MeasurePreserving Inv.inv μ μ) (hy : MeasurePreserving Inv.inv ν ν) :
    ∃ T : Sections μ ν →ₗᵢ[ℂ] Sections μ ν, Function.Surjective T ∧
      ∀ f, ∀ᵐ p ∂μ, ∀ᵐ y ∂ν, T f p y = f p⁻¹ y⁻¹ := by
  let A : Multiplicity ν →ₗᵢ[ℂ] Multiplicity ν := Lp.compMeasurePreservingₗᵢ ℂ _ hy
  let B : Sections μ ν →ₗᵢ[ℂ] Sections μ ν := Lp.compMeasurePreservingₗᵢ ℂ _ hp
  have H (f : Sections μ ν) :
      AEStronglyMeasurable (fun p => A (f p)) μ :=
    A.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f)
  obtain ⟨C,hC⟩ := fiber_isometry (fun _ => A) H
  let T := C.comp B
  have ht (f : Sections μ ν) : ∀ᵐ p ∂μ, ∀ᵐ y ∂ν, T f p y = f p⁻¹ y⁻¹ := by
    filter_upwards [hC (B f),Lp.coeFn_compMeasurePreserving f hp] with p hc hb
    change T f p = A (B f p) at hc
    change B f p = f p⁻¹ at hb
    rw [hc,hb]
    exact Lp.coeFn_compMeasurePreserving _ hy
  refine ⟨T,?_,ht⟩
  intro f
  refine ⟨T f,Lp.ext ?_⟩
  filter_upwards [ht (T f),hp.quasiMeasurePreserving.ae (ht f)] with p h₁ h₂
  apply Lp.ext
  filter_upwards [h₁,hy.quasiMeasurePreserving.ae h₂] with y h₃ h₄
  simpa only [inv_inv] using h₃.trans h₄

private lemma unitary_multiplier (m : Label → Y → ℂ)
    (hm : ∀ p, AEStronglyMeasurable (m p) ν) (hn : ∀ p y, ‖m p y‖ = 1)
    (hc : ∀ y, Continuous (fun p => m p y)) :
    ∃ T : Sections μ ν →ₗᵢ[ℂ] Sections μ ν, Function.Surjective T ∧
      ∀ f, ∀ᵐ p ∂μ, ∀ᵐ y ∂ν, T f p y = m p y * f p y := by
  obtain ⟨T,hT⟩ := phase_family (μ := μ) m hm hn hc
  obtain ⟨U,hU⟩ := phase_family (μ := μ) (ν := ν) (fun p y => conj (m p y))
    (fun p => Complex.continuous_conj.comp_aestronglyMeasurable (hm p))
    (fun p y => by rw [RCLike.norm_conj, hn]) (fun y => Complex.continuous_conj.comp (hc y))
  refine ⟨T,?_,hT⟩
  intro f
  refine ⟨U f,Lp.ext ?_⟩
  filter_upwards [hT (U f),hU f] with p h₁ h₂
  apply Lp.ext
  filter_upwards [h₁,h₂] with y h₃ h₄
  rw [h₃,h₄,← mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,hn]
  simp

public theorem hankel_isometry [InvolutiveInv Y]
    (hp : MeasurePreserving Inv.inv μ μ) (hy : MeasurePreserving Inv.inv ν ν)
    (m : Label → Y → ℂ) (hm : ∀ p, AEStronglyMeasurable (m p) ν)
    (hn : ∀ p y, ‖m p y‖ = 1) (hc : ∀ y, Continuous (fun p => m p y)) :
    ∃ H : Sections μ ν ≃ₗᵢ[ℂ] Sections μ ν,
      ∀ f, ∀ᵐ p ∂μ, ∀ᵐ y ∂ν, H f p y = m p y * f p⁻¹ y⁻¹ := by
  obtain ⟨T,hTs,hT⟩ := invert_both hp hy
  obtain ⟨U,hUs,hU⟩ := unitary_multiplier (μ := μ) m hm hn hc
  refine ⟨LinearIsometryEquiv.ofSurjective (U.comp T) (hUs.comp hTs), fun f => ?_⟩
  filter_upwards [hU (T f),hT f] with p h₁ h₂
  filter_upwards [h₁,h₂] with y h₃ h₄
  exact h₃.trans (congrArg (m p y * ·) h₄)

end TruthMines.Results.TripleProductFiberObstruction
