-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.QuarticApproximateFunctional4
public import TruthMines.Results.GL4BeyondEndoscopy.QuarticTraceFactorization4
public import TruthMines.Results.GL4BeyondEndoscopy.QuarticAFEPointwise4

/-! # The exact completed arithmetic lattice, including the reducible boundary -/

@[expose] public noncomputable section
set_option autoImplicit false

open Polynomial NumberField Set
open scoped Classical BigOperators
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta

namespace TruthMines.Results.GL4BeyondEndoscopy

private theorem aeval_steinberg_dilate4 (r : ℝ) (b : Fin 3→ℝ) (c : ℝ) (z : ℂ) :
    aeval ((r:ℂ)*z) (steinbergCharPoly 4 (scaledQuarticCoefficients4 r b) (r^4*c))=
      (r:ℂ)^4*aeval z (steinbergCharPoly 4 b c) := by
  rw [steinbergCharPoly4_eq,steinbergCharPoly4_eq]
  simp [scaledQuarticCoefficients4]
  ring

theorem quarticRealSignature_dilate4 (r : ℝ) (hr : 0<r) (b : Fin 3→ℝ) (c : ℝ) :
    quarticRealSignatureR2 (scaledQuarticCoefficients4 r b) (r^4*c)=quarticRealSignatureR2 b c := by
  have hD : quarticDiscPoly (scaledQuarticCoefficients4 r b) (r^4*c)≠0 ↔ quarticDiscPoly b c≠0 := by
    rw [quarticDiscPoly_dilate4]
    simp [hr.ne']
  have hs : IsSplitQuarticPoint (scaledQuarticCoefficients4 r b) (r^4*c) ↔ IsSplitQuarticPoint b c := by
    unfold IsSplitQuarticPoint
    rw [hD]
    constructor
    · rintro ⟨hD,h⟩
      refine ⟨hD,fun z hz=>?_⟩
      have he := aeval_steinberg_dilate4 r b c z
      rw [hz,mul_zero] at he
      have hi := h ((r:ℂ)*z) he
      simp [Complex.mul_im] at hi
      exact hi.resolve_left hr.ne'
    · rintro ⟨hD,h⟩
      refine ⟨hD,fun z hz=>?_⟩
      let w := z/(r:ℂ)
      have hz' : (r:ℂ)*w=z := by dsimp [w]; field_simp [Complex.ofReal_ne_zero.mpr hr.ne']
      have he := aeval_steinberg_dilate4 r b c w
      rw [hz',hz,eq_comm,mul_eq_zero] at he
      have hw := he.resolve_left (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr.ne'))
      have hi := h w hw
      rw [←hz',Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,hi,mul_zero,zero_mul,add_zero]
  have hm : IsMixedQuarticPoint (scaledQuarticCoefficients4 r b) (r^4*c) ↔ IsMixedQuarticPoint b c := by
    unfold IsMixedQuarticPoint
    rw [quarticDiscPoly_dilate4]
    constructor
    · intro h
      by_contra! hn
      exact (not_lt_of_ge (mul_nonneg (pow_pos hr 12).le hn)) h
    · exact mul_neg_of_pos_of_neg (pow_pos hr 12)
  unfold quarticRealSignatureR2
  rw [propext hs,propext hm]

theorem quarticRealSignature_rescale4 (p k : ℕ) (hp : p.Prime) (ε : ℤ) (b : Fin 3→ℝ) :
    quarticRealSignatureR2 (rescaleQuarticCoeff4 p k b) (ε:ℝ)=
      quarticRealSignatureR2 b ((ε:ℝ)*(p:ℝ)^k) := by
  rw [rescaleQuarticCoeff4_eq_dilation p k hp]
  have hpR : (0:ℝ)<p := by exact_mod_cast hp.pos
  have h := quarticRealSignature_dilate4 ((p:ℝ)^(-(k:ℝ)/4)) (Real.rpow_pos_of_pos hpR _) b ((ε:ℝ)*(p:ℝ)^k)
  rwa [quarticRootDilation4_det p k hp (ε:ℝ)] at h

/-- Apply the exact genuine AFE to one arithmetic tuple. -/
theorem quarticAFE_sample_hasSum4 (p k : ℕ) (hp : p.Prime) (f : RealGL4→ℂ)
    (α : ℝ) (ε : ℤ) (a : Fin 3→ℤ) (ha : a∈contributingQuarticLocus (ε*(p:ℤ)^k))
    (L Λ : ℂ→ℂ) (hL : Differentiable ℂ L) (hΛ : Differentiable ℂ Λ)
    (hcomp : ∀ s : ℂ,0<s.re → Λ s=completedQuarticYunL a (ε*(p:ℤ)^k) L s)
    (href : ∀ s : ℂ,Λ s=Λ (1-s))
    (hD : ∀ s : ℂ,1<s.re → HasSum (fun m : ℕ=>(quarticReducedCoeffZ a (ε*(p:ℤ)^k) (m+1):ℂ)/((m+1:ℕ):ℂ)^s) (L s)) :
    HasSum (fun m : ℕ=>((quarticReducedCoeffZ a (ε*(p:ℤ)^k) (m+1):ℂ)/((m+1:ℕ):ℂ))*
      smoothedAFEKernel4 f p k (m+1) ε α (fun i=>(a i:ℝ)))
      (archNormalizedOrbital4 f (ε:ℝ) (rescaleQuarticCoeff4 p k (fun i=>(a i:ℝ)))*L 1) := by
  let c := ε*(p:ℤ)^k
  let : Fact (Irreducible ((steinbergCharPoly 4 a c).map (algebraMap ℤ ℚ))) := ⟨ha⟩
  let : NumberField (monogenicRationalAlgebra4 (steinbergCharPoly 4 a c)) := monogenicRationalNumberField4 _
  have hAFE := (quarticYun_afe4 a c α L Λ hL hΛ hcomp href hD).mul_left
    (archNormalizedOrbital4 f (ε:ℝ) (rescaleQuarticCoeff4 p k (fun i=>(a i:ℝ))))
  apply hAFE.congr_fun
  intro m
  have hNZ : |quarticDiscPoly (fun i=>(a i:ℝ)) (c:ℝ)|≠0 :=
    abs_ne_zero.mpr (quarticFieldDiscriminant4_ne_zero a c)
  have hc : (c:ℝ)=(ε:ℝ)*(p:ℝ)^k := by dsimp [c]; push_cast; rfl
  unfold smoothedAFEKernel4
  dsimp only
  rw [←hc,ite_eq_right hNZ]
  rw [quarticRealSignature_rescale4 p k hp ε,←hc]
  unfold quarticAFEWeight4
  dsimp [c]
  ring

private theorem tsum_completedBoundary4 {κ : Type*} (S : Set κ) (F : ℕ×κ→ℂ)
    (hF : Summable F) (G : S→ℂ) (hG : ∀ a : S,HasSum (fun m : ℕ=>F (m,a.val)) (G a)) :
    (∑' a : S,G a)+(∑' m : ℕ,∑' a : {a : κ // a∉S},F (m,a.val))=
      ∑' m : ℕ,∑' a : κ,F (m,a) := by
  have hF₁ : Summable (fun ma : ℕ×S=>F (ma.1,ma.2.val)) :=
    hF.comp_injective (Function.Injective.prodMap Function.injective_id Subtype.val_injective)
  have hswap : (∑' a : S,G a) = ∑' m : ℕ,∑' a : S,F (m,a.val) := by
    simp_rw [←(hG _).tsum_eq]
    exact hF₁.tsum_comm
  rw [hswap]
  have hF₃ : Summable (fun ma : ℕ×{a : κ // a∉S}=>F (ma.1,ma.2.val)) :=
    hF.comp_injective (Function.Injective.prodMap Function.injective_id Subtype.val_injective)
  rw [←Summable.tsum_add hF₁.prod hF₃.prod]
  apply tsum_congr
  intro m
  exact (hF.prod_factor m).tsum_subtype_add_tsum_subtype_compl S

private theorem quarticTraceAFE_slice4 (p k : ℕ) (hp : p.Prime) (f : RealGL4→ℂ)
    (hf : IsAdmissibleArchTest4 f) (α : ℝ) (hα : 0<α) (hα' : α<1)
    (ε : ℤ) (he₀ : |(ε:ℝ)|=1) (L : (Fin 3→ℤ)→ℂ→ℂ)
    (hsample : ∀ a : Fin 3→ℤ, a∈contributingQuarticLocus (ε*(p:ℤ)^k) →
      HasSum (fun m : ℕ=>((quarticReducedCoeffZ a (ε*(p:ℤ)^k) (m+1):ℂ)/((m+1:ℕ):ℂ))*
        smoothedAFEKernel4 f p k (m+1) ε α (fun i=>(a i:ℝ)))
        (archNormalizedOrbital4 f (ε:ℝ) (rescaleQuarticCoeff4 p k (fun i=>(a i:ℝ)))*L a 1)) :
    (∑' a : {a : Fin 3→ℤ // a∈contributingQuarticLocus (ε*(p:ℤ)^k)},
      archNormalizedOrbital4 f (ε:ℝ) (rescaleQuarticCoeff4 p k (fun i=>(a.val i:ℝ)))*L a.val 1)+
      (∑' m : ℕ,∑' a : {a : Fin 3→ℤ // a∉contributingQuarticLocus (ε*(p:ℤ)^k)},
        ((quarticReducedCoeffZ a.val (ε*(p:ℤ)^k) (m+1):ℂ)/((m+1:ℕ):ℂ))*
          smoothedAFEKernel4 f p k (m+1) ε α (fun i=>(a.val i:ℝ)))=
      ∑' m : ℕ,∑' a : Fin 3→ℤ,((quarticReducedCoeffZ a (ε*(p:ℤ)^k) (m+1):ℂ)/((m+1:ℕ):ℂ))*
        smoothedAFEKernel4 f p k (m+1) ε α (fun i=>(a i:ℝ)) := by
  let c := ε*(p:ℤ)^k
  let S := contributingQuarticLocus c
  let F (ma : ℕ×(Fin 3→ℤ)) :=
    ((quarticReducedCoeffZ ma.2 c (ma.1+1):ℂ)/((ma.1+1:ℕ):ℂ))*
      smoothedAFEKernel4 f p k (ma.1+1) ε α (fun i=>(ma.2 i:ℝ))
  have hF : Summable F := smoothedAFEKernel_lattice_summable4 f hf p k hp ε he₀ α hα hα'
  let G (a : S) := archNormalizedOrbital4 f (ε:ℝ)
    (rescaleQuarticCoeff4 p k (fun i=>(a.val i:ℝ)))*L a.val 1
  have hG (a : S) : HasSum (fun m : ℕ=>F (m,a.val)) (G a) :=
    hsample a.val a.property
  exact tsum_completedBoundary4 S F hF G hG


/-- The actual normalized regular elliptic trace plus the entire
reducible boundary is the completed integer-lattice AFE sum. -/
theorem quarticTrace_completedLattice4 (p k : ℕ) (hp : p.Prime) (f : RealGL4→ℂ)
    (hf : IsAdmissibleArchTest4 f) (α : ℝ) (hα : 0<α) (hα' : α<1) :
    regularEllipticTrace4 p hp k f+boundaryCompletionSum4 f p k α =
      ∑ ε ∈ ({(1:ℤ),(-1:ℤ)}:Finset ℤ), ∑' m : ℕ,∑' a : Fin 3→ℤ,
        ((quarticReducedCoeffZ a (ε*(p:ℤ)^k) (m+1):ℂ)/((m+1:ℕ):ℂ))*
          smoothedAFEKernel4 f p k (m+1) ε α (fun i=>(a i:ℝ)) := by
  obtain ⟨L,hL,htr⟩ := clause4_gl4_complete p hp k
  have htrace := (htr f hf).2.2
  rw [htrace,boundaryCompletionSum4,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ε he
  have he₀ : |(ε:ℝ)|=1 := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl <;> norm_num
  apply quarticTraceAFE_slice4 p k hp f hf α hα hα' ε he₀ (L ε)
  intro a ha
  obtain ⟨hd,⟨Λ,hΛ,hcomp,href⟩,hDir⟩ := hL ε he a ha
  exact quarticAFE_sample_hasSum4 p k hp f α ε a ha (L ε a) Λ hd hΛ hcomp href
    (fun s hs=>by obtain ⟨h,hEq⟩ := hDir s hs; rw [hEq]; exact h.hasSum)

end TruthMines.Results.GL4BeyondEndoscopy
