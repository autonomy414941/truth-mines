-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.QuarticClassValue4
public import TruthMines.Results.GL4BeyondEndoscopy.Statement

/-! # Global entire Yun family and exact regular elliptic trace factorization -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix Polynomial NumberField Set
open scoped Classical Matrix Polynomial BigOperators
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta

namespace TruthMines.Results.GL4BeyondEndoscopy

/-- Compact coefficient support implies finite arithmetic support for
any family of values at the contributing integer coefficients. -/
theorem quarticTraceSliceFiniteSupport4 (p k : ℕ) (hp : p.Prime)
    (f : RealGL4→ℂ) (hf : IsAdmissibleArchTest4 f) (L : ℤ→(Fin 3→ℤ)→ℂ→ℂ)
    (ε : ℤ) (hε : ε∈quarticSignSet4) :
    Function.HasFiniteSupport (fun a : {a : Fin 3→ℤ // a∈contributingQuarticLocus (ε*(p:ℤ)^k)} =>
      archNormalizedOrbital4 f (ε:ℝ) (rescaleQuarticCoeff4 p k (fun i => (a.val i:ℝ)))*L ε a.val 1) := by
  have he : ε=1∨ε= -1 := by simpa [quarticSignSet4] using hε
  have he' : |(ε:ℝ)|=1 := by rcases he with rfl|rfl <;> norm_num
  obtain ⟨K,hK,hzero⟩ := normalizedOrbital_compactCoefficients4 f hf (ε:ℝ) he'
  apply ((finite_rescaledIntegerSample4 p k hp K hK).preimage Subtype.val_injective.injOn).subset
  intro a ha
  change archNormalizedOrbital4 f (ε:ℝ) (rescaleQuarticCoeff4 p k (fun i => (a.val i:ℝ)))*L ε a.val 1≠0 at ha
  change rescaleQuarticCoeff4 p k (fun i => (a.val i:ℝ))∈K
  by_contra! hn
  exact ha (by rw [hzero _ hn,zero_mul])

theorem quarticTraceParamFiniteSupport4 (p k : ℕ) (hp : p.Prime)
    (f : RealGL4→ℂ) (hf : IsAdmissibleArchTest4 f) (L : ℤ→(Fin 3→ℤ)→ℂ→ℂ) :
    Function.HasFiniteSupport (fun t : QuarticIntegralParam4 p k =>
      archNormalizedOrbital4 f (t.1.val:ℝ) (rescaleQuarticCoeff4 p k (fun i => (t.2.val i:ℝ)))*
        L t.1.val t.2.val 1) := by
  let S (ε : {ε : ℤ // ε∈quarticSignSet4}) :=
    Function.support (fun a : {a : Fin 3→ℤ // a∈contributingQuarticLocus (ε.val*(p:ℤ)^k)} =>
      archNormalizedOrbital4 f (ε.val:ℝ) (rescaleQuarticCoeff4 p k (fun i => (a.val i:ℝ)))*L ε.val a.val 1)
  have hfin (ε : {ε : ℤ // ε∈quarticSignSet4}) : (S ε).Finite :=
    quarticTraceSliceFiniteSupport4 p k hp f hf L ε.val ε.property
  have h := (Set.toFinite (Set.univ : Set {ε : ℤ // ε∈quarticSignSet4})).sigma
    (fun ε _ => hfin ε)
  exact h.subset fun t ht => ⟨Set.mem_univ _,ht⟩

/-- Actual entire continuations chosen for all contributing coefficients,
including their symmetric entire completions. -/
theorem exists_quarticFullYunFamily4 (p k : ℕ) :
    ∃ L : ℤ→(Fin 3→ℤ)→ℂ→ℂ,
      ∀ ε a, a∈contributingQuarticLocus (ε*(p:ℤ)^k) →
        Differentiable ℂ (L ε a) ∧
        (∃ Λ : ℂ→ℂ, Differentiable ℂ Λ ∧
          (∀ s : ℂ, 0<s.re → Λ s=completedQuarticYunL a (ε*(p:ℤ)^k) (L ε a) s) ∧
          (∀ s : ℂ, Λ s=Λ (1-s))) ∧
        (∀ s : ℂ, 1<s.re → HasSum (fun m : ℕ => (quarticReducedCoeffZ a (ε*(p:ℤ)^k) (m+1):ℂ)/
          ((m+1:ℕ):ℂ)^s) (L ε a s)) := by
  have hE (ε : ℤ) (a : Fin 3→ℤ) (ha : a∈contributingQuarticLocus (ε*(p:ℤ)^k)) :
      ∃ L : ℂ→ℂ, Differentiable ℂ L ∧
        (∃ Λ : ℂ→ℂ, Differentiable ℂ Λ ∧
          (∀ s : ℂ, 0<s.re → Λ s=completedQuarticYunL a (ε*(p:ℤ)^k) L s) ∧
          (∀ s : ℂ, Λ s=Λ (1-s))) ∧
        (∀ s : ℂ, 1<s.re → HasSum (fun m : ℕ => (quarticReducedCoeffZ a (ε*(p:ℤ)^k) (m+1):ℂ)/
          ((m+1:ℕ):ℂ)^s) (L s)) := by
    let P := steinbergCharPoly 4 a (ε*(p:ℤ)^k)
    let : Fact (Irreducible (P.map (algebraMap ℤ ℚ))) := ⟨ha⟩
    let : NumberField (monogenicRationalAlgebra4 P) := monogenicRationalNumberField4 P
    exact quarticYunEntireCompletion4 a (ε*(p:ℤ)^k)
  choose L hL using hE
  refine ⟨fun ε a => if h : a∈contributingQuarticLocus (ε*(p:ℤ)^k) then L ε a h else 0, fun ε a h => ?_⟩
  simp only [dif_pos h]
  exact hL ε a h

/-- The complete frozen fourth clause, including entire continuation,
functional equation, absolute convergence and exact trace equality. -/
theorem clause4_gl4_complete :
  (∀ (p : ℕ) (hp : p.Prime) (k : ℕ),
    ∃ L_family : (ε : ℤ) → (Fin 3 → ℤ) → ℂ → ℂ,
      (∀ ε ∈ ({(1 : ℤ), (-1 : ℤ)} : Finset ℤ),
        ∀ a ∈ contributingQuarticLocus (ε * ((p : ℤ) ^ k)),
          Differentiable ℂ (L_family ε a) ∧
          (∃ Λ_yun : ℂ → ℂ,
            Differentiable ℂ Λ_yun ∧
            (∀ s : ℂ, 0 < s.re →
              Λ_yun s = completedQuarticYunL a (ε * ((p : ℤ) ^ k)) (L_family ε a) s) ∧
            (∀ s : ℂ, Λ_yun s = Λ_yun (1 - s))) ∧
          (∀ s : ℂ, 1 < s.re →
            Summable (fun m : ℕ =>
              (quarticReducedCoeffZ a (ε * ((p : ℤ) ^ k)) (m + 1) : ℂ) /
                ((m + 1 : ℕ) : ℂ) ^ s) ∧
            L_family ε a s =
              ∑' m : ℕ,
                (quarticReducedCoeffZ a (ε * ((p : ℤ) ^ k)) (m + 1) : ℂ) /
                  ((m + 1 : ℕ) : ℂ) ^ s)) ∧
      (∀ (f_inf : RealGL4 → ℂ), IsAdmissibleArchTest4 f_inf →
        Summable (regularEllipticClassTerm4 p hp k f_inf) ∧
        (∀ ε ∈ ({(1 : ℤ), (-1 : ℤ)} : Finset ℤ),
          Summable (fun a : {a : Fin 3 → ℤ // a ∈ contributingQuarticLocus (ε * ((p : ℤ) ^ k))} =>
            archNormalizedOrbital4 f_inf (ε : ℝ)
              (rescaleQuarticCoeff4 p k (fun i => (a.1 i : ℝ))) *
              L_family ε a.1 1)) ∧
        regularEllipticTrace4 p hp k f_inf =
          ∑ ε ∈ ({(1 : ℤ), (-1 : ℤ)} : Finset ℤ),
            ∑' a : {a : Fin 3 → ℤ // a ∈ contributingQuarticLocus (ε * ((p : ℤ) ^ k))},
              archNormalizedOrbital4 f_inf (ε : ℝ)
                (rescaleQuarticCoeff4 p k (fun i => (a.1 i : ℝ))) *
                L_family ε a.1 1)) := by
  intro p hp k
  obtain ⟨L,hL⟩ := exists_quarticFullYunFamily4 p k
  refine ⟨L,?_ ,?_⟩
  · intro ε hε a ha
    have ⟨hd,hΛ,hs⟩ := hL ε a ha
    exact ⟨hd,hΛ,fun s hr => ⟨(hs s hr).summable,(hs s hr).tsum_eq.symm⟩⟩
  · intro f hf
    let F (t : QuarticIntegralParam4 p k) :=
      archNormalizedOrbital4 f (t.1.val:ℝ) (rescaleQuarticCoeff4 p k (fun i => (t.2.val i:ℝ)))*
        L t.1.val t.2.val 1
    let g := regularEllipticClassTerm4 p hp k f
    let e := quarticParamClass4 p k hp
    have hF : Function.HasFiniteSupport F := quarticTraceParamFiniteSupport4 p k hp f hf L
    have he (t : QuarticIntegralParam4 p k) : g (e t)=F t :=
      quarticParamClassValue4 p hp k f hf t _ (hL t.1.val t.2.val t.2.property).1.continuous
        (hL t.1.val t.2.val t.2.property).2.2
    have hg : Function.HasFiniteSupport g := (hF.image e).subset (by
      intro c hc
      obtain ⟨t,rfl⟩ := quarticClass_nonzero_mem_range4 p hp k f c hc
      exact ⟨t,by change F t≠0; rw [←he]; exact hc,rfl⟩)
    refine ⟨summable_of_hasFiniteSupport hg,fun ε hε =>
      summable_of_hasFiniteSupport (quarticTraceSliceFiniteSupport4 p k hp f hf L ε hε),?_⟩
    change (∑' c, g c)=_
    have hsum : (∑' t, g (e t))=∑' c, g c :=
      (quarticParamClass4_injective p k hp).tsum_eq (fun c hc => quarticClass_nonzero_mem_range4 p hp k f c hc)
    rw [←hsum]
    simp_rw [he]
    rw [(summable_of_hasFiniteSupport hF).tsum_sigma,tsum_fintype]
    change (∑ ε : {ε : ℤ // ε∈quarticSignSet4},
      ∑' a : {a : Fin 3→ℤ // a∈contributingQuarticLocus (ε.val*(p:ℤ)^k)},
        archNormalizedOrbital4 f (ε.val:ℝ) (rescaleQuarticCoeff4 p k (fun i => (a.val i:ℝ)))*L ε.val a.val 1)=_
    change _ = ∑ ε ∈ quarticSignSet4,
      ∑' a : {a : Fin 3→ℤ // a∈contributingQuarticLocus (ε*(p:ℤ)^k)},
        archNormalizedOrbital4 f (ε:ℝ) (rescaleQuarticCoeff4 p k (fun i => (a.val i:ℝ)))*L ε a.val 1
    rw [←Finset.sum_attach (s := quarticSignSet4)]
    simp only [Finset.attach_eq_univ]

end TruthMines.Results.GL4BeyondEndoscopy
