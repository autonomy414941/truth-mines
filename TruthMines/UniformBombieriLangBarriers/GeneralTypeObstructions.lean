/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.FieldTheory.RatFunc.Luroth
import Mathlib.FieldTheory.RatFunc.Valuation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Valuation.Discrete.Basic
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-!
# General-Type Differential-Form Obstructions and Dimension-Zero Classification for `UniformBombieriLang`

Pure-kernel Lean 4 analysis of `BirationalTypes.Regular`, `BirationalTypes.GeneralType`,
`DynamicalSetting.Closed`, `DynamicalSetting.Irred`, and `UniformBounds.GeneralPosition` from
Levent Alpöge's `UniformBombieriLang.lean` (December 7, 2026 41-file statement release):

1. **Algebra-isomorphism invariance & dimension-0 classification (`generalType_of_algEquiv`,
   `generalType_self`)**: `GeneralType k K` is invariant under `k`-algebra equivalence `K ≃ₐ[k] K'`,
   and `GeneralType k k` holds unconditionally for every field `k` via the empty transcendence basis
   (`n = 0`, `m = 1`, `g = 1`).
2. **All-characteristic rational-curve obstruction (`not_generalType_ratFunc`)**: for **every**
   field `k` (arbitrary characteristic), `¬ GeneralType k (RatFunc k)`, proved by extracting `n = 1`
   from `IsTranscendenceBasis`, expressing any `k`-derivation via `derivRatFunc`, constructing DVRs
   at all finite places (`HeightOneSpectrum k[X]`) and at infinity (`O_∞`), and applying the
   `RatFunc` Product Formula to `g = a * (D₀ u)^m`.
3. **All-characteristic Lüroth subfield & `𝔸¹`-curve obstructions
   (`not_generalType_intermediateField_ratFunc`, `not_generalType_of_le_adjoin_transcendental`,
   `not_dominates_of_finite`, `not_dominates_univ_fin_one`,
   `not_generalType_adjoin_polynomial_curve`)**: for **every** field `k` (arbitrary characteristic)
   and every non-trivial intermediate field `W : IntermediateField k (RatFunc k)` (`W ≠ ⊥`),
   `¬ GeneralType k W`; every finite set `X ⊆ 𝔸^N_k` satisfies `¬ Dominates δ X`; and over any
   infinite field `k`, `𝔸¹_k` satisfies `¬ Dominates δ Set.univ` and every non-constant polynomial
   curve `γ : Fin N → k[X]` inside `X ⊆ 𝔸^N_k` refutes the general-type generic-point premise.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.UniformBombieriLangBarriers

open MvPolynomial IntermediateField

/-! ## 1. Verbatim predicates from `UniformBombieriLang.lean` -/

/-- Alpöge's `DynamicalSetting.Closed` (`UniformBombieriLang.lean` line 19). -/
def Closed {k : Type*} [Field k] {ι : Type*} (U Z : Set (ι → k)) : Prop :=
  ∃ T : Set (MvPolynomial ι k), Z = {x ∈ U | ∀ A ∈ T, eval x A = 0}

/-- Alpöge's `DynamicalSetting.Irred` (`UniformBombieriLang.lean` line 21). -/
def Irred {k : Type*} [Field k] {ι : Type*} (U Z : Set (ι → k)) : Prop :=
  Closed U Z ∧ Z.Nonempty ∧ ∀ A B : MvPolynomial ι k, (∀ x ∈ Z, eval x (A * B) = 0) →
    (∀ x ∈ Z, eval x A = 0) ∨ ∀ x ∈ Z, eval x B = 0

/-- Alpöge's `BirationalTypes.Regular` (`UniformBombieriLang.lean` line 40). -/
def Regular {k K : Type*} [Field k] [Field K] [Algebra k K]
    {n : ℕ} (D : Fin n → Derivation k K K) (m : ℕ) (g : K) : Prop :=
  ∀ O : ValuationSubring K, IsDiscreteValuationRing O → (∀ c : k, algebraMap k K c ∈ O) →
    ∃ (a : O) (u : Fin n → O), g = a * (Matrix.of fun i j => D i (u j)).det ^ m

/-- Alpöge's `BirationalTypes.GeneralType` (`UniformBombieriLang.lean` line 44). -/
def GeneralType (k K : Type*) [Field k] [Field K] [Algebra k K] : Prop :=
  (⊤ : IntermediateField k K).FG ∧
  ∃ (n : ℕ) (z : Fin n → K) (D : Fin n → Derivation k K K) (m : ℕ) (g : K),
    IsTranscendenceBasis k z ∧ (Matrix.of fun i j => D i (z j)) = 1 ∧
      0 < m ∧ g ≠ 0 ∧ Regular D m g ∧ ∀ i, Regular D m (g * z i)

/-- Alpöge's `UniformBounds.GeneralPosition.CutOutInWeight` (`UniformBombieriLang.lean` line 64). -/
def CutOutInWeight {k : Type*} [Field k] {N : ℕ} (δ : ℕ) (X : Set (Fin N → k)) : Prop :=
  ∃ T : Set (MvPolynomial (Fin N) k), (∀ A ∈ T, A.totalDegree ≤ δ) ∧
    X = {x | ∀ A ∈ T, eval x A = 0}

/-- Alpöge's `UniformBounds.GeneralPosition.Dominates` (`UniformBombieriLang.lean` line 67). -/
def Dominates {k : Type*} [Field k] {N : ℕ} (δ : ℕ) (X : Set (Fin N → k)) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (ξ : Fin N → L)
    (a : Fin δ → MvPolynomial (Fin N) k) (b : MvPolynomial (Fin N) k)
    (W : IntermediateField k L),
    (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) ∧
    (∀ i, (a i).totalDegree ≤ δ) ∧ b.totalDegree ≤ δ ∧
    W = adjoin k (Set.range fun i => aeval ξ (a i) / aeval ξ b) ∧ W ≠ ⊥ ∧ GeneralType k W

/-- Alpöge's `UniformBounds.GeneralPosition.points` (`UniformBombieriLang.lean` line 72). -/
def points {k : Type*} [Field k] {N : ℕ} (K : Set k) (X : Set (Fin N → k)) : Set (Fin N → k) :=
  {x ∈ X | ∀ i, x i ∈ K}

/-! ## 2. Dimension-0 classification and `AlgEquiv` invariance of `GeneralType` -/

/-- `GeneralType k k` holds unconditionally for every field `k` (`n = 0`, `m = 1`, `g = 1`). -/
theorem generalType_self (k : Type*) [Field k] : GeneralType k k := by
  refine ⟨⟨∅, ?_⟩, 0, Fin.elim0, Fin.elim0, 1, 1, ?_, ?_, one_pos, one_ne_zero, ?_, ?_⟩
  · ext x
    simp [IntermediateField.mem_bot]
  · refine ⟨?_, ?_⟩
    · intro p q hpq
      ext m
      have hm : m = 0 := Subsingleton.elim m 0
      subst hm
      have hpe : p = MvPolynomial.C (p.coeff 0) := by
        ext n; rw [Subsingleton.elim n 0, MvPolynomial.coeff_C]; simp
      have hqe : q = MvPolynomial.C (q.coeff 0) := by
        ext n; rw [Subsingleton.elim n 0, MvPolynomial.coeff_C]; simp
      rw [hpe, hqe, MvPolynomial.aeval_C, MvPolynomial.aeval_C, Algebra.algebraMap_self_apply,
        Algebra.algebraMap_self_apply] at hpq
      simpa [MvPolynomial.coeff_C] using hpq
    · intro s hs _
      rw [Set.range_eq_empty]
      symm
      rw [Set.eq_empty_iff_forall_notMem]
      intro x hx
      have htr : Transcendental k (id (⟨x, hx⟩ : s).1) := hs.transcendental ⟨x, hx⟩
      exact htr (isAlgebraic_algebraMap x)
  · ext i; exact i.elim0
  · intro O _ _
    refine ⟨1, Fin.elim0, ?_⟩
    simp [Matrix.det_eq_one_of_card_eq_zero (Fintype.card_fin 0)]
  · intro i; exact i.elim0

/-- `GeneralType k K` is invariant under `k`-algebra equivalence `K ≃ₐ[k] K'`. -/
theorem generalType_of_algEquiv {k K K' : Type*} [Field k] [Field K] [Field K']
    [Algebra k K] [Algebra k K'] (e : K ≃ₐ[k] K') (h : GeneralType k K) :
    GeneralType k K' := by
  classical
  obtain ⟨hfg, n, z, D, m, g, hz, hDz, hm, hg0, hreg, hregz⟩ := h
  have hfg' : (⊤ : IntermediateField k K').FG := by
    obtain ⟨S, hS⟩ := hfg
    refine ⟨S.image e, ?_⟩
    rw [eq_top_iff]
    intro y _
    have hy : e.symm y ∈ adjoin k (S : Set K) := by rw [hS]; trivial
    let L : IntermediateField k K' := adjoin k ((S.image e : Finset K') : Set K')
    have hsub : adjoin k (S : Set K) ≤ L.comap e.toAlgHom := by
      rw [IntermediateField.adjoin_le_iff]
      intro s hs
      change e s ∈ L
      exact IntermediateField.subset_adjoin k _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem e hs))
    have hmem := hsub hy
    change e (e.symm y) ∈ L at hmem
    simpa only [AlgEquiv.apply_symm_apply] using hmem
  let D' : Fin n → Derivation k K' K' := fun i =>
    { toLinearMap := e.toLinearMap.comp ((D i).toLinearMap.comp e.symm.toLinearMap)
      map_one_eq_zero' := by simp
      leibniz' := fun a b => by
        show e (D i (e.symm (a * b))) = a • e (D i (e.symm b)) + b • e (D i (e.symm a))
        rw [map_mul, Derivation.leibniz, map_add]
        simp only [smul_eq_mul, map_mul, AlgEquiv.apply_symm_apply] }
  have hz' : IsTranscendenceBasis k (e ∘ z) := by
    refine ⟨?_, ?_⟩
    · intro p q hpq
      apply hz.1
      have hcomp : ∀ r : MvPolynomial (Fin n) k,
          MvPolynomial.aeval z r = e.symm (MvPolynomial.aeval (e ∘ z) r) := by
        intro r
        induction r using MvPolynomial.induction_on with
        | C c => simp
        | add p q hp hq => simp [hp, hq]
        | mul_X p i hp => simp [hp]
      rw [hcomp p, hcomp q, hpq]
    · intro s hs hsub
      have hsub' : Set.range z ⊆ e.symm '' s := by
        rintro _ ⟨i, rfl⟩
        exact ⟨e (z i), hsub ⟨i, rfl⟩, e.symm_apply_apply _⟩
      have hs' : AlgebraicIndepOn k id (e.symm '' s) := by
        intro p q hpq
        let f : (e.symm '' s : Set K) → s := fun x =>
          ⟨e x.1, by rcases x.2 with ⟨y, hy, hxy⟩; rw [← hxy, e.apply_symm_apply]; exact hy⟩
        have hcomp : ∀ r : MvPolynomial (↑(e.symm '' s)) k,
            MvPolynomial.aeval (fun i : ↑(e.symm '' s) => id i.1) r =
              e.symm (MvPolynomial.aeval (fun j : s => id j.1) (MvPolynomial.rename f r)) := by
          intro r
          rw [MvPolynomial.aeval_rename]
          have h1 : (fun j : s => id j.1) ∘ f = fun i : ↑(e.symm '' s) => e (id i.1) := by
            ext i; simp [f]
          rw [h1]
          have h2 : MvPolynomial.aeval (fun i : ↑(e.symm '' s) => e i.1) r =
              e (MvPolynomial.aeval (fun i : ↑(e.symm '' s) => i.1) r) := by
            induction r using MvPolynomial.induction_on with
            | C c => simp
            | add p q hp hq => simp [hp, hq]
            | mul_X p i hp => simp [hp]
          change MvPolynomial.aeval (fun i : ↑(e.symm '' s) => e (id i.1)) r =
            e (MvPolynomial.aeval (fun i : ↑(e.symm '' s) => id i.1) r) at h2
          rw [h2, e.symm_apply_apply]
        have hinj : Function.Injective f := fun x₁ x₂ hx =>
          Subtype.ext (e.injective (congrArg Subtype.val hx))
        apply MvPolynomial.rename_injective _ hinj
        apply hs
        apply e.symm.injective
        rw [← hcomp p, ← hcomp q]
        exact hpq
      have heq := hz.2 (e.symm '' s) hs' hsub'
      ext y
      constructor
      · rintro ⟨i, rfl⟩; exact hsub ⟨i, rfl⟩
      · intro hy
        have hy' : e.symm y ∈ Set.range z := by rw [heq]; exact ⟨y, hy, rfl⟩
        rcases hy' with ⟨i, hi⟩
        exact ⟨i, by simp [hi]⟩
  have hDz' : Matrix.of (fun i j => D' i ((e ∘ z) j)) = 1 := by
    ext i j
    have h1 := congr_fun (congr_fun hDz i) j
    change e (D i (e.symm (e (z j)))) = (1 : Matrix (Fin n) (Fin n) K') i j
    rw [e.symm_apply_apply]
    simp only [Matrix.of_apply] at h1
    by_cases hij : i = j
    · subst hij; simp [h1]
    · simp only [Matrix.one_apply_ne hij]
      rw [h1, Matrix.one_apply_ne hij, map_zero]
  have hreg' : ∀ {f : K}, Regular D m f → Regular D' m (e f) := by
    intro f hf O' hDVR hO'
    let O : ValuationSubring K := O'.comap e.toAlgHom.toRingHom
    have hDVR_O : IsDiscreteValuationRing O := by
      let eqv : O ≃+* O' :=
        { toFun := fun x => ⟨e x.1, x.2⟩
          invFun := fun y => ⟨e.symm y.1, by
            change e (e.symm y.1) ∈ O'
            rw [e.apply_symm_apply]
            exact y.2⟩
          left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
          right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
          map_mul' := fun x y => Subtype.ext (map_mul e x.1 y.1)
          map_add' := fun x y => Subtype.ext (map_add e x.1 y.1) }
      exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing eqv.symm
    have hO : ∀ c : k, algebraMap k K c ∈ O := fun c => by
      change e (algebraMap k K c) ∈ O'
      rw [e.commutes]
      exact hO' c
    obtain ⟨a, u, hfa⟩ := hf O hDVR_O hO
    refine ⟨⟨e a.1, a.2⟩, fun j => ⟨e (u j).1, (u j).2⟩, ?_⟩
    have hfa' := congrArg e hfa
    rw [map_mul, map_pow] at hfa'
    have hdet : e ((Matrix.of fun i j => D i (u j).1).det) =
        (Matrix.of fun i j => D' i (e (u j).1)).det := by
      rw [AlgEquiv.map_det]
      congr 1
      ext i j
      simp [D']
    rwa [← hdet]
  refine ⟨hfg', n, e ∘ z, D', m, e g, hz', hDz', hm, ?_, hreg' hreg, fun i => ?_⟩
  · simpa using (e.injective.ne hg0)
  · simpa [map_mul] using hreg' (hregz i)

/-! ## 3. All-characteristic rational-curve obstruction (`¬ GeneralType k (RatFunc k)`) -/

section RatFuncObstruction

open Polynomial

/-- `RatFunc.X` is transcendental over `k` for every field `k`. -/
theorem ratFunc_transcendental_X (k : Type*) [Field k] :
    Transcendental k (RatFunc.X : RatFunc k) := by
  have h1 : ∀ p : Polynomial k,
      Polynomial.aeval (RatFunc.X : RatFunc k) p = algebraMap k[X] (RatFunc k) p := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial n a =>
        rw [Polynomial.aeval_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
          map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
        rfl
  intro ⟨p, hp0, hpa⟩
  apply hp0
  rw [h1 p] at hpa
  exact (RatFunc.algebraMap_injective k) (by simpa using hpa)

/-- Any `k`-transcendence basis `z : Fin n → RatFunc k` has `n = 1`. -/
theorem ratFunc_transcendenceBasis_card_eq_one {k : Type*} [Field k] {n : ℕ}
    {z : Fin n → RatFunc k} (hz : IsTranscendenceBasis k z) : n = 1 := by
  by_contra hn
  rcases Nat.lt_trichotomy n 1 with hn0 | hn1 | hn2
  · have hn_eq : n = 0 := by omega
    subst hn_eq
    have htr : AlgebraicIndepOn k id ({(RatFunc.X : RatFunc k)} : Set (RatFunc k)) := by
      intro p q hpq
      let e : ({(RatFunc.X : RatFunc k)} : Set (RatFunc k)) ≃ Unit :=
        { toFun := fun _ => ()
          invFun := fun _ => ⟨RatFunc.X, Set.mem_singleton _⟩
          left_inv := fun ⟨x, hx⟩ => by simp only [Set.mem_singleton_iff] at hx; subst hx; rfl
          right_inv := fun _ => rfl }
      let equivPoly : MvPolynomial ({(RatFunc.X : RatFunc k)} : Set (RatFunc k)) k ≃ₐ[k]
          Polynomial k :=
        (MvPolynomial.renameEquiv k e).trans (MvPolynomial.uniqueAlgEquiv k Unit)
      apply equivPoly.injective
      by_contra hne
      apply ratFunc_transcendental_X k
      refine ⟨equivPoly (p - q), ?_, ?_⟩
      · rw [map_sub]; exact sub_ne_zero.mpr hne
      · have heval : ∀ r : MvPolynomial ({(RatFunc.X : RatFunc k)} : Set (RatFunc k)) k,
            Polynomial.aeval (RatFunc.X : RatFunc k) (equivPoly r) =
              MvPolynomial.aeval (fun i : ({(RatFunc.X : RatFunc k)} : Set (RatFunc k)) => id i.1) r := by
          intro r
          induction r using MvPolynomial.induction_on with
          | C c => simp [equivPoly]
          | add p q hp hq => simp [map_add, hp, hq]
          | mul_X p i hp =>
              obtain ⟨x, hx⟩ := i
              rw [Set.mem_singleton_iff] at hx
              subst hx
              rw [map_mul, map_mul, hp]
              simp [equivPoly]
        rw [heval (p - q), map_sub, hpq, sub_self]
    have heq := hz.2 {RatFunc.X} htr (by simp [Set.range_eq_empty])
    rw [Set.range_eq_empty] at heq
    exact Set.singleton_ne_empty (RatFunc.X : RatFunc k) heq.symm
  · exact hn hn1
  · have h0lt : 0 < n := by omega
    have h1lt : 1 < n := by omega
    let u : RatFunc k := z ⟨0, h0lt⟩
    let v : RatFunc k := z ⟨1, h1lt⟩
    have hu_tr : Transcendental k u := hz.1.transcendental ⟨0, h0lt⟩
    let Ku := IntermediateField.adjoin k ({u} : Set (RatFunc k))
    have hX_alg : IsAlgebraic Ku (RatFunc.X : RatFunc k) := by
      let P : Polynomial Ku := u.num.map (algebraMap k Ku) -
        Polynomial.C ⟨u, IntermediateField.subset_adjoin k _ (Set.mem_singleton u)⟩ *
          u.denom.map (algebraMap k Ku)
      refine ⟨P, ?_, ?_⟩
      · intro hP0
        have hu_mem : u ∈ (⊥ : IntermediateField k (RatFunc k)) := by
          have hq0 : u.denom ≠ 0 := RatFunc.denom_ne_zero u
          obtain ⟨d, hd⟩ : ∃ d : ℕ, u.denom.coeff d ≠ 0 := by
            by_contra hall
            push Not at hall
            exact hq0 (Polynomial.ext fun d => by simpa using hall d)
          have hcoeff := congrArg (fun p : Polynomial Ku => p.coeff d) hP0
          simp only [P, Polynomial.coeff_sub, Polynomial.coeff_map, Polynomial.coeff_C_mul,
            Polynomial.coeff_zero, sub_eq_zero] at hcoeff
          have hval := congrArg Subtype.val hcoeff
          change algebraMap k (RatFunc k) (u.num.coeff d) =
            u * algebraMap k (RatFunc k) (u.denom.coeff d) at hval
          have hc0 : algebraMap k (RatFunc k) (u.denom.coeff d) ≠ 0 := by
            simpa using (algebraMap k (RatFunc k)).injective.ne hd
          have hu_eq : u = algebraMap k (RatFunc k) (u.num.coeff d / u.denom.coeff d) := by
            rw [map_div₀]
            exact eq_div_of_mul_eq hc0 hval.symm
          rw [hu_eq]
          exact IntermediateField.algebraMap_mem _ _
        exact hu_tr (by
          rw [IntermediateField.mem_bot] at hu_mem
          obtain ⟨c, hc⟩ := hu_mem
          rw [← hc]
          exact isAlgebraic_algebraMap c)
      · have hnum : Polynomial.aeval (RatFunc.X : RatFunc k) (u.num.map (algebraMap k Ku)) =
            algebraMap k[X] (RatFunc k) u.num := by
          induction u.num using Polynomial.induction_on' with
          | add p q hp hq => simp [hp, hq]
          | monomial m a =>
              rw [Polynomial.map_monomial, Polynomial.aeval_monomial,
                ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
                RatFunc.algebraMap_C, RatFunc.algebraMap_X]
              rfl
        have hden : Polynomial.aeval (RatFunc.X : RatFunc k) (u.denom.map (algebraMap k Ku)) =
            algebraMap k[X] (RatFunc k) u.denom := by
          induction u.denom using Polynomial.induction_on' with
          | add p q hp hq => simp [hp, hq]
          | monomial m a =>
              rw [Polynomial.map_monomial, Polynomial.aeval_monomial,
                ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
                RatFunc.algebraMap_C, RatFunc.algebraMap_X]
              rfl
        simp only [P, map_sub, map_mul, Polynomial.aeval_C, hnum, hden]
        change algebraMap k[X] (RatFunc k) u.num - u * algebraMap k[X] (RatFunc k) u.denom = 0
        have hdiv : algebraMap k[X] (RatFunc k) u.num / algebraMap k[X] (RatFunc k) u.denom = u :=
          RatFunc.num_div_denom u
        have hden0 : algebraMap k[X] (RatFunc k) u.denom ≠ 0 := by
          simpa using (RatFunc.algebraMap_injective k).ne (RatFunc.denom_ne_zero u)
        have hmul : algebraMap k[X] (RatFunc k) u.num = u * algebraMap k[X] (RatFunc k) u.denom :=
          ((eq_div_iff hden0).mp hdiv.symm).symm
        rw [hmul, sub_self]
    have hv_alg : IsAlgebraic Ku v := by
      have htop : IntermediateField.adjoin Ku ({(RatFunc.X : RatFunc k)} : Set (RatFunc k)) = ⊤ := by
        rw [eq_top_iff]
        intro y _
        rw [← RatFunc.num_div_denom y]
        refine div_mem ?_ ?_
        · induction y.num using Polynomial.induction_on' with
          | add p q hp hq => simpa using add_mem hp hq
          | monomial m a =>
              rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
                RatFunc.algebraMap_C, RatFunc.algebraMap_X]
              exact mul_mem (IntermediateField.algebraMap_mem _ (algebraMap k Ku a))
                (pow_mem (IntermediateField.subset_adjoin Ku _ (Set.mem_singleton _)) m)
        · induction y.denom using Polynomial.induction_on' with
          | add p q hp hq => simpa using add_mem hp hq
          | monomial m a =>
              rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
                RatFunc.algebraMap_C, RatFunc.algebraMap_X]
              exact mul_mem (IntermediateField.algebraMap_mem _ (algebraMap k Ku a))
                (pow_mem (IntermediateField.subset_adjoin Ku _ (Set.mem_singleton _)) m)
      have hfin_adjoin : FiniteDimensional Ku
          (IntermediateField.adjoin Ku ({(RatFunc.X : RatFunc k)} : Set (RatFunc k))) :=
        IntermediateField.adjoin.finiteDimensional hX_alg.isIntegral
      have hfin_top : FiniteDimensional Ku (⊤ : IntermediateField Ku (RatFunc k)) := by
        rw [← htop]; exact hfin_adjoin
      have hfin : FiniteDimensional Ku (RatFunc k) :=
        Module.Finite.equiv (IntermediateField.topEquiv (F := Ku) (E := RatFunc k)).toLinearEquiv
      exact Algebra.IsAlgebraic.isAlgebraic v
    have hv_tr : Transcendental Ku v := by
      intro ⟨Q, hQ0, hQv⟩
      have hmem_rat : ∀ c : Ku, ∃ p q : Polynomial k,
          q ≠ 0 ∧ c.1 = Polynomial.aeval u p / Polynomial.aeval u q := by
        intro c
        have hc : c.1 ∈ IntermediateField.adjoin k ({u} : Set (RatFunc k)) := c.2
        rw [IntermediateField.mem_adjoin_simple_iff] at hc
        rcases hc with ⟨p, q, hce⟩
        by_cases hq0 : q = 0
        · refine ⟨0, 1, one_ne_zero, ?_⟩
          simp [hq0] at hce
          simp [← hce]
        · exact ⟨p, q, hq0, hce⟩
      choose pC qC hqC0 hCeq using hmem_rat
      let R : MvPolynomial (Fin 2) k :=
        ∑ i ∈ Q.support,
          (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k)
            (pC (Q.coeff i) * ∏ j ∈ Q.support.erase i, qC (Q.coeff j))) *
          MvPolynomial.X 1 ^ i
      have hR_eval : MvPolynomial.aeval ![u, v] R = 0 := by
        have hprod_ne : ∀ i ∈ Q.support, Polynomial.aeval u (qC (Q.coeff i)) ≠ 0 := by
          intro i _ h0
          exact hu_tr ⟨qC (Q.coeff i), hqC0 (Q.coeff i), h0⟩
        have hterm : ∀ i ∈ Q.support,
            MvPolynomial.aeval ![u, v]
              ((Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k)
                (pC (Q.coeff i) * ∏ j ∈ Q.support.erase i, qC (Q.coeff j))) *
                MvPolynomial.X 1 ^ i) =
              (∏ j ∈ Q.support, Polynomial.aeval u (qC (Q.coeff j))) *
                ((Q.coeff i).1 * v ^ i) := by
          intro i hi
          rw [map_mul, map_pow, MvPolynomial.aeval_X]
          have hv1 : (![u, v] : Fin 2 → RatFunc k) 1 = v := by simp
          rw [hv1]
          have hpoly : ∀ f : Polynomial k,
              MvPolynomial.aeval ![u, v]
                (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) f) =
                Polynomial.aeval u f := by
            intro f
            induction f using Polynomial.induction_on' with
            | add f₁ f₂ hf₁ hf₂ => simp [hf₁, hf₂]
            | monomial n a => simp [Polynomial.aeval_monomial]
          rw [hpoly, map_mul, map_prod]
          have hD_split : (∏ j ∈ Q.support, Polynomial.aeval u (qC (Q.coeff j))) =
              Polynomial.aeval u (qC (Q.coeff i)) *
                ∏ j ∈ Q.support.erase i, Polynomial.aeval u (qC (Q.coeff j)) :=
            (Finset.mul_prod_erase Q.support (fun j => Polynomial.aeval u (qC (Q.coeff j))) hi).symm
          rw [hD_split, hCeq (Q.coeff i)]
          have hqi := hprod_ne i hi
          field_simp [hqi]
        simp only [R, map_sum]
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
        have hQv' : (∑ i ∈ Q.support, (Q.coeff i).1 * v ^ i) = 0 := by
          simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def] using hQv
        rw [hQv', mul_zero]
      have hR0 : R ≠ 0 := by
        obtain ⟨i₀, hi₀⟩ := Polynomial.support_nonempty.mpr hQ0
        have hi₀_c : Q.coeff i₀ ≠ 0 := Polynomial.mem_support_iff.mp hi₀
        have hp₀_ne : pC (Q.coeff i₀) ≠ 0 := by
          intro hp0
          apply hi₀_c
          apply Subtype.ext
          have := hCeq (Q.coeff i₀)
          rw [hp0, map_zero, zero_div] at this
          exact this
        let F₀ : Polynomial k := pC (Q.coeff i₀) * ∏ j ∈ Q.support.erase i₀, qC (Q.coeff j)
        have hF₀_ne : F₀ ≠ 0 := by
          apply mul_ne_zero hp₀_ne
          exact Finset.prod_ne_zero_iff.mpr fun j _ => hqC0 (Q.coeff j)
        obtain ⟨d, hd⟩ : ∃ d : ℕ, F₀.coeff d ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hF₀_ne (Polynomial.ext fun d => by simpa using hall d)
        intro hR0
        have hcoeff := congrArg (fun r : MvPolynomial (Fin 2) k =>
          r.coeff (Finsupp.single 0 d + Finsupp.single 1 i₀)) hR0
        rw [AddMonoidAlgebra.coeff_zero] at hcoeff
        have hpoly_coeff : ∀ (f : Polynomial k) (j : ℕ),
            ((Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) f) *
              MvPolynomial.X 1 ^ j).coeff (Finsupp.single 0 d + Finsupp.single 1 i₀) =
              if j = i₀ then f.coeff d else 0 := by
          intro f j
          induction f using Polynomial.induction_on' with
          | add f₁ f₂ hf₁ hf₂ =>
              simp only [map_add, add_mul]
              rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
              rw [hf₁, hf₂]
              split_ifs <;> simp
          | monomial n a =>
              rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
                MvPolynomial.C_mul_X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
                MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial,
                Polynomial.coeff_monomial]
              have hiff : Finsupp.single (0 : Fin 2) n + Finsupp.single 1 j =
                  Finsupp.single 0 d + Finsupp.single 1 i₀ ↔ n = d ∧ j = i₀ := by
                constructor
                · intro heq
                  have h0 := congrArg (fun s : Fin 2 →₀ ℕ => s 0) heq
                  have h1 := congrArg (fun s : Fin 2 →₀ ℕ => s 1) heq
                  simp only [Finsupp.add_apply, Finsupp.single_apply] at h0 h1
                  exact ⟨by simpa using h0, by simpa using h1⟩
                · rintro ⟨rfl, rfl⟩; rfl
              by_cases hj : j = i₀
              · subst hj
                simp only [ite_true]
                by_cases hnd : n = d
                · subst hnd; simp
                · have hne : Finsupp.single (0 : Fin 2) n + Finsupp.single 1 j ≠
                      Finsupp.single 0 d + Finsupp.single 1 j := fun h => hnd (hiff.mp h).1
                  simp [hnd, hne]
              · simp only [hj, ite_false]
                have hne : Finsupp.single (0 : Fin 2) n + Finsupp.single 1 j ≠
                    Finsupp.single 0 d + Finsupp.single 1 i₀ := fun h => hj (hiff.mp h).2
                simp [hne]
        have hsum_coeff : R.coeff (Finsupp.single 0 d + Finsupp.single 1 i₀) = F₀.coeff d := by
          dsimp [R]
          rw [MvPolynomial.coeff_sum]
          rw [Finset.sum_eq_single i₀]
          · rw [hpoly_coeff F₀ i₀]; simp
          · intro j _ hne
            rw [hpoly_coeff _ j]; simp [hne]
          · intro hi₀'; exact absurd hi₀ hi₀'
        rw [hsum_coeff] at hcoeff
        exact hd (by simpa using hcoeff)
      let ι : Fin 2 → Fin n := ![⟨0, h0lt⟩, ⟨1, h1lt⟩]
      have hinj : Function.Injective ι := by
        intro a b hab
        fin_cases a <;> fin_cases b
        · rfl
        · exact absurd (congrArg Fin.val hab) (by simp [ι])
        · exact absurd (congrArg Fin.val hab) (by simp [ι])
        · rfl
      have hzero : MvPolynomial.aeval z (MvPolynomial.rename ι R) = 0 := by
        rw [MvPolynomial.aeval_rename]
        have hcomp : z ∘ ι = ![u, v] := by
          ext i; fin_cases i <;> rfl
        rw [hcomp, hR_eval]
      have hren := MvPolynomial.rename_injective (R := k) ι hinj
      exact hR0 (hren (hz.1 (hzero.trans (map_zero _).symm)))
    exact hv_tr hv_alg


/-! ## 4. Formal rational-function derivative `derivRatFunc` -/

section DerivRatFunc

open Polynomial

/-- Formal derivative on `RatFunc k`, defined via `RatFunc.num` and `RatFunc.denom`. -/
noncomputable def derivRatFunc {k : Type*} [Field k] (f : RatFunc k) : RatFunc k :=
  (algebraMap k[X] (RatFunc k) f.num.derivative * algebraMap k[X] (RatFunc k) f.denom -
    algebraMap k[X] (RatFunc k) f.num * algebraMap k[X] (RatFunc k) f.denom.derivative) /
    (algebraMap k[X] (RatFunc k) f.denom) ^ 2

theorem derivRatFunc_div {k : Type*} [Field k] (p q : k[X]) (hq : q ≠ 0) :
    derivRatFunc (algebraMap k[X] (RatFunc k) p / algebraMap k[X] (RatFunc k) q) =
      (algebraMap k[X] (RatFunc k) p.derivative * algebraMap k[X] (RatFunc k) q -
        algebraMap k[X] (RatFunc k) p * algebraMap k[X] (RatFunc k) q.derivative) /
        (algebraMap k[X] (RatFunc k) q) ^ 2 := by
  let f : RatFunc k := algebraMap k[X] (RatFunc k) p / algebraMap k[X] (RatFunc k) q
  have hq' : algebraMap k[X] (RatFunc k) q ≠ 0 := RatFunc.algebraMap_ne_zero hq
  have hd' : algebraMap k[X] (RatFunc k) f.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero f)
  have hfg : algebraMap k[X] (RatFunc k) p / algebraMap k[X] (RatFunc k) q =
      algebraMap k[X] (RatFunc k) f.num / algebraMap k[X] (RatFunc k) f.denom := by
    change f = _
    exact (RatFunc.num_div_denom f).symm
  have hcross : p * f.denom = f.num * q := by
    apply RatFunc.algebraMap_injective k
    have h := (div_eq_div_iff hq' hd').mp hfg
    simpa [map_mul] using h
  have hderiv := congrArg Polynomial.derivative hcross
  simp only [Polynomial.derivative_mul] at hderiv
  have hderiv_map := congrArg (algebraMap k[X] (RatFunc k)) hderiv
  simp only [map_add, map_mul] at hderiv_map
  have hcross_map := congrArg (algebraMap k[X] (RatFunc k)) hcross
  simp only [map_mul] at hcross_map
  dsimp [derivRatFunc]
  change (algebraMap k[X] (RatFunc k) f.num.derivative * algebraMap k[X] (RatFunc k) f.denom -
    algebraMap k[X] (RatFunc k) f.num * algebraMap k[X] (RatFunc k) f.denom.derivative) /
    (algebraMap k[X] (RatFunc k) f.denom) ^ 2 = _
  rw [div_eq_div_iff (pow_ne_zero 2 hd') (pow_ne_zero 2 hq')]
  linear_combination
    -(algebraMap k[X] (RatFunc k) q) * (algebraMap k[X] (RatFunc k) f.denom) * hderiv_map +
    (algebraMap k[X] (RatFunc k) q.derivative * algebraMap k[X] (RatFunc k) f.denom +
      algebraMap k[X] (RatFunc k) f.denom.derivative * algebraMap k[X] (RatFunc k) q) * hcross_map

theorem derivRatFunc_algebraMap {k : Type*} [Field k] (p : k[X]) :
    derivRatFunc (algebraMap k[X] (RatFunc k) p) =
      algebraMap k[X] (RatFunc k) p.derivative := by
  have h := derivRatFunc_div p 1 one_ne_zero
  simpa using h

theorem derivRatFunc_C {k : Type*} [Field k] (c : k) :
    derivRatFunc (RatFunc.C c) = 0 := by
  rw [← RatFunc.algebraMap_C]
  simpa using derivRatFunc_algebraMap (Polynomial.C c)

theorem derivRatFunc_X {k : Type*} [Field k] :
    derivRatFunc (RatFunc.X : RatFunc k) = 1 := by
  rw [← RatFunc.algebraMap_X]
  simpa using derivRatFunc_algebraMap (Polynomial.X : k[X])

theorem derivRatFunc_add {k : Type*} [Field k] (f g : RatFunc k) :
    derivRatFunc (f + g) = derivRatFunc f + derivRatFunc g := by
  have hf := RatFunc.num_div_denom f
  have hg := RatFunc.num_div_denom g
  have hdf : f.denom ≠ 0 := RatFunc.denom_ne_zero f
  have hdg : g.denom ≠ 0 := RatFunc.denom_ne_zero g
  have hdf' : algebraMap k[X] (RatFunc k) f.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero hdf
  have hdg' : algebraMap k[X] (RatFunc k) g.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero hdg
  have hfg : f + g =
      algebraMap k[X] (RatFunc k) (f.num * g.denom + g.num * f.denom) /
        algebraMap k[X] (RatFunc k) (f.denom * g.denom) := by
    conv_lhs => rw [← hf, ← hg]
    simp only [map_add, map_mul]
    field_simp [hdf', hdg']
  rw [hfg, derivRatFunc_div _ _ (mul_ne_zero hdf hdg)]
  conv_rhs =>
    rw [← hf, ← hg, derivRatFunc_div _ _ hdf, derivRatFunc_div _ _ hdg]
  simp only [Polynomial.derivative_mul, map_add, map_mul]
  field_simp [hdf', hdg']
  ring

theorem derivRatFunc_mul {k : Type*} [Field k] (f g : RatFunc k) :
    derivRatFunc (f * g) = derivRatFunc f * g + f * derivRatFunc g := by
  have hf := RatFunc.num_div_denom f
  have hg := RatFunc.num_div_denom g
  have hdf : f.denom ≠ 0 := RatFunc.denom_ne_zero f
  have hdg : g.denom ≠ 0 := RatFunc.denom_ne_zero g
  have hdf' : algebraMap k[X] (RatFunc k) f.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero hdf
  have hdg' : algebraMap k[X] (RatFunc k) g.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero hdg
  have hfg : f * g =
      algebraMap k[X] (RatFunc k) (f.num * g.num) /
        algebraMap k[X] (RatFunc k) (f.denom * g.denom) := by
    conv_lhs => rw [← hf, ← hg]
    simp only [map_mul]
    field_simp [hdf', hdg']
  rw [hfg, derivRatFunc_div _ _ (mul_ne_zero hdf hdg)]
  conv_rhs =>
    rw [← hf, ← hg, derivRatFunc_div _ _ hdf, derivRatFunc_div _ _ hdg]
  simp only [Polynomial.derivative_mul, map_add, map_mul]
  field_simp [hdf', hdg']
  ring

/-- Any `k`-derivation on `RatFunc k` is a scalar multiple of `derivRatFunc`. -/
theorem derivation_eq_derivRatFunc_mul {k : Type*} [Field k]
    (D : Derivation k (RatFunc k) (RatFunc k)) (f : RatFunc k) :
    D f = derivRatFunc f * D RatFunc.X := by
  have hpoly : ∀ p : k[X],
      D (algebraMap k[X] (RatFunc k) p) =
        algebraMap k[X] (RatFunc k) p.derivative * D RatFunc.X := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
        simp only [map_add, hp₁, hp₂, add_mul]
    | monomial n a =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, D.leibniz, map_pow,
          Polynomial.derivative_C_mul_X_pow]
        have hC : algebraMap k[X] (RatFunc k) (Polynomial.C a) = algebraMap k (RatFunc k) a := by
          rw [RatFunc.algebraMap_C]
          rfl
        have hX : algebraMap k[X] (RatFunc k) Polynomial.X = RatFunc.X := RatFunc.algebraMap_X
        have hDpow : ∀ m : ℕ, D (RatFunc.X ^ m) = (m : RatFunc k) * RatFunc.X ^ (m - 1) * D RatFunc.X := by
          intro m
          induction m with
          | zero => simp [D.map_one_eq_zero]
          | succ m ih =>
              rw [pow_succ, D.leibniz, ih]
              simp only [smul_eq_mul, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
              cases m with
              | zero => simp
              | succ m =>
                  rw [Nat.add_sub_cancel m 1, pow_succ]
                  ring
        rw [hC, D.map_algebraMap, smul_zero, add_zero, hX, hDpow n]
        simp only [map_mul, map_natCast, map_pow, smul_eq_mul, hC, hX]
        ring
  have hf := RatFunc.num_div_denom f
  have hdf : f.denom ≠ 0 := RatFunc.denom_ne_zero f
  have hdf' : algebraMap k[X] (RatFunc k) f.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero hdf
  have hmul : algebraMap k[X] (RatFunc k) f.num = f * algebraMap k[X] (RatFunc k) f.denom :=
    (div_eq_iff hdf').mp hf
  have hD := congrArg D hmul
  rw [D.leibniz, hpoly f.num, hpoly f.denom] at hD
  simp only [smul_eq_mul] at hD
  have hderiv_f : derivRatFunc f =
      (algebraMap k[X] (RatFunc k) f.num.derivative * algebraMap k[X] (RatFunc k) f.denom -
        algebraMap k[X] (RatFunc k) f.num * algebraMap k[X] (RatFunc k) f.denom.derivative) /
        (algebraMap k[X] (RatFunc k) f.denom) ^ 2 := by
    conv_lhs => rw [← hf]
    exact derivRatFunc_div _ _ hdf
  rw [hderiv_f]
  field_simp [hdf']
  linear_combination -(algebraMap k[X] (RatFunc k) f.denom) * hD +
    (algebraMap k[X] (RatFunc k) f.denom.derivative * D RatFunc.X) * hmul

end DerivRatFunc


/-! ## 5. DVRs and valuation bounds on `RatFunc k` -/

section Valuations

open Polynomial IsDedekindDomain
open scoped Classical

/-- Any `ℤᵐ⁰`-valued valuation with a nontrivial value yields a discrete valuation ring. -/
theorem isDiscreteValuationRing_of_int_valuation {K : Type*} [Field K]
    (v : Valuation K (WithZero (Multiplicative ℤ))) (hx : ∃ x : K, v x ≠ 0 ∧ v x ≠ 1) :
    IsDiscreteValuationRing v.valuationSubring := by
  obtain ⟨x, hx0, hx1⟩ := hx
  have hmem : Units.mk0 (v x) hx0 ∈ v.valueGroup := by
    rw [MonoidWithZeroHom.mem_valueGroup_iff_of_comm]
    exact ⟨1, by simp, x, by simp⟩
  have hnt : Nontrivial v.valueGroup := by
    refine ⟨⟨⟨Units.mk0 (v x) hx0, hmem⟩, 1, ?_⟩⟩
    intro heq
    apply hx1
    have := congrArg (fun u : v.valueGroup => ((u : (WithZero (Multiplicative ℤ))ˣ) : WithZero (Multiplicative ℤ))) heq
    simpa using this
  exact Valuation.valuationSubring_isDiscreteValuationRing v

/-- Any `u : RatFunc k` can be written as `p / q` with `q ≠ 0` and `IsCoprime p q`. -/
theorem ratFunc_exists_coprime_num_denom {k : Type*} [Field k] (u : RatFunc k) :
    ∃ p q : k[X], q ≠ 0 ∧ IsCoprime p q ∧
      u = algebraMap k[X] (RatFunc k) p / algebraMap k[X] (RatFunc k) q := by
  let d := EuclideanDomain.gcd u.num u.denom
  have hdu : d ∣ u.num := EuclideanDomain.gcd_dvd_left u.num u.denom
  have hdv : d ∣ u.denom := EuclideanDomain.gcd_dvd_right u.num u.denom
  have hd0 : d ≠ 0 := by
    intro h0
    rw [h0, zero_dvd_iff] at hdv
    exact RatFunc.denom_ne_zero u hdv
  rcases hdu with ⟨p, hp⟩
  rcases hdv with ⟨q, hq⟩
  have hq0 : q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hq
    exact RatFunc.denom_ne_zero u hq
  have hcop : IsCoprime p q := by
    refine ⟨EuclideanDomain.gcdA u.num u.denom, EuclideanDomain.gcdB u.num u.denom, ?_⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab u.num u.denom
    apply mul_left_cancel₀ hd0
    calc d * (EuclideanDomain.gcdA u.num u.denom * p + EuclideanDomain.gcdB u.num u.denom * q)
        = (d * p) * EuclideanDomain.gcdA u.num u.denom +
            (d * q) * EuclideanDomain.gcdB u.num u.denom := by ring
      _ = u.num * EuclideanDomain.gcdA u.num u.denom +
            u.denom * EuclideanDomain.gcdB u.num u.denom := by rw [← hp, ← hq]
      _ = d := hbez.symm
      _ = d * 1 := (mul_one d).symm
  refine ⟨p, q, hq0, hcop, ?_⟩
  have hd' : algebraMap k[X] (RatFunc k) d ≠ 0 := RatFunc.algebraMap_ne_zero hd0
  have hq' : algebraMap k[X] (RatFunc k) q ≠ 0 := RatFunc.algebraMap_ne_zero hq0
  rw [← RatFunc.num_div_denom u, hp, hq, map_mul, map_mul]
  field_simp [hd', hq']

/-- On `O_∞`, `derivRatFunc` strictly decreases the valuation at `∞`. -/
theorem inftyValuation_derivRatFunc_lt_one {k : Type*} [Field k] (u : RatFunc k)
    (hu : u ∈ (RatFunc.inftyValuation k).valuationSubring) :
    RatFunc.inftyValuation k (derivRatFunc u) < 1 := by
  have hu_le : RatFunc.inftyValuation k u ≤ 1 := hu
  set p := u.num
  set q := u.denom
  have hq0 : q ≠ 0 := RatFunc.denom_ne_zero u
  have hderiv : derivRatFunc u =
      algebraMap k[X] (RatFunc k) (p.derivative * q - p * q.derivative) /
        algebraMap k[X] (RatFunc k) (q ^ 2) := by
    conv_lhs => rw [← RatFunc.num_div_denom u]
    rw [derivRatFunc_div p q hq0, map_pow, map_sub, map_mul, map_mul]
  rw [hderiv]
  set r : k[X] := p.derivative * q - p * q.derivative
  by_cases hr0 : r = 0
  · simp [hr0]
  have hp0 : p ≠ 0 := by
    intro hp0
    apply hr0
    simp [r, hp0]
  have hu0 : u ≠ 0 := by
    intro h0
    apply hp0
    simp [p, h0]
  have hdeg_le : p.natDegree ≤ q.natDegree := by
    rw [RatFunc.inftyValuation_apply, RatFunc.inftyValuation_of_nonzero k hu0] at hu_le
    have hint : u.intDegree ≤ 0 := WithZero.exp_le_exp.mp (by simpa using hu_le)
    rw [← RatFunc.num_div_denom u,
      RatFunc.intDegree_div (RatFunc.algebraMap_ne_zero hp0) (RatFunc.algebraMap_ne_zero hq0),
      RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial] at hint
    omega
  have hq_pos : 0 < q.natDegree := by
    by_contra h0
    have hqdeg : q.natDegree = 0 := by omega
    have hpdeg : p.natDegree = 0 := by omega
    apply hr0
    dsimp [r]
    rw [Polynomial.eq_C_of_natDegree_eq_zero hqdeg, Polynomial.eq_C_of_natDegree_eq_zero hpdeg]
    simp
  have hdeg1 : (p.derivative * q).natDegree < 2 * q.natDegree := by
    by_cases hp' : p.derivative = 0
    · simp [hp']; omega
    · calc (p.derivative * q).natDegree
          ≤ p.derivative.natDegree + q.natDegree := Polynomial.natDegree_mul_le
        _ ≤ (p.natDegree - 1) + q.natDegree := by
            have := Polynomial.natDegree_derivative_le p
            omega
        _ < q.natDegree + q.natDegree := by
            have hp_pos : 0 < p.natDegree := by
              by_contra h0
              have hpdeg0 : p.natDegree = 0 := by omega
              exact hp' (by rw [Polynomial.eq_C_of_natDegree_eq_zero hpdeg0, Polynomial.derivative_C])
            omega
        _ = 2 * q.natDegree := by ring
  have hdeg2 : (p * q.derivative).natDegree < 2 * q.natDegree := by
    by_cases hq' : q.derivative = 0
    · simp [hq']; omega
    · have hmul := Polynomial.natDegree_mul_le (p := p) (q := q.derivative)
      have hder := Polynomial.natDegree_derivative_le q
      omega
  have hdegr : r.natDegree < (q ^ 2).natDegree := by
    have hq2 : (q ^ 2).natDegree = 2 * q.natDegree := Polynomial.natDegree_pow q 2
    rw [hq2]
    exact lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt hdeg1 hdeg2)
  have hr' : algebraMap k[X] (RatFunc k) r ≠ 0 := RatFunc.algebraMap_ne_zero hr0
  have hq2' : algebraMap k[X] (RatFunc k) (q ^ 2) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (pow_ne_zero 2 hq0)
  rw [map_div₀, RatFunc.inftyValuation_apply, RatFunc.inftyValuation_apply,
    RatFunc.inftyValuation.polynomial k hr0,
    RatFunc.inftyValuation.polynomial k (pow_ne_zero 2 hq0)]
  rw [← WithZero.exp_sub]
  change WithZero.exp ((r.natDegree : ℤ) - ((q ^ 2).natDegree : ℤ)) < WithZero.exp 0
  rw [WithZero.exp_lt_exp]
  omega

/-- At every finite place `v : HeightOneSpectrum k[X]`, `derivRatFunc` preserves `O_v`. -/
theorem heightOne_valuation_derivRatFunc_le_one {k : Type*} [Field k]
    (v : HeightOneSpectrum k[X]) (u : RatFunc k)
    (hu : u ∈ (v.valuation (RatFunc k)).valuationSubring) :
    v.valuation (RatFunc k) (derivRatFunc u) ≤ 1 := by
  have hu_le : v.valuation (RatFunc k) u ≤ 1 := hu
  obtain ⟨p, q, hq0, hcop, hu_eq⟩ := ratFunc_exists_coprime_num_denom u
  have hq_val : v.intValuation q = 1 := by
    by_contra hne
    have hlt : v.intValuation q < 1 := lt_of_le_of_ne (v.intValuation_le_one q) hne
    have hq_mem : q ∈ v.asIdeal := (v.intValuation_lt_one_iff_mem q).mp hlt
    have hp_not_mem : p ∉ v.asIdeal := by
      intro hp_mem
      obtain ⟨a, b, hab⟩ := hcop
      have h1 : (1 : k[X]) ∈ v.asIdeal := by
        rw [← hab]
        exact v.asIdeal.add_mem (v.asIdeal.mul_mem_left a hp_mem) (v.asIdeal.mul_mem_left b hq_mem)
      exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
    have hp_val : v.intValuation p = 1 := by
      by_contra hpne
      exact hp_not_mem ((v.intValuation_lt_one_iff_mem p).mp
        (lt_of_le_of_ne (v.intValuation_le_one p) hpne))
    have hdiv_gt : 1 < v.valuation (RatFunc k) u := by
      rw [hu_eq, map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
        HeightOneSpectrum.valuation_of_algebraMap, hp_val, one_div]
      have hq0_val : v.intValuation q ≠ 0 := v.intValuation_ne_zero' ⟨q, mem_nonZeroDivisors_of_ne_zero hq0⟩
      exact one_lt_inv₀ (zero_lt_iff.mpr hq0_val) |>.mpr hlt
    exact not_lt_of_ge hu_le hdiv_gt
  rw [hu_eq, derivRatFunc_div p q hq0, ← map_pow, ← map_mul, ← map_mul, ← map_sub]
  rw [map_div₀, HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
    map_pow, hq_val, one_pow, div_one]
  exact v.intValuation_le_one _

/-- Product-formula obstruction: no nonzero `h : RatFunc k` has `|h|_∞ < 1` and `|h|_v ≤ 1`
at all finite places `v`. -/
theorem ratFunc_ne_zero_bounded_everywhere_absurd {k : Type*} [Field k] (h : RatFunc k)
    (hh0 : h ≠ 0) (hinf : RatFunc.inftyValuation k h < 1)
    (hfin : ∀ v : HeightOneSpectrum k[X], v.valuation (RatFunc k) h ≤ 1) : False := by
  obtain ⟨p, q, hq0, hcop, hh_eq⟩ := ratFunc_exists_coprime_num_denom h
  have hp0 : p ≠ 0 := by
    intro hp0
    apply hh0
    rw [hh_eq, hp0, map_zero, zero_div]
  have hq_unit : IsUnit q := by
    by_contra hnu
    obtain ⟨ϖ, hϖ_irr, hϖ_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hq0
    let P : Ideal k[X] := Ideal.span {ϖ}
    have hP_prime : P.IsPrime :=
      (Ideal.span_singleton_prime hϖ_irr.ne_zero).mpr hϖ_irr.prime
    have hP_ne_bot : P ≠ ⊥ := by
      intro hbot
      have hmem : ϖ ∈ (⊥ : Ideal k[X]) := hbot ▸ Ideal.subset_span (Set.mem_singleton ϖ)
      exact hϖ_irr.ne_zero (Ideal.mem_bot.mp hmem)
    let v : HeightOneSpectrum k[X] := ⟨P, hP_prime, hP_ne_bot⟩
    have hq_mem : q ∈ v.asIdeal := Ideal.mem_span_singleton.mpr hϖ_dvd
    have hq_lt : v.intValuation q < 1 := (v.intValuation_lt_one_iff_mem q).mpr hq_mem
    have hp_not_mem : p ∉ v.asIdeal := by
      intro hp_mem
      obtain ⟨a, b, hab⟩ := hcop
      have h1 : (1 : k[X]) ∈ v.asIdeal := by
        rw [← hab]
        exact v.asIdeal.add_mem (v.asIdeal.mul_mem_left a hp_mem) (v.asIdeal.mul_mem_left b hq_mem)
      exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
    have hp_val : v.intValuation p = 1 := by
      by_contra hpne
      exact hp_not_mem ((v.intValuation_lt_one_iff_mem p).mp
        (lt_of_le_of_ne (v.intValuation_le_one p) hpne))
    have hval_gt : 1 < v.valuation (RatFunc k) h := by
      rw [hh_eq, map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
        HeightOneSpectrum.valuation_of_algebraMap, hp_val, one_div]
      have hq0_val : v.intValuation q ≠ 0 :=
        v.intValuation_ne_zero' ⟨q, mem_nonZeroDivisors_of_ne_zero hq0⟩
      exact (one_lt_inv₀ (zero_lt_iff.mpr hq0_val)).mpr hq_lt
    exact not_lt_of_ge (hfin v) hval_gt
  have hq_deg : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hq_unit
  rw [RatFunc.inftyValuation_apply, RatFunc.inftyValuation_of_nonzero k hh0] at hinf
  have hint_lt : h.intDegree < 0 := WithZero.exp_lt_exp.mp (by simpa using hinf)
  rw [hh_eq, RatFunc.intDegree_div (RatFunc.algebraMap_ne_zero hp0) (RatFunc.algebraMap_ne_zero hq0),
    RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial] at hint_lt
  omega

end Valuations


/-! ## 6. Unconditional obstruction `¬ GeneralType k (RatFunc k)` in all characteristics -/

section Obstructions

open Polynomial IsDedekindDomain
open scoped Classical

/-- In **every** characteristic, the rational function field `k(X)` is never of general type. -/
theorem not_generalType_ratFunc (k : Type*) [Field k] : ¬ GeneralType k (RatFunc k) := by
  rintro ⟨_, n, z, D, m, g, hz, hDz, hm, hg0, hreg, _⟩
  have hn : n = 1 := ratFunc_transcendenceBasis_card_eq_one hz
  subst hn
  let D₀ : Derivation k (RatFunc k) (RatFunc k) := D 0
  have hD0_z : D₀ (z 0) = 1 := by
    have h := congrFun (congrFun hDz 0) 0
    simpa [D₀] using h
  have hdX : D₀ RatFunc.X ≠ 0 := by
    intro h0
    rw [derivation_eq_derivRatFunc_mul D₀ (z 0), h0, mul_zero] at hD0_z
    exact zero_ne_one hD0_z
  let h : RatFunc k := g / (D₀ RatFunc.X) ^ m
  have hh0 : h ≠ 0 := div_ne_zero hg0 (pow_ne_zero m hdX)
  have hinf : RatFunc.inftyValuation k h < 1 := by
    let O := (RatFunc.inftyValuation k).valuationSubring
    have hDVR : IsDiscreteValuationRing O :=
      isDiscreteValuationRing_of_int_valuation (RatFunc.inftyValuation k)
        ⟨RatFunc.X, by simp, by simp⟩
    have hconst : ∀ c : k, algebraMap k (RatFunc k) c ∈ O := by
      intro c
      change RatFunc.inftyValuation k (algebraMap k (RatFunc k) c) ≤ 1
      by_cases hc : c = 0
      · simp [hc]
      · have hC : algebraMap k (RatFunc k) c = RatFunc.C c := rfl
        rw [hC, RatFunc.inftyValuation.C k hc]
    obtain ⟨a, u, hgu⟩ := hreg O hDVR hconst
    have hdet : (Matrix.of fun i j : Fin 1 => D i (u j).1).det =
        derivRatFunc (u 0).1 * D₀ RatFunc.X := by
      rw [Matrix.det_fin_one]
      exact derivation_eq_derivRatFunc_mul D₀ (u 0).1
    have h_eq : h = a.1 * (derivRatFunc (u 0).1) ^ m := by
      dsimp [h]
      rw [hgu, hdet, mul_pow]
      field_simp [pow_ne_zero m hdX]
    rw [h_eq, map_mul, map_pow]
    have ha_le : RatFunc.inftyValuation k a.1 ≤ 1 := a.2
    have hdu_lt : RatFunc.inftyValuation k (derivRatFunc (u 0).1) < 1 :=
      inftyValuation_derivRatFunc_lt_one (u 0).1 (u 0).2
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    have hpow_le : (RatFunc.inftyValuation k (derivRatFunc (u 0).1)) ^ m' ≤ 1 :=
      pow_le_one' hdu_lt.le m'
    calc RatFunc.inftyValuation k a.1 * (RatFunc.inftyValuation k (derivRatFunc (u 0).1)) ^ (m' + 1)
        = (RatFunc.inftyValuation k a.1 * (RatFunc.inftyValuation k (derivRatFunc (u 0).1)) ^ m') *
            RatFunc.inftyValuation k (derivRatFunc (u 0).1) := by rw [pow_succ, mul_assoc]
      _ ≤ 1 * RatFunc.inftyValuation k (derivRatFunc (u 0).1) := by
          gcongr
          exact mul_le_one' ha_le hpow_le
      _ = RatFunc.inftyValuation k (derivRatFunc (u 0).1) := one_mul _
      _ < 1 := hdu_lt
  have hfin : ∀ v : HeightOneSpectrum k[X], v.valuation (RatFunc k) h ≤ 1 := by
    intro v
    let O := (v.valuation (RatFunc k)).valuationSubring
    have hDVR : IsDiscreteValuationRing O := by
      obtain ⟨ϖ, hϖ_mem, hϖ0⟩ := (Submodule.ne_bot_iff v.asIdeal).mp v.ne_bot
      refine isDiscreteValuationRing_of_int_valuation (v.valuation (RatFunc k))
        ⟨algebraMap k[X] (RatFunc k) ϖ, ?_, ?_⟩
      · rw [HeightOneSpectrum.valuation_of_algebraMap]
        exact v.intValuation_ne_zero' ⟨ϖ, mem_nonZeroDivisors_of_ne_zero hϖ0⟩
      · rw [HeightOneSpectrum.valuation_of_algebraMap]
        exact ((v.intValuation_lt_one_iff_mem ϖ).mpr hϖ_mem).ne
    have hconst : ∀ c : k, algebraMap k (RatFunc k) c ∈ O := by
      intro c
      change v.valuation (RatFunc k) (algebraMap k (RatFunc k) c) ≤ 1
      have hC : algebraMap k (RatFunc k) c = algebraMap k[X] (RatFunc k) (Polynomial.C c) := by
        rw [RatFunc.algebraMap_C]
        rfl
      rw [hC, HeightOneSpectrum.valuation_of_algebraMap]
      exact v.intValuation_le_one _
    obtain ⟨a, u, hgu⟩ := hreg O hDVR hconst
    have hdet : (Matrix.of fun i j : Fin 1 => D i (u j).1).det =
        derivRatFunc (u 0).1 * D₀ RatFunc.X := by
      rw [Matrix.det_fin_one]
      exact derivation_eq_derivRatFunc_mul D₀ (u 0).1
    have h_eq : h = a.1 * (derivRatFunc (u 0).1) ^ m := by
      dsimp [h]
      rw [hgu, hdet, mul_pow]
      field_simp [pow_ne_zero m hdX]
    rw [h_eq, map_mul, map_pow]
    have ha_le : v.valuation (RatFunc k) a.1 ≤ 1 := a.2
    have hdu_le : v.valuation (RatFunc k) (derivRatFunc (u 0).1) ≤ 1 :=
      heightOne_valuation_derivRatFunc_le_one v (u 0).1 (u 0).2
    exact mul_le_one' ha_le (pow_le_one' hdu_le m)
  exact ratFunc_ne_zero_bounded_everywhere_absurd h hh0 hinf hfin

/-- **All-Characteristic Lüroth Subfield Obstruction**:
for **every** field `k` (arbitrary characteristic) and every non-trivial intermediate field
`W : IntermediateField k (RatFunc k)` (`W ≠ ⊥`), `¬ GeneralType k W`. -/
theorem not_generalType_intermediateField_ratFunc {k : Type*} [Field k]
    (W : IntermediateField k (RatFunc k)) (hW : W ≠ ⊥) :
    ¬ GeneralType k W := by
  intro hgt
  exact not_generalType_ratFunc k (generalType_of_algEquiv (RatFunc.Luroth.algEquiv hW).symm hgt)

/-- For any field `k`, any extension `L / k`, any `t : L` transcendental over `k`, and any
non-trivial intermediate field `W : IntermediateField k L` with `W ≤ adjoin k {t}` and `W ≠ ⊥`,
`¬ GeneralType k W`. -/
theorem not_generalType_of_le_adjoin_transcendental {k L : Type*} [Field k] [Field L]
    [Algebra k L] {t : L} (ht : Transcendental k t)
    (W : IntermediateField k L) (hW_le : W ≤ IntermediateField.adjoin k ({t} : Set L))
    (hW_ne : W ≠ ⊥) :
    ¬ GeneralType k W := by
  let e : RatFunc k ≃ₐ[k] IntermediateField.adjoin k ({t} : Set L) :=
    RatFunc.algEquivOfTranscendental t ht
  let W₁ : IntermediateField k (IntermediateField.adjoin k ({t} : Set L)) :=
    W.comap (IntermediateField.adjoin k ({t} : Set L)).val
  let W₀ : IntermediateField k (RatFunc k) := W₁.map e.symm.toAlgHom
  have hφ_mem : ∀ w : W, e.symm ⟨w.1, hW_le w.2⟩ ∈ W₀ := by
    intro w
    refine ⟨⟨w.1, hW_le w.2⟩, w.2, rfl⟩
  let φ : W ≃ₐ[k] W₀ :=
    { toFun := fun w => ⟨e.symm ⟨w.1, hW_le w.2⟩, hφ_mem w⟩
      invFun := fun r =>
        ⟨(e r.1).1, by
          rcases r.2 with ⟨y, hy, hy_eq⟩
          have heq : e r.1 = y := by
            rw [← hy_eq]
            exact e.apply_symm_apply y
          rw [heq]
          exact hy⟩
      left_inv := fun w => by
        apply Subtype.ext
        dsimp
        exact congrArg Subtype.val (e.apply_symm_apply ⟨w.1, hW_le w.2⟩)
      right_inv := fun r => by
        apply Subtype.ext
        exact e.symm_apply_apply r.1
      map_mul' := fun x y => by
        apply Subtype.ext
        exact map_mul e.symm (⟨x.1, hW_le x.2⟩ : IntermediateField.adjoin k ({t} : Set L))
          ⟨y.1, hW_le y.2⟩
      map_add' := fun x y => by
        apply Subtype.ext
        exact map_add e.symm (⟨x.1, hW_le x.2⟩ : IntermediateField.adjoin k ({t} : Set L))
          ⟨y.1, hW_le y.2⟩
      commutes' := fun c => by
        apply Subtype.ext
        exact e.symm.commutes c }
  have hW₀_ne : W₀ ≠ ⊥ := by
    intro hbot
    apply hW_ne
    rw [eq_bot_iff]
    intro w hw
    have hbot_mem : (φ ⟨w, hw⟩).1 ∈ (⊥ : IntermediateField k (RatFunc k)) := by
      rw [← hbot]
      exact (φ ⟨w, hw⟩).2
    rw [IntermediateField.mem_bot] at hbot_mem ⊢
    rcases hbot_mem with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have hc' : φ ⟨w, hw⟩ = algebraMap k W₀ c := Subtype.ext hc.symm
    have hsymm := congrArg φ.symm hc'
    rw [φ.symm_apply_apply, AlgEquiv.commutes] at hsymm
    exact (congrArg Subtype.val hsymm).symm
  intro hgt
  exact not_generalType_intermediateField_ratFunc W₀ hW₀_ne (generalType_of_algEquiv φ hgt)

/-- **Finite-Variety Domination Obstruction**:
over **every** field `k` (arbitrary characteristic) and in every ambient dimension `N`, no finite
subset `X ⊆ (Fin N → k)` is dominated by a positive-dimensional general-type variety
(`X.Finite → ¬ Dominates δ X`). -/
theorem not_dominates_of_finite {k : Type*} [Field k] {N : ℕ} {X : Set (Fin N → k)}
    (hfin : X.Finite) (δ : ℕ) : ¬ Dominates δ X := by
  rintro ⟨L, hFieldL, hAlgL, ξ, a, b, W, hξ, _, _, hW_eq, hW_ne, _⟩
  let _ : Field L := hFieldL
  let _ : Algebra k L := hAlgL
  let s : Finset (Fin N → k) := hfin.toFinset
  have hξ_bot : ∀ i : Fin N, ξ i ∈ (⊥ : IntermediateField k L) := by
    intro i
    let P : MvPolynomial (Fin N) k :=
      ∏ x ∈ s, (MvPolynomial.X i - MvPolynomial.C (x i))
    have hP_van : ∀ y ∈ X, MvPolynomial.eval y P = 0 := by
      intro y hy
      have hys : y ∈ s := hfin.mem_toFinset.mpr hy
      dsimp [P]
      rw [map_prod]
      refine Finset.prod_eq_zero hys ?_
      simp
    have haeval : MvPolynomial.aeval ξ P = 0 := (hξ P).mpr hP_van
    dsimp [P] at haeval
    rw [map_prod] at haeval
    obtain ⟨x, _, hx0⟩ := Finset.prod_eq_zero_iff.mp haeval
    simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C] at hx0
    rw [IntermediateField.mem_bot]
    exact ⟨x i, (sub_eq_zero.mp hx0).symm⟩
  have haeval_bot : ∀ Q : MvPolynomial (Fin N) k,
      MvPolynomial.aeval ξ Q ∈ (⊥ : IntermediateField k L) := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C c =>
        rw [MvPolynomial.aeval_C]
        exact IntermediateField.algebraMap_mem _ c
    | add p q hp hq =>
        rw [map_add]
        exact (⊥ : IntermediateField k L).add_mem hp hq
    | mul_X p i hp =>
        rw [map_mul, MvPolynomial.aeval_X]
        exact (⊥ : IntermediateField k L).mul_mem hp (hξ_bot i)
  apply hW_ne
  rw [hW_eq, eq_bot_iff, IntermediateField.adjoin_le_iff]
  rintro _ ⟨j, rfl⟩
  exact (⊥ : IntermediateField k L).div_mem (haeval_bot (a j)) (haeval_bot b)

theorem not_dominates_empty {k : Type*} [Field k] {N : ℕ} (δ : ℕ) :
    ¬ Dominates δ (∅ : Set (Fin N → k)) :=
  not_dominates_of_finite Set.finite_empty δ

theorem not_dominates_singleton {k : Type*} [Field k] {N : ℕ} (x₀ : Fin N → k) (δ : ℕ) :
    ¬ Dominates δ ({x₀} : Set (Fin N → k)) :=
  not_dominates_of_finite (Set.finite_singleton x₀) δ

/-- Helper: over an infinite field `k`, a univariate polynomial vanishing at all points of `k`
is identically zero. -/
theorem polynomial_eq_zero_of_forall_eval_zero {k : Type*} [Field k] [Infinite k]
    {p : k[X]} (hp : ∀ c : k, p.eval c = 0) : p = 0 := by
  by_contra hp0
  have hfin : (Set.univ : Set k).Finite := by
    refine (p.roots.toFinset.finite_toSet).subset ?_
    intro c _
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp0]
    exact hp c
  exact Set.infinite_univ hfin

/-- **Affine-Line Domination Obstruction**:
over any infinite field `k` (arbitrary characteristic), the affine line `𝔸¹_k`
(`Set.univ : Set (Fin 1 → k)`) is never dominated by a general-type variety. -/
theorem not_dominates_univ_fin_one {k : Type*} [Field k] [Infinite k] (δ : ℕ) :
    ¬ Dominates δ (Set.univ : Set (Fin 1 → k)) := by
  rintro ⟨L, hFieldL, hAlgL, ξ, a, b, W, hξ, _, _, hW_eq, hW_ne, hW_gt⟩
  let _ : Field L := hFieldL
  let _ : Algebra k L := hAlgL
  have htr : Transcendental k (ξ 0) := by
    rintro ⟨p, hp0, hp_ξ⟩
    let P : MvPolynomial (Fin 1) k :=
      Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 1) k) p
    have haeval_P : MvPolynomial.aeval ξ P = 0 := by
      have hcomp : ∀ q : k[X],
          MvPolynomial.aeval ξ
            (Polynomial.aeval (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) k) q) =
            Polynomial.aeval (ξ 0) q := by
        intro q
        induction q using Polynomial.induction_on' with
        | add q₁ q₂ hq₁ hq₂ => simp [hq₁, hq₂]
        | monomial n c => simp [Polynomial.aeval_monomial]
      rw [hcomp p, hp_ξ]
    have hvan := (hξ P).mp haeval_P
    apply hp0
    apply polynomial_eq_zero_of_forall_eval_zero
    intro c
    have hc := hvan (fun _ => c) trivial
    have heval_P : ∀ q : k[X],
        MvPolynomial.eval (fun _ : Fin 1 => c)
          (Polynomial.aeval (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) k) q) = q.eval c := by
      intro q
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ hq₁ hq₂ => simp [hq₁, hq₂]
      | monomial n a =>
          simp [Polynomial.aeval_monomial, MvPolynomial.eval_C, Polynomial.eval_monomial]
    rwa [← heval_P p]
  have haeval_le : ∀ Q : MvPolynomial (Fin 1) k,
      MvPolynomial.aeval ξ Q ∈ IntermediateField.adjoin k ({ξ 0} : Set L) := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C c =>
        rw [MvPolynomial.aeval_C]
        exact IntermediateField.algebraMap_mem _ c
    | add p q hp hq =>
        rw [map_add]
        exact (IntermediateField.adjoin k ({ξ 0} : Set L)).add_mem hp hq
    | mul_X p i hp =>
        rw [map_mul, MvPolynomial.aeval_X, Fin.eq_zero i]
        exact (IntermediateField.adjoin k ({ξ 0} : Set L)).mul_mem hp
          (IntermediateField.subset_adjoin k ({ξ 0} : Set L) (Set.mem_singleton _))
  have hW_le : W ≤ IntermediateField.adjoin k ({ξ 0} : Set L) := by
    rw [hW_eq, IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    exact (IntermediateField.adjoin k ({ξ 0} : Set L)).div_mem (haeval_le (a j)) (haeval_le b)
  exact not_generalType_of_le_adjoin_transcendental htr W hW_le hW_ne hW_gt

/-- **`𝔸¹`-Curve Obstruction in Arbitrary Dimension `N`**:
if `k` is an infinite field and `X : Set (Fin N → k)` contains a non-constant polynomial curve
`γ : Fin N → k[X]` (`∀ t : k, (fun i => (γ i).eval t) ∈ X` and `∃ i, 0 < (γ i).natDegree`), then
`ξ : Fin N → RatFunc k := fun i => algebraMap k[X] (RatFunc k) (γ i)` satisfies both
`(∀ P, (∀ x ∈ X, eval x P = 0) → aeval ξ P = 0)` and `¬ GeneralType k (adjoin k (Set.range ξ))`. -/
theorem not_generalType_adjoin_polynomial_curve {k : Type*} [Field k] [Infinite k] {N : ℕ}
    {X : Set (Fin N → k)} (γ : Fin N → k[X])
    (hγ_in : ∀ t : k, (fun i => (γ i).eval t) ∈ X)
    (hγ_nc : ∃ i : Fin N, 0 < (γ i).natDegree) :
    let ξ : Fin N → RatFunc k := fun i => algebraMap k[X] (RatFunc k) (γ i)
    (∀ P : MvPolynomial (Fin N) k,
      (∀ x ∈ X, MvPolynomial.eval x P = 0) → MvPolynomial.aeval ξ P = 0) ∧
    ¬ GeneralType k (IntermediateField.adjoin k (Set.range ξ)) := by
  intro ξ
  refine ⟨?_, ?_⟩
  · intro P hP
    have hpoly_zero : MvPolynomial.aeval γ P = 0 := by
      apply polynomial_eq_zero_of_forall_eval_zero
      intro t
      have heval_comm : ∀ Q : MvPolynomial (Fin N) k,
          (MvPolynomial.aeval γ Q).eval t = MvPolynomial.eval (fun i => (γ i).eval t) Q := by
        intro Q
        induction Q using MvPolynomial.induction_on with
        | C c => simp
        | add p q hp hq => simp [hp, hq]
        | mul_X p i hp => simp [hp]
      rw [heval_comm P]
      exact hP _ (hγ_in t)
    have hmap : ∀ Q : MvPolynomial (Fin N) k,
        MvPolynomial.aeval ξ Q =
          algebraMap k[X] (RatFunc k) (MvPolynomial.aeval γ Q) := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C c =>
          simp only [MvPolynomial.aeval_C]
          rw [Polynomial.algebraMap_eq, RatFunc.algebraMap_C]
          rfl
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X, hp, ξ]
    rw [hmap P, hpoly_zero, map_zero]
  · obtain ⟨i₀, hi₀⟩ := hγ_nc
    have hne_bot : IntermediateField.adjoin k (Set.range ξ) ≠ ⊥ := by
      intro hbot
      have hmem : ξ i₀ ∈ (⊥ : IntermediateField k (RatFunc k)) := by
        rw [← hbot]
        exact IntermediateField.subset_adjoin k (Set.range ξ) ⟨i₀, rfl⟩
      rw [IntermediateField.mem_bot] at hmem
      rcases hmem with ⟨c, hc⟩
      have hC : algebraMap k (RatFunc k) c = algebraMap k[X] (RatFunc k) (Polynomial.C c) := by
        rw [RatFunc.algebraMap_C]
        rfl
      rw [hC] at hc
      have hpoly_eq : Polynomial.C c = γ i₀ := RatFunc.algebraMap_injective k hc
      rw [← hpoly_eq, Polynomial.natDegree_C] at hi₀
      omega
    exact not_generalType_intermediateField_ratFunc _ hne_bot

end Obstructions

end RatFuncObstruction

end TruthMines.UniformBombieriLangBarriers
