-- SPDX-License-Identifier: Apache-2.0
-- Portions adapted from AndrewVSutherland/alpoge-anon-claude under the Apache License 2.0
-- (Copyright 2026 Levent Alpöge; readable edition Copyright 2026 Andrew V. Sutherland).


module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.FieldTheory.SplittingField.Construction
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.NumberTheory.NumberField.House
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.NumberTheory.Padics.PadicNorm
public import Mathlib.NumberTheory.RamificationInertia.Unramified
public import Mathlib.RingTheory.Algebraic.Denominator
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.SimpleRing.Principal
public import TruthMines.Core.NumberTheory.Transcendence.Exponential.RR.FieldSpanningCost

/-!
# Dual-Number Symmetric-Polynomial Rigidity for Minimal Number-Field Generators

This module adapts the dual-number minimal-polynomial derivative rigidity criterion from
`ClassGroupsAndFields` (`AndrewVSutherland/alpoge-anon-claude`, Apache-2.0) to Lean and
Mathlib v4.35.0, eliminating tower-constant degree bookkeeping via direct resultant elimination
and `TruthMines.Core` Minkowski short bases (`SpanCost.small_basis`, `root_bound`).

For every degree bound `n + 1` and exact degree `d ≤ n + 1`, we construct an explicit finite
family of auxiliary integer multivariate polynomials `auxPolyFamily d n : AuxIdx d n → MvPolynomial (Fin d) ℤ`
(containing all coordinate projections `X a`) and constants `cRig d n, kRig d n > 0` depending
only on `(d, n)` such that for any minimal-house fiber-trace-zero generator `z` of a number field
`K ⊂ ℂ` unramified outside `m`, the minimal-polynomial coefficient vector
`e = fun i : Fin d => (minpoly ℚ (z 0)).coeff i` admits **no** nonzero rational tangent vector
`v : Fin d → ℚ` satisfying archimedean `cRig`-smallness and `p`-adic logarithmic-derivative
bounds outside `m * kRig` (`minpoly_dual_rigidity`).
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace TruthMines.Results.PlaneCubicCampana.WeierstrassFibre

open Polynomial MvPolynomial TrivSqZeroExt NumberField Module Finset

/-! ## Section 1: Directional Polynomial Derivatives & Dual-Number Vieta Calculus -/

/-- Directional derivative of `f ∈ ℤ[X_σ]` at `e` along `v`. -/
def derivEval {σ R : Type*} [Fintype σ] [CommRing R] (e v : σ → R) (f : MvPolynomial σ ℤ) : R :=
  ∑ i, v i * MvPolynomial.aeval e (MvPolynomial.pderiv i f)

/-- Non-archimedean logarithmic-derivative bound at all primes with ramification slack `M`. -/
def PrimePadicDerivCond {σ : Type*} [Fintype σ] (M : ℕ) (e v : σ → ℚ)
    (f : MvPolynomial σ ℤ) : Prop :=
  ∀ q : ℕ, q.Prime →
    padicNorm q (derivEval e v f) ≤
      padicNorm q (MvPolynomial.aeval e f) *
        if q ∣ M ∨ padicNorm q (MvPolynomial.aeval e f) = 1 then 1 else q

/-- Coefficient `i` of `∏ a, (X - z_a)`. -/
def vietaCoeff {d : ℕ} {A : Type*} [CommRing A] (z : Fin d → A) (i : Fin d) : A :=
  (∏ a, (Polynomial.X - Polynomial.C (z a))).coeff (i : ℕ)

/-- First-order variation of coefficient `i` of `∏ a, (X - z_a)` along `β`. -/
def vietaDerivCoeff {d : ℕ} {A : Type*} [CommRing A] (z β : Fin d → A) (i : Fin d) : A :=
  (-∑ b, Polynomial.C (β b) *
    ∏ a ∈ Finset.univ.erase b, (Polynomial.X - Polynomial.C (z a))).coeff (i : ℕ)

/-- Dual-number vector `y + ε v`. -/
def dualVec {ι A : Type*} [CommRing A] (y v : ι → A) (i : ι) : DualNumber A :=
  inl (y i) + inr (v i)

lemma derivEval_C {σ R : Type*} [Fintype σ] [CommRing R] (e v : σ → R) (c : ℤ) :
    derivEval e v (MvPolynomial.C c) = 0 := by
  simp [derivEval]

private lemma derivEval_X {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
    (e v : σ → R) (j : σ) :
    derivEval e v (MvPolynomial.X j) = v j := by
  unfold derivEval
  rw [Finset.sum_eq_single j]
  · simp [MvPolynomial.pderiv_X]
  · intro i _ hi
    simp [MvPolynomial.pderiv_X, Ne.symm hi]
  · simp

lemma derivEval_add {σ R : Type*} [Fintype σ] [CommRing R]
    (e v : σ → R) (p q : MvPolynomial σ ℤ) :
    derivEval e v (p + q) = derivEval e v p + derivEval e v q := by
  simp [derivEval, mul_add, Finset.sum_add_distrib]

lemma derivEval_sub {σ R : Type*} [Fintype σ] [CommRing R]
    (e v : σ → R) (p q : MvPolynomial σ ℤ) :
    derivEval e v (p - q) = derivEval e v p - derivEval e v q := by
  simp [derivEval, mul_sub, Finset.sum_sub_distrib]

private lemma derivEval_sum {σ ι R : Type*} [Fintype σ] [CommRing R]
    (e v : σ → R) (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    derivEval e v (∑ k ∈ s, f k) = ∑ k ∈ s, derivEval e v (f k) := by
  simp only [derivEval, map_sum, Finset.mul_sum]
  exact Finset.sum_comm

private lemma derivEval_C_mul {σ R : Type*} [Fintype σ] [CommRing R]
    (e v : σ → R) (c : ℤ) (f : MvPolynomial σ ℤ) :
    derivEval e v (MvPolynomial.C c * f) = (c : R) * derivEval e v f := by
  unfold derivEval
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MvPolynomial.pderiv_C_mul, map_mul, MvPolynomial.aeval_C, algebraMap_int_eq, eq_intCast]
  ring

lemma derivEval_vec_sub {σ R : Type*} [Fintype σ] [CommRing R]
    (e v w : σ → R) (f : MvPolynomial σ ℤ) :
    derivEval e (v - w) f = derivEval e v f - derivEval e w f := by
  simp [derivEval, sub_mul, Finset.sum_sub_distrib]

lemma derivEval_vec_sum {σ ι R : Type*} [Fintype σ] [Fintype ι] [CommRing R]
    (e : σ → R) (u : ι → R) (v : ι → σ → R) (f : MvPolynomial σ ℤ) :
    derivEval e (∑ a, u a • v a) f = ∑ a, u a * derivEval e (v a) f := by
  simp only [derivEval, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [mul_assoc]

lemma derivEval_rename {σ τ R : Type*} [Fintype σ] [Fintype τ] [CommRing R]
    {φ : σ → τ} (hφ : Function.Injective φ) (e v : τ → R) (f : MvPolynomial σ ℤ) :
    derivEval e v (MvPolynomial.rename φ f) = derivEval (e ∘ φ) (v ∘ φ) f := by
  classical
  unfold derivEval
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ⟨φ, hφ⟩))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [MvPolynomial.pderiv_rename hφ, MvPolynomial.aeval_rename]
  · intro i _ hi
    have hnv : i ∉ (MvPolynomial.rename φ f).vars := by
      intro h
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 (MvPolynomial.vars_rename φ f h)
      exact hi (Finset.mem_map.2 ⟨l, Finset.mem_univ _, rfl⟩)
    simp [MvPolynomial.pderiv_eq_zero_of_notMem_vars hnv]

private lemma aeval_comp_ringHom {σ A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (e : σ → A) (f : MvPolynomial σ ℤ) :
    MvPolynomial.aeval (φ ∘ e) f = φ (MvPolynomial.aeval e f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private lemma derivEval_comp_ringHom {σ A B : Type*} [Fintype σ] [CommRing A] [CommRing B]
    (φ : A →+* B) (e v : σ → A) (f : MvPolynomial σ ℤ) :
    derivEval (φ ∘ e) (φ ∘ v) f = φ (derivEval e v f) := by
  simp only [derivEval, map_sum, map_mul, aeval_comp_ringHom, Function.comp_apply]

private lemma aeval_dualVec {ι A : Type*} [CommRing A] [Fintype ι]
    (y v : ι → A) (f : MvPolynomial ι ℤ) :
    MvPolynomial.aeval (dualVec y v) f = inl (MvPolynomial.aeval y f) + inr (derivEval y v f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C n =>
    ext <;> simp [derivEval]
  | add f g hf hg =>
    rw [map_add, hf, hg]
    ext <;> simp [derivEval, Finset.sum_add_distrib, mul_add]
  | mul_X f i hf =>
    have hs : derivEval y v (f * MvPolynomial.X i) =
        derivEval y v f * y i + v i * MvPolynomial.aeval y f := by
      have hx : ∀ x, v x * MvPolynomial.aeval y (MvPolynomial.pderiv x (f * MvPolynomial.X i)) =
          v x * MvPolynomial.aeval y (MvPolynomial.pderiv x f) * y i +
            if x = i then v i * MvPolynomial.aeval y f else 0 := by
        intro x
        rw [Derivation.leibniz, MvPolynomial.pderiv_X]
        by_cases h : x = i
        · subst h; simp; ring
        · simp [Ne.symm h, h]; ring
      unfold derivEval
      rw [Finset.sum_congr rfl fun x _ => hx x, Finset.sum_add_distrib, Finset.sum_ite_eq',
        ← Finset.sum_mul]
      simp
    rw [map_mul, hf, MvPolynomial.aeval_X]
    ext
    · simp [hs, dualVec]
    · simp [hs, dualVec]; ring

private lemma prod_add_sqZero {ι R : Type*} [CommRing R] [DecidableEq ι]
    (e : R) (he : e * e = 0) (p q : ι → R) (s : Finset ι) :
    ∏ a ∈ s, (p a + e * q a) =
      ∏ a ∈ s, p a + e * ∑ b ∈ s, q b * ∏ a ∈ s.erase b, p a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert c s hc ih =>
    rw [Finset.prod_insert hc, ih, Finset.sum_insert hc, Finset.prod_insert hc,
      Finset.erase_insert hc]
    have hs : ∀ b ∈ s, q b * ∏ a ∈ (insert c s).erase b, p a =
        p c * (q b * ∏ a ∈ s.erase b, p a) := by
      intro b hb
      rw [Finset.erase_insert_of_ne (by rintro rfl; exact hc hb),
        Finset.prod_insert (by simp [hc])]
      ring
    rw [Finset.sum_congr rfl hs, ← Finset.mul_sum]
    linear_combination (q c * ∑ b ∈ s, q b * ∏ a ∈ s.erase b, p a) * he

private lemma vietaCoeff_dualVec {d : ℕ} {A : Type*} [CommRing A] (z β : Fin d → A) :
    vietaCoeff (dualVec z β) = dualVec (vietaCoeff z) (vietaDerivCoeff z β) := by
  classical
  let e : Polynomial (DualNumber A) := Polynomial.C (inr 1)
  have he : e * e = 0 := by rw [← map_mul, inr_mul_inr, map_zero]
  have h1 : (∏ a, (Polynomial.X - Polynomial.C (z a))).map (inlHom A A) =
      ∏ a, (Polynomial.X - Polynomial.C (inl (z a) : DualNumber A)) := by
    simp [Polynomial.map_prod]
  have h2 : (-∑ b, Polynomial.C (β b) * ∏ a ∈ Finset.univ.erase b,
      (Polynomial.X - Polynomial.C (z a))).map (inlHom A A) =
      ∑ b, -Polynomial.C (inl (β b) : DualNumber A) *
        ∏ a ∈ Finset.univ.erase b, (Polynomial.X - Polynomial.C (inl (z a) : DualNumber A)) := by
    rw [Polynomial.map_neg, Polynomial.map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [Polynomial.map_prod]
    ring
  have key : ∏ a, (Polynomial.X - Polynomial.C (dualVec z β a)) =
      (∏ a, (Polynomial.X - Polynomial.C (z a))).map (inlHom A A) +
        e * (-∑ b, Polynomial.C (β b) * ∏ a ∈ Finset.univ.erase b,
          (Polynomial.X - Polynomial.C (z a))).map (inlHom A A) := by
    rw [h1, h2, ← prod_add_sqZero e he]
    refine Finset.prod_congr rfl fun a _ => ?_
    have hd : dualVec z β a = inl (z a) + inl (β a) * inr 1 := by
      rw [inl_mul_inr, smul_eq_mul, mul_one]; rfl
    rw [hd, map_add, map_mul]
    ring
  funext i
  show (∏ a, (Polynomial.X - Polynomial.C (dualVec z β a))).coeff (i : ℕ) =
    inl (vietaCoeff z i) + inr (vietaDerivCoeff z β i)
  rw [key, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_map,
    Polynomial.coeff_map]
  ext <;> simp [vietaCoeff, vietaDerivCoeff]

/-! ## Section 2: Direct Resultant Root Elimination -/

/-- Universal monic polynomial `X^d + ∑_{i < d} X_{u(i)} X^i`. -/
def specPoly {d : ℕ} {τ : Type*} (u : Fin d → τ) : Polynomial (MvPolynomial τ ℤ) :=
  Polynomial.X ^ d + ∑ i : Fin d, Polynomial.C (MvPolynomial.X (u i)) * Polynomial.X ^ (i : ℕ)

private lemma specPoly_map_eq_prod {d : ℕ} {τ A : Type*} [CommRing A] [Nontrivial A]
    (u : Fin d → τ) (z : Fin d → A) (y : τ → A) (hy : y ∘ u = vietaCoeff z) :
    (specPoly u).map (MvPolynomial.aeval y : MvPolynomial τ ℤ →ₐ[ℤ] A).toRingHom =
      ∏ a, (Polynomial.X - Polynomial.C (z a)) := by
  set P : Polynomial A := ∏ a, (Polynomial.X - Polynomial.C (z a)) with hP
  have hmon : P.Monic := Polynomial.monic_prod_of_monic _ _ fun a _ =>
    Polynomial.monic_X_sub_C (z a)
  have hdeg : P.natDegree = d := by
    rw [hP, Polynomial.natDegree_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C (z a)]
    simp
  conv_rhs => rw [hmon.as_sum, hdeg, ← Fin.sum_univ_eq_sum_range
    (fun i => Polynomial.C (P.coeff i) * Polynomial.X ^ i) d]
  rw [specPoly, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
  congr 2
  have hi := congrFun hy i
  simp only [Function.comp_apply] at hi
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X, hi, vietaCoeff, hP]

private lemma optionEquivLeft_eval_eq_aeval {τ A : Type*} [CommRing A]
    (x : A) (y : τ → A) (H : MvPolynomial (Option τ) ℤ) :
    ((MvPolynomial.optionEquivLeft ℤ τ H).map
      (MvPolynomial.aeval y : MvPolynomial τ ℤ →ₐ[ℤ] A).toRingHom).eval x =
      MvPolynomial.aeval (fun o : Option τ => o.elim x y) H := by
  simp only [AlgHom.toRingHom_eq_coe]
  induction H using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp =>
    cases o <;> simp [hp, MvPolynomial.optionEquivLeft_X_none,
      MvPolynomial.optionEquivLeft_X_some]

/-- Eliminate one root variable via the Sylvester resultant against `specPoly u`. -/
def elimOneRoot {d : ℕ} {τ : Type*} (u : Fin d → τ) (H : MvPolynomial (Option τ) ℤ) :
    MvPolynomial τ ℤ := by
  classical
  exact Polynomial.resultant (specPoly u) (MvPolynomial.optionEquivLeft ℤ τ H)
    d (MvPolynomial.optionEquivLeft ℤ τ H).natDegree

private lemma aeval_elimOneRoot {d : ℕ} {τ A : Type*} [CommRing A]
    (u : Fin d → τ) (H : MvPolynomial (Option τ) ℤ)
    (z : Fin d → A) (y : τ → A) (hy : y ∘ u = vietaCoeff z) :
    MvPolynomial.aeval y (elimOneRoot u H) =
      ∏ a : Fin d, MvPolynomial.aeval (fun o : Option τ => o.elim (z a) y) H := by
  classical
  rcases subsingleton_or_nontrivial A with _ | _
  · exact Subsingleton.elim _ _
  let φ : MvPolynomial τ ℤ →+* A := (MvPolynomial.aeval y : MvPolynomial τ ℤ →ₐ[ℤ] A).toRingHom
  let g : ℕ := (MvPolynomial.optionEquivLeft ℤ τ H).natDegree
  have hle : ((MvPolynomial.optionEquivLeft ℤ τ H).map φ).natDegree ≤ g :=
    Polynomial.natDegree_map_le
  have hdeg : (∏ a : Fin d, (Polynomial.X - Polynomial.C (z a))).natDegree = d := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C (z a)]
    simp
  have hprod := Polynomial.resultant_prod_left Finset.univ
    (fun a : Fin d => Polynomial.X - Polynomial.C (z a))
    ((MvPolynomial.optionEquivLeft ℤ τ H).map φ) g (by simp) hle
  rw [hdeg] at hprod
  unfold elimOneRoot
  calc MvPolynomial.aeval y
        (Polynomial.resultant (specPoly u) (MvPolynomial.optionEquivLeft ℤ τ H) d g)
      = φ (Polynomial.resultant (specPoly u) (MvPolynomial.optionEquivLeft ℤ τ H) d g) := rfl
    _ = Polynomial.resultant ((specPoly u).map φ)
          ((MvPolynomial.optionEquivLeft ℤ τ H).map φ) d g :=
        (Polynomial.resultant_map_map _ _ _ _ φ).symm
    _ = ∏ a : Fin d, MvPolynomial.aeval (fun o : Option τ => o.elim (z a) y) H := by
        rw [show φ = (MvPolynomial.aeval y : MvPolynomial τ ℤ →ₐ[ℤ] A).toRingHom from rfl,
          specPoly_map_eq_prod u z y hy, hprod]
        refine Finset.prod_congr rfl fun a _ => ?_
        rw [Polynomial.natDegree_X_sub_C, Polynomial.resultant_X_sub_C_left _ _ _ hle,
          optionEquivLeft_eval_eq_aeval]

/-- Eliminate `k` root variables indexed by `Fin k → Fin d`. -/
def elimRoots : ∀ (k : ℕ) {d : ℕ} {τ : Type*} (_ : Fin d → τ),
    MvPolynomial (Fin k ⊕ τ) ℤ → MvPolynomial τ ℤ
  | 0, _, _, _, H => MvPolynomial.rename (Sum.elim Fin.elim0 id) H
  | k + 1, _, τ, u, H =>
    let ρ : Fin (k + 1) ⊕ τ → Option (Fin k ⊕ τ) :=
      Sum.elim (Fin.cases none fun i => some (Sum.inl i)) fun t => some (Sum.inr t)
    elimRoots k u (elimOneRoot (Sum.inr ∘ u) (MvPolynomial.rename ρ H))

private lemma prod_fin_cons {M : Type*} [CommMonoid M] {d k : ℕ}
    (f : (Fin (k + 1) → Fin d) → M) :
    ∏ s, f s = ∏ s : Fin k → Fin d, ∏ a : Fin d, f (Fin.cons a s) := by
  rw [← Fintype.prod_equiv (Fin.consEquiv fun _ => Fin d) (fun p => f (Fin.cons p.1 p.2)) f
    (fun _ => rfl), Fintype.prod_prod_type, Finset.prod_comm]

private lemma aeval_elimRoots (k : ℕ) {d : ℕ} {τ A : Type*} [CommRing A]
    (u : Fin d → τ) (H : MvPolynomial (Fin k ⊕ τ) ℤ)
    (z : Fin d → A) (y : τ → A) (hy : y ∘ u = vietaCoeff z) :
    MvPolynomial.aeval y (elimRoots k u H) =
      ∏ s : Fin k → Fin d, MvPolynomial.aeval (Sum.elim (z ∘ s) y) H := by
  induction k generalizing τ with
  | zero =>
    unfold elimRoots
    rw [Fintype.prod_unique, MvPolynomial.aeval_rename]
    refine congrArg (fun v => MvPolynomial.aeval v H) ?_
    funext i
    rcases i with i | t
    · exact i.elim0
    · rfl
  | succ k ih =>
    unfold elimRoots
    dsimp only
    rw [ih u _ y hy, prod_fin_cons]
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [aeval_elimOneRoot (Sum.inr ∘ u) _ z (Sum.elim (z ∘ s) y) (by rw [← hy]; rfl)]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [MvPolynomial.aeval_rename]
    refine congrArg (fun v => MvPolynomial.aeval v H) ?_
    funext i
    rcases i with i | t
    · cases i using Fin.cases <;> rfl
    · rfl

private lemma vietaCoeff_comp_ringHom {d : ℕ} {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (z : Fin d → A) :
    vietaCoeff (f ∘ z) = f ∘ vietaCoeff z := by
  funext i
  simp only [vietaCoeff, Function.comp_apply, ← Polynomial.coeff_map, Polynomial.map_prod,
    Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]

private lemma aeval_sum_X_C {σ ι A : Type*} [CommRing A]
    (e : ι → A) (R : MvPolynomial (σ ⊕ ι) ℤ) :
    MvPolynomial.aeval (Sum.elim MvPolynomial.X (MvPolynomial.C ∘ e) :
      σ ⊕ ι → MvPolynomial σ A) R =
      MvPolynomial.map (MvPolynomial.aeval e).toRingHom (MvPolynomial.sumAlgEquiv ℤ σ ι R) := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    cases i <;> simp [hp, MvPolynomial.sumAlgEquiv_X_inl, MvPolynomial.sumAlgEquiv_X_inr]

/-- Coefficient `α` (in Vieta coordinates) of `∏_{s : Fin d → Fin d} ∑_{p : σ} x_p(z ∘ s) Y_p`. -/
def symmFamilyPoly {σ : Type*} [Fintype σ] {d : ℕ}
    (x : σ → MvPolynomial (Fin d) ℤ) (α : σ →₀ ℕ) : MvPolynomial (Fin d) ℤ :=
  let H : MvPolynomial (Fin d ⊕ (σ ⊕ Fin d)) ℤ :=
    ∑ p : σ, MvPolynomial.rename Sum.inl (x p) * MvPolynomial.X (Sum.inr (Sum.inl p))
  (MvPolynomial.sumAlgEquiv ℤ σ (Fin d) (elimRoots d Sum.inr H)).coeff α

private lemma aeval_symmFamilyPoly {σ : Type*} [Fintype σ] {d : ℕ}
    (x : σ → MvPolynomial (Fin d) ℤ) {A : Type*} [CommRing A]
    (z : Fin d → A) (α : σ →₀ ℕ) :
    MvPolynomial.aeval (vietaCoeff z) (symmFamilyPoly x α) =
      (∏ s : Fin d → Fin d,
        ∑ p : σ, MvPolynomial.C (MvPolynomial.aeval (z ∘ s) (x p)) * MvPolynomial.X p).coeff α := by
  unfold symmFamilyPoly
  dsimp only
  have hy : (Sum.elim MvPolynomial.X (MvPolynomial.C ∘ vietaCoeff z) :
      σ ⊕ Fin d → MvPolynomial σ A) ∘ Sum.inr =
      vietaCoeff ((MvPolynomial.C : A →+* MvPolynomial σ A) ∘ z) := by
    rw [vietaCoeff_comp_ringHom]; rfl
  have h := aeval_elimRoots d Sum.inr
    (∑ p : σ, MvPolynomial.rename Sum.inl (x p) * MvPolynomial.X (Sum.inr (Sum.inl p)))
    ((MvPolynomial.C : A →+* MvPolynomial σ A) ∘ z)
    (Sum.elim MvPolynomial.X (MvPolynomial.C ∘ vietaCoeff z)) hy
  have hmap := aeval_sum_X_C (σ := σ) (ι := Fin d) (A := A) (vietaCoeff z)
    (elimRoots d Sum.inr
      (∑ p : σ, MvPolynomial.rename Sum.inl (x p) * MvPolynomial.X (Sum.inr (Sum.inl p))))
  erw [hmap] at h
  have hinner : ∀ s : Fin d → Fin d,
      MvPolynomial.aeval
        (Sum.elim (((MvPolynomial.C : A →+* MvPolynomial σ A) ∘ z) ∘ s)
          (Sum.elim MvPolynomial.X (MvPolynomial.C ∘ vietaCoeff z)))
        (∑ p : σ, MvPolynomial.rename Sum.inl (x p) * MvPolynomial.X (Sum.inr (Sum.inl p))) =
      ∑ p : σ, MvPolynomial.C (MvPolynomial.aeval (z ∘ s) (x p)) * MvPolynomial.X p := by
    intro s
    simp only [map_sum, map_mul, MvPolynomial.aeval_rename, MvPolynomial.aeval_X,
      Sum.elim_comp_inl, Sum.elim_inr, Sum.elim_inl]
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    exact aeval_comp_ringHom (MvPolynomial.C : A →+* MvPolynomial σ A) (z ∘ s) (x p)
  have hprod := Finset.prod_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl fun s _ => hinner s
  erw [hprod] at h
  rw [← h, MvPolynomial.coeff_map]
  rfl

/-! ## Section 3: Valued-Field Dual-Number Separation & Linear-Form Bounds -/

/-- Absolute-value summation slack at cardinality scale `B`. -/
structure LamSlack {F : Type*} [Field F] (w : AbsoluteValue F ℝ) (B : ℕ) (θ : ℝ) : Prop where
  pos : 0 < θ
  le_one : θ ≤ 1
  sum : ∀ (ι : Type) (s : Finset ι) (a : ι → F) (x : ℝ),
    s.card ≤ B → 0 ≤ x → (∀ i ∈ s, w (a i) ≤ x) → θ * w (∑ i ∈ s, a i) ≤ x
  nat : ∀ n : ℕ, 0 < n → n ≤ B → θ ≤ w n

private lemma nonarchimedean_sum_le {F ι : Type*} [Field F] {w : AbsoluteValue F ℝ}
    (hw : IsNonarchimedean w) (s : Finset ι) (a : ι → F) {x : ℝ}
    (hx : 0 ≤ x) (h : ∀ i ∈ s, w (a i) ≤ x) :
    w (∑ i ∈ s, a i) ≤ x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hx
  | insert b s hb ih =>
    rw [Finset.sum_insert hb]
    exact (hw _ _).trans (sup_le (h b (Finset.mem_insert_self b s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

private lemma nonarchimedean_natCast_le_one {F : Type*} [Field F] {w : AbsoluteValue F ℝ}
    (hw : IsNonarchimedean w) (n : ℕ) : w n ≤ 1 :=
  hw.apply_natCast_le_one (by simp) (map_one w)

private lemma lamSlack_complex (B : ℕ) (hB : 0 < B) :
    LamSlack (NormedField.toAbsoluteValue ℂ) B (1 / (B : ℝ)) := by
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  refine ⟨by positivity, by rw [div_le_one hB0]; exact hB', ?_, ?_⟩
  · intro ι s a x hs hx h
    simp only [NormedField.toAbsoluteValue_apply] at h ⊢
    have h1 : ‖∑ i ∈ s, a i‖ ≤ s.card * x := by
      refine (norm_sum_le _ _).trans ?_
      have hcard := Finset.sum_le_card_nsmul s (fun i => ‖a i‖) x h
      simpa [nsmul_eq_mul] using hcard
    have h2 : (s.card : ℝ) * x ≤ B * x :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hx
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hB0, mul_comm x]
    exact h1.trans h2
  · intro n hn _
    simp only [NormedField.toAbsoluteValue_apply, Complex.norm_natCast]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact (div_le_one_of_le₀ hB' hB0.le).trans hn1

private lemma lamSlack_nonarchimedean (B : ℕ) {F : Type*} [Field F] [CharZero F]
    (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w) :
    LamSlack w B (w B.factorial) := by
  have hle := nonarchimedean_natCast_le_one hw B.factorial
  refine ⟨w.pos (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero B)), hle, ?_, ?_⟩
  · intro ι s a x _ hx h
    exact (mul_le_of_le_one_left (w.nonneg _) hle).trans
      (nonarchimedean_sum_le hw s a hx h)
  · intro n hn hnB
    obtain ⟨k, hk⟩ := Nat.dvd_factorial hn hnB
    rw [hk, Nat.cast_mul, map_mul]
    exact mul_le_of_le_one_right (w.nonneg _) (nonarchimedean_natCast_le_one hw k)

private def multiIdx {S σ : Type*} [Fintype S] (φ : S → σ) : σ →₀ ℕ :=
  ∑ s, Finsupp.single (φ s) 1

private lemma prod_X_eq_monomial {S σ R : Type*} [Fintype S] [CommSemiring R] (φ : S → σ) :
    (∏ s, MvPolynomial.X (φ s) : MvPolynomial σ R) = MvPolynomial.monomial (multiIdx φ) 1 := by
  rw [multiIdx, MvPolynomial.monomial_sum_one]
  rfl

private lemma prod_sum_C_X_eq {S σ R : Type*} [Fintype S] [DecidableEq S] [Fintype σ]
    [CommSemiring R] (c : S → σ → R) :
    ∏ s, ∑ p, MvPolynomial.C (c s p) * MvPolynomial.X p =
      ∑ φ : S → σ, MvPolynomial.monomial (multiIdx φ) (∏ s, c s (φ s)) := by
  rw [Finset.prod_univ_sum (fun _ => Finset.univ) (fun s p => MvPolynomial.C (c s p) * MvPolynomial.X p),
    Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [Finset.prod_mul_distrib, ← map_prod, prod_X_eq_monomial, MvPolynomial.C_mul_monomial,
    mul_one]

private lemma coeff_sum_monomial_filter {ι σ R : Type*} [Fintype ι] [DecidableEq σ]
    [CommSemiring R] (e : ι → σ →₀ ℕ) (g : ι → R) (α : σ →₀ ℕ) :
    (∑ i, MvPolynomial.monomial (e i) (g i)).coeff α =
      ∑ i ∈ Finset.univ.filter (fun i => e i = α), g i := by
  rw [MvPolynomial.coeff_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MvPolynomial.coeff_monomial]

private lemma prod_eval_eq_pow_multiIdx {S σ R : Type*} [Fintype S] [Fintype σ] [CommSemiring R]
    (T : σ → R) (φ : S → σ) :
    ∏ s, T (φ s) = ∏ i, T i ^ multiIdx φ i := by
  have h := congrArg (MvPolynomial.eval T) (prod_X_eq_monomial (R := R) φ)
  rw [map_prod, MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero (T i)),
    one_mul] at h
  simpa only [MvPolynomial.eval_X] using h

private lemma fst_prod {ι R : Type*} [CommRing R] (t : Finset ι) (f : ι → DualNumber R) :
    (∏ i ∈ t, f i).fst = ∏ i ∈ t, (f i).fst := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, fst_mul, ih]

private lemma dual_homog_product_bound {F : Type*} {S σ : Type} [Field F] [Fintype S] [DecidableEq S]
    [Fintype σ] (w : AbsoluteValue F ℝ) {B : ℕ} {θ Λ : ℝ}
    (a b : S → σ → F) (T : σ → F) (M : S → ℝ) (s₀ : S)
    (hT : LamSlack w B θ) (hB : Fintype.card σ ^ Fintype.card S ≤ B) (hΛ : 0 ≤ Λ)
    (hM : ∀ s, 0 ≤ M s)
    (hcoef : ∀ α : σ →₀ ℕ,
      w ((∏ s, ∑ p, MvPolynomial.C (dualVec (a s) (b s) p) * MvPolynomial.X p).coeff α).snd ≤
        Λ * w ((∏ s, ∑ p, MvPolynomial.C (dualVec (a s) (b s) p) * MvPolynomial.X p).coeff α).fst)
    (haT : ∀ s p, w (a s p * T p) ≤ M s)
    (hzero : ∑ p, a s₀ p * T p = 0) :
    θ ^ 2 * (w (∑ p, b s₀ p * T p) * ∏ s ∈ Finset.univ.erase s₀, w (∑ p, a s p * T p)) ≤
      Λ * ∏ s, M s := by
  classical
  let Q : MvPolynomial σ (DualNumber F) :=
    ∏ s, ∑ p, MvPolynomial.C (dualVec (a s) (b s) p) * MvPolynomial.X p
  have hfst : ∀ s p, (dualVec (a s) (b s) p).fst = a s p := fun s p => by simp [dualVec]
  have hsnd : ∀ s p, (dualVec (a s) (b s) p).snd = b s p := fun s p => by simp [dualVec]
  have hcoeff : ∀ α, Q.coeff α = ∑ φ ∈ Finset.univ.filter (fun φ : S → σ => multiIdx φ = α),
      ∏ s, dualVec (a s) (b s) (φ s) := fun α => by
    dsimp only [Q]
    rw [prod_sum_C_X_eq, coeff_sum_monomial_filter]
  let P : ℝ := ∏ s, M s
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun s _ => hM s
  have hCard : (Finset.univ : Finset (S → σ)).card ≤ B := by
    rw [Finset.card_univ, Fintype.card_fun]; exact hB
  have hone : ∀ α, θ * w ((Q.coeff α).fst * ∏ i, T i ^ α i) ≤ P := by
    intro α
    have heq : (Q.coeff α).fst * ∏ i, T i ^ α i =
        ∑ φ ∈ Finset.univ.filter (fun φ : S → σ => multiIdx φ = α),
          ∏ s, a s (φ s) * T (φ s) := by
      rw [hcoeff, fst_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun φ hφ => ?_
      have h := (Finset.mem_filter.1 hφ).2
      rw [fst_prod]
      simp only [hfst]
      rw [← h, ← prod_eval_eq_pow_multiIdx, ← Finset.prod_mul_distrib]
    rw [heq]
    refine hT.sum (S → σ) _ _ P ((Finset.card_filter_le _ _).trans hCard) hP0 fun φ _ => ?_
    rw [map_prod]
    exact Finset.prod_le_prod₀ (fun s _ => w.nonneg _) fun s _ => haT s (φ s)
  have hsupp : Q.support.card ≤ B := by
    refine le_trans (Finset.card_le_card (t := Finset.univ.image multiIdx) ?_)
      (Finset.card_image_le.trans hCard)
    intro α hα
    rw [MvPolynomial.mem_support_iff, hcoeff] at hα
    obtain ⟨φ, hφ, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hα
    exact Finset.mem_image.2 ⟨φ, Finset.mem_univ _, (Finset.mem_filter.1 hφ).2⟩
  let V : DualNumber F := MvPolynomial.eval (fun p => inl (T p)) Q
  have hV1 : V.snd = ∑ α ∈ Q.support, (Q.coeff α).snd * ∏ i, T i ^ α i := by
    dsimp only [V]
    rw [MvPolynomial.eval_eq', snd_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hinl : ∏ i, (inl (T i) : DualNumber F) ^ α i = inl (∏ i, T i ^ α i) := by
      simp only [← inlHom_apply, ← map_pow, ← map_prod]
    rw [hinl]
    simp [snd_mul]
  have hV2 : V.snd = (∑ p, b s₀ p * T p) * ∏ s ∈ Finset.univ.erase s₀, ∑ p, a s p * T p := by
    have hE : V = ∏ s, ∑ p, dualVec (a s) (b s) p * inl (T p) := by
      simp only [V, Q, map_prod, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    have h1 : ∀ s, (∑ p, dualVec (a s) (b s) p * inl (T p)).fst = ∑ p, a s p * T p :=
      fun s => by simp only [fst_sum, fst_mul, fst_inl, hfst]
    have h2 : ∀ s, (∑ p, dualVec (a s) (b s) p * inl (T p)).snd = ∑ p, b s p * T p :=
      fun s => by simp [snd_sum, snd_mul, hsnd]
    rw [hE, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀), snd_mul, fst_prod]
    simp only [h1, h2, hzero, zero_smul, zero_add, op_smul_eq_mul]
  have hterm : ∀ α ∈ Q.support, w ((Q.coeff α).snd * ∏ i, T i ^ α i) ≤ Λ * P / θ := by
    intro α _
    rw [le_div_iff₀ hT.pos, map_mul]
    calc w (Q.coeff α).snd * w (∏ i, T i ^ α i) * θ
        ≤ Λ * w (Q.coeff α).fst * w (∏ i, T i ^ α i) * θ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hcoef α) (w.nonneg _)) hT.pos.le
      _ = Λ * (θ * w ((Q.coeff α).fst * ∏ i, T i ^ α i)) := by rw [map_mul]; ring
      _ ≤ Λ * P := mul_le_mul_of_nonneg_left (hone α) hΛ
  have hsum : θ * w V.snd ≤ Λ * P / θ := by
    rw [hV1]
    exact hT.sum (σ →₀ ℕ) Q.support _ (Λ * P / θ) hsupp
      (div_nonneg (mul_nonneg hΛ hP0) hT.pos.le) hterm
  rw [hV2, map_mul, map_prod, le_div_iff₀ hT.pos] at hsum
  calc θ ^ 2 * (w (∑ p, b s₀ p * T p) * ∏ s ∈ Finset.univ.erase s₀, w (∑ p, a s p * T p))
      = θ * (w (∑ p, b s₀ p * T p) * ∏ s ∈ Finset.univ.erase s₀, w (∑ p, a s p * T p)) * θ := by
        ring
    _ ≤ Λ * P := hsum

private lemma cyclic_step_lower {F : Type*} [Field F] {w : AbsoluteValue F ℝ} {B n : ℕ}
    {θ η : ℝ} (hT : LamSlack w B θ) (hn : 0 < n) (hnB : n ≤ B) (h2B : 2 ≤ B)
    (δ : ℕ → F) (hδ : δ 0 ≠ 0) (hsum : ∑ i ∈ Finset.range n, δ i = 0)
    (hη : η ≤ 1) (hstep : ∀ j < n, w (δ (j + 1) - δ j) ≤ η * w (δ j)) :
    θ ^ (n + 3) ≤ η := by
  have hθ := hT.pos
  have hle1 := hT.le_one
  have hw0 : 0 < w (δ 0) := w.pos hδ
  have hη0 : 0 ≤ η := by
    have h0 : 0 * w (δ 0) ≤ η * w (δ 0) := by
      rw [zero_mul]; exact (w.nonneg _).trans (hstep 0 hn)
    exact le_of_mul_le_mul_right h0 hw0
  have hpow : ∀ i, i ≤ n → θ ^ i * w (δ i) ≤ w (δ 0) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have hj : i < n := hi
      have h1 : w (δ (i + 1) - δ i) ≤ w (δ i) :=
        (hstep i hj).trans (by nlinarith [w.nonneg (δ i)])
      have h2 : θ * w (δ (i + 1)) ≤ w (δ i) := by
        have h := hT.sum (Fin 2) Finset.univ ![δ i, δ (i + 1) - δ i] (w (δ i))
          (by simpa using h2B) (w.nonneg _) (by
            intro k _
            fin_cases k
            · simp
            · simpa using h1)
        simpa [Fin.sum_univ_two] using h
      calc θ ^ (i + 1) * w (δ (i + 1)) = θ ^ i * (θ * w (δ (i + 1))) := by ring
        _ ≤ θ ^ i * w (δ i) := by gcongr
        _ ≤ w (δ 0) := ih (Nat.le_of_succ_le hi)
  have hX : 0 ≤ η * w (δ 0) / θ ^ n := div_nonneg (mul_nonneg hη0 (w.nonneg _)) (by positivity)
  have hdiff : ∀ i, i ≤ n → θ * w (δ i - δ 0) ≤ η * w (δ 0) / θ ^ n := by
    intro i hi
    rw [← Finset.sum_range_sub δ i]
    refine hT.sum ℕ (Finset.range i) (fun j => δ (j + 1) - δ j) _
      (by simpa using hi.trans hnB) hX ?_
    intro j hj
    have hjn : j < n := (Finset.mem_range.mp hj).trans_le hi
    have hg := hpow j hjn.le
    calc w (δ (j + 1) - δ j) ≤ η * w (δ j) := hstep j hjn
      _ ≤ η * (w (δ 0) / θ ^ j) := by
          apply mul_le_mul_of_nonneg_left _ hη0
          rw [le_div_iff₀ (by positivity), mul_comm]
          exact hg
      _ = η * w (δ 0) / θ ^ j := by ring
      _ ≤ η * w (δ 0) / θ ^ n :=
          div_le_div_of_nonneg_left (mul_nonneg hη0 (w.nonneg _)) (by positivity)
            (pow_le_pow_of_le_one hθ.le hle1 hjn.le)
  have htot : ∑ i ∈ Finset.range n, (δ i - δ 0) = -((n : F) * δ 0) := by
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have h3 := hT.sum ℕ (Finset.range n) (fun i => δ i - δ 0) (η * w (δ 0) / θ ^ n / θ)
    (by simpa using hnB) (div_nonneg hX hθ.le) (fun i hi => by
      have hd := hdiff i (Finset.mem_range.mp hi).le
      rw [le_div_iff₀ hθ, mul_comm]
      exact hd)
  rw [htot, w.map_neg, map_mul] at h3
  have hnat := hT.nat n hn hnB
  have h4 : θ ^ 2 * w (δ 0) ≤ η * w (δ 0) / θ ^ n / θ := by
    calc θ ^ 2 * w (δ 0) = θ * (θ * w (δ 0)) := by ring
      _ ≤ θ * (w (n : F) * w (δ 0)) := by gcongr
      _ ≤ _ := h3
  rw [div_div, le_div_iff₀ (by positivity)] at h4
  have h5 : θ ^ (n + 3) * w (δ 0) ≤ η * w (δ 0) := by
    calc θ ^ (n + 3) * w (δ 0) = θ ^ 2 * w (δ 0) * (θ ^ n * θ) := by ring
      _ ≤ _ := h4
  exact le_of_mul_le_mul_right h5 hw0

private lemma orbit_separation_bound {F : Type*} [Field F] (w : AbsoluteValue F ℝ)
    {B d : ℕ} {θ : ℝ} (z : Fin d → F) (s : Fin d → Fin d)
    (hT : LamSlack w B θ) (hB : d.factorial + 2 ≤ B) (hz : Function.Injective z) (hs : s ≠ id) :
    ∃ a b : Fin d, θ ^ (d.factorial + 3) ≤ w ((z a - z b)⁻¹ * (z (s a) - z (s b) - (z a - z b))) := by
  have hθ := hT.pos
  have hle1 := hT.le_one
  by_cases hinj : Function.Injective s
  · obtain ⟨a, ha⟩ : ∃ a, s a ≠ a := by
      by_contra h; push Not at h; exact hs (funext h)
    have hn : 0 < d.factorial := Nat.factorial_pos d
    have hper : s^[d.factorial] a = a := by
      let σ : Equiv.Perm (Fin d) := Equiv.ofBijective s (Finite.injective_iff_bijective.mp hinj)
      have h1 : σ ^ d.factorial = 1 := by
        have h0 := pow_card_eq_one' (x := σ)
        rwa [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin] at h0
      have h2 : (σ ^ d.factorial) a = a := by rw [h1]; rfl
      have h3 : (⇑σ) = s := rfl
      rwa [Equiv.Perm.coe_pow, h3] at h2
    let δ : ℕ → F := fun i => z (s^[i + 1] a) - z (s^[i] a)
    have hδ : ∀ i, δ i ≠ 0 := by
      intro i
      refine sub_ne_zero.mpr fun h => ha ((hinj.iterate i) ?_)
      rw [← Function.iterate_succ_apply]
      exact hz h
    have hsum : ∑ i ∈ Finset.range d.factorial, δ i = 0 :=
      (Finset.sum_range_sub (fun i => z (s^[i] a)) d.factorial).trans (by simp [hper])
    let r : ℕ → ℝ := fun j => w ((δ j)⁻¹ * (δ (j + 1) - δ j))
    have hne : (Finset.range d.factorial).Nonempty := Finset.nonempty_range_iff.mpr hn.ne'
    obtain ⟨j, -, hjmax⟩ := Finset.exists_mem_eq_sup' hne r
    have hkey : θ ^ (d.factorial + 3) ≤ r j := by
      rw [← hjmax]
      by_cases h1 : (Finset.range d.factorial).sup' hne r ≤ 1
      · refine cyclic_step_lower hT hn (by omega) (by omega) δ (hδ 0) hsum h1 ?_
        intro i hi
        have hri : r i ≤ (Finset.range d.factorial).sup' hne r :=
          Finset.le_sup' r (Finset.mem_range.mpr hi)
        calc w (δ (i + 1) - δ i) = w (δ i) * r i := by
              simp only [r]
              rw [map_mul, map_inv₀, ← mul_assoc, mul_inv_cancel₀ (w.pos (hδ i)).ne', one_mul]
          _ ≤ w (δ i) * (Finset.range d.factorial).sup' hne r :=
              mul_le_mul_of_nonneg_left hri (w.nonneg _)
          _ = (Finset.range d.factorial).sup' hne r * w (δ i) := mul_comm _ _
      · push Not at h1
        exact (pow_le_one₀ hθ.le hle1).trans h1.le
    refine ⟨s^[j + 1] a, s^[j] a, ?_⟩
    rw [← Function.iterate_succ_apply' s (j + 1), ← Function.iterate_succ_apply' s j]
    exact hkey
  · simp only [Function.Injective, not_forall] at hinj
    obtain ⟨a, b, hab, hne⟩ := hinj
    refine ⟨a, b, ?_⟩
    have hd : z a - z b ≠ 0 := sub_ne_zero.mpr fun h => hne (hz h)
    rw [hab, sub_self, zero_sub, mul_neg, inv_mul_cancel₀ hd, w.map_neg, w.map_one]
    exact pow_le_one₀ hθ.le hle1

private lemma at_most_one_small_comb {F : Type*} [Field F] {w : AbsoluteValue F ℝ} {B : ℕ}
    {θ : ℝ} (hw : LamSlack w B θ) {n : ℕ} (hn : n + 1 ≤ B) (a b : F) {l l' : ℕ}
    (hl : l ≤ n) (hl' : l' ≤ n)
    (h : w (a + l * b) < θ ^ 3 * max (w a) (w b))
    (h' : w (a + l' * b) < θ ^ 3 * max (w a) (w b)) : l = l' := by
  wlog hlt : l' < l generalizing l l'
  · rcases lt_trichotomy l l' with h₁ | h₁ | h₁
    · exact (this hl' hl h' h h₁).symm
    · exact h₁
    · exact absurd h₁ hlt
  exfalso
  let M := max (w a) (w b)
  have hθ := hw.pos
  have hθ₁ := hw.le_one
  let x := max (w (a + l * b)) (w (a + l' * b))
  have hx : x < θ ^ 3 * M := max_lt h h'
  have hdiff : θ * w (((l - l' : ℕ) : F) * b) ≤ x := by
    have key := hw.sum (Fin 2) Finset.univ ![a + l * b, -(a + l' * b)] x (by simp; omega)
      (le_trans (w.nonneg _) (le_max_left _ _)) (by
        intro i _
        fin_cases i
        · simp [x]
        · show w (-(a + l' * b)) ≤ x
          rw [w.map_neg]; exact le_max_right _ _)
    have hs : ∑ i ∈ (Finset.univ : Finset (Fin 2)), ![a + l * b, -(a + l' * b)] i =
        ((l - l' : ℕ) : F) * b := by
      rw [Fin.sum_univ_two, Nat.cast_sub hlt.le]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rwa [hs] at key
  have hnat : θ ≤ w ((l - l' : ℕ) : F) := hw.nat _ (by omega) (by omega)
  have hb : w b < θ * M := by
    have h1 : θ * (θ * w b) ≤ θ * w (((l - l' : ℕ) : F) * b) := by
      rw [w.map_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnat (w.nonneg _)) hθ.le
    have h2 : θ * (θ * w b) < θ * (θ * (θ * M)) := by
      calc θ * (θ * w b) ≤ x := h1.trans hdiff
        _ < θ ^ 3 * M := hx
        _ = θ * (θ * (θ * M)) := by ring
    exact lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_left h2 hθ.le) hθ.le
  have hM0 : 0 ≤ M := le_trans (w.nonneg _) (le_max_left _ _)
  have hpow3 : θ ^ 3 * M ≤ θ * M := by
    apply mul_le_mul_of_nonneg_right _ hM0
    calc θ ^ 3 = θ * θ ^ 2 := by ring
      _ ≤ θ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hθ.le hθ₁) hθ.le
      _ = θ := mul_one θ
  let y := max x (w b)
  have hy : y < θ * M := max_lt (lt_of_lt_of_le hx hpow3) hb
  have ha : θ * w a ≤ y := by
    have key := hw.sum (Option (Fin l)) Finset.univ (fun o => o.elim (a + l * b) fun _ => -b) y
      (by simp; omega) (le_trans (w.nonneg _) (le_max_right _ _)) (by
        intro o _
        cases o with
        | none => exact (le_max_left _ _).trans (le_max_left _ _)
        | some _ => simp [y])
    have hs : ∑ o ∈ (Finset.univ : Finset (Option (Fin l))),
        (o.elim (a + l * b) fun _ => -b) = a := by
      rw [Fintype.sum_option]
      simp only [Option.elim_none, Option.elim_some, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    rwa [hs] at key
  have ha' : w a < M := lt_of_mul_lt_mul_left (ha.trans_lt hy) hθ.le
  have hb' : w b < M := lt_of_lt_of_le hb (by nlinarith)
  exact lt_irrefl M (max_lt ha' hb')

private lemma exists_separating_nat_comb_on {F S P : Type*} [Field F] [Fintype S] [Fintype P]
    [Nonempty P] {w : AbsoluteValue F ℝ} {B : ℕ} {θ : ℝ}
    (c : S → P → F) (hw : LamSlack w B θ) (hB : Fintype.card S + 1 ≤ B) (T : Finset S) :
    ∃ t : P → ℕ, (∀ p, t p ≤ T.card * Fintype.card S) ∧
      ∀ s ∈ T, ∀ p, θ ^ (3 * T.card) * w (c s p) ≤ w (∑ r, (t r : F) * c s r) := by
  classical
  let n := Fintype.card S
  have hθ := hw.pos
  have hθ₁ := hw.le_one
  induction T using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | @insert s' T hs' ih =>
    obtain ⟨t, ht, hT⟩ := ih
    obtain ⟨p', hp'⟩ := Finite.exists_max fun p => w (c s' p)
    have hcard : (insert s' T).card ≤ n := Finset.card_le_univ _
    rw [Finset.card_insert_of_notMem hs'] at hcard ⊢
    let bad : S → Finset ℕ := fun s => (Finset.range (n + 1)).filter fun l =>
      w (∑ r, (t r : F) * c s r + l * c s p') <
        θ ^ 3 * max (w (∑ r, (t r : F) * c s r)) (w (c s p'))
    have hbad1 : ∀ s, (bad s).card ≤ 1 := by
      intro s
      rw [Finset.card_le_one]
      intro l hl l' hl'
      simp only [bad, Finset.mem_filter, Finset.mem_range] at hl hl'
      exact at_most_one_small_comb hw hB _ _ (by omega) (by omega) hl.2 hl'.2
    have hlt : ((insert s' T).biUnion bad).card < (Finset.range (n + 1)).card := by
      calc ((insert s' T).biUnion bad).card ≤ ∑ s ∈ insert s' T, (bad s).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _s ∈ insert s' T, 1 := Finset.sum_le_sum fun s _ => hbad1 s
        _ = T.card + 1 := by
            rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_insert_of_notMem hs']
        _ < n + 1 := by omega
        _ = (Finset.range (n + 1)).card := (Finset.card_range _).symm
    obtain ⟨l, hl, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hl' : l ≤ n := by rw [Finset.mem_range] at hl; omega
    have good : ∀ s ∈ insert s' T, θ ^ 3 * max (w (∑ r, (t r : F) * c s r)) (w (c s p')) ≤
        w (∑ r, (t r : F) * c s r + l * c s p') := by
      intro s hs
      by_contra hcon
      exact hnot (Finset.mem_biUnion.mpr
        ⟨s, hs, Finset.mem_filter.mpr ⟨hl, lt_of_not_ge hcon⟩⟩)
    refine ⟨fun r => t r + if r = p' then l else 0, ?_, ?_⟩
    · intro p
      have htp := ht p
      dsimp only
      split_ifs <;> nlinarith
    · intro s hs p
      have hsum : ∑ r, (((t r + if r = p' then l else 0 : ℕ) : F)) * c s r =
          ∑ r, (t r : F) * c s r + l * c s p' := by
        simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_zero, add_mul, ite_mul, zero_mul,
          Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hsum]
      have hpow : θ ^ (3 * (T.card + 1)) = θ ^ 3 * θ ^ (3 * T.card) := by
        rw [← pow_add]; ring_nf
      refine le_trans ?_ (good s hs)
      rw [hpow, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hθ.le 3)
      rcases Finset.mem_insert.mp hs with rfl | hsT
      · calc θ ^ (3 * T.card) * w (c s p) ≤ 1 * w (c s p) :=
              mul_le_mul_of_nonneg_right (pow_le_one₀ hθ.le hθ₁) (w.nonneg _)
          _ = w (c s p) := one_mul _
          _ ≤ w (c s p') := hp' p
          _ ≤ _ := le_max_right _ _
      · exact (hT s hsT p).trans (le_max_left _ _)

private lemma exists_separating_nat_comb {F S P : Type*} [Field F] [Fintype S] [Fintype P]
    (w : AbsoluteValue F ℝ) {B : ℕ} {θ : ℝ} (c : S → P → F)
    (hw : LamSlack w B θ) (hB : Fintype.card S + 2 ≤ B) :
    ∃ t : P → ℕ, (∀ p, t p ≤ Fintype.card S ^ 2) ∧
      ∀ s p, θ ^ (3 * Fintype.card S) * w (c s p) ≤ w (∑ r, (t r : F) * c s r) := by
  rcases isEmpty_or_nonempty P with _ | _
  · exact ⟨0, fun p => isEmptyElim p, fun _ p => isEmptyElim p⟩
  obtain ⟨t, ht, hT⟩ := exists_separating_nat_comb_on c hw (by omega) Finset.univ
  refine ⟨t, fun p => ?_, fun s p => ?_⟩
  · have h1 := ht p; rw [Finset.card_univ] at h1; simpa [sq] using h1
  · have h2 := hT s (Finset.mem_univ s) p; rwa [Finset.card_univ] at h2

/-! ## Section 4: Non-Archimedean Vieta Derivative Bound & Explicit Linear-Form Family -/

section NonarchimedeanVieta

private def PolyIntegralAt {F : Type*} [Field F] (w : AbsoluteValue F ℝ) (p : F[X]) : Prop :=
  ∀ n, w (p.coeff n) ≤ 1

private lemma nonarchimedean_sum_lt {F ι : Type*} [Field F] {w : AbsoluteValue F ℝ}
    (hw : IsNonarchimedean w) (s : Finset ι) (f : ι → F) {x : ℝ} (hx : 0 < x)
    (h : ∀ i ∈ s, w (f i) < x) : w (∑ i ∈ s, f i) < x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hx
  | insert c s hc ih =>
    rw [Finset.sum_insert hc]
    exact (hw _ _).trans_lt (sup_lt_iff.2 ⟨h c (Finset.mem_insert_self c s),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)⟩)

private lemma nonarchimedean_sub_le {F : Type*} [Field F] {w : AbsoluteValue F ℝ}
    (hw : IsNonarchimedean w) (x y : F) : w (x - y) ≤ w x ⊔ w y := by
  have h := hw x (-y)
  rwa [← sub_eq_add_neg, w.map_neg] at h

private lemma nonarchimedean_prod_sub_le {F ι : Type*} [Field F] {w : AbsoluteValue F ℝ}
    (hw : IsNonarchimedean w) (s : Finset ι) (x y : ι → F) {e : ℝ}
    (he : 0 ≤ e) (hx : ∀ i ∈ s, w (x i) ≤ 1) (hy : ∀ i ∈ s, w (y i) ≤ 1)
    (hxy : ∀ i ∈ s, w (x i - y i) ≤ e) :
    w (∏ i ∈ s, x i - ∏ i ∈ s, y i) ≤ e := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using he
  | insert c s hc ih =>
    have hs : ∀ i ∈ s, i ∈ insert c s := fun i hi => Finset.mem_insert_of_mem hi
    have hc' := Finset.mem_insert_self c s
    rw [Finset.prod_insert hc, Finset.prod_insert hc]
    have key : x c * ∏ i ∈ s, x i - y c * ∏ i ∈ s, y i =
        x c * (∏ i ∈ s, x i - ∏ i ∈ s, y i) + (x c - y c) * ∏ i ∈ s, y i := by ring
    rw [key]
    refine (hw _ _).trans (sup_le ?_ ?_)
    · rw [map_mul]
      calc w (x c) * w (∏ i ∈ s, x i - ∏ i ∈ s, y i) ≤ 1 * e :=
            mul_le_mul (hx c hc') (ih (fun i hi => hx i (hs i hi))
              (fun i hi => hy i (hs i hi)) (fun i hi => hxy i (hs i hi)))
              (w.nonneg _) zero_le_one
        _ = e := one_mul e
    · rw [map_mul, map_prod]
      have hp1 : ∏ i ∈ s, w (y i) ≤ 1 :=
        Finset.prod_le_one₀ (fun i _ => w.nonneg _) fun i hi => hy i (hs i hi)
      calc w (x c - y c) * ∏ i ∈ s, w (y i) ≤ e * 1 :=
            mul_le_mul (hxy c hc') hp1 (Finset.prod_nonneg fun i _ => w.nonneg _) he
        _ = e := mul_one e

private lemma PolyIntegralAt.mul {F : Type*} [Field F] {w : AbsoluteValue F ℝ}
    (hw : IsNonarchimedean w) {p r : F[X]}
    (hp : PolyIntegralAt w p) (hr : PolyIntegralAt w r) : PolyIntegralAt w (p * r) := by
  intro n
  rw [Polynomial.coeff_mul]
  refine nonarchimedean_sum_le hw _ _ zero_le_one fun x _ => ?_
  rw [map_mul]
  calc w (p.coeff x.1) * w (r.coeff x.2) ≤ 1 * 1 :=
        mul_le_mul (hp _) (hr _) (w.nonneg _) zero_le_one
    _ = 1 := one_mul 1

private lemma PolyIntegralAt.sub {F : Type*} [Field F] {w : AbsoluteValue F ℝ}
    (hw : IsNonarchimedean w) {p r : F[X]}
    (hp : PolyIntegralAt w p) (hr : PolyIntegralAt w r) : PolyIntegralAt w (p - r) := fun n => by
  rw [Polynomial.coeff_sub]
  exact (nonarchimedean_sub_le hw _ _).trans (sup_le (hp n) (hr n))

private lemma polyIntegralAt_C {F : Type*} [Field F] {w : AbsoluteValue F ℝ}
    {c : F} (hc : w c ≤ 1) : PolyIntegralAt w (Polynomial.C c) := fun n => by
  rw [Polynomial.coeff_C]; split_ifs; exact hc; simp

private lemma polyIntegralAt_X {F : Type*} [Field F] {w : AbsoluteValue F ℝ} :
    PolyIntegralAt w (Polynomial.X : F[X]) := fun n => by
  rw [Polynomial.coeff_X]; split_ifs <;> simp

private lemma polyIntegralAt_prod_X_sub_C {F ι : Type*} [Field F] {w : AbsoluteValue F ℝ}
    (hw : IsNonarchimedean w) (s : Finset ι) (z : ι → F) (hz : ∀ a, w (z a) ≤ 1) :
    PolyIntegralAt w (∏ a ∈ s, (Polynomial.X - Polynomial.C (z a))) := by
  refine Finset.prod_induction _ (PolyIntegralAt w) (fun p r hp hr => hp.mul hw hr) ?_
    fun a _ => polyIntegralAt_X.sub hw (polyIntegralAt_C (hz a))
  rw [← Polynomial.C_1]
  exact polyIntegralAt_C (by simp)

private def lagrangeNumerator {F : Type*} [Field F] {d : ℕ} (z γ : Fin d → F) : F[X] :=
  ∑ b, Polynomial.C (γ b) * ∏ a ∈ Finset.univ.erase b, (Polynomial.X - Polynomial.C (z a))

private lemma lagrangeNumerator_coeff_top {F : Type*} [Field F] {d : ℕ} (z γ : Fin d → F) :
    (lagrangeNumerator z γ).coeff (d - 1) = ∑ b, γ b := by
  rw [lagrangeNumerator, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hdeg : (∏ a ∈ Finset.univ.erase b, (Polynomial.X - Polynomial.C (z a))).natDegree = d - 1 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C (z a)]
    simp [Finset.card_erase_of_mem]
  rw [Polynomial.coeff_C_mul, ← hdeg,
    (Polynomial.monic_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C (z a)).coeff_natDegree,
    mul_one]

private lemma lagrangeNumerator_shift {F : Type*} [Field F] {d : ℕ}
    (z γ : Fin d → F) (c : F) :
    lagrangeNumerator z (fun b => γ b * (z b - c)) =
      (Polynomial.X - Polynomial.C c) * lagrangeNumerator z γ -
        Polynomial.C (∑ b, γ b) * ∏ a, (Polynomial.X - Polynomial.C (z a)) := by
  simp only [lagrangeNumerator, Finset.mul_sum, map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ (fun a => Polynomial.X - Polynomial.C (z a))
    (Finset.mem_univ b)]
  simp only [map_mul, map_sub]
  ring

private lemma nonarchimedean_vieta_deriv_lt {F : Type*} [Field F] (w : AbsoluteValue F ℝ)
    {d : ℕ} {q : ℝ} (z β : Fin d → F) (hw : IsNonarchimedean w) (hq : 1 < q)
    (hn : ∀ n : ℕ, 0 < n → n ≤ d → w n = 1) (hz : ∀ a, w (z a) ≤ 1)
    (hs : ∀ i, w (vietaDerivCoeff z β i) ≤ 1)
    (hβ : ∀ a b, w (β a - β b) ≤ q * w (z a - z b)) (a : Fin d) :
    w (β a) < q := by
  by_contra hlt
  have hM : q ≤ w (β a) := not_lt.1 hlt
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hM0 : 0 < w (β a) := hq0.trans_le hM
  let U := Finset.univ.filter (fun c : Fin d => ¬ w (z c - z a) < 1)
  let N := Finset.univ.filter (fun b : Fin d => w (z b - z a) < 1)
  let ΦU : Finset (Fin d) → Fin d → F := fun S b => β b * ∏ c ∈ S, (z b - z c)
  have h0 : PolyIntegralAt w (lagrangeNumerator z β) := fun n => by
    by_cases hnd : n < d
    · have hi := hs ⟨n, hnd⟩
      have heq : vietaDerivCoeff z β ⟨n, hnd⟩ = -(lagrangeNumerator z β).coeff n := by
        unfold vietaDerivCoeff lagrangeNumerator; rw [Polynomial.coeff_neg]
      rwa [heq, w.map_neg] at hi
    · have hzero : (lagrangeNumerator z β).coeff n = 0 := by
        rw [lagrangeNumerator, Polynomial.finsetSum_coeff]
        refine Finset.sum_eq_zero fun b _ => ?_
        have hdeg : (∏ c ∈ Finset.univ.erase b,
            (Polynomial.X - Polynomial.C (z c))).natDegree = d - 1 := by
          rw [Polynomial.natDegree_prod_of_monic _ _ fun c _ => Polynomial.monic_X_sub_C (z c)]
          simp [Finset.card_erase_of_mem]
        have := b.pos
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
      rw [hzero]; simp
  have hIU : ∀ S : Finset (Fin d), PolyIntegralAt w (lagrangeNumerator z (ΦU S)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have he : ΦU ∅ = β := funext fun b => by simp [ΦU]
      rw [he]; exact h0
    | @insert c S hc ih =>
      have he : ΦU (insert c S) = fun b => ΦU S b * (z b - z c) := by
        funext b; simp only [ΦU, Finset.prod_insert hc]; ring
      rw [he, lagrangeNumerator_shift, ← lagrangeNumerator_coeff_top]
      exact ((polyIntegralAt_X.sub hw (polyIntegralAt_C (hz c))).mul hw ih).sub hw
        ((polyIntegralAt_C (ih _)).mul hw (polyIntegralAt_prod_X_sub_C hw _ z hz))
  have hint : w (∑ b, ΦU U b) ≤ 1 := by
    rw [← lagrangeNumerator_coeff_top]
    exact hIU U (d - 1)
  have hsupp : ∑ b, ΦU U b = ∑ b ∈ N, ΦU U b := by
    dsimp only [N]
    rw [Finset.sum_filter_of_ne]
    intro b _ hb
    by_contra hb'
    exact hb (mul_eq_zero_of_right _
      (Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb'⟩) (sub_self _)))
  have hfac : w (∏ c ∈ U, (z a - z c)) = 1 := by
    rw [map_prod]
    refine Finset.prod_eq_one fun c hc => ?_
    have hc' : ¬ w (z c - z a) < 1 := (Finset.mem_filter.1 hc).2
    refine le_antisymm ((nonarchimedean_sub_le hw _ _).trans (sup_le (hz a) (hz c))) ?_
    rw [w.map_sub]; exact not_lt.1 hc'
  have herr : ∀ b ∈ N, w (ΦU U b - β a * ∏ c ∈ U, (z a - z c)) < w (β a) := by
    intro b hb
    have hb' : w (z b - z a) < 1 := (Finset.mem_filter.1 hb).2
    have split : ΦU U b - β a * ∏ c ∈ U, (z a - z c) =
        (β b - β a) * ∏ c ∈ U, (z b - z c) +
          β a * (∏ c ∈ U, (z b - z c) - ∏ c ∈ U, (z a - z c)) := by
      simp only [ΦU]; ring
    rw [split]
    refine (hw _ _).trans_lt (sup_lt_iff.2 ⟨?_, ?_⟩)
    · rw [map_mul, map_prod]
      have hp1 : ∏ c ∈ U, w (z b - z c) ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ => w.nonneg _) fun c _ =>
          (nonarchimedean_sub_le hw _ _).trans (sup_le (hz b) (hz c))
      calc w (β b - β a) * ∏ c ∈ U, w (z b - z c) ≤ w (β b - β a) * 1 :=
            mul_le_mul_of_nonneg_left hp1 (w.nonneg _)
        _ = w (β b - β a) := mul_one _
        _ ≤ q * w (z b - z a) := hβ b a
        _ < q := mul_lt_of_lt_one_right hq0 hb'
        _ ≤ w (β a) := hM
    · rw [map_mul]
      have hd : w (∏ c ∈ U, (z b - z c) - ∏ c ∈ U, (z a - z c)) ≤ w (z b - z a) :=
        nonarchimedean_prod_sub_le hw U _ _ (w.nonneg _)
          (fun c _ => (nonarchimedean_sub_le hw _ _).trans (sup_le (hz b) (hz c)))
          (fun c _ => (nonarchimedean_sub_le hw _ _).trans (sup_le (hz a) (hz c)))
          (fun c _ => by rw [sub_sub_sub_cancel_right])
      calc w (β a) * w (∏ c ∈ U, (z b - z c) - ∏ c ∈ U, (z a - z c)) ≤ w (β a) * w (z b - z a) :=
            mul_le_mul_of_nonneg_left hd (w.nonneg _)
        _ < w (β a) * 1 := mul_lt_mul_of_pos_left hb' hM0
        _ = w (β a) := mul_one _
  have haN : a ∈ N := by simp [N]
  have hcard : w (N.card : F) = 1 :=
    hn _ (Finset.card_pos.2 ⟨a, haN⟩) ((Finset.card_filter_le _ _).trans (by simp))
  have hsplit : ∑ b ∈ N, ΦU U b = (N.card : F) * (β a * ∏ c ∈ U, (z a - z c)) +
      ∑ b ∈ N, (ΦU U b - β a * ∏ c ∈ U, (z a - z c)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
  have hmain : w (β a) ≤ w (∑ b, ΦU U b) := by
    rw [hsupp, hsplit]
    have hlt_err := nonarchimedean_sum_lt hw _ _ hM0 herr
    have heq_lead : w ((N.card : F) * (β a * ∏ c ∈ U, (z a - z c))) = w (β a) := by
      rw [map_mul, map_mul, hcard, hfac, one_mul, mul_one]
    have htri := hw ((N.card : F) * (β a * ∏ c ∈ U, (z a - z c)) +
      ∑ b ∈ N, (ΦU U b - β a * ∏ c ∈ U, (z a - z c)))
      (-(∑ b ∈ N, (ΦU U b - β a * ∏ c ∈ U, (z a - z c))))
    rw [add_neg_cancel_right, w.map_neg, heq_lead] at htri
    rcases le_sup_iff.1 htri with h1 | h2
    · exact h1
    · exact absurd h2 (not_le.2 hlt_err)
  linarith

end NonarchimedeanVieta

private lemma separable_vieta_interp (d : ℕ) (P : ℚ[X]) (v : Fin d → ℚ) (hP : P.Separable) :
    ∃ R : ℚ[X], ∀ (F : Type*) [Field F] [CharZero F] (z : Fin d → F),
      P.map (algebraMap ℚ F) = ∏ a, (Polynomial.X - Polynomial.C (z a)) →
        (vietaDerivCoeff z fun a => Polynomial.aeval (z a) R) = fun i => (v i : F) := by
  obtain ⟨a, b, hab⟩ := hP
  let V : ℚ[X] := ∑ i : Fin d, Polynomial.C (v i) * Polynomial.X ^ (i : ℕ)
  refine ⟨-(V * b), ?_⟩
  intro F _ _ z hz
  classical
  let VF : F[X] := ∑ i : Fin d, Polynomial.C ((v i : F)) * Polynomial.X ^ (i : ℕ)
  have hV : V.map (algebraMap ℚ F) = VF := by simp [V, VF, Polynomial.map_sum]
  have hab' : a.map (algebraMap ℚ F) * P.map (algebraMap ℚ F) +
      b.map (algebraMap ℚ F) * Polynomial.derivative (P.map (algebraMap ℚ F)) = 1 := by
    rw [Polynomial.derivative_map]
    simpa using congrArg (Polynomial.map (algebraMap ℚ F)) hab
  let Q : F[X] := ∏ c, (Polynomial.X - Polynomial.C (z c))
  let RF : F[X] := (-(V * b)).map (algebraMap ℚ F)
  let S : F[X] := ∑ c, Polynomial.C (RF.eval (z c)) *
    ∏ c' ∈ Finset.univ.erase c, (Polynomial.X - Polynomial.C (z c'))
  have hβ : (fun c => Polynomial.aeval (z c) (-(V * b))) = fun c => RF.eval (z c) := by
    funext c; rw [Polynomial.eval_map_algebraMap]
  have hdvd1 : Q ∣ S - RF * Polynomial.derivative Q := by
    dsimp only [Q, S]
    rw [Polynomial.derivative_prod_finset, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun c _ => ?_
    obtain ⟨k, hk⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (a := z c) (p := RF)
    refine ⟨-k, ?_⟩
    rw [← Finset.mul_prod_erase Finset.univ (fun c' => Polynomial.X - Polynomial.C (z c'))
      (Finset.mem_univ c)]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
      sub_zero, mul_one]
    linear_combination (-(∏ c' ∈ Finset.univ.erase c, (Polynomial.X - Polynomial.C (z c')))) * hk
  have hdvd : Q ∣ S + VF := by
    have h₂ : S + VF = (S - RF * Polynomial.derivative Q) + VF * a.map (algebraMap ℚ F) * Q := by
      dsimp only [Q] at *
      rw [← hz]
      have hRF : RF = -(VF * b.map (algebraMap ℚ F)) := by
        simp [RF, Polynomial.map_neg, Polynomial.map_mul, hV]
      rw [hRF]
      linear_combination (-VF) * hab'
    rw [h₂]
    exact dvd_add hdvd1 (dvd_mul_left _ _)
  have hdeg : Polynomial.degree (S + VF) < Polynomial.degree Q := by
    have hdegQ : Polynomial.degree Q = d := by simp [Q, Polynomial.degree_prod]
    rw [hdegQ, ← Polynomial.mem_degreeLT]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun c _ => ?_)
      (Polynomial.mem_degreeLT.mpr (Polynomial.degree_sum_fin_lt _))
    rw [Polynomial.mem_degreeLT]
    have h₁ : (Polynomial.C (RF.eval (z c)) *
        ∏ c' ∈ Finset.univ.erase c, (Polynomial.X - Polynomial.C (z c'))).natDegree ≤ d - 1 := by
      refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
      simp [Finset.card_erase_of_mem]
    have h₂ : d - 1 < d := Nat.sub_lt c.pos one_pos
    exact Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast h₁.trans_lt h₂)
  have hS : -S = VF := by
    have h0 := Polynomial.eq_zero_of_dvd_of_degree_lt hdvd hdeg
    linear_combination -h0
  funext i
  rw [hβ]
  change (-S).coeff (i : ℕ) = (v i : F)
  rw [hS]
  simp [VF, Fin.val_inj]

private lemma exists_splitting_numberField (x : ℂ) (d : ℕ)
    (hx : IsIntegral ℚ x) (hd : (minpoly ℚ x).natDegree = d) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : F →+* ℂ) (z : Fin d → F),
      Function.Injective z ∧
        (minpoly ℚ x).map (algebraMap ℚ F) = ∏ a, (Polynomial.X - Polynomial.C (z a)) := by
  classical
  let P := minpoly ℚ x
  let F := P.SplittingField
  have hP : P.Monic := minpoly.monic hx
  have hsep : P.Separable := (minpoly.irreducible hx).separable
  let Q := P.map (algebraMap ℚ F)
  have hsplit : Q.Splits := Polynomial.SplittingField.splits P
  have hnodup : Q.roots.Nodup := Polynomial.nodup_roots hsep.map
  have hcard : Multiset.card Q.roots = Q.natDegree := hsplit.natDegree_eq_card_roots.symm
  have hQdeg : Q.natDegree = d := by rw [Polynomial.natDegree_map, hd]
  have hprod : (Q.roots.map fun r => Polynomial.X - Polynomial.C r).prod = Q :=
    Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hP.map _) hcard
  let S := Q.roots.toFinset
  have hS : Fintype.card S = d := by
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup hnodup, hcard, hQdeg]
  let e : Fin d ≃ S := (Fintype.equivFinOfCardEq hS).symm
  have hFD : FiniteDimensional ℚ F := Polynomial.IsSplittingField.finiteDimensional F P
  have hNF : NumberField F := NumberField.of_module_finite ℚ F
  refine ⟨F, inferInstance, hNF, (IsAlgClosed.lift : F →ₐ[ℚ] ℂ).toRingHom,
    fun a => (e a : F), Subtype.val_injective.comp e.injective, ?_⟩
  change Q = _
  rw [Equiv.prod_comp e (fun r : S => Polynomial.X - Polynomial.C (r : F)),
    Finset.prod_coe_sort S (fun r => Polynomial.X - Polynomial.C r),
    Finset.prod_eq_multiset_prod, Multiset.toFinset_val, hnodup.dedup, hprod]

/-- Auxiliary polynomial index type for `(d, n)` linear-form dual-number bounds. -/
abbrev AuxIdx (d n : ℕ) : Type :=
  Fin d ⊕
    ((Fin d → Fin (2 * (n + 1) + 1)) ×
      (Option (Option (Fin d × Fin d)) → Fin (d ^ d + 1)))

/-- Explicit slack scale `B(d, n)` for `AuxIdx d n`. -/
def slackScale (d n : ℕ) : ℕ :=
  max (n + 1)
    (max ((d * d + 2) ^ (d ^ d))
      (max (d.factorial + 2)
        (max (d ^ d + 2)
          (max ((d ^ d) ^ 2)
            (max (d * d + 2)
              (4 + 3 * d ^ d + (2 + (d.factorial + 3) + 3 * d ^ d) * d ^ d)))))) + 1

def singleAuxFamily {d : ℕ} (x : MvPolynomial (Fin d) ℤ)
    (i : Option (Option (Fin d × Fin d)) → Fin (d ^ d + 1)) : MvPolynomial (Fin d) ℤ :=
  let y : Option (Fin d × Fin d) → MvPolynomial (Fin d) ℤ :=
    fun o => o.elim x fun ab => MvPolynomial.X ab.1 - MvPolynomial.X ab.2
  let x' : Option (Option (Fin d × Fin d)) → MvPolynomial (Fin d) ℤ :=
    fun o => o.elim 1 y
  symmFamilyPoly x' (Finsupp.equivFunOnFinite.symm fun o => (i o : ℕ))

/-- Explicit finite family of auxiliary integer polynomials in `d` variables. -/
def auxPolyFamily (d n : ℕ) : AuxIdx d n → MvPolynomial (Fin d) ℤ :=
  let lam : (Fin d → Fin (2 * (n + 1) + 1)) → Fin d → ℤ :=
    fun f a => ((f a : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ)
  Sum.elim MvPolynomial.X fun p =>
    singleAuxFamily (∑ a : Fin d, MvPolynomial.C (lam p.1 a) * MvPolynomial.X a) p.2

lemma auxPolyFamily_contains_X (d n : ℕ) (a : Fin d) :
    auxPolyFamily d n (Sum.inl a) = MvPolynomial.X a := rfl

private lemma singleAuxFamily_dual_bound {d B : ℕ} (x : MvPolynomial (Fin d) ℤ)
    (hb2 : (d * d + 2) ^ (d ^ d) ≤ B) (hb3 : d.factorial + 2 ≤ B)
    (hb4 : d ^ d + 2 ≤ B) (hb5 : (d ^ d) ^ 2 ≤ B) (hb6 : d * d + 1 ≤ B)
    (hb7 : 4 + 3 * d ^ d + (2 + (d.factorial + 3) + 3 * d ^ d) * d ^ d ≤ B)
    {F : Type*} [Field F] (w : AbsoluteValue F ℝ) {θ Λ : ℝ}
    (z β : Fin d → F) (r : F) (hT : LamSlack w B θ)
    (hz : Function.Injective z) (hΛ : 0 ≤ Λ)
    (hf : ∀ i : Option (Option (Fin d × Fin d)) → Fin (d ^ d + 1),
      w (derivEval (vietaCoeff z) (vietaDerivCoeff z β) (singleAuxFamily x i)) ≤
        Λ * w (MvPolynomial.aeval (vietaCoeff z) (singleAuxFamily x i)))
    (hr : w (r * MvPolynomial.aeval z x) ≤ 1) :
    θ ^ B * w (r * derivEval z β x) ≤ Λ := by
  classical
  let y : Option (Fin d × Fin d) → MvPolynomial (Fin d) ℤ :=
    fun o => o.elim x fun ab => MvPolynomial.X ab.1 - MvPolynomial.X ab.2
  let x' : Option (Option (Fin d × Fin d)) → MvPolynomial (Fin d) ℤ :=
    fun o => o.elim 1 y
  let ρ : Option (Fin d × Fin d) → F :=
    fun o => o.elim r fun ab => (z ab.1 - z ab.2)⁻¹
  have hcardS : Fintype.card (Fin d → Fin d) = d ^ d := by simp
  have hcardP : Fintype.card (Option (Option (Fin d × Fin d))) = d * d + 2 := by
    simp [Fintype.card_option, Fintype.card_prod]
  let u : (Fin d → Fin d) → Option (Fin d × Fin d) → F :=
    fun s p => ρ p * MvPolynomial.aeval (z ∘ s) (y p)
  let u' : Option (Fin d × Fin d) → F :=
    fun p => ρ p * derivEval z β (y p)
  have hu : ∀ p, w (u id p) ≤ 1 := by
    rintro (_ | ⟨a, b⟩)
    · exact hr
    · by_cases hab : z a - z b = 0
      · simp [u, ρ, hab]
      · simp [u, ρ, y, hab]
  have hsep : ∀ s : Fin d → Fin d, s ≠ id →
      ∃ p, θ ^ (d.factorial + 3) ≤ w (u s p - u id p) := by
    intro s hs
    obtain ⟨a, b, hab⟩ := orbit_separation_bound w z s hT hb3 hz hs
    refine ⟨some (a, b), hab.trans (le_of_eq ?_)⟩
    simp only [u, ρ, y, Option.elim_some, map_sub, MvPolynomial.aeval_X,
      Function.comp_apply, id_eq, mul_sub]
  obtain ⟨t, ht, good⟩ := exists_separating_nat_comb w
    (fun (s : Fin d → Fin d) p => if s = id then u' p else u s p - u id p)
    hT (by rw [hcardS]; exact hb4)
  let k := 3 * Fintype.card (Fin d → Fin d)
  let j := d.factorial + 3
  have hθ := hT.pos
  have hκ : 1 ≤ θ⁻¹ := (one_le_inv₀ hθ).2 hT.le_one
  have hκ0 : 0 ≤ θ⁻¹ := zero_le_one.trans hκ
  let L : (Fin d → Fin d) → ℝ := fun s => w (∑ p, (t p : F) * (u s p - u id p))
  have hgood : ∀ s, s ≠ id → ∀ p, θ ^ k * w (u s p - u id p) ≤ L s := fun s hs p => by
    simpa only [ite_eq_right hs] using good s p
  have hone : ∀ s, s ≠ id → 1 ≤ θ⁻¹ ^ (j + k) * L s := fun s hs => by
    obtain ⟨p, hp⟩ := hsep s hs
    rw [inv_pow, le_inv_mul_iff₀ (pow_pos hθ _)]
    refine le_trans ?_ (hgood s hs p)
    rw [mul_one, pow_add, mul_comm]
    exact mul_le_mul_of_nonneg_left hp (by positivity)
  have hpos : ∀ s, s ≠ id → 0 < L s := fun s hs =>
    pos_of_mul_pos_left (a := L s) (b := θ⁻¹ ^ (j + k)) (by linarith [hone s hs]) (by positivity)
  have hsum_inv : ∀ {ι : Type} (s : Finset ι) (a : ι → F) {x : ℝ},
      s.card ≤ B → 0 ≤ x → (∀ i ∈ s, w (a i) ≤ x) → w (∑ i ∈ s, a i) ≤ θ⁻¹ * x := by
    intro ι s a x hs hx ha
    rw [le_inv_mul_iff₀ hθ]
    exact hT.sum ι s a x hs hx ha
  have htw : ∀ p, w (t p : F) ≤ θ⁻¹ := by
    intro p
    have hpB : t p ≤ B := (ht p).trans (by rw [hcardS]; exact hb5)
    have := hsum_inv (Finset.range (t p)) (fun _ => (1 : F)) (x := 1)
      (by simpa using hpB) zero_le_one (fun _ _ => by simp)
    simpa using this
  have hterm : ∀ p, w ((t p : F) * u id p) ≤ θ⁻¹ := fun p => by
    rw [map_mul]
    exact (mul_le_mul (htw p) (hu p) (w.nonneg _) hκ0).trans (mul_one _).le
  have hsum_id : w (∑ p, (t p : F) * u id p) ≤ θ⁻¹ ^ 2 := by
    have hcard_opt : (Finset.univ : Finset (Option (Fin d × Fin d))).card ≤ B := by
      simp [Fintype.card_option, Fintype.card_prod]; omega
    exact (hsum_inv Finset.univ _ hcard_opt hκ0 fun p _ => hterm p).trans (sq _).ge
  let M : (Fin d → Fin d) → ℝ := fun s =>
    if s = id then θ⁻¹ ^ 2 else θ⁻¹ ^ (2 + j + k) * L s
  have hM0 : ∀ s, 0 ≤ M s := fun s => by
    dsimp only [M]; split_ifs with hs
    · positivity
    · exact mul_nonneg (by positivity) (hpos s hs).le
  have hM_bound : ∀ s, w (∑ p, (t p : F) * u id p) ≤ M s ∧
      ∀ p, w ((t p : F) * u s p) ≤ M s := by
    intro s
    by_cases hs : s = id
    · subst hs; simp only [M, ite_true]
      exact ⟨hsum_id, fun p => (hterm p).trans (by nlinarith)⟩
    · simp only [M, ite_eq_right hs]
      have e : θ⁻¹ ^ (2 + j + k) * L s = θ⁻¹ * (θ⁻¹ * (θ⁻¹ ^ (j + k) * L s)) := by ring
      refine ⟨hsum_id.trans ?_, fun p => ?_⟩
      · rw [e, ← mul_assoc, ← sq]
        exact le_mul_of_one_le_right (by positivity) (hone s hs)
      · have h₁ : w (u s p - u id p) ≤ θ⁻¹ ^ (j + k) * L s := by
          have hg := hgood s hs p
          have hg' : w (u s p - u id p) ≤ θ⁻¹ ^ k * L s := by
            rw [inv_pow, le_inv_mul_iff₀ (pow_pos hθ k)]
            exact hg
          exact hg'.trans (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ hκ (Nat.le_add_left k j)) (hpos s hs).le)
        have h₂ : w (u s p) ≤ θ⁻¹ * (θ⁻¹ ^ (j + k) * L s) := by
          have hadd := hsum_inv (s := Finset.univ)
            (a := fun b : Bool => if b then u s p - u id p else u id p)
            (x := θ⁻¹ ^ (j + k) * L s) (by simp; omega)
            (mul_nonneg (by positivity) (hpos s hs).le)
            (fun b _ => by cases b; exact (hu p).trans (hone s hs); exact h₁)
          have hbe : (∑ b : Bool, if b then u s p - u id p else u id p) = u s p := by
            simp
          rwa [hbe] at hadd
        rw [e, map_mul]
        exact mul_le_mul (htw p) h₂ (w.nonneg _) hκ0
  have hb_prod := dual_homog_product_bound w
    (fun (s : Fin d → Fin d) o => MvPolynomial.aeval (z ∘ s) (x' o))
    (fun (s : Fin d → Fin d) o => derivEval (z ∘ s) (β ∘ s) (x' o))
    (fun o => o.elim (-∑ p, (t p : F) * (ρ p * MvPolynomial.aeval z (y p)))
      fun p => (t p : F) * ρ p)
    M id hT (by rw [hcardP, hcardS]; exact hb2) hΛ hM0 ?_ ?_ ?_
  · have hkey : θ ^ 2 * (w (∑ p, (t p : F) * u' p) *
        ∏ s ∈ Finset.univ.erase id, L s) ≤ Λ * ∏ s, M s := by
      refine le_trans (le_of_eq ?_) hb_prod
      congr 2
      · congr 1
        rw [Fintype.sum_option (α := Option (Fin d × Fin d))]
        dsimp only [x', u', Option.elim]
        simp only [Function.comp_id]
        rw [show derivEval z β (1 : MvPolynomial (Fin d) ℤ) = 0 by simp [derivEval],
          zero_mul, zero_add]
        exact Finset.sum_congr rfl fun p _ => by ring
      · refine Finset.prod_congr rfl fun s _ => congrArg w ?_
        rw [Fintype.sum_option (α := Option (Fin d × Fin d))]
        dsimp only [x', u, L, Option.elim]
        simp only [Function.comp_id]
        rw [map_one, one_mul, neg_add_eq_sub, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun p _ => by ring
    have hprod_pos : 0 < ∏ s ∈ Finset.univ.erase id, L s :=
      Finset.prod_pos fun s hs => hpos s (Finset.ne_of_mem_erase hs)
    have hM_prod : (∏ s, M s) ≤
        θ⁻¹ ^ (2 + (2 + j + k) * Fintype.card (Fin d → Fin d)) *
          ∏ s ∈ Finset.univ.erase id, L s := by
      dsimp only [M]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ id), ite_eq_left rfl,
        Finset.prod_congr rfl fun s hs => ite_eq_right (Finset.ne_of_mem_erase hs),
        Finset.prod_mul_distrib, Finset.prod_const, ← pow_mul, ← mul_assoc, ← pow_add]
      refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hκ ?_) hprod_pos.le
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Finset.card_le_univ _)) 2
    have h₃ : θ ^ 2 * w (∑ p, (t p : F) * u' p) ≤
        θ⁻¹ ^ (2 + (2 + j + k) * Fintype.card (Fin d → Fin d)) * Λ := by
      refine le_of_mul_le_mul_right ?_ hprod_pos
      refine le_trans (le_of_eq (mul_assoc _ _ _)) (hkey.trans ?_)
      exact (mul_le_mul_of_nonneg_left hM_prod hΛ).trans (le_of_eq (by ring))
    have h₄ : θ ^ k * w (u' none) ≤ w (∑ p, (t p : F) * u' p) := by
      simpa only [ite_true] using good id none
    rw [inv_pow, le_inv_mul_iff₀ (pow_pos hθ _)] at h₃
    have h₅ : θ ^ (4 + 3 * d ^ d + (2 + (d.factorial + 3) + 3 * d ^ d) * d ^ d) *
        w (r * derivEval z β x) ≤ Λ := by
      have hu'0 : u' none = r * derivEval z β x := rfl
      rw [← hu'0]
      refine le_trans ?_ h₃
      have hexp : 4 + 3 * d ^ d + (2 + (d.factorial + 3) + 3 * d ^ d) * d ^ d =
          (2 + (2 + j + k) * Fintype.card (Fin d → Fin d)) + 2 + k := by
        dsimp only [j, k]; rw [hcardS]; ring
      rw [hexp, pow_add, pow_add]
      calc (θ ^ (2 + (2 + j + k) * Fintype.card (Fin d → Fin d)) * θ ^ 2 * θ ^ k) * w (u' none)
          = θ ^ (2 + (2 + j + k) * Fintype.card (Fin d → Fin d)) *
              (θ ^ 2 * (θ ^ k * w (u' none))) := by ring
        _ ≤ θ ^ (2 + (2 + j + k) * Fintype.card (Fin d → Fin d)) *
              (θ ^ 2 * w (∑ p, (t p : F) * u' p)) := by gcongr
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hθ.le hT.le_one hb7)
      (w.nonneg _)).trans h₅
  · intro α
    by_cases hα : ∃ o, d ^ d < α o
    · obtain ⟨o, ho⟩ := hα
      have hzero_coeff : (∏ s : Fin d → Fin d, ∑ o',
          MvPolynomial.C (dualVec (fun o'' => MvPolynomial.aeval (z ∘ s) (x' o''))
            (fun o'' => derivEval (z ∘ s) (β ∘ s) (x' o'')) o') *
            MvPolynomial.X o').coeff α = 0 := by
        rw [prod_sum_C_X_eq, coeff_sum_monomial_filter]
        refine Finset.sum_eq_zero fun φ hφ => ?_
        exfalso
        have h1 := DFunLike.congr_fun (Finset.mem_filter.1 hφ).2 o
        have h2 : multiIdx φ o ≤ d ^ d := by
          simp only [multiIdx, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
          calc (∑ s : Fin d → Fin d, if φ s = o then 1 else 0)
              ≤ ∑ _s : Fin d → Fin d, 1 := Finset.sum_le_sum fun s _ => by split_ifs <;> omega
            _ = d ^ d := by simp [hcardS]
        omega
      rw [hzero_coeff]; simp
    · have hα' : ∀ o, α o < d ^ d + 1 := fun o =>
        Nat.lt_succ_of_le (not_lt.1 fun ho => hα ⟨o, ho⟩)
      let idx : Option (Option (Fin d × Fin d)) → Fin (d ^ d + 1) :=
        fun o => ⟨α o, hα' o⟩
      have hidx : (Finsupp.equivFunOnFinite.symm fun o => (idx o : ℕ)) = α := by
        ext o; simp [idx]
      have heq : (∏ s : Fin d → Fin d, ∑ o',
          MvPolynomial.C (dualVec (fun o'' => MvPolynomial.aeval (z ∘ s) (x' o''))
            (fun o'' => derivEval (z ∘ s) (β ∘ s) (x' o'')) o') *
            MvPolynomial.X o').coeff α =
          inl (MvPolynomial.aeval (vietaCoeff z) (singleAuxFamily x idx)) +
            inr (derivEval (vietaCoeff z) (vietaDerivCoeff z β) (singleAuxFamily x idx)) := by
        have h1 := aeval_symmFamilyPoly x' (dualVec z β) α
        rw [vietaCoeff_dualVec] at h1
        have h2 := aeval_dualVec (vietaCoeff z) (vietaDerivCoeff z β) (symmFamilyPoly x' α)
        erw [h2] at h1
        unfold singleAuxFamily
        dsimp only [y, x']
        rw [hidx, h1]
        refine congrArg
          (fun Q : MvPolynomial (Option (Option (Fin d × Fin d))) (DualNumber F) => Q.coeff α) ?_
        refine Finset.prod_congr rfl fun s _ => Finset.sum_congr rfl fun o' _ => ?_
        congr 2
        change inl (MvPolynomial.aeval (z ∘ s) (x' o')) + inr (derivEval (z ∘ s) (β ∘ s) (x' o')) =
          MvPolynomial.aeval (dualVec z β ∘ s) (x' o')
        have hds : dualVec (z ∘ s) (β ∘ s) = (dualVec z β) ∘ s := rfl
        rw [← hds]
        exact (aeval_dualVec (z ∘ s) (β ∘ s) (x' o')).symm
      rw [heq]
      simpa using hf idx
  · rintro s (_ | p)
    · simp only [x', Option.elim_none, map_one, one_mul, w.map_neg]
      exact (hM_bound s).1
    · refine le_trans (le_of_eq (congrArg w ?_)) ((hM_bound s).2 p)
      dsimp only [x', u, Option.elim]; ring
  · rw [Fintype.sum_option (α := Option (Fin d × Fin d))]
    dsimp only [x', u, Option.elim]
    simp only [Function.comp_id]
    rw [map_one, one_mul, neg_add_eq_zero]
    exact Finset.sum_congr rfl fun p _ => by ring

private lemma auxPolyFamily_linear_bound (d n : ℕ) (lam : Fin d → ℤ)
    (hlam : ∀ a, (lam a).natAbs ≤ n + 1)
    {F : Type*} [Field F] (w : AbsoluteValue F ℝ) {θ Λ : ℝ}
    (z β : Fin d → F) (r : F) (hT : LamSlack w (slackScale d n) θ)
    (hz : Function.Injective z) (hΛ : 0 ≤ Λ)
    (hf : ∀ φ : AuxIdx d n,
      w (derivEval (vietaCoeff z) (vietaDerivCoeff z β) (auxPolyFamily d n φ)) ≤
        Λ * w (MvPolynomial.aeval (vietaCoeff z) (auxPolyFamily d n φ)))
    (hr : w (r * MvPolynomial.aeval z (∑ a : Fin d, MvPolynomial.C (lam a) * MvPolynomial.X a)) ≤ 1) :
    θ ^ slackScale d n *
      w (r * derivEval z β (∑ a : Fin d, MvPolynomial.C (lam a) * MvPolynomial.X a)) ≤ Λ := by
  let f : Fin d → Fin (2 * (n + 1) + 1) := fun a =>
    ⟨(lam a + ((n + 1 : ℕ) : ℤ)).toNat, by have := hlam a; omega⟩
  have hf_eq : ∀ a, ((f a : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ) = lam a := by
    intro a; have := hlam a; dsimp only [f]; omega
  have hb2 : (d * d + 2) ^ (d ^ d) ≤ slackScale d n := by
    unfold slackScale; omega
  have hb3 : d.factorial + 2 ≤ slackScale d n := by
    unfold slackScale; omega
  have hb4 : d ^ d + 2 ≤ slackScale d n := by
    unfold slackScale; omega
  have hb5 : (d ^ d) ^ 2 ≤ slackScale d n := by
    unfold slackScale; omega
  have hb6 : d * d + 1 ≤ slackScale d n := by
    unfold slackScale; omega
  have hb7 : 4 + 3 * d ^ d + (2 + (d.factorial + 3) + 3 * d ^ d) * d ^ d ≤ slackScale d n := by
    unfold slackScale; omega
  refine singleAuxFamily_dual_bound _ hb2 hb3 hb4 hb5 hb6 hb7 w z β r hT hz hΛ (fun i => ?_) hr
  have hspec := hf (Sum.inr (f, i))
  dsimp only [auxPolyFamily, Sum.elim_inr] at hspec
  simp_rw [hf_eq] at hspec
  exact hspec

/-! ## Section 5: Unramified Radical Integrality, Dual-Number Rigidity & Short Fibre Generators -/

/-- Fibrewise zero-sum condition along `π : Fin n → Fin n`. -/
def FibreZero {n : ℕ} {F : Type*} [Field F] (π : Fin n → Fin n) (y : Fin n → F) : Prop :=
  ∀ a, ∑ b ∈ Finset.univ.filter (fun b => π b = a), y b = 0

/-- Radical `q`-integrality outside `m` on `ℚ[x]`. -/
def UnramifiedRadicalCond (m : ℕ) (x : ℂ) : Prop :=
  ∀ (R : ℚ[X]) (q k : ℕ), q.Prime → ¬ q ∣ m →
    IsIntegral ℤ (Polynomial.aeval x R ^ (k + 1) / (q : ℂ)) →
      IsIntegral ℤ (Polynomial.aeval x R / (q : ℂ))

/-- Minimal-norm algebraic-integer conjugate tuple with fibre-sum zero and unramified radical. -/
structure MinimalFibreTuple {n : ℕ} (m : ℕ) (π : Fin (n + 1) → Fin (n + 1))
    (z : Fin (n + 1) → ℂ) : Prop where
  integral : IsIntegral ℤ (z 0)
  conjugate : ∀ x : ℂ, Polynomial.aeval x (minpoly ℚ (z 0)) = 0 ↔ ∃ b, z b = x
  fibre : FibreZero π z
  ne : z 0 ≠ 0
  least : ∀ R : ℚ[X], IsIntegral ℤ (Polynomial.aeval (z 0) R) →
    (FibreZero π fun b => Polynomial.aeval (z b) R) →
    ‖fun b => Polynomial.aeval (z b) R‖ < ‖z‖ → Polynomial.aeval (z 0) R = 0
  radical : UnramifiedRadicalCond m (z 0)

section FinitePlacePadic

private def placeChar {F : Type*} [Field F] [NumberField F] (w : FinitePlace F) : ℕ :=
  ringChar (𝓞 F ⧸ w.maximalIdeal.asIdeal)

private lemma natCast_mem_maximalIdeal_iff {F : Type*} [Field F] [NumberField F]
    (w : FinitePlace F) (n : ℕ) :
    (n : 𝓞 F) ∈ w.maximalIdeal.asIdeal ↔ placeChar w ∣ n := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  exact ringChar.spec _ n

private lemma placeChar_prime {F : Type*} [Field F] [NumberField F] (w : FinitePlace F) :
    (placeChar w).Prime := by
  have := w.maximalIdeal.isPrime
  have hdvd : placeChar w ∣ Ideal.absNorm w.maximalIdeal.asIdeal :=
    (natCast_mem_maximalIdeal_iff w _).1 (Ideal.absNorm_mem _)
  have hgt : 1 < Ideal.absNorm w.maximalIdeal.asIdeal :=
    NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  refine (CharP.char_is_prime_or_zero (𝓞 F ⧸ w.maximalIdeal.asIdeal) _).resolve_right fun h => ?_
  rw [placeChar, h, zero_dvd_iff] at hdvd
  omega

private lemma placeChar_mem_maximalIdeal {F : Type*} [Field F] [NumberField F]
    (w : FinitePlace F) : ((placeChar w : ℕ) : 𝓞 F) ∈ w.maximalIdeal.asIdeal :=
  (natCast_mem_maximalIdeal_iff w _).2 dvd_rfl

private lemma finitePlace_natCast_eq_one_of_not_dvd {F : Type*} [Field F] [NumberField F]
    (w : FinitePlace F) {m : ℕ} (h : ¬ placeChar w ∣ m) : w (m : F) = 1 := by
  have hnot : (m : 𝓞 F) ∉ w.maximalIdeal.asIdeal := by
    rw [natCast_mem_maximalIdeal_iff]; exact h
  have h' := (FinitePlace.norm_eq_one_iff_notMem (K := F) (v := w.maximalIdeal) (m : 𝓞 F)).mpr hnot
  rw [FinitePlace.norm_embedding_eq] at h'
  simpa using h'

private lemma padicNorm_prime_pow (p : ℕ) [Fact p.Prime] (k : ℕ) :
    padicNorm p ((p : ℚ) ^ k) = ((p : ℚ)⁻¹) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, padicNorm.mul, ih, padicNorm.padicNorm_p_of_prime, pow_succ]

private lemma finitePlace_rat_eq_padicNorm_pow {F : Type*} [Field F] [NumberField F]
    (w : FinitePlace F) :
    ∃ (p : Nat.Primes) (n : ℕ), 0 < n ∧
      ∀ t : ℚ, w (t : F) = ((padicNorm (p : ℕ) t : ℚ) : ℝ) ^ n := by
  have := w.maximalIdeal.isMaximal
  have := w.maximalIdeal.isPrime
  obtain ⟨p, f, hf, hpP, hp, hN⟩ := Ideal.exists_prime_and_absNorm_eq_pow w.maximalIdeal.asIdeal
  have hpq : placeChar w = p :=
    (Nat.prime_dvd_prime_iff_eq (placeChar_prime w) hp).mp
      ((natCast_mem_maximalIdeal_iff w p).mp hpP)
  have hfN : Ideal.absNorm w.maximalIdeal.asIdeal = placeChar w ^ f := hpq ▸ hN
  let e : ℕ := multiplicity w.maximalIdeal.asIdeal (Ideal.span {((placeChar w : ℕ) : 𝓞 F)})
  have hmul : w (placeChar w : F) * (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ e = 1 := by
    simpa [e] using FinitePlace.apply_mul_absNorm_pow_eq_one w
      (x := ((placeChar w : ℕ) : 𝓞 F)) (Nat.cast_ne_zero.mpr (placeChar_prime w).ne_zero)
  have hwp_lt : w (placeChar w : F) < 1 := by
    have hlt := (FinitePlace.norm_lt_one_iff_mem F w.maximalIdeal
      ((placeChar w : ℕ) : 𝓞 F)).2 (placeChar_mem_maximalIdeal w)
    rw [← FinitePlace.mk_apply, FinitePlace.mk_maximalIdeal] at hlt
    simpa using hlt
  have he : 0 < e := Nat.pos_of_ne_zero fun he0 => by
    rw [he0, pow_zero, mul_one] at hmul
    exact hwp_lt.ne hmul
  have hw_char : w (placeChar w : F) =
      ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ e)⁻¹ :=
    eq_inv_of_mul_eq_one_left hmul
  have : Fact (placeChar w).Prime := ⟨placeChar_prime w⟩
  have hnat : ∀ m : ℕ, w (m : F) = ((padicNorm (placeChar w) m : ℚ) : ℝ) ^ (e * f) := by
    intro m
    rcases eq_or_ne m 0 with rfl | hm
    · simp [(Nat.mul_pos he hf).ne']
    obtain ⟨k, m', hm', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm _ (placeChar_prime w).ne_one
    rw [Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, finitePlace_natCast_eq_one_of_not_dvd w hm',
      hw_char, hfN, Nat.cast_mul, padicNorm.mul, Nat.cast_pow (α := ℚ),
      padicNorm_prime_pow, (padicNorm.nat_eq_one_iff m').mpr hm']
    push_cast
    ring
  have hint : ∀ z : ℤ, w (z : F) = ((padicNorm (placeChar w) z : ℚ) : ℝ) ^ (e * f) := by
    intro z
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg z
    · simpa using hnat m
    · simpa [padicNorm.neg] using hnat m
  refine ⟨⟨placeChar w, placeChar_prime w⟩, e * f, Nat.mul_pos he hf, fun x => ?_⟩
  dsimp only
  conv_rhs => rw [← Rat.num_div_den x, padicNorm.div]
  rw [Rat.cast_def, map_div₀, hint, hnat, Rat.cast_div, div_pow]

private lemma finitePlace_le_one_of_isIntegral {F : Type*} [Field F] [NumberField F]
    {z : F} (hz : IsIntegral ℤ z) (w : FinitePlace F) : w z ≤ 1 := by
  have h := FinitePlace.norm_le_one F w.maximalIdeal (⟨z, hz⟩ : 𝓞 F)
  rw [← FinitePlace.mk_apply, FinitePlace.mk_maximalIdeal] at h
  exact h

private lemma isIntegral_of_forall_finitePlace_le_one {F : Type*} [Field F] [NumberField F]
    {x : F} (h : ∀ w : FinitePlace F, w x ≤ 1) : IsIntegral ℤ x := by
  obtain ⟨y, rfl⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
    (R := 𝓞 F) F x fun v => by
      have hw := h (FinitePlace.mk v)
      rw [FinitePlace.mk_apply, FinitePlace.norm_embedding'] at hw
      have hw' : WithZeroMulInt.toNNReal (NumberField.HeightOneSpectrum.absNorm_ne_zero v)
          (v.valuation F x) ≤ 1 := by exact_mod_cast hw
      exact (WithZeroMulInt.toNNReal_le_one_iff
        (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).1 hw'
  exact y.isIntegral_coe

private lemma finitePlace_natCast_le_one {F : Type*} [Field F] [NumberField F]
    (w : FinitePlace F) (n : ℕ) : w (n : F) ≤ 1 := by
  simpa using finitePlace_le_one_of_isIntegral
    (isIntegral_algebraMap (R := ℤ) (A := F) (x := (n : ℤ))) w

private lemma squarefree_span_prime_of_not_dvd_discr {K : Type*} [Field K] [NumberField K]
    {q : ℕ} (hq : q.Prime) (hd : ¬ (q : ℤ) ∣ NumberField.discr K) :
    Squarefree (Ideal.span {(q : 𝓞 K)}) := by
  classical
  have hqZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hmap : (Ideal.span {(q : ℤ)}).map (algebraMap ℤ (𝓞 K)) = Ideal.span {(q : 𝓞 K)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have h0 : Ideal.span {(q : 𝓞 K)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hq.ne_zero
  rw [UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors h0,
    Multiset.nodup_iff_count_le_one]
  intro P
  by_cases hP : P ∈ UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(q : 𝓞 K)})
  · have hPp : P.IsPrime := Ideal.isPrime_of_prime
      (UniqueFactorizationMonoid.prime_of_normalized_factor P hP)
    have hle : Ideal.span {(q : 𝓞 K)} ≤ P :=
      Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP)
    have hmem : ((q : ℤ) : 𝓞 K) ∈ P := by
      simpa using hle (Ideal.mem_span_singleton_self _)
    have : Algebra.IsUnramifiedAt ℤ P :=
      (NumberField.not_dvd_discr_iff_forall_mem K (𝓞 K) hqZ).mp hd P hPp hmem
    have : P.LiesOver (Ideal.span {(q : ℤ)}) :=
      (Ideal.liesOver_span_iff hPp.ne_top hqZ).mpr (by simpa using hmem)
    rw [← hmap, ← Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count
      (Ideal.span {(q : ℤ)}) P (hmap ▸ h0), Ideal.ramificationIdx_eq_one P ℤ]
  · rw [Multiset.count_eq_zero.mpr hP]
    exact zero_le_one

private lemma unramifiedRadicalCond_of_discr_dvd {K : Type*} [Field K] [NumberField K]
    (σ : K →+* ℂ) (m : ℕ) (x : K)
    (hm : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ NumberField.discr K → p ∣ m) :
    UnramifiedRadicalCond m (σ x) := by
  intro R q k hq hqm h
  have hd : ¬ (q : ℤ) ∣ NumberField.discr K := fun hd => hqm (hm q hq hd)
  have he : Polynomial.aeval (σ x) R = σ (Polynomial.aeval x R) := by
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂,
      RingHom.ext_rat (σ.comp (algebraMap ℚ K)) (algebraMap ℚ ℂ)]
  have hinj : Function.Injective σ.toIntAlgHom := σ.injective
  rw [he] at h ⊢
  have h₁ : σ (Polynomial.aeval x R) ^ (k + 1) / (q : ℂ) =
      σ.toIntAlgHom (Polynomial.aeval x R ^ (k + 1) / (q : K)) := by simp
  rw [h₁, isIntegral_algHom_iff _ hinj] at h
  have h₂ : σ (Polynomial.aeval x R) / (q : ℂ) =
      σ.toIntAlgHom (Polynomial.aeval x R / (q : K)) := by simp
  rw [h₂, isIntegral_algHom_iff _ hinj]
  set y : K := Polynomial.aeval x R
  have hq0 : (q : K) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hqI : IsIntegral ℤ (q : K) := by simpa using (q : 𝓞 K).isIntegral_coe
  have hy : IsIntegral ℤ y := by
    refine IsIntegral.of_pow k.succ_pos ?_
    have e : y ^ (k + 1) = (q : K) * (y ^ (k + 1) / (q : K)) := by field_simp
    rw [e]
    exact hqI.mul h
  let A : 𝓞 K := ⟨y, hy⟩
  let B : 𝓞 K := ⟨_, h⟩
  have hAB : A ^ (k + 1) = B * (q : 𝓞 K) := by
    apply RingOfIntegers.coe_injective
    simp only [map_pow, map_mul, map_natCast]
    change y ^ (k + 1) = y ^ (k + 1) / (q : K) * (q : K)
    field_simp
  have hmem : A ^ (k + 1) ∈ Ideal.span {(q : 𝓞 K)} :=
    Ideal.mem_span_singleton'.mpr ⟨B, hAB.symm⟩
  have hrad := (squarefree_span_prime_of_not_dvd_discr hq hd).isRadical (k + 1)
    (Ideal.span {A}) (by
      rw [Ideal.span_singleton_pow, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
      exact hmem)
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton'] at hrad
  obtain ⟨C, hC⟩ := hrad
  have hC' : algebraMap (𝓞 K) K C * (q : K) = y := by
    have hc := congrArg (algebraMap (𝓞 K) K) hC
    rw [map_mul, map_natCast] at hc
    exact hc
  have e : y / (q : K) = algebraMap (𝓞 K) K C := by
    rw [div_eq_iff hq0, ← hC']
  rw [e]
  exact C.isIntegral_coe

private lemma radical_place_le_one {F : Type*} [Field F] [NumberField F]
    (τ : F →+* ℂ) (m q : ℕ) (x : F) (R : ℚ[X])
    (hrad : UnramifiedRadicalCond m (τ x)) (hq : q.Prime) (hqm : ¬ q ∣ m)
    (hw : ∀ w : FinitePlace F, w (q : F) < 1 → w ((q : F) * Polynomial.aeval x R) < 1) :
    ∀ w : FinitePlace F, w (q : F) < 1 → w (Polynomial.aeval x R) ≤ 1 := by
  have halg : IsAlgebraic ℤ ((q : F) * Polynomial.aeval x R) :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ F).mpr (.of_finite ℚ _)
  obtain ⟨e, c, hqc, hD⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    halg.natDenominator_ne_zero q hq.ne_one
  have hintD := Algebra.isIntegral_natDenominator_smul ((q : F) * Polynomial.aeval x R)
  rw [nsmul_eq_mul, hD] at hintD
  push_cast at hintD
  have hc : IsIntegral ℤ ((c : F) * ((q : F) * Polynomial.aeval x R)) :=
    isIntegral_of_forall_finitePlace_le_one fun w => by
      by_cases hwq : w (q : F) < 1
      · rw [map_mul]
        exact (mul_le_of_le_one_left (apply_nonneg w _)
          (finitePlace_natCast_le_one w c)).trans (hw w hwq).le
      · have h1 : w (q : F) = 1 := le_antisymm (finitePlace_natCast_le_one w q) (not_lt.1 hwq)
        have hd := finitePlace_le_one_of_isIntegral hintD w
        simpa [map_mul, map_pow, h1] using hd
  have hpow_div : ∃ k : ℕ,
      IsIntegral ℤ (((c : F) * ((q : F) * Polynomial.aeval x R)) ^ (k + 1) / (q : F)) := by
    let u := (c : F) * ((q : F) * Polynomial.aeval x R)
    let a : 𝓞 F := ⟨u, hc⟩
    have ha : algebraMap (𝓞 F) F a = u := rfl
    have hmem_rad : a ∈ (Ideal.span {(q : 𝓞 F)}).radical := by
      rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
      rintro J ⟨hJ, hJp⟩
      have hq0 : (q : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.2 hq.ne_zero
      have hJ0 : J ≠ ⊥ := fun h => hq0 (by simpa [h] using hJ (Ideal.mem_span_singleton_self _))
      let v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) := ⟨J, hJp, hJ0⟩
      have hqv : FinitePlace.mk v (q : F) < 1 := by
        rw [← map_natCast (algebraMap (𝓞 F) F), FinitePlace.mk_apply]
        exact (FinitePlace.norm_lt_one_iff_mem F v _).2 (hJ (Ideal.mem_span_singleton_self _))
      have hlt : FinitePlace.mk v u < 1 := by
        dsimp only [u]; rw [map_mul]
        exact (mul_le_of_le_one_left (apply_nonneg _ _)
          (finitePlace_natCast_le_one _ c)).trans_lt (hw _ hqv)
      rw [← ha, FinitePlace.mk_apply] at hlt
      exact (FinitePlace.norm_lt_one_iff_mem F v a).1 hlt
    obtain ⟨n, hn⟩ := hmem_rad
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 hn
    have hb' := congrArg (algebraMap (𝓞 F) F) hb
    simp only [map_mul, map_pow, map_natCast, ha] at hb'
    have hq0 : (q : F) ≠ 0 := Nat.cast_ne_zero.2 hq.ne_zero
    refine ⟨n, ?_⟩
    have heq : u ^ (n + 1) / (q : F) = u * algebraMap (𝓞 F) F b := by
      rw [div_eq_iff hq0, pow_succ, ← hb']; ring
    rw [heq]
    exact hc.mul (RingOfIntegers.isIntegral_coe b)
  obtain ⟨k, hk⟩ := hpow_div
  have hR : Polynomial.aeval (τ x) (Polynomial.C ((c : ℚ) * (q : ℚ)) * R) =
      τ ((c : F) * ((q : F) * Polynomial.aeval x R)) := by
    have hR0 : Polynomial.aeval (τ x) R = τ (Polynomial.aeval x R) := by
      rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂,
        RingHom.ext_rat (τ.comp (algebraMap ℚ F)) (algebraMap ℚ ℂ)]
    rw [map_mul, Polynomial.aeval_C, eq_ratCast, Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast,
      hR0]
    simp [mul_assoc]
  have hτ : IsIntegral ℤ (Polynomial.aeval (τ x)
      (Polynomial.C ((c : ℚ) * (q : ℚ)) * R) ^ (k + 1) / (q : ℂ)) := by
    rw [hR, ← map_pow, ← map_natCast τ q, ← map_div₀]
    change IsIntegral ℤ (τ.toIntAlgHom _)
    rwa [isIntegral_algHom_iff τ.toIntAlgHom τ.injective]
  have hcy := hrad (Polynomial.C ((c : ℚ) * (q : ℚ)) * R) q k hq hqm hτ
  have hq0 : (q : F) ≠ 0 := Nat.cast_ne_zero.2 hq.ne_zero
  rw [hR, ← map_natCast τ q, ← map_div₀] at hcy
  change IsIntegral ℤ (τ.toIntAlgHom _) at hcy
  rw [isIntegral_algHom_iff τ.toIntAlgHom τ.injective,
    show (c : F) * ((q : F) * Polynomial.aeval x R) / (q : F) =
      (c : F) * Polynomial.aeval x R by field_simp] at hcy
  intro w hwq
  have hle := finitePlace_le_one_of_isIntegral hcy w
  have hwc1 : w (c : F) = 1 := by
    refine le_antisymm (finitePlace_natCast_le_one w c) (not_lt.1 fun hlt => ?_)
    have hmem : ∀ n : ℕ, w (n : F) < 1 → (n : 𝓞 F) ∈ w.maximalIdeal.asIdeal := fun n hn => by
      rw [← FinitePlace.mk_maximalIdeal w, ← map_natCast (algebraMap (𝓞 F) F),
        FinitePlace.mk_apply] at hn
      exact (FinitePlace.norm_lt_one_iff_mem F w.maximalIdeal _).1 hn
    obtain ⟨a, b, hab⟩ := (Nat.isCoprime_iff_coprime.2
      ((Nat.Prime.coprime_iff_not_dvd hq).2 hqc)).map (Int.castRingHom (𝓞 F))
    simp only [eq_intCast, Int.cast_natCast] at hab
    refine w.maximalIdeal.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
    rw [← hab]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (hmem q hwq))
      (Ideal.mul_mem_left _ _ (hmem c hlt))
  rwa [map_mul, hwc1, one_mul] at hle

private lemma factorial_pow_dvd_mul_factorial (B : ℕ) :
    ∀ k : ℕ, B.factorial ^ k ∣ (k * B).factorial
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, add_one_mul]
    exact (mul_dvd_mul_right (factorial_pow_dvd_mul_factorial B k) _).trans
      (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

private lemma padicNorm_mul_prime_le_one {p : ℕ} [hp : Fact p.Prime] {x : ℚ}
    (h : padicNorm p x < 1) : padicNorm p x * (p : ℚ) ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.out.one_lt
  rw [padicNorm.eq_zpow_of_nonzero hx] at h ⊢
  have hv : -padicValRat p x < 0 := (zpow_lt_one_iff_right₀ hp1).1 h
  calc (p : ℚ) ^ (-padicValRat p x) * (p : ℚ) = (p : ℚ) ^ (-padicValRat p x + 1) :=
        (zpow_add_one₀ (by positivity) _).symm
    _ ≤ 1 := zpow_le_one_of_nonpos₀ hp1.le (by omega)

/-- Denominator factorial scale `kRig(d, n) = (B(d, n)^2)!`. -/
def kRig (d n : ℕ) : ℕ :=
  (slackScale d n * slackScale d n).factorial

/-- Archimedean derivative rigidity scale `cRig(d, n) = kRig(d, n) * B(d, n)^{B(d, n)} + 1`. -/
def cRig (d n : ℕ) : ℕ :=
  kRig d n * slackScale d n ^ slackScale d n + 1

lemma kRig_pos (d n : ℕ) : 0 < kRig d n := Nat.factorial_pos _
lemma cRig_pos (d n : ℕ) : 0 < cRig d n := Nat.succ_pos _

private lemma factorial_aeval_isIntegral (d n m : ℕ)
    {F : Type*} [Field F] [NumberField F] (τ : F →+* ℂ)
    (z : Fin d → F) (R : ℚ[X]) (e v : Fin d → ℚ) (a : Fin d)
    (hinj : Function.Injective z) (hint : ∀ b, IsIntegral ℤ (z b))
    (hrad : UnramifiedRadicalCond m (τ (z a)))
    (he : vietaCoeff z = fun i => (e i : F))
    (hv : (vietaDerivCoeff z fun b => Polynomial.aeval (z b) R) = fun i => (v i : F))
    (hpadic : ∀ φ : AuxIdx d n, PrimePadicDerivCond (m * kRig d n) e v (auxPolyFamily d n φ)) :
    IsIntegral ℤ ((kRig d n : F) * Polynomial.aeval (z a) R) := by
  let B := slackScale d n
  have hB0 : 0 < B := by unfold B slackScale; omega
  have hdB : d ≤ B := by
    have : d ≤ d.factorial + 2 := le_trans d.self_le_factorial (by omega)
    unfold B slackScale; omega
  have hBB : B ≤ B * B := Nat.le_mul_self B
  let β : Fin d → F := fun b => Polynomial.aeval (z b) R
  apply isIntegral_of_forall_finitePlace_le_one
  intro w
  choose p_fn n_fn hn_pos hval using finitePlace_rat_eq_padicNorm_pow (F := F)
  let p := p_fn w
  have : Fact (p : ℕ).Prime := ⟨p.2⟩
  have hNle : ∀ k : ℕ, w (k : F) ≤ 1 := finitePlace_natCast_le_one w
  have hcast_le : ∀ (w' : FinitePlace F) (e' v' : Fin d → ℚ)
      (f : MvPolynomial (Fin d) ℤ) (c : ℚ), 0 ≤ c →
      padicNorm (p_fn w' : ℕ) (derivEval e' v' f) ≤
        padicNorm (p_fn w' : ℕ) (MvPolynomial.aeval e' f) * c →
      w'.1 (derivEval (fun i => (e' i : F)) (fun i => (v' i : F)) f) ≤
        (c : ℝ) ^ n_fn w' * w'.1 (MvPolynomial.aeval (fun i => (e' i : F)) f) := by
    intro w' e' v' f c hc hle
    have h1 := derivEval_comp_ringHom (Rat.castHom F) e' v' f
    have h2 := aeval_comp_ringHom (Rat.castHom F) e' f
    change w' (derivEval ((Rat.castHom F) ∘ e') ((Rat.castHom F) ∘ v') f) ≤
      (c : ℝ) ^ n_fn w' * w' (MvPolynomial.aeval ((Rat.castHom F) ∘ e') f)
    rw [h1, h2]
    simp only [eq_ratCast, hval w', ← mul_pow]
    refine pow_le_pow_left₀ (by exact_mod_cast padicNorm.nonneg _) ?_ (n_fn w')
    rw [mul_comm]; exact_mod_cast hle
  by_cases hA : (p : ℕ) ∣ m * kRig d n
  · have hw1 : IsNonarchimedean w.1 := fun x y => FinitePlace.add_le w x y
    have hT : LamSlack w.1 B (w.1 (B.factorial : F)) := lamSlack_nonarchimedean B w.1 hw1
    have hΛ : ∀ φ : AuxIdx d n,
        w.1 (derivEval (vietaCoeff z) (vietaDerivCoeff z β) (auxPolyFamily d n φ)) ≤
          ((1 : ℚ) : ℝ) ^ n_fn w * w.1 (MvPolynomial.aeval (vietaCoeff z) (auxPolyFamily d n φ)) := by
      intro φ
      rw [he, show vietaDerivCoeff z β = fun i => (v i : F) from hv]
      have hp := hpadic φ (p : ℕ) p.2
      rw [ite_eq_left (Or.inl hA)] at hp
      exact hcast_le w e v (auxPolyFamily d n φ) 1 zero_le_one hp
    let lam_a : Fin d → ℤ := Pi.single a 1
    have hlam_a : ∀ b, (lam_a b).natAbs ≤ n + 1 := by
      intro b; dsimp only [lam_a]; rcases eq_or_ne b a with rfl | hba
      · simp
      · simp [Pi.single_eq_of_ne hba]
    have hlin_eq : (∑ b : Fin d, MvPolynomial.C (lam_a b) * MvPolynomial.X b) = MvPolynomial.X a := by
      dsimp only [lam_a]
      rw [Finset.sum_eq_single a (fun b _ hb => by rw [Pi.single_eq_of_ne hb, map_zero, zero_mul])
        (by simp), Pi.single_eq_same, map_one, one_mul]
    have hs := auxPolyFamily_linear_bound d n lam_a hlam_a w.1 z β 1 hT hinj (by positivity) hΛ
      (by rw [hlin_eq, one_mul, MvPolynomial.aeval_X]; exact finitePlace_le_one_of_isIntegral (hint a) w)
    rw [hlin_eq, one_mul, derivEval_X, Rat.cast_one, one_pow] at hs
    obtain ⟨c, hc⟩ := factorial_pow_dvd_mul_factorial B B
    have heq : (kRig d n : F) * Polynomial.aeval (z a) R =
        (c : F) * ((B.factorial : F) ^ B * β a) := by
      unfold kRig; change ((B * B).factorial : F) * β a = _; rw [hc]; push_cast; ring
    rw [heq, map_mul]
    refine (mul_le_of_le_one_left (apply_nonneg w _) (hNle c)).trans ?_
    rw [map_mul, map_pow]; exact hs
  · have hpm : ¬ (p : ℕ) ∣ m := fun h => hA (h.mul_right _)
    have hpk : ¬ (p : ℕ) ∣ kRig d n := fun h => hA (h.mul_left m)
    have hwp : w ((p : ℕ) : F) < 1 := by
      have hp1 : (1 : ℚ) < (p : ℕ) := by exact_mod_cast p.2.one_lt
      have hv0 := hval w ((p : ℕ) : ℚ)
      rw [Rat.cast_natCast, padicNorm.padicNorm_p_of_prime] at hv0
      rw [hv0]
      exact pow_lt_one₀ (by positivity) (by exact_mod_cast inv_lt_one_of_one_lt₀ hp1) (hn_pos w).ne'
    have hall : ∀ w' : FinitePlace F, w' ((p : ℕ) : F) < 1 →
        w' ((p : ℕ) * Polynomial.aeval (z a) R) < 1 := by
      intro w' hw'
      have hq' : p_fn w' = p := by
        by_contra hne
        have : Fact (p_fn w' : ℕ).Prime := ⟨(p_fn w').2⟩
        have h1 := hval w' ((p : ℕ) : ℚ)
        rw [padicNorm.padicNorm_of_prime_of_ne (fun h => hne (Subtype.ext h))] at h1
        simp only [Rat.cast_natCast, Rat.cast_one, one_pow] at h1
        rw [h1] at hw'
        exact lt_irrefl _ hw'
      have hv' : ∀ t : ℚ, w'.1 (t : F) = ((padicNorm (p : ℕ) t : ℚ) : ℝ) ^ n_fn w' := by
        intro t; have := hval w' t; rwa [hq'] at this
      have hw1 : IsNonarchimedean w'.1 := fun x y => FinitePlace.add_le w' x y
      have hunit_dvd : ∀ k : ℕ, k ∣ kRig d n → w'.1 (k : F) = 1 := by
        intro k hk
        have h := hv' (k : ℚ)
        rw [(padicNorm.nat_eq_one_iff k).2 (fun hd => hpk (hd.trans hk))] at h
        simpa using h
      have hunit : ∀ k : ℕ, 0 < k → k ≤ B * B → w'.1 (k : F) = 1 := fun k hk hkN =>
        hunit_dvd k (Nat.dvd_factorial hk hkN)
      have hT1 : LamSlack w'.1 B 1 := by
        have hT0 := lamSlack_nonarchimedean B w'.1 hw1
        rwa [hunit_dvd B.factorial (Nat.factorial_dvd_factorial hBB)] at hT0
      let Λ : ℝ := (((p : ℕ) : ℚ) : ℝ) ^ n_fn w'
      have hΛ_pos : 0 < Λ := pow_pos (by exact_mod_cast p.2.pos) _
      have hΛ : ∀ φ : AuxIdx d n,
          w'.1 (derivEval (vietaCoeff z) (vietaDerivCoeff z β) (auxPolyFamily d n φ)) ≤
            Λ * w'.1 (MvPolynomial.aeval (vietaCoeff z) (auxPolyFamily d n φ)) := by
        intro φ
        rw [he, show vietaDerivCoeff z β = fun i => (v i : F) from hv]
        have hp := hpadic φ (p : ℕ) p.2
        have hle_p : padicNorm (p_fn w' : ℕ) (derivEval e v (auxPolyFamily d n φ)) ≤
            padicNorm (p_fn w' : ℕ) (MvPolynomial.aeval e (auxPolyFamily d n φ)) * (p : ℚ) := by
          rw [hq']
          refine hp.trans (mul_le_mul_of_nonneg_left ?_ (padicNorm.nonneg _))
          split_ifs
          · exact_mod_cast p.2.one_lt.le
          · exact le_rfl
        simpa only [Λ] using hcast_le w' e v (auxPolyFamily d n φ) (p : ℚ) (by positivity) hle_p
      have hdiff : ∀ a₁ b₁ : Fin d, w'.1 (β a₁ - β b₁) ≤ Λ * w'.1 (z a₁ - z b₁) := by
        intro a₁ b₁
        by_cases hab : a₁ = b₁
        · subst hab; simp
        · have hz_ne : z a₁ - z b₁ ≠ 0 := sub_ne_zero.2 (hinj.ne hab)
          let lam_ab : Fin d → ℤ := Pi.single a₁ 1 - Pi.single b₁ 1
          have hlam_ab : ∀ c, (lam_ab c).natAbs ≤ n + 1 := by
            intro c; simp only [lam_ab, Pi.sub_apply, Pi.single_apply]
            split_ifs with h1 h2
            · exact absurd (h1.symm.trans h2) hab
            · norm_num
            · norm_num
            · norm_num
          have hlin_ab : (∑ c : Fin d, MvPolynomial.C (lam_ab c) * MvPolynomial.X c) =
              MvPolynomial.X a₁ - MvPolynomial.X b₁ := by
            simp only [lam_ab, Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]
            congr 1 <;>
              (rw [Finset.sum_eq_single _
                  (fun b _ hb => by rw [Pi.single_eq_of_ne hb, map_zero, zero_mul]) (by simp),
                Pi.single_eq_same, map_one, one_mul])
          have hs := auxPolyFamily_linear_bound d n lam_ab hlam_ab w'.1 z β (z a₁ - z b₁)⁻¹
            hT1 hinj hΛ_pos.le hΛ
            (by rw [hlin_ab, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
              inv_mul_cancel₀ hz_ne, map_one])
          rw [hlin_ab, one_pow, one_mul, derivEval_sub, derivEval_X, derivEval_X,
            map_mul, map_inv₀] at hs
          calc w'.1 (β a₁ - β b₁) ≤ w'.1 (z a₁ - z b₁) * Λ :=
                (inv_mul_le_iff₀ (w'.1.pos hz_ne)).1 hs
            _ = Λ * w'.1 (z a₁ - z b₁) := mul_comm _ _
      have he1 : ∀ i : Fin d, padicNorm (p : ℕ) (e i) ≤ 1 := by
        intro i
        have hprod_int : IsIntegral ℤ (vietaCoeff z i) := by
          have hp_map : (∏ b : Fin d, (Polynomial.X - Polynomial.C (z b))) =
              (∏ b : Fin d, (Polynomial.X - Polynomial.C (⟨z b, hint b⟩ : integralClosure ℤ F))).map
                (algebraMap (integralClosure ℤ F) F) := by
            simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
              Polynomial.map_C]
            rfl
          rw [vietaCoeff, hp_map, Polynomial.coeff_map]
          exact (Polynomial.coeff _ _ : integralClosure ℤ F).2
        rw [he] at hprod_int
        have hw_le := finitePlace_le_one_of_isIntegral hprod_int w'
        rw [show w' ((e i : ℚ) : F) = w'.1 ((e i : ℚ) : F) from rfl, hv'] at hw_le
        exact_mod_cast (pow_le_one_iff_of_nonneg
          (by exact_mod_cast padicNorm.nonneg _) (hn_pos w').ne').1 hw_le
      have hvi1 : ∀ i : Fin d, w'.1 (vietaDerivCoeff z β i) ≤ 1 := by
        intro i
        rw [show vietaDerivCoeff z β = fun j => (v j : F) from hv]
        show w'.1 ((v i : ℚ) : F) ≤ 1
        have hp_i := hpadic (Sum.inl i) (p : ℕ) p.2
        rw [auxPolyFamily_contains_X, derivEval_X, MvPolynomial.aeval_X] at hp_i
        have hvi : padicNorm (p : ℕ) (v i) ≤ 1 := by
          split_ifs at hp_i with hcond
          · rcases hcond with hdiv | h1
            · exact absurd hdiv hA
            · simpa [h1] using hp_i
          · push Not at hcond
            exact hp_i.trans (padicNorm_mul_prime_le_one (lt_of_le_of_ne (he1 i) hcond.2))
        rw [hv']
        exact pow_le_one₀ (by exact_mod_cast padicNorm.nonneg _) (by exact_mod_cast hvi)
      have hq1 : 1 < Λ := one_lt_pow₀ (by exact_mod_cast p.2.one_lt) (hn_pos w').ne'
      have hlt := nonarchimedean_vieta_deriv_lt w'.1 z β hw1 hq1
        (fun k hk hk_d => hunit k hk ((hk_d.trans hdB).trans hBB))
        (fun b => finitePlace_le_one_of_isIntegral (hint b) w') hvi1 hdiff a
      have hwp' : w' ((p : ℕ) : F) = Λ⁻¹ := by
        change w'.1 ((p : ℕ) : F) = Λ⁻¹
        have h := hv' ((p : ℕ) : ℚ)
        rw [Rat.cast_natCast, padicNorm.padicNorm_p_of_prime] at h
        simpa [Λ] using h
      rw [map_mul, hwp']
      exact (inv_mul_lt_iff₀ hΛ_pos).2 (by rw [mul_one]; exact hlt)
    have hle := radical_place_le_one τ m (p : ℕ) (z a) R hrad p.2 hpm hall w hwp
    rw [map_mul]
    exact (mul_le_of_le_one_left (apply_nonneg w _) (hNle _)).trans hle

/-- **Dual-Number Minimal-Polynomial Rigidity Theorem**:
For any `MinimalFibreTuple m π z` whose first coordinate `z 0` has minimal polynomial of degree `d`,
if a rational tangent vector `v : Fin d → ℚ` satisfies archimedean `cRig d n`-smallness and
non-archimedean logarithmic-derivative bounds outside `m * kRig d n` across the finite polynomial
family `auxPolyFamily d n`, then `v = 0`. -/
theorem minpoly_dual_rigidity (d n m : ℕ) (π : Fin (n + 1) → Fin (n + 1))
    (z : Fin (n + 1) → ℂ) (hz : MinimalFibreTuple m π z)
    (hd : (minpoly ℚ (z 0)).natDegree = d) (v : Fin d → ℚ)
    (hv : ∀ φ : AuxIdx d n,
      (cRig d n : ℚ) *
          |derivEval (fun i : Fin d => (minpoly ℚ (z 0)).coeff (i : ℕ)) v (auxPolyFamily d n φ)| ≤
        |MvPolynomial.aeval (fun i : Fin d => (minpoly ℚ (z 0)).coeff (i : ℕ))
          (auxPolyFamily d n φ)| ∧
      PrimePadicDerivCond (m * kRig d n)
        (fun i : Fin d => (minpoly ℚ (z 0)).coeff (i : ℕ)) v (auxPolyFamily d n φ)) :
    v = 0 := by
  classical
  let P := minpoly ℚ (z 0)
  let B := slackScale d n
  have hB0 : 0 < B := by unfold B slackScale; omega
  have hK0 : 0 < kRig d n := kRig_pos d n
  have hc1 : 1 < cRig d n := by
    unfold cRig
    exact Nat.succ_lt_succ (Nat.mul_pos hK0 (pow_pos (by unfold slackScale; omega) _))
  have hcR : (1 : ℝ) < cRig d n := by exact_mod_cast hc1
  have hint : IsIntegral ℤ (z 0) := hz.integral
  have hintQ : IsIntegral ℚ (z 0) := hint.tower_top
  obtain ⟨F, _, _, τ, zF, hinj, hsplit⟩ := exists_splitting_numberField (z 0) d hintQ hd
  let zc : Fin d → ℂ := fun a => τ (zF a)
  have hP_map : P.map (algebraMap ℚ ℂ) = ∏ a : Fin d, (Polynomial.X - Polynomial.C (zc a)) := by
    have hcomp : τ.comp (algebraMap ℚ F) = algebraMap ℚ ℂ := Subsingleton.elim _ _
    rw [← hcomp, ← Polynomial.map_map, hsplit, Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, zc]
  have haeval_zc : ∀ a : Fin d, Polynomial.aeval (zc a) P = 0 := fun a => by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hP_map, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp)
  have hzb_in_zc : ∀ b : Fin (n + 1), ∃ a : Fin d, zc a = z b := fun b => by
    have hev : (∏ a : Fin d, (Polynomial.X - Polynomial.C (zc a))).eval (z b) = 0 := by
      rw [← hP_map, Polynomial.eval_map, ← Polynomial.aeval_def]
      exact (hz.conjugate (z b)).mpr ⟨b, rfl⟩
    rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hev
    obtain ⟨a, -, ha⟩ := hev
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at ha
    exact ⟨a, ha.symm⟩
  choose io hio using hzb_in_zc
  have hzc_in_zb : ∀ a : Fin d, ∃ b : Fin (n + 1), z b = zc a :=
    fun a => (hz.conjugate (zc a)).mp (haeval_zc a)
  choose jb hjb using hzc_in_zb
  have hinj_zc : Function.Injective zc := τ.injective.comp hinj
  have hsep : P.Separable := (minpoly.irreducible hintQ).separable
  obtain ⟨R, hR⟩ := separable_vieta_interp d P v hsep
  let β : Fin d → ℂ := fun a => Polynomial.aeval (zc a) R
  have hderiv_zc : vietaDerivCoeff zc β = fun i : Fin d => (v i : ℂ) := hR ℂ zc hP_map
  have hvieta_zc : vietaCoeff zc = fun i : Fin d => ((P.coeff (i : ℕ) : ℚ) : ℂ) := by
    funext i; simp only [vietaCoeff]; rw [← hP_map, Polynomial.coeff_map]; exact eq_ratCast _ _
  have hvieta_zF : vietaCoeff zF = fun i : Fin d => ((P.coeff (i : ℕ) : ℚ) : F) := by
    funext i; simp only [vietaCoeff]; rw [← hsplit, Polynomial.coeff_map]; exact eq_ratCast _ _
  have hβ_io : ∀ b, β (io b) = Polynomial.aeval (z b) R := fun b => by simp only [β, hio]
  let w := NormedField.toAbsoluteValue ℂ
  have hw : ∀ x : ℂ, w x = ‖x‖ := fun _ => rfl
  have hT_C : LamSlack w B (1 / (B : ℝ)) := lamSlack_complex B hB0
  let Λ : ℝ := 1 / (cRig d n : ℝ)
  have hΛ0 : 0 ≤ Λ := by positivity
  have hkey : ∀ φ : AuxIdx d n,
      w (derivEval (vietaCoeff zc) (vietaDerivCoeff zc β) (auxPolyFamily d n φ)) ≤
        Λ * w (MvPolynomial.aeval (vietaCoeff zc) (auxPolyFamily d n φ)) := by
    intro φ
    obtain ⟨h₁, -⟩ := hv φ
    have e₁ := derivEval_comp_ringHom (Rat.castHom ℂ)
      (fun i : Fin d => P.coeff (i : ℕ)) v (auxPolyFamily d n φ)
    have e₂ := aeval_comp_ringHom (Rat.castHom ℂ)
      (fun i : Fin d => P.coeff (i : ℕ)) (auxPolyFamily d n φ)
    rw [hvieta_zc, hderiv_zc]
    change w (derivEval ((Rat.castHom ℂ) ∘ fun i : Fin d => P.coeff (i : ℕ))
      ((Rat.castHom ℂ) ∘ v) (auxPolyFamily d n φ)) ≤
      Λ * w (MvPolynomial.aeval ((Rat.castHom ℂ) ∘ fun i : Fin d => P.coeff (i : ℕ))
        (auxPolyFamily d n φ))
    rw [e₁, e₂, hw, hw]
    simp only [eq_ratCast, Complex.norm_ratCast]
    have h₂ : ((cRig d n : ℚ) : ℝ) *
        |((derivEval (fun i : Fin d => P.coeff (i : ℕ)) v (auxPolyFamily d n φ) : ℚ) : ℝ)| ≤
        |((MvPolynomial.aeval (fun i : Fin d => P.coeff (i : ℕ))
          (auxPolyFamily d n φ) : ℚ) : ℝ)| := by
      rw [← Rat.cast_abs, ← Rat.cast_abs, ← Rat.cast_mul]
      exact_mod_cast h₁
    dsimp only [Λ]
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by linarith)]
    push_cast at h₂; linarith
  have hfibre_β : ∀ a' : Fin (n + 1), ∑ b ∈ Finset.univ.filter (fun b => π b = a'), β (io b) = 0 := by
    intro a'
    let S := Finset.univ.filter (fun b => π b = a')
    let lam : Fin d → ℤ := fun a => ((S.filter fun b => io b = a).card : ℤ)
    have hlam : ∀ a, (lam a).natAbs ≤ n + 1 := fun a => by
      simp only [lam, Int.natAbs_natCast]
      exact ((Finset.card_filter_le _ _).trans (Finset.card_filter_le _ _)).trans (by simp)
    have hsum_fib : ∀ (f : Fin d → ℂ),
        ∑ b ∈ S, f (io b) = ∑ a : Fin d, (lam a : ℂ) * f a := by
      intro f
      rw [← Finset.sum_fiberwise S io (fun b => f (io b))]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_congr rfl fun b hb => by rw [(Finset.mem_filter.1 hb).2],
        Finset.sum_const, nsmul_eq_mul]
      rfl
    have hval0 : MvPolynomial.aeval zc
        (∑ a : Fin d, MvPolynomial.C (lam a) * MvPolynomial.X a) = 0 := by
      rw [map_sum]
      simp_rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, algebraMap_int_eq, eq_intCast]
      rw [← hsum_fib zc]
      simp only [hio]
      exact hz.fibre a'
    have hder_eq : derivEval zc β
        (∑ a : Fin d, MvPolynomial.C (lam a) * MvPolynomial.X a) = ∑ b ∈ S, β (io b) := by
      rw [derivEval_sum]
      simp only [derivEval_C_mul, derivEval_X]
      exact (hsum_fib β).symm
    by_contra hne
    rw [← hder_eq] at hne
    have h₁ := auxPolyFamily_linear_bound d n lam hlam w zc β
      ((B : ℂ) ^ B / derivEval zc β (∑ a : Fin d, MvPolynomial.C (lam a) * MvPolynomial.X a))
      hT_C hinj_zc hΛ0 hkey (by rw [hval0, mul_zero, map_zero]; exact zero_le_one)
    change (1 / (B : ℝ)) ^ B * w _ ≤ Λ at h₁
    rw [div_mul_cancel₀ _ hne, hw, norm_pow, Complex.norm_natCast, ← mul_pow, one_div,
      inv_mul_cancel₀ (by exact_mod_cast hB0.ne'), one_pow] at h₁
    have hΛ_lt : Λ < 1 := by dsimp only [Λ]; rw [div_lt_one (by linarith)]; exact hcR
    linarith
  have hnz : 0 < ‖z‖ := norm_pos_iff.mpr fun h => hz.ne (by simpa using congrFun h 0)
  have hsp : ∀ a : Fin d, ‖β a‖ ≤ (B : ℝ) ^ B * ‖z‖ * Λ := by
    intro a
    let lam_a : Fin d → ℤ := Pi.single a 1
    have hlam_a : ∀ b, (lam_a b).natAbs ≤ n + 1 := by
      intro b; dsimp only [lam_a]; rcases eq_or_ne b a with rfl | hba <;> simp [*]
    have hlin_a : (∑ b : Fin d, MvPolynomial.C (lam_a b) * MvPolynomial.X b) = MvPolynomial.X a := by
      dsimp only [lam_a]
      rw [Finset.sum_eq_single a (fun b _ hb => by rw [Pi.single_eq_of_ne hb, map_zero, zero_mul])
        (by simp), Pi.single_eq_same, map_one, one_mul]
    have hle : w ((‖z‖ : ℂ)⁻¹ * MvPolynomial.aeval zc
        (∑ b : Fin d, MvPolynomial.C (lam_a b) * MvPolynomial.X b)) ≤ 1 := by
      rw [hlin_a, MvPolynomial.aeval_X, hw, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_eq_abs, abs_norm, ← hjb a, inv_mul_le_iff₀ hnz, mul_one]
      exact norm_le_pi_norm z (jb a)
    have h₁ := auxPolyFamily_linear_bound d n lam_a hlam_a w zc β (‖z‖ : ℂ)⁻¹
      hT_C hinj_zc hΛ0 hkey hle
    change (1 / (B : ℝ)) ^ B * w _ ≤ Λ at h₁
    rw [hlin_a, derivEval_X, hw, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_norm, one_div, inv_pow] at h₁
    calc ‖β a‖ = ((B : ℝ) ^ B * ‖z‖) * (((B : ℝ) ^ B)⁻¹ * (‖z‖⁻¹ * ‖β a‖)) := by field_simp
      _ ≤ ((B : ℝ) ^ B * ‖z‖) * Λ := mul_le_mul_of_nonneg_left h₁ (by positivity)
  have hint_zF : ∀ b : Fin d, IsIntegral ℤ (zF b) := by
    intro b
    have hZ := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
    refine ⟨minpoly ℤ (z 0), minpoly.monic hint, ?_⟩
    have h₀ : Polynomial.eval (zF b) (P.map (algebraMap ℚ F)) = 0 := by
      rw [hsplit, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ b) (by simp)
    dsimp only [P] at h₀
    rw [hZ, Polynomial.map_map, Polynomial.eval_map] at h₀
    rwa [show (algebraMap ℚ F).comp (algebraMap ℤ ℚ) = algebraMap ℤ F from RingHom.ext_int _ _] at h₀
  have ha0 : τ (zF (io 0)) = z 0 := hio 0
  have hrad_a0 : UnramifiedRadicalCond m (τ (zF (io 0))) := by rw [ha0]; exact hz.radical
  have hI := factorial_aeval_isIntegral d n m τ zF R
    (fun i : Fin d => P.coeff (i : ℕ)) v (io 0) hinj hint_zF hrad_a0 hvieta_zF
    (hR F zF hsplit) (fun φ => (hv φ).2)
  let R_scaled : ℚ[X] := Polynomial.C (kRig d n : ℚ) * R
  have hscaled_eval : ∀ x : ℂ, Polynomial.aeval x R_scaled =
      (kRig d n : ℂ) * Polynomial.aeval x R := fun x => by simp [R_scaled]
  have hint_scaled : IsIntegral ℤ (Polynomial.aeval (z 0) R_scaled) := by
    have hmapI := hI.map τ.toIntAlgHom
    rw [hscaled_eval, ← ha0]
    convert hmapI using 1
    change (kRig d n : ℂ) * Polynomial.aeval (τ (zF (io 0))) R =
      τ ((kRig d n : F) * Polynomial.aeval (zF (io 0)) R)
    rw [map_mul, map_natCast, Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂,
      RingHom.ext_rat (τ.comp (algebraMap ℚ F)) (algebraMap ℚ ℂ)]
  have hfib_scaled : FibreZero π (fun b => Polynomial.aeval (z b) R_scaled) := by
    intro a'
    simp only [hscaled_eval, ← Finset.mul_sum, ← hβ_io, hfibre_β a', mul_zero]
  have hlt_scaled : ‖fun b => Polynomial.aeval (z b) R_scaled‖ < ‖z‖ := by
    have hlt_c : (kRig d n : ℝ) * (B : ℝ) ^ B < cRig d n := by
      unfold cRig; exact_mod_cast Nat.lt_succ_self (kRig d n * B ^ B)
    refine (pi_norm_lt_iff hnz).mpr fun b => ?_
    calc ‖Polynomial.aeval (z b) R_scaled‖ = (kRig d n : ℝ) * ‖β (io b)‖ := by
          rw [hscaled_eval, norm_mul, Complex.norm_natCast, hβ_io]
      _ ≤ (kRig d n : ℝ) * ((B : ℝ) ^ B * ‖z‖ * Λ) :=
          mul_le_mul_of_nonneg_left (hsp _) (by positivity)
      _ = ((kRig d n : ℝ) * (B : ℝ) ^ B / (cRig d n : ℝ)) * ‖z‖ := by dsimp only [Λ]; ring
      _ < 1 * ‖z‖ := mul_lt_mul_of_pos_right ((div_lt_one (by linarith)).mpr hlt_c) hnz
      _ = ‖z‖ := one_mul _
  have h₀ := hz.least R_scaled hint_scaled hfib_scaled hlt_scaled
  rw [hscaled_eval, mul_eq_zero] at h₀
  have hR₀ : Polynomial.aeval (z 0) R = 0 :=
    h₀.resolve_left (Nat.cast_ne_zero.mpr hK0.ne')
  have hdvd : minpoly ℚ (z 0) ∣ R := minpoly.dvd ℚ (z 0) hR₀
  have hβ₀ : β = 0 := by
    funext a; simp only [β, Pi.zero_apply]
    exact Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdvd (haeval_zc a)
  funext i
  have hvi := congrFun hderiv_zc i
  have hzero_deriv : vietaDerivCoeff zc (0 : Fin d → ℂ) i = 0 := by
    simp [vietaDerivCoeff]
  rw [hβ₀, hzero_deriv] at hvi
  exact_mod_cast hvi.symm

end FinitePlacePadic

/-! ## Section 6: Minimal-Polynomial Coefficient Bounds & Short Fibre Generators -/

/-- For any `MinimalFibreTuple m π z` with `‖z‖ ≤ exp L` (`0 ≤ L`), `minpoly ℚ (z 0)` is monic of
degree `≤ n + 1` with integer coefficients bounded in absolute value by `exp ((n + 1) * (L + 1))`. -/
theorem minpoly_coeff_bounds_of_minimalFibre {n m : ℕ} {π : Fin (n + 1) → Fin (n + 1)}
    {z : Fin (n + 1) → ℂ} (hz : MinimalFibreTuple m π z) {L : ℝ} (hL : 0 ≤ L)
    (hnorm : ‖z‖ ≤ Real.exp L) :
    (minpoly ℚ (z 0)).natDegree ≤ n + 1 ∧
      ∀ i : ℕ, ∃ a : ℤ, (minpoly ℚ (z 0)).coeff i = (a : ℚ) ∧
        |(a : ℝ)| ≤ Real.exp (((n + 1 : ℕ) : ℝ) * (L + 1)) := by
  classical
  let P := minpoly ℚ (z 0)
  have hintQ : IsIntegral ℚ (z 0) := hz.integral.tower_top
  have hmon : P.Monic := minpoly.monic hintQ
  have hsep : P.Separable := (minpoly.irreducible hintQ).separable
  have hdeg : P.natDegree ≤ n + 1 := by
    let Q := P.map (algebraMap ℚ ℂ)
    have hsplit : Q.Splits := IsAlgClosed.splits Q
    have hnodup : Q.roots.Nodup := Polynomial.nodup_roots hsep.map
    have hcard : Multiset.card Q.roots = P.natDegree := by
      rw [← hsplit.natDegree_eq_card_roots, Polynomial.natDegree_map]
    have hsub : Q.roots.toFinset ⊆ Finset.univ.image z := by
      intro x hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.map_monic_ne_zero hmon),
        Polynomial.IsRoot, Polynomial.eval_map_algebraMap] at hx
      obtain ⟨b, rfl⟩ := (hz.conjugate x).1 hx
      exact Finset.mem_image_of_mem z (Finset.mem_univ b)
    have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Multiset.toFinset_card_of_nodup hnodup, hcard, Finset.card_univ, Fintype.card_fin] at hle
    exact hle
  refine ⟨hdeg, fun i => ?_⟩
  have hZ : P = (minpoly ℤ (z 0)).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hz.integral
  refine ⟨(minpoly ℤ (z 0)).coeff i, by
    show P.coeff i = _
    rw [hZ, Polynomial.coeff_map, eq_intCast], ?_⟩
  have hroots : ∀ y ∈ (P.map (algebraMap ℚ ℂ)).roots, ‖y‖ ≤ Real.exp L := by
    intro y hy
    rw [Polynomial.mem_roots (Polynomial.map_monic_ne_zero hmon), Polynomial.IsRoot,
      Polynomial.eval_map_algebraMap] at hy
    obtain ⟨b, rfl⟩ := (hz.conjugate y).1 hy
    exact (norm_le_pi_norm z b).trans hnorm
  have hcoeff := Polynomial.coeff_le_of_roots_le i hmon (IsAlgClosed.splits _) hroots
  have hdegZ : ((minpoly ℤ (z 0)).map (algebraMap ℤ ℚ)).natDegree = P.natDegree := by rw [← hZ]
  rw [Polynomial.coeff_map, eq_ratCast (algebraMap ℚ ℂ), Complex.norm_ratCast,
    hZ, Polynomial.coeff_map, eq_intCast, Rat.cast_intCast, hdegZ] at hcoeff
  have hE1 : 1 ≤ Real.exp L := Real.one_le_exp hL
  have hpow : Real.exp L ^ (P.natDegree - i) ≤ Real.exp (((n + 1 : ℕ) : ℝ) * L) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_right₀ hE1 (by omega)
  have hchoose : ((P.natDegree.choose i : ℕ) : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
    have := (Nat.choose_le_two_pow P.natDegree i).trans (Nat.pow_le_pow_right (by norm_num) hdeg)
    exact_mod_cast this
  have h2e : (2 : ℝ) ^ (n + 1) * Real.exp (((n + 1 : ℕ) : ℝ) * L) ≤
      Real.exp (((n + 1 : ℕ) : ℝ) * (L + 1)) := by
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h2 : (2 : ℝ) ^ (n + 1) ≤ Real.exp (((n + 1 : ℕ) : ℝ) * 1) := by
      rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by norm_num) he1 _
    have hsp : Real.exp (((n + 1 : ℕ) : ℝ) * (L + 1)) =
        Real.exp (((n + 1 : ℕ) : ℝ) * 1) * Real.exp (((n + 1 : ℕ) : ℝ) * L) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsp]
    exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
  calc |(((minpoly ℤ (z 0)).coeff i : ℤ) : ℝ)|
      ≤ Real.exp L ^ (P.natDegree - i) * (P.natDegree.choose i : ℝ) := hcoeff
    _ ≤ Real.exp (((n + 1 : ℕ) : ℝ) * L) * (2 : ℝ) ^ (n + 1) :=
        mul_le_mul hpow hchoose (by positivity) (by positivity)
    _ = (2 : ℝ) ^ (n + 1) * Real.exp (((n + 1 : ℕ) : ℝ) * L) := mul_comm _ _
    _ ≤ Real.exp (((n + 1 : ℕ) : ℝ) * (L + 1)) := h2e

section ShortFibreGenerators

open TruthMines.Core.NumberTheory.Transcendence.Exponential.RR.K

private def candFibreSet {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (e : Fin (n + 1) ≃ (K →+* ℂ)) (π : Fin (n + 1) → Fin (n + 1)) (B : ℝ) : Set K :=
  {y | IsIntegral ℤ y ∧ y ≠ 0 ∧ (FibreZero π fun b => e b y) ∧ ‖fun b => e b y‖ ≤ B}

private lemma candFibreSet_finite {K : Type*} [Field K] [NumberField K] {n : ℕ}
    (e : Fin (n + 1) ≃ (K →+* ℂ)) (π : Fin (n + 1) → Fin (n + 1)) (B : ℝ) :
    (candFibreSet e π B).Finite := by
  refine (NumberField.Embeddings.finite_of_norm_le K ℂ B).subset fun y hy => ⟨hy.1, fun φ => ?_⟩
  have h := (norm_le_pi_norm (fun b => e b y) (e.symm φ)).trans hy.2.2.2
  simpa using h

/-- Every degree-`(n + 1)` number field `K` whose discriminant primes divide `m ≥ 1` is generated
over `ℚ` by a `(Fin (n + 1) → Fin (n + 1))`-tuple `α` of elements whose nonzero images under
`σ : K →+* ℂ` are initial coordinates of `MinimalFibreTuple m π z` with polynomial norm bound
`‖z‖ ≤ (128 * (n + 1) : ℝ) * (m : ℝ) ^ (2 * (n + 1) + 1)`. -/
theorem exists_minimal_fibre_generators (n : ℕ) (K : Type) [Field K] [NumberField K]
    (σ : K →+* ℂ) (m : ℕ) (hm0 : 1 ≤ m) (hK : Module.finrank ℚ K = n + 1)
    (hdiscr : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ NumberField.discr K → p ∣ m) :
    ∃ α : (Fin (n + 1) → Fin (n + 1)) → K,
      IntermediateField.adjoin ℚ (Set.range α) = ⊤ ∧
      ∀ π, α π = 0 ∨
        ∃ z : Fin (n + 1) → ℂ, MinimalFibreTuple m π z ∧
          ‖z‖ ≤ (128 * (n + 1) : ℝ) * (m : ℝ) ^ (2 * (n + 1) + 1) ∧
          z 0 = σ (α π) := by
  classical
  have hcard : Fintype.card (K →+* ℂ) = n + 1 := by
    rw [NumberField.Embeddings.card K ℂ, hK]
  let e₁ : Fin (n + 1) ≃ (K →+* ℂ) := (Fintype.equivFinOfCardEq hcard).symm
  let e : Fin (n + 1) ≃ (K →+* ℂ) := e₁.trans (Equiv.swap (e₁ 0) σ)
  have he0 : e 0 = σ := by simp [e]
  let B : ℝ := (128 * (n + 1) : ℝ) * (m : ℝ) ^ (2 * (n + 1) + 1)
  have hroot : rootDiscr K ≤ (m : ℝ) ^ (2 * (n + 1) + 1) := by
    have hlog := root_bound (K := K) (M := m) (by omega) (fun p hp => hdiscr p.1 p.2 hp)
    have hr1 : 1 ≤ rootDiscr K := SpanCost.root_one_le K
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
    have hlog_m : 0 ≤ Real.log m := Real.log_nonneg hm1
    have hlog_d : Real.log (Module.finrank ℚ K : ℝ) ≤ (n + 1 : ℝ) := by
      rw [hK]; push_cast
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)
      linarith
    have hle : Real.log (rootDiscr K) ≤ Real.log ((m : ℝ) ^ (2 * (n + 1) + 1)) := by
      rw [Real.log_pow]
      push_cast
      nlinarith
    exact (Real.log_le_log_iff (by linarith) (pow_pos (by linarith) _)).1 hle
  obtain ⟨b_raw, hb_raw⟩ := SpanCost.small_basis K
  let b : Fin (n + 1) → K := fun i => b_raw (Fin.cast hK.symm i)
  have hb_span : Submodule.span ℚ (Set.range b) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx := b_raw.mem_span x
    refine Submodule.span_mono ?_ hx
    rintro _ ⟨j, rfl⟩
    exact ⟨Fin.cast hK j, by simp [b]⟩
  have hb_int : ∀ i, IsIntegral ℤ (b i) := fun i => (hb_raw _).1
  have hb_norm : ∀ i (φ : K →+* ℂ), ‖φ (b i)‖ ≤ 64 * (m : ℝ) ^ (2 * (n + 1) + 1) := by
    intro i φ
    have hw : ‖φ (b i)‖ ≤ 64 * rootDiscr K := (hb_raw (Fin.cast hK.symm i)).2 (InfinitePlace.mk φ)
    exact hw.trans (mul_le_mul_of_nonneg_left hroot (by norm_num))
  have hα : ∀ π : Fin (n + 1) → Fin (n + 1),
      ∃ a : K, (a = 0 ∧ ∀ y, y ∉ candFibreSet e π B) ∨
        (a ∈ candFibreSet e π B ∧
          ∀ y ∈ candFibreSet e π B, ‖fun j => e j a‖ ≤ ‖fun j => e j y‖) := by
    intro π
    by_cases hne : (candFibreSet e π B).Nonempty
    · obtain ⟨a, ha, hmin⟩ := Set.exists_min_image (candFibreSet e π B)
        (fun y => ‖fun j => e j y‖) (candFibreSet_finite e π B) hne
      exact ⟨a, Or.inr ⟨ha, hmin⟩⟩
    · exact ⟨0, Or.inl ⟨rfl, fun y hy => hne ⟨y, hy⟩⟩⟩
  choose α hα using hα
  refine ⟨α, ?_, fun π => ?_⟩
  · by_contra hK₀_ne
    let K₀ := IntermediateField.adjoin ℚ (Set.range α)
    have hnot_all : ¬ ∀ i : Fin (n + 1), b i ∈ K₀ := by
      intro hall
      apply hK₀_ne
      rw [eq_top_iff]
      intro x _
      have hx : x ∈ Submodule.span ℚ (Set.range b) := by rw [hb_span]; trivial
      have hx' : x ∈ K₀.toSubmodule :=
        Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hall i) hx
      exact hx'
    push Not at hnot_all
    obtain ⟨i₀, hi₀⟩ := hnot_all
    let θ : K := b i₀
    let rImpl : Fin (n + 1) → (K₀ →+* ℂ) := fun j => (e j).comp (algebraMap K₀ K)
    let π₀ : Fin (n + 1) → Fin (n + 1) := fun j =>
      if h : ∃ j', rImpl j' = rImpl j then Classical.choose h else 0
    have hπ₀_iff : ∀ j₁ j₂, π₀ j₁ = π₀ j₂ ↔ rImpl j₁ = rImpl j₂ := by
      intro j₁ j₂
      have h1 : rImpl (π₀ j₁) = rImpl j₁ := by
        have hex : ∃ j', rImpl j' = rImpl j₁ := ⟨j₁, rfl⟩
        dsimp only [π₀]; rw [dite_eq_left hex]; exact Classical.choose_spec hex
      have h2 : rImpl (π₀ j₂) = rImpl j₂ := by
        have hex : ∃ j', rImpl j' = rImpl j₂ := ⟨j₂, rfl⟩
        dsimp only [π₀]; rw [dite_eq_left hex]; exact Classical.choose_spec hex
      exact ⟨fun h => by rw [← h1, ← h2, h], fun h => by dsimp only [π₀]; rw [h]⟩
    have htrace_eq : ∀ (τ₀ : K₀ →+* ℂ) (y : K),
        ∑ j ∈ Finset.univ.filter (fun j => rImpl j = τ₀), e j y =
          τ₀ (Algebra.trace K₀ K y) := by
      intro τ₀ y
      let _ : Algebra K₀ ℂ := τ₀.toAlgebra
      have key := trace_eq_sum_embeddings (K := K₀) (L := K) (E := ℂ) (x := y)
      rw [RingHom.algebraMap_toAlgebra] at key
      refine Eq.trans ?_ key.symm
      refine Finset.sum_bij
        (fun j hj => (AlgHom.mk (e j) fun r =>
          DFunLike.congr_fun (Finset.mem_filter.1 hj).2 r : K →ₐ[K₀] ℂ))
        (fun _ _ => Finset.mem_univ _)
        (fun j₁ _ j₂ _ h => e.injective (RingHom.ext fun x => DFunLike.congr_fun h x))
        (fun φ _ => ⟨e.symm (φ : K →+* ℂ), Finset.mem_filter.2 ⟨Finset.mem_univ _, by
          ext r; simp only [rImpl, Equiv.apply_symm_apply, RingHom.comp_apply]; exact φ.commutes r⟩,
          by ext x; change e (e.symm (φ : K →+* ℂ)) x = φ x; rw [Equiv.apply_symm_apply]; rfl⟩)
        (fun _ _ => rfl)
    let β : K := Module.finrank K₀ K • θ - algebraMap K₀ K (Algebra.trace K₀ K θ)
    have htr0 : Algebra.trace K₀ K β = 0 := by
      dsimp only [β]; rw [map_sub, map_nsmul, Algebra.trace_algebraMap, sub_self]
    have hβ_ne : β ≠ 0 := by
      intro h0
      apply hi₀
      have h1 : (Module.finrank K₀ K : K) * θ ∈ K₀ := by
        have heq : Module.finrank K₀ K • θ = algebraMap K₀ K (Algebra.trace K₀ K θ) :=
          sub_eq_zero.1 h0
        rw [← nsmul_eq_mul, heq]
        exact (Algebra.trace K₀ K θ).2
      have h2 : (Module.finrank K₀ K : K) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
      have h3 := K₀.mul_mem (K₀.inv_mem (K₀.natCast_mem (Module.finrank K₀ K))) h1
      rwa [← mul_assoc, inv_mul_cancel₀ h2, one_mul] at h3
    have hβ_int : IsIntegral ℤ β :=
      ((hb_int i₀).nsmul _).sub ((Algebra.isIntegral_trace (hb_int i₀)).algebraMap)
    have hfib_β : FibreZero π₀ (fun j => e j β) := by
      intro a
      by_cases hex : ∃ j₀, π₀ j₀ = a
      · obtain ⟨j₀, rfl⟩ := hex
        have hf : Finset.univ.filter (fun j => π₀ j = π₀ j₀) =
            Finset.univ.filter (fun j => rImpl j = rImpl j₀) :=
          Finset.filter_congr fun j _ => hπ₀_iff j j₀
        rw [hf, htrace_eq (rImpl j₀) β, htr0, map_zero]
      · exact Finset.sum_eq_zero fun j hj => absurd ⟨j, (Finset.mem_filter.1 hj).2⟩ hex
    have hdeg_le : Module.finrank K₀ K ≤ n + 1 := by
      have hm_deg := Module.finrank_mul_finrank ℚ K₀ K
      rw [hK] at hm_deg
      have hp0 : 0 < Module.finrank ℚ K₀ := Module.finrank_pos
      calc Module.finrank K₀ K ≤ Module.finrank ℚ K₀ * Module.finrank K₀ K :=
            Nat.le_mul_of_pos_left _ hp0
        _ = n + 1 := hm_deg
    have hβ_norm : ‖fun j => e j β‖ ≤ B := by
      have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
      refine (pi_norm_le_iff_of_nonneg hB_nn).2 fun j => ?_
      dsimp only [β]
      rw [map_sub, map_nsmul]
      have h1 : ‖Module.finrank K₀ K • e j θ‖ ≤
          (n + 1 : ℝ) * (64 * (m : ℝ) ^ (2 * (n + 1) + 1)) := by
        refine norm_nsmul_le.trans ?_
        have hd' : ((Module.finrank K₀ K : ℕ) : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast hdeg_le
        exact mul_le_mul hd' (hb_norm i₀ (e j)) (norm_nonneg _) (by positivity)
      have h2 : ‖e j (algebraMap K₀ K (Algebra.trace K₀ K θ))‖ ≤
          (n + 1 : ℝ) * (64 * (m : ℝ) ^ (2 * (n + 1) + 1)) := by
        change ‖rImpl j (Algebra.trace K₀ K θ)‖ ≤ _
        rw [← htrace_eq (rImpl j) θ]
        refine (norm_sum_le _ _).trans ?_
        refine (Finset.sum_le_card_nsmul _ _ (64 * (m : ℝ) ^ (2 * (n + 1) + 1))
          fun j' _ => hb_norm i₀ (e j')).trans ?_
        rw [nsmul_eq_mul]
        have hc : ((Finset.univ.filter (fun j' => rImpl j' = rImpl j)).card : ℝ) ≤ (n + 1 : ℝ) := by
          have := Finset.card_filter_le (Finset.univ : Finset (Fin (n + 1)))
            (fun j' => rImpl j' = rImpl j)
          rw [Finset.card_univ, Fintype.card_fin] at this
          exact_mod_cast this
        exact mul_le_mul_of_nonneg_right hc (by positivity)
      calc ‖Module.finrank K₀ K • e j θ - e j (algebraMap K₀ K (Algebra.trace K₀ K θ))‖
          ≤ ‖Module.finrank K₀ K • e j θ‖ + ‖e j (algebraMap K₀ K (Algebra.trace K₀ K θ))‖ :=
            norm_sub_le _ _
        _ ≤ (n + 1 : ℝ) * (64 * (m : ℝ) ^ (2 * (n + 1) + 1)) +
            (n + 1 : ℝ) * (64 * (m : ℝ) ^ (2 * (n + 1) + 1)) := add_le_add h1 h2
        _ = B := by dsimp only [B]; ring
    have hβ_mem : β ∈ candFibreSet e π₀ B := ⟨hβ_int, hβ_ne, hfib_β, hβ_norm⟩
    rcases hα π₀ with ⟨_, hnone⟩ | ⟨hS, _⟩
    · exact hnone β hβ_mem
    · have hmem0 : α π₀ ∈ K₀ := IntermediateField.subset_adjoin ℚ _ ⟨π₀, rfl⟩
      have hzero_α : α π₀ = 0 := by
        have h0 := hS.2.2.1 (π₀ 0)
        have hc : ∀ j ∈ Finset.univ.filter (fun j => π₀ j = π₀ 0),
            e j (α π₀) = e 0 (α π₀) := by
          intro j hj
          have hr := (hπ₀_iff j 0).1 (Finset.mem_filter.1 hj).2
          exact DFunLike.congr_fun hr ⟨α π₀, hmem0⟩
        rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_zero] at h0
        rcases h0 with hcard0 | he0_z
        · exact absurd hcard0
            (Finset.card_ne_zero.2 ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩)
        · exact (map_eq_zero (e 0)).1 he0_z
      exact hS.2.1 hzero_α
  · rcases hα π with ⟨h0, _⟩ | ⟨hS, hmin⟩
    · exact Or.inl h0
    · refine Or.inr ⟨fun j => e j (α π), ?_, hS.2.2.2, by dsimp only; rw [he0]⟩
      refine ⟨hS.1.map (e 0).toIntAlgHom, ?_, hS.2.2.1, (map_ne_zero (e 0)).2 hS.2.1, ?_,
        unramifiedRadicalCond_of_discr_dvd (e 0) m (α π) hdiscr⟩
      · intro x
        have hmp : minpoly ℚ (e 0 (α π)) = minpoly ℚ (α π) :=
          minpoly.algHom_eq (e 0).toRatAlgHom (e 0).injective (α π)
        have hr := NumberField.Embeddings.range_eval_eq_rootSet_minpoly K ℂ (α π)
        have hne_mp : minpoly ℚ (α π) ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral (α π))
        rw [hmp]
        constructor
        · intro hx
          have hx' : x ∈ (minpoly ℚ (α π)).rootSet ℂ :=
            (Polynomial.mem_rootSet.2 ⟨hne_mp, hx⟩)
          rw [← hr] at hx'
          obtain ⟨φ, hφ⟩ := hx'
          exact ⟨e.symm φ, by simpa using hφ⟩
        · rintro ⟨j, rfl⟩
          have hx' : e j (α π) ∈ (minpoly ℚ (α π)).rootSet ℂ := by
            rw [← hr]; exact ⟨e j, rfl⟩
          exact (Polynomial.mem_rootSet.1 hx').2
      · intro R hIntR hFibR hLtR
        have hy : ∀ j, Polynomial.aeval (e j (α π)) R = e j (Polynomial.aeval (α π) R) :=
          fun j => by
            rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂,
              RingHom.ext_rat ((e j).comp (algebraMap ℚ K)) (algebraMap ℚ ℂ)]
        simp only [hy] at hIntR hFibR hLtR ⊢
        by_contra hneR
        have hne' : Polynomial.aeval (α π) R ≠ 0 := fun h => hneR (by rw [h, map_zero])
        have hint' : IsIntegral ℤ (Polynomial.aeval (α π) R) :=
          (isIntegral_algHom_iff (e 0).toIntAlgHom (e 0).injective).1
            (show IsIntegral ℤ ((e 0).toIntAlgHom (Polynomial.aeval (α π) R)) from hIntR)
        have hmemR : Polynomial.aeval (α π) R ∈ candFibreSet e π B :=
          ⟨hint', hne', hFibR, hLtR.le.trans hS.2.2.2⟩
        exact absurd (hmin _ hmemR) (not_le.2 hLtR)

end ShortFibreGenerators

end TruthMines.Results.PlaneCubicCampana.WeierstrassFibre
