/- SPDX-License-Identifier: MIT -/
module

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.FieldDivision
public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth.RootLevels
import Mathlib.LinearAlgebra.Pi
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Rational curves in the unramified parameter torus -/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth

noncomputable section

section

open Polynomial
theorem rationalIdentity_on_infiniteSet
    (a b c d : ℂ[X]) (S : Set ℂ) (hS : S.Infinite)
    (ha : ∀ z ∈ S, b.eval z ≠ 0 ∧ d.eval z ≠ 0)
    (h : ∀ z ∈ S, a.eval z / b.eval z = c.eval z / d.eval z)
    (t : ℂ) (hb : b.eval t ≠ 0) (hd : d.eval t ≠ 0) :
      a.eval t / b.eval t = c.eval t / d.eval t := by
  have hp : a*d = c*b := (a*d).eq_of_infinite_eval_eq (c*b)
    (hS.mono (fun z hz => by
      simpa only [Set.mem_ofPred_eq,eval_mul] using (div_eq_div_iff (ha z hz).1 (ha z hz).2).1 (h z hz)))
  apply (div_eq_div_iff hb hd).2
  simpa only [eval_mul] using congrArg (fun p : ℂ[X] => p.eval t) hp

end

section

open Polynomial


/-- Pointwise rationality on a specified non-pole locus. -/
def RationalOn (D : Set ℂ) (f : ℂ → ℂ) : Prop :=
  ∃ p q : ℂ[X], ∀ z ∈ D, q.eval z ≠ 0 ∧ f z = p.eval z / q.eval z

variable {D : Set ℂ} {f g : ℂ → ℂ}

theorem RationalOn.congr (hf : RationalOn D f)
    (h : ∀ z ∈ D, f z = g z) : RationalOn D g := by
  obtain ⟨p,q,hq⟩ := hf
  exact ⟨p,q,fun z hz => ⟨(hq z hz).1,(h z hz).symm.trans (hq z hz).2⟩⟩

theorem RationalOn.const (c : ℂ) : RationalOn D (fun _ => c) :=
  ⟨C c,1,by simp⟩

theorem RationalOn.id : RationalOn D (fun z => z) :=
  ⟨X,1,by simp⟩

theorem RationalOn.add (hf : RationalOn D f) (hg : RationalOn D g) :
    RationalOn D (fun z => f z + g z) := by
  obtain ⟨p,q,hq⟩ := hf
  obtain ⟨r,s,hs⟩ := hg
  refine ⟨p*s+r*q,q*s,fun z hz => ?_⟩
  simp only [eval_add,eval_mul]
  obtain ⟨hqn,hf⟩ := hq z hz
  obtain ⟨hsn,hg⟩ := hs z hz
  refine ⟨mul_ne_zero hqn hsn,?_⟩
  rw [hf,hg]
  field_simp

theorem RationalOn.mul (hf : RationalOn D f) (hg : RationalOn D g) :
    RationalOn D (fun z => f z * g z) := by
  obtain ⟨p,q,hq⟩ := hf
  obtain ⟨r,s,hs⟩ := hg
  refine ⟨p*r,q*s,fun z hz => ?_⟩
  simp only [eval_mul]
  refine ⟨mul_ne_zero (hq z hz).1 (hs z hz).1,?_⟩
  rw [(hq z hz).2,(hs z hz).2,div_mul_div_comm]

theorem RationalOn.inv (hf : RationalOn D f) (hn : ∀ z ∈ D, f z ≠ 0) :
    RationalOn D (fun z => (f z)⁻¹) := by
  obtain ⟨p,q,hq⟩ := hf
  refine ⟨q,p,fun z hz => ?_⟩
  have hne : p.eval z ≠ 0 := by
    intro h
    exact hn z hz (by rw [(hq z hz).2,h,zero_div])
  refine ⟨hne,?_⟩
  change (f z)⁻¹ = q.eval z/p.eval z
  rw [(hq z hz).2,inv_div]

theorem RationalOn.div (hf : RationalOn D f) (hg : RationalOn D g)
    (hn : ∀ z ∈ D, g z ≠ 0) :
    RationalOn D (fun z => f z / g z) := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv hn)

theorem RationalOn.pow (hf : RationalOn D f) (k : ℕ) :
    RationalOn D (fun z => f z ^ k) := by
  induction k with
  | zero => simpa using RationalOn.const (D := D) 1
  | succ k hk => simpa only [pow_succ] using hk.mul hf

theorem RationalOn.zpow (hf : RationalOn D f) (hn : ∀ z ∈ D, f z ≠ 0) (k : ℤ) :
    RationalOn D (fun z => f z ^ k) := by
  cases k with
  | ofNat n => simpa only [Int.ofNat_eq_natCast,zpow_natCast] using hf.pow n
  | negSucc n =>
    have hz : ∀ z ∈ D, f z ^ (n+1) ≠ 0 := fun z hz => pow_ne_zero _ (hn z hz)
    simpa only [zpow_negSucc] using (hf.pow (n+1)).inv hz

theorem RationalOn.polynomial (hf : RationalOn D f) (p : ℂ[X]) :
    RationalOn D (fun z => p.eval (f z)) := by
  induction p using Polynomial.induction_on' with
  | add p p' hp hp' => simpa only [eval_add] using hp.add hp'
  | monomial n c =>
    simpa only [eval_monomial] using (RationalOn.const (D := D) c).mul (hf.pow n)

theorem RationalOn.finset_sum {A : Type*} (s : Finset A) (p : A → ℂ → ℂ)
    (h : ∀ a ∈ s, RationalOn D (p a)) : RationalOn D (fun z => ∑ a ∈ s, p a z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using RationalOn.const (D := D) 0
  | insert a t ha ih =>
    simpa only [Finset.sum_insert ha] using
      (h a (Finset.mem_insert_self a t)).add (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

theorem RationalOn.finset_prod {A : Type*} (s : Finset A) (p : A → ℂ → ℂ)
    (h : ∀ a ∈ s, RationalOn D (p a)) : RationalOn D (fun z => ∏ a ∈ s, p a z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using RationalOn.const (D := D) 1
  | insert a t ha ih =>
    simpa only [Finset.prod_insert ha] using
      (h a (Finset.mem_insert_self a t)).mul (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

theorem RationalOn.unique_from (hf : RationalOn D f) (hg : RationalOn D g)
    {E : Set ℂ} (hE : E.Infinite) (hED : E ⊆ D)
    (h : ∀ z ∈ E, f z = g z) : ∀ z ∈ D, f z = g z := by
  obtain ⟨p,q,hq⟩ := hf
  obtain ⟨r,s,hs⟩ := hg
  intro z hz
  rw [(hq z hz).2,(hs z hz).2]
  apply rationalIdentity_on_infiniteSet p q r s E hE
  · exact fun t ht => ⟨(hq t (hED ht)).1,(hs t (hED ht)).1⟩
  · intro t ht
    rw [← (hq t (hED ht)).2,← (hs t (hED ht)).2]
    exact h t ht
  · exact (hq z hz).1
  · exact (hs z hz).1

end

section

open Matrix MeasureTheory Metric Filter Topology Polynomial
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open TruthMines.Core.LinearAlgebra.GeneralLinear


variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (v : FinPlace K) {i j : Fin n}
local notation "Fv" => Place.Completion (Place.fin v)
local notation "Gv" => FinitePlaceGL n v
local notation "Kv" => finitePlaceIntegralSubgroup n v
local notation "Bv" => upperBorel (F := Fv) n
local notation "q" => v.asIdeal.absNorm

/-- The finite compact quotient gives a shared coordinate expansion for every
linear map defined on this genuine right level. -/
theorem rightLevel_coordinate_expansion
    {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (U : OpenSubgroup Kv) [Fintype (Kv ⧸ U.toSubgroup)] [DecidableEq (Kv ⧸ U.toSubgroup)]
    (T : rightLevel v U →ₗ[ℂ] V) (ψ : rightLevel v U) :
    T ψ = ∑ c : Kv ⧸ U.toSubgroup,
      rightLevelEval v U ψ c • T (rightLevelEvalRetraction v U (Pi.single c 1)) := by
  let W := Kv ⧸ U.toSubgroup
  let A := rightLevelEvalRetraction v U
  let E := rightLevelEval v U
  let e : W → W → ℂ := fun c => Pi.single c 1
  have hsum : E ψ = ∑ c : W, E ψ c • e c := by
    funext d
    rw [Finset.sum_apply,Finset.sum_eq_single d]
    · simp [e]
    · intro c _ hcd
      simp [e,Ne.symm hcd]
    · simp
  calc
    T ψ = T (A (E ψ)) := congrArg T (rightLevelEvalRetraction_apply v U ψ).symm
    _ = T (A (∑ c : W, E ψ c • e c)) := congrArg (fun x => T (A x)) hsum
    _ = _ := by rw [map_sum,map_sum]; simp only [map_smul]; rfl

/-- A linear polynomial-valued map on one open compact level sends families of
rational compact coordinates to rational coefficients, even if the evaluation
argument itself varies rationally. -/
theorem rightLevel_polynomial_evaluation (U : OpenSubgroup Kv)
    (S : Set ℂ) (ψ : ℂ → rightLevel v U) (r : ℂ → ℂ) (hr : RationalOn S r)
    (hψ : ∀ c : Kv ⧸ U.toSubgroup, RationalOn S (fun t => rightLevelEval v U (ψ t) c))
    (T : rightLevel v U →ₗ[ℂ] ℂ[X]) :
    RationalOn S (fun t => (T (ψ t)).eval (r t)) := by
  classical
  have : CompactSpace Kv :=
    isCompact_iff_compactSpace.mp (finitePlaceIntegralSubgroup_isCompact n v)
  let fQ : Fintype (Kv ⧸ U.toSubgroup) := Fintype.ofFinite _
  let dQ : DecidableEq (Kv ⧸ U.toSubgroup) := Classical.decEq _
  let term (c : Kv ⧸ U.toSubgroup) (t : ℂ) := rightLevelEval v U (ψ t) c *
    (T (rightLevelEvalRetraction v U (Pi.single c 1))).eval (r t)
  apply (RationalOn.finset_sum Finset.univ term (fun c _ => (hψ c).mul (hr.polynomial _))).congr
  intro t _
  have he := rightLevel_coordinate_expansion v U T (ψ t)
  rw [he,Polynomial.eval_finsetSum]
  simp [term,Polynomial.smul_eq_C_mul]

/-- Polynomial coordinates of the parameter curve, without a nonzero-input
restriction. The unit-valued curve agrees with these coordinates away from zero. -/
def parameterCurveComplex (a : Fin n → ℂ) (e : Fin n → ℕ) (t : ℂ) (i : Fin n) : ℂ :=
  a i * t ^ e i

theorem parameterCurveComplex_ratio_eq (a : Fin n → ℂ) (e : Fin n → ℕ)
    {t : ℂ} (ht : t ≠ 0) {i j : Fin n} (h : e j ≤ e i) :
    parameterCurveComplex a e t i / parameterCurveComplex a e t j =
      (a i / a j) * t ^ (e i - e j) := by
  simp only [parameterCurveComplex]
  rw [← div_mul_div_comm]
  have he : e i = (e i - e j) + e j := by omega
  have hpow : t ^ e i / t ^ e j = t ^ (e i - e j) := by
    calc
      _ = (t ^ (e i - e j) * t ^ e j) / t ^ e j := by congr 1; rw [← pow_add, ← he]
      _ = _ := mul_div_cancel_right₀ _ (pow_ne_zero _ ht)
  rw [hpow]

/-- Build the one-variable curve through any given torus point. -/
def parameterCurve (α : Fin n → ℂˣ) (e : Fin n → ℕ) (t : ℂ) (i : Fin n) : ℂˣ := by
  classical
  exact if ht : t ≠ 0 then α i * Units.mk0 t ht ^ e i else α i

@[simp] theorem parameterCurve_one (α : Fin n → ℂˣ) (e : Fin n → ℕ) :
    parameterCurve α e 1 = α := by
  funext i
  simp [parameterCurve]

/-- The old torus curve keeps its value at zero; this identity is punctured. -/
theorem parameterCurve_coe_eq_complex (α : Fin n → ℂˣ) (e : Fin n → ℕ)
    {t : ℂ} (ht : t ≠ 0) (i : Fin n) :
    (parameterCurve α e t i : ℂ) = parameterCurveComplex (fun j => (α j : ℂ)) e t i := by
  simp [parameterCurve, parameterCurveComplex, ht, Units.val_pow_eq_pow_val]

theorem parameterCurve_coordinate (S : Set ℂ) (hS : ∀ t ∈ S, t ≠ 0)
    (α : Fin n → ℂˣ) (e : Fin n → ℕ) (i : Fin n) :
    RationalOn S (fun t => (parameterCurve α e t i : ℂ)) := by
  apply ((RationalOn.const (D := S) (α i : ℂ)).mul ((RationalOn.id (D := S)).pow (e i))).congr
  intro t ht
  exact (parameterCurve_coe_eq_complex α e (hS t ht) i).symm

theorem parameterCurve_ratio (S : Set ℂ) (hS : ∀ t ∈ S, t ≠ 0)
    (α : Fin n → ℂˣ) (e : Fin n → ℕ) (i j : Fin n) :
    RationalOn S (fun t => (parameterCurve α e t i : ℂ) / parameterCurve α e t j) :=
  (parameterCurve_coordinate S hS α e i).div (parameterCurve_coordinate S hS α e j)
    (fun _t _ => Units.ne_zero _)

end

section

open Matrix Filter Topology
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Intertwining


variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (v : FinPlace K)
local notation "q" => v.asIdeal.absNorm

/-- Normalized rank-one denominators for all ordered roots are nonzero. This
condition allows equal inducing parameters unless they produce a split pole. -/
def GenericParameter (α : Fin n → ℂˣ) : Prop :=
  ∀ i j : Fin n, i ≠ j → (α i : ℂ)/α j ≠ (q : ℂ)

def descentExponents (i : Fin n) : ℕ := n-1-i.val

theorem descentExponents_strictAnti : StrictAnti (@descentExponents n) := by
  intro i j hij
  have hj := j.isLt
  change i.val < j.val at hij
  unfold descentExponents
  omega

private theorem parameterCurve_ratio_eq (α : Fin n → ℂˣ) (e : Fin n → ℕ)
    (t : ℂ) (ht : t ≠ 0) {i j : Fin n} (h : e j ≤ e i) :
    (parameterCurve α e t i : ℂ)/parameterCurve α e t j =
      ((α i : ℂ)/α j) * t^(e i-e j) := by
  rw [parameterCurve_coe_eq_complex α e ht i, parameterCurve_coe_eq_complex α e ht j]
  exact parameterCurveComplex_ratio_eq _ e ht h

/-- The same punctured disc enters every increasing-root chamber and avoids both
split pole hyperplanes on every ordered pair. -/
theorem exists_full_curve_chamber (α : Fin n → ℂˣ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℂ, t ≠ 0 → ‖t‖ < ε →
      (∀ i j : Fin n, i < j →
        ‖(parameterCurve α descentExponents t i : ℂ)/parameterCurve α descentExponents t j‖ <
          (q : ℝ)⁻¹) ∧ GenericParameter v (parameterCurve α descentExponents t) := by
  obtain ⟨C,hC⟩ := (Set.finite_range
    (fun p : Fin n × Fin n => ‖(α p.1 : ℂ)/α p.2‖)).bddAbove
  let R := max 1 C
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have hq : 1 < (q : ℝ) := by
    exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v)
  let ε := min 1 ((q : ℝ)⁻¹/R)
  have hε : 0 < ε := lt_min zero_lt_one (div_pos (inv_pos.mpr (zero_lt_one.trans hq)) hR)
  refine ⟨ε,hε,fun t ht hb => ?_⟩
  have ht1 : ‖t‖ < 1 := hb.trans_le (min_le_left _ _)
  have hfw (i j : Fin n) (hij : i < j) :
      ‖(parameterCurve α descentExponents t i : ℂ)/parameterCurve α descentExponents t j‖ <
        (q : ℝ)⁻¹ := by
    have hji := descentExponents_strictAnti hij
    rw [parameterCurve_ratio_eq α descentExponents t ht hji.le,norm_mul,norm_pow]
    have hc : ‖(α i : ℂ)/α j‖ ≤ R := (hC ⟨(i,j),rfl⟩).trans (le_max_right _ _)
    let k := descentExponents i - descentExponents j
    have hk : 1 ≤ k := by omega
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hk
    have hl : ‖t‖^k ≤ ‖t‖ := by
      rw [hm,pow_add,pow_one]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht1.le)
    calc
      _ ≤ R * ‖t‖ := mul_le_mul hc hl (pow_nonneg (norm_nonneg _) _) hR.le
      _ < (q : ℝ)⁻¹ := by
        have hb' := mul_lt_mul_of_pos_left (hb.trans_le (min_le_right _ _)) hR
        have hmul : R * ((q : ℝ)⁻¹/R) = (q : ℝ)⁻¹ := by field_simp
        rwa [hmul] at hb'
  refine ⟨hfw,?_⟩
  intro i j hij hEq
  rcases lt_or_gt_of_ne hij with h | h
  · have hh := hfw i j h
    rw [hEq,Complex.norm_natCast] at hh
    exact (lt_asymm hq (hh.trans (inv_lt_one_of_one_lt₀ hq))).elim
  · have hh := hfw j i h
    have hI : (parameterCurve α descentExponents t j : ℂ)/parameterCurve α descentExponents t i =
        ((parameterCurve α descentExponents t i : ℂ)/parameterCurve α descentExponents t j)⁻¹ := by
      rw [inv_div]
    rw [hI,hEq,norm_inv,Complex.norm_natCast] at hh
    exact (lt_irrefl _ hh).elim

end

end

end TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth
