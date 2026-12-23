module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Reverse
public import TruthMines.Core.NumberTheory.Automorphic.PrincipalSeries
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.CasselmanAlgebra.LaurentLines
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Tactic.LinearCombination
import TruthMines.Core.NumberTheory.Automorphic.Intertwining.SimpleRoots
import TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth.RootLevels
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.CasselmanAlgebra.Cone
public import Mathlib.Algebra.Polynomial.BigOperators

/-! # Weyl equations and Euler factorization

Reciprocal-polynomial separation and the Weyl equations force the Euler product on the parameter torus.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.CasselmanAlgebra

section RootSeparationPart

open Set Polynomial
open scoped Polynomial

private theorem eval_reflect_eq (N : ℕ) (Q : ℂ[X]) (hN : Q.natDegree ≤ N)
    {t : ℂ} (ht : t ≠ 0) : (Q.reflect N).eval t = Q.eval t⁻¹ * t^N := by
  let : Invertible (t⁻¹) := invertibleOfNonzero (inv_ne_zero ht)
  have h := eval₂_reflect_mul_pow (RingHom.id ℂ) t⁻¹ N Q hN
  simp only [invOf_eq_inv,inv_inv] at h
  change (Q.reflect N).eval t * (t⁻¹)^N = Q.eval t⁻¹ at h
  calc
    _ = (Q.reflect N).eval t * ((t⁻¹)^N * t^N) := by rw [inv_pow,inv_mul_cancel₀ (pow_ne_zero N ht),mul_one]
    _ = _ := by rw [← mul_assoc,h]

/-- Reciprocal factors with separated roots force polynomial uniqueness. -/
theorem equality_of_reciprocal_relation (A B P Q : ℂ[X]) (D : ℕ)
    (hA : A.eval 0 = 1) (hP : P.eval 0 = 1) (hQ : Q.eval 0 = 1)
    (hdegA : A.natDegree = D) (hdegB : B.natDegree = D)
    (hAz : ∀ t : ℂ, ‖t‖ ≤ 1 → A.eval t ≠ 0)
    (hBz : ∀ t : ℂ, 1 ≤ ‖t‖ → B.eval t ≠ 0)
    {s : Set ℂ} (hs : s.Infinite)
    (hf : ∀ t ∈ s, t ≠ 0 ∧ A.eval t * Q.eval t⁻¹ * t^D = B.eval t * P.eval t) :
    P = A := by
  let N := max D Q.natDegree
  have hDN : D ≤ N := le_max_left _ _
  have hQN : Q.natDegree ≤ N := le_max_right _ _
  let C₀ : ℂ[X] := X^(N-D) * B
  have hE : A * Q.reflect N = C₀ * P := by
    apply eq_of_infinite_eval_eq
    apply hs.mono
    intro t hts
    obtain ⟨ht,h⟩ := hf t hts
    change (A * Q.reflect N).eval t = (X^(N-D) * B * P).eval t
    simp only [eval_mul,eval_pow,eval_X,eval_reflect_eq N Q hQN ht]
    have he : t^N = t^D * t^(N-D) := by
      rw [← pow_add,Nat.add_sub_of_le hDN]
    calc
      _ = (A.eval t * Q.eval t⁻¹ * t^D) * t^(N-D) := by rw [he]; ring
      _ = _ := by rw [h]; ring
  have hcop : IsCoprime A C₀ := by
    apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ A C₀).mpr
    intro t
    by_cases ht : ‖t‖ ≤ 1
    · exact Or.inl (by simpa using hAz t ht)
    · have htn : 1 ≤ ‖t‖ := le_of_lt (lt_of_not_ge ht)
      have ht0 : t ≠ 0 := fun he =>
        (not_le_of_gt (zero_lt_one : (0 : ℝ) < 1)) (by simpa [he] using htn)
      have hz := mul_ne_zero (pow_ne_zero (N-D) ht0) (hBz t htn)
      exact Or.inr (by simpa [C₀,eval_mul,eval_X,eval_pow] using hz)
  have hA0 : A ≠ 0 := fun he => by simp [he] at hA
  have hP0 : P ≠ 0 := fun he => by simp [he] at hP
  have hB0 : B ≠ 0 := fun he => by simpa [he] using (hBz 1 (by simp))
  have hC0 : C₀ ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hB0
  have hcoeff : (Q.reflect N).coeff N = 1 := by
    rw [coeff_reflect,revAt_le le_rfl,Nat.sub_self]
    rw [coeff_zero_eq_eval_zero,hQ]
  have hQ0 : Q.reflect N ≠ 0 := fun he => by simp [he] at hcoeff
  have hdegQ : (Q.reflect N).natDegree = N :=
    le_antisymm (by simpa only [max_eq_left hQN] using
      (natDegree_reflect_le (N := N) (p := Q)))
      (le_natDegree_of_ne_zero (by rw [hcoeff]; exact one_ne_zero))
  have hdegC : C₀.natDegree = N := by
    rw [show C₀ = X^(N-D) * B from rfl,natDegree_mul (pow_ne_zero _ X_ne_zero) hB0,
      natDegree_pow,natDegree_X,mul_one,hdegB,Nat.sub_add_cancel hDN]
  have hpdeg : P.natDegree = D := by
    have he := congrArg natDegree hE
    rw [natDegree_mul hA0 hQ0,natDegree_mul hC0 hP0,hdegA,hdegQ,hdegC] at he
    omega
  have hdiv : A ∣ C₀ * P := ⟨Q.reflect N,hE.symm⟩
  obtain ⟨R,hR⟩ := hcop.dvd_of_dvd_mul_left hdiv
  have hR0 : R ≠ 0 := fun he => hP0 (by simp [hR,he])
  rw [hR,natDegree_mul hA0 hR0,hdegA] at hpdeg
  have hb := eq_C_of_natDegree_eq_zero (p := R) (show R.natDegree = 0 by omega)
  rw [hR,hb,eval_mul,eval_C,hA,one_mul] at hP
  rw [hR,hb,hP,C_1,mul_one]

end RootSeparationPart

section WeylLinesPart

open Set
open TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth (puncturedDisk_infinite RationalOn)
open scoped BigOperators

variable {n : ℕ}

theorem mem_positiveRootPairs {p : Fin n × Fin n} : p ∈ positiveRootPairs n ↔ p.1 < p.2 := by
  simp [positiveRootPairs]

def rootFactor (c : ℂ) (a : Fin n → ℂ) (p : Fin n × Fin n) : ℂ :=
  1 - c * (a p.1 / a p.2)

def denominator (c : ℂ) (a : Fin n → ℂ) : ℂ :=
  ∏ p ∈ positiveRootPairs n, rootFactor c a p

theorem rootFactor_lines (c : ℂ) (p : Fin n × Fin n) :
    HasLaurentLines (fun a => rootFactor c a p) := by
  intro a j
  simpa [rootFactor, div_eq_mul_inv, sub_eq_add_neg] using
    (RationalOn.const 1).add ((RationalOn.const (-c)).mul
      ((lines_coord p.1 1 a j).mul (lines_coord p.2 (-1) a j)))

theorem denominator_lines (c : ℂ) : HasLaurentLines (denominator (n := n) c) :=
  fun a j => RationalOn.finset_prod _ _ fun p _ => rootFactor_lines c p a j

private theorem rootFactor_ne_zero (c : ℂ) (hc : ‖c‖ < 1)
    (a : Fin n → ℂ) (ha : ∀ i, ‖a i‖ = 1) (p : Fin n × Fin n) :
    rootFactor c a p ≠ 0 := by
  unfold rootFactor
  apply sub_ne_zero.mpr
  intro h
  have hn := congrArg norm h
  rw [norm_one,norm_mul,norm_div,ha,ha,div_one,mul_one] at hn
  exact (ne_of_gt hc) hn

theorem denominator_ne_zero (c : ℂ) (hc : ‖c‖ < 1)
    (a : Fin n → ℂ) (ha : ∀ i, ‖a i‖ = 1) : denominator c a ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun p _ => rootFactor_ne_zero c hc a ha p)

private theorem rootPart_eq_split (c : ℂ) (a : Fin n → ℂ) (i j : Fin n) (hij : i < j) :
    denominator c a = rootFactor c a (i,j) *
        ∏ p ∈ (positiveRootPairs n).erase (i,j), rootFactor c a p := by
  exact (Finset.mul_prod_erase _ _ (mem_positiveRootPairs.mpr hij)).symm

private theorem swapped_remaining_roots (c : ℂ) (a : Fin n → ℂ) (i j : Fin n)
    (hij : i.val+1 = j.val) :
    (∏ p ∈ (positiveRootPairs n).erase (i,j), rootFactor c (a ∘ Equiv.swap i j) p) =
      ∏ p ∈ (positiveRootPairs n).erase (i,j), rootFactor c a p := by
  let t := Equiv.swap i j
  let e := Equiv.prodCongr t t
  exact Finset.prod_equiv e (fun p => (Intertwining.swapPair_mem_erase hij p).symm)
    (fun _ _ => rfl)

private theorem simple_relation_of_unit_circle (c : ℂ) (F : (Fin n → ℂ) → ℂ)
    (hF : HasLaurentLines F) (i j : Fin n) (hij : i ≠ j)
    (hf : ∀ a : Fin n → ℂ, (∀ k, a k ≠ 0) → ‖a i / a j‖ < 1 →
      rootFactor c a (i,j) * F (a ∘ Equiv.swap i j) = rootFactor c a (j,i) * F a)
    (a : Fin n → ℂ) (ha : ∀ i, ‖a i‖ = 1) :
    rootFactor c a (i,j) * F (a ∘ Equiv.swap i j) = rootFactor c a (j,i) * F a := by
  let H (b : Fin n → ℂ) :=
    rootFactor c b (i,j) * F (b ∘ Equiv.swap i j) - rootFactor c b (j,i) * F b
  have hH : HasLaurentLines H := by
    intro b k
    simpa only [H, sub_eq_add_neg, neg_one_mul] using
      ((rootFactor_lines c (i,j) b k).mul (lines_perm hF (Equiv.swap i j) b k)).add
        ((RationalOn.const (-1)).mul ((rootFactor_lines c (j,i) b k).mul (hF b k)))
  have ha0 (k : Fin n) : a k ≠ 0 := fun h => by simpa [h] using ha k
  have h := (hH a i).unique_from (RationalOn.const 0) (puncturedDisk_infinite 1 zero_lt_one)
    (by intro t ht; exact ht.1) (by
      intro t ht
      change t ≠ 0 ∧ ‖t‖ < 1 at ht
      refine sub_eq_zero.mpr (hf _ ?_ ?_)
      · intro k
        by_cases hki : k=i
        · subst k; simpa only [Function.update_self] using ht.1
        · rw [Function.update_of_ne hki]; exact ha0 k
      · rw [Function.update_self,Function.update_of_ne hij.symm,norm_div,ha,div_one]
        exact ht.2) (a i) (ha0 i)
  exact sub_eq_zero.mp (by simpa only [Function.update_eq_self] using h)

theorem quotient_invariant_of_simple (c : ℂ) (hc : ‖c‖ < 1) (F : (Fin n → ℂ) → ℂ)
    (hF : HasLaurentLines F)
    (hf : ∀ (a : Fin n → ℂ) (i j : Fin n), i.val+1 = j.val →
      (∀ k, a k ≠ 0) → ‖a i / a j‖ < 1 →
      rootFactor c a (i,j) * F (a ∘ Equiv.swap i j) = rootFactor c a (j,i) * F a)
    (w : Equiv.Perm (Fin n)) (a : Fin n → ℂ) (ha : ∀ i, ‖a i‖ = 1) :
    F (a ∘ w) / denominator c (a ∘ w) = F a / denominator c a := by
  let H : Submonoid (Equiv.Perm (Fin n)) := {
    carrier := {w | ∀ a : Fin n → ℂ, (∀ i, ‖a i‖ = 1) →
      F (a ∘ w) / denominator c (a ∘ w) = F a / denominator c a}
    one_mem' := fun _ _ => rfl
    mul_mem' := by
      intro u v hu hv a ha
      exact (hv (a ∘ u) (fun x => ha (u x))).trans (hu a ha) }
  have hs (i j : Fin n) (h : i.val+1 = j.val) : Equiv.swap i j ∈ H := by
    intro a ha
    have hlt : i < j := show i.val < j.val by omega
    have he := simple_relation_of_unit_circle c F hF i j hlt.ne (fun b hb hr => hf b i j h hb hr) a ha
    apply (div_eq_div_iff (denominator_ne_zero c hc _ (fun k => ha _))
      (denominator_ne_zero c hc a ha)).mpr
    change F (a ∘ Equiv.swap i j) * denominator c a =
      F a * denominator c (a ∘ Equiv.swap i j)
    rw [rootPart_eq_split c a i j hlt,rootPart_eq_split c (a ∘ Equiv.swap i j) i j hlt,
      swapped_remaining_roots c a i j h]
    have hfac : rootFactor c (a ∘ Equiv.swap i j) (i,j) = rootFactor c a (j,i) := by
      simp [rootFactor]
    rw [hfac]
    linear_combination
      (∏ p ∈ (positiveRootPairs n).erase (i,j), rootFactor c a p) * he
  have hall : w ∈ H := by
    cases n with
    | zero =>
      have h : w = 1 := Subsingleton.elim _ _
      simpa only [h] using H.one_mem
    | succ m =>
      have hH : Submonoid.closure (Set.range fun i : Fin m => Equiv.swap i.castSucc i.succ) ≤ H := by
        apply Submonoid.closure_le.mpr
        rintro _ ⟨i,rfl⟩
        exact hs i.castSucc i.succ rfl
      rw [Equiv.Perm.mclosure_swap_castSucc_succ] at hH
      exact hH (Submonoid.mem_top w)
  exact hall a ha

end WeylLinesPart

section FactorizationPart

open Polynomial Set
open TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth (descentExponents descentExponents_strictAnti RationalOn parameterCurveComplex parameterCurveComplex_ratio_eq)
open scoped BigOperators Polynomial

variable {n : ℕ}

def width (p : Fin n × Fin n) : ℕ := p.2.val-p.1.val

def totalWidth (n : ℕ) : ℕ := ∑ p ∈ positiveRootPairs n, width p

def plusFactor (c : ℂ) (a : Fin n → ℂ) (p : Fin n × Fin n) : ℂ[X] :=
  1 - C (c * (a p.1 / a p.2)) * X^width p

def minusFactor (c : ℂ) (a : Fin n → ℂ) (p : Fin n × Fin n) : ℂ[X] :=
  X^width p - C (c * (a p.1 / a p.2))

def plusPoly (c : ℂ) (a : Fin n → ℂ) : ℂ[X] :=
  ∏ p ∈ positiveRootPairs n, plusFactor c a p

def minusPoly (c : ℂ) (a : Fin n → ℂ) : ℂ[X] :=
  ∏ p ∈ positiveRootPairs n, minusFactor c a p

private theorem width_pos {p : Fin n × Fin n} (hp : p ∈ positiveRootPairs n) : 0 < width p :=
  Nat.sub_pos_of_lt (mem_positiveRootPairs.mp hp)

private theorem ratio_ray (a : Fin n → ℂ) (t : ℂ) (ht : t ≠ 0) (p : Fin n × Fin n)
    (hp : p ∈ positiveRootPairs n) :
    rayPoint a t p.1 / rayPoint a t p.2 =
      (a p.1 / a p.2) * t ^ width p := by
  have hp' : p.1 < p.2 := mem_positiveRootPairs.mp hp
  have he := (descentExponents_strictAnti hp').le
  have hw : descentExponents p.1 - descentExponents p.2 = width p := by
    have h2 := p.2.isLt
    unfold descentExponents width
    omega
  rw [← hw]
  exact parameterCurveComplex_ratio_eq a descentExponents ht he

private theorem denom_scale (c : ℂ) (a : Fin n → ℂ) {t : ℂ} (ht : t ≠ 0) :
    denominator c (fun i => t * a i) = denominator c a := by
  unfold denominator
  apply Finset.prod_congr rfl
  intro p hp
  simp only [rootFactor,mul_div_mul_left _ _ ht]

theorem plus_zero (c : ℂ) (a : Fin n → ℂ) : (plusPoly c a).eval 0 = 1 := by
  simp only [plusPoly,Polynomial.eval_prod]
  apply Finset.prod_eq_one
  intro p hp
  simp [plusFactor,zero_pow (width_pos hp).ne']

theorem eval_plus (c : ℂ) (a : Fin n → ℂ) {t : ℂ} (ht : t ≠ 0) :
    (plusPoly c a).eval t = denominator c (rayPoint a t) := by
  simp only [plusPoly,Polynomial.eval_prod,denominator]
  apply Finset.prod_congr rfl
  intro p hp
  simp only [plusFactor,eval_sub,eval_one,eval_mul,eval_C,eval_pow,eval_X,rootFactor,ratio_ray a t ht p hp,
    mul_assoc]

theorem eval_minus (c : ℂ) (a : Fin n → ℂ) {t : ℂ} (ht : t ≠ 0) :
    (minusPoly c a).eval t = denominator c (rayPoint a t⁻¹) * t^totalWidth n := by
  simp only [minusPoly,Polynomial.eval_prod,denominator,totalWidth,← Finset.prod_pow_eq_pow_sum,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  simp only [minusFactor,eval_sub,eval_pow,eval_X,eval_C,rootFactor,
    ratio_ray a t⁻¹ (inv_ne_zero ht) p hp,inv_pow]
  rw [sub_mul,one_mul,mul_assoc,mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ ht),mul_one]

private theorem factor_minus_degree (c : ℂ) (a : Fin n → ℂ) (p : Fin n × Fin n) : (minusFactor c a p).natDegree = width p := by
  rw [minusFactor, natDegree_X_pow_sub_C]

private theorem plusFactor_ne_zero (c : ℂ) (a : Fin n → ℂ) {p : Fin n × Fin n}
    (hp : p ∈ positiveRootPairs n) : plusFactor c a p ≠ 0 := by
  intro h
  have he := congrArg (eval (0 : ℂ)) h
  simp [plusFactor,zero_pow (width_pos hp).ne'] at he

private theorem factor_plus_degree (c : ℂ) (hc : c ≠ 0) (a : Fin n → ℂ)
    (ha : ∀ i, a i ≠ 0) (p : Fin n × Fin n) (hp : p ∈ positiveRootPairs n) :
    (plusFactor c a p).natDegree = width p := by
  have hcoef : c * (a p.1 / a p.2) ≠ 0 := mul_ne_zero hc (div_ne_zero (ha _) (ha _))
  have hd : (C (c * (a p.1 / a p.2)) * X ^ width p).natDegree = width p := by
    rw [natDegree_C_mul hcoef,natDegree_pow,natDegree_X,mul_one]
  unfold plusFactor
  rw [natDegree_sub_eq_right_of_natDegree_lt,hd]
  rw [hd,natDegree_one]
  exact width_pos hp

theorem plus_degree (c : ℂ) (hc : c ≠ 0) (a : Fin n → ℂ) (ha : ∀ i, a i ≠ 0) :
    (plusPoly c a).natDegree = totalWidth n := by
  unfold plusPoly totalWidth
  rw [natDegree_prod (positiveRootPairs n) (plusFactor c a) (fun p hp => plusFactor_ne_zero c a hp)]
  exact Finset.sum_congr rfl fun p hp => factor_plus_degree c hc a ha p hp

theorem minus_degree (c : ℂ) (a : Fin n → ℂ) : (minusPoly c a).natDegree = totalWidth n := by
  unfold minusPoly totalWidth
  rw [natDegree_prod (positiveRootPairs n) (minusFactor c a) (fun p hp h => by
    have hh := factor_minus_degree c a p
    rw [h,natDegree_zero] at hh
    exact (width_pos hp).ne' hh.symm)]
  exact Finset.sum_congr rfl fun p hp => factor_minus_degree c a p

theorem plus_separated (c : ℂ) (hc : ‖c‖ < 1) (a : Fin n → ℂ)
    (ha : ∀ i, ‖a i‖ = 1) (t : ℂ) (ht : ‖t‖ ≤ 1) : (plusPoly c a).eval t ≠ 0 := by
  simp only [plusPoly,Polynomial.eval_prod,Finset.prod_ne_zero_iff]
  intro p hp
  simp only [plusFactor,eval_sub,eval_one,eval_mul,eval_C,eval_pow,eval_X]
  apply sub_ne_zero.mpr
  intro h
  have he := congrArg norm h
  simp only [norm_one,norm_mul,norm_div,ha,div_one,mul_one,norm_pow] at he
  have hb : ‖t‖^width p ≤ 1 := pow_le_one₀ (norm_nonneg _) ht
  have hl := mul_le_mul_of_nonneg_left hb (norm_nonneg c)
  linarith

theorem minus_separated (c : ℂ) (hc : ‖c‖ < 1) (a : Fin n → ℂ)
    (ha : ∀ i, ‖a i‖ = 1) (t : ℂ) (ht : 1 ≤ ‖t‖) : (minusPoly c a).eval t ≠ 0 := by
  simp only [minusPoly,Polynomial.eval_prod,Finset.prod_ne_zero_iff]
  intro p hp
  simp only [minusFactor,eval_sub,eval_C,eval_pow,eval_X]
  apply sub_ne_zero.mpr
  intro h
  have he := congrArg norm h
  simp only [norm_mul,norm_div,ha,div_one,mul_one,norm_pow] at he
  have hb : 1 ≤ ‖t‖^width p := one_le_pow₀ ht
  linarith

/-- Cone support and the Weyl equations force the Euler product. -/
theorem laurentValue_eq_denominator (c : ℂ) (hc₀ : c ≠ 0) (hc : ‖c‖ < 1)
    (S : Finset (Exponent n)) (b : Exponent n → ℂ)
    (hS : ∀ e ∈ S, PositiveCone e) (hzero : (0 : Exponent n) ∈ S) (hb : b 0 = 1)
    (hs : ∀ (a : Fin n → ℂ) (i j : Fin n), i.val+1 = j.val →
      (∀ k, a k ≠ 0) → ‖a i/a j‖ < 1 →
      rootFactor c a (i,j) * laurentValue S b (a ∘ Equiv.swap i j) =
        rootFactor c a (j,i) * laurentValue S b a)
    (a : Fin n → ℂ) (ha : ∀ i, a i ≠ 0) :
    laurentValue S b a = denominator c a := by
  have hF := laurentValue_lines S b
  have hu (a : Fin n → ℂ) (ha : ∀ i, ‖a i‖ = 1) :
      laurentValue S b a = denominator c a := by
    let a' := a ∘ Fin.revPerm
    have ha' (i : Fin n) : ‖a' i‖ = 1 := ha _
    have han (i : Fin n) : a i ≠ 0 := fun h => by simpa [h] using ha i
    let P := rayPolynomial S b a
    let Q := rayPolynomial S b a'
    let A := plusPoly c a
    let B := minusPoly c a'
    have hE : P = A := equality_of_reciprocal_relation A B P Q (totalWidth n)
      (plus_zero c a) ((eval_zero_rayPolynomial S b hS hzero a).trans hb)
      ((eval_zero_rayPolynomial S b hS hzero a').trans hb)
      (plus_degree c hc₀ a han) (minus_degree c a')
      (plus_separated c hc a ha) (minus_separated c hc a' ha')
      infinite_unit_circle (by
        intro t ht
        change ‖t‖ = 1 at ht
        have ht₀ : t ≠ 0 := fun he => by simp [he] at ht
        let x := rayPoint a t
        have hx (i : Fin n) : ‖x i‖ = 1 := by simp [x,rayPoint,parameterCurveComplex,ha,ht]
        have hrel := quotient_invariant_of_simple c hc (laurentValue S b) hF hs Fin.revPerm x hx
        have he := (div_eq_div_iff (denominator_ne_zero c hc _ (fun i => hx _))
          (denominator_ne_zero c hc x hx)).mp hrel
        have hg : x ∘ Fin.revPerm = fun i => t^(n-1) * rayPoint a' t⁻¹ i := rayPoint_rev a ht₀
        change laurentValue S b (x ∘ Fin.revPerm) * denominator c x =
          laurentValue S b x * denominator c (x ∘ Fin.revPerm) at he
        rw [hg,laurentValue_scale S b hS _ (pow_ne_zero _ ht₀),denom_scale c _ (pow_ne_zero _ ht₀)] at he
        refine ⟨ht₀,?_⟩
        dsimp only [A,B,P,Q]
        rw [eval_plus c a ht₀,eval_rayPolynomial S b hS a' (inv_ne_zero ht₀),
          eval_minus c a' ht₀,eval_rayPolynomial S b hS a ht₀]
        change denominator c x * laurentValue S b (rayPoint a' t⁻¹) * t^totalWidth n =
          (denominator c (rayPoint a' t⁻¹) * t^totalWidth n)*laurentValue S b x
        linear_combination t^totalWidth n * he)
    have he := congrArg (eval (1 : ℂ)) hE
    have hr : rayPoint a 1 = a := by funext i; simp [rayPoint,parameterCurveComplex]
    change (rayPolynomial S b a).eval 1 = (plusPoly c a).eval 1 at he
    simpa only [eval_rayPolynomial S b hS a one_ne_zero,eval_plus c a one_ne_zero,hr] using he
  have hL : HasLaurentLines (fun x => laurentValue S b x - denominator c x) := by
    intro a' i
    simpa only [sub_eq_add_neg, neg_one_mul] using
      (hF a' i).add ((RationalOn.const (-1)).mul (denominator_lines c a' i))
  exact sub_eq_zero.mp (eq_zero_of_unit_circle hL (fun a ha => sub_eq_zero.mpr (hu a ha)) a ha)

end FactorizationPart

end CasselmanAlgebra
