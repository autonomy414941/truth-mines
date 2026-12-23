module

public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth.Parameters
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Reverse
public import TruthMines.Core.NumberTheory.Automorphic.PrincipalSeries
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Tactic.LinearCombination
import TruthMines.Core.NumberTheory.Automorphic.Intertwining.SimpleRoots
import TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth.RootLevels
public import Mathlib.Algebra.Polynomial.BigOperators

/-! The dominance cone, Laurent lines, and spherical factorization. -/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.CasselmanAlgebra

section

open Set
open TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth (RationalOn)
open scoped BigOperators


variable {ι : Type*} [DecidableEq ι]

/-- The common pointwise rationality API on every punctured coordinate line. -/
abbrev HasLaurentLines (f : (ι → ℂ) → ℂ) : Prop :=
  ∀ a i, RationalOn {t : ℂ | t ≠ 0} (fun t => f (Function.update a i t))

theorem lines_coord (i : ι) (e : ℤ) : HasLaurentLines (fun a : ι → ℂ => (a i)^e) := by
  intro a j
  by_cases h : i = j
  · subst j
    exact ((RationalOn.id (D := {t : ℂ | t ≠ 0})).zpow (fun _ ht => ht) e).congr
      (fun t _ => by simp)
  · exact (RationalOn.const ((a i)^e)).congr (fun t _ => by simp [Function.update_of_ne h])

theorem lines_perm {f : (ι → ℂ) → ℂ} (hf : HasLaurentLines f) (w : Equiv.Perm ι) :
    HasLaurentLines (fun a => f (a ∘ w)) := by
  intro a i
  refine (hf (a ∘ w) (w.symm i)).congr fun t _ => ?_
  congr 1
  funext k
  change Function.update (a ∘ w) (w.symm i) t k = Function.update a i t (w k)
  by_cases h : k = w.symm i
  · subst k
    simp
  · rw [Function.update_of_ne h, Function.update_of_ne (fun e => h (w.eq_symm_apply.mpr e))]
    rfl

theorem infinite_unit_circle : {t : ℂ | ‖t‖ = 1}.Infinite := by
  let I : Set ℝ := Icc 0 1
  let e (x : ℝ) : ℂ := ↑(Circle.exp x)
  have he : InjOn e I := fun x hx y hy h => by
    apply Circle.exp_injOn_Icc (a := 0) (b := 1) (by linarith [Real.one_le_pi_div_two]) hx hy
    exact Subtype.ext h
  have hinf : I.Infinite := Set.Icc_infinite (by norm_num : (0 : ℝ) < 1)
  exact (hinf.image he).mono (by rintro _ ⟨t,_,rfl⟩; exact (Circle.exp t).norm_coe)

theorem eq_zero_of_unit_circle [Fintype ι] {f : (ι → ℂ) → ℂ} (hf : HasLaurentLines f)
    (h : ∀ a : ι → ℂ, (∀ i, ‖a i‖ = 1) → f a = 0) (a : ι → ℂ)
    (ha : ∀ i, a i ≠ 0) : f a = 0 := by
  classical
  have aux (S : Finset ι) : ∀ a : ι → ℂ, (∀ i, a i ≠ 0) →
      (∀ i ∉ S, ‖a i‖ = 1) → f a = 0 := by
    induction S using Finset.induction_on with
    | empty => exact fun a _ hS => h a (fun i => hS i (Finset.notMem_empty i))
    | @insert i S hi ih =>
      intro a ha hS
      have ht := (hf a i).unique_from (RationalOn.const 0) infinite_unit_circle
        (by
          intro t ht he
          change ‖t‖ = 1 at ht
          simp [he] at ht) (by
        intro t ht
        change ‖t‖ = 1 at ht
        have hne : t ≠ 0 := fun he => by simp [he] at ht
        refine ih (Function.update a i t) ?_ ?_
        · intro j
          by_cases hji : j=i
          · subst j; simpa using hne
          · simpa only [Function.update_of_ne hji] using ha j
        · intro j hj
          by_cases he : j=i
          · subst j; simpa using ht
          · rw [Function.update_of_ne he]
            exact hS j (by simp [he,hj])) (a i) (ha i)
      simpa only [Function.update_eq_self] using ht
  exact aux Finset.univ a ha (by simp)

end

section

open Polynomial
open TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth (descentExponents RationalOn parameterCurveComplex)
open scoped BigOperators Polynomial


variable {n : ℕ}

abbrev Exponent (n : ℕ) := Fin n → ℤ

def prefixSet (j : Fin n) : Finset (Fin n) := Finset.univ.filter (· < j)

/-- The positive-root cone for the upper Borel: sum zero, and nonnegative
prefix sums. -/
def PositiveCone (e : Exponent n) : Prop :=
  (∑ i, e i) = 0 ∧ ∀ j : Fin n, 0 ≤ ∑ i ∈ prefixSet j, e i

def height (e : Exponent n) : ℤ := ∑ i, (descentExponents i : ℤ) * e i

private theorem ray_card (i : Fin n) :
    (Finset.univ.filter (fun j : Fin n => i<j)).card = descentExponents i := by
  have he : Finset.univ.filter (fun j : Fin n => i<j) = Finset.Ioi i := by
    ext j
    simp
  rw [he,Fin.card_Ioi]
  rfl

private theorem height_prefix (e : Exponent n) :
    height e = ∑ j : Fin n, ∑ i ∈ prefixSet j, e i := by
  unfold height
  calc
    _ = ∑ i : Fin n, ∑ j : Fin n, if i<j then e i else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_filter,Finset.sum_const,ray_card,nsmul_eq_mul]
    _ = _ := by rw [Finset.sum_comm]; simp only [prefixSet,Finset.sum_filter]

theorem height_nonneg {e : Exponent n} (he : PositiveCone e) : 0 ≤ height e := by
  rw [height_prefix]
  exact Finset.sum_nonneg fun j _ => he.2 j

theorem height_eq_zero {e : Exponent n} (he : PositiveCone e) :
    height e = 0 ↔ e = 0 := by
  constructor
  · intro h
    rw [height_prefix] at h
    have hz (j : Fin n) : ∑ i ∈ prefixSet j, e i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => he.2 j)).mp h j (Finset.mem_univ _)
    ext i
    have hi : i ∉ prefixSet i := by simp [prefixSet]
    have hi₀ := hz i
    by_cases hn : i.val+1<n
    · let j : Fin n := ⟨i.val+1,hn⟩
      have h₁ : prefixSet j = insert i (prefixSet i) := by
        ext k
        simp only [prefixSet,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,
          Fin.lt_def,Fin.ext_iff]
        change k.val < i.val + 1 ↔ k.val = i.val ∨ k.val < i.val
        omega
      have hh := hz j
      rw [h₁,Finset.sum_insert hi,hi₀,add_zero] at hh
      exact hh
    · have h₁ : (Finset.univ : Finset (Fin n)) = insert i (prefixSet i) := by
        ext k
        simp only [prefixSet,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,
          Fin.lt_def,Fin.ext_iff,true_iff]
        have hk := k.isLt
        omega
      have hh := he.1
      rw [h₁,Finset.sum_insert hi,hi₀,add_zero] at hh
      exact hh
  · rintro rfl
    simp [height]

theorem ray_rev_add (i : Fin n) : descentExponents i + descentExponents i.rev = n-1 := by
  have hi := i.isLt
  simp only [descentExponents,Fin.val_rev]
  omega

private theorem zpow_sum_finset {T : Type*} (S : Finset T) (e : T → ℤ)
    {t : ℂ} (ht : t ≠ 0) : t^(∑ i ∈ S, e i) = ∏ i ∈ S, t^e i := by
  let u := Units.mk0 t ht
  have he : (zpowersHom ℂˣ u) (Multiplicative.ofAdd (∑ i ∈ S, e i)) =
      ∏ i ∈ S, (zpowersHom ℂˣ u) (Multiplicative.ofAdd (e i)) := by
    rw [ofAdd_sum,map_prod]
  simpa only [map_prod,zpowersHom_apply,toAdd_ofAdd,Units.coeHom_apply,Units.val_zpow_eq_zpow_val,
    u,Units.val_mk0] using congrArg (Units.coeHom ℂ) he

def monomialValue (e : Exponent n) (a : Fin n → ℂ) : ℂ := ∏ i, a i ^ e i

def laurentValue (S : Finset (Exponent n)) (c : Exponent n → ℂ) (a : Fin n → ℂ) : ℂ :=
  ∑ e ∈ S, c e * monomialValue e a

theorem laurentValue_lines (S : Finset (Exponent n)) (c : Exponent n → ℂ) :
    HasLaurentLines (laurentValue S c) :=
  fun a j => RationalOn.finset_sum _ _ fun e _ =>
    (RationalOn.const (c e)).mul
      (RationalOn.finset_prod _ _ fun i _ => lines_coord i (e i) a j)

theorem laurentValue_scale (S : Finset (Exponent n)) (c : Exponent n → ℂ)
    (hS : ∀ e ∈ S, PositiveCone e) (a : Fin n → ℂ) {z : ℂ} (hz : z ≠ 0) :
    laurentValue S c (fun i => z*a i) = laurentValue S c a := by
  unfold laurentValue
  apply Finset.sum_congr rfl
  intro e he
  simp only [monomialValue,mul_zpow,Finset.prod_mul_distrib]
  rw [← zpow_sum_finset _ _ hz,(hS e he).1,zpow_zero,one_mul]

abbrev rayPoint (a : Fin n → ℂ) (t : ℂ) : Fin n → ℂ :=
  parameterCurveComplex a descentExponents t

theorem rayPoint_rev (a : Fin n → ℂ) {t : ℂ} (ht : t ≠ 0) :
    rayPoint a t ∘ Fin.revPerm = fun i => t^(n-1) * rayPoint (a ∘ Fin.revPerm) t⁻¹ i := by
  funext i
  have he := ray_rev_add i
  simp only [Function.comp_apply,Fin.revPerm_apply,rayPoint,parameterCurveComplex]
  rw [← he,pow_add,inv_pow]
  calc
    _ = a i.rev * (t^descentExponents i.rev) * (t^descentExponents i * (t^descentExponents i)⁻¹) := by
      rw [mul_inv_cancel₀ (pow_ne_zero _ ht),mul_one]
    _ = _ := by ring

def rayPolynomial (S : Finset (Exponent n)) (c : Exponent n → ℂ) (a : Fin n → ℂ) : ℂ[X] :=
  ∑ e ∈ S, C (c e * monomialValue e a) * X^(height e).toNat

theorem eval_rayPolynomial (S : Finset (Exponent n)) (c : Exponent n → ℂ)
    (hS : ∀ e ∈ S, PositiveCone e) (a : Fin n → ℂ) {t : ℂ} (ht : t ≠ 0) :
    (rayPolynomial S c a).eval t = laurentValue S c (rayPoint a t) := by
  simp only [rayPolynomial,laurentValue,eval_finsetSum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [eval_mul,eval_C,eval_pow,eval_X,monomialValue,rayPoint,parameterCurveComplex,mul_zpow,
    Finset.prod_mul_distrib,mul_assoc]
  congr 2
  simp only [← zpow_natCast,← zpow_mul,← zpow_sum_finset _ _ ht,height]
  change t ^ ((height e).toNat : ℤ) = t ^ height e
  rw [Int.toNat_of_nonneg (height_nonneg (hS e he))]

theorem eval_zero_rayPolynomial (S : Finset (Exponent n)) (c : Exponent n → ℂ)
    (hS : ∀ e ∈ S, PositiveCone e) (h0 : (0 : Exponent n) ∈ S) (a : Fin n → ℂ) :
    (rayPolynomial S c a).eval 0 = c 0 := by
  simp only [rayPolynomial,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  rw [Finset.sum_eq_single_of_mem 0 h0]
  · simp [monomialValue,height]
  · intro e he hne
    have hp : 0 < (height e).toNat := by
      have hh := height_nonneg (hS e he)
      have hz := mt (height_eq_zero (hS e he)).mp hne
      omega
    rw [zero_pow hp.ne',mul_zero]

end

section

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

end

end CasselmanAlgebra
