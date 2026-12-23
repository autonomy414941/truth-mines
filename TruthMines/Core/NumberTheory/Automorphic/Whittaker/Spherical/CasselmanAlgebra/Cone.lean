module

public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.CasselmanAlgebra.LaurentLines
public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth.Parameters
public import Mathlib.Order.Interval.Finset.Fin

/-! # Cone -/

@[expose] public section

open Polynomial
open TruthMines.Core.NumberTheory.Automorphic.Intertwining.Smooth (descentExponents RationalOn parameterCurveComplex)
open scoped BigOperators Polynomial

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.CasselmanAlgebra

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

end CasselmanAlgebra
