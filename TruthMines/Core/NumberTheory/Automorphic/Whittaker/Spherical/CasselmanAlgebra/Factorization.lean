module

public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.CasselmanAlgebra.Cone
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.CasselmanAlgebra.RootSeparation
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.CasselmanAlgebra.WeylLines
public import Mathlib.Algebra.Polynomial.BigOperators

/-!
# The spherical Euler product from cone support and Weyl equations
-/

@[expose] public section

open Polynomial Set
open scoped BigOperators Polynomial

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.CasselmanAlgebra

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
  have hp' : p.1.val < p.2.val := mem_positiveRootPairs.mp hp
  have h2 := p.2.isLt
  have hr : ray p.1 = width p + ray p.2 := by
    unfold ray width
    omega
  simp only [rayPoint]
  rw [hr,pow_add,← mul_assoc,mul_div_mul_right _ _ (pow_ne_zero _ ht)]
  simp only [div_eq_mul_inv]
  ring

private theorem denom_scale (c : ℂ) (a : Fin n → ℂ) {t : ℂ} (ht : t ≠ 0) :
    denominator c (fun i => t * a i) = denominator c a := by
  unfold denominator
  apply Finset.prod_congr rfl
  intro p hp
  simp only [rootFactor,mul_div_mul_left _ _ ht]

private theorem eval_product {T : Type*} (s : Finset T) (f : T → ℂ[X]) (t : ℂ) :
    (∏ p ∈ s, f p).eval t = ∏ p ∈ s, (f p).eval t :=
  map_prod (evalRingHom t) f s

private theorem pow_sum_finset {T : Type*} (s : Finset T) (f : T → ℕ) (t : ℂ) :
    t^(∑ p ∈ s,f p) = ∏ p ∈ s, t ^ f p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hp ih => rw [Finset.sum_insert hp,Finset.prod_insert hp,pow_add,ih]

theorem plus_zero (c : ℂ) (a : Fin n → ℂ) : (plusPoly c a).eval 0 = 1 := by
  simp only [plusPoly,eval_product]
  apply Finset.prod_eq_one
  intro p hp
  simp [plusFactor,zero_pow (width_pos hp).ne']

theorem eval_plus (c : ℂ) (a : Fin n → ℂ) {t : ℂ} (ht : t ≠ 0) :
    (plusPoly c a).eval t = denominator c (rayPoint a t) := by
  simp only [plusPoly,eval_product,denominator]
  apply Finset.prod_congr rfl
  intro p hp
  simp only [plusFactor,eval_sub,eval_one,eval_mul,eval_C,eval_pow,eval_X,rootFactor,ratio_ray a t ht p hp,
    mul_assoc]

theorem eval_minus (c : ℂ) (a : Fin n → ℂ) {t : ℂ} (ht : t ≠ 0) :
    (minusPoly c a).eval t = denominator c (rayPoint a t⁻¹) * t^totalWidth n := by
  simp only [minusPoly,eval_product,denominator,totalWidth,pow_sum_finset,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  simp only [minusFactor,eval_sub,eval_pow,eval_X,eval_C,rootFactor,
    ratio_ray a t⁻¹ (inv_ne_zero ht) p hp,inv_pow]
  rw [sub_mul,one_mul,mul_assoc,mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ ht),mul_one]

private theorem factor_minus_degree (c : ℂ) (a : Fin n → ℂ) (p : Fin n × Fin n)
    (hp : p ∈ positiveRootPairs n) : (minusFactor c a p).natDegree = width p := by
  unfold minusFactor
  rw [natDegree_sub_eq_left_of_natDegree_lt,natDegree_pow,natDegree_X,mul_one]
  rw [natDegree_C,natDegree_pow,natDegree_X,mul_one]
  exact width_pos hp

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
    have hh := factor_minus_degree c a p hp
    rw [h,natDegree_zero] at hh
    exact (width_pos hp).ne' hh.symm)]
  exact Finset.sum_congr rfl fun p hp => factor_minus_degree c a p hp

theorem plus_separated (c : ℂ) (hc : ‖c‖ < 1) (a : Fin n → ℂ)
    (ha : ∀ i, ‖a i‖ = 1) (t : ℂ) (ht : ‖t‖ ≤ 1) : (plusPoly c a).eval t ≠ 0 := by
  simp only [plusPoly,eval_product,Finset.prod_ne_zero_iff]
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
  simp only [minusPoly,eval_product,Finset.prod_ne_zero_iff]
  intro p hp
  simp only [minusFactor,eval_sub,eval_C,eval_pow,eval_X]
  apply sub_ne_zero.mpr
  intro h
  have he := congrArg norm h
  simp only [norm_mul,norm_div,ha,div_one,mul_one,norm_pow] at he
  have hb : 1 ≤ ‖t‖^width p := one_le_pow₀ ht
  linarith

/-- The adjacent Weyl equations, a positive-root-cone Laurent support and
the unit constant coefficient together determine the full spherical
Whittaker normalizing product. -/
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
        have hx (i : Fin n) : ‖x i‖ = 1 := by simp [x,rayPoint,ha,ht]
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
    have hr : rayPoint a 1 = a := by funext i; simp [rayPoint]
    change (rayPolynomial S b a).eval 1 = (plusPoly c a).eval 1 at he
    simpa only [eval_rayPolynomial S b hS a one_ne_zero,eval_plus c a one_ne_zero,hr] using he
  exact sub_eq_zero.mp (eq_zero_of_unit_circle (lines_sub hF (denominator_lines c))
    (fun a ha => sub_eq_zero.mpr (hu a ha)) a ha)

end CasselmanAlgebra
