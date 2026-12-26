module

public import TruthMines.Results.MultisectionRigidity.Statement
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.Ring

/-!
# The trace tests

For two clusters with lower jets represented by a and b, trace powers of
(T-a)(T-b) and divide by the known power of the parameter. Newton's identities
then give integrality of each scaled displacement. Once displacements are
constant in each cluster, a cubic with critical points a,b gives the extra
quadratic relation needed for descent at unequal multiplicities.
-/

namespace TruthMines.Results.MultisectionRigidity

open PowerSeries

variable {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]


section Roots

variable [CharZero k] {σ : Type} [Fintype σ] {R : Subalgebra k L}

omit [CharZero k] in
private lemma cancelScalar {a : k} (ha : a ≠ 0) {z : L} (hz : algebraMap k L a * z ∈ R) :
    z ∈ R := by
  have h := R.mul_mem (R.algebraMap_mem a⁻¹) hz
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul] at h

private lemma cancelNat {n : ℕ} (hn : n ≠ 0) {z : L} (hz : (n : L) * z ∈ R) : z ∈ R := by
  apply cancelScalar (a := (n : k)) (Nat.cast_ne_zero.mpr hn)
  rwa [map_natCast]

open MvPolynomial in
private lemma elementary_mem (z : σ → L) (h : ∀ l : ℕ, ∑ i, z i ^ l ∈ R) (n : ℕ) :
    (Finset.univ.val.map z).esymm n ∈ R := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · rw [← aeval_esymm_eq_multiset_esymm σ k, hn, esymm_zero, map_one]
      exact R.one_mem
    apply cancelNat hn
    have e := congrArg (aeval (R := k) z) (mul_esymm_eq_sum σ k n)
    simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum,
      aeval_esymm_eq_multiset_esymm, psum, aeval_X] at e
    rw [e]
    have hm := R.neg_mem R.one_mem
    refine R.mul_mem (R.pow_mem hm _) (R.sum_mem ?_)
    intro a ha
    exact R.mul_mem (R.mul_mem (R.pow_mem hm _) (ih a.1 (Finset.mem_filter.mp ha).2)) (h _)

open Polynomial in
lemma rootsIntegral (z : σ → L) (h : ∀ l : ℕ, ∑ i, z i ^ l ∈ R) (i : σ) :
    IsIntegral R (z i) := by
  let f := algebraMap R L
  let s := Finset.univ.val.map z
  have e : (∏ j, (Polynomial.X - Polynomial.C (z j))) =
      (s.map (fun t => Polynomial.X - Polynomial.C t)).prod := by
    rw [show s = Finset.univ.val.map z from rfl, Multiset.map_map]
    rfl
  have hl : (∏ j, (Polynomial.X - Polynomial.C (z j))) ∈ Polynomial.lifts f := by
    rw [e, Multiset.prod_X_sub_X_eq_sum_esymm]
    apply Subsemiring.sum_mem
    intro j _
    have hu : (-1 : Polynomial L) ∈ Polynomial.lifts f :=
      (Polynomial.mem_lifts _).mpr ⟨-1, by simp⟩
    have hc : Polynomial.C (s.esymm j) ∈ Polynomial.lifts f :=
      Polynomial.C_mem_lifts f ⟨s.esymm j, elementary_mem z h j⟩
    exact mul_mem (pow_mem hu _) (mul_mem hc (Polynomial.X_pow_mem_lifts f _))
  obtain ⟨q, hq, -, hmon⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl
    (Polynomial.monic_prod_X_sub_C z _)
  refine ⟨q, hmon, ?_⟩
  change Polynomial.eval₂ f (z i) q = 0
  rw [← Polynomial.eval_map, hq, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

end Roots

variable {m n r : ℕ}

private lemma mem_special {A : Subalgebra k L⟦X⟧} {x : L⟦X⟧} (h : x ∈ A) :
    constantCoeff x ∈ special A :=
  Subalgebra.mem_map.mpr ⟨x, h, rfl⟩

private lemma removePower {A : Subalgebra k L⟦X⟧} (hA : CompleteChart A)
    {x : L⟦X⟧} (h : X ^ r * x ∈ A) : x ∈ A := by
  induction r with
  | zero => simpa using h
  | succ r ih =>
    apply ih
    apply hA.2.1
    rwa [← mul_assoc, ← pow_succ']

section Test

variable {E σ : Type} [CommRing E] [Algebra k E] [Fintype σ]
  {R : Subalgebra k E} {z : σ → E}

/-- Traces against all monomials are regular. -/
private def Test (R : Subalgebra k E) (z : σ → E) (P : E → E) : Prop :=
  ∀ l : ℕ, ∑ i, z i ^ l * P (z i) ∈ R

private lemma Test.step {P : E → E} (h : Test R z P) {a : E} (ha : a ∈ R) :
    Test R z (fun y => (y - a) * P y) := by
  intro l
  have e := R.sub_mem (h (l+1)) (R.mul_mem ha (h l))
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib] at e
  convert e using 1
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma Test.total {P : E → E} (h : Test R z P) :
    ∑ i, P (z i) ∈ R := by simpa only [pow_zero, one_mul] using h 0

private lemma Test.const (h : ∀ l : ℕ, ∑ i, z i ^ l ∈ R) :
    Test R z (fun _ => 1) := by
  intro l
  simpa only [mul_one] using h l

private lemma shifted (h : ∀ l : ℕ, ∑ i, z i ^ l ∈ R) {a : E} (ha : a ∈ R) (l : ℕ) :
    ∑ i, (z i - a) ^ l ∈ R := by
  suffices Test R z (fun y => (y - a) ^ l) from this.total
  induction l with
  | zero => simpa only [pow_zero] using Test.const h
  | succ l ih => simpa only [pow_succ'] using ih.step ha

private lemma quadratic (h : ∀ l : ℕ, ∑ i, z i ^ l ∈ R)
    {a b : E} (ha : a ∈ R) (hb : b ∈ R) (l : ℕ) :
    ∑ i, ((z i - a) * (z i - b)) ^ l ∈ R := by
  suffices Test R z (fun y => ((y - a) * (y - b)) ^ l) from this.total
  induction l with
  | zero => simpa only [pow_zero] using Test.const h
  | succ l ih => simpa only [pow_succ', mul_assoc] using (ih.step hb).step ha

end Test

/-- Regularity of every unseparated power sum on one source chart. -/
@[expose] public def RegularMoments (A : Subalgebra k L⟦X⟧)
    (x : Fin m → L⟦X⟧) (y : Fin n → L⟦X⟧) : Prop :=
  ∀ l : ℕ, (∑ i, x i ^ l) + (∑ j, y j ^ l) ∈ A

variable {A : Subalgebra k L⟦X⟧} {x : Fin m → L⟦X⟧} {y : Fin n → L⟦X⟧}
  {a b : L⟦X⟧} {p : Fin m → L⟦X⟧} {q : Fin n → L⟦X⟧}

private lemma RegularMoments.combined (h : RegularMoments A x y) (l : ℕ) :
    ∑ i, (Sum.elim x y i) ^ l ∈ A := by
  rw [Fintype.sum_sum_type]
  exact h l

private lemma RegularMoments.shift (h : RegularMoments A x y) (ha : a ∈ A) (l : ℕ) :
    (∑ i, (x i - a) ^ l) + (∑ j, (y j - a) ^ l) ∈ A := by
  have e := shifted h.combined ha l
  rw [Fintype.sum_sum_type] at e
  exact e

private lemma RegularMoments.quad (h : RegularMoments A x y) (ha : a ∈ A) (hb : b ∈ A)
    (l : ℕ) :
    (∑ i, ((x i - a) * (x i - b)) ^ l) + (∑ j, ((y j - a) * (y j - b)) ^ l) ∈ A := by
  have e := quadratic h.combined ha hb l
  rw [Fintype.sum_sum_type] at e
  exact e

private lemma scaledMoments (hA : CompleteChart A) (h : RegularMoments A x y)
    (ha : a ∈ A) (hb : b ∈ A) (hp : ∀ i, x i - a = X ^ r * p i)
    (hq : ∀ j, y j - b = X ^ r * q j) (l : ℕ) :
    (∑ i, (p i * (x i - b)) ^ l) + (∑ j, (q j * (y j - a)) ^ l) ∈ A := by
  apply removePower (r := r*l) hA
  rw [pow_mul, mul_add, Finset.mul_sum, Finset.mul_sum]
  have e := h.quad ha hb l
  convert e using 1
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [hp, ← mul_pow, mul_assoc]
  · apply Finset.sum_congr rfl
    intro j _
    rw [hq, ← mul_pow, mul_comm (y j - a), mul_assoc]

/-- The total trace bounds every leading displacement after multiplication
by the difference of the centers, even before the clusters have split. -/
public lemma integralDisplacements [CharZero k] (hr : 0 < r)
    (hA : CompleteChart A) (h : RegularMoments A x y)
    (ha : a ∈ A) (hb : b ∈ A) (hp : ∀ i, x i - a = X ^ r * p i)
    (hq : ∀ j, y j - b = X ^ r * q j) :
    (∀ i, IsIntegral (special A) ((constantCoeff b - constantCoeff a) * constantCoeff (p i))) ∧
    (∀ j, IsIntegral (special A) ((constantCoeff b - constantCoeff a) * constantCoeff (q j))) := by
  let w : Fin m ⊕ Fin n → L := Sum.elim
    (fun i => constantCoeff (p i * (x i - b)))
    (fun j => constantCoeff (q j * (y j - a)))
  have hw : ∀ l : ℕ, ∑ i, w i ^ l ∈ special A := by
    intro l
    rw [Fintype.sum_sum_type]
    have e := mem_special (scaledMoments hA h ha hb hp hq l)
    simp only [map_add, map_sum, map_pow] at e
    exact e
  constructor
  · intro i
    have hi := (rootsIntegral w hw (.inl i)).neg
    have hx : constantCoeff (x i) = constantCoeff a := by
      have v := congrArg constantCoeff (hp i)
      simpa only [map_sub, map_mul, map_pow, constantCoeff_X, zero_pow hr.ne',
        zero_mul, sub_eq_zero] using v
    change IsIntegral (special A) (-constantCoeff (p i * (x i - b))) at hi
    rwa [map_mul, map_sub, hx, ← mul_neg, neg_sub, mul_comm] at hi
  · intro j
    have hj := rootsIntegral w hw (.inr j)
    have hy : constantCoeff (y j) = constantCoeff b := by
      have v := congrArg constantCoeff (hq j)
      simpa only [map_sub, map_mul, map_pow, constantCoeff_X, zero_pow hr.ne',
        zero_mul, sub_eq_zero] using v
    change IsIntegral (special A) (constantCoeff (q j * (y j - a))) at hj
    rwa [map_mul, map_sub, hy, mul_comm] at hj

/-- Remove regular constants from a total trace and read its first remaining
coefficient. The two leading coefficients have already become constant within
their clusters. -/
private lemma leadingTrace (hA : CompleteChart A) {P Q : L}
    {u : Fin m → L⟦X⟧} {v : Fin n → L⟦X⟧} (h : (∑ i, u i) + (∑ j, v j) ∈ A)
    (ha : a ∈ A) (hb : b ∈ A) (hp : ∀ i, u i - a = X ^ r * p i)
    (hq : ∀ j, v j - b = X ^ r * q j) (hP : ∀ i, constantCoeff (p i) = P)
    (hQ : ∀ j, constantCoeff (q j) = Q) :
    (m : L) * P + (n : L) * Q ∈ special A := by
  have hs : X ^ r * ((∑ i, p i) + (∑ j, q j)) ∈ A := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    simp_rw [← hp, ← hq, Finset.sum_sub_distrib]
    rw [sub_add_sub_comm]
    exact A.sub_mem h (A.add_mem (A.sum_mem fun _ _ => ha) (A.sum_mem fun _ _ => hb))
  have e := mem_special (removePower hA hs)
  simpa only [map_add, map_sum, hP, hQ, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] using e

private def cubic {E : Type} [CommRing E] (d z : E) : E :=
  2 * z ^ 3 - 3 * d * z ^ 2

private lemma cubicTrace (h : RegularMoments A x y) (ha : a ∈ A) (hb : b ∈ A) :
    (∑ i, cubic (b - a) (x i - a)) + (∑ j, cubic (b - a) (y j - a)) ∈ A := by
  have ht : (2 : L⟦X⟧) ∈ A := by simp
  have hu : (3 : L⟦X⟧) ∈ A := by simp
  have e := A.sub_mem (A.mul_mem ht (h.shift ha 3))
    (A.mul_mem (A.mul_mem hu (A.sub_mem hb ha)) (h.shift ha 2))
  simp only [cubic, Finset.sum_sub_distrib, ← Finset.mul_sum, sub_add_sub_comm]
  simpa only [mul_add, sub_add_sub_comm] using e

private lemma criticalTrace (hr : 0 < r) (hA : CompleteChart A)
    (h : RegularMoments A x y) (ha : a ∈ A) (hb : b ∈ A)
    (hp : ∀ i, x i - a = X ^ r * p i) (hq : ∀ j, y j - b = X ^ r * q j)
    {P Q : L} (hP : ∀ i, constantCoeff (p i) = P) (hQ : ∀ j, constantCoeff (q j) = Q) :
    (m : L) * (-3 * (constantCoeff b - constantCoeff a) * P ^ 2) +
    (n : L) * (3 * (constantCoeff b - constantCoeff a) * Q ^ 2) ∈ special A := by
  apply leadingTrace (r := r * 2) hA (cubicTrace h ha hb) A.zero_mem
    (A.neg_mem (A.pow_mem (A.sub_mem hb ha) 3))
    (p := fun i => 2 * X ^ r * p i ^ 3 - 3 * (b - a) * p i ^ 2)
    (q := fun j => 2 * X ^ r * q j ^ 3 + 3 * (b - a) * q j ^ 2)
  · intro i
    rw [hp, pow_mul, cubic]
    ring
  · intro j
    have hy : y j - a = b - a + X ^ r * q j := by rw [← hq]; ring
    rw [hy, pow_mul, cubic]
    ring
  · intro i
    simp [map_ofNat, zero_pow hr.ne', hP]
  · intro j
    simp [map_ofNat, zero_pow hr.ne', hQ]

private lemma mixedFirst (hr : 0 < r) (hA : CompleteChart A)
    (h : RegularMoments A x y) (ha : a ∈ A) (hb : b ∈ A)
    (hp : ∀ i, x i - a = X ^ r * p i) (hq : ∀ j, y j - b = X ^ r * q j)
    {P Q : L} (hP : ∀ i, constantCoeff (p i) = P) (hQ : ∀ j, constantCoeff (q j) = Q) :
    (m : L) * (P * (constantCoeff a - constantCoeff b)) +
    (n : L) * (Q * (constantCoeff b - constantCoeff a)) ∈ special A := by
  have hx : ∀ i, constantCoeff (x i) = constantCoeff a := by
    intro i
    have v := congrArg constantCoeff (hp i)
    simpa only [map_sub, map_mul, map_pow, constantCoeff_X, zero_pow hr.ne',
      zero_mul, sub_eq_zero] using v
  have hy : ∀ j, constantCoeff (y j) = constantCoeff b := by
    intro j
    have v := congrArg constantCoeff (hq j)
    simpa only [map_sub, map_mul, map_pow, constantCoeff_X, zero_pow hr.ne',
      zero_mul, sub_eq_zero] using v
  have e := mem_special (scaledMoments hA h ha hb hp hq 1)
  simpa only [pow_one, map_add, map_sum, map_mul, map_sub, hx, hy, hP, hQ,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using e

/-- The quadratic and cubic tests clear a simple pole. The coefficient which
must be inverted is proportional to the difference of the multiplicities. -/
private lemma clearUnequal [CharZero k] {R : Subalgebra k L} {P Q D : L}
    (hm : 0 < m) (hn : 0 < n) (hmn : m ≠ n) (hd : D ∈ R)
    (hclear : ∀ z : L, D * z ∈ R → D * z ^ 2 ∈ R → z ∈ R)
    (hs : (m : L) * P + (n : L) * Q ∈ R)
    (ht : (m : L) * (P * -D) + (n : L) * (Q * D) ∈ R)
    (hc : (m : L) * (-3 * D * P ^ 2) + (n : L) * (3 * D * Q ^ 2) ∈ R) :
    P ∈ R ∧ Q ∈ R := by
  have hp : P ∈ R := by
    apply hclear
    · apply cancelNat hm.ne'
      apply cancelNat (n := 2) (by decide)
      convert R.sub_mem (R.mul_mem hd hs) ht using 1
      push_cast
      ring
    · apply cancelScalar (a := (m : k) - n) (sub_ne_zero.mpr (fun e => hmn (Nat.cast_injective e)))
      apply cancelNat hm.ne'
      apply cancelNat (n := 3) (by decide)
      rw [map_sub, map_natCast, map_natCast]
      convert R.sub_mem (R.mul_mem (R.natCast_mem n) hc)
        (R.mul_mem (R.natCast_mem 3) (R.mul_mem hs ht)) using 1
      push_cast
      ring
  refine ⟨hp, cancelNat hn.ne' ?_⟩
  simpa only [add_sub_cancel_left] using R.sub_mem hs (R.mul_mem (R.natCast_mem m) hp)

/-- Descent of the first coefficients once all displacements within each
cluster coincide to this order. -/
public lemma regularDisplacements [CharZero k] (hm : 0 < m) (hn : 0 < n) (hmn : m ≠ n)
    (hr : 0 < r) (hA : CompleteChart A)
    (h : RegularMoments A x y) (ha : a ∈ A) (hb : b ∈ A)
    (hp : ∀ i, x i - a = X ^ r * p i) (hq : ∀ j, y j - b = X ^ r * q j)
    {P Q : L} (hP : ∀ i, constantCoeff (p i) = P) (hQ : ∀ j, constantCoeff (q j) = Q)
    (hclear : ∀ z : L, (constantCoeff b - constantCoeff a) * z ∈ special A →
      (constantCoeff b - constantCoeff a) * z ^ 2 ∈ special A → z ∈ special A) :
    P ∈ special A ∧ Q ∈ special A := by
  have h1 := h 1
  simp only [pow_one] at h1
  refine clearUnequal hm hn hmn ((special A).sub_mem (mem_special hb) (mem_special ha))
    hclear (leadingTrace hA h1 ha hb hp hq hP hQ) ?_ (criticalTrace hr hA h ha hb hp hq hP hQ)
  rw [neg_sub]
  exact mixedFirst hr hA h ha hb hp hq hP hQ

end TruthMines.Results.MultisectionRigidity
