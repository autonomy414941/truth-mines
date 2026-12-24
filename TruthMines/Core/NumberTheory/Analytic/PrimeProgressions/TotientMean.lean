module

public import TruthMines.Core.NumberTheory.Analytic.PrimeExponentialSum.VaughanIdentity
public import TruthMines.Core.NumberTheory.Sieve.DivisorHarmonicBounds
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Totient

/-!
# Reciprocal-totient means

The conductor grouping in the Bombieri–Vinogradov theorem loses only one
logarithm: the reciprocal-totient sum up to Q is O(log Q).
-/
@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

open Finset ArithmeticFunction

/-- Real specialization of sum_Ioc_convolution_mul for separated divisor
sums. The factors vanish at zero and so define native arithmetic functions. -/
theorem sum_divisor_products_eq (a b : ℕ → ℝ) (ha : a 0 = 0) (hb : b 0 = 0)
    (N : ℕ) :
    (∑ n ∈ Ioc 0 N, ∑ d ∈ n.divisors, a d * b (n/d)) =
      ∑ d ∈ Ioc 0 N, a d * ∑ m ∈ Ioc 0 (N/d), b m := by
  let A : ArithmeticFunction ℝ := ⟨a,ha⟩
  let B : ArithmeticFunction ℝ := ⟨b,hb⟩
  have h := sum_Ioc_convolution_mul A B (fun _=>1) N
  simp only [mul_one] at h
  simp_rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun d m => A d * B m),
    Complex.ofReal_sum, Complex.ofReal_mul] at h
  apply Complex.ofReal_injective
  push_cast
  exact h

private theorem totient_ratio_le_sum_divisors {n : ℕ} (hn : 0 < n) :
    (n : ℝ) / n.totient ≤ ∑ d ∈ n.divisors, (d.totient : ℝ)⁻¹ := by
  classical
  let s := n.primeFactors
  have hp (p : ℕ) (h : p ∈ s) : p.Prime := Nat.prime_of_mem_primeFactors h
  have hspos : 0 < ∏ p ∈ s, (p - 1 : ℝ) := by
    exact prod_pos fun p h => by exact sub_pos.mpr (by exact_mod_cast (hp p h).one_lt)
  have hφ : (0 : ℝ) < n.totient := by exact_mod_cast Nat.totient_pos.mpr hn
  have hEuler : (n : ℝ) / n.totient = ∏ p ∈ s, (((p:ℝ)-1)⁻¹+1) := by
    have he : (n.totient : ℝ) * ∏ p ∈ s, (p : ℝ) = n * ∏ p ∈ s, ((p:ℝ)-1) := by
      have e := congrArg (fun u : ℕ => (u:ℝ)) (Nat.totient_mul_prod_primeFactors n)
      push_cast at e
      have heq : (∏ p ∈ s, (((p-1:ℕ):ℝ))) = ∏ p ∈ s, ((p:ℝ)-1) :=
        prod_congr rfl fun p h => by rw [Nat.cast_sub (hp p h).one_lt.le]; norm_num
      change (n.totient : ℝ) * ∏ p ∈ s, (p:ℝ) = n * ∏ p ∈ s, ((p:ℝ)-1)
      rw [← heq]
      exact e
    calc
      _ = (∏ p ∈ s, (p:ℝ)) / (∏ p ∈ s, ((p:ℝ)-1)) := by
        apply (div_eq_div_iff hφ.ne' hspos.ne').mpr
        simpa only [mul_comm] using he.symm
      _ = ∏ p ∈ s, ((p:ℝ)/((p:ℝ)-1)) := by rw [prod_div_distrib]
      _ = _ := by
        refine prod_congr rfl fun p h => ?_
        have hp1 : (1:ℝ)<p := by exact_mod_cast (hp p h).one_lt
        field_simp
        ring
  rw [hEuler]
  have hexpand :
      (∏ p ∈ s, (((p:ℝ)-1)⁻¹+1)) =
      ∑ t ∈ s.powerset, ∏ p ∈ t, ((p:ℝ)-1)⁻¹ := by
    rw [Finset.prod_add (fun p : ℕ => ((p:ℝ)-1)⁻¹) (fun _=>1)]
    simp
  rw [hexpand]
  let D (t : Finset ℕ) := ∏ p ∈ t, p
  have ht (t : Finset ℕ) (ht : t ∈ s.powerset) : ∀ p ∈ t, p.Prime :=
    fun p h => hp p ((mem_powerset.mp ht) h)
  have hD (t : Finset ℕ) (ht' : t ∈ s.powerset) : (D t).primeFactors = t :=
    Nat.primeFactors_prod (ht t ht')
  have hDpos (t : Finset ℕ) (ht' : t ∈ s.powerset) : 0 < D t :=
    prod_pos fun p h => (ht t ht' p h).pos
  have hφt (t : Finset ℕ) (ht' : t ∈ s.powerset) :
      ((D t).totient : ℝ) = ∏ p ∈ t, ((p:ℝ)-1) := by
    rw [Nat.totient_eq_div_primeFactors_mul,hD t ht']
    change (((D t / D t) * ∏ p ∈ t, (p-1) : ℕ) : ℝ) = _
    rw [Nat.div_self (hDpos t ht'), one_mul, Nat.cast_prod]
    exact prod_congr rfl fun p h => by rw [Nat.cast_sub (ht t ht' p h).one_lt.le]; norm_num
  have hsubset : s.powerset.image D ⊆ n.divisors := by
    intro d hd
    obtain ⟨t,ht',rfl⟩ := mem_image.mp hd
    refine Nat.mem_divisors.mpr ⟨?_,hn.ne'⟩
    exact (prod_dvd_prod_of_subset _ _ _ (mem_powerset.mp ht')).trans (Nat.prod_primeFactors_dvd n)
  calc
    _ = ∑ t ∈ s.powerset, ((D t).totient : ℝ)⁻¹ := by
      refine sum_congr rfl fun t ht' => ?_
      rw [hφt t ht',prod_inv_distrib]
    _ = ∑ d ∈ s.powerset.image D, (d.totient:ℝ)⁻¹ := by
      symm
      refine sum_image ?_
      intro u hu v hv h
      rw [← hD u hu, ← hD v hv, h]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsubset fun _ _ _ => by positivity

private theorem sum_inv_sq_le_two (N : ℕ) :
    ∑ n ∈ Ioc 0 N, ((n:ℝ)^2)⁻¹ ≤ 2 := by
  by_cases hN : 1 ≤ N
  · rw [← Ioc_union_Ioc_eq_Ioc (show 0≤1 by omega) hN,
      sum_union (Ioc_disjoint_Ioc_of_le le_rfl)]
    have h := sum_Ioc_inv_sq_le_sub (α:=ℝ) (k:=1) (by norm_num) hN
    have hsingle : Ioc 0 1 = ({1} : Finset ℕ) := by decide
    rw [hsingle,sum_singleton]
    norm_num at h ⊢
    linarith [show 0≤(N:ℝ)⁻¹ by positivity]
  · have : N=0 := by omega
    simp [this]

private theorem reciprocal_totient_weight_sum_le_four (N : ℕ) :
    ∑ n ∈ Ioc 0 N, ((n:ℝ)*n.totient)⁻¹ ≤ 4 := by
  let a (n:ℕ) := ((n:ℝ)^2*n.totient)⁻¹
  let b (n:ℕ) := ((n:ℝ)^2)⁻¹
  have hA (n:ℕ) (hn : 0<n) : a n ≤ b n := by
    have h : (1:ℝ)≤n.totient := by exact_mod_cast Nat.totient_pos.mpr hn
    dsimp [a,b]
    gcongr
    simpa using mul_le_mul_of_nonneg_left h (sq_nonneg (n:ℝ))
  have hterm (n:ℕ) (hn:0<n) :
      ((n:ℝ)*n.totient)⁻¹ ≤ ∑ d ∈ n.divisors, a d*b (n/d) := by
    have h := totient_ratio_le_sum_divisors hn
    have hφ : (0:ℝ)<n.totient := by exact_mod_cast Nat.totient_pos.mpr hn
    calc
      _ = ((n:ℝ)^2)⁻¹*((n:ℝ)/n.totient) := by field_simp
      _ ≤ ((n:ℝ)^2)⁻¹*(∑ d ∈ n.divisors, (d.totient:ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl fun d hd => ?_
        have hdv := (Nat.mem_divisors.mp hd).1
        have hd0 : d ≠ 0 := by intro h; subst d; simp [hn.ne'] at hdv
        have hdφ : (0:ℝ)<d.totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hd0)
        have hmul : (d:ℝ)*(n/d:ℕ) = n := by exact_mod_cast Nat.mul_div_cancel' hdv
        have hm0 : n/d ≠ 0 := by intro h; rw [h,Nat.cast_zero,mul_zero] at hmul; exact (Nat.cast_ne_zero.mpr hn.ne') hmul.symm
        dsimp [a,b]
        rw [← hmul]
        field_simp
  calc
    _ ≤ ∑ n ∈ Ioc 0 N, ∑ d ∈ n.divisors, a d*b (n/d) :=
      sum_le_sum fun n hn => hterm n (mem_Ioc.mp hn).1
    _ = ∑ d ∈ Ioc 0 N, a d * ∑ m ∈ Ioc 0 (N/d), b m :=
      sum_divisor_products_eq a b (by simp [a]) (by simp [b]) N
    _ ≤ ∑ d ∈ Ioc 0 N, b d * 2 := by
      refine sum_le_sum fun d hd => ?_
      exact mul_le_mul (hA d (mem_Ioc.mp hd).1) (sum_inv_sq_le_two _) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← sum_mul]
      linarith [sum_inv_sq_le_two N]

/-- The standard reciprocal Euler totient bound, with logarithmic rather than
quadratic logarithmic loss in the conductor averaging argument. -/
theorem sum_inv_totient_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Ioc 0 N, (n.totient : ℝ)⁻¹ ≤ 4*(1+Real.log N) := by
  let a (n:ℕ) := ((n:ℝ)*n.totient)⁻¹
  let b (n:ℕ) := (n:ℝ)⁻¹
  have hterm (n:ℕ) (hn:0<n) :
      (n.totient:ℝ)⁻¹ ≤ ∑ d ∈ n.divisors, a d*b (n/d) := by
    have h := totient_ratio_le_sum_divisors hn
    have hφ : (0:ℝ)<n.totient := by exact_mod_cast Nat.totient_pos.mpr hn
    calc
      _ = (n:ℝ)⁻¹*((n:ℝ)/n.totient) := by field_simp
      _ ≤ (n:ℝ)⁻¹*(∑ d ∈ n.divisors, (d.totient:ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl fun d hd => ?_
        have hdv := (Nat.mem_divisors.mp hd).1
        have hd0 : d ≠ 0 := by intro h; subst d; simp [hn.ne'] at hdv
        have hdφ : (0:ℝ)<d.totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hd0)
        have hmul : (d:ℝ)*(n/d:ℕ) = n := by exact_mod_cast Nat.mul_div_cancel' hdv
        have hm0 : n/d ≠ 0 := by intro h; rw [h,Nat.cast_zero,mul_zero] at hmul; exact (Nat.cast_ne_zero.mpr hn.ne') hmul.symm
        dsimp [a,b]
        rw [← hmul]
        field_simp
  have hlog : 0≤1+Real.log N := by linarith [Real.log_natCast_nonneg N]
  calc
    _ ≤ ∑ n ∈ Ioc 0 N, ∑ d ∈ n.divisors, a d*b (n/d) :=
      sum_le_sum fun n hn => hterm n (mem_Ioc.mp hn).1
    _ = ∑ d ∈ Ioc 0 N, a d * ∑ m ∈ Ioc 0 (N/d), b m :=
      sum_divisor_products_eq a b (by simp [a]) (by simp [b]) N
    _ ≤ ∑ d ∈ Ioc 0 N, a d * (1+Real.log N) := by
      refine sum_le_sum fun d hd => mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hs : Ioc 0 (N/d) ⊆ Icc 1 N := by
        intro m hm
        exact mem_Icc.mpr ⟨(mem_Ioc.mp hm).1,(mem_Ioc.mp hm).2.trans (Nat.div_le_self _ _)⟩
      exact (sum_le_sum_of_subset_of_nonneg hs fun _ _ _=>by positivity).trans
        (Sieve.sum_inv_le_log N hN)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (reciprocal_totient_weight_sum_le_four N) hlog

end TruthMines.Core.NumberTheory.Analytic
