module

public import TruthMines.Core.NumberTheory.Sieve.BetaSieve.Combinatorial
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Native Rosser–Iwaniec beta weights

The tested prefix has the wrong parity for continuation when its product
times the beta-th power of its least prime exceeds the level D. The Möbius
coefficient is retained exactly when no tested prefix fails.

Reference: T. Tao, 254A Notes 4, Proposition 14 and equation (20).
-/
@[expose] public section

namespace TruthMines.Core.NumberTheory.Sieve.BetaSieve

open Finset ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius

/-- The Euler sieve product for the actual finite prime set below the cutoff. -/
noncomputable def sieveProduct (P : Finset ℕ) (g : ℕ → ℝ) (z : ℝ) : ℝ :=
  ∏ p ∈ P.filter (fun p : ℕ => (p:ℝ) < z), (1-g p)

/-- Failure of a nonempty tested beta-sieve prefix: the product of all prefix
primes times its least prime to the beta power exceeds D. Parity 1 gives the
upper weight, parity 0 gives the lower weight. -/
def betaBad (D : ℝ) (β parity : ℕ) (S : Finset ℕ) : Prop :=
  S.Nonempty ∧ S.card%2=parity ∧ D < (∏ p ∈ S, (p:ℝ))*(leastPrime S:ℝ)^β

/-- The actual native arithmetic Möbius weight of the Rosser–Iwaniec sieve. -/
noncomputable def betaWeight (P : Finset ℕ) (D : ℝ) (β parity d : ℕ) : ℝ :=
  if d ∣ ∏ p ∈ P, p ∧ survives (betaBad D β parity) ∅ d.primeFactors then (μ d:ℝ) else 0

/-- Non-signed first-failure sum for the actual Euler factors. -/
noncomputable def betaError (P : Finset ℕ) (D : ℝ) (β parity : ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ S ∈ P.powerset with critical (betaBad D β parity) ∅ S,
    (∏ p ∈ S, g p)*sieveProduct P g (leastPrime S)

theorem sieveProduct_nonneg (P:Finset ℕ) (g:ℕ→ℝ) (z:ℝ)
    (hg : ∀ p ∈ P, g p ≤ 1) : 0 ≤ sieveProduct P g z :=
  prod_nonneg fun p hp=>sub_nonneg.mpr (hg p (mem_filter.mp hp).1)

theorem betaError_nonneg (P:Finset ℕ) (D:ℝ) (β parity:ℕ) (g:ℕ→ℝ)
    (hg : ∀ p∈P, 0 ≤ g p ∧ g p ≤ 1) : 0 ≤ betaError P D β parity g := by
  refine sum_nonneg fun S hS=>mul_nonneg ?_ (sieveProduct_nonneg P g _ (fun p hp=>(hg p hp).2))
  refine prod_nonneg fun p hp=>(hg p ((mem_powerset.mp (mem_filter.mp hS).1) hp)).1

private theorem signedProduct_eq (g:ℕ→ℝ) (S:Finset ℕ) :
    signedProduct g S=(-1:ℝ)^S.card*∏ p∈S, g p := by
  unfold signedProduct
  calc
    (∏ p∈S, -g p) = ∏ p∈S, ((-1:ℝ)*g p) :=
      prod_congr rfl fun p _=>by ring
    _ = _ := by rw [prod_mul_distrib,prod_const]

private theorem failureSum_beta_eq (P:Finset ℕ) (D:ℝ) (β parity:ℕ) (g:ℕ→ℝ) :
    failureSum (betaBad D β parity) ∅ P g=(-1:ℝ)^parity*betaError P D β parity g := by
  unfold failureSum betaError
  rw [mul_sum,sum_filter]
  refine sum_congr rfl fun S _=>?_
  by_cases h : critical (betaBad D β parity) ∅ S
  · have hb : betaBad D β parity S := by simpa using h.2.1
    have hs : (-1:ℝ)^S.card=(-1:ℝ)^parity :=
      by conv_lhs => rw [neg_one_pow_eq_pow_mod_two, hb.2.1]
    simp only [h,ite_true,signedProduct_eq,hs,sieveProduct,Nat.cast_lt]
    rw [← mul_assoc]
  · simp [h]

/-- Exact surviving-prefix main term before conversion to native divisors. -/
private theorem survivingSum_beta_eq (P:Finset ℕ) (D:ℝ) (β parity:ℕ) (g:ℕ→ℝ) :
    survivingSum (betaBad D β parity) ∅ P g =
      (∏ p ∈ P, (1-g p))-(-1:ℝ)^parity*betaError P D β parity g := by
  rw [truncated_prefix_sum_eq,failureSum_beta_eq]

theorem prime_product_squarefree (S:Finset ℕ) (hS:∀ p∈S,p.Prime) :
    Squarefree (∏ p ∈ S,p) :=
  Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp q hq hne=>Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hS p hp) (hS q hq)).mpr hne))
    (fun p hp=>(hS p hp).squarefree)

/-- Conversion between actual squarefree divisors and subsets of the finite
set of primes. -/
private theorem sum_divisors_prime_product (P:Finset ℕ) (hP:∀ p∈P,p.Prime) (f:ℕ→ℝ) :
    (∑ d ∈ (∏ p∈P,p).divisors, f d) = ∑ S∈P.powerset, f (∏ p∈S,p) := by
  classical
  let v (S:Finset ℕ) := ∏ p∈S,p
  have hP0 : v P ≠ 0 := (prod_pos fun p hp=>(hP p hp).pos).ne'
  have hsub (S:Finset ℕ) (hS:S∈P.powerset) : ∀ p∈S,p.Prime :=
    fun p hp=>hP p (mem_powerset.mp hS hp)
  have heq : P.powerset.image v=(v P).divisors := by
    ext d
    constructor
    · intro hd
      obtain ⟨S,hS,rfl⟩ := mem_image.mp hd
      exact Nat.mem_divisors.mpr ⟨prod_dvd_prod_of_subset _ _ _ (mem_powerset.mp hS),hP0⟩
    · intro hd
      have hdvd := (Nat.mem_divisors.mp hd).1
      have hsq : Squarefree d := (prime_product_squarefree P hP).squarefree_of_dvd hdvd
      refine mem_image.mpr ⟨d.primeFactors,mem_powerset.mpr ?_,Nat.prod_primeFactors_of_squarefree hsq⟩
      have h := Nat.primeFactors_mono hdvd hP0
      change d.primeFactors ⊆ (∏ p∈P,p).primeFactors at h
      simpa only [Nat.primeFactors_prod hP] using h
  rw [show (∏ p∈P,p)=v P from rfl,← heq,sum_image]
  intro S hS T hT h
  have he := congrArg Nat.primeFactors h
  simpa only [v,Nat.primeFactors_prod (hsub S hS),Nat.primeFactors_prod (hsub T hT)] using he

private theorem moebius_prime_product (S:Finset ℕ) (hS:∀ p∈S,p.Prime) :
    (μ (∏ p∈S,p):ℝ)=∏ _p∈S, (-1:ℝ) := by
  have h := isMultiplicative_moebius.map_prod_of_prime S hS
  rw [h,Int.cast_prod]
  exact prod_congr rfl fun p hp=>by rw [moebius_apply_prime (hS p hp)]; norm_num

private theorem sum_betaWeight_subsets (P T:Finset ℕ) (hP:∀ p∈P,p.Prime) (hTP:T⊆P)
    (D:ℝ) (β parity:ℕ) (g:ℕ→ℝ)
    (hg:∀ S⊆T,g (∏ p∈S,p)=∏ p∈S,g p) :
    (∑ d∈(∏ p∈T,p).divisors, betaWeight P D β parity d*g d) =
      survivingSum (betaBad D β parity) ∅ T g := by
  classical
  rw [sum_divisors_prime_product T (fun p hp=>hP p (hTP hp))]
  unfold survivingSum
  refine sum_congr rfl fun S hS=>?_
  have hs := mem_powerset.mp hS
  have hp : ∀ p∈S,p.Prime := fun p hp=>hP p (hTP (hs hp))
  have hd : (∏ p∈S,p) ∣ ∏ p∈P,p := prod_dvd_prod_of_subset _ _ _ (hs.trans hTP)
  simp only [betaWeight,hd,true_and,Nat.primeFactors_prod hp]
  split_ifs
  · rw [moebius_prime_product S hp,hg S hs,← prod_mul_distrib]
    exact prod_congr rfl fun p _=>by ring
  · simp

/-- Exact first-failure form of the native Rosser–Iwaniec weighted mean. -/
theorem betaWeight_main_eq (P:Finset ℕ) (hP:∀ p∈P,p.Prime) (D:ℝ)
    (β parity:ℕ) (g:ArithmeticFunction ℝ) (hg:g.IsMultiplicative) :
    (∑ d∈(∏ p∈P,p).divisors, betaWeight P D β parity d*g d) =
      (∏ p∈P, (1-g p))-(-1:ℝ)^parity*betaError P D β parity g := by
  rw [← survivingSum_beta_eq,
    sum_betaWeight_subsets P P hP Subset.rfl D β parity g
      (fun S hS=>hg.map_prod_of_prime S fun p hp=>hP p (hS hp))]

theorem betaWeight_abs_le_one (P:Finset ℕ) (D:ℝ) (β parity d:ℕ) :
    |betaWeight P D β parity d|≤1 := by
  classical
  unfold betaWeight
  split_ifs
  · exact_mod_cast abs_moebius_le_one (n:=d)
  · simp

theorem betaWeight_zero_or_moebius (P:Finset ℕ) (D:ℝ) (β parity d:ℕ) :
    betaWeight P D β parity d=0 ∨ betaWeight P D β parity d=(μ d:ℝ) := by
  classical
  unfold betaWeight
  split_ifs <;> simp

/-- Exact upper/lower native divisor inequalities, for every divisor of the
actual prime product. No positivity or size hypothesis on the level is
needed until support and main-term estimates. -/
theorem betaWeight_divisor_sandwich (P:Finset ℕ) (hP:∀ p∈P,p.Prime) (D:ℝ) (β n:ℕ)
    (hn:n∣∏ p∈P,p) :
    (∑ d∈n.divisors,betaWeight P D β 0 d) ≤ (if n=1 then 1 else 0 : ℝ) ∧
      (if n=1 then 1 else 0 : ℝ) ≤ ∑ d∈n.divisors,betaWeight P D β 1 d := by
  classical
  let T := n.primeFactors
  have hsq : Squarefree n := (prime_product_squarefree P hP).squarefree_of_dvd hn
  have hprod : ∏ p∈T,p=n := Nat.prod_primeFactors_of_squarefree hsq
  have hP0 : (∏ p∈P,p)≠0 := (prod_pos fun p hp=>(hP p hp).pos).ne'
  have hTP : T⊆P := by
    have h := Nat.primeFactors_mono hn hP0
    rw [Nat.primeFactors_prod hP] at h
    exact h
  have heq (parity:ℕ) :
      (∑ d∈n.divisors,betaWeight P D β parity d)=
        (∏ p∈T,(1-(1:ℝ)))-(-1:ℝ)^parity*betaError T D β parity (fun _=>1) := by
    rw [← survivingSum_beta_eq,← sum_betaWeight_subsets P T hP hTP D β parity (fun _=> (1:ℝ))
      (by simp),hprod]
    simp
  have hnT : T=∅ ↔ n=1 := by
    constructor
    · intro h
      rw [h,prod_empty] at hprod
      exact hprod.symm
    · intro h
      simp [T,h]
  have hv : (∏ p∈T,(1-(1:ℝ)))=(if n=1 then 1 else 0 : ℝ) := by
    by_cases h:n=1
    · simp [h,hnT.mpr h]
    · have hn' : T.Nonempty := nonempty_iff_ne_empty.mpr (fun hT=>h (hnT.mp hT))
      obtain ⟨p,hp⟩ := hn'
      rw [ite_eq_right h]
      exact prod_eq_zero hp (by norm_num)
  rw [heq 0,heq 1,hv]
  have h0 := betaError_nonneg T D β 0 (fun _=>1) (by simp)
  have h1 := betaError_nonneg T D β 1 (fun _=>1) (by simp)
  norm_num
  exact ⟨h0,h1⟩

end TruthMines.Core.NumberTheory.Sieve.BetaSieve
