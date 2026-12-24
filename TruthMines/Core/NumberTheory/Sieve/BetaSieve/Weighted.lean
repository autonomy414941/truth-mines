module

public import TruthMines.Core.NumberTheory.Sieve.BetaSieve.Fundamental
public import Mathlib.NumberTheory.SelbergSieve

/-!
# Fundamental lemma for weighted sieves

The pointwise Rosser–Iwaniec bounds give a two-sided estimate for arbitrary
nonnegative finite weights and prime-divisibility data. The remainder is
the actual sum over squarefree divisors at level D. In particular this
applies directly to the existing Mathlib BoundingSieve.
Reference: T. Tao, 254A Notes 4, Corollary 19, equations (23)–(25).
-/
@[expose] public section

namespace TruthMines.Core.NumberTheory.Sieve.BetaSieve

open Finset ArithmeticFunction
open scoped Classical

private theorem weighted_divisorSum_eq {α:Type*} (A:Finset α) (v:α→ℝ) (m:α→ℕ)
    (N:ℕ) (hN:N≠0) (hm:∀ a∈A,m a∣N) (lam:ℕ→ℝ) :
    (∑ a∈A,v a*(∑ d∈(m a).divisors,lam d)) =
      ∑ d∈N.divisors,lam d*(∑ a∈A,if d∣m a then v a else 0) := by
  classical
  calc
    _ = ∑ a∈A,∑ d∈N.divisors,if d∣m a then v a*lam d else 0 := by
      refine sum_congr rfl fun a ha=>?_
      rw [← Nat.divisors_filter_dvd_of_dvd hN (hm a ha),mul_sum,sum_filter]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun d _=>?_
      rw [mul_sum]
      refine sum_congr rfl fun a _=>?_
      split_ifs <;> ring

private theorem weighted_sandwich {α:Type*} (A:Finset α) (v:α→ℝ) (m:α→ℕ)
    (N:ℕ) (hN:N≠0) (hm:∀ a∈A,m a∣N) (hv:∀ a∈A,0≤v a)
    (lo hi:ℕ→ℝ)
    (hlam:∀ n,n∣N→(∑ d∈n.divisors,lo d)≤(if n=1 then 1 else 0:ℝ) ∧
      (if n=1 then 1 else 0:ℝ)≤∑ d∈n.divisors,hi d) :
    (∑ d∈N.divisors,lo d*(∑ a∈A,if d∣m a then v a else 0))≤
      (∑ a∈A,if m a=1 then v a else 0) ∧
    (∑ a∈A,if m a=1 then v a else 0)≤
      ∑ d∈N.divisors,hi d*(∑ a∈A,if d∣m a then v a else 0) := by
  rw [← weighted_divisorSum_eq A v m N hN hm lo,
    ← weighted_divisorSum_eq A v m N hN hm hi]
  have he : (∑ a∈A,if m a=1 then v a else 0) =
      ∑ a∈A,v a*(if m a=1 then 1 else 0:ℝ) := by
    refine sum_congr rfl fun a _=>?_
    split_ifs <;> ring
  rw [he]
  exact ⟨sum_le_sum fun a ha=>mul_le_mul_of_nonneg_left (hlam (m a) (hm a ha)).1 (hv a ha),
    sum_le_sum fun a ha=>mul_le_mul_of_nonneg_left (hlam (m a) (hm a ha)).2 (hv a ha)⟩

private theorem weight_abs_le_one (P:Finset ℕ) (z s:ℝ) (β d:ℕ) :
    |lowerWeight P z s β d|≤1 ∧ |upperWeight P z s β d|≤1 := by
  classical
  by_cases hs:(β:ℝ)≤s
  · simp only [lowerWeight,upperWeight,hs,ite_true]
    exact ⟨betaWeight_abs_le_one P _ β 0 d,betaWeight_abs_le_one P _ β 1 d⟩
  · simp only [lowerWeight,upperWeight,hs,ite_false,abs_zero,zero_le_one,true_and]
    exact betaWeight_abs_le_one _ _ β 1 d

private theorem remainder_bound {N:ℕ} {D:ℝ} (lam R:ℕ→ℝ)
    (habs:∀ d,|lam d|≤1) (hsupp:∀ d:ℕ,(D<(d:ℝ))→lam d=0) :
    |∑ d∈N.divisors,lam d*R d|≤∑ d∈N.divisors.filter (fun d:ℕ=>(d:ℝ)≤D),|R d| := by
  classical
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_filter]
  refine sum_le_sum fun d _=>?_
  by_cases hd:(d:ℝ)≤D
  · rw [ite_eq_left hd,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (habs d)
  · rw [ite_eq_right hd,hsupp d (lt_of_not_ge hd),zero_mul,abs_zero]

private theorem approximated_divisor_mean {N:ℕ} {D X V E:ℝ} (lam R M g:ℕ→ℝ)
    (hX:0≤X) (happrox:∀ d∈N.divisors,M d=X*g d+R d)
    (habs:∀ d,|lam d|≤1) (hsupp:∀ d:ℕ,D<(d:ℝ)→lam d=0)
    (hmean:|(∑ d∈N.divisors,lam d*g d)-V|≤E) :
    |(∑ d∈N.divisors,lam d*M d)-X*V|≤
      X*E+∑ d∈N.divisors.filter (fun d:ℕ=>(d:ℝ)≤D),|R d| := by
  have he :
      (∑ d∈N.divisors,lam d*M d)-X*V =
        X*((∑ d∈N.divisors,lam d*g d)-V)+∑ d∈N.divisors,lam d*R d := by
    have heq : (∑ d∈N.divisors,lam d*M d)=
        X*(∑ d∈N.divisors,lam d*g d)+∑ d∈N.divisors,lam d*R d := by
      rw [mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun d hd=>by rw [happrox d hd]; ring
    rw [heq]
    ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ?_ (remainder_bound lam R habs hsupp))
  rw [abs_mul,abs_of_nonneg hX]
  exact mul_le_mul_of_nonneg_left hmean hX

/-- The fundamental lemma for any finite weighted collection. The integer
m(a) records the selected subset of sieving primes (and is arbitrary
among the divisors of their product). The density is a native
multiplicative arithmetic function, and the approximation to the weight
of each divisibility event has its actual remainder R(d). -/
theorem weighted_fundamental_lemma {α:Type*} (A:Finset α) (v:α→ℝ) (m:α→ℕ)
    (P:Finset ℕ) (z s K κ X:ℝ) (β:ℕ)
    (hz:2≤z) (hs:1≤s) (hK:1≤K) (hκ:0≤κ) (hβ:2≤β)
    (hsmall:(Real.exp 2+1)*betaExponent κ β≤1)
    (hP:∀ p∈P,p.Prime ∧ (p:ℝ)<z) (hm:∀ a∈A,m a∣∏ p∈P,p)
    (hv:∀ a∈A,0≤v a) (hX:0≤X) (g:ArithmeticFunction ℝ) (hgm:g.IsMultiplicative)
    (hg:∀ p∈P,0≤g p ∧ g p<1) (hdim:HasSieveDimension P g z K κ)
    (R:ℕ→ℝ)
    (happrox:∀ d∈(∏ p∈P,p).divisors,
      (∑ a∈A,if d∣m a then v a else 0)=X*g d+R d) :
    |(∑ a∈A,if m a=1 then v a else 0)-X*sieveProduct P g z|≤
      fundamentalErrorConstant K κ β*Real.exp (-s)*X*sieveProduct P g z+
        ∑ d∈(∏ p∈P,p).divisors.filter (fun d:ℕ=>(d:ℝ)≤z^s),|R d| := by
  classical
  let N:=∏ p∈P,p
  let lo:=lowerWeight P z s β
  let hi:=upperWeight P z s β
  let M (d:ℕ):ℝ:=∑ a∈A,if d∣m a then v a else 0
  let V:=sieveProduct P g z
  let E:=fundamentalErrorConstant K κ β*Real.exp (-s)*V
  have hN:N≠0 := (prod_pos fun p hp=>(hP p hp).1.pos).ne'
  have hsand:=weighted_sandwich A v m N hN hm hv lo hi
    (fundamentalWeights_sandwich P (fun p hp=>(hP p hp).1) z s β)
  have hmean:=fundamentalWeights_mean P z s K κ β hz hs hK hκ hβ hsmall hP g hgm hg hdim
  have hlsupp:∀ d:ℕ,z^s<(d:ℝ)→lo d=0 := by
    intro d hd
    rcases (fundamentalWeights_support P z s β hz hs hβ hP d).2 with h|h
    · exact h
    · exact False.elim ((not_le.mpr hd) h.2.1)
  have hhsupp:∀ d:ℕ,z^s<(d:ℝ)→hi d=0 := by
    intro d hd
    rcases (fundamentalWeights_support P z s β hz hs hβ hP d).1 with h|h
    · exact h
    · exact False.elim ((not_le.mpr hd) h.2.1)
  have hl:=approximated_divisor_mean lo R M g hX happrox
    (fun d=>(weight_abs_le_one P z s β d).1) hlsupp hmean.2
  have hh:=approximated_divisor_mean hi R M g hX happrox
    (fun d=>(weight_abs_le_one P z s β d).2) hhsupp hmean.1
  let T:=X*E+∑ d∈N.divisors.filter (fun d:ℕ=>(d:ℝ)≤z^s),|R d|
  have hTl : -(T)≤(∑ d∈N.divisors,lo d*M d)-X*V := (abs_le.mp hl).1
  have hTh : (∑ d∈N.divisors,hi d*M d)-X*V≤T := (abs_le.mp hh).2
  have hgoal : |(∑ a∈A,if m a=1 then v a else 0)-X*V|≤T := by
    refine abs_le.mpr ⟨?_,?_⟩
    · linarith only [hTl,hsand.1]
    · linarith only [hTh,hsand.2]
  convert hgoal using 1
  unfold T E N V
  ring

/-- Standard fundamental lemma for Mathlib's actual BoundingSieve. The
constant depends only on K and kappa and is uniform in the sifting set,
the real parameters z and s, the local densities, and the finite
weighted sequence. No hypothetical replacement for the native sieve
structure is needed. -/
theorem rosserIwaniec_boundingSieve (κ:ℝ) (hκ:0≤κ) :
    ∃ C:ℝ→ℝ, (∀ K:ℝ,1≤K→0<C K) ∧
      ∀ (b:BoundingSieve) (z s K:ℝ),2≤z→1≤s→1≤K→0≤b.totalMass→
        (∀ p∈b.prodPrimes.primeFactors,(p:ℝ)<z) →
        HasSieveDimension b.prodPrimes.primeFactors b.nu z K κ →
        |b.siftedSum-b.totalMass*sieveProduct b.prodPrimes.primeFactors b.nu z|≤
          C K*Real.exp (-s)*b.totalMass*sieveProduct b.prodPrimes.primeFactors b.nu z+
            ∑ d∈b.prodPrimes.divisors.filter (fun d:ℕ=>(d:ℝ)≤z^s),|b.rem d| := by
  classical
  obtain ⟨β,hβ,hsmall⟩:=exists_betaExponent_small hκ
  refine ⟨fun K=>fundamentalErrorConstant K κ β,fun K hK=>fundamentalErrorConstant_pos hK hκ hβ,?_⟩
  intro b z s K hz hs hK hX hP hdim
  let P:=b.prodPrimes.primeFactors
  let m (a:ℕ):ℕ:=b.prodPrimes.gcd a
  have hprod : ∏ p∈P,p=b.prodPrimes :=
    Nat.prod_primeFactors_of_squarefree b.prodPrimes_squarefree
  have hPP : ∀ p∈P,p.Prime ∧ (p:ℝ)<z := fun p hp=>⟨Nat.prime_of_mem_primeFactors hp,hP p hp⟩
  have hm:∀ a∈b.support,m a∣∏ p∈P,p := fun a _=>hprod.symm ▸ Nat.gcd_dvd_left _ _
  have hg:∀ p∈P,0≤b.nu p ∧ b.nu p<1 := fun p hp=>⟨
    (b.nu_pos_of_prime p (hPP p hp).1 (Nat.dvd_of_mem_primeFactors hp)).le,
    b.nu_lt_one_of_prime p (hPP p hp).1 (Nat.dvd_of_mem_primeFactors hp)⟩
  have happrox:∀ d∈(∏ p∈P,p).divisors,
      (∑ a∈b.support,if d∣m a then b.weights a else 0)=
        b.totalMass*b.nu d+b.rem d := by
    intro d hd
    have hdP:d∣b.prodPrimes := by rw [hprod] at hd; exact (Nat.mem_divisors.mp hd).1
    have he:(∑ a∈b.support,if d∣m a then b.weights a else 0)=b.multSum d := by
      unfold BoundingSieve.multSum
      exact sum_congr rfl fun a _=>by simp only [m,Nat.dvd_gcd_iff,hdP,true_and]
    rw [he,b.multSum_eq_main_err,mul_comm (b.nu d)]
  have h:=weighted_fundamental_lemma b.support b.weights m P z s K κ b.totalMass β
    hz hs hK hκ hβ hsmall hPP hm (fun a _=>b.weights_nonneg a) hX b.nu b.nu_mult hg hdim b.rem happrox
  rw [hprod] at h
  have he : (∑ a∈b.support,if m a=1 then b.weights a else 0)=b.siftedSum := rfl
  rwa [he] at h

end TruthMines.Core.NumberTheory.Sieve.BetaSieve
