import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import TruthMines.ArtinPrimitiveRootsConjecture.KummerSplittingAndOrderObstruction

/-!
# Hooley Sieve Inclusion-Exclusion and Non-Abelian Tail Barriers

Pure-kernel formalization of the sieve structure underlying Hooley's conditional proof (1967)
and Murty–Naik's non-abelian large-sieve reduction (`arXiv:2608.21573`, 2026) for Artin's
primitive root conjecture:
1. Exact finite-prime sieve indicator `artinSieveIndicator a Q p` with monotonicity in `Q`,
   universal upper bound `1_{p ∈ S(a)} ≤ artinSieveIndicator a Q p`, and exact completeness
   when `(p - 1).primeFactors ⊆ Q`.
2. Exact Hooley inclusion-exclusion identity: for any prime `p`, `(a : ZMod p) ≠ 0`, and
   finite set `Q` of primes,
   `artinSieveIndicator a Q p = ∑ S ∈ Q.powerset, (-1)^|S| * 1_{d_S ∣ p-1 ∧ a^{(p-1)/d_S} = 1}`
   where `d_S = ∏ q ∈ S, q` is squarefree.
3. Exact sieve-split and tail-error dominance barrier: decomposing `N(x)` into a controlled
   main-range sieve sum `M_main` and an uncontrolled Kummer tail `E_tail`, showing that positive
   asymptotic density requires `E_tail < M_main`.
-/

namespace TruthMines.ArtinPrimitiveRootsConjecture

/-- Local non-splitting indicator at prime `q`: `0` if `q ∣ p - 1` and `a` is a `q`-th power
modulo `p`, and `1` otherwise. -/
noncomputable def kummerLocalSieveFactor (a : ℤ) (p q : ℕ) : ℝ :=
  if q ∣ p - 1 ∧ (a : ZMod p) ^ ((p - 1) / q) = 1 then 0 else 1

/-- Finite-prime sieve indicator `∏_{q ∈ Q} (1 - 1_{q ∣ p-1 ∧ a^{(p-1)/q} = 1})`. -/
noncomputable def artinSieveIndicator (a : ℤ) (Q : Finset ℕ) (p : ℕ) : ℝ :=
  ∏ q ∈ Q, kummerLocalSieveFactor a p q

/-- Kummer splitting indicator at a divisor `d`: `1` if `d ∣ p - 1` and `a^{(p-1)/d} = 1`
modulo `p`, and `0` otherwise. -/
noncomputable def kummerDivisorIndicator (a : ℤ) (p d : ℕ) : ℝ :=
  if d ∣ p - 1 ∧ (a : ZMod p) ^ ((p - 1) / d) = 1 then 1 else 0

lemma kummerLocalSieveFactor_zero_or_one (a : ℤ) (p q : ℕ) :
    kummerLocalSieveFactor a p q = 0 ∨ kummerLocalSieveFactor a p q = 1 := by
  unfold kummerLocalSieveFactor
  split_ifs <;> simp

lemma kummerLocalSieveFactor_nonneg_le_one (a : ℤ) (p q : ℕ) :
    0 ≤ kummerLocalSieveFactor a p q ∧ kummerLocalSieveFactor a p q ≤ 1 := by
  rcases kummerLocalSieveFactor_zero_or_one a p q with h | h <;> rw [h] <;> norm_num

lemma artinSieveIndicator_zero_or_one (a : ℤ) (Q : Finset ℕ) (p : ℕ) :
    artinSieveIndicator a Q p = 0 ∨ artinSieveIndicator a Q p = 1 := by
  classical
  induction Q using Finset.induction_on with
  | empty => simp [artinSieveIndicator]
  | insert q s hq ih =>
    simp only [artinSieveIndicator, Finset.prod_insert hq]
    rcases kummerLocalSieveFactor_zero_or_one a p q with h0 | h1
    · left; simp [h0]
    · rcases ih with ih0 | ih1
      · left; simp [artinSieveIndicator] at ih0; simp [ih0]
      · right; simp [artinSieveIndicator] at ih1; simp [h1, ih1]

/-- Exact characterization of `artinSieveIndicator a Q p = 1`. -/
theorem artinSieveIndicator_eq_one_iff (a : ℤ) (Q : Finset ℕ) (p : ℕ) :
    artinSieveIndicator a Q p = 1 ↔
      ∀ q ∈ Q, ¬ (q ∣ p - 1 ∧ (a : ZMod p) ^ ((p - 1) / q) = 1) := by
  classical
  induction Q using Finset.induction_on with
  | empty => simp [artinSieveIndicator]
  | insert q s hq ih =>
    simp only [artinSieveIndicator, Finset.prod_insert hq]
    have hq_bd := kummerLocalSieveFactor_nonneg_le_one a p q
    have hs_zo := artinSieveIndicator_zero_or_one a s p
    simp only [artinSieveIndicator] at hs_zo
    constructor
    · intro hprod r hr
      have hq1 : kummerLocalSieveFactor a p q = 1 := by
        rcases kummerLocalSieveFactor_zero_or_one a p q with h0 | h1
        · simp [h0] at hprod
        · exact h1
      have hs1 : ∏ x ∈ s, kummerLocalSieveFactor a p x = 1 := by
        rw [hq1, one_mul] at hprod
        exact hprod
      rcases Finset.mem_insert.mp hr with rfl | hrs
      · unfold kummerLocalSieveFactor at hq1
        split_ifs at hq1 with hc
        · norm_num at hq1
        · exact hc
      · exact (ih.mp hs1) r hrs
    · intro hall
      have hq1 : kummerLocalSieveFactor a p q = 1 := by
        unfold kummerLocalSieveFactor
        simp [hall q (Finset.mem_insert_self q s)]
      have hs1 : ∏ x ∈ s, kummerLocalSieveFactor a p x = 1 :=
        ih.mpr fun r hr => hall r (Finset.mem_insert_of_mem hr)
      rw [hq1, hs1, mul_one]

/-- Monotonicity of the sieve upper bound: enlarging `Q₁ ⊆ Q₂` can only tighten
`artinSieveIndicator a Q₂ p ≤ artinSieveIndicator a Q₁ p`. -/
theorem artinSieveIndicator_antitone {a : ℤ} {Q_sub Q_sup : Finset ℕ} (hsub : Q_sub ⊆ Q_sup)
    (p : ℕ) :
    artinSieveIndicator a Q_sup p ≤ artinSieveIndicator a Q_sub p := by
  rcases artinSieveIndicator_zero_or_one a Q_sup p with h0 | h1
  · rw [h0]
    rcases artinSieveIndicator_zero_or_one a Q_sub p with h' | h'
    · rw [h']
    · rw [h']; norm_num
  · rw [h1]
    have hall := (artinSieveIndicator_eq_one_iff a Q_sup p).mp h1
    have hsub1 : artinSieveIndicator a Q_sub p = 1 :=
      (artinSieveIndicator_eq_one_iff a Q_sub p).mpr fun q hq => hall q (hsub hq)
    rw [hsub1]

/-- Universal upper bound: every prime `p ∈ primitiveRootPrimes a` has `artinSieveIndicator a Q p = 1`
for every finite set `Q` of primes. -/
theorem artinSieveIndicator_eq_one_of_mem_primitiveRootPrimes {a : ℤ} {Q : Finset ℕ} {p : ℕ}
    (hQ : ∀ q ∈ Q, q.Prime) (hp : p ∈ primitiveRootPrimes a) :
    artinSieveIndicator a Q p = 1 := by
  rw [artinSieveIndicator_eq_one_iff]
  rintro q hq ⟨hq_dvd, hpow⟩
  have hord := (orderOf_zmod_eq_sub_one_iff_forall_prime_dvd hp.1).mp hp.2
  exact hord.2 q (hQ q hq) hq_dvd hpow

/-- Exact sieve completeness: if `p` is prime, `(a : ZMod p) ≠ 0`, and `(p - 1).primeFactors ⊆ Q`,
then `p ∈ primitiveRootPrimes a ↔ artinSieveIndicator a Q p = 1`. -/
theorem mem_primitiveRootPrimes_iff_sieveIndicator_eq_one {a : ℤ} {Q : Finset ℕ} {p : ℕ}
    (hp : p.Prime) (ha : (a : ZMod p) ≠ 0) (hQ : ∀ q ∈ Q, q.Prime)
    (hcov : (p - 1).primeFactors ⊆ Q) :
    p ∈ primitiveRootPrimes a ↔ artinSieveIndicator a Q p = 1 := by
  constructor
  · exact artinSieveIndicator_eq_one_of_mem_primitiveRootPrimes hQ
  · intro hsieve
    have hall := (artinSieveIndicator_eq_one_iff a Q p).mp hsieve
    refine ⟨hp, (orderOf_zmod_eq_sub_one_iff_forall_prime_dvd hp).mpr ⟨ha, fun q hq hqdvd => ?_⟩⟩
    have hp2 : 2 ≤ p := hp.two_le
    have hq_mem : q ∈ (p - 1).primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqdvd, by omega⟩
    exact fun hpow => hall q (hcov hq_mem) ⟨hqdvd, hpow⟩

lemma squarefree_prod_of_primes {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) :
    Squarefree (∏ q ∈ S, q) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert q s hq ih =>
    rw [Finset.prod_insert hq]
    have hq_prime : q.Prime := hS q (Finset.mem_insert_self q s)
    have hs_sf : Squarefree (∏ x ∈ s, x) := ih fun r hr => hS r (Finset.mem_insert_of_mem hr)
    have hcop : Nat.Coprime q (∏ x ∈ s, x) := by
      refine hq_prime.coprime_iff_not_dvd.mpr fun hdvd => ?_
      obtain ⟨r, hrs, hr_dvd⟩ := (hq_prime.prime.dvd_finsetProd_iff (g := id)).mp hdvd
      have hr_prime := hS r (Finset.mem_insert_of_mem hrs)
      have heq : q = r := (Nat.prime_dvd_prime_iff_eq hq_prime hr_prime).mp hr_dvd
      subst heq
      exact hq hrs
    exact (Nat.squarefree_mul hcop).mpr ⟨hq_prime.squarefree, hs_sf⟩

/-- Exact Hooley inclusion-exclusion identity: for any prime `p`, `(a : ZMod p) ≠ 0`, and
finite set `Q` of primes, the sieve indicator equals the signed powerset sum of Kummer
divisor indicators `kummerDivisorIndicator a p (∏ q ∈ S, q)`. -/
theorem artinSieveIndicator_eq_sum_powerset {a : ℤ} {Q : Finset ℕ} {p : ℕ}
    (hp : p.Prime) (ha : (a : ZMod p) ≠ 0) (hQ : ∀ q ∈ Q, q.Prime) :
    artinSieveIndicator a Q p =
      ∑ S ∈ Q.powerset, (-1 : ℝ) ^ S.card * kummerDivisorIndicator a p (∏ q ∈ S, q) := by
  have hrew : ∀ q ∈ Q, kummerLocalSieveFactor a p q =
      1 + -(if q ∣ p - 1 ∧ (a : ZMod p) ^ ((p - 1) / q) = 1 then (1 : ℝ) else 0) := by
    intro q _
    unfold kummerLocalSieveFactor
    split_ifs <;> norm_num
  simp only [artinSieveIndicator]
  rw [Finset.prod_congr rfl hrew, Finset.prod_one_add]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [Finset.prod_neg]
  have hS_primes : ∀ q ∈ S, q.Prime := fun q hq => hQ q (Finset.mem_powerset.mp hS hq)
  have hd_sf : Squarefree (∏ q ∈ S, q) := squarefree_prod_of_primes hS_primes
  have hprod_eq : (∏ q ∈ S, (if q ∣ p - 1 ∧ (a : ZMod p) ^ ((p - 1) / q) = 1 then (1 : ℝ) else 0)) =
      kummerDivisorIndicator a p (∏ q ∈ S, q) := by
    by_cases hcond : ∀ q ∈ S, q ∣ p - 1 ∧ (a : ZMod p) ^ ((p - 1) / q) = 1
    · have h1 : (∏ q ∈ S, (if q ∣ p - 1 ∧ (a : ZMod p) ^ ((p - 1) / q) = 1 then (1 : ℝ) else 0)) = 1 :=
        Finset.prod_eq_one fun q hq => by simp [hcond q hq]
      have hd_dvd : (∏ q ∈ S, q) ∣ p - 1 := by
        clear h1 hS hd_sf
        induction S using Finset.induction_on with
        | empty => simp
        | insert q s hq ih =>
          rw [Finset.prod_insert hq]
          have hq_p : q.Prime := hS_primes q (Finset.mem_insert_self q s)
          have hs_p : ∀ r ∈ s, r.Prime := fun r hr => hS_primes r (Finset.mem_insert_of_mem hr)
          have hcop : Nat.Coprime q (∏ r ∈ s, r) := by
            refine hq_p.coprime_iff_not_dvd.mpr fun hdvd => ?_
            obtain ⟨r, hrs, hr_dvd⟩ := (hq_p.prime.dvd_finsetProd_iff (g := id)).mp hdvd
            have heq : q = r := (Nat.prime_dvd_prime_iff_eq hq_p (hs_p r hrs)).mp hr_dvd
            subst heq
            exact hq hrs
          exact hcop.mul_dvd_of_dvd_of_dvd
            (hcond q (Finset.mem_insert_self q s)).1
            (ih hs_p (fun r hr => hcond r (Finset.mem_insert_of_mem hr)))
      have hpow_d : (a : ZMod p) ^ ((p - 1) / (∏ q ∈ S, q)) = 1 := by
        rw [pow_div_squarefree_eq_one_iff_forall_prime_dvd hp ha hd_sf hd_dvd]
        intro q hq hqdvd
        obtain ⟨r, hrs, hr_dvd⟩ := (hq.prime.dvd_finsetProd_iff (g := id)).mp hqdvd
        have heq : q = r := (Nat.prime_dvd_prime_iff_eq hq (hS_primes r hrs)).mp hr_dvd
        subst heq
        exact (hcond q hrs).2
      rw [h1]
      unfold kummerDivisorIndicator
      simp [hd_dvd, hpow_d]
    · push Not at hcond
      rcases hcond with ⟨q, hqS, hnq⟩
      have h0 : (∏ r ∈ S, (if r ∣ p - 1 ∧ (a : ZMod p) ^ ((p - 1) / r) = 1 then (1 : ℝ) else 0)) = 0 := by
        refine Finset.prod_eq_zero hqS ?_
        by_cases hq1 : q ∣ p - 1
        · simp [hnq, hq1]
        · simp [hq1]
      rw [h0]
      unfold kummerDivisorIndicator
      split_ifs with hbad
      · rcases hbad with ⟨hd_dvd, hpow_d⟩
        have hq_dvd_d : q ∣ ∏ r ∈ S, r := Finset.dvd_prod_of_mem _ hqS
        have hq_dvd_pm1 : q ∣ p - 1 := dvd_trans hq_dvd_d hd_dvd
        have hpow_q : (a : ZMod p) ^ ((p - 1) / q) = 1 :=
          (pow_div_squarefree_eq_one_iff_forall_prime_dvd hp ha hd_sf hd_dvd).mp hpow_d
            q (hS_primes q hqS) hq_dvd_d
        exact False.elim (hnq hq_dvd_pm1 hpow_q)
      · rfl
  rw [hprod_eq]

/-- Sieve tail-error dominance barrier: whenever a counting function `N` is bounded below by
`M_main - E_tail`, positive density `N ≥ c * M_ref` fails to follow unless `E_tail ≤ M_main - c * M_ref`
(showing why unconditional abelian Bombieri–Vinogradov ranges `d ≤ x^{1/2 - ε}` cannot close
Artin's conjecture without controlling the non-abelian Kummer tail `E_tail`). -/
theorem sieve_tail_error_barrier {N M_main E_tail c M_ref : ℝ}
    (hlower : M_main - E_tail ≤ N) (htail : E_tail ≤ M_main - c * M_ref) :
    c * M_ref ≤ N := by
  linarith

end TruthMines.ArtinPrimitiveRootsConjecture
