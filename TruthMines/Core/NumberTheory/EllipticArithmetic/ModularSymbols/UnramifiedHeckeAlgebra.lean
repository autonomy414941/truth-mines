module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.ModularSymbols.UnramifiedHeckeProducts
public import Mathlib.Data.Finset.NatDivisors
import Mathlib.Data.Nat.Factorization.Induction

/-!
# Full multiplication law for integral unramified Hecke operators

For all positive indices prime to the level, the product on integral
weight-two modular symbols is the sum of the operators at the square-divisor
quotients of the product index, with weight-two coefficient equal to the
common divisor. This combines the same-prime recurrence and the coprime
product formula for the existing integral action.

See Stein, *Explicit Approaches to Modular Abelian Varieties*, §2.4.1,
for the modular-symbol building blocks and Voight, *Quaternion Algebras*,
Proposition 40.5.10, for the classical divisor-sum law on modular forms.
-/

@[expose] public section

open scoped Pointwise BigOperators

namespace TruthMines.Core.NumberTheory.EllipticArithmetic


private theorem splitDvdProduct {k a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hk : k ∣ a*b) :
    ∃ r s : ℕ, r ∣ a ∧ s ∣ b ∧ r*s = k := by
  have hf : k ∈ (a*b).divisors := Nat.mem_divisors.mpr ⟨hk,(mul_pos ha hb).ne'⟩
  rw [Nat.divisors_mul] at hf
  obtain ⟨r,hr,s,hs,he⟩ := Finset.mem_mul.mp hf
  exact ⟨r,s,(Nat.mem_divisors.mp hr).1,(Nat.mem_divisors.mp hs).1,he⟩

private theorem gcd_sep {a b c e : ℕ} (ha : 0 < a) (hc : 0 < c)
    (h : Nat.Coprime (a*b) (c*e)) :
    (a*c).gcd (b*e) = (a.gcd b)*(c.gcd e) := by
  apply dvd_antisymm
  · obtain ⟨r,s,hr,hs,he⟩ := splitDvdProduct ha hc (Nat.gcd_dvd_left (a*c) (b*e))
    have hrab : r ∣ a*b := hr.trans (dvd_mul_right a b)
    have hsce : s ∣ c*e := hs.trans (dvd_mul_right c e)
    have hrc : Nat.Coprime r e :=
      (h.coprime_dvd_left hrab).coprime_dvd_right (dvd_mul_left e c)
    have hsb : Nat.Coprime s b :=
      (h.symm.coprime_dvd_left hsce).coprime_dvd_right (dvd_mul_left b a)
    have hg := Nat.gcd_dvd_right (a*c) (b*e)
    rw [← he] at hg ⊢
    have hrbe : r ∣ b*e := (dvd_mul_right r s).trans hg
    have hsbe : s ∣ b*e := (dvd_mul_left s r).trans hg
    exact Nat.mul_dvd_mul (Nat.dvd_gcd hr (hrc.dvd_of_dvd_mul_right hrbe))
      (Nat.dvd_gcd hs (hsb.dvd_of_dvd_mul_left hsbe))
  · exact Nat.dvd_gcd (Nat.mul_dvd_mul (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_left c e))
      (Nat.mul_dvd_mul (Nat.gcd_dvd_right a b) (Nat.gcd_dvd_right c e))

private theorem square_dvd_mul_of_mem_gcd_divisors {r a b : ℕ}
    (hr : r ∈ (a.gcd b).divisors) : r^2 ∣ a*b := by
  have hd := (Nat.mem_divisors.mp hr).1
  simpa only [pow_two] using Nat.mul_dvd_mul (hd.trans (Nat.gcd_dvd_left a b))
    (hd.trans (Nat.gcd_dvd_right a b))

private theorem quotient_sep {a b c e r s : ℕ} (hr : r ∈ (a.gcd b).divisors)
    (hs : s ∈ (c.gcd e).divisors) :
    (a*c)*(b*e)/(r*s)^2 = ((a*b)/r^2)*((c*e)/s^2) := by
  have ea := (Nat.div_mul_cancel (square_dvd_mul_of_mem_gcd_divisors hr)).symm
  have eb := (Nat.div_mul_cancel (square_dvd_mul_of_mem_gcd_divisors hs)).symm
  have hh : (a*c)*(b*e) = (((a*b)/r^2)*((c*e)/s^2))*(r*s)^2 := calc
    _ = (a*b)*(c*e) := by ac_rfl
    _ = _ := by
      conv_lhs => rw [ea, eb]
      rw [mul_pow]
      ac_rfl
  rw [hh, Nat.mul_div_cancel _ (pow_pos (mul_pos (Nat.pos_of_mem_divisors hr)
    (Nat.pos_of_mem_divisors hs)) _)]

private theorem quotient_dvd_of_mem_gcd_divisors {r a b : ℕ}
    (hr : r ∈ (a.gcd b).divisors) : (a*b)/r^2 ∣ a*b :=
  ⟨r^2,(Nat.div_mul_cancel (square_dvd_mul_of_mem_gcd_divisors hr)).symm⟩

private def heckeSum {R : Type*} [Ring R] (T : ℕ → R) (m n : ℕ) : R :=
  ∑ d ∈ (m.gcd n).divisors, d • T (m*n/d^2)

private theorem heckeSum_sep {R : Type*} [Ring R] (T : ℕ → R)
    (hT : ∀ a b : ℕ, Nat.Coprime a b → T a*T b = T (a*b))
    {a b c e : ℕ} (ha : 0 < a) (hc : 0 < c) (h : Nat.Coprime (a*b) (c*e)) :
    heckeSum T (a*c) (b*e) = heckeSum T a b * heckeSum T c e := by
  have hg : Nat.Coprime (a.gcd b) (c.gcd e) :=
    (h.coprime_dvd_left ((Nat.gcd_dvd_left a b).trans (dvd_mul_right a b))).coprime_dvd_right
      ((Nat.gcd_dvd_left c e).trans (dvd_mul_right c e))
  rw [heckeSum, gcd_sep ha hc h, hg.divisors_mul, Finset.sum_map]
  change (∑ q ∈ ((a.gcd b).divisors ×ˢ (c.gcd e).divisors).attach,
      (q.val.1*q.val.2) • T ((a*c)*(b*e)/(q.val.1*q.val.2)^2)) = _
  have hattach := Finset.sum_attach
      (s := (a.gcd b).divisors ×ˢ (c.gcd e).divisors)
      (f := fun q : ℕ × ℕ =>
        (q.1*q.2) • T ((a*c)*(b*e)/(q.1*q.2)^2))
  rw [hattach, Finset.sum_product, heckeSum, heckeSum, Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  refine Finset.sum_congr rfl ?_
  intro s hs
  have hcop := (h.coprime_dvd_left (quotient_dvd_of_mem_gcd_divisors hr)).coprime_dvd_right
    (quotient_dvd_of_mem_gcd_divisors hs)
  rw [quotient_sep hr hs, ← hT _ _ hcop]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [Nat.mul_comm r s]

private def progressionSum {R : Type*} [Ring R] (A : ℕ → R) (c : ℤ) (m d : ℕ) : R :=
  ∑ j ∈ Finset.range (m+1), c^(m-j) • A (d+2*j)

/-- The product formula for any noncommutative sequence satisfying the
unramified recurrence. The coefficients are central integer scalars. -/
private theorem recurrence_product {R : Type*} [Ring R] (A : ℕ → R) (c : ℤ)
    (h0 : A 0 = 1) (hr : ∀ k : ℕ, A 1 * A (k+1) = A (k+2) + c • A k)
    (m d : ℕ) : A m * A (m+d) = progressionSum A c m d := by
  induction m using Nat.strong_induction_on generalizing d with
  | h m ih =>
    rcases m with (_|(_|m))
    · simp [h0, progressionSum]
    · have hh : 1+d = d+1 := Nat.add_comm _ _
      rw [hh, hr d]
      simp [progressionSum, Finset.sum_range_succ, add_comm]
    · have h2 : m.succ.succ+d = (m+1)+(d+1) := by omega
      have h2' : m.succ.succ+d = m+(d+2) := by omega
      have hm : A (m+2) = A 1 * A (m+1) - c • A m := eq_sub_of_add_eq (hr m).symm
      change A (m+2) * A (m.succ.succ+d) = _
      rw [hm, sub_mul, mul_assoc, smul_mul_assoc]
      rw [h2, ih (m+1) (by omega) (d+1)]
      rw [h2.symm, h2', ih m (by omega) (d+2)]
      have hsplit :
          A 1 * progressionSum A c (m+1) (d+1) =
            (∑ j ∈ Finset.range (m+2), c^(m+1-j) • A (d+2+2*j)) +
            ∑ j ∈ Finset.range (m+2), c^(m+2-j) • A (d+2*j) := by
        simp only [progressionSum, Finset.mul_sum, mul_smul_comm, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j hj
        have hj' := Finset.mem_range.mp hj
        have ha : d+1+2*j = (d+2*j)+1 := by omega
        have hb : d+2+2*j = (d+2*j)+2 := by omega
        have hc : m+2-j = (m+1-j)+1 := by omega
        rw [ha, hr, hb, hc, pow_succ, smul_add, smul_smul]
      have hupper :
          (∑ j ∈ Finset.range (m+2), c^(m+1-j) • A (d+2+2*j)) =
            c • progressionSum A c m (d+2) + A (d+2+2*(m+1)) := by
        rw [Finset.sum_range_succ, progressionSum, Finset.smul_sum]
        simp only [Nat.sub_self, pow_zero, one_smul]
        congr 1
        apply Finset.sum_congr rfl
        intro j hj
        have hsub : m+1-j = (m-j)+1 := by have := Finset.mem_range.mp hj; omega
        rw [hsub,pow_succ',smul_smul]
      have htarget : progressionSum A c (m+2) d =
          (∑ j ∈ Finset.range (m+2), c^(m+2-j) • A (d+2*j)) + A (d+2*(m+2)) := by
        rw [progressionSum, Finset.sum_range_succ]
        simp only [Nat.sub_self, pow_zero, one_smul]
      rw [hsplit, hupper, htarget]
      have he : d+2+2*(m+1) = d+2*(m+2) := by omega
      rw [he]
      abel

private theorem recurrence_commute {R : Type*} [Ring R] (A : ℕ → R) (c : ℤ)
    (h0 : A 0 = 1) (hr : ∀ k : ℕ, A 1 * A (k+1) = A (k+2) + c • A k)
    (z : R) (hz : Commute z (A 1)) (r : ℕ) : Commute z (A r) := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    rcases r with (_|(_|r))
    · rw [h0]
      exact Commute.one_right z
    · exact hz
    · have hrec : A (r+2) = A 1 * A (r+1) - c • A r := eq_sub_of_add_eq (hr r).symm
      change Commute z (A (r+2))
      rw [hrec]
      have hl : Commute z (c • A r) := by
        have hi := ih r (by omega)
        change z * A r = A r * z at hi
        change z * (c • A r) = (c • A r) * z
        rw [mul_smul_comm, smul_mul_assoc, hi]
      exact (hz.mul_right (ih (r+1) (by omega))).sub_right hl

private noncomputable abbrev heckeAtPower (N p : ℕ) [Fact p.Prime] (hcop : Nat.Coprime N p) (r : ℕ) :=
  weightTwoHecke N (p^r) (pow_pos (Fact.out : Nat.Prime p).pos _) (hcop.pow_right _)

private theorem heckeAtPower_zero (N p : ℕ) [Fact p.Prime] (hcop : Nat.Coprime N p) :
    heckeAtPower N p hcop 0 = 1 := by
  simpa only [heckeAtPower, pow_zero] using weightTwoHecke_one N (hcop.pow_right 0)

private theorem heckeAtPower_recur (N p : ℕ) [Fact p.Prime] (hcop : Nat.Coprime N p) (r : ℕ) :
    heckeAtPower N p hcop 1 * heckeAtPower N p hcop (r+1) =
      heckeAtPower N p hcop (r+2) + (p : ℤ) • heckeAtPower N p hcop r := by
  simpa only [heckeAtPower, pow_one] using weightTwoHecke_mul_primePower N p r hcop

/-- Product formula for any pair of ordered powers of a good prime.
The residue index is reversed from the usual divisor-sum convention. -/
private theorem weightTwoHecke_primePower_product_ordered (N p m d : ℕ) [Fact p.Prime]
    (hcop : Nat.Coprime N p) :
    weightTwoHecke N (p^m) (pow_pos (Fact.out : Nat.Prime p).pos _) (hcop.pow_right _) *
      weightTwoHecke N (p^(m+d)) (pow_pos (Fact.out : Nat.Prime p).pos _) (hcop.pow_right _) =
    ∑ j ∈ Finset.range (m+1), (p : ℤ)^(m-j) •
      weightTwoHecke N (p^(d+2*j)) (pow_pos (Fact.out : Nat.Prime p).pos _) (hcop.pow_right _) :=
  recurrence_product (heckeAtPower N p hcop) p
    (heckeAtPower_zero N p hcop) (heckeAtPower_recur N p hcop) m d

/-- All powers at the same unramified prime commute integrally. -/
private theorem weightTwoHecke_primePower_commute (N p m n : ℕ) [Fact p.Prime] (hcop : Nat.Coprime N p) :
    Commute
      (weightTwoHecke N (p^m) (pow_pos (Fact.out : Nat.Prime p).pos _) (hcop.pow_right _))
      (weightTwoHecke N (p^n) (pow_pos (Fact.out : Nat.Prime p).pos _) (hcop.pow_right _)) := by
  let A := heckeAtPower N p hcop
  have h0 : A 0 = 1 := heckeAtPower_zero N p hcop
  have hr := heckeAtPower_recur N p hcop
  have hm := recurrence_commute A p h0 hr (A 1) (Commute.refl _) m
  exact recurrence_commute A p h0 hr (A m) hm.symm n

/-- The usual divisor-sum formula for two powers of the same unramified
prime on integral symbols, with either order of exponents. -/
private theorem weightTwoHecke_primePower_product (N p m n : ℕ) [Fact p.Prime]
    (hcop : Nat.Coprime N p) :
    weightTwoHecke N (p^m) (pow_pos (Fact.out : Nat.Prime p).pos _) (hcop.pow_right _) *
      weightTwoHecke N (p^n) (pow_pos (Fact.out : Nat.Prime p).pos _) (hcop.pow_right _) =
    ∑ j ∈ Finset.range (min m n+1), (p : ℤ)^j •
      weightTwoHecke N (p^(m+n-2*j)) (pow_pos (Fact.out : Nat.Prime p).pos _) (hcop.pow_right _) := by
  let A := heckeAtPower N p hcop
  change A m * A n = ∑ j ∈ Finset.range (min m n+1), (p : ℤ)^j • A (m+n-2*j)
  have ordered (a b : ℕ) (hab : a ≤ b) :
      A a * A b = ∑ j ∈ Finset.range (a+1), (p : ℤ)^j • A (a+b-2*j) := by
    let f (j : ℕ) := (p : ℤ)^j • A (a+b-2*j)
    have hs := weightTwoHecke_primePower_product_ordered N p a (b-a) hcop
    change A a * A (a+(b-a)) =
      ∑ j ∈ Finset.range (a+1), (p : ℤ)^(a-j) • A ((b-a)+2*j) at hs
    have hb : a+(b-a)=b := by omega
    rw [hb] at hs
    calc
      _ = _ := hs
      _ = ∑ j ∈ Finset.range (a+1), f (a-j) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hj' := Finset.mem_range.mp hj
        have he : b-a+2*j = a+b-2*(a-j) := by omega
        simp only [f, he]
      _ = _ := by simpa only [Nat.add_sub_cancel] using Finset.sum_range_reflect f (a+1)
  by_cases h : m ≤ n
  · simpa only [min_eq_left h] using ordered m n h
  · have h' : n ≤ m := (Nat.lt_of_not_ge h).le
    have hc : Commute (A m) (A n) := weightTwoHecke_primePower_commute N p m n hcop
    rw [hc.eq]
    simpa only [min_eq_right h', Nat.add_comm m n] using ordered n m h'

private theorem join_heckeSum {R : Type*} [Ring R] (T : ℕ → R)
    (hT : ∀ a b : ℕ, Nat.Coprime a b → T a*T b = T (a*b))
    {a b c e : ℕ} (ha : 0 < a) (hc : 0 < c) (h : Nat.Coprime (a*b) (c*e))
    (h1 : T a*T b = heckeSum T a b) (h2 : T c*T e = heckeSum T c e) :
    T (a*c)*T (b*e) = heckeSum T (a*c) (b*e) := by
  have hac := (h.coprime_dvd_left (dvd_mul_right a b)).coprime_dvd_right (dvd_mul_right c e)
  have hbe := (h.coprime_dvd_left (dvd_mul_left b a)).coprime_dvd_right (dvd_mul_left e c)
  have hbc := (h.coprime_dvd_left (dvd_mul_left b a)).coprime_dvd_right (dvd_mul_right c e)
  have hcb : T c*T b = T b*T c := by rw [hT c b hbc.symm, hT b c hbc, mul_comm]
  rw [← hT a c hac, ← hT b e hbe, heckeSum_sep T hT ha hc h, ← h1, ← h2]
  calc
    _ = (T a*(T c*T b))*T e := by simp only [mul_assoc]
    _ = _ := by rw [hcb]; simp only [mul_assoc]

private noncomputable def totalHecke (N n : ℕ) : Module.End ℤ (WeightTwoSymbols (Gamma0Projective N)) :=
  if h : 0 < n ∧ Nat.Coprime N n then weightTwoHecke N n h.1 h.2 else 0

private theorem totalHecke_good (N n : ℕ) (hn : 0 < n) (hc : Nat.Coprime N n) :
    totalHecke N n = weightTwoHecke N n hn hc := dite_eq_left ⟨hn,hc⟩

private theorem totalHecke_bad (N n : ℕ) (h : ¬(0 < n ∧ Nat.Coprime N n)) :
    totalHecke N n = 0 := dite_eq_right h

private theorem totalHecke_one (N : ℕ) : totalHecke N 1 = 1 :=
  (totalHecke_good N 1 (by decide) (Nat.coprime_one_right _)).trans (weightTwoHecke_one _ _)

private theorem totalHecke_mul_of_coprime (N a b : ℕ) (h : Nat.Coprime a b) :
    totalHecke N a * totalHecke N b = totalHecke N (a*b) := by
  have hsplit (hm : 0 < a*b ∧ Nat.Coprime N (a*b)) :
      (0 < a ∧ Nat.Coprime N a) ∧ (0 < b ∧ Nat.Coprime N b) := by
    have ha : 0 < a := Nat.pos_of_ne_zero fun h0 => hm.1.ne' (by simp [h0])
    have hb : 0 < b := Nat.pos_of_ne_zero fun h0 => hm.1.ne' (by simp [h0])
    exact ⟨⟨ha,hm.2.coprime_dvd_right (dvd_mul_right a b)⟩,
      ⟨hb,hm.2.coprime_dvd_right (dvd_mul_left b a)⟩⟩
  by_cases ha : 0 < a ∧ Nat.Coprime N a
  · by_cases hb : 0 < b ∧ Nat.Coprime N b
    · rw [totalHecke_good N a ha.1 ha.2, totalHecke_good N b hb.1 hb.2,
        totalHecke_good N (a*b) (mul_pos ha.1 hb.1) (ha.2.mul_right hb.2)]
      exact weightTwoHecke_mul_of_coprime N a b ha.1 hb.1 ha.2 hb.2 h
    · rw [totalHecke_bad N b hb, totalHecke_bad N (a*b) (fun hm => hb (hsplit hm).2), mul_zero]
  · rw [totalHecke_bad N a ha, totalHecke_bad N (a*b) (fun hm => ha (hsplit hm).1), zero_mul]

private theorem gcd_pow_eq (p m n : ℕ) : (p^m).gcd (p^n) = p^(min m n) := by
  rcases le_total m n with h|h
  · exact (Nat.gcd_eq_left (pow_dvd_pow p h)).trans (by rw [min_eq_left h])
  · exact (Nat.gcd_eq_right (pow_dvd_pow p h)).trans (by rw [min_eq_right h])

private theorem pow_quotient (p m n j : ℕ) (hp : 0 < p) (hj : j ≤ min m n) :
    p^m*p^n/(p^j)^2 = p^(m+n-2*j) := by
  have h1 := hj.trans (min_le_left m n)
  have h2 := hj.trans (min_le_right m n)
  have hsum : 2*j ≤ m+n := by omega
  have h : p^m*p^n = p^(m+n-2*j)*(p^j)^2 := calc
    _ = p^(m+n) := (pow_add _ _ _).symm
    _ = _ := by rw [← pow_mul, mul_comm j 2, ← pow_add, Nat.sub_add_cancel hsum]
  rw [h, Nat.mul_div_cancel _ (pow_pos (pow_pos hp _) _)]

private theorem totalHecke_prime (N p m n : ℕ) [Fact p.Prime] (hN : Nat.Coprime N p) :
    totalHecke N (p^m) * totalHecke N (p^n) = heckeSum (totalHecke N) (p^m) (p^n) := by
  have hp := (Fact.out : Nat.Prime p).pos
  have hT (k : ℕ) : totalHecke N (p^k) =
      weightTwoHecke N (p^k) (pow_pos hp k) (hN.pow_right k) :=
    totalHecke_good N _ (pow_pos hp k) (hN.pow_right k)
  rw [hT m, hT n, weightTwoHecke_primePower_product N p m n hN]
  simp only [heckeSum, gcd_pow_eq, Nat.divisors_prime_pow (Fact.out : Nat.Prime p),
      Finset.sum_map, Function.Embedding.coeFn_mk]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [pow_quotient p m n j hp hj', hT (m+n-2*j)]
  simp

private theorem splitProducts {m n a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : Nat.Coprime a b)
    (hmn : m*n = a*b) :
    ∃ m₁ n₁ m₂ n₂ : ℕ, m₁*n₁ = a ∧ m₂*n₂ = b ∧ m = m₁*m₂ ∧ n = n₁*n₂ := by
  obtain ⟨m₁,m₂,hm₁,hm₂,he₁⟩ := splitDvdProduct ha hb ⟨n,hmn.symm⟩
  obtain ⟨n₁,n₂,hn₁,hn₂,he₂⟩ := splitDvdProduct ha hb ⟨m,hmn.symm.trans (Nat.mul_comm m n)⟩
  have he : (m₁*n₁)*(m₂*n₂) = a*b := calc
    _ = (m₁*m₂)*(n₁*n₂) := by ac_rfl
    _ = _ := by rw [he₁, he₂, hmn]
  have h₁ : Nat.Coprime (m₁*n₁) b :=
    (h.coprime_dvd_left hm₁).mul_left (h.coprime_dvd_left hn₁)
  have h₂ : Nat.Coprime a (m₂*n₂) :=
    (h.coprime_dvd_right hm₂).mul_right (h.coprime_dvd_right hn₂)
  have he₃ : m₁*n₁ = a := dvd_antisymm (h₁.dvd_of_dvd_mul_right ⟨m₂*n₂,he.symm⟩)
    (h₂.dvd_of_dvd_mul_right ⟨b,he⟩)
  have he₄ : m₂*n₂ = b := by
    rw [he₃] at he
    exact Nat.eq_of_mul_eq_mul_left ha he
  exact ⟨m₁,n₁,m₂,n₂,he₃,he₄,he₁.symm,he₂.symm⟩

private theorem totalHecke_product (N m n : ℕ) (hpos : 0 < m*n) (hN : Nat.Coprime N (m*n)) :
    totalHecke N m * totalHecke N n = heckeSum (totalHecke N) m n := by
  let P (k : ℕ) : Prop := ∀ m n : ℕ, m*n=k → 0 < k → Nat.Coprime N k →
    totalHecke N m * totalHecke N n = heckeSum (totalHecke N) m n
  have hP : ∀ k, P k := by
    refine Nat.recOnPosPrimePosCoprime (motive := P) ?_ ?_ ?_ ?_
    · intro p r hp hr a b he _ hc
      have hNp := hc.coprime_dvd_right (dvd_pow_self p hr.ne')
      obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hp).mp ⟨b,he.symm⟩
      obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hp).mp ⟨a,he.symm.trans (mul_comm _ _)⟩
      rw [hi,hj]
      have : Fact p.Prime := ⟨hp⟩
      exact totalHecke_prime N p i j hNp
    · intro m n _ h _
      exact (Nat.lt_irrefl 0 h).elim
    · intro a b h _ _
      have hA : a=1 := Nat.eq_one_of_dvd_one ⟨b,h.symm⟩
      have hB : b=1 := Nat.eq_one_of_dvd_one ⟨a,h.symm.trans (mul_comm _ _)⟩
      simp [hA,hB,heckeSum,totalHecke_one]
    · intro a b ha hb hc haP hbP m n he _ hN
      obtain ⟨m₁,n₁,m₂,n₂,h₁,h₂,hm,hn⟩ := splitProducts (by omega : 0<a) (by omega : 0<b) hc he
      have hNm := hN.coprime_dvd_right (dvd_mul_right a b)
      have hNn := hN.coprime_dvd_right (dvd_mul_left b a)
      have hm₁ : 0 < m₁ := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at h₁; omega)
      have hm₂ : 0 < m₂ := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at h₂; omega)
      rw [hm,hn]
      exact join_heckeSum (totalHecke N) (totalHecke_mul_of_coprime N) hm₁ hm₂
        (by simpa only [h₁,h₂] using hc)
        (haP m₁ n₁ h₁ (by omega) hNm) (hbP m₂ n₂ h₂ (by omega) hNn)
  exact hP (m*n) m n rfl hpos hN

/-- The full unramified Hecke multiplication law on integral weight-two
modular symbols. The factors of the common divisor index the scalar
terms of the product, with no passage to a torsion-free quotient. -/
theorem weightTwoHecke_mul (N m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hNm : Nat.Coprime N m) (hNn : Nat.Coprime N n) :
    weightTwoHecke N m hm hNm * weightTwoHecke N n hn hNn =
      ∑ d ∈ (m.gcd n).divisors.attach,
        let k := m*n/d.val^2
        have hd : d.val ∣ m.gcd n := (Nat.mem_divisors.mp d.property).1
        have hd₂ : d.val^2 ∣ m*n := by
          simpa only [pow_two] using Nat.mul_dvd_mul (hd.trans (Nat.gcd_dvd_left m n))
            (hd.trans (Nat.gcd_dvd_right m n))
        d.val • weightTwoHecke N k
          (Nat.div_pos (Nat.le_of_dvd (mul_pos hm hn) hd₂) (pow_pos (Nat.pos_of_mem_divisors d.property) _))
          ((hNm.mul_right hNn).coprime_dvd_right (Nat.div_dvd_of_dvd hd₂)) := by
  calc
    _ = totalHecke N m * totalHecke N n := by rw [totalHecke_good N m hm hNm, totalHecke_good N n hn hNn]
    _ = heckeSum (totalHecke N) m n :=
      totalHecke_product N m n (mul_pos hm hn) (hNm.mul_right hNn)
    _ = ∑ d ∈ (m.gcd n).divisors.attach, d.val • totalHecke N (m*n/d.val^2) :=
      (Finset.sum_attach (s := (m.gcd n).divisors) (f := fun d => d • totalHecke N (m*n/d^2))).symm
    _ = _ := by
      refine Finset.sum_congr rfl (fun d _ => ?_)
      dsimp only
      have hd₂ := square_dvd_mul_of_mem_gcd_divisors d.property
      rw [totalHecke_good N _
        (Nat.div_pos (Nat.le_of_dvd (mul_pos hm hn) hd₂) (pow_pos (Nat.pos_of_mem_divisors d.property) _))
        ((hNm.mul_right hNn).coprime_dvd_right (Nat.div_dvd_of_dvd hd₂))]

/-- All positive unramified Hecke operators commute on the integral symbols. -/
theorem weightTwoHecke_commute (N m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hNm : Nat.Coprime N m) (hNn : Nat.Coprime N n) :
    Commute (weightTwoHecke N m hm hNm) (weightTwoHecke N n hn hNn) := by
  change weightTwoHecke N m hm hNm * weightTwoHecke N n hn hNn =
    weightTwoHecke N n hn hNn * weightTwoHecke N m hm hNm
  rw [← totalHecke_good N m hm hNm, ← totalHecke_good N n hn hNn,
    totalHecke_product N m n (mul_pos hm hn) (hNm.mul_right hNn),
    totalHecke_product N n m (mul_pos hn hm) (hNn.mul_right hNm)]
  simp [heckeSum, Nat.gcd_comm m n, mul_comm m n]

end TruthMines.Core.NumberTheory.EllipticArithmetic
