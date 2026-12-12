import TruthMines.CyclicDifferenceSets.MomentGap

/-!
# Small arithmetic certificates for quotient moment gaps

The input supplies a factorization of the proposed order, a power of the multiplier,
a choice of center and a gap index. Every test uses natural number arithmetic.
-/

namespace TruthMines.CyclicDifferenceSets

/-- To batch trial divisions, take a gcd with a factorial. The bound is checked
separately so this test can only reject, never certify, a prime outside its range. -/
private def primeTest (p : ℕ) : Bool :=
  let b := if p < 4 then 1 else if p < 25 then 4 else if p ≤ 500 then 22 else 500
  decide (2 ≤ p ∧ p < (b+1)*(b+1) ∧ Nat.gcd p (Nat.factorial b) = 1)

private lemma primeTest_sound {p : ℕ} (ht : primeTest p = true) : p.Prime := by
  unfold primeTest at ht
  generalize (if p < 4 then 1 else if p < 25 then 4 else if p ≤ 500 then 22 else 500) = b at ht
  obtain ⟨hp,hb,hg⟩ := of_decide_eq_true ht
  refine Nat.prime_def_le_sqrt.mpr ⟨hp, fun m hm hmp hdiv => ?_⟩
  have hs := Nat.sqrt_lt.mpr hb
  have hd := Nat.dvd_gcd hdiv (Nat.dvd_factorial (show 0 < m by omega) (show m ≤ b by omega))
  rw [hg] at hd
  have := Nat.le_of_dvd Nat.one_pos hd
  omega

private lemma prime_factor {p : ℕ} (hp : p.Prime) (ps : List ℕ)
    (hall : ∀ r ∈ ps, r.Prime) (hd : p ∣ ps.prod) : p ∈ ps := by
  induction ps with
  | nil => simp [hp.ne_one] at hd
  | cons r rs ih =>
    rw [List.prod_cons, hp.dvd_mul] at hd
    rcases hd with h | h
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hp
        (hall _ List.mem_cons_self)).mp h))
    · exact List.mem_cons_of_mem _ (ih (fun t ht => hall t (List.mem_cons_of_mem _ ht)) h)

private def orderTest (q a h : ℕ) (ps : List ℕ) : Bool :=
  decide (1 < h ∧ ps.prod = h ∧ a^h % q = 1) &&
    ps.all (fun r => primeTest r && decide (a^(h/r) % q ≠ 1))

private lemma orderTest_sound {q a h : ℕ} {ps : List ℕ} (hq : q.Prime)
    (ht : orderTest q a h ps = true) :
    1 < h ∧ (a : ZMod q) ≠ 0 ∧ orderOf (a : ZMod q) = h := by
  simp only [orderTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ht
  obtain ⟨⟨hh,hp,ha⟩,hall⟩ := ht
  have he (j : ℕ) : (a : ZMod q)^j = 1 ↔ a^j % q = 1 := by
    rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod q), ZMod.natCast_eq_natCast_iff]
    change a^j % q = 1 % q ↔ _
    rw [Nat.mod_eq_of_lt hq.one_lt]
  have hpow := (he h).mpr ha
  have : Fact q.Prime := ⟨hq⟩
  refine ⟨hh, ?_, orderOf_eq_of_pow_and_pow_div_prime (by omega) hpow ?_⟩
  · intro hz
    rw [hz, zero_pow (show h ≠ 0 by omega)] at hpow
    exact zero_ne_one hpow
  · intro p hprime hdiv
    rw [← hp] at hdiv
    have hm := prime_factor hprime ps (fun r hr => primeTest_sound (hall r hr).1) hdiv
    exact mt (he _).mp (hall _ hm).2

/-- Parameters `(v,k,l)`, splitting `v = s*q`, exponent `e`, order `h`, center
index `t`, gap index `b`, and the prime factors of `h` with multiplicity. -/
structure Certificate where
  v : ℕ
  k : ℕ
  l : ℕ
  s : ℕ
  q : ℕ
  e : ℕ
  h : ℕ
  t : ℕ
  b : ℕ
  factors : List ℕ

/-- Strictly between the upper endpoint at `b` and the lower one at `b+1`. -/
def Certificate.gap (c : Certificate) : Bool :=
  let r := c.h*c.t
  let E := c.k - c.l + c.q*c.l + c.s*(r*(r+1))
  let L := (2*r+1)*c.k
  decide (c.h*(c.h+1)*c.b + L < E ∧ E < c.h*(c.h-1)*(c.b+1) + L)

/-- Only `b` could work, but the implied residue exceeds the number of fibers. -/
def Certificate.parityGap (c : Certificate) : Bool :=
  let r := c.h*c.t
  let E := c.k - c.l + c.q*c.l + c.s*(r*(r+1))
  let L := (2*r+1)*c.k
  decide ((c.h*(c.h+1)*(c.b-1) + L < E ∧ c.s < (c.k+c.s*r+c.h*c.b) % (c.h*2)) ∧
    E < c.h*(c.h-1)*(c.b+1) + L)

/-- Violation of the bound from consecutive allowed sizes `r+1` and `r+h`. -/
def Certificate.spacingGap (c : Certificate) : Bool :=
  let r := c.h*c.t
  decide (c.k - c.l + c.q*c.l + c.s*((r+1)*(r+c.h)) < (2*r+1+c.h)*c.k)

def Certificate.valid (c : Certificate) : Bool :=
  let n := c.k - c.l
  primeTest n && primeTest c.q && orderTest c.q (n^c.e % c.q) c.h c.factors &&
    decide (c.v = c.s*c.q ∧ 1 < c.s ∧ c.s.gcd c.q = 1 ∧ c.k = n + c.l ∧
      c.l < n ∧ c.k.gcd c.s = 1 ∧ n^c.e % c.s = 1) &&
    (c.gap || c.parityGap || c.spacingGap)

theorem Certificate.sound (c : Certificate) (hc : c.valid = true) :
    ¬ ∃ D : Finset (ZMod c.v), IsDifferenceSet D c.k c.l := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hn,hq⟩,ho⟩,hv,hs,hsq,hk,hl,hks,he⟩,hg⟩ := hc
  have : Fact (c.k - c.l).Prime := ⟨primeTest_sound hn⟩
  have : Fact c.q.Prime := ⟨primeTest_sound hq⟩
  have : NeZero c.s := ⟨by omega⟩
  obtain ⟨hh,ha,ho⟩ := orderTest_sound (primeTest_sound hq) ho
  rw [ZMod.natCast_mod, Nat.cast_pow] at ha ho
  have hp : ((c.k - c.l : ℕ) : ZMod c.s)^c.e = 1 := by
    rw [← Nat.cast_pow, ← ZMod.natCast_mod, he, Nat.cast_one]
  rw [hv]
  apply no_difference_set_of_gap hsq hk hl hks hp ha ho hh c.t c.b
  simp only [gap, parityGap, spacingGap, Bool.or_eq_true, decide_eq_true_eq] at hg
  rw [or_and_right]
  exact hg

end TruthMines.CyclicDifferenceSets
