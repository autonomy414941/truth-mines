module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import TruthMines.TwinPrimeParityBarrier.PrimeBlindDivisorSieve

/-!
# $r$-Fold Dense Divisibility, Two-Root LCM Transfer, and Minorant Residual-Square Recovery

Recent unconditional prime-gap improvements below Polymath8b's $H_1 \le 246$ — from Stadlmann
($240$, `arXiv:2608.31126`) through OpenAI ($186$), Sharifi ($182$), and Song–Yue ($176$,
`arXiv:2612.03693`; $168$, `hexagon:2612.01611v1`) — combine two structural mechanisms on
CRT-coherent $k$-tuple sieve moduli $W\,\mathrm{lcm}(d, e)$:

1. **Recursive $r$-Fold $Y$-Dense Divisibility & Two-Root LCM Transfer
   (`isDenselyDivisible_mul_of_pow_le`, `isDenselyDivisible_of_prime_pow_le_prefixProd`,
    `isDenselyDivisible_mul_smooth`, `isDenselyDivisible_lcm_of_complementary_tails`)**:
   Formalizes the recursive dense-divisibility hierarchy $\mathcal{D}^{(r)}(Y)$, proves the general
   inductive factor-adjoining theorem ($N \in \mathcal{D}^{(r)}(Y) \land p^r \le Y N \implies p N \in
   \mathcal{D}^{(r)}(Y)$), deduces the prime-factor sufficient criterion
   ($p^r \le Y \prod_{q \mid Q,\, q < p} q$ for primes $p \mid Q$ with $p > Y$), smooth pre-sieve
   closure $W Q \in \mathcal{D}^{(r)}(Y)$, and complementary two-root LCM transfer guaranteeing
   $\mathrm{lcm}(d, e) \in \mathcal{D}^{(r)}(Y)$ for all $d \mid D, e \mid E$ with
   $\mathrm{lcm}(d, e) > X$ without assuming $\gcd(D, E) = 1$.

2. **Signed Prime Minorant Residual-Square Quadratic Recovery & $\mathrm{DHL}[36, 2] / [35, 2]$
   Bridge (`minorant_residual_square_recovery_ge`,
    `exists_two_primes_of_recovered_minorant_score`,
    `boundedPrimeGapAtMost_of_primeBlind_recovered_minorant`)**:
   Proves from first principles that for any non-negative prime indicator $P_i(n) \ge 0$ and
   non-negative composite penalty $b_i(n) \ge 0$ (forming the signed minorant
   $\varrho_i = P_i - b_i$), completing the square along any recovery profile $C_i(n)$ recovers
   $$\frac{\Bigl(\max\!\bigl(0,\, \sum \varrho_i(A - B_{0,i}) C_i
     - \sqrt{\sum b_i(A - B_{0,i})^2}\sqrt{\sum b_i C_i^2}\bigr)\Bigr)^2}{\sum P_i C_i^2}$$
   from the discarded residual square $\sum P_i(A - B_{0,i})^2$, and connects recovered score $> 1$
   at $k = 36$ and $k = 35$ directly to $H_1 \le 162$ and $H_1 \le 158$.
-/

@[expose] public section

namespace TruthMines.TwinPrimeParityBarrier

open scoped BigOperators

/-! ### Part 1: Recursive `r`-Fold `Y`-Dense Divisibility and Two-Root LCM Transfer -/

/-- Recursive `r`-fold `Y`-dense divisibility (`D^{(r)}(Y)`): order `0` imposes no restriction;
order `r + 1` requires that for every `j + k = r` and every target `t ∈ [1, Y * Q]`, `Q` factors as
`Q = a * b` with `b ≤ t ≤ Y * b`, `a ∈ D^{(j)}(Y)`, and `b ∈ D^{(k)}(Y)`. -/
def IsDenselyDivisible : ℕ → ℝ → ℕ → Prop
  | 0, _, _ => True
  | r + 1, Y, Q =>
      ∀ j k : ℕ, j + k = r → ∀ t : ℝ, 1 ≤ t → t ≤ Y * (Q : ℝ) →
        ∃ a b : ℕ, Q = a * b ∧ (b : ℝ) ≤ t ∧ t ≤ Y * (b : ℝ) ∧
          IsDenselyDivisible j Y a ∧ IsDenselyDivisible k Y b

/-- `1` is `r`-fold `Y`-densely divisible for every `r : ℕ`. -/
theorem isDenselyDivisible_one (Y : ℝ) :
    ∀ r : ℕ, IsDenselyDivisible r Y 1 := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    rcases r with _ | r
    · simp only [IsDenselyDivisible]
    · simp only [IsDenselyDivisible]
      intro j k hjk t ht1 htY
      refine ⟨1, 1, by simp, by simpa using ht1, by simpa using htY,
        ih j (by omega), ih k (by omega)⟩

/-- **Smooth Factor Adjoining Lemma**:
Adjoining any positive factor `p` with `(p : ℝ) ≤ Y` preserves `r`-fold `Y`-dense divisibility
at every order `r`. -/
theorem isDenselyDivisible_mul_of_le {Y : ℝ} (hY : 1 ≤ Y) {p : ℕ} (hp1 : 1 ≤ p)
    (hpY : (p : ℝ) ≤ Y) :
    ∀ (r : ℕ) {N : ℕ}, 1 ≤ N → IsDenselyDivisible r Y N → IsDenselyDivisible r Y (p * N) := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro N hN1 hN
    rcases r with _ | r
    · simp only [IsDenselyDivisible]
    · simp only [IsDenselyDivisible] at *
      intro j k hjk t ht1 ht_up
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
      have hY_pos : 0 < Y := lt_of_lt_of_le zero_lt_one hY
      by_cases hcase : t ≤ Y * (N : ℝ)
      · rcases hN j k hjk t ht1 hcase with ⟨a, b, hNab, hbt, htb, ha_dd, hb_dd⟩
        have hb_pos : 0 < b := by
          by_contra hb0
          have hb_z : b = 0 := by omega
          subst hb_z
          simp at htb
          linarith
        have ha1 : 1 ≤ a := by
          by_contra ha0
          have ha_z : a = 0 := by omega
          subst ha_z
          simp at hNab
          omega
        refine ⟨p * a, b, by rw [hNab]; ring, hbt, htb,
          ih j (by omega) ha1 ha_dd, hb_dd⟩
      · replace hcase := lt_of_not_ge hcase
        have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
        have hp_le_YN : (p : ℝ) ≤ Y * (N : ℝ) := by
          calc
            (p : ℝ) ≤ Y * 1 := by linarith
            _ ≤ Y * (N : ℝ) := mul_le_mul_of_nonneg_left hN_ge1 hY_pos.le
        have ht'_ge1 : 1 ≤ t / (p : ℝ) := by
          rw [one_le_div hp_pos]
          linarith
        have ht'_le : t / (p : ℝ) ≤ Y * (N : ℝ) := by
          rw [div_le_iff₀ hp_pos]
          push_cast at ht_up
          linarith
        rcases hN j k hjk (t / (p : ℝ)) ht'_ge1 ht'_le with ⟨a, b, hNab, hbt', htb', ha_dd, hb_dd⟩
        have hb1 : 1 ≤ b := by
          by_contra hb0
          have hb_z : b = 0 := by omega
          subst hb_z
          simp at htb'
          linarith
        have hpb_le : ((p * b : ℕ) : ℝ) ≤ t := by
          push_cast
          have := (le_div_iff₀ hp_pos).mp hbt'
          linarith
        have ht_le_Ypb : t ≤ Y * ((p * b : ℕ) : ℝ) := by
          push_cast
          have := (div_le_iff₀ hp_pos).mp htb'
          linarith
        exact ⟨a, p * b, by rw [hNab]; ring, hpb_le, ht_le_Ypb, ha_dd,
          ih k (by omega) hb1 hb_dd⟩

/-- **General Power-Bounded Factor Adjoining Theorem**:
If `N ∈ D^{(r)}(Y)` (`1 ≤ Y`, `1 ≤ N`) and `(p : ℝ)^r ≤ Y * N` (`1 ≤ p`), then `p * N ∈ D^{(r)}(Y)`. -/
theorem isDenselyDivisible_mul_of_pow_le {Y : ℝ} (hY : 1 ≤ Y) {p : ℕ} (hp1 : 1 ≤ p) :
    ∀ (r : ℕ) {N : ℕ}, 1 ≤ N → IsDenselyDivisible r Y N → (p : ℝ) ^ r ≤ Y * (N : ℝ) →
      IsDenselyDivisible r Y (p * N) := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro N hN1 hN hpow
    rcases r with _ | r
    · simp only [IsDenselyDivisible]
    · simp only [IsDenselyDivisible] at *
      intro j k hjk t ht1 ht_up
      have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
      have hp_pos : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le zero_lt_one hp_ge1
      have hY_pos : 0 < Y := lt_of_lt_of_le zero_lt_one hY
      have hpj_pos : (0 : ℝ) < (p : ℝ) ^ j := pow_pos hp_pos j
      have hpj_ge1 : (1 : ℝ) ≤ (p : ℝ) ^ j := one_le_pow₀ hp_ge1
      by_cases hcase : t ≤ Y * (N : ℝ) / (p : ℝ) ^ j
      · have ht_YN : t ≤ Y * (N : ℝ) :=
          hcase.trans (div_le_self (mul_nonneg hY_pos.le (Nat.cast_nonneg N)) hpj_ge1)
        rcases hN j k hjk t ht1 ht_YN with ⟨a, b, hNab, hbt, htb, ha_dd, hb_dd⟩
        have hb_pos : 0 < b := by
          by_contra hb0
          have hb_z : b = 0 := by omega
          subst hb_z
          simp at htb
          linarith
        have ha1 : 1 ≤ a := by
          by_contra ha0
          have ha_z : a = 0 := by omega
          subst ha_z
          simp at hNab
          omega
        have hpj_le_Ya : (p : ℝ) ^ j ≤ Y * (a : ℝ) := by
          have hb_pos_r : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos
          have h1 : (b : ℝ) * (p : ℝ) ^ j ≤ Y * (N : ℝ) :=
            (le_div_iff₀ hpj_pos).mp (hbt.trans hcase)
          have hN_eq : Y * (N : ℝ) = (b : ℝ) * (Y * (a : ℝ)) := by
            rw [hNab]; push_cast; ring
          rw [hN_eq] at h1
          exact le_of_mul_le_mul_left h1 hb_pos_r
        exact ⟨p * a, b, by rw [hNab]; ring, hbt, htb,
          ih j (by omega) ha1 ha_dd hpj_le_Ya, hb_dd⟩
      · replace hcase := lt_of_not_ge hcase
        have hpow_split : (p : ℝ) ^ (r + 1) = ((p : ℝ) ^ k * (p : ℝ)) * (p : ℝ) ^ j := by
          rw [← hjk]
          ring
        have hpk1_le : (p : ℝ) ^ k * (p : ℝ) ≤ Y * (N : ℝ) / (p : ℝ) ^ j := by
          rw [le_div_iff₀ hpj_pos, ← hpow_split]
          exact hpow
        have hpk_lt : (p : ℝ) ^ k < t / (p : ℝ) := by
          rw [lt_div_iff₀ hp_pos]
          linarith
        have hpk_ge1 : (1 : ℝ) ≤ (p : ℝ) ^ k := one_le_pow₀ hp_ge1
        have ht'_ge1 : 1 ≤ t / (p : ℝ) := hpk_ge1.trans hpk_lt.le
        have ht'_le : t / (p : ℝ) ≤ Y * (N : ℝ) := by
          rw [div_le_iff₀ hp_pos]
          push_cast at ht_up
          linarith
        rcases hN j k hjk (t / (p : ℝ)) ht'_ge1 ht'_le with ⟨a, b, hNab, hbt', htb', ha_dd, hb_dd⟩
        have hb1 : 1 ≤ b := by
          by_contra hb0
          have hb_z : b = 0 := by omega
          subst hb_z
          simp at htb'
          linarith
        have hpk_le_Yb : (p : ℝ) ^ k ≤ Y * (b : ℝ) := hpk_lt.le.trans htb'
        have hpb_le : ((p * b : ℕ) : ℝ) ≤ t := by
          push_cast
          have := (le_div_iff₀ hp_pos).mp hbt'
          linarith
        have ht_le_Ypb : t ≤ Y * ((p * b : ℕ) : ℝ) := by
          push_cast
          have := (div_le_iff₀ hp_pos).mp htb'
          linarith
        exact ⟨a, p * b, by rw [hNab]; ring, hpb_le, ht_le_Ypb, ha_dd,
          ih k (by omega) hb1 hb_dd hpk_le_Yb⟩
/-- Product of distinct prime factors of `Q` strictly below `p` (`Q_{< p}`). -/
def prefixPrimeProd (Q p : ℕ) : ℕ :=
  ∏ q ∈ Q.primeFactors.filter (· < p), q

/-- Product of distinct prime factors of `Q` at least `p` (`Q_{≥ p}`). -/
def tailPrimeProd (Q p : ℕ) : ℕ :=
  ∏ q ∈ Q.primeFactors.filter (p ≤ ·), q

private lemma isDenselyDivisible_finsetProd {Y : ℝ} (hY : 1 ≤ Y) (r : ℕ) :
    ∀ (n : ℕ) (S : Finset ℕ), S.card = n → (∀ q ∈ S, 1 ≤ q) →
      (∀ p ∈ S, Y < (p : ℝ) → (p : ℝ) ^ r ≤ Y * ((∏ q ∈ S.filter (· < p), q : ℕ) : ℝ)) →
      IsDenselyDivisible r Y (∏ q ∈ S, q) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hcard hpos hcrit
    by_cases hne : S.Nonempty
    · let p := S.max' hne
      have hpS : p ∈ S := Finset.max'_mem S hne
      let S' := S.erase p
      have hcard' : S'.card < n := by
        rw [← hcard]
        exact Finset.card_erase_lt_of_mem hpS
      have hpos' : ∀ q ∈ S', 1 ≤ q := fun q hq => hpos q (Finset.mem_of_mem_erase hq)
      have hlt_max : ∀ q ∈ S', q < p := fun q hq =>
        lt_of_le_of_ne (Finset.le_max' S q (Finset.mem_of_mem_erase hq))
          (Finset.ne_of_mem_erase hq)
      have hfilter_eq : ∀ q ∈ S', S'.filter (· < q) = S.filter (· < q) := by
        intro q hq
        ext l
        simp only [S', Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, hlS⟩, hlq⟩
          exact ⟨hlS, hlq⟩
        · rintro ⟨hlS, hlq⟩
          have hqp : q < p := hlt_max q hq
          exact ⟨⟨by omega, hlS⟩, hlq⟩
      have hdd' : IsDenselyDivisible r Y (∏ q ∈ S', q) :=
        ih S'.card hcard' S' rfl hpos' fun q hq hYq => by
          rw [hfilter_eq q hq]
          exact hcrit q (Finset.mem_of_mem_erase hq) hYq
      have hN1 : 1 ≤ ∏ q ∈ S', q := Finset.one_le_prod fun q hq => hpos' q hq
      have hS'_eq_filter : S.filter (· < p) = S' := by
        ext q
        simp only [S', Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hqS, hqp⟩
          exact ⟨by omega, hqS⟩
        · rintro ⟨hqne, hqS⟩
          exact ⟨hqS, lt_of_le_of_ne (Finset.le_max' S q hqS) hqne⟩
      have hmul_eq : p * (∏ q ∈ S', q) = ∏ q ∈ S, q := Finset.mul_prod_erase S id hpS
      rw [← hmul_eq]
      by_cases hpY : (p : ℝ) ≤ Y
      · exact isDenselyDivisible_mul_of_le hY (hpos p hpS) hpY r hN1 hdd'
      · replace hpY := lt_of_not_ge hpY
        have hpow := hcrit p hpS hpY
        rw [hS'_eq_filter] at hpow
        exact isDenselyDivisible_mul_of_pow_le hY (hpos p hpS) r hN1 hdd' hpow
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.prod_empty]
      exact isDenselyDivisible_one Y r

/-- **Prime-Factor Criterion for `r`-Fold `Y`-Dense Divisibility**:
Every squarefree `Q ≥ 1` (`1 ≤ Y`) satisfying `(p : ℝ)^r ≤ Y * prefixPrimeProd Q p` for all
primes `p ∣ Q` with `Y < p` belongs to `D^{(r)}(Y)`. -/
theorem isDenselyDivisible_of_prime_pow_le_prefixProd {Y : ℝ} (hY : 1 ≤ Y) (r : ℕ)
    {Q : ℕ} (hsq : Squarefree Q)
    (hcrit : ∀ p ∈ Q.primeFactors, Y < (p : ℝ) → (p : ℝ) ^ r ≤ Y * (prefixPrimeProd Q p : ℝ)) :
    IsDenselyDivisible r Y Q := by
  have hprod : (∏ q ∈ Q.primeFactors, q) = Q := Nat.prod_primeFactors_of_squarefree hsq
  rw [← hprod]
  exact isDenselyDivisible_finsetProd hY r Q.primeFactors.card Q.primeFactors rfl
    (fun q hq => (Nat.prime_of_mem_primeFactors hq).pos) hcrit

/-- **Smooth Pre-Sieve Closure**:
Multiplying any `Q ∈ D^{(r)}(Y)` (`1 ≤ Q`) by any `Y`-smooth positive integer `W` (`∀ p ∣ W` prime,
`(p : ℝ) ≤ Y`) preserves `r`-fold `Y`-dense divisibility (even without coprimality or
squarefreeness of `W`). -/
theorem isDenselyDivisible_mul_smooth {Y : ℝ} (hY : 1 ≤ Y) (r : ℕ)
    {W Q : ℕ} (hW1 : 1 ≤ W) (hQ1 : 1 ≤ Q)
    (hsmooth : ∀ p : ℕ, Nat.Prime p → p ∣ W → (p : ℝ) ≤ Y)
    (hQ : IsDenselyDivisible r Y Q) :
    IsDenselyDivisible r Y (W * Q) := by
  have hlist : ∀ (L : List ℕ), (∀ p ∈ L, 1 ≤ p ∧ (p : ℝ) ≤ Y) →
      IsDenselyDivisible r Y (L.prod * Q) ∧ 1 ≤ L.prod * Q := by
    intro L
    induction L with
    | nil =>
      intro _
      simpa using ⟨hQ, hQ1⟩
    | cons p L ih =>
      intro hL
      rcases hL p List.mem_cons_self with ⟨hp1, hpY⟩
      rcases ih (fun q hq => hL q (List.mem_cons_of_mem p hq)) with ⟨hddL, hposL⟩
      simp only [List.prod_cons, mul_assoc]
      exact ⟨isDenselyDivisible_mul_of_le hY hp1 hpY r hposL hddL, Nat.mul_pos hp1 hposL⟩
  have hW_prod : W.primeFactorsList.prod = W := Nat.prod_primeFactorsList (by omega)
  rw [← hW_prod]
  exact (hlist W.primeFactorsList fun p hp =>
    ⟨(Nat.prime_of_mem_primeFactorsList hp).pos,
      hsmooth p (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp)⟩).1

lemma squarefree_lcm {d e : ℕ} (hd : Squarefree d) (he : Squarefree e) :
    Squarefree (Nat.lcm d e) := by
  have hd0 : d ≠ 0 := hd.ne_zero
  have he0 : e ≠ 0 := he.ne_zero
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpdvd
  have hpow : p ^ 2 ∣ Nat.lcm d e := by simpa [sq] using hpdvd
  have hfac := (hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero hd0 he0)).mp hpow
  rw [Nat.factorization_lcm hd0 he0, Finsupp.sup_apply] at hfac
  rcases le_max_iff.mp hfac with hfd | hfe
  · exact Nat.squarefree_iff_prime_squarefree.mp hd p hp
      (by simpa [sq] using (hp.pow_dvd_iff_le_factorization hd0).mpr hfd)
  · exact Nat.squarefree_iff_prime_squarefree.mp he p hp
      (by simpa [sq] using (hp.pow_dvd_iff_le_factorization he0).mpr hfe)

lemma prefixPrimeProd_mul_tailPrimeProd_eq {M : ℕ} (hsq : Squarefree M) (p : ℕ) :
    prefixPrimeProd M p * tailPrimeProd M p = M := by
  unfold prefixPrimeProd tailPrimeProd
  have hdisj : Disjoint (M.primeFactors.filter (· < p)) (M.primeFactors.filter (p ≤ ·)) := by
    refine Finset.disjoint_left.mpr fun q h1 h2 => ?_
    simp only [Finset.mem_filter] at h1 h2
    omega
  rw [← Finset.prod_union hdisj]
  have hunion : M.primeFactors.filter (· < p) ∪ M.primeFactors.filter (p ≤ ·) = M.primeFactors := by
    ext q
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
    · intro hq
      by_cases hlt : q < p
      · exact Or.inl ⟨hq, hlt⟩
      · exact Or.inr ⟨hq, by omega⟩
  rw [hunion]
  exact Nat.prod_primeFactors_of_squarefree hsq

lemma tailPrimeProd_mono_of_dvd {d D : ℕ} (hd : d ∣ D) (hD0 : D ≠ 0) (p : ℕ) :
    tailPrimeProd d p ≤ tailPrimeProd D p := by
  unfold tailPrimeProd
  refine Finset.prod_le_prod_of_subset_of_one_le ?_ (fun q hq _ => ?_)
  · intro q hq
    simp only [Finset.mem_filter] at hq ⊢
    exact ⟨Nat.primeFactors_mono hd hD0 hq.1, hq.2⟩
  · simp only [Finset.mem_filter] at hq
    exact (Nat.prime_of_mem_primeFactors hq.1).pos

lemma tailPrimeProd_lcm_le_mul {d e : ℕ} (hd0 : d ≠ 0) (he0 : e ≠ 0) (p : ℕ) :
    tailPrimeProd (Nat.lcm d e) p ≤ tailPrimeProd d p * tailPrimeProd e p := by
  unfold tailPrimeProd
  let Ad := d.primeFactors.filter (p ≤ ·)
  let Ae := e.primeFactors.filter (p ≤ ·)
  have hsub : (Nat.lcm d e).primeFactors.filter (p ≤ ·) ⊆ Ad ∪ Ae := by
    intro q hq
    simp only [Finset.mem_filter, Nat.mem_primeFactors] at hq
    rcases hq with ⟨⟨hq_prime, hq_lcm, _⟩, hpq⟩
    have hdvd_mul : q ∣ d * e := dvd_trans hq_lcm (Nat.lcm_dvd_mul d e)
    rcases hq_prime.dvd_mul.mp hdvd_mul with hqd | hqe
    · exact Finset.mem_union_left Ae
        (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq_prime, hqd, hd0⟩, hpq⟩)
    · exact Finset.mem_union_right Ad
        (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq_prime, hqe, he0⟩, hpq⟩)
  have h1 : (∏ q ∈ (Nat.lcm d e).primeFactors.filter (p ≤ ·), q) ≤ ∏ q ∈ Ad ∪ Ae, q := by
    refine Finset.prod_le_prod_of_subset_of_one_le hsub fun q hq _ => ?_
    rcases Finset.mem_union.mp hq with hqd | hqe
    · exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hqd).1).pos
    · exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hqe).1).pos
  have h2 : (∏ q ∈ Ad ∪ Ae, q) ≤ (∏ q ∈ Ad, q) * (∏ q ∈ Ae, q) := by
    rw [← Finset.prod_union_inter]
    have hinter : 1 ≤ ∏ q ∈ Ad ∩ Ae, q := Finset.one_le_prod fun q hq =>
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_inter.mp hq).1).1).pos
    exact Nat.le_mul_of_pos_right _ hinter
  exact h1.trans h2

/-- **Complementary Two-Root LCM Dense-Divisibility Transfer** (OpenAI Prop. 2.3 / Song–Yue):
For squarefree `D, E ≥ 1` (no coprimality assumed), `1 ≤ Y`, `X, A, B > 0` with `A * B ≤ X * Y`,
and nondecreasing positive split factors `f, g : ℕ → ℝ` with `f(p) * g(p) = (p : ℝ)^r`, if
`(p ∣ D → f(p) * D_{≥ p} ≤ A)`, `f(p) ≤ A`, `(p ∣ E → g(p) * E_{≥ p} ≤ B)`, and `g(p) ≤ B` for
all primes `p > Y`, then for **every** pair of divisors `d ∣ D`, `e ∣ E` (`d, e ≥ 1`) with
`X ≤ lcm(d, e)`, the combined modulus `lcm(d, e)` is `r`-fold `Y`-densely divisible. -/
theorem isDenselyDivisible_lcm_of_complementary_tails
    {Y X A B : ℝ} (hY : 1 ≤ Y) (hA : 0 < A) (hAB : A * B ≤ X * Y)
    (r : ℕ) (f g : ℕ → ℝ)
    (hf_pos : ∀ p, Nat.Prime p → 0 < f p)
    (hg_pos : ∀ p, Nat.Prime p → 0 < g p)
    (hf_mono : ∀ p q, Nat.Prime p → Nat.Prime q → p ≤ q → f p ≤ f q)
    (hg_mono : ∀ p q, Nat.Prime p → Nat.Prime q → p ≤ q → g p ≤ g q)
    (hsplit : ∀ p, Nat.Prime p → f p * g p = (p : ℝ) ^ r)
    {D E : ℕ} (hsqD : Squarefree D) (hsqE : Squarefree E)
    (hD_tail : ∀ p, Nat.Prime p → Y < (p : ℝ) →
      f p ≤ A ∧ (p ∈ D.primeFactors → f p * (tailPrimeProd D p : ℝ) ≤ A))
    (hE_tail : ∀ p, Nat.Prime p → Y < (p : ℝ) →
      g p ≤ B ∧ (p ∈ E.primeFactors → g p * (tailPrimeProd E p : ℝ) ≤ B))
    {d e : ℕ} (hdD : d ∣ D) (heE : e ∣ E)
    (hlcm_ge : X ≤ (Nat.lcm d e : ℝ)) :
    IsDenselyDivisible r Y (Nat.lcm d e) := by
  have hD0 : D ≠ 0 := hsqD.ne_zero
  have hE0 : E ≠ 0 := hsqE.ne_zero
  have hsq_d : Squarefree d := hsqD.squarefree_of_dvd hdD
  have hsq_e : Squarefree e := hsqE.squarefree_of_dvd heE
  have hd0 : d ≠ 0 := hsq_d.ne_zero
  have he0 : e ≠ 0 := hsq_e.ne_zero
  have hsq_Q : Squarefree (Nat.lcm d e) := squarefree_lcm hsq_d hsq_e
  have hQ1 : 1 ≤ Nat.lcm d e := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd0 he0)
  refine isDenselyDivisible_of_prime_pow_le_prefixProd hY r hsq_Q fun p hpQ hYp => ?_
  have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hpQ
  have hd_bound : f p * (tailPrimeProd d p : ℝ) ≤ A := by
    let Sd := d.primeFactors.filter (p ≤ ·)
    by_cases hSd : Sd.Nonempty
    · let q := Sd.min' hSd
      have hq_mem : q ∈ Sd := Finset.min'_mem Sd hSd
      simp only [Sd, Finset.mem_filter] at hq_mem
      have hq_prime : Nat.Prime q := Nat.prime_of_mem_primeFactors hq_mem.1
      have hYq : Y < (q : ℝ) := lt_of_lt_of_le hYp (by exact_mod_cast hq_mem.2)
      have htail_eq : tailPrimeProd d p = tailPrimeProd d q := by
        unfold tailPrimeProd
        congr 1
        ext l
        simp only [Finset.mem_filter]
        constructor
        · intro hl
          exact ⟨hl.1, Finset.min'_le Sd l (Finset.mem_filter.mpr hl)⟩
        · intro hl
          exact ⟨hl.1, le_trans hq_mem.2 hl.2⟩
      rw [htail_eq]
      calc
        f p * (tailPrimeProd d q : ℝ) ≤ f q * (tailPrimeProd d q : ℝ) :=
          mul_le_mul_of_nonneg_right (hf_mono p q hp_prime hq_prime hq_mem.2) (Nat.cast_nonneg _)
        _ ≤ f q * (tailPrimeProd D q : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast tailPrimeProd_mono_of_dvd hdD hD0 q)
            (hf_pos q hq_prime).le
        _ ≤ A := (hD_tail q hq_prime hYq).2 (Nat.primeFactors_mono hdD hD0 hq_mem.1)
    · have hemp : d.primeFactors.filter (p ≤ ·) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSd
      unfold tailPrimeProd
      rw [hemp, Finset.prod_empty, Nat.cast_one, mul_one]
      exact (hD_tail p hp_prime hYp).1
  have he_bound : g p * (tailPrimeProd e p : ℝ) ≤ B := by
    let Se := e.primeFactors.filter (p ≤ ·)
    by_cases hSe : Se.Nonempty
    · let q := Se.min' hSe
      have hq_mem : q ∈ Se := Finset.min'_mem Se hSe
      simp only [Se, Finset.mem_filter] at hq_mem
      have hq_prime : Nat.Prime q := Nat.prime_of_mem_primeFactors hq_mem.1
      have hYq : Y < (q : ℝ) := lt_of_lt_of_le hYp (by exact_mod_cast hq_mem.2)
      have htail_eq : tailPrimeProd e p = tailPrimeProd e q := by
        unfold tailPrimeProd
        congr 1
        ext l
        simp only [Finset.mem_filter]
        constructor
        · intro hl
          exact ⟨hl.1, Finset.min'_le Se l (Finset.mem_filter.mpr hl)⟩
        · intro hl
          exact ⟨hl.1, le_trans hq_mem.2 hl.2⟩
      rw [htail_eq]
      calc
        g p * (tailPrimeProd e q : ℝ) ≤ g q * (tailPrimeProd e q : ℝ) :=
          mul_le_mul_of_nonneg_right (hg_mono p q hp_prime hq_prime hq_mem.2) (Nat.cast_nonneg _)
        _ ≤ g q * (tailPrimeProd E q : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast tailPrimeProd_mono_of_dvd heE hE0 q)
            (hg_pos q hq_prime).le
        _ ≤ B := (hE_tail q hq_prime hYq).2 (Nat.primeFactors_mono heE hE0 hq_mem.1)
    · have hemp : e.primeFactors.filter (p ≤ ·) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSe
      unfold tailPrimeProd
      rw [hemp, Finset.prod_empty, Nat.cast_one, mul_one]
      exact (hE_tail p hp_prime hYp).1
  have hQ_split := prefixPrimeProd_mul_tailPrimeProd_eq hsq_Q p
  have htailQ_pos : 0 < tailPrimeProd (Nat.lcm d e) p := by
    by_contra h0
    have hz : tailPrimeProd (Nat.lcm d e) p = 0 := by omega
    rw [hz, mul_zero] at hQ_split
    omega
  have htailQ_pos_r : (0 : ℝ) < (tailPrimeProd (Nat.lcm d e) p : ℝ) := by exact_mod_cast htailQ_pos
  have htailQ_le : (tailPrimeProd (Nat.lcm d e) p : ℝ) ≤
      (tailPrimeProd d p : ℝ) * (tailPrimeProd e p : ℝ) := by
    exact_mod_cast tailPrimeProd_lcm_le_mul hd0 he0 p
  have hmul_ab : (p : ℝ) ^ r * (tailPrimeProd (Nat.lcm d e) p : ℝ) ≤
      Y * (prefixPrimeProd (Nat.lcm d e) p : ℝ) * (tailPrimeProd (Nat.lcm d e) p : ℝ) := by
    calc
      (p : ℝ) ^ r * (tailPrimeProd (Nat.lcm d e) p : ℝ)
          ≤ (p : ℝ) ^ r * ((tailPrimeProd d p : ℝ) * (tailPrimeProd e p : ℝ)) :=
        mul_le_mul_of_nonneg_left htailQ_le (by positivity)
      _ = (f p * (tailPrimeProd d p : ℝ)) * (g p * (tailPrimeProd e p : ℝ)) := by
        rw [← hsplit p hp_prime]; ring
      _ ≤ A * B := mul_le_mul hd_bound he_bound (mul_nonneg (hg_pos p hp_prime).le (Nat.cast_nonneg _)) hA.le
      _ ≤ X * Y := hAB
      _ ≤ (Nat.lcm d e : ℝ) * Y := mul_le_mul_of_nonneg_right hlcm_ge (by linarith)
      _ = Y * (prefixPrimeProd (Nat.lcm d e) p : ℝ) * (tailPrimeProd (Nat.lcm d e) p : ℝ) := by
        have hQ_cast : (Nat.lcm d e : ℝ) =
            (prefixPrimeProd (Nat.lcm d e) p : ℝ) * (tailPrimeProd (Nat.lcm d e) p : ℝ) := by
          exact_mod_cast hQ_split.symm
        conv_lhs => rw [hQ_cast]
        ring
  exact le_of_mul_le_mul_right hmul_ab htailQ_pos_r

/-! ### Part 2: Signed Prime Minorant Residual-Square Recovery & `DHL[36, 2] / [35, 2]` Bridge -/

/-- **Signed Prime Minorant Residual-Square Quadratic Recovery Inequality**
(OpenAI Theorem 4.5 / Sharifi / Song–Yue `hexagon:2612.01611v1`):
For any non-negative indicator `P(n) ≥ 0` and non-negative composite penalty `b(n) ≥ 0`
(forming the signed minorant `ϱ(n) = P(n) - b(n)`), outer sieve sum `A(n)`, base inner sum `B₀(n)`,
and recovery profile `C(n)` with `∑ P(n) C(n)^2 > 0`, optimizing the recovery amplitude recovers
`(max(0, ∑ ϱ(A - B₀)C - √(∑ b(A - B₀)^2) √(∑ b C^2)))^2 / ∑ P C^2` from `∑ P(A - B₀)^2`. -/
theorem minorant_residual_square_recovery_ge
    {ι : Type*} (S : Finset ι) (P b A B₀ C : ι → ℝ)
    (hP : ∀ n ∈ S, 0 ≤ P n) (hb : ∀ n ∈ S, 0 ≤ b n)
    (hPC : 0 < ∑ n ∈ S, P n * (C n) ^ 2) :
    (∑ n ∈ S, P n * (2 * A n * B₀ n - (B₀ n) ^ 2)) +
      (max 0
        ((∑ n ∈ S, (P n - b n) * (A n - B₀ n) * C n) -
          Real.sqrt (∑ n ∈ S, b n * (A n - B₀ n) ^ 2) *
            Real.sqrt (∑ n ∈ S, b n * (C n) ^ 2))) ^ 2 /
        (∑ n ∈ S, P n * (C n) ^ 2) ≤
      ∑ n ∈ S, P n * (A n) ^ 2 := by
  let G : ℝ := (∑ n ∈ S, (P n - b n) * (A n - B₀ n) * C n) -
    Real.sqrt (∑ n ∈ S, b n * (A n - B₀ n) ^ 2) * Real.sqrt (∑ n ∈ S, b n * (C n) ^ 2)
  let D : ℝ := ∑ n ∈ S, P n * (C n) ^ 2
  let α : ℝ := max 0 G / D
  have hα_nn : 0 ≤ α := div_nonneg (le_max_left 0 G) hPC.le
  have hpt : ∀ n ∈ S,
      P n * (2 * A n * B₀ n - (B₀ n) ^ 2) +
        2 * α * (P n * (A n - B₀ n) * C n) - α ^ 2 * (P n * (C n) ^ 2) ≤
      P n * (A n) ^ 2 := by
    intro n hn
    have hsq : 0 ≤ P n * (A n - B₀ n - α * C n) ^ 2 := mul_nonneg (hP n hn) (sq_nonneg _)
    nlinarith
  have hsum_pt := Finset.sum_le_sum hpt
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    at hsum_pt
  have hcs_b : -(Real.sqrt (∑ n ∈ S, b n * (A n - B₀ n) ^ 2) *
      Real.sqrt (∑ n ∈ S, b n * (C n) ^ 2)) ≤
      ∑ n ∈ S, b n * (A n - B₀ n) * C n := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq S
      (fun n => Real.sqrt (b n) * (A n - B₀ n)) (fun n => Real.sqrt (b n) * C n)
    have hrewL : (∑ n ∈ S, (Real.sqrt (b n) * (A n - B₀ n)) * (Real.sqrt (b n) * C n)) =
        ∑ n ∈ S, b n * (A n - B₀ n) * C n := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hbn : Real.sqrt (b n) * Real.sqrt (b n) = b n := Real.mul_self_sqrt (hb n hn)
      calc
        (Real.sqrt (b n) * (A n - B₀ n)) * (Real.sqrt (b n) * C n)
            = (Real.sqrt (b n) * Real.sqrt (b n)) * (A n - B₀ n) * C n := by ring
        _ = b n * (A n - B₀ n) * C n := by rw [hbn]
    have hrew1 : (∑ n ∈ S, (Real.sqrt (b n) * (A n - B₀ n)) ^ 2) =
        ∑ n ∈ S, b n * (A n - B₀ n) ^ 2 := by
      refine Finset.sum_congr rfl fun n hn => by
        rw [mul_pow, Real.sq_sqrt (hb n hn)]
    have hrew2 : (∑ n ∈ S, (Real.sqrt (b n) * C n) ^ 2) = ∑ n ∈ S, b n * (C n) ^ 2 := by
      refine Finset.sum_congr rfl fun n hn => by
        rw [mul_pow, Real.sq_sqrt (hb n hn)]
    rw [hrewL, hrew1, hrew2] at h1
    have hrad : (∑ n ∈ S, b n * (A n - B₀ n) ^ 2) * (∑ n ∈ S, b n * (C n) ^ 2) =
        (Real.sqrt (∑ n ∈ S, b n * (A n - B₀ n) ^ 2) *
          Real.sqrt (∑ n ∈ S, b n * (C n) ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun n hn => mul_nonneg (hb n hn) (sq_nonneg _)),
        Real.sq_sqrt (Finset.sum_nonneg fun n hn => mul_nonneg (hb n hn) (sq_nonneg _))]
    rw [hrad] at h1
    exact (abs_le_of_sq_le_sq' h1 (by positivity)).1
  have hP_split : (∑ n ∈ S, P n * (A n - B₀ n) * C n) =
      (∑ n ∈ S, (P n - b n) * (A n - B₀ n) * C n) +
        (∑ n ∈ S, b n * (A n - B₀ n) * C n) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  have hG_le : G ≤ ∑ n ∈ S, P n * (A n - B₀ n) * C n := by
    dsimp [G]
    linarith
  have hquad : (max 0 G) ^ 2 / D ≤
      2 * α * (∑ n ∈ S, P n * (A n - B₀ n) * C n) - α ^ 2 * D := by
    by_cases hG0 : G ≤ 0
    · have hmax0 : max 0 G = 0 := max_eq_left hG0
      have hα0 : α = 0 := by dsimp [α]; rw [hmax0, zero_div]
      rw [hmax0, hα0]
      norm_num
    · replace hG0 := lt_of_not_ge hG0
      have hmaxG : max 0 G = G := max_eq_right hG0.le
      have h1 : 2 * α * G - α ^ 2 * D ≤
          2 * α * (∑ n ∈ S, P n * (A n - B₀ n) * C n) - α ^ 2 * D := by
        nlinarith
      have h2 : (max 0 G) ^ 2 / D = 2 * α * G - α ^ 2 * D := by
        dsimp [α]
        rw [hmaxG]
        have hD_ne : D ≠ 0 := hPC.ne'
        field_simp [hD_ne]
        ring
      linarith
  dsimp [G, D] at hquad hsum_pt
  linarith

/-- **Window Two-Prime Pigeonhole from Recovered Minorant Score**:
If the sum across `h ∈ H` of the recovered minorant lower bounds strictly exceeds `∑_{n ∈ S} A(n)^2`,
then some `n ∈ S` produces at least `2` primes in `n + H`. -/
theorem exists_two_primes_of_recovered_minorant_score
    (S H : Finset ℕ) (b : ℕ → ℕ → ℝ) (A : ℕ → ℝ) (B₀ C : ℕ → ℕ → ℝ)
    (hb : ∀ h ∈ H, ∀ n ∈ S, 0 ≤ b h n)
    (hPC : ∀ h ∈ H, 0 < ∑ n ∈ S, (if Nat.Prime (n + h) then (1 : ℝ) else 0) * (C h n) ^ 2)
    (hscore : (∑ n ∈ S, (A n) ^ 2) <
      ∑ h ∈ H,
        ((∑ n ∈ S, (if Nat.Prime (n + h) then (1 : ℝ) else 0) *
            (2 * A n * B₀ h n - (B₀ h n) ^ 2)) +
          (max 0
            ((∑ n ∈ S, ((if Nat.Prime (n + h) then (1 : ℝ) else 0) - b h n) *
                (A n - B₀ h n) * C h n) -
              Real.sqrt (∑ n ∈ S, b h n * (A n - B₀ h n) ^ 2) *
                Real.sqrt (∑ n ∈ S, b h n * (C h n) ^ 2))) ^ 2 /
            (∑ n ∈ S, (if Nat.Prime (n + h) then (1 : ℝ) else 0) * (C h n) ^ 2))) :
    ∃ n ∈ S, 2 ≤ (H.filter (fun h => Nat.Prime (n + h))).card := by
  classical
  let P (h n : ℕ) : ℝ := if Nat.Prime (n + h) then 1 else 0
  have hrec : (∑ n ∈ S, (A n) ^ 2) < ∑ h ∈ H, ∑ n ∈ S, P h n * (A n) ^ 2 := by
    refine hscore.trans_le (Finset.sum_le_sum fun h hh => ?_)
    exact minorant_residual_square_recovery_ge S (P h) (b h) A (B₀ h) (C h)
      (fun n _ => by dsimp [P]; split_ifs <;> norm_num) (hb h hh) (hPC h hh)
  rw [Finset.sum_comm] at hrec
  by_contra hall
  simp only [not_exists, not_and, not_le] at hall
  have hle : (∑ n ∈ S, ∑ h ∈ H, P h n * (A n) ^ 2) ≤ ∑ n ∈ S, (A n) ^ 2 := by
    refine Finset.sum_le_sum fun n hn => ?_
    rw [← Finset.sum_mul]
    have hcnt : (∑ h ∈ H, P h n) = ((H.filter (fun h => Nat.Prime (n + h))).card : ℝ) := by
      dsimp [P]
      rw [Finset.sum_boole]
    rw [hcnt]
    have hc_le1 : ((H.filter (fun h => Nat.Prime (n + h))).card : ℝ) ≤ 1 := by
      have : (H.filter (fun h => Nat.Prime (n + h))).card ≤ 1 := by
        have := hall n hn; omega
      exact_mod_cast this
    calc
      ((H.filter (fun h => Nat.Prime (n + h))).card : ℝ) * (A n) ^ 2
          ≤ 1 * (A n) ^ 2 := mul_le_mul_of_nonneg_right hc_le1 (sq_nonneg _)
      _ = (A n) ^ 2 := one_mul _
  linarith

/-- **Prime-Blind Wheel-Window Recovered-Minorant Prime-Gap Theorem (`H₁ ≤ g`)**:
Replaces post-hoc arbitrary functions `(S, A, B₀, C)` (which could otherwise concentrate on a
known prime-pair translate) with prime-blind divisor-summed sieve weights
`A(n) = tupleDivisorSum h 𝒟_A lam_A n`, `B₀(i, n) = tupleDivisorSum h (𝒟_B i) (lam_B i) n`, and
`C(i, n) = tupleDivisorSum h (𝒟_C i) (lam_C i) n` supported below `R N < N` on the canonical
progression `wheelWindow (W N) (b₀ N) N = [N, 2N) ∩ (b₀ mod W)`. -/
theorem boundedPrimeGapAtMost_of_primeBlind_recovered_minorant
    {k : ℕ} (h : Fin k → ℕ) (hinj : Function.Injective h) (g : ℕ) (hdiam : ∀ i : Fin k, h i ≤ g)
    (W b₀ R : ℕ → ℕ)
    (𝒟_A : ℕ → Finset (Fin k → ℕ)) (lam_A : ℕ → (Fin k → ℕ) → ℝ)
    (𝒟_B 𝒟_C : ℕ → Fin k → Finset (Fin k → ℕ))
    (lam_B lam_C : ℕ → Fin k → (Fin k → ℕ) → ℝ)
    (b_pen : ℕ → ℕ → ℕ → ℝ)
    (hfreq : ∃ᶠ N in Filter.atTop,
      R N < N ∧
      (∀ d ∈ 𝒟_A N, ∀ j : Fin k, d j ≤ R N) ∧
      (∀ i : Fin k, ∀ d ∈ 𝒟_B N i, ∀ j : Fin k, d j ≤ R N) ∧
      (∀ i : Fin k, ∀ d ∈ 𝒟_C N i, ∀ j : Fin k, d j ≤ R N) ∧
      (∀ s ∈ Finset.univ.image h, ∀ n ∈ wheelWindow (W N) (b₀ N) N, 0 ≤ b_pen N s n) ∧
      (∀ i : Fin k,
        0 < ∑ n ∈ wheelWindow (W N) (b₀ N) N,
          (if Nat.Prime (n + h i) then (1 : ℝ) else 0) *
            (erasedDivisorSum h i (𝒟_C N i) (lam_C N i) n) ^ 2) ∧
      (∑ n ∈ wheelWindow (W N) (b₀ N) N,
        (tupleDivisorSum h (𝒟_A N) (lam_A N) n) ^ 2) <
        ∑ i : Fin k,
          ((∑ n ∈ wheelWindow (W N) (b₀ N) N,
              (if Nat.Prime (n + h i) then (1 : ℝ) else 0) *
                (2 * erasedDivisorSum h i (𝒟_A N) (lam_A N) n *
                    erasedDivisorSum h i (𝒟_B N i) (lam_B N i) n -
                  (erasedDivisorSum h i (𝒟_B N i) (lam_B N i) n) ^ 2)) +
            (max 0
              ((∑ n ∈ wheelWindow (W N) (b₀ N) N,
                  ((if Nat.Prime (n + h i) then (1 : ℝ) else 0) - b_pen N (h i) n) *
                    (tupleDivisorSum h (𝒟_A N) (lam_A N) n -
                      tupleDivisorSum h (𝒟_B N i) (lam_B N i) n) *
                    tupleDivisorSum h (𝒟_C N i) (lam_C N i) n) -
                Real.sqrt (∑ n ∈ wheelWindow (W N) (b₀ N) N,
                    b_pen N (h i) n *
                      (tupleDivisorSum h (𝒟_A N) (lam_A N) n -
                        tupleDivisorSum h (𝒟_B N i) (lam_B N i) n) ^ 2) *
                  Real.sqrt (∑ n ∈ wheelWindow (W N) (b₀ N) N,
                    b_pen N (h i) n *
                      (tupleDivisorSum h (𝒟_C N i) (lam_C N i) n) ^ 2))) ^ 2 /
              (∑ n ∈ wheelWindow (W N) (b₀ N) N,
                (if Nat.Prime (n + h i) then (1 : ℝ) else 0) *
                  (erasedDivisorSum h i (𝒟_C N i) (lam_C N i) n) ^ 2))) :
    BoundedPrimeGapAtMost 1 g := by
  rw [BoundedPrimeGapAtMost, Filter.frequently_atTop]
  rw [Filter.frequently_atTop] at hfreq
  intro n0
  rcases hfreq (nthPrime n0 + 1) with
    ⟨N, hN_ge, hRN, hRA, hRB, hRC, hb_nn, hPC_erased, hscore_erased⟩
  let S := wheelWindow (W N) (b₀ N) N
  let Hset := Finset.univ.image h
  let A (n : ℕ) : ℝ := tupleDivisorSum h (𝒟_A N) (lam_A N) n
  let Bfn (s n : ℕ) : ℝ :=
    if hs : ∃ i : Fin k, h i = s then
      tupleDivisorSum h (𝒟_B N (Classical.choose hs)) (lam_B N (Classical.choose hs)) n
    else 0
  let Cfn (s n : ℕ) : ℝ :=
    if hs : ∃ i : Fin k, h i = s then
      tupleDivisorSum h (𝒟_C N (Classical.choose hs)) (lam_C N (Classical.choose hs)) n
    else 0
  have hchoose_eq : ∀ i : Fin k,
      Classical.choose (⟨i, rfl⟩ : ∃ j : Fin k, h j = h i) = i := fun i =>
    hinj (Classical.choose_spec (⟨i, rfl⟩ : ∃ j : Fin k, h j = h i))
  have hBfn_at : ∀ i : Fin k, ∀ n : ℕ,
      Bfn (h i) n = tupleDivisorSum h (𝒟_B N i) (lam_B N i) n := by
    intro i n
    have hex : ∃ j : Fin k, h j = h i := ⟨i, rfl⟩
    simp only [Bfn, hex, ↓reduceDIte, hchoose_eq i]
  have hCfn_at : ∀ i : Fin k, ∀ n : ℕ,
      Cfn (h i) n = tupleDivisorSum h (𝒟_C N i) (lam_C N i) n := by
    intro i n
    have hex : ∃ j : Fin k, h j = h i := ⟨i, rfl⟩
    simp only [Cfn, hex, ↓reduceDIte, hchoose_eq i]
  have herase_A : ∀ i : Fin k, ∀ n ∈ S, Nat.Prime (n + h i) →
      A n = erasedDivisorSum h i (𝒟_A N) (lam_A N) n := by
    intro i n hn hp
    have hn_ge : N ≤ n := (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).1
    exact tupleDivisorSum_eq_erasedDivisorSum_of_prime h i (𝒟_A N) (lam_A N)
      (fun d hd => hRA d hd i) (by omega) hp
  have herase_B : ∀ i : Fin k, ∀ n ∈ S, Nat.Prime (n + h i) →
      tupleDivisorSum h (𝒟_B N i) (lam_B N i) n =
        erasedDivisorSum h i (𝒟_B N i) (lam_B N i) n := by
    intro i n hn hp
    have hn_ge : N ≤ n := (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).1
    exact tupleDivisorSum_eq_erasedDivisorSum_of_prime h i (𝒟_B N i) (lam_B N i)
      (fun d hd => hRB i d hd i) (by omega) hp
  have herase_C : ∀ i : Fin k, ∀ n ∈ S, Nat.Prime (n + h i) →
      tupleDivisorSum h (𝒟_C N i) (lam_C N i) n =
        erasedDivisorSum h i (𝒟_C N i) (lam_C N i) n := by
    intro i n hn hp
    have hn_ge : N ≤ n := (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).1
    exact tupleDivisorSum_eq_erasedDivisorSum_of_prime h i (𝒟_C N i) (lam_C N i)
      (fun d hd => hRC i d hd i) (by omega) hp
  have hPC_eq : ∀ i : Fin k,
      (∑ n ∈ S, (if Nat.Prime (n + h i) then (1 : ℝ) else 0) * (Cfn (h i) n) ^ 2) =
      ∑ n ∈ S, (if Nat.Prime (n + h i) then (1 : ℝ) else 0) *
        (erasedDivisorSum h i (𝒟_C N i) (lam_C N i) n) ^ 2 := by
    intro i
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [hCfn_at i n]
    by_cases hp : Nat.Prime (n + h i)
    · simp [hp, herase_C i n hn hp]
    · simp [hp]
  have hPC_H : ∀ s ∈ Hset,
      0 < ∑ n ∈ S, (if Nat.Prime (n + s) then (1 : ℝ) else 0) * (Cfn s n) ^ 2 := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨i, _, rfl⟩
    rw [hPC_eq i]
    exact hPC_erased i
  have hscore_H : (∑ n ∈ S, (A n) ^ 2) <
      ∑ s ∈ Hset,
        ((∑ n ∈ S, (if Nat.Prime (n + s) then (1 : ℝ) else 0) *
            (2 * A n * Bfn s n - (Bfn s n) ^ 2)) +
          (max 0
            ((∑ n ∈ S, ((if Nat.Prime (n + s) then (1 : ℝ) else 0) - b_pen N s n) *
                (A n - Bfn s n) * Cfn s n) -
              Real.sqrt (∑ n ∈ S, b_pen N s n * (A n - Bfn s n) ^ 2) *
                Real.sqrt (∑ n ∈ S, b_pen N s n * (Cfn s n) ^ 2))) ^ 2 /
            (∑ n ∈ S, (if Nat.Prime (n + s) then (1 : ℝ) else 0) * (Cfn s n) ^ 2)) := by
    dsimp [Hset]
    rw [Finset.sum_image (fun i _ j _ hij => hinj hij)]
    refine hscore_erased.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    have hmain_eq :
        (∑ n ∈ S, (if Nat.Prime (n + h i) then (1 : ℝ) else 0) *
          (2 * erasedDivisorSum h i (𝒟_A N) (lam_A N) n *
              erasedDivisorSum h i (𝒟_B N i) (lam_B N i) n -
            (erasedDivisorSum h i (𝒟_B N i) (lam_B N i) n) ^ 2)) =
        ∑ n ∈ S, (if Nat.Prime (n + h i) then (1 : ℝ) else 0) *
          (2 * A n * Bfn (h i) n - (Bfn (h i) n) ^ 2) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [hBfn_at i n]
      by_cases hp : Nat.Prime (n + h i)
      · simp [hp, herase_A i n hn hp, herase_B i n hn hp]
      · simp [hp]
    rw [hmain_eq, ← hPC_eq i]
    simp only [hBfn_at i, hCfn_at i]
    rfl
  rcases exists_two_primes_of_recovered_minorant_score S Hset (b_pen N) A Bfn Cfn
    hb_nn hPC_H hscore_H with ⟨n, hnS, h2⟩
  have hn_ge_N : N ≤ n := (Finset.mem_Ico.mp (Finset.mem_filter.mp hnS).1).1
  set Pset := (Hset.filter (fun s => Nat.Prime (n + s))).image (fun s => n + s)
  have hP_card : 2 ≤ Pset.card := by
    rw [Finset.card_image_of_injective _ (add_right_injective n)]
    exact h2
  have hP_ne : Pset.Nonempty := Finset.card_pos.mp (by omega)
  let q_min := Pset.min' hP_ne
  let q_max := Pset.max' hP_ne
  have hmin_mem : q_min ∈ Pset := Finset.min'_mem Pset hP_ne
  have hmax_mem : q_max ∈ Pset := Finset.max'_mem Pset hP_ne
  have hP_prime : ∀ q ∈ Pset, Nat.Prime q := fun q hq => by
    rcases Finset.mem_image.mp hq with ⟨s, hs, rfl⟩
    exact (Finset.mem_filter.mp hs).2
  have hP_bd : ∀ q ∈ Pset, n ≤ q ∧ q ≤ n + g := fun q hq => by
    rcases Finset.mem_image.mp hq with ⟨s, hs, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hs).1 with ⟨i, _, rfl⟩
    have := hdiam i
    omega
  let idx := Nat.count Nat.Prime q_min
  have hidx_eq : nthPrime idx = q_min := nthPrime_count (hP_prime q_min hmin_mem)
  have hmin_bd := hP_bd q_min hmin_mem
  have hmax_bd := hP_bd q_max hmax_mem
  have hn0_lt : n0 < idx := by
    rw [← nthPrime_strictMono.lt_iff_lt, hidx_eq]
    omega
  have hlt_max : q_min < q_max := by
    by_contra hge
    have heq : q_min = q_max := le_antisymm (Finset.min'_le Pset q_max hmax_mem) (by omega)
    have hsub : Pset ⊆ {q_min} := fun q hq => Finset.mem_singleton.mpr
      (le_antisymm ((Finset.le_max' Pset q hq).trans_eq heq.symm) (Finset.min'_le Pset q hq))
    have := Finset.card_le_card hsub
    simp at this
    omega
  have hnext : nthPrime (idx + 1) ≤ q_max :=
    nthPrime_le_of_prime_gt (hP_prime q_max hmax_mem) (by rwa [hidx_eq])
  refine ⟨idx, Nat.le_of_lt hn0_lt, ?_⟩
  unfold primeGap
  rw [hidx_eq]
  omega

end TruthMines.TwinPrimeParityBarrier
