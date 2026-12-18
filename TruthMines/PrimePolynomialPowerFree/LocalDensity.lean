module

public import TruthMines.Core.NumberTheory.PowerFree.BelyiDivisors
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Data.Nat.Totient

/-!
# Local prime-power densities, Euler products, and Chinese-remainder admissible fibers

Local invertible-residue fibers, Euler-product convergence, positivity characterization, and exact
prime-power Chinese-remainder density formulas for simultaneous $k$-th-power-free values of finite
families of separable integer polynomials along prime arguments in arithmetic progressions.
-/

@[expose] public noncomputable section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree
open scoped Topology Classical

namespace PrimePolynomialPowerFree

/-- The $\ell$-primary divisor $\ell^{v_\ell(q)}$ of a modulus $q$. -/
def qPart (q ℓ : ℕ) : ℕ := ℓ ^ q.factorization ℓ

/-- Combined $\ell$-adic exponent $\max(v_\ell(q), k)$ needed to resolve both $n \bmod q_\ell$ and
$F(n) \bmod \ell^k$. -/
def localExp (k q ℓ : ℕ) : ℕ := max (q.factorization ℓ) k

/-- Combined $\ell$-primary modulus $\ell^{\max(v_\ell(q), k)}$. -/
def localMod (k q ℓ : ℕ) : ℕ := ℓ ^ localExp k q ℓ

/-- Invertible residues modulo `localMod k q ℓ` lying over `a mod qPart q ℓ`. -/
def unitFiber (k q a ℓ : ℕ) : Finset ℕ :=
  (range (localMod k q ℓ)).filter fun u =>
    u.Coprime (localMod k q ℓ) ∧ u ≡ a [MOD qPart q ℓ]

/-- Invertible residues in `unitFiber k q a ℓ` where no $F \in \mathcal{F}$ is divisible by $\ell^k$. -/
def goodFiber (ℱ : Finset ℤ[X]) (k q a ℓ : ℕ) : Finset ℕ :=
  (unitFiber k q a ℓ).filter fun u => ∀ F ∈ ℱ, ¬ ℓ ^ k ∣ value F u

/-- Invertible residues in `unitFiber k q a ℓ` where at least one $F \in \mathcal{F}$ is divisible
by $\ell^k$. -/
def badFiber (ℱ : Finset ℤ[X]) (k q a ℓ : ℕ) : Finset ℕ :=
  (unitFiber k q a ℓ).filter fun u => ∃ F ∈ ℱ, ℓ ^ k ∣ value F u

/-- Fraction of invertible residues in `unitFiber k q a ℓ` obstructed at $\ell^k$. -/
def localBadFreq (ℱ : Finset ℤ[X]) (k q a ℓ : ℕ) : ℝ :=
  (#(badFiber ℱ k q a ℓ) : ℝ) / (#(unitFiber k q a ℓ) : ℝ)

/-- Partial Euler product $(1 / \varphi(q)) \prod_{p \in s} (1 - \mathrm{localBadFreq}(p))$ over a
finite set of primes $s$. -/
def localPrimeProduct (ℱ : Finset ℤ[X]) (k q a : ℕ) (s : Finset Nat.Primes) : ℝ :=
  (q.totient : ℝ)⁻¹ * ∏ p ∈ s, (1 - localBadFreq ℱ k q a p.val)

/-- Global prime-argument Euler-product density in the residue class $p \equiv a \pmod q$. -/
def primeDensity (ℱ : Finset ℤ[X]) (k q a : ℕ) : ℝ :=
  (q.totient : ℝ)⁻¹ * ∏' p : Nat.Primes, (1 - localBadFreq ℱ k q a p.val)

/-- Number of invertible roots $\rho_F^*(m) = \#\{0 \le u < m : \gcd(u, m) = 1 \land m \mid |F(u)|\}$
modulo $m$. -/
def coprimeRootCount (F : ℤ[X]) (m : ℕ) : ℕ :=
  #((range m).filter fun u => u.Coprime m ∧ m ∣ value F u)

/-- Canonical modulus-$1$ prime-argument Euler-product density
$c_{F,k}^* = \prod_p (1 - \rho_F^*(p^k) / \varphi(p^k))$ for a single polynomial $F$. -/
def singlePrimeDensity (F : ℤ[X]) (k : ℕ) : ℝ :=
  ∏' p : Nat.Primes, (1 - (coprimeRootCount F (p.val ^ k) : ℝ) / ((p.val ^ k).totient : ℝ))

lemma qPart_pos {ℓ : ℕ} (hℓ : ℓ.Prime) (q : ℕ) : 0 < qPart q ℓ :=
  pow_pos hℓ.pos _

lemma localMod_pos {ℓ : ℕ} (hℓ : ℓ.Prime) (k q : ℕ) : 0 < localMod k q ℓ :=
  pow_pos hℓ.pos _

lemma qPart_dvd_q (q ℓ : ℕ) : qPart q ℓ ∣ q :=
  Nat.ordProj_dvd q ℓ

lemma qPart_dvd_localMod (k q ℓ : ℕ) : qPart q ℓ ∣ localMod k q ℓ :=
  Nat.pow_dvd_pow ℓ (le_max_left _ _)

lemma pow_dvd_localMod (k q ℓ : ℕ) : ℓ ^ k ∣ localMod k q ℓ :=
  Nat.pow_dvd_pow ℓ (le_max_right _ _)

lemma prime_dvd_localMod {k : ℕ} (hk : 1 ≤ k) (q ℓ : ℕ) : ℓ ∣ localMod k q ℓ :=
  (dvd_pow_self ℓ (by omega)).trans (pow_dvd_localMod k q ℓ)

lemma coprime_localMod_iff {k : ℕ} (hk : 1 ≤ k) (q ℓ u : ℕ) :
    u.Coprime (localMod k q ℓ) ↔ u.Coprime ℓ :=
  ⟨fun h => h.coprime_dvd_right (prime_dvd_localMod hk q ℓ), fun h => h.pow_right _⟩

private lemma coprime_of_modEq_of_dvd {u a m d : ℕ} (hmod : u ≡ a [MOD m]) (hd : d ∣ m)
    (ha : a.Coprime d) : u.Coprime d := by
  rw [Nat.coprime_iff_gcd_eq_one]
  apply Nat.dvd_one.mp
  have h1 : u.gcd d ∣ u := Nat.gcd_dvd_left u d
  have h2 : u.gcd d ∣ d := Nat.gcd_dvd_right u d
  have h3 : u.gcd d ∣ a := (Nat.ModEq.dvd_iff hmod (h2.trans hd)).mp h1
  rw [← ha.gcd_eq_one]
  exact Nat.dvd_gcd h3 h2

theorem card_unitFiber_mul_totient {k q a ℓ : ℕ} (hℓ : ℓ.Prime) (hk : 1 ≤ k)
    (ha : a.Coprime q) :
    #(unitFiber k q a ℓ) * (qPart q ℓ).totient = (localMod k q ℓ).totient := by
  set e := q.factorization ℓ
  set E := localExp k q ℓ
  have hE : 1 ≤ E := le_trans hk (le_max_right _ _)
  rcases eq_or_ne e 0 with he0 | he0
  · have hqp : qPart q ℓ = 1 := by simp [qPart, e, he0]
    have huf : unitFiber k q a ℓ =
        (range (localMod k q ℓ)).filter (localMod k q ℓ).Coprime := by
      ext u
      simp only [unitFiber, hqp, Nat.modEq_one, and_true, mem_filter, mem_range, Nat.coprime_comm]
    rw [hqp, Nat.totient_one, mul_one, huf, ← Nat.totient_eq_card_coprime]
  · have he1 : 1 ≤ e := Nat.one_le_iff_ne_zero.mpr he0
    have heE : e ≤ E := le_max_left e k
    have hℓ_dvd_qp : ℓ ∣ qPart q ℓ := dvd_pow_self ℓ he0
    have ha_ℓ : a.Coprime ℓ := ha.coprime_dvd_right (hℓ_dvd_qp.trans (qPart_dvd_q q ℓ))
    have huf : unitFiber k q a ℓ =
        (range (ℓ ^ E)).filter fun u => u ≡ a [MOD ℓ ^ e] := by
      ext u
      rw [unitFiber, mem_filter, mem_filter]
      simp only [localMod, qPart, e, E, mem_range]
      refine and_congr_right fun _ =>
        ⟨fun h => h.2, fun h => ⟨(coprime_localMod_iff hk q ℓ u).mpr
          (coprime_of_modEq_of_dvd h hℓ_dvd_qp ha_ℓ), h⟩⟩
    have hcard : #((range (ℓ ^ E)).filter fun u => u ≡ a [MOD ℓ ^ e]) = ℓ ^ (E - e) := by
      have hpow : ℓ ^ E = ℓ ^ e * ℓ ^ (E - e) := by rw [← pow_add, Nat.add_sub_of_le heE]
      have hpe : 0 < ℓ ^ e := pow_pos hℓ.pos e
      rw [← card_range (ℓ ^ (E - e))]
      refine (card_bij (fun j _ => a % ℓ ^ e + ℓ ^ e * j) (fun j hj => ?_)
        (fun j₁ _ j₂ _ h => ?_) (fun u hu => ?_)).symm
      · have hj' : j < ℓ ^ (E - e) := mem_range.mp hj
        have hrem : a % ℓ ^ e < ℓ ^ e := Nat.mod_lt a hpe
        refine mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩
        · have hle : ℓ ^ e * (j + 1) ≤ ℓ ^ E := by
            rw [hpow]; exact Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hj')
          linarith
        · change (a % ℓ ^ e + ℓ ^ e * j) % ℓ ^ e = a % ℓ ^ e
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem]
      · exact Nat.eq_of_mul_eq_mul_left hpe (Nat.add_left_cancel h)
      · rcases mem_filter.mp hu with ⟨hu_lt, hu_mod⟩
        have hu_lt' : u < ℓ ^ e * ℓ ^ (E - e) := hpow ▸ mem_range.mp hu_lt
        refine ⟨u / ℓ ^ e, mem_range.mpr (Nat.div_lt_of_lt_mul hu_lt'), ?_⟩
        have hmod' : u % ℓ ^ e = a % ℓ ^ e := hu_mod
        rw [← hmod', Nat.mod_add_div]
    rw [huf, hcard, qPart, localMod, Nat.totient_prime_pow hℓ (by omega : 0 < e),
      Nat.totient_prime_pow hℓ (by omega : 0 < E), ← mul_assoc, ← pow_add,
      show E - e + (e - 1) = E - 1 by omega]

theorem card_unitFiber_pos {k q a ℓ : ℕ} (hℓ : ℓ.Prime) (hk : 1 ≤ k) (ha : a.Coprime q) :
    0 < #(unitFiber k q a ℓ) := by
  have h := card_unitFiber_mul_totient hℓ hk ha
  have hpos : 0 < (localMod k q ℓ).totient := Nat.totient_pos.mpr (localMod_pos hℓ k q)
  rw [← h] at hpos
  exact Nat.pos_of_mul_pos_right hpos

theorem card_goodFiber_add_badFiber (ℱ : Finset ℤ[X]) (k q a ℓ : ℕ) :
    #(goodFiber ℱ k q a ℓ) + #(badFiber ℱ k q a ℓ) = #(unitFiber k q a ℓ) := by
  have hbad : badFiber ℱ k q a ℓ =
      (unitFiber k q a ℓ).filter fun u => ¬ ∀ F ∈ ℱ, ¬ ℓ ^ k ∣ value F u := by
    ext u; simp [badFiber]
  rw [goodFiber, hbad]
  exact Finset.card_filter_add_card_filter_not _

lemma one_sub_localBadFreq {ℱ : Finset ℤ[X]} {k q a ℓ : ℕ} (hℓ : ℓ.Prime) (hk : 1 ≤ k)
    (ha : a.Coprime q) :
    1 - localBadFreq ℱ k q a ℓ =
      (#(goodFiber ℱ k q a ℓ) : ℝ) / (#(unitFiber k q a ℓ) : ℝ) := by
  have hpos : (0 : ℝ) < #(unitFiber k q a ℓ) :=
    Nat.cast_pos.mpr (card_unitFiber_pos hℓ hk ha)
  have hsum : (#(goodFiber ℱ k q a ℓ) : ℝ) + #(badFiber ℱ k q a ℓ) = #(unitFiber k q a ℓ) := by
    exact_mod_cast card_goodFiber_add_badFiber ℱ k q a ℓ
  rw [localBadFreq, one_sub_div hpos.ne', ← hsum, add_sub_cancel_right]

lemma localBadFreq_nonneg (ℱ : Finset ℤ[X]) (k q a ℓ : ℕ) :
    0 ≤ localBadFreq ℱ k q a ℓ := by
  unfold localBadFreq; positivity

lemma localBadFreq_le_one (ℱ : Finset ℤ[X]) (k q a ℓ : ℕ) :
    localBadFreq ℱ k q a ℓ ≤ 1 := by
  rw [localBadFreq]
  by_cases h0 : #(unitFiber k q a ℓ) = 0
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))]
    exact_mod_cast card_le_card (filter_subset _ _)

lemma localBadFreq_singleton_one (F : ℤ[X]) {k : ℕ} (hk : 1 ≤ k) (a : ℕ) (p : Nat.Primes) :
    localBadFreq {F} k 1 a p.val =
      (coprimeRootCount F (p.val ^ k) : ℝ) / ((p.val ^ k).totient : ℝ) := by
  have hqp : qPart 1 p.val = 1 := by simp [qPart]
  have hlm : localMod k 1 p.val = p.val ^ k := by
    simp [localMod, localExp]
  have huf : unitFiber k 1 a p.val =
      (range (p.val ^ k)).filter fun u => u.Coprime (p.val ^ k) := by
    ext u; simp [unitFiber, hqp, hlm, Nat.modEq_one]
  have hbf : badFiber {F} k 1 a p.val =
      (range (p.val ^ k)).filter fun u => u.Coprime (p.val ^ k) ∧ p.val ^ k ∣ value F u := by
    ext u; simp [badFiber, huf, and_assoc]
  have hcard_uf : #(unitFiber k 1 a p.val) = (p.val ^ k).totient := by
    have h := card_unitFiber_mul_totient p.property hk (Nat.coprime_one_right a)
    simpa [hqp, hlm] using h
  rw [localBadFreq, hbf, hcard_uf, coprimeRootCount]

/-- When $\mathcal{F} = \{F\}$ and $q = 1$, `primeDensity {F} k 1 a` reduces identically to
`singlePrimeDensity F k`. -/
theorem primeDensity_singleton_one (F : ℤ[X]) {k : ℕ} (hk : 1 ≤ k) (a : ℕ) :
    primeDensity {F} k 1 a = singlePrimeDensity F k := by
  simp only [primeDensity, singlePrimeDensity, Nat.totient_one, Nat.cast_one, inv_one, one_mul]
  congr 1; ext p
  rw [localBadFreq_singleton_one F hk a p]

/-- Finite set of primes dividing $q$. -/
def qPrimeSet (q : ℕ) : Finset Nat.Primes :=
  q.primeFactors.subtype Nat.Prime

lemma mem_qPrimeSet_iff {q : ℕ} (hq : 1 ≤ q) (p : Nat.Primes) :
    p ∈ qPrimeSet q ↔ p.val ∣ q :=
  (Finset.mem_subtype (p := Nat.Prime) (s := q.primeFactors) (a := p)).trans <|
    Nat.mem_primeFactors.trans ⟨fun h => h.2.1, fun hdvd => ⟨p.property, hdvd, by omega⟩⟩

lemma totient_prime_pow_ge_half {ℓ k : ℕ} (hℓ : ℓ.Prime) (hk : 1 ≤ k) :
    ((ℓ : ℝ) ^ k) / 2 ≤ ((ℓ ^ k).totient : ℝ) := by
  rw [Nat.totient_prime_pow hℓ (by omega : 0 < k), Nat.cast_mul, Nat.cast_pow,
    Nat.cast_sub hℓ.one_le, Nat.cast_one]
  have hpow : (ℓ : ℝ) ^ k = (ℓ : ℝ) ^ (k - 1) * (ℓ : ℝ) := by
    rw [← pow_succ, show k - 1 + 1 = k by omega]
  have hℓ2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ.two_le
  have hsub : (ℓ : ℝ) / 2 ≤ (ℓ : ℝ) - 1 := by linarith
  have hnn : (0 : ℝ) ≤ (ℓ : ℝ) ^ (k - 1) := by positivity
  rw [hpow, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hsub hnn

private lemma card_badFiber_le_sum_rho {ℱ : Finset ℤ[X]} {k q a ℓ : ℕ} (hqp : ¬ ℓ ∣ q) :
    (#(badFiber ℱ k q a ℓ) : ℝ) ≤ ∑ F ∈ ℱ, rho F (ℓ ^ k) := by
  have hfac : q.factorization ℓ = 0 := Nat.factorization_eq_zero_of_not_dvd hqp
  have hlm : localMod k q ℓ = ℓ ^ k := by
    simp [localMod, localExp, hfac]
  have hsub : badFiber ℱ k q a ℓ ⊆
      ℱ.biUnion fun F => (range (ℓ ^ k)).filter fun u => ℓ ^ k ∣ value F u := by
    intro u hu
    rcases mem_filter.mp hu with ⟨hu_uf, F, hF, hdvd⟩
    have hu_lt : u ∈ range (ℓ ^ k) := hlm ▸ (mem_filter.mp hu_uf).1
    exact mem_biUnion.mpr ⟨F, hF, mem_filter.mpr ⟨hu_lt, hdvd⟩⟩
  have hcard_nat : #(badFiber ℱ k q a ℓ) ≤
      ∑ F ∈ ℱ, #((range (ℓ ^ k)).filter fun u => ℓ ^ k ∣ value F u) :=
    (card_le_card hsub).trans card_biUnion_le
  refine (Nat.cast_le (α := ℝ).mpr hcard_nat).trans_eq ?_
  rw [Nat.cast_sum]
  exact sum_congr rfl fun F _ => (rho_eq_card F (ℓ ^ k)).symm

private lemma localBadFreq_le_of_not_dvd {ℱ : Finset ℤ[X]} {k q a : ℕ} (hk : 1 ≤ k)
    {p : Nat.Primes} (hnot : ¬ p.val ∣ q) :
    localBadFreq ℱ k q a p.val ≤ 2 * ∑ F ∈ ℱ, frequency F k p.val := by
  have hfac : q.factorization p.val = 0 := Nat.factorization_eq_zero_of_not_dvd hnot
  have hqp : qPart q p.val = 1 := by simp [qPart, hfac]
  have hlm : localMod k q p.val = p.val ^ k := by simp [localMod, localExp, hfac]
  have huf : #(unitFiber k q a p.val) = (p.val ^ k).totient := by
    have huf_eq : unitFiber k q a p.val =
        (range (p.val ^ k)).filter (p.val ^ k).Coprime := by
      ext u; simp [unitFiber, hqp, hlm, Nat.modEq_one, Nat.coprime_comm]
    rw [huf_eq, ← Nat.totient_eq_card_coprime]
  have hpk_pos : (0 : ℝ) < (p.val : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr p.property.pos) k
  have htot_ge : (p.val : ℝ) ^ k / 2 ≤ ((p.val ^ k).totient : ℝ) :=
    totient_prime_pow_ge_half p.property hk
  have htot_pos : (0 : ℝ) < ((p.val ^ k).totient : ℝ) := by linarith
  have hbad := card_badFiber_le_sum_rho (ℱ := ℱ) (k := k) (a := a) hnot
  rw [localBadFreq, huf]
  calc (#(badFiber ℱ k q a p.val) : ℝ) / ((p.val ^ k).totient : ℝ)
      ≤ (∑ F ∈ ℱ, rho F (p.val ^ k)) / ((p.val : ℝ) ^ k / 2) := by
        exact div_le_div₀ (sum_nonneg fun F _ => rho_nonneg F _) hbad (half_pos hpk_pos) htot_ge
    _ = 2 * ∑ F ∈ ℱ, frequency F k p.val := by
        rw [div_div_eq_mul_div, mul_comm _ 2, mul_div_assoc, sum_div]
        rfl

theorem summable_localBadFreq {ℱ : Finset ℤ[X]} {k q : ℕ} (a : ℕ) (hq : 1 ≤ q)
    (hk : 2 ≤ k) (hℱ : ∀ F ∈ ℱ, Simple F) :
    Summable fun p : Nat.Primes => localBadFreq ℱ k q a p.val := by
  have hfin : Summable (fun p : Nat.Primes => if p ∈ qPrimeSet q then (1 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := qPrimeSet q) fun p hp => ite_eq_right_iff.mpr fun h =>
      False.elim (hp h)
  have hfreq : Summable (fun p : Nat.Primes => 2 * ∑ F ∈ ℱ, frequency F k p.val) :=
    (summable_sum fun F hF => prime_frequency (frequencies (hℱ F hF) hk)).mul_left 2
  refine Summable.of_nonneg_of_le (fun p => localBadFreq_nonneg ℱ k q a p.val) (fun p => ?_)
    (hfin.add hfreq)
  by_cases hp : p ∈ qPrimeSet q
  · simp only [hp, ↓reduceIte]
    have hnn : 0 ≤ 2 * ∑ F ∈ ℱ, frequency F k p.val :=
      mul_nonneg zero_le_two (sum_nonneg fun F _ => div_nonneg (rho_nonneg F _) (by positivity))
    linarith [localBadFreq_le_one ℱ k q a p.val]
  · simp only [hp, ↓reduceIte, zero_add]
    exact localBadFreq_le_of_not_dvd (by omega) (mt (mem_qPrimeSet_iff hq p).mpr hp)

theorem localPrimeProduct_tendsto {ℱ : Finset ℤ[X]} {k q a : ℕ}
    (hs : Summable fun p : Nat.Primes => localBadFreq ℱ k q a p.val) :
    Tendsto (localPrimeProduct ℱ k q a) atTop (𝓝 (primeDensity ℱ k q a)) := by
  have hm : Multipliable fun p : Nat.Primes => 1 - localBadFreq ℱ k q a p.val := by
    simpa only [sub_eq_add_neg] using Real.multipliable_one_add_of_summable hs.neg
  exact hm.hasProd.const_mul (q.totient : ℝ)⁻¹

theorem singlePrimeDensity_hasProd {F : ℤ[X]} {k : ℕ} (hF : Simple F) (hk : 2 ≤ k) :
    HasProd (fun p : Nat.Primes =>
      1 - (coprimeRootCount F (p.val ^ k) : ℝ) / ((p.val ^ k).totient : ℝ))
      (singlePrimeDensity F k) := by
  have hs : Summable fun p : Nat.Primes =>
      (coprimeRootCount F (p.val ^ k) : ℝ) / ((p.val ^ k).totient : ℝ) := by
    simpa only [localBadFreq_singleton_one F (by omega : 1 ≤ k) 1] using
      summable_localBadFreq (ℱ := {F}) (k := k) (q := 1) 1 le_rfl hk
        (fun G hG => by simpa [mem_singleton.mp hG] using hF)
  have hm : Multipliable fun p : Nat.Primes =>
      1 - (coprimeRootCount F (p.val ^ k) : ℝ) / ((p.val ^ k).totient : ℝ) := by
    simpa only [sub_eq_add_neg] using Real.multipliable_one_add_of_summable hs.neg
  exact hm.hasProd

theorem goodFiber_nonempty_iff {ℱ : Finset ℤ[X]} {k q a : ℕ} (hq : 1 ≤ q) (hk : 1 ≤ k)
    (p : Nat.Primes) :
    (goodFiber ℱ k q a p.val).Nonempty ↔
      ∃ n : ℕ, n.Coprime p.val ∧ n ≡ a [MOD q] ∧ ∀ F ∈ ℱ, ¬ p.val ^ k ∣ value F n := by
  constructor
  · rintro ⟨u, hu⟩
    rcases mem_filter.mp hu with ⟨hu_uf, hu_good⟩
    rcases mem_filter.mp hu_uf with ⟨_, hu_cop, hu_mod⟩
    set M := localMod k q p.val
    set qp := qPart q p.val
    set q' := q / qp
    have hq_eq : qp * q' = q := Nat.mul_div_cancel' (qPart_dvd_q q p.val)
    have hnot : ¬ p.val ∣ q' := Nat.not_dvd_ordCompl p.property (by omega : q ≠ 0)
    have hcop_pq' : p.val.Coprime q' := p.property.coprime_iff_not_dvd.mpr hnot
    have hcop_Mq' : M.Coprime q' := hcop_pq'.pow_left _
    have hcop_qpq' : qp.Coprime q' := hcop_pq'.pow_left _
    obtain ⟨n, hn₁, hn₂⟩ := Nat.chineseRemainder hcop_Mq' u a
    refine ⟨n, ?_, ?_, ?_⟩
    · exact coprime_of_modEq_of_dvd hn₁ (prime_dvd_localMod hk q p.val)
        ((coprime_localMod_iff hk q p.val u).mp hu_cop)
    · rw [← hq_eq, ← Nat.modEq_and_modEq_iff_modEq_mul hcop_qpq']
      exact ⟨(hn₁.of_dvd (qPart_dvd_localMod k q p.val)).trans hu_mod, hn₂⟩
    · intro F hF
      rw [same_residue F (hn₁.of_dvd (pow_dvd_localMod k q p.val))]
      exact hu_good F hF
  · rintro ⟨n, hn_cop, hn_mod, hn_good⟩
    set M := localMod k q p.val
    refine ⟨n % M, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
      (Nat.mod_lt n (localMod_pos p.property k q)), ?_, ?_⟩, ?_⟩⟩
    · rw [coprime_localMod_iff hk]
      exact coprime_of_modEq_of_dvd (Nat.mod_modEq n M) (prime_dvd_localMod hk q p.val) hn_cop
    · exact ((Nat.mod_modEq n M).of_dvd (qPart_dvd_localMod k q p.val)).trans
        (hn_mod.of_dvd (qPart_dvd_q q p.val))
    · intro F hF
      rw [same_residue F ((Nat.mod_modEq n M).of_dvd (pow_dvd_localMod k q p.val))]
      exact hn_good F hF

theorem primeDensity_pos_iff_goodFiber {ℱ : Finset ℤ[X]} {k q a : ℕ} (hq : 1 ≤ q) (hk : 1 ≤ k)
    (ha : a.Coprime q)
    (hs : Summable fun p : Nat.Primes => localBadFreq ℱ k q a p.val) :
    0 < primeDensity ℱ k q a ↔ ∀ p : Nat.Primes, (goodFiber ℱ k q a p.val).Nonempty := by
  have htot_pos : (0 : ℝ) < (q.totient : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr (Nat.totient_pos.mpr hq))
  constructor
  · intro hpos p
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hfac0 : 1 - localBadFreq ℱ k q a p.val = 0 := by
      rw [one_sub_localBadFreq p.property hk ha, hne, card_empty, Nat.cast_zero, zero_div]
    obtain ⟨s, hs_sub, hs_pos⟩ := ((eventually_ge_atTop ({p} : Finset Nat.Primes)).and
      ((localPrimeProduct_tendsto hs).eventually (lt_mem_nhds hpos))).exists
    have hz : localPrimeProduct ℱ k q a s = 0 := by
      rw [localPrimeProduct, prod_eq_zero (singleton_subset_iff.mp hs_sub) hfac0, mul_zero]
    exact hs_pos.ne' hz
  · intro hgood
    have hfac_pos : ∀ p : Nat.Primes, 0 < 1 - localBadFreq ℱ k q a p.val := fun p => by
      rw [one_sub_localBadFreq p.property hk ha]
      exact div_pos (Nat.cast_pos.mpr (card_pos.mpr (hgood p)))
        (Nat.cast_pos.mpr (card_unitFiber_pos p.property hk ha))
    have hlog : Summable fun p : Nat.Primes => log (1 - localBadFreq ℱ k q a p.val) := by
      simpa only [sub_eq_add_neg] using summable_log_one_add_of_summable hs.neg
    rw [primeDensity, ← rexp_tsum_eq_tprod hfac_pos hlog]
    exact mul_pos htot_pos (exp_pos _)

theorem primeDensity_pos_iff {ℱ : Finset ℤ[X]} {k q a : ℕ} (hq : 1 ≤ q) (hk : 1 ≤ k)
    (ha : a.Coprime q)
    (hs : Summable fun p : Nat.Primes => localBadFreq ℱ k q a p.val) :
    0 < primeDensity ℱ k q a ↔
      ∀ p : Nat.Primes,
        ∃ n : ℕ, n.Coprime p.val ∧ n ≡ a [MOD q] ∧ ∀ F ∈ ℱ, ¬ p.val ^ k ∣ value F n := by
  rw [primeDensity_pos_iff_goodFiber hq hk ha hs]
  exact forall_congr' fun p => goodFiber_nonempty_iff hq hk p

/-! ### Exact Chinese-Remainder Admissible Fibers Modulo `crtModulus` -/

/-- Prime support $s \cup \{p : p \mid q\}$ of the combined progression-and-sieve modulus. -/
def supportPrimes (q : ℕ) (s : Finset Nat.Primes) : Finset Nat.Primes :=
  s ∪ qPrimeSet q

/-- Exponent of $p$ in the combined modulus: $\max(v_p(q), k)$ on $s$ and $v_p(q)$ outside $s$. -/
def factorExp (k q : ℕ) (s : Finset Nat.Primes) (p : Nat.Primes) : ℕ :=
  if p ∈ s then localExp k q p.val else q.factorization p.val

/-- Primary factor $p^{\mathrm{factorExp}(p)}$ of the combined modulus. -/
def factorMod (k q : ℕ) (s : Finset Nat.Primes) (p : Nat.Primes) : ℕ :=
  if p ∈ s then localMod k q p.val else qPart q p.val

/-- Combined prime-power modulus $Q = \prod_{p \in s \cup P_q} \mathrm{factorMod}(p)$. -/
def crtModulus (k q : ℕ) (s : Finset Nat.Primes) : ℕ :=
  ∏ p ∈ supportPrimes q s, factorMod k q s p

/-- Admissible natural-number residues in `[0, crtModulus k q s)` that are coprime to the combined
modulus, lie in `a mod q`, and avoid `r^k ∣ value F u` for all `r ∈ s` and `F ∈ ℱ`. -/
def admissibleNat (ℱ : Finset ℤ[X]) (k q a : ℕ) (s : Finset Nat.Primes) : Finset ℕ :=
  (range (crtModulus k q s)).filter fun u =>
    u.Coprime (crtModulus k q s) ∧ u ≡ a [MOD q] ∧
      ∀ r ∈ s, ∀ F ∈ ℱ, ¬ r.val ^ k ∣ value F u

/-- Admissible invertible residue classes in `ZMod (crtModulus k q s)`. -/
def admissibleResidues (ℱ : Finset ℤ[X]) (k q a : ℕ) (s : Finset Nat.Primes) :
    Finset (ZMod (crtModulus k q s)) :=
  (admissibleNat ℱ k q a s).image fun u : ℕ => (u : ZMod (crtModulus k q s))

lemma factorMod_eq_pow (k q : ℕ) (s : Finset Nat.Primes) (p : Nat.Primes) :
    factorMod k q s p = p.val ^ factorExp k q s p := by
  by_cases hp : p ∈ s <;> simp [factorMod, factorExp, localMod, qPart, hp]

lemma factorMod_pos (k q : ℕ) (s : Finset Nat.Primes) (p : Nat.Primes) :
    0 < factorMod k q s p := by
  rw [factorMod_eq_pow]
  exact pow_pos p.property.pos _

theorem crtModulus_pos (k q : ℕ) (s : Finset Nat.Primes) :
    0 < crtModulus k q s :=
  prod_pos fun p _ => factorMod_pos k q s p

lemma qPart_dvd_factorMod (k q : ℕ) (s : Finset Nat.Primes) (p : Nat.Primes) :
    qPart q p.val ∣ factorMod k q s p := by
  by_cases hp : p ∈ s <;> simp [factorMod, hp, qPart_dvd_localMod]

private lemma prime_pow_coprime_prod {U : Finset Nat.Primes} {r : Nat.Primes} (hr : r ∉ U)
    {m : Nat.Primes → ℕ} (hm : ∀ p ∈ insert r U, ∃ e, m p = p.val ^ e) :
    (m r).Coprime (∏ p ∈ U, m p) := by
  obtain ⟨er, her⟩ := hm r (mem_insert_self r U)
  refine Nat.Coprime.prod_right fun p hp => ?_
  obtain ⟨ep, hep⟩ := hm p (mem_insert_of_mem hp)
  rw [her, hep]
  exact ((Nat.coprime_primes r.property p.property).mpr
    fun h => hr (Subtype.ext h ▸ hp)).pow er ep

private lemma totient_prod_primes {U : Finset Nat.Primes} {m : Nat.Primes → ℕ}
    (hm : ∀ p ∈ U, ∃ e, m p = p.val ^ e) :
    (∏ p ∈ U, m p).totient = ∏ p ∈ U, (m p).totient := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert r V hr ih =>
    rw [prod_insert hr, Nat.totient_mul (prime_pow_coprime_prod hr hm),
      ih (fun p hp => hm p (mem_insert_of_mem hp)), prod_insert hr]

private lemma modEq_prod_primes_iff {U : Finset Nat.Primes} {m : Nat.Primes → ℕ}
    (hm : ∀ p ∈ U, ∃ e, m p = p.val ^ e) (u v : ℕ) :
    u ≡ v [MOD ∏ p ∈ U, m p] ↔ ∀ p ∈ U, u ≡ v [MOD m p] := by
  induction U using Finset.induction_on with
  | empty => simp [Nat.modEq_one]
  | @insert r V hr ih =>
    rw [prod_insert hr, ← Nat.modEq_and_modEq_iff_modEq_mul (prime_pow_coprime_prod hr hm),
      ih (fun p hp => hm p (mem_insert_of_mem hp)), forall_mem_insert]

private lemma card_crtSet_primes {U : Finset Nat.Primes} {m : Nat.Primes → ℕ}
    (hm : ∀ p ∈ U, ∃ e, m p = p.val ^ e) {A : Nat.Primes → Finset ℕ}
    (hA : ∀ p ∈ U, A p ⊆ range (m p)) :
    #((range (∏ p ∈ U, m p)).filter fun u => ∀ p ∈ U, u % m p ∈ A p) =
      ∏ p ∈ U, #(A p) := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert r V hr ih =>
    set M₁ := m r
    set M₂ := ∏ p ∈ V, m p
    have hcop : M₁.Coprime M₂ := prime_pow_coprime_prod hr hm
    have hM₁_pos : 0 < M₁ := by
      obtain ⟨e, he⟩ := hm r (mem_insert_self r V)
      change 0 < m r; rw [he]; exact pow_pos r.property.pos e
    have hM₂_pos : 0 < M₂ := prod_pos fun p hp => by
      obtain ⟨e, he⟩ := hm p (mem_insert_of_mem hp); rw [he]; exact pow_pos p.property.pos e
    let SV := (range M₂).filter fun u => ∀ p ∈ V, u % m p ∈ A p
    rw [prod_insert hr, prod_insert hr,
      ← ih (fun p hp => hm p (mem_insert_of_mem hp)) (fun p hp => hA p (mem_insert_of_mem hp)),
      ← card_product]
    refine card_bij (fun u _ => (u % M₁, u % M₂)) (fun u hu => ?_)
      (fun u₁ hu₁ u₂ hu₂ h => ?_) (fun ⟨x, y⟩ hxy => ?_)
    · rcases mem_filter.mp hu with ⟨_, hall⟩
      refine mem_product.mpr ⟨hall r (mem_insert_self r V),
        mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt u hM₂_pos), fun p hp => ?_⟩⟩
      rw [Nat.mod_mod_of_dvd u (dvd_prod_of_mem m hp)]
      exact hall p (mem_insert_of_mem hp)
    · exact ((Nat.modEq_and_modEq_iff_modEq_mul hcop).mp (Prod.mk.inj h)).eq_of_lt_of_lt
        (mem_range.mp (mem_filter.mp hu₁).1) (mem_range.mp (mem_filter.mp hu₂).1)
    · rcases mem_product.mp hxy with ⟨hx, hy⟩
      rcases mem_filter.mp hy with ⟨hy_lt, hy_all⟩
      have hx_lt : x < M₁ := mem_range.mp (hA r (mem_insert_self r V) hx)
      have hy_lt' : y < M₂ := mem_range.mp hy_lt
      obtain ⟨h₁, h₂⟩ := (Nat.chineseRemainder hcop x y).property
      let w := (Nat.chineseRemainder hcop x y).val
      have hw_lt : w < M₁ * M₂ := Nat.chineseRemainder_lt_mul hcop x y hM₁_pos.ne' hM₂_pos.ne'
      have hw₁ : w % M₁ = x := Eq.trans h₁ (Nat.mod_eq_of_lt hx_lt)
      have hw₂ : w % M₂ = y := Eq.trans h₂ (Nat.mod_eq_of_lt hy_lt')
      refine ⟨w, mem_filter.mpr ⟨mem_range.mpr hw_lt, ?_⟩, Prod.ext hw₁ hw₂⟩
      rw [forall_mem_insert]
      refine ⟨by simpa only [M₁, hw₁] using hx, fun p hp => ?_⟩
      rw [← Nat.mod_mod_of_dvd w (dvd_prod_of_mem m hp), hw₂]
      exact hy_all p hp

lemma prod_qPart_supportPrimes {q : ℕ} (hq : 1 ≤ q) (s : Finset Nat.Primes) :
    ∏ p ∈ supportPrimes q s, qPart q p.val = q := by
  have hbase : ∏ p ∈ qPrimeSet q, qPart q p.val = q := by
    refine (Finset.prod_bij (fun (p : Nat.Primes) _ => p.val)
      (fun p hp => Nat.mem_primeFactors.mpr ⟨p.property, (mem_qPrimeSet_iff hq p).mp hp, by omega⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun r hr => ⟨⟨r, Nat.prime_of_mem_primeFactors hr⟩,
        (mem_qPrimeSet_iff hq ⟨r, Nat.prime_of_mem_primeFactors hr⟩).mpr
          (Nat.dvd_of_mem_primeFactors hr), rfl⟩)
      (fun _ _ => rfl)).trans (Nat.prod_primeFactors_pow_factorization (show q ≠ 0 by omega)).symm
  rw [supportPrimes, ← Finset.prod_subset (subset_union_right : qPrimeSet q ⊆ s ∪ qPrimeSet q)]
  · exact hbase
  · intro p _ hnot
    have hnd : ¬ p.val ∣ q := mt (mem_qPrimeSet_iff hq p).mpr hnot
    simp [qPart, Nat.factorization_eq_zero_of_not_dvd hnd]

lemma q_dvd_crtModulus {q : ℕ} (hq : 1 ≤ q) (k : ℕ) (s : Finset Nat.Primes) :
    q ∣ crtModulus k q s := by
  conv_lhs => rw [← prod_qPart_supportPrimes hq s]
  rw [crtModulus]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun p _ => qPart_dvd_factorMod k q s p

lemma pow_dvd_crtModulus (k q : ℕ) {s : Finset Nat.Primes} {r : Nat.Primes} (hr : r ∈ s) :
    r.val ^ k ∣ crtModulus k q s := by
  refine (pow_dvd_localMod k q r.val).trans ?_
  have hfm : localMod k q r.val = factorMod k q s r := by simp [factorMod, hr]
  rw [hfm, crtModulus]
  exact dvd_prod_of_mem _ (mem_union_left _ hr)

private lemma admissibleNat_eq_crtSet {ℱ : Finset ℤ[X]} {k q a : ℕ} (hq : 1 ≤ q)
    (ha : a.Coprime q) (s : Finset Nat.Primes) :
    admissibleNat ℱ k q a s =
      (range (crtModulus k q s)).filter fun u =>
        ∀ p ∈ supportPrimes q s,
          u % factorMod k q s p ∈
            if p ∈ s then goodFiber ℱ k q a p.val else {a % qPart q p.val} := by
  have hm_pow : ∀ p ∈ supportPrimes q s, ∃ e, factorMod k q s p = p.val ^ e :=
    fun p _ => ⟨factorExp k q s p, factorMod_eq_pow k q s p⟩
  have hqp_pow : ∀ p ∈ supportPrimes q s, ∃ e, qPart q p.val = p.val ^ e :=
    fun p _ => ⟨q.factorization p.val, rfl⟩
  ext u
  rw [admissibleNat, mem_filter, mem_filter]
  refine and_congr_right fun _ => ?_
  rw [crtModulus]
  constructor
  · rintro ⟨hu_cop, hu_mod, hu_good⟩
    rw [Nat.coprime_prod_right_iff] at hu_cop
    rw [← prod_qPart_supportPrimes hq s, modEq_prod_primes_iff hqp_pow] at hu_mod
    intro p hp
    by_cases hps : p ∈ s
    · simp only [hps, ↓reduceIte, factorMod]
      set M := localMod k q p.val
      have huM : u.Coprime M := by simpa [factorMod, hps, M] using hu_cop p hp
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
        (Nat.mod_lt u (localMod_pos p.property k q)), ?_, ?_⟩, ?_⟩
      · exact coprime_of_modEq_of_dvd (Nat.mod_modEq u M) dvd_rfl huM
      · exact ((Nat.mod_modEq u M).of_dvd (qPart_dvd_localMod k q p.val)).trans (hu_mod p hp)
      · intro F hF
        rw [same_residue F ((Nat.mod_modEq u M).of_dvd (pow_dvd_localMod k q p.val))]
        exact hu_good p hps F hF
    · simp only [hps, ↓reduceIte, factorMod, mem_singleton]
      exact hu_mod p hp
  · intro hall
    refine ⟨(Nat.coprime_prod_right_iff).mpr fun p hp => ?_, ?_, fun r hr F hF => ?_⟩
    · have hp_mem := hall p hp
      by_cases hps : p ∈ s
      · simp only [hps, ↓reduceIte, factorMod] at hp_mem ⊢
        have hcop_rem : (u % localMod k q p.val).Coprime (localMod k q p.val) :=
          (mem_filter.mp (mem_filter.mp hp_mem).1).2.1
        exact coprime_of_modEq_of_dvd (Nat.mod_modEq u _).symm dvd_rfl hcop_rem
      · simp only [hps, ↓reduceIte, factorMod, mem_singleton] at hp_mem ⊢
        have ha_qp : a.Coprime (qPart q p.val) := ha.coprime_dvd_right (qPart_dvd_q q p.val)
        exact coprime_of_modEq_of_dvd hp_mem dvd_rfl ha_qp
    · rw [← prod_qPart_supportPrimes hq s, modEq_prod_primes_iff hqp_pow]
      intro p hp
      have hp_mem := hall p hp
      by_cases hps : p ∈ s
      · simp only [hps, ↓reduceIte, factorMod] at hp_mem
        have hrem := (mem_filter.mp (mem_filter.mp hp_mem).1).2.2
        exact (((Nat.mod_modEq u _).symm).of_dvd (qPart_dvd_localMod k q p.val)).trans hrem
      · simp only [hps, ↓reduceIte, factorMod, mem_singleton] at hp_mem
        exact hp_mem
    · have hr_mem := hall r (mem_union_left _ hr)
      simp only [hr, ↓reduceIte, factorMod] at hr_mem
      have hgood := (mem_filter.mp hr_mem).2 F hF
      rwa [same_residue F ((Nat.mod_modEq u _).of_dvd (pow_dvd_localMod k q r.val))] at hgood

theorem card_admissibleNat {ℱ : Finset ℤ[X]} {k q a : ℕ} (hq : 1 ≤ q) (ha : a.Coprime q)
    (s : Finset Nat.Primes) :
    #(admissibleNat ℱ k q a s) = ∏ p ∈ s, #(goodFiber ℱ k q a p.val) := by
  rw [admissibleNat_eq_crtSet hq ha s]
  have hm_pow : ∀ p ∈ supportPrimes q s, ∃ e, factorMod k q s p = p.val ^ e :=
    fun p _ => ⟨factorExp k q s p, factorMod_eq_pow k q s p⟩
  let A : Nat.Primes → Finset ℕ := fun p =>
    if p ∈ s then goodFiber ℱ k q a p.val else {a % qPart q p.val}
  have hA : ∀ p ∈ supportPrimes q s, A p ⊆ range (factorMod k q s p) := by
    intro p _ u hu
    by_cases hps : p ∈ s
    · simp only [A, hps, ↓reduceIte, factorMod] at hu ⊢
      exact (mem_filter.mp (mem_filter.mp hu).1).1
    · simp only [A, hps, ↓reduceIte, factorMod, mem_singleton] at hu ⊢
      rw [hu]
      exact mem_range.mpr (Nat.mod_lt a (qPart_pos p.property q))
  change #((range (∏ p ∈ supportPrimes q s, factorMod k q s p)).filter
      fun u => ∀ p ∈ supportPrimes q s, u % factorMod k q s p ∈ A p) = _
  rw [card_crtSet_primes hm_pow hA]
  rw [supportPrimes, ← Finset.prod_subset (subset_union_left : s ⊆ s ∪ qPrimeSet q)]
  · exact prod_congr rfl fun p hp => by simp [A, hp]
  · intro p _ hnot
    simp [A, hnot]

theorem card_admissibleResidues (ℱ : Finset ℤ[X]) (k q a : ℕ) (s : Finset Nat.Primes) :
    #(admissibleResidues ℱ k q a s) = #(admissibleNat ℱ k q a s) := by
  have : NeZero (crtModulus k q s) := ⟨(crtModulus_pos k q s).ne'⟩
  rw [admissibleResidues]
  refine card_image_of_injOn fun u₁ hu₁ u₂ hu₂ heq => ?_
  have h1 : u₁ < crtModulus k q s := mem_range.mp (mem_filter.mp (Finset.mem_coe.mp hu₁)).1
  have h2 : u₂ < crtModulus k q s := mem_range.mp (mem_filter.mp (Finset.mem_coe.mp hu₂)).1
  have hval := congrArg ZMod.val heq
  rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hval

theorem admissibleResidues_isUnit (ℱ : Finset ℤ[X]) (k q a : ℕ) (s : Finset Nat.Primes) :
    ∀ b ∈ admissibleResidues ℱ k q a s, IsUnit b := by
  intro b hb
  rcases mem_image.mp hb with ⟨u, hu, rfl⟩
  have hcop : u.Coprime (crtModulus k q s) := (mem_filter.mp hu).2.1
  rw [← ZMod.coe_unitOfCoprime u hcop]
  exact Units.isUnit _

theorem totient_crtModulus_eq {k q a : ℕ} (hq : 1 ≤ q) (hk : 1 ≤ k) (ha : a.Coprime q)
    (s : Finset Nat.Primes) :
    (crtModulus k q s).totient = q.totient * ∏ p ∈ s, #(unitFiber k q a p.val) := by
  have hm_pow : ∀ p ∈ supportPrimes q s, ∃ e, factorMod k q s p = p.val ^ e :=
    fun p _ => ⟨factorExp k q s p, factorMod_eq_pow k q s p⟩
  have hqp_pow : ∀ p ∈ supportPrimes q s, ∃ e, qPart q p.val = p.val ^ e :=
    fun p _ => ⟨q.factorization p.val, rfl⟩
  have hq_tot : q.totient = ∏ p ∈ supportPrimes q s, (qPart q p.val).totient := by
    conv_lhs => rw [← prod_qPart_supportPrimes hq s]
    exact totient_prod_primes hqp_pow
  have huf_ext : ∏ p ∈ s, #(unitFiber k q a p.val) =
      ∏ p ∈ supportPrimes q s, (if p ∈ s then #(unitFiber k q a p.val) else 1) := by
    rw [supportPrimes, ← Finset.prod_subset (subset_union_left : s ⊆ s ∪ qPrimeSet q)]
    · exact prod_congr rfl fun p hp => by simp [hp]
    · intro p _ hnot; simp [hnot]
  rw [crtModulus, totient_prod_primes hm_pow, hq_tot, huf_ext, ← prod_mul_distrib]
  refine prod_congr rfl fun p _ => ?_
  by_cases hps : p ∈ s
  · simp only [hps, ↓reduceIte, factorMod, mul_comm (qPart q p.val).totient]
    exact (card_unitFiber_mul_totient p.property hk ha).symm
  · simp [hps, factorMod]

theorem card_admissibleResidues_div_totient {ℱ : Finset ℤ[X]} {k q a : ℕ} (hq : 1 ≤ q)
    (hk : 1 ≤ k) (ha : a.Coprime q) (s : Finset Nat.Primes) :
    (#(admissibleResidues ℱ k q a s) : ℝ) / ((crtModulus k q s).totient : ℝ) =
      localPrimeProduct ℱ k q a s := by
  rw [card_admissibleResidues, card_admissibleNat hq ha s, totient_crtModulus_eq hq hk ha s,
    Nat.cast_mul, Nat.cast_prod, Nat.cast_prod, localPrimeProduct,
    div_mul_eq_div_div_swap, div_eq_inv_mul, ← prod_div_distrib]
  congr 1
  exact prod_congr rfl fun p _ => (one_sub_localBadFreq p.property hk ha).symm

theorem prime_mem_admissibleResidues_iff {ℱ : Finset ℤ[X]} {k q a : ℕ} (hq : 1 ≤ q)
    (s : Finset Nat.Primes) {p : ℕ} (hp : p.Prime) (hgt : crtModulus k q s < p) :
    (p : ZMod (crtModulus k q s)) ∈ admissibleResidues ℱ k q a s ↔
      p ≡ a [MOD q] ∧ ∀ r ∈ s, ∀ F ∈ ℱ, ¬ r.val ^ k ∣ value F p := by
  set Q := crtModulus k q s
  have hQ_pos : 0 < Q := crtModulus_pos k q s
  have : NeZero Q := ⟨hQ_pos.ne'⟩
  have hrem_lt : p % Q < Q := Nat.mod_lt p hQ_pos
  have hp_cast : (p : ZMod Q) = ((p % Q : ℕ) : ZMod Q) := (ZMod.natCast_mod p Q).symm
  have hmem_img : (p : ZMod Q) ∈ admissibleResidues ℱ k q a s ↔
      p % Q ∈ admissibleNat ℱ k q a s := by
    rw [hp_cast, admissibleResidues, mem_image]
    constructor
    · rintro ⟨u, hu, heq⟩
      have hu_lt : u < Q := mem_range.mp (mem_filter.mp hu).1
      have hval := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt hu_lt, ZMod.val_natCast_of_lt hrem_lt] at hval
      rwa [← hval]
    · intro hrem
      exact ⟨p % Q, hrem, rfl⟩
  rw [hmem_img, admissibleNat, mem_filter]
  have hp_cop : (p % Q).Coprime Q := by
    have hpQ : p.Coprime Q := hp.coprime_iff_not_dvd.mpr fun hdvd =>
      not_le.mpr hgt (Nat.le_of_dvd hQ_pos hdvd)
    exact coprime_of_modEq_of_dvd (Nat.mod_modEq p Q) dvd_rfl hpQ
  have hmod_iff : p % Q ≡ a [MOD q] ↔ p ≡ a [MOD q] := by
    have h1 : p % Q ≡ p [MOD q] := (Nat.mod_modEq p Q).of_dvd (q_dvd_crtModulus hq k s)
    exact ⟨fun h => h1.symm.trans h, fun h => h1.trans h⟩
  have hgood_iff : (∀ r ∈ s, ∀ F ∈ ℱ, ¬ r.val ^ k ∣ value F (p % Q)) ↔
      (∀ r ∈ s, ∀ F ∈ ℱ, ¬ r.val ^ k ∣ value F p) := by
    refine forall₂_congr fun r hr => forall₂_congr fun F _ => not_congr ?_
    exact same_residue F ((Nat.mod_modEq p Q).of_dvd (pow_dvd_crtModulus k q hr))
  change (p % Q ∈ range Q ∧ (p % Q).Coprime Q ∧ p % Q ≡ a [MOD q] ∧
      ∀ r ∈ s, ∀ F ∈ ℱ, ¬ r.val ^ k ∣ value F (p % Q)) ↔ _
  exact ⟨fun h => ⟨hmod_iff.mp h.2.2.1, hgood_iff.mp h.2.2.2⟩,
    fun h => ⟨mem_range.mpr hrem_lt, hp_cop, hmod_iff.mpr h.1, hgood_iff.mpr h.2⟩⟩

end PrimePolynomialPowerFree
