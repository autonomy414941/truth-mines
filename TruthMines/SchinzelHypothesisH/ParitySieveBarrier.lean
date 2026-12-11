import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Selberg–Bombieri Multiplicative Parity and Sub-Exhaustive Sieve Blindness Barrier for Polynomial Tuples

Why do classical combinatorial, Selberg `Λ²`, and Bombieri–Friedlander–Iwaniec / Halberstam–Richert
linear and weighted sieves produce almost-prime bounds (`Ω(∏_{i=1}^k f_i(n)) ≤ r_k`, such as
Chen's `p + P₂` theorem or Iwaniec's `Ω(n² + 1) ≤ 2` theorem) yet provably fail to isolate
simultaneous prime `k`-tuples for Schinzel's Hypothesis H?

This module establishes a machine-checked finite-ensemble **Selberg–Bombieri Multiplicative Parity
Obstruction** over arbitrary nonempty finite prime sets `S` and arbitrary tuple arities `k ≥ 1`:

* Every assignment `e : Fin k → S → Bool` realizes a concrete `k`-tuple of positive squarefree
  integers `tupleCoord S e : Fin k → ℕ` (`a_i(e) = ∏_{p ∈ S, e(i, p)} p`) with product
  `tupleProd S e = ∏_{i=1}^k a_i(e)`.
* `tupleCoord S e` is a simultaneous prime `k`-tuple (`∀ i, Nat.Prime (tupleCoord S e i)`) if and
  only if every coordinate has prime-factor multiplicity `1`, forcing `totalMultiplicity e = k`.
* Consequently, the **target-parity ensemble** `targetParityEnsemble k S` (`Ω ≡ k (mod 2)`) contains
  genuine simultaneous prime `k`-tuples, whereas the **opposite-parity ensemble**
  `oppositeParityEnsemble k S` (`Ω ≢ k (mod 2)`) contains **zero** simultaneous prime `k`-tuples
  (`oppositeParityEnsemble_no_simultaneous_primes`), even on the Richert `(k + 1)`-almost-prime
  shell `(k - 1)` primes + `1` semiprime (`oppositeParityEnsemble_exists_semiprime_witness`).
* Yet `targetParityEnsemble k S` and `oppositeParityEnsemble k S` have **equal cardinality** and
  **identical divisibility counts** for every proper squarefree sieve modulus `d_T = ∏_{q ∈ T} q`
  (`T ⊂neq S`, `|T| < |S|`), so **every** sieve linear functional
  `∑_{T ⊂neq S} w(T) · 1_{d_T ∣ ∏_i a_i}` of level `< |S|` takes the **exact same sum** on the
  prime-bearing ensemble and on the zero-prime opposite-parity ensemble
  (`parityBlind_sieveFunctional_eq`).
-/

set_option autoImplicit false

namespace TruthMines.SchinzelHypothesisH

/-- `i`-th positive integer coordinate `∏_{p ∈ S, e i p = true} p` of a factored `S`-supported
`k`-tuple assignment `e : Fin k → S → Bool`. -/
def tupleCoord {k : ℕ} (S : Finset ℕ) (e : Fin k → S → Bool) (i : Fin k) : ℕ :=
  ∏ p : S, if e i p then p.1 else 1

/-- Combined product `∏_{i < k} tupleCoord S e i` tested by squarefree sieve moduli `d ∣ ∏ f_i(n)`. -/
def tupleProd {k : ℕ} (S : Finset ℕ) (e : Fin k → S → Bool) : ℕ :=
  ∏ i : Fin k, tupleCoord S e i

/-- Squarefree sieve modulus `d_T = ∏_{q ∈ T} q` attached to a subset `T ⊆ S` of sieve primes. -/
def sieveModulus {S : Finset ℕ} (T : Finset S) : ℕ :=
  ∏ q ∈ T, q.1

/-- Total prime-factor multiplicity `Ω(a₁(e)) + ⋯ + Ω(a_k(e))` across all `k` coordinates. -/
def totalMultiplicity {k : ℕ} {S : Finset ℕ} (e : Fin k → S → Bool) : ℕ :=
  ∑ i : Fin k, (Finset.univ.filter (fun p : S => e i p = true)).card

/-- Target-parity ensemble `ℰ_+(k, S) = {e | Ω_tot(e) % 2 = k % 2}` containing all simultaneous
prime `k`-tuples. -/
def targetParityEnsemble (k : ℕ) (S : Finset ℕ) : Finset (Fin k → S → Bool) :=
  Finset.univ.filter (fun e => totalMultiplicity e % 2 = k % 2)

/-- Opposite-parity ensemble `ℰ_-(k, S) = {e | Ω_tot(e) % 2 ≠ k % 2}` containing zero simultaneous
prime `k`-tuples. -/
def oppositeParityEnsemble (k : ℕ) (S : Finset ℕ) : Finset (Fin k → S → Bool) :=
  Finset.univ.filter (fun e => totalMultiplicity e % 2 ≠ k % 2)

private theorem natPrime_dvd_prod_iff {α : Type*} (s : Finset α) (f : α → ℕ)
    {p : ℕ} (hp : Nat.Prime p) :
    p ∣ ∏ x ∈ s, f x ↔ ∃ x ∈ s, p ∣ f x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [hp.not_dvd_one]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, hp.dvd_mul, ih, Finset.exists_mem_insert]

private theorem one_le_prod_nat {α : Type*} (s : Finset α) (f : α → ℕ)
    (h : ∀ x ∈ s, 1 ≤ f x) :
    1 ≤ ∏ x ∈ s, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : 1 ≤ f a := h a (Finset.mem_insert_self a t)
    have h2 : 1 ≤ ∏ x ∈ t, f x := ih fun x hx => h x (Finset.mem_insert_of_mem hx)
    nlinarith

/-! ## Primality Characterization of `tupleCoord` and Zero-Prime Property of `ℰ_-(k, S)` -/

theorem tupleCoord_pos {k : ℕ} {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    (e : Fin k → S → Bool) (i : Fin k) :
    0 < tupleCoord S e i := by
  unfold tupleCoord
  have h1 : 1 ≤ ∏ p : S, if e i p then p.1 else 1 := by
    refine one_le_prod_nat _ _ fun p _ => ?_
    cases e i p
    · simp
    · exact (hS p.1 p.2).pos
  omega

/-- For a set `S` of primes, `tupleCoord S e i` is prime if and only if exactly one prime in `S` is
selected in coordinate `i`. -/
theorem natPrime_tupleCoord_iff {k : ℕ} {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    (e : Fin k → S → Bool) (i : Fin k) :
    Nat.Prime (tupleCoord S e i) ↔
      (Finset.univ.filter (fun p : S => e i p = true)).card = 1 := by
  let A : Finset S := Finset.univ.filter (fun p : S => e i p = true)
  have hprod_eq : tupleCoord S e i = ∏ p ∈ A, p.1 := by
    unfold tupleCoord
    dsimp [A]
    rw [Finset.prod_filter]
  rw [hprod_eq]
  constructor
  · intro hp
    by_cases h0 : A.card = 0
    · rw [Finset.card_eq_zero.mp h0, Finset.prod_empty] at hp
      exact (hp.ne_one rfl).elim
    · by_cases h1 : A.card = 1
      · exact h1
      · exfalso
        have hgt1 : 1 < A.card := by omega
        rcases Finset.one_lt_card.mp hgt1 with ⟨q₁, hq₁, q₂, hq₂, hne⟩
        rw [← Finset.insert_erase hq₁, Finset.prod_insert (Finset.notMem_erase q₁ A)] at hp
        have hq₂_er : q₂ ∈ A.erase q₁ := Finset.mem_erase.mpr ⟨hne.symm, hq₂⟩
        rw [← Finset.insert_erase hq₂_er,
          Finset.prod_insert (Finset.notMem_erase q₂ (A.erase q₁))] at hp
        let R : ℕ := ∏ x ∈ (A.erase q₁).erase q₂, x.1
        have hR_pos : 1 ≤ R :=
          one_le_prod_nat _ _ fun x _ => (hS x.1 x.2).pos
        have hq₁_gt1 : 1 < q₁.1 := (hS q₁.1 q₁.2).one_lt
        have hq₂_gt1 : 1 < q₂.1 := (hS q₂.1 q₂.2).one_lt
        have hdvd : q₁.1 ∣ q₁.1 * (q₂.1 * R) := dvd_mul_right _ _
        rcases (Nat.dvd_prime hp).mp hdvd with hq1_eq1 | hq1_eq_prod
        · omega
        · change q₁.1 = q₁.1 * (q₂.1 * R) at hq1_eq_prod
          have hgt : 1 < q₂.1 * R := by nlinarith
          have hmul_lt : q₁.1 * 1 < q₁.1 * (q₂.1 * R) :=
            Nat.mul_lt_mul_of_pos_left hgt (by omega)
          omega
  · intro h1
    change A.card = 1 at h1
    rcases Finset.card_eq_one.mp h1 with ⟨q, hA⟩
    rw [hA, Finset.prod_singleton]
    exact hS q.1 q.2

theorem totalMultiplicity_eq_of_all_prime {k : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, Nat.Prime p) {e : Fin k → S → Bool}
    (hall : ∀ i : Fin k, Nat.Prime (tupleCoord S e i)) :
    totalMultiplicity e = k := by
  unfold totalMultiplicity
  have h1 : ∀ i : Fin k, (Finset.univ.filter (fun p : S => e i p = true)).card = 1 :=
    fun i => (natPrime_tupleCoord_iff hS e i).mp (hall i)
  simp_rw [h1]
  simp

/-- **Zero Simultaneous Primes in the Opposite-Parity Ensemble**:
No assignment `e ∈ oppositeParityEnsemble k S` can make all `k` coordinates simultaneously prime. -/
theorem oppositeParityEnsemble_no_simultaneous_primes {k : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, Nat.Prime p) {e : Fin k → S → Bool}
    (he : e ∈ oppositeParityEnsemble k S) :
    ¬ (∀ i : Fin k, Nat.Prime (tupleCoord S e i)) := by
  intro hall
  have htot := totalMultiplicity_eq_of_all_prime hS hall
  have hneq := (Finset.mem_filter.mp he).2
  exact hneq (by rw [htot])

/-- **Existence of Simultaneous Primes in the Target-Parity Ensemble**:
Whenever `S` is a nonempty set of primes, `targetParityEnsemble k S` contains explicit simultaneous
prime `k`-tuples. -/
theorem targetParityEnsemble_exists_simultaneous_primes (k : ℕ) {S : Finset ℕ}
    (hS : ∀ p ∈ S, Nat.Prime p) (hne : S.Nonempty) :
    ∃ e ∈ targetParityEnsemble k S, ∀ i : Fin k, Nat.Prime (tupleCoord S e i) := by
  rcases hne with ⟨p₀, hp₀⟩
  let q₀ : S := ⟨p₀, hp₀⟩
  let e₀ : Fin k → S → Bool := fun _ p => decide (p = q₀)
  have hall : ∀ i : Fin k, Nat.Prime (tupleCoord S e₀ i) := by
    intro i
    rw [natPrime_tupleCoord_iff hS]
    have hfilt : Finset.univ.filter (fun p : S => e₀ i p = true) = {q₀} := by
      ext p
      simp [e₀]
    rw [hfilt, Finset.card_singleton]
  refine ⟨e₀, ?_, hall⟩
  rw [targetParityEnsemble, Finset.mem_filter]
  exact ⟨Finset.mem_univ _, by rw [totalMultiplicity_eq_of_all_prime hS hall]⟩

/-- **Richert `(k + 1)`-Almost-Prime Semiprime Obstruction Witness**:
Whenever `1 ≤ k` and `2 ≤ S.card`, `oppositeParityEnsemble k S` contains an explicit assignment `e`
with `totalMultiplicity e = k + 1` (`k - 1` prime coordinates and `1` squarefree semiprime
coordinate `p₁ * p₂`) — optimal almost-prime multiplicity `k + 1`, yet zero simultaneous prime
tuples. -/
theorem oppositeParityEnsemble_exists_semiprime_witness {k : ℕ} (hk : 1 ≤ k)
    {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) (hcard : 2 ≤ S.card) :
    ∃ e ∈ oppositeParityEnsemble k S,
      totalMultiplicity e = k + 1 ∧
      ¬ (∀ i : Fin k, Nat.Prime (tupleCoord S e i)) := by
  have huniv_gt1 : 1 < (Finset.univ : Finset S).card := by
    have hc : (Finset.univ : Finset S).card = S.card := by simp
    omega
  rcases Finset.one_lt_card.mp huniv_gt1 with ⟨p₁, _, p₂, _, hp12⟩
  let i₀ : Fin k := ⟨0, hk⟩
  let e : Fin k → S → Bool := fun i p =>
    if i = i₀ then decide (p = p₁ ∨ p = p₂) else decide (p = p₁)
  have htot : totalMultiplicity e = k + 1 := by
    unfold totalMultiplicity
    have hcard_i : ∀ i : Fin k,
        (Finset.univ.filter (fun p : S => e i p = true)).card = if i = i₀ then 2 else 1 := by
      intro i
      by_cases hi : i = i₀
      · subst hi
        have hfilt : Finset.univ.filter (fun p : S => e i₀ p = true) = {p₁, p₂} := by
          ext p; simp [e]
        rw [hfilt, Finset.card_pair hp12]
        simp
      · have hfilt : Finset.univ.filter (fun p : S => e i p = true) = {p₁} := by
          ext p; simp [e, hi]
        rw [hfilt, Finset.card_singleton]
        simp [hi]
    simp_rw [hcard_i]
    have hsplit : (∑ i : Fin k, if i = i₀ then (2 : ℕ) else 1) =
        ∑ i : Fin k, (1 + if i = i₀ then 1 else 0) := by
      refine Finset.sum_congr rfl fun i _ => by by_cases hi : i = i₀ <;> simp [hi]
    rw [hsplit, Finset.sum_add_distrib]
    simp
  have hmem : e ∈ oppositeParityEnsemble k S := by
    rw [oppositeParityEnsemble, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [htot]
    omega
  exact ⟨e, hmem, htot, oppositeParityEnsemble_no_simultaneous_primes hS hmem⟩

/-! ## Exact Divisibility Criterion for Squarefree Sieve Moduli `d_T = ∏_{q ∈ T} q` -/

theorem prime_dvd_tupleProd_iff {k : ℕ} {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    (e : Fin k → S → Bool) (q : S) :
    q.1 ∣ tupleProd S e ↔ ∃ i : Fin k, e i q = true := by
  have hq : Nat.Prime q.1 := hS q.1 q.2
  unfold tupleProd
  rw [natPrime_dvd_prod_iff _ _ hq]
  constructor
  · rintro ⟨i, _, hdvd_i⟩
    unfold tupleCoord at hdvd_i
    rw [natPrime_dvd_prod_iff _ _ hq] at hdvd_i
    rcases hdvd_i with ⟨p, _, hdvd_p⟩
    cases hbool : e i p
    · rw [hbool] at hdvd_p
      simp at hdvd_p
      exact (hq.ne_one hdvd_p).elim
    · rw [hbool] at hdvd_p
      simp only [↓reduceIte] at hdvd_p
      have hp : Nat.Prime p.1 := hS p.1 p.2
      have hqp_eq : q.1 = p.1 := ((Nat.dvd_prime hp).mp hdvd_p).resolve_left hq.ne_one
      have hsub_eq : q = p := Subtype.ext hqp_eq
      exact ⟨i, by rwa [hsub_eq]⟩
  · rintro ⟨i, hiq⟩
    refine ⟨i, Finset.mem_univ i, ?_⟩
    unfold tupleCoord
    have hdvd_term : q.1 ∣ (if e i q then q.1 else 1) := by simp [hiq]
    exact dvd_trans hdvd_term (Finset.dvd_prod_of_mem _ (Finset.mem_univ q))

theorem sieveModulus_dvd_tupleProd_iff {k : ℕ} {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    (e : Fin k → S → Bool) (T : Finset S) :
    sieveModulus T ∣ tupleProd S e ↔ ∀ q ∈ T, ∃ i : Fin k, e i q = true := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp [sieveModulus]
  | insert q T' hq_not ih =>
    unfold sieveModulus at ih ⊢
    rw [Finset.prod_insert hq_not]
    have hq_prime : Nat.Prime q.1 := hS q.1 q.2
    have hq_ndvd_T' : ¬ (q.1 ∣ ∏ r ∈ T', r.1) := by
      intro hdvd
      rw [natPrime_dvd_prod_iff _ _ hq_prime] at hdvd
      rcases hdvd with ⟨r, hr, hqr⟩
      have hr_prime : Nat.Prime r.1 := hS r.1 r.2
      have heq : q = r := Subtype.ext (((Nat.dvd_prime hr_prime).mp hqr).resolve_left hq_prime.ne_one)
      exact hq_not (heq ▸ hr)
    have hcop : Nat.Coprime q.1 (∏ r ∈ T', r.1) :=
      hq_prime.coprime_iff_not_dvd.mpr hq_ndvd_T'
    have hmul_iff :
        (q.1 * ∏ r ∈ T', r.1) ∣ tupleProd S e ↔
          q.1 ∣ tupleProd S e ∧ (∏ r ∈ T', r.1) ∣ tupleProd S e :=
      ⟨fun h => ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩,
       fun ⟨h1, h2⟩ => hcop.mul_dvd_of_dvd_of_dvd h1 h2⟩
    rw [hmul_iff, prime_dvd_tupleProd_iff hS e q, ih, Finset.forall_mem_insert]

/-! ## Single-Bit Parity Involution and Exact Sub-Exhaustive Sieve Indistinguishability -/

/-- Single-bit flip toggling coordinate `(i₀, pStar)` of `e : Fin k → S → Bool`. -/
def flipSieveBit {k : ℕ} {S : Finset ℕ} (i₀ : Fin k) (pStar : S)
    (e : Fin k → S → Bool) : Fin k → S → Bool :=
  fun i p => if i = i₀ ∧ p = pStar then !e i p else e i p

theorem flipSieveBit_involutive {k : ℕ} {S : Finset ℕ} (i₀ : Fin k) (pStar : S) :
    Function.Involutive (flipSieveBit i₀ pStar) := by
  intro e
  ext i p
  unfold flipSieveBit
  by_cases h : i = i₀ ∧ p = pStar <;> simp [h]

/-- Equivalence `(Fin k → S → Bool) ≃ (Fin k → S → Bool)` induced by `flipSieveBit i₀ pStar`. -/
def flipSieveEquiv {k : ℕ} {S : Finset ℕ} (i₀ : Fin k) (pStar : S) :
    (Fin k → S → Bool) ≃ (Fin k → S → Bool) where
  toFun := flipSieveBit i₀ pStar
  invFun := flipSieveBit i₀ pStar
  left_inv := flipSieveBit_involutive i₀ pStar
  right_inv := flipSieveBit_involutive i₀ pStar

theorem totalMultiplicity_flipSieveBit_mod_two {k : ℕ} {S : Finset ℕ}
    (i₀ : Fin k) (pStar : S) (e : Fin k → S → Bool) :
    totalMultiplicity (flipSieveBit i₀ pStar e) % 2 ≠ totalMultiplicity e % 2 := by
  unfold totalMultiplicity
  have hother : ∀ i : Fin k, i ≠ i₀ →
      (Finset.univ.filter (fun p : S => flipSieveBit i₀ pStar e i p = true)).card =
        (Finset.univ.filter (fun p : S => e i p = true)).card := by
    intro i hi
    congr 1
    ext p
    simp [flipSieveBit, hi]
  let A₀ : Finset S := Finset.univ.filter (fun p : S => e i₀ p = true)
  let A₁ : Finset S := Finset.univ.filter (fun p : S => flipSieveBit i₀ pStar e i₀ p = true)
  have hsum_diff :
      (∑ i ∈ Finset.univ.erase i₀,
        (Finset.univ.filter (fun p : S => flipSieveBit i₀ pStar e i p = true)).card) =
      (∑ i ∈ Finset.univ.erase i₀,
        (Finset.univ.filter (fun p : S => e i p = true)).card) :=
    Finset.sum_congr rfl fun i hi => hother i (Finset.ne_of_mem_erase hi)
  have her1 := Finset.add_sum_erase (Finset.univ : Finset (Fin k))
    (fun i => (Finset.univ.filter (fun p : S => flipSieveBit i₀ pStar e i p = true)).card)
    (Finset.mem_univ i₀)
  have her0 := Finset.add_sum_erase (Finset.univ : Finset (Fin k))
    (fun i => (Finset.univ.filter (fun p : S => e i p = true)).card)
    (Finset.mem_univ i₀)
  rw [← her1, ← her0, hsum_diff]
  change (A₁.card + _) % 2 ≠ (A₀.card + _) % 2
  cases hval : e i₀ pStar
  · have hA1_eq : A₁ = insert pStar A₀ := by
      ext p
      simp only [A₁, A₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        flipSieveBit, true_and]
      by_cases hp : p = pStar
      · subst hp; simp [hval]
      · simp [hp]
    have hnot : pStar ∉ A₀ := by simp [A₀, hval]
    rw [hA1_eq, Finset.card_insert_of_notMem hnot]
    omega
  · have hA0_eq : A₀ = insert pStar A₁ := by
      ext p
      simp only [A₁, A₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        flipSieveBit, true_and]
      by_cases hp : p = pStar
      · subst hp; simp [hval]
      · simp [hp]
    have hnot : pStar ∉ A₁ := by simp [A₁, flipSieveBit, hval]
    rw [hA0_eq, Finset.card_insert_of_notMem hnot]
    omega

theorem flipSieveEquiv_image_target {k : ℕ} (hk : 1 ≤ k) {S : Finset ℕ} (pStar : S) :
    (targetParityEnsemble k S).map (flipSieveEquiv ⟨0, hk⟩ pStar).toEmbedding =
      oppositeParityEnsemble k S := by
  ext e
  simp only [Finset.mem_map_equiv, targetParityEnsemble, oppositeParityEnsemble,
    Finset.mem_filter, Finset.mem_univ, true_and]
  have hflip := totalMultiplicity_flipSieveBit_mod_two (⟨0, hk⟩ : Fin k) pStar e
  change totalMultiplicity (flipSieveBit ⟨0, hk⟩ pStar e) % 2 = k % 2 ↔
    totalMultiplicity e % 2 ≠ k % 2
  omega

/-- Equal cardinality of `targetParityEnsemble` and `oppositeParityEnsemble` whenever `1 ≤ k`
and `S.Nonempty`. -/
theorem card_targetParityEnsemble_eq_opposite {k : ℕ} (hk : 1 ≤ k)
    {S : Finset ℕ} (hne : S.Nonempty) :
    (targetParityEnsemble k S).card = (oppositeParityEnsemble k S).card := by
  rcases hne with ⟨p₀, hp₀⟩
  rw [← flipSieveEquiv_image_target hk ⟨p₀, hp₀⟩, Finset.card_map]

/-- **Exact Congruence-Count Equality on Every Proper Sieve Modulus (`|T| < |S|`)**:
For every proper subset `T ⊂neq S` (`T.card < S.card`), the number of assignments `e` whose product
`tupleProd S e` is divisible by `sieveModulus T = ∏_{q ∈ T} q` is identical in
`targetParityEnsemble k S` and in `oppositeParityEnsemble k S`. -/
theorem properModulus_divisibility_count_eq {k : ℕ} (hk : 1 ≤ k)
    {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) {T : Finset S}
    (hT : T.card < S.card) :
    ((targetParityEnsemble k S).filter (fun e => sieveModulus T ∣ tupleProd S e)).card =
      ((oppositeParityEnsemble k S).filter (fun e => sieveModulus T ∣ tupleProd S e)).card := by
  have hT_lt_univ : T.card < (Finset.univ : Finset S).card := by simpa using hT
  have hnot_sub : ¬ (Finset.univ : Finset S) ⊆ T :=
    fun hsub => (lt_irrefl _ (lt_of_lt_of_le hT_lt_univ (Finset.card_le_card hsub)))
  rcases Finset.not_subset.mp hnot_sub with ⟨pStar, _, hp_not_T⟩
  let φ := (flipSieveEquiv (⟨0, hk⟩ : Fin k) pStar).toEmbedding
  have hdvd_inv : ∀ e : Fin k → S → Bool,
      sieveModulus T ∣ tupleProd S (flipSieveBit ⟨0, hk⟩ pStar e) ↔
        sieveModulus T ∣ tupleProd S e := by
    intro e
    rw [sieveModulus_dvd_tupleProd_iff hS, sieveModulus_dvd_tupleProd_iff hS]
    refine forall₂_congr fun q hqT => exists_congr fun i => ?_
    have hq_ne : q ≠ pStar := fun heq => hp_not_T (heq ▸ hqT)
    simp [flipSieveBit, hq_ne]
  have hmap_filt :
      ((targetParityEnsemble k S).filter (fun e => sieveModulus T ∣ tupleProd S e)).map φ =
        (oppositeParityEnsemble k S).filter (fun e => sieveModulus T ∣ tupleProd S e) := by
    ext e
    simp only [φ, Finset.mem_map_equiv, Finset.mem_filter]
    have hmem_iff : (flipSieveEquiv ⟨0, hk⟩ pStar).symm e ∈ targetParityEnsemble k S ↔
        e ∈ oppositeParityEnsemble k S := by
      rw [← flipSieveEquiv_image_target hk pStar, Finset.mem_map_equiv]
    rw [hmem_iff]
    refine and_congr_right fun _ => ?_
    exact hdvd_inv e
  rw [← hmap_filt, Finset.card_map]

/-- **Master Sub-Exhaustive Sieve Linear-Functional Blindness Theorem**:
For any `k ≥ 1`, any set `S` of primes, any `AddCommMonoid R` (including `ℝ`, `ℂ`, `ℚ`, and `ℤ`),
and any sieve weight `w : Finset S → R` supported on proper subsets `T ⊂neq S`
(`w Finset.univ = 0`, i.e. sieve level `< |S|`), the total sieve sum
`∑_e ∑_{T ⊆ S} w(T) · 1_{d_T ∣ tupleProd S e}` is **identical** on `targetParityEnsemble k S`
(containing simultaneous prime `k`-tuples) and on `oppositeParityEnsemble k S` (containing **zero**
simultaneous prime `k`-tuples). -/
theorem parityBlind_sieveFunctional_eq {R : Type*} [AddCommMonoid R] {k : ℕ} (hk : 1 ≤ k)
    {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    (w : Finset S → R) (hw_top : w Finset.univ = 0) :
    (∑ e ∈ targetParityEnsemble k S,
      ∑ T : Finset S, if sieveModulus T ∣ tupleProd S e then w T else 0) =
    (∑ e ∈ oppositeParityEnsemble k S,
      ∑ T : Finset S, if sieveModulus T ∣ tupleProd S e then w T else 0) := by
  rw [Finset.sum_comm, Finset.sum_comm (s := oppositeParityEnsemble k S)]
  refine Finset.sum_congr rfl fun T _ => ?_
  by_cases hT : T = Finset.univ
  · rw [hT, hw_top]
    simp only [ite_self, Finset.sum_const_zero]
  · have hlt : T.card < S.card := by
      have hssub : T ⊂ (Finset.univ : Finset S) :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ T, hT⟩
      have := Finset.card_lt_card hssub
      simpa using this
    simp_rw [← Finset.sum_filter]
    simp only [Finset.sum_const]
    rw [properModulus_divisibility_count_eq hk hS hlt]

end TruthMines.SchinzelHypothesisH
