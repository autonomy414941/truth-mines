module

public import TruthMines.Results.ZarembaHyperbinaryRadical.TopSeedBounds


set_option autoImplicit false

/-!
# Universal Hyperbinary Radical Domination and Smooth Carry-Desynchronization Families

This module proves the main structural and number-theoretic theorems of the package:

1. **Universal Seed-Reduced & Hyperbinary Radical Bound (`zarembaBounded_seedReducedBound`,
   `zarembaBounded_hyperbinaryRadical`, `zarembaBounded_bitwiseRadical`)**:
   for every integer `q ≥ 2`,
   `ZarembaBounded q (seedReducedBound q)` and
   `seedReducedBound q ≤ max (hyperbinaryRadical q - 1) 3`, together with the universal chain
   `2 ≤ hyperbinaryRadical q ≤ bitwiseRadical q ≤ radical q`.
2. **Bit-Disjoint Multiplicative-to-Max Collapse (`bitwiseRadical_prod_prime_pow_le_sup`)**:
   for any finite family of primes with pairwise bit-disjoint exponents, `bitwiseRadical q`
   collapses from the exponential product `∏ p` to `max p`.
3. **Exact Hyperbinary Carry Characterization (`hyperbinaryRadical_two_pow_mul_three_pow_le_four_iff`,
   `hyperbinaryAvoids_two_pow_iff`)**:
   * for all `(a, b) ≠ (0, 0)`, `hyperbinaryRadical (2 ^ a * 3 ^ b) ≤ 4 ↔ HyperbinaryAvoids a b`;
   * for all `a, k : ℕ`, `HyperbinaryAvoids a (2 ^ k) ↔ a % 2 ^ (k + 1) ≠ 2 ^ (k + 1) - 1`;
   * sharp partial-quotient bounds `3`, `4`, and `5` across `3`-smooth, `5`-smooth, `7`-smooth, and
     general dyadic power families.
-/

@[expose] public section

namespace TruthMines.Results.ZarembaHyperbinaryRadical

/-! ### Section 1. `sInf` Attainment and Universal Seed-Reduced / Hyperbinary Radical Bounds -/

def hyperbinarySet (q : ℕ) : Set ℕ :=
  { R : ℕ | ∃ (ds : List ℕ) (seed : ℕ),
    2 ≤ seed ∧ seed ≤ R ∧ (∀ d ∈ ds, 1 ≤ d ∧ d ≤ R) ∧ dyadicTowerVal ds seed = q }

def seedReducedSet (q : ℕ) : Set ℕ :=
  { M : ℕ | ∃ (ds : List ℕ) (seed : ℕ),
    2 ≤ seed ∧ topSeedCost seed ≤ M ∧ (∀ d ∈ ds, 1 ≤ d ∧ d ≤ M + 1) ∧
      dyadicTowerVal ds seed = q }

theorem hyperbinaryRadical_mem {q : ℕ} (hq : 2 ≤ q) :
    hyperbinaryRadical q ∈ hyperbinarySet q := by
  have hne : (hyperbinarySet q).Nonempty :=
    ⟨q, [], q, hq, le_rfl, by simp, rfl⟩
  exact Nat.sInf_mem hne

theorem hyperbinaryRadical_le_of_tower {q R : ℕ} {ds : List ℕ} {seed : ℕ}
    (hseed2 : 2 ≤ seed) (hseedR : seed ≤ R)
    (hds : ∀ d ∈ ds, 1 ≤ d ∧ d ≤ R) (hval : dyadicTowerVal ds seed = q) :
    hyperbinaryRadical q ≤ R :=
  Nat.sInf_le ⟨ds, seed, hseed2, hseedR, hds, hval⟩

theorem two_le_hyperbinaryRadical {q : ℕ} (hq : 2 ≤ q) :
    2 ≤ hyperbinaryRadical q := by
  obtain ⟨_, seed, h2, hsR, _, _⟩ := hyperbinaryRadical_mem hq
  exact le_trans h2 hsR

theorem seedReducedBound_mem {q : ℕ} (hq : 2 ≤ q) :
    seedReducedBound q ∈ seedReducedSet q := by
  have hne : (seedReducedSet q).Nonempty :=
    ⟨topSeedCost q, [], q, hq, le_rfl, by simp, rfl⟩
  exact Nat.sInf_mem hne

theorem seedReducedBound_le_of_tower {q M : ℕ} {ds : List ℕ} {seed : ℕ}
    (hseed2 : 2 ≤ seed) (hcost : topSeedCost seed ≤ M)
    (hds : ∀ d ∈ ds, 1 ≤ d ∧ d ≤ M + 1) (hval : dyadicTowerVal ds seed = q) :
    seedReducedBound q ≤ M :=
  Nat.sInf_le ⟨ds, seed, hseed2, hcost, hds, hval⟩

theorem three_le_seedReducedBound {q : ℕ} (hq : 2 ≤ q) :
    3 ≤ seedReducedBound q := by
  obtain ⟨_, seed, _, hcost, _, _⟩ := seedReducedBound_mem hq
  exact le_trans (three_le_topSeedCost seed) hcost

theorem topSeedCost_le_max_pred_three (m : ℕ) :
    topSeedCost m ≤ max (m - 1) 3 := by
  by_cases hm5 : 5 ≤ m
  · exact le_trans (topSeedCost_le_pred_of_ge_five hm5) (le_max_left ..)
  · have h3 : topSeedCost m = 3 := by
      unfold topSeedCost
      have hm4 : m ≤ 4 := by omega
      simp [hm4]
    rw [h3]
    exact le_max_right ..

/-- **Universal Seed-Reduced Radical Zaremba Theorem**: every integer `q ≥ 2` satisfies Zaremba's
property with partial quotients bounded by `seedReducedBound q`. -/
theorem zarembaBounded_seedReducedBound {q : ℕ} (hq : 2 ≤ q) :
    ZarembaBounded q (seedReducedBound q) := by
  obtain ⟨ds, seed, hseed2, hcost, hds, hval⟩ := seedReducedBound_mem hq
  have hz := zarembaBounded_of_dyadicTower hseed2 hcost hds
  rwa [hval] at hz

theorem seedReducedBound_le_max_hyperbinaryRadical {q : ℕ} (hq : 2 ≤ q) :
    seedReducedBound q ≤ max (hyperbinaryRadical q - 1) 3 := by
  obtain ⟨ds, seed, hseed2, hseedR, hds, hval⟩ := hyperbinaryRadical_mem hq
  set R := hyperbinaryRadical q
  refine seedReducedBound_le_of_tower hseed2 ?_ ?_ hval
  · exact le_trans (topSeedCost_le_max_pred_three seed)
      (max_le_max (Nat.sub_le_sub_right hseedR 1) le_rfl)
  · intro d hd
    have ⟨hd1, hdR⟩ := hds d hd
    exact ⟨hd1, by omega⟩

/-- **Universal Hyperbinary Radical Zaremba Theorem**: every integer `q ≥ 2` satisfies Zaremba's
property with partial quotients bounded by `max (hyperbinaryRadical q - 1) 3`. -/
theorem zarembaBounded_hyperbinaryRadical {q : ℕ} (hq : 2 ≤ q) :
    ZarembaBounded q (max (hyperbinaryRadical q - 1) 3) :=
  (zarembaBounded_seedReducedBound hq).mono (seedReducedBound_le_max_hyperbinaryRadical hq)

/-- Threshold form of the Hyperbinary Radical Bound: for every `M ≥ 3` and every `q ≥ 2` with
`hyperbinaryRadical q ≤ M + 1`, `ZarembaBounded q M` holds with zero exceptions. -/
theorem zarembaBounded_of_hyperbinaryRadical_le {q M : ℕ}
    (hq : 2 ≤ q) (hM : 3 ≤ M) (hhr : hyperbinaryRadical q ≤ M + 1) :
    ZarembaBounded q M :=
  (zarembaBounded_hyperbinaryRadical hq).mono (by omega)

/-! ### Section 2. Universal Inequality `hyperbinaryRadical q ≤ bitwiseRadical q ≤ radical q` -/

private theorem finset_prod_pos {α : Type*} (s : Finset α) (f : α → ℕ)
    (hf : ∀ x ∈ s, 0 < f x) : 0 < s.prod f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact Nat.mul_pos (hf a (Finset.mem_insert_self a s))
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

private theorem testBit_false_of_lt_two_pow : ∀ {n i : ℕ}, n < 2 ^ i → n.testBit i = false
  | 0, _, _ => Nat.zero_testBit _
  | n + 1, 0, h => by omega
  | n + 1, i + 1, h => by
    rw [Nat.testBit_succ]
    apply testBit_false_of_lt_two_pow
    rw [pow_succ] at h
    omega

private theorem lt_two_pow_self : ∀ n : ℕ, n < 2 ^ n
  | 0 => by decide
  | n + 1 => by
    have ih := lt_two_pow_self n
    rw [pow_succ]
    omega

private theorem testBit_zero_eq_decide (n : ℕ) :
    n.testBit 0 = decide (n % 2 = 1) := by
  cases h : decide (n % 2 = 1)
  · have hm : n % 2 = 0 := by
      have := of_decide_eq_false h
      omega
    simp [Nat.testBit, Nat.shiftRight_zero, hm]
  · have hm : n % 2 = 1 := of_decide_eq_true h
    simp [Nat.testBit, Nat.shiftRight_zero, hm]

theorem radical_pos (q : ℕ) : 0 < radical q := by
  unfold radical
  exact finset_prod_pos _ _ fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

theorem bitwiseDigit_pos (q i : ℕ) : 1 ≤ bitwiseDigit q i := by
  unfold bitwiseDigit
  exact Nat.succ_le_of_lt (finset_prod_pos _ _ fun p hp =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_filter p hp)).pos)

theorem bitwiseDigit_dvd_radical (q i : ℕ) : bitwiseDigit q i ∣ radical q := by
  unfold bitwiseDigit radical
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)

theorem bitwiseDigit_le_radical (q i : ℕ) : bitwiseDigit q i ≤ radical q :=
  Nat.le_of_dvd (radical_pos q) (bitwiseDigit_dvd_radical q i)

theorem bitwiseRadical_le_radical (q : ℕ) : bitwiseRadical q ≤ radical q := by
  unfold bitwiseRadical
  exact Finset.sup_le fun i _ => bitwiseDigit_le_radical q i

theorem bitwiseDigit_eq_one_of_ge (q : ℕ) {i : ℕ} (hi : q ≤ i) :
    bitwiseDigit q i = 1 := by
  unfold bitwiseDigit
  suffices h : q.primeFactors.filter (fun p => (q.factorization p).testBit i) = ∅ by
    rw [h]; rfl
  rw [Finset.filter_eq_empty_iff]
  intro p hp
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hq0 : q ≠ 0 := (Nat.mem_primeFactors.mp hp).2.2
  have hpow_dvd : p ^ (q.factorization p) ∣ q := Nat.ordProj_dvd q p
  have hpow_le : p ^ (q.factorization p) ≤ q := Nat.le_of_dvd (Nat.pos_of_ne_zero hq0) hpow_dvd
  have he_lt : q.factorization p < 2 ^ (q.factorization p) := lt_two_pow_self _
  have h2_le_p : 2 ^ (q.factorization p) ≤ p ^ (q.factorization p) :=
    Nat.pow_le_pow_left hp_prime.two_le _
  have he_lt_pow : q.factorization p < 2 ^ i := by
    have h1 : q.factorization p < q := lt_of_lt_of_le (lt_of_lt_of_le he_lt h2_le_p) hpow_le
    have h2 : q < 2 ^ q := lt_two_pow_self q
    have h3 : 2 ^ q ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi
    omega
  simp [testBit_false_of_lt_two_pow he_lt_pow]

theorem bitwiseDigit_le_bitwiseRadical (q i : ℕ) :
    bitwiseDigit q i ≤ bitwiseRadical q := by
  by_cases hi : i < q + 1
  · unfold bitwiseRadical
    exact Finset.le_sup (f := bitwiseDigit q) (Finset.mem_range.mpr hi)
  · have hqi : q ≤ i := by omega
    rw [bitwiseDigit_eq_one_of_ge q hqi, ← bitwiseDigit_eq_one_of_ge q le_rfl]
    unfold bitwiseRadical
    exact Finset.le_sup (f := bitwiseDigit q) (Finset.mem_range.mpr (by omega))

private def halfExp (q : ℕ) : ℕ :=
  q.primeFactors.prod (fun p => p ^ (q.factorization p / 2))

private theorem halfExp_pos (q : ℕ) : 1 ≤ halfExp q := by
  unfold halfExp
  exact Nat.succ_le_of_lt (finset_prod_pos _ _ fun p hp =>
    Nat.pow_pos (Nat.prime_of_mem_primeFactors hp).pos)

private theorem prod_primeFactors_pow_factorization {m : ℕ} (hm0 : m ≠ 0) :
    m.primeFactors.prod (fun p => p ^ (m.factorization p)) = m := by
  have hfoo : ∀ p ∈ m.factorization.support, Nat.Prime p := by
    intro p hp
    rw [Nat.support_factorization] at hp
    exact Nat.prime_of_mem_primeFactors hp
  have hfeq : (m.primeFactors.prod (fun p => p ^ (m.factorization p))).factorization = m.factorization := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.factorization_prod_pow_eq_self hfoo
  have hprod_ne : m.primeFactors.prod (fun p => p ^ (m.factorization p)) ≠ 0 :=
    ne_of_gt (finset_prod_pos _ _ fun p hp => Nat.pow_pos (Nat.prime_of_mem_primeFactors hp).pos)
  exact Nat.eq_of_factorization_eq hprod_ne hm0 fun p => congrArg (fun f => f p) hfeq

private theorem bitwiseDigit_zero_mul_halfExp_sq {q : ℕ} (hq : 1 ≤ q) :
    bitwiseDigit q 0 * (halfExp q) ^ 2 = q := by
  have hq0 : q ≠ 0 := by omega
  have hfact := prod_primeFactors_pow_factorization hq0
  conv_rhs => rw [← hfact]
  unfold bitwiseDigit halfExp
  rw [← Finset.prod_pow, Finset.prod_filter, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  set e := q.factorization p
  rw [testBit_zero_eq_decide e]
  by_cases hodd : e % 2 = 1
  · simp only [hodd, decide_true, ↓reduceIte, id_eq]
    rw [← pow_mul, ← pow_succ']
    congr 1
    omega
  · simp only [hodd, decide_false, Bool.false_eq_true, ↓reduceIte, one_mul]
    rw [← pow_mul]
    congr 1
    omega

private theorem halfExp_factorization (q p : ℕ) :
    (halfExp q).factorization p = q.factorization p / 2 := by
  unfold halfExp
  have hne : ∀ r ∈ q.primeFactors, r ^ (q.factorization r / 2) ≠ 0 := by
    intro r hr
    exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors hr).ne_zero
  rw [Nat.factorization_prod hne]
  simp only [Finsupp.finsetSum_apply]
  by_cases hp : p ∈ q.primeFactors
  · rw [Finset.sum_eq_single p]
    · have hp_prime := Nat.prime_of_mem_primeFactors hp
      simp [hp_prime.factorization_pow]
    · intro r hr hrp
      have hr_prime := Nat.prime_of_mem_primeFactors hr
      simp [hr_prime.factorization_pow, Finsupp.single_eq_of_ne (Ne.symm hrp)]
    · intro hnot; exact absurd hp hnot
  · rw [Finset.sum_eq_zero]
    · have h0 : q.factorization p = 0 := Finsupp.notMem_support_iff.mp (by
        simpa [Nat.support_factorization] using hp)
      simp [h0]
    · intro r hr
      have hr_prime := Nat.prime_of_mem_primeFactors hr
      have hrp : r ≠ p := fun h => hp (h ▸ hr)
      simp [hr_prime.factorization_pow, Finsupp.single_eq_of_ne (Ne.symm hrp)]

private theorem bitwiseDigit_halfExp (q i : ℕ) :
    bitwiseDigit (halfExp q) i = bitwiseDigit q (i + 1) := by
  unfold bitwiseDigit
  have hsub : (halfExp q).primeFactors ⊆ q.primeFactors := by
    intro p hp
    have hfp : (halfExp q).factorization p ≠ 0 :=
      Finsupp.mem_support_iff.mp (by simpa [Nat.support_factorization] using hp)
    rw [halfExp_factorization] at hfp
    have hqfp : q.factorization p ≠ 0 := by omega
    exact (Nat.support_factorization q) ▸ Finsupp.mem_support_iff.mpr hqfp
  have hfilter_eq :
      (halfExp q).primeFactors.filter (fun p => ((halfExp q).factorization p).testBit i) =
        q.primeFactors.filter (fun p => (q.factorization p).testBit (i + 1)) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hp, htb⟩
      rw [halfExp_factorization, ← Nat.testBit_succ] at htb
      exact ⟨hsub hp, htb⟩
    · rintro ⟨hp, htb⟩
      rw [Nat.testBit_succ, ← halfExp_factorization] at htb
      have hfp_ne : (halfExp q).factorization p ≠ 0 := by
        intro hz; rw [hz, Nat.zero_testBit] at htb; exact Bool.noConfusion htb
      have hmem : p ∈ (halfExp q).primeFactors :=
        (Nat.support_factorization (halfExp q)) ▸ Finsupp.mem_support_iff.mpr hfp_ne
      exact ⟨hmem, htb⟩
  rw [hfilter_eq]

private theorem bitwiseRadical_halfExp_le (q : ℕ) :
    bitwiseRadical (halfExp q) ≤ bitwiseRadical q := by
  unfold bitwiseRadical
  refine Finset.sup_le fun i _ => ?_
  rw [bitwiseDigit_halfExp]
  exact bitwiseDigit_le_bitwiseRadical q (i + 1)

private theorem exists_bitwise_dyadicTower :
    ∀ q : ℕ, 2 ≤ q →
      ∃ (ds : List ℕ) (seed : ℕ),
        2 ≤ seed ∧ seed ≤ bitwiseRadical q ∧
          (∀ d ∈ ds, 1 ≤ d ∧ d ≤ bitwiseRadical q) ∧
          dyadicTowerVal ds seed = q := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro hq2
    have hsplit := bitwiseDigit_zero_mul_halfExp_sq (q := q) (by omega)
    set m := halfExp q
    have hm1 : 1 ≤ m := halfExp_pos q
    by_cases hm2 : 2 ≤ m
    · have hm_lt : m < q := by
        have hd0 : 1 ≤ bitwiseDigit q 0 := bitwiseDigit_pos q 0
        have hmsq : m < m ^ 2 := by nlinarith
        have hle : m ^ 2 ≤ bitwiseDigit q 0 * m ^ 2 := Nat.le_mul_of_pos_left _ hd0
        omega
      obtain ⟨ds', seed, hs2, hsB, hds', hval'⟩ := ih m hm_lt hm2
      have hBm : bitwiseRadical m ≤ bitwiseRadical q := bitwiseRadical_halfExp_le q
      refine ⟨bitwiseDigit q 0 :: ds', seed, hs2, le_trans hsB hBm, ?_, ?_⟩
      · intro d hd
        simp only [List.mem_cons] at hd
        rcases hd with rfl | hrest
        · exact ⟨bitwiseDigit_pos q 0, bitwiseDigit_le_bitwiseRadical q 0⟩
        · exact ⟨(hds' d hrest).1, le_trans (hds' d hrest).2 hBm⟩
      · simp only [dyadicTowerVal, hval']
        exact hsplit
    · have hm_eq1 : m = 1 := by omega
      have hd0_eq : bitwiseDigit q 0 = q := by
        rw [hm_eq1, one_pow, mul_one] at hsplit
        exact hsplit
      refine ⟨[], q, hq2, ?_, by simp, rfl⟩
      exact le_trans (le_of_eq hd0_eq.symm) (bitwiseDigit_le_bitwiseRadical q 0)

/-- **Universal Radical Domination Chain**: for every `q ≥ 2`,
`hyperbinaryRadical q ≤ bitwiseRadical q` (and `bitwiseRadical q ≤ radical q`). -/
theorem hyperbinaryRadical_le_bitwiseRadical {q : ℕ} (hq : 2 ≤ q) :
    hyperbinaryRadical q ≤ bitwiseRadical q := by
  obtain ⟨ds, seed, hs2, hsB, hds, hval⟩ := exists_bitwise_dyadicTower q hq
  exact hyperbinaryRadical_le_of_tower hs2 hsB hds hval

theorem zarembaBounded_bitwiseRadical {q : ℕ} (hq : 2 ≤ q) :
    ZarembaBounded q (max (bitwiseRadical q - 1) 3) := by
  have hle : hyperbinaryRadical q ≤ bitwiseRadical q := hyperbinaryRadical_le_bitwiseRadical hq
  exact (zarembaBounded_hyperbinaryRadical hq).mono (by omega)

/-! ### Section 3. Bit-Disjoint Multiplicative-to-Max Collapse -/

/-- When distinct primes `p ∈ ps` carry positive exponents `e p` whose binary `1`-bits are pairwise
disjoint, `bitwiseRadical (∏_{p ∈ ps} p ^ e p) ≤ ps.sup id`, collapsing Shulga's multiplicative
radical `∏_{p ∈ ps} p` to the single largest prime `max_{p ∈ ps} p`. -/
theorem bitwiseRadical_prod_prime_pow_le_sup
    (ps : Finset ℕ) (e : ℕ → ℕ)
    (hprime : ∀ p ∈ ps, p.Prime)
    (hpos : ∀ p ∈ ps, 1 ≤ e p)
    (hdisj : ∀ p ∈ ps, ∀ r ∈ ps, p ≠ r → ∀ i : ℕ,
      ¬ ((e p).testBit i = true ∧ (e r).testBit i = true))
    (hne : ps.Nonempty) :
    bitwiseRadical (ps.prod (fun p => p ^ e p)) ≤ ps.sup id := by
  set q := ps.prod (fun p => p ^ e p)
  have hne_pow : ∀ r ∈ ps, r ^ e r ≠ 0 :=
    fun r hr => pow_ne_zero _ (hprime r hr).ne_zero
  have hq_fact : ∀ p ∈ ps, q.factorization p = e p := by
    intro p hp
    unfold q
    rw [Nat.factorization_prod hne_pow, Finsupp.finsetSum_apply, Finset.sum_eq_single p]
    · simp [(hprime p hp).factorization_pow]
    · intro r hr hrp
      simp [(hprime r hr).factorization_pow, Finsupp.single_eq_of_ne (Ne.symm hrp)]
    · intro hnot; exact absurd hp hnot
  have hq_pf : q.primeFactors = ps := by
    ext p
    simp only [← Nat.support_factorization, Finsupp.mem_support_iff]
    unfold q
    rw [Nat.factorization_prod hne_pow, Finsupp.finsetSum_apply]
    constructor
    · intro hsum
      by_contra hnot
      apply hsum
      refine Finset.sum_eq_zero fun r hr => ?_
      have hrp : r ≠ p := fun h => hnot (h ▸ hr)
      simp [(hprime r hr).factorization_pow, Finsupp.single_eq_of_ne (Ne.symm hrp)]
    · intro hp
      rw [Finset.sum_eq_single p]
      · simp [(hprime p hp).factorization_pow]; have := hpos p hp; omega
      · intro r hr hrp
        simp [(hprime r hr).factorization_pow, Finsupp.single_eq_of_ne (Ne.symm hrp)]
      · intro hnot; exact absurd hp hnot
  obtain ⟨p₀, hp₀⟩ := hne
  have hsup_ge1 : 1 ≤ ps.sup id :=
    le_trans (hprime p₀ hp₀).pos (Finset.le_sup (f := id) hp₀)
  unfold bitwiseRadical
  refine Finset.sup_le fun i _ => ?_
  unfold bitwiseDigit
  rw [hq_pf]
  set S := ps.filter (fun p => (q.factorization p).testBit i)
  have hcard : S.card ≤ 1 := by
    rw [Finset.card_le_one_iff]
    intro a b ha hb
    by_contra hab
    simp only [S, Finset.mem_filter] at ha hb
    rw [hq_fact a ha.1] at ha
    rw [hq_fact b hb.1] at hb
    exact hdisj a ha.1 b hb.1 hab i ⟨ha.2, hb.2⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
  · rw [Finset.card_eq_zero.mp h0, Finset.prod_empty]
    exact hsup_ge1
  · obtain ⟨p, hpS⟩ := Finset.card_eq_one.mp h1
    have hp_mem : p ∈ ps := (Finset.mem_filter.mp (hpS ▸ Finset.mem_singleton_self p)).1
    rw [hpS, Finset.prod_singleton]
    exact Finset.le_sup (f := id) hp_mem

/-! ### Section 4. Hyperbinary Carry Desynchronization and Exact Smooth Thresholds -/

theorem hyperbinaryAvoids_zero_right : ∀ a : ℕ, HyperbinaryAvoids a 0 := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    rcases Nat.eq_zero_or_pos a with rfl | hpos
    · exact HyperbinaryAvoids.zero
    · by_cases hodd : a % 2 = 1
      · have ha_eq : a = 2 * (a / 2) + 1 := by omega
        rw [ha_eq]
        exact HyperbinaryAvoids.bit_zero_d1 (ih (a / 2) (by omega))
      · have ha_eq : a = 2 * (a / 2) := by omega
        have half_ne : a / 2 ≠ 0 := by omega
        rw [ha_eq]
        exact HyperbinaryAvoids.bit_zero_d0 (Or.inl half_ne) (ih (a / 2) (by omega))

/-- Bit-disjointness implies `HyperbinaryAvoids` (standard binary digits `eᵢ ∈ {0, 1} ⊆ {0, 1, 2}`). -/
theorem hyperbinaryAvoids_of_bit_disjoint (a b : ℕ)
    (hdisj : ∀ i : ℕ, ¬ (a.testBit i = true ∧ b.testBit i = true)) :
    HyperbinaryAvoids a b := by
  suffices h : ∀ s a b : ℕ, a + b = s →
      (∀ i : ℕ, ¬ (a.testBit i = true ∧ b.testBit i = true)) → HyperbinaryAvoids a b from
    h (a + b) a b rfl hdisj
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro a b hs hdisj
    by_cases hab0 : a = 0 ∧ b = 0
    · rw [hab0.1, hab0.2]; exact HyperbinaryAvoids.zero
    · have hsub : ∀ i : ℕ, ¬ ((a / 2).testBit i = true ∧ (b / 2).testBit i = true) := by
        intro i ⟨ha, hb⟩
        rw [← Nat.testBit_succ] at ha hb
        exact hdisj (i + 1) ⟨ha, hb⟩
      have h0 := hdisj 0
      have ha0 := testBit_zero_eq_decide a
      have hb0 := testBit_zero_eq_decide b
      have hlt : a / 2 + b / 2 < s := by omega
      have hrec := ih (a / 2 + b / 2) hlt (a / 2) (b / 2) rfl hsub
      by_cases hbo : b % 2 = 1
      · have hao : a % 2 = 0 := by
          by_contra hne
          have h1 : a % 2 = 1 := by omega
          apply h0
          rw [ha0, hb0, h1, hbo]
          simp
        have ha_eq : a = 2 * (a / 2) := by omega
        have hb_eq : b = 2 * (b / 2) + 1 := by omega
        rw [ha_eq, hb_eq]
        exact HyperbinaryAvoids.bit_one hrec
      · have hb_eq : b = 2 * (b / 2) := by omega
        by_cases hao : a % 2 = 1
        · have ha_eq : a = 2 * (a / 2) + 1 := by omega
          rw [ha_eq, hb_eq]
          exact HyperbinaryAvoids.bit_zero_d1 hrec
        · have ha_eq : a = 2 * (a / 2) := by omega
          have hnz : a / 2 ≠ 0 ∨ b / 2 ≠ 0 := by omega
          rw [ha_eq, hb_eq]
          exact HyperbinaryAvoids.bit_zero_d0 hnz hrec

theorem exists_tower_of_hyperbinaryAvoids (p : ℕ) (hp : 2 ≤ p) {a b : ℕ}
    (h : HyperbinaryAvoids a b) :
    (a ≠ 0 ∨ b ≠ 0) →
      ∃ (ds : List ℕ) (seed : ℕ),
        2 ≤ seed ∧ seed ≤ max 4 p ∧
          (∀ d ∈ ds, 1 ≤ d ∧ d ≤ max 4 p) ∧
          dyadicTowerVal ds seed = 2 ^ a * p ^ b := by
  induction h with
  | zero =>
    intro hab
    rcases hab with h0 | h0 <;> exact absurd rfl h0
  | @bit_one a' b' _ ih =>
    intro _
    by_cases h0 : a' = 0 ∧ b' = 0
    · rw [h0.1, h0.2]
      refine ⟨[], p, hp, le_max_right 4 p, by simp, ?_⟩
      simp [dyadicTowerVal]
    · obtain ⟨ds, seed, hs2, hsM, hds, hval⟩ := ih (by omega)
      refine ⟨p :: ds, seed, hs2, hsM, ?_, ?_⟩
      · intro d hd
        simp only [List.mem_cons] at hd
        rcases hd with hd_eq | hrest
        · rw [hd_eq]; exact ⟨by omega, le_max_right 4 p⟩
        · exact hds d hrest
      · simp only [dyadicTowerVal, hval]
        rw [mul_pow, ← pow_mul, ← pow_mul, pow_succ']
        ring
  | @bit_zero_d0 a' b' hnz _ ih =>
    intro _
    obtain ⟨ds, seed, hs2, hsM, hds, hval⟩ := ih hnz
    refine ⟨1 :: ds, seed, hs2, hsM, ?_, ?_⟩
    · intro d hd
      simp only [List.mem_cons] at hd
      rcases hd with rfl | hrest
      · exact ⟨le_rfl, by omega⟩
      · exact hds d hrest
    · simp only [dyadicTowerVal, hval, one_mul]
      rw [mul_pow, ← pow_mul, ← pow_mul]
      ring
  | @bit_zero_d1 a' b' _ ih =>
    intro _
    by_cases h0 : a' = 0 ∧ b' = 0
    · rw [h0.1, h0.2]
      refine ⟨[], 2, le_rfl, by omega, by simp, ?_⟩
      simp [dyadicTowerVal]
    · obtain ⟨ds, seed, hs2, hsM, hds, hval⟩ := ih (by omega)
      refine ⟨2 :: ds, seed, hs2, hsM, ?_, ?_⟩
      · intro d hd
        simp only [List.mem_cons] at hd
        rcases hd with rfl | hrest
        · exact ⟨by omega, by omega⟩
        · exact hds d hrest
      · simp only [dyadicTowerVal, hval]
        rw [mul_pow, ← pow_mul, ← pow_mul, pow_succ']
        ring
  | @bit_zero_d2 a' b' _ ih =>
    intro _
    by_cases h0 : a' = 0 ∧ b' = 0
    · rw [h0.1, h0.2]
      refine ⟨[], 4, by omega, le_max_left 4 p, by simp, ?_⟩
      simp [dyadicTowerVal]
    · obtain ⟨ds, seed, hs2, hsM, hds, hval⟩ := ih (by omega)
      refine ⟨4 :: ds, seed, hs2, hsM, ?_, ?_⟩
      · intro d hd
        simp only [List.mem_cons] at hd
        rcases hd with rfl | hrest
        · exact ⟨by omega, le_max_left 4 p⟩
        · exact hds d hrest
      · simp only [dyadicTowerVal, hval]
        have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
        rw [mul_pow, ← pow_mul, ← pow_mul, pow_add, h4]
        ring

theorem hyperbinaryRadical_two_pow_mul_pow_le {a b p : ℕ}
    (hp : 2 ≤ p) (hab : a ≠ 0 ∨ b ≠ 0) (h : HyperbinaryAvoids a b) :
    hyperbinaryRadical (2 ^ a * p ^ b) ≤ max 4 p := by
  obtain ⟨ds, seed, hs2, hsM, hds, hval⟩ := exists_tower_of_hyperbinaryAvoids p hp h hab
  exact hyperbinaryRadical_le_of_tower hs2 hsM hds hval

private theorem two_pow_mul_three_pow_inj {a₁ b₁ a₂ b₂ : ℕ}
    (heq : 2 ^ a₁ * 3 ^ b₁ = 2 ^ a₂ * 3 ^ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have h2_ne : ∀ k : ℕ, (2 : ℕ) ^ k ≠ 0 := fun k => pow_ne_zero k (by decide)
  have h3_ne : ∀ k : ℕ, (3 : ℕ) ^ k ≠ 0 := fun k => pow_ne_zero k (by decide)
  have hf2 := congrArg (fun n : ℕ => n.factorization 2) heq
  have hf3 := congrArg (fun n : ℕ => n.factorization 3) heq
  rw [Nat.factorization_mul (h2_ne a₁) (h3_ne b₁),
      Nat.factorization_mul (h2_ne a₂) (h3_ne b₂)] at hf2 hf3
  simp only [Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two,
    Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same] at hf2 hf3
  have h32 : (Finsupp.single 3 b₁) 2 = 0 := Finsupp.single_eq_of_ne (by decide)
  have h32' : (Finsupp.single 3 b₂) 2 = 0 := Finsupp.single_eq_of_ne (by decide)
  have h23 : (Finsupp.single 2 a₁) 3 = 0 := Finsupp.single_eq_of_ne (by decide)
  have h23' : (Finsupp.single 2 a₂) 3 = 0 := Finsupp.single_eq_of_ne (by decide)
  omega

private theorem factor_three_smooth_of_dvd {m a b : ℕ}
    (hm1 : 1 ≤ m) (hdvd : m ∣ 2 ^ a * 3 ^ b) :
    m = 2 ^ (m.factorization 2) * 3 ^ (m.factorization 3) := by
  have hm0 : m ≠ 0 := by omega
  have hfact := prod_primeFactors_pow_factorization hm0
  conv_lhs => rw [← hfact]
  have hsub : m.primeFactors ⊆ ({2, 3} : Finset ℕ) := by
    intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors hp
    have hp_prod : p ∣ 2 ^ a * 3 ^ b := dvd_trans hpm hdvd
    rcases hp_prime.dvd_mul.mp hp_prod with h2 | h3
    · have hp2 : p = 2 := (Nat.dvd_prime Nat.prime_two).mp (hp_prime.dvd_of_dvd_pow h2) |>.resolve_left hp_prime.ne_one
      simp [hp2]
    · have hp3 : p = 3 := (Nat.dvd_prime Nat.prime_three).mp (hp_prime.dvd_of_dvd_pow h3) |>.resolve_left hp_prime.ne_one
      simp [hp3]
  have hprod_sub :
      m.primeFactors.prod (fun p => p ^ (m.factorization p)) =
        ({2, 3} : Finset ℕ).prod (fun p => p ^ (m.factorization p)) := by
    refine Finset.prod_subset hsub fun p _ hpnot => ?_
    have h0 : m.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hpnot)
    simp [h0]
  rw [hprod_sub, Finset.prod_pair (by decide)]

private theorem dyadicTowerVal_ge_two {ds : List ℕ} {seed : ℕ}
    (hs2 : 2 ≤ seed) (hds : ∀ d ∈ ds, 1 ≤ d) :
    2 ≤ dyadicTowerVal ds seed := by
  induction ds with
  | nil => exact hs2
  | cons d ds ih =>
    have hd1 : 1 ≤ d := hds d (List.mem_cons_self ..)
    have hsub : 2 ≤ dyadicTowerVal ds seed := ih (fun x hx => hds x (List.mem_cons_of_mem d hx))
    simp only [dyadicTowerVal]
    nlinarith

private theorem hyperbinaryAvoids_of_tower_le_four :
    ∀ (ds : List ℕ) (seed a b : ℕ),
      2 ≤ seed → seed ≤ 4 →
      (∀ d ∈ ds, 1 ≤ d ∧ d ≤ 4) →
      dyadicTowerVal ds seed = 2 ^ a * 3 ^ b →
      HyperbinaryAvoids a b := by
  intro ds
  induction ds with
  | nil =>
    intro seed a b hs2 hs4 _ hval
    simp only [dyadicTowerVal] at hval
    interval_cases seed
    · have heq : 2 ^ 1 * 3 ^ 0 = 2 ^ a * 3 ^ b := by simpa using hval
      have ⟨ha, hb⟩ := two_pow_mul_three_pow_inj heq
      rw [← ha, ← hb]
      exact HyperbinaryAvoids.bit_zero_d1 HyperbinaryAvoids.zero
    · have heq : 2 ^ 0 * 3 ^ 1 = 2 ^ a * 3 ^ b := by simpa using hval
      have ⟨ha, hb⟩ := two_pow_mul_three_pow_inj heq
      rw [← ha, ← hb]
      exact HyperbinaryAvoids.bit_one HyperbinaryAvoids.zero
    · have heq : 2 ^ 2 * 3 ^ 0 = 2 ^ a * 3 ^ b := by simpa using hval
      have ⟨ha, hb⟩ := two_pow_mul_three_pow_inj heq
      rw [← ha, ← hb]
      exact HyperbinaryAvoids.bit_zero_d2 HyperbinaryAvoids.zero
  | cons d ds ih =>
    intro seed a b hs2 hs4 hds hval
    have ⟨hd1, hd4⟩ := hds d (List.mem_cons_self ..)
    have hds_sub : ∀ x ∈ ds, 1 ≤ x ∧ x ≤ 4 := fun x hx => hds x (List.mem_cons_of_mem d hx)
    simp only [dyadicTowerVal] at hval
    set m := dyadicTowerVal ds seed
    have hm2 : 2 ≤ m := dyadicTowerVal_ge_two hs2 (fun x hx => (hds_sub x hx).1)
    have hmdvd : m ∣ 2 ^ a * 3 ^ b := by
      refine ⟨d * m, ?_⟩
      rw [← hval]; ring
    set u := m.factorization 2
    set v := m.factorization 3
    have hm_eq : m = 2 ^ u * 3 ^ v := factor_three_smooth_of_dvd (by omega) hmdvd
    have huv_nz : u ≠ 0 ∨ v ≠ 0 := by
      by_cases hu : u = 0
      · right
        intro hv
        rw [hu, hv] at hm_eq
        omega
      · exact Or.inl hu
    have hih : HyperbinaryAvoids u v := ih seed u v hs2 hs4 hds_sub hm_eq
    rw [hm_eq] at hval
    interval_cases d
    · have heq : 2 ^ (2 * u) * 3 ^ (2 * v) = 2 ^ a * 3 ^ b := by
        calc 2 ^ (2 * u) * 3 ^ (2 * v) = 1 * (2 ^ u * 3 ^ v) ^ 2 := by ring
          _ = 2 ^ a * 3 ^ b := hval
      have ⟨ha, hb⟩ := two_pow_mul_three_pow_inj heq
      rw [← ha, ← hb]
      exact HyperbinaryAvoids.bit_zero_d0 huv_nz hih
    · have heq : 2 ^ (2 * u + 1) * 3 ^ (2 * v) = 2 ^ a * 3 ^ b := by
        calc 2 ^ (2 * u + 1) * 3 ^ (2 * v) = 2 * (2 ^ u * 3 ^ v) ^ 2 := by ring
          _ = 2 ^ a * 3 ^ b := hval
      have ⟨ha, hb⟩ := two_pow_mul_three_pow_inj heq
      rw [← ha, ← hb]
      exact HyperbinaryAvoids.bit_zero_d1 hih
    · have heq : 2 ^ (2 * u) * 3 ^ (2 * v + 1) = 2 ^ a * 3 ^ b := by
        calc 2 ^ (2 * u) * 3 ^ (2 * v + 1) = 3 * (2 ^ u * 3 ^ v) ^ 2 := by ring
          _ = 2 ^ a * 3 ^ b := hval
      have ⟨ha, hb⟩ := two_pow_mul_three_pow_inj heq
      rw [← ha, ← hb]
      exact HyperbinaryAvoids.bit_one hih
    · have heq : 2 ^ (2 * u + 2) * 3 ^ (2 * v) = 2 ^ a * 3 ^ b := by
        calc 2 ^ (2 * u + 2) * 3 ^ (2 * v) = 4 * (2 ^ u * 3 ^ v) ^ 2 := by ring
          _ = 2 ^ a * 3 ^ b := hval
      have ⟨ha, hb⟩ := two_pow_mul_three_pow_inj heq
      rw [← ha, ← hb]
      exact HyperbinaryAvoids.bit_zero_d2 hih

/-- **Exact Hyperbinary Radical Characterization on `2 ^ a * 3 ^ b`**:
for every `(a, b) ≠ (0, 0)`, `hyperbinaryRadical (2 ^ a * 3 ^ b) ≤ 4 ↔ HyperbinaryAvoids a b`. -/
theorem hyperbinaryRadical_two_pow_mul_three_pow_le_four_iff {a b : ℕ}
    (hab : a ≠ 0 ∨ b ≠ 0) :
    hyperbinaryRadical (2 ^ a * 3 ^ b) ≤ 4 ↔ HyperbinaryAvoids a b := by
  constructor
  · intro hle
    have hq2 : 2 ≤ 2 ^ a * 3 ^ b := by
      rcases hab with ha | hb
      · have h1 : 2 ≤ 2 ^ a := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
        have h2 : 1 ≤ 3 ^ b := Nat.one_le_pow b 3 (by decide)
        nlinarith
      · have h1 : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
        have h2 : 3 ≤ 3 ^ b := le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
        nlinarith
    obtain ⟨ds, seed, hs2, hsR, hds, hval⟩ := hyperbinaryRadical_mem hq2
    exact hyperbinaryAvoids_of_tower_le_four ds seed a b hs2 (le_trans hsR hle)
      (fun d hd => ⟨(hds d hd).1, le_trans (hds d hd).2 hle⟩) hval
  · intro hav
    simpa using hyperbinaryRadical_two_pow_mul_pow_le (p := 3) (by decide) hab hav

private theorem even_mod_two_mul_ne_pred (x M : ℕ) (hM : 1 ≤ M) :
    (2 * x) % (2 * M) ≠ 2 * M - 1 := by
  rw [Nat.mul_mod_mul_left]
  omega

private theorem odd_mod_two_mul_eq (x M : ℕ) (hM : 1 ≤ M) :
    (2 * x + 1) % (2 * M) = 2 * (x % M) + 1 := by
  have hlt : x % M < M := Nat.mod_lt x (by omega)
  have hdiv : 2 * x + 1 = 2 * (x % M) + 1 + (2 * M) * (x / M) := by
    have := Nat.div_add_mod x M
    linarith
  conv_lhs => rw [hdiv]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- **Exact Congruence Characterization of `HyperbinaryAvoids a (2 ^ k)`**:
`a` admits a `{0, 1, 2}`-hyperbinary representation avoiding bit `k` if and only if
`a % 2 ^ (k + 1) ≠ 2 ^ (k + 1) - 1`. -/
theorem hyperbinaryAvoids_two_pow_iff (a k : ℕ) :
    HyperbinaryAvoids a (2 ^ k) ↔ a % 2 ^ (k + 1) ≠ 2 ^ (k + 1) - 1 := by
  induction k generalizing a with
  | zero =>
    have h20 : (2 : ℕ) ^ 0 = 1 := rfl
    have h21 : (2 : ℕ) ^ (0 + 1) = 2 := rfl
    rw [h20, h21]
    constructor
    · intro h
      have haux : ∀ x y : ℕ, HyperbinaryAvoids x y → y = 1 → x % 2 ≠ 2 - 1 := by
        intro x y hxy hy
        cases hxy <;> omega
      exact haux a 1 h rfl
    · intro hmod
      have ha_eq : a = 2 * (a / 2) := by omega
      have h1 : (1 : ℕ) = 2 * 0 + 1 := rfl
      rw [ha_eq, h1]
      exact HyperbinaryAvoids.bit_one (hyperbinaryAvoids_zero_right (a / 2))
  | succ k ih =>
    have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
    have hpow3 : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by rw [pow_succ, mul_comm]
    have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have hM_ge2 : 2 ≤ 2 ^ (k + 1) := by omega
    rw [hpow3]
    constructor
    · intro h
      have haux : ∀ x y : ℕ, HyperbinaryAvoids x y → y = 2 * 2 ^ k →
          x % (2 * 2 ^ (k + 1)) ≠ 2 * 2 ^ (k + 1) - 1 := by
        intro x y hxy hy
        cases hxy with
        | zero => omega
        | bit_one _ => omega
        | @bit_zero_d0 a' _ _ _ =>
          exact even_mod_two_mul_ne_pred a' (2 ^ (k + 1)) (by omega)
        | @bit_zero_d1 a' b' h' =>
          have hb' : b' = 2 ^ k := by omega
          subst hb'
          have hrec : a' % 2 ^ (k + 1) ≠ 2 ^ (k + 1) - 1 := (ih a').mp h'
          rw [odd_mod_two_mul_eq a' (2 ^ (k + 1)) (by omega)]
          omega
        | @bit_zero_d2 a' _ _ =>
          have hrew : 2 * a' + 2 = 2 * (a' + 1) := by ring
          rw [hrew]
          exact even_mod_two_mul_ne_pred (a' + 1) (2 ^ (k + 1)) (by omega)
      exact haux a (2 ^ (k + 1)) h hpow2
    · intro hmod
      by_cases hodd : a % 2 = 1
      · have ha_eq : a = 2 * (a / 2) + 1 := by omega
        have hmod_odd : (2 * (a / 2) + 1) % (2 * 2 ^ (k + 1)) = 2 * ((a / 2) % 2 ^ (k + 1)) + 1 :=
          odd_mod_two_mul_eq (a / 2) (2 ^ (k + 1)) (by omega)
        rw [ha_eq, hmod_odd] at hmod
        have hsub_mod : (a / 2) % 2 ^ (k + 1) ≠ 2 ^ (k + 1) - 1 := by omega
        rw [ha_eq, hpow2]
        exact HyperbinaryAvoids.bit_zero_d1 ((ih (a / 2)).mpr hsub_mod)
      · by_cases hhalf : (a / 2) % 2 ^ (k + 1) ≠ 2 ^ (k + 1) - 1
        · have ha_eq : a = 2 * (a / 2) := by omega
          rw [ha_eq, hpow2]
          exact HyperbinaryAvoids.bit_zero_d0 (Or.inr (by omega)) ((ih (a / 2)).mpr hhalf)
        · have hhalf_eq : (a / 2) % 2 ^ (k + 1) = 2 ^ (k + 1) - 1 := by
            by_contra hne; exact hhalf hne
          have ha2_ge : 2 ^ (k + 1) - 1 ≤ a / 2 :=
            le_trans (le_of_eq hhalf_eq.symm) (Nat.mod_le _ _)
          have ha2_pos : 1 ≤ a / 2 := by omega
          have ha_eq : a = 2 * (a / 2 - 1) + 2 := by omega
          have hpred_mod : (a / 2 - 1) % 2 ^ (k + 1) ≠ 2 ^ (k + 1) - 1 := by
            have hdiv : a / 2 = (2 ^ (k + 1) - 1) + 2 ^ (k + 1) * ((a / 2) / 2 ^ (k + 1)) := by
              have := Nat.div_add_mod (a / 2) (2 ^ (k + 1))
              omega
            have hdiv1 : a / 2 - 1 = (2 ^ (k + 1) - 2) + 2 ^ (k + 1) * ((a / 2) / 2 ^ (k + 1)) := by
              omega
            rw [hdiv1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
            omega
          rw [ha_eq, hpow2]
          exact HyperbinaryAvoids.bit_zero_d2 ((ih (a / 2 - 1)).mpr hpred_mod)

/-! ### Section 5. Concrete Smooth & Dyadic-Cone Zaremba Corollaries (Bounds `3`, `4`, and `5`) -/

/-- **Bound `3` on Mixed `2 ^ a * 3 ^ b` Denominators**: whenever `(a, b) ≠ (0, 0)` and
`HyperbinaryAvoids a b`, `2 ^ a * 3 ^ b` has a coprime fraction with all partial quotients `≤ 3`
(sharpening Shulga's bound `5` to the optimal bound `3`). -/
theorem zarembaBounded_two_pow_mul_three_pow_three {a b : ℕ}
    (hab : a ≠ 0 ∨ b ≠ 0) (hav : HyperbinaryAvoids a b) :
    ZarembaBounded (2 ^ a * 3 ^ b) 3 := by
  have hq2 : 2 ≤ 2 ^ a * 3 ^ b := by
    rcases hab with ha | hb
    · have h1 : 2 ≤ 2 ^ a := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
      have h2 : 1 ≤ 3 ^ b := Nat.one_le_pow b 3 (by decide)
      nlinarith
    · have h1 : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
      have h2 : 3 ≤ 3 ^ b := le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
      nlinarith
  have hhr : hyperbinaryRadical (2 ^ a * 3 ^ b) ≤ 4 :=
    (hyperbinaryRadical_two_pow_mul_three_pow_le_four_iff hab).mpr hav
  exact zarembaBounded_of_hyperbinaryRadical_le hq2 le_rfl hhr

/-- **Density `(1 - 2^{-(k+1)})` Bound `3` on `2 ^ a * 3 ^ (2 ^ k)`**: for every `k : ℕ` and every
`a : ℕ` with `a % 2 ^ (k + 1) ≠ 2 ^ (k + 1) - 1`, `ZarembaBounded (2 ^ a * 3 ^ (2 ^ k)) 3`. -/
theorem zarembaBounded_two_pow_mul_three_dyadic_three (a k : ℕ)
    (hmod : a % 2 ^ (k + 1) ≠ 2 ^ (k + 1) - 1) :
    ZarembaBounded (2 ^ a * 3 ^ (2 ^ k)) 3 := by
  have h2k : 2 ^ k ≠ 0 := pow_ne_zero k (by decide)
  exact zarembaBounded_two_pow_mul_three_pow_three (Or.inr h2k)
    ((hyperbinaryAvoids_two_pow_iff a k).mpr hmod)

/-- **Bound `4` on Mixed `2 ^ a * 5 ^ c` Denominators**: whenever `(a, c) ≠ (0, 0)` and
`HyperbinaryAvoids a c`, `ZarembaBounded (2 ^ a * 5 ^ c) 4` (sharpening Shulga's bound `9` to `4`). -/
theorem zarembaBounded_two_pow_mul_five_pow_four {a c : ℕ}
    (hac : a ≠ 0 ∨ c ≠ 0) (hav : HyperbinaryAvoids a c) :
    ZarembaBounded (2 ^ a * 5 ^ c) 4 := by
  have hq2 : 2 ≤ 2 ^ a * 5 ^ c := by
    rcases hac with ha | hc
    · have h1 : 2 ≤ 2 ^ a := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
      have h2 : 1 ≤ 5 ^ c := Nat.one_le_pow c 5 (by decide)
      nlinarith
    · have h1 : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
      have h2 : 5 ≤ 5 ^ c := le_trans (by decide : 5 ≤ 5 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
      nlinarith
  have hhr : hyperbinaryRadical (2 ^ a * 5 ^ c) ≤ 5 := by
    simpa using hyperbinaryRadical_two_pow_mul_pow_le (p := 5) (by decide) hac hav
  exact zarembaBounded_of_hyperbinaryRadical_le hq2 (by decide) hhr

/-- **Density `(1 - 2^{-(k+1)})` Bound `4` on `2 ^ a * 5 ^ (2 ^ k)`**: for every `k : ℕ` and every
`a : ℕ` with `a % 2 ^ (k + 1) ≠ 2 ^ (k + 1) - 1`, `ZarembaBounded (2 ^ a * 5 ^ (2 ^ k)) 4`. -/
theorem zarembaBounded_two_pow_mul_five_dyadic_four (a k : ℕ)
    (hmod : a % 2 ^ (k + 1) ≠ 2 ^ (k + 1) - 1) :
    ZarembaBounded (2 ^ a * 5 ^ (2 ^ k)) 4 := by
  have h2k : 2 ^ k ≠ 0 := pow_ne_zero k (by decide)
  exact zarembaBounded_two_pow_mul_five_pow_four (Or.inr h2k)
    ((hyperbinaryAvoids_two_pow_iff a k).mpr hmod)

/-- Every joint `5`-smooth hyperbinary triple `(a, b, c) ≠ (0, 0, 0)` realizes a dyadic folding
tower with digits in `{1, 2, 3, 4, 5, 6}`, certifying `hyperbinaryRadical (2^a * 3^b * 5^c) ≤ 6`. -/
theorem exists_tower_of_hyperbinarySmooth5 {a b c : ℕ}
    (h : HyperbinarySmooth5 a b c) :
    (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
      ∃ (ds : List ℕ) (seed : ℕ),
        2 ≤ seed ∧ seed ≤ 6 ∧
          (∀ d ∈ ds, 1 ≤ d ∧ d ≤ 6) ∧
          dyadicTowerVal ds seed = 2 ^ a * 3 ^ b * 5 ^ c := by
  induction h with
  | zero =>
    intro hnz
    rcases hnz with h0 | h0 | h0 <;> exact absurd rfl h0
  | @five_bit a' b' c' _ ih =>
    intro _
    by_cases h0 : a' = 0 ∧ b' = 0 ∧ c' = 0
    · rw [h0.1, h0.2.1, h0.2.2]
      exact ⟨[], 5, by decide, by decide, by simp, by simp [dyadicTowerVal]⟩
    · obtain ⟨ds, seed, hs2, hs6, hds, hval⟩ := ih (by omega)
      refine ⟨5 :: ds, seed, hs2, hs6, ?_, ?_⟩
      · intro d hd; simp only [List.mem_cons] at hd
        rcases hd with rfl | hr; · exact ⟨by decide, by decide⟩
        · exact hds d hr
      · simp only [dyadicTowerVal, hval]
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, pow_succ']
        ring
  | @three_d0 a' b' c' _ ih =>
    intro _
    by_cases h0 : a' = 0 ∧ b' = 0 ∧ c' = 0
    · rw [h0.1, h0.2.1, h0.2.2]
      exact ⟨[], 3, by decide, by decide, by simp, by simp [dyadicTowerVal]⟩
    · obtain ⟨ds, seed, hs2, hs6, hds, hval⟩ := ih (by omega)
      refine ⟨3 :: ds, seed, hs2, hs6, ?_, ?_⟩
      · intro d hd; simp only [List.mem_cons] at hd
        rcases hd with rfl | hr; · exact ⟨by decide, by decide⟩
        · exact hds d hr
      · simp only [dyadicTowerVal, hval]
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, pow_succ']
        ring
  | @three_d1 a' b' c' _ ih =>
    intro _
    by_cases h0 : a' = 0 ∧ b' = 0 ∧ c' = 0
    · rw [h0.1, h0.2.1, h0.2.2]
      exact ⟨[], 6, by decide, by decide, by simp, by simp [dyadicTowerVal]⟩
    · obtain ⟨ds, seed, hs2, hs6, hds, hval⟩ := ih (by omega)
      refine ⟨6 :: ds, seed, hs2, hs6, ?_, ?_⟩
      · intro d hd; simp only [List.mem_cons] at hd
        rcases hd with rfl | hr; · exact ⟨by decide, by decide⟩
        · exact hds d hr
      · simp only [dyadicTowerVal, hval]
        have h6 : (6 : ℕ) = 2 * 3 := rfl
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, pow_succ', pow_succ', h6]
        ring
  | @clear_d0 a' b' c' hnz _ ih =>
    intro _
    obtain ⟨ds, seed, hs2, hs6, hds, hval⟩ := ih hnz
    refine ⟨1 :: ds, seed, hs2, hs6, ?_, ?_⟩
    · intro d hd; simp only [List.mem_cons] at hd
      rcases hd with rfl | hr; · exact ⟨by decide, by decide⟩
      · exact hds d hr
    · simp only [dyadicTowerVal, hval, one_mul]
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
      ring
  | @clear_d1 a' b' c' _ ih =>
    intro _
    by_cases h0 : a' = 0 ∧ b' = 0 ∧ c' = 0
    · rw [h0.1, h0.2.1, h0.2.2]
      exact ⟨[], 2, by decide, by decide, by simp, by simp [dyadicTowerVal]⟩
    · obtain ⟨ds, seed, hs2, hs6, hds, hval⟩ := ih (by omega)
      refine ⟨2 :: ds, seed, hs2, hs6, ?_, ?_⟩
      · intro d hd; simp only [List.mem_cons] at hd
        rcases hd with rfl | hr; · exact ⟨by decide, by decide⟩
        · exact hds d hr
      · simp only [dyadicTowerVal, hval]
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, pow_succ']
        ring
  | @clear_d2 a' b' c' _ ih =>
    intro _
    by_cases h0 : a' = 0 ∧ b' = 0 ∧ c' = 0
    · rw [h0.1, h0.2.1, h0.2.2]
      exact ⟨[], 4, by decide, by decide, by simp, by simp [dyadicTowerVal]⟩
    · obtain ⟨ds, seed, hs2, hs6, hds, hval⟩ := ih (by omega)
      refine ⟨4 :: ds, seed, hs2, hs6, ?_, ?_⟩
      · intro d hd; simp only [List.mem_cons] at hd
        rcases hd with rfl | hr; · exact ⟨by decide, by decide⟩
        · exact hds d hr
      · simp only [dyadicTowerVal, hval]
        have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, pow_add, h4]
        ring

/-- **Three-Parameter `5`-Smooth Zaremba Theorem at Bound `5`**: for every `(a, b, c) ≠ (0, 0, 0)`
satisfying `HyperbinarySmooth5 a b c`, `ZarembaBounded (2 ^ a * 3 ^ b * 5 ^ c) 5` (slashing
Shulga's bound `rad(2^a 3^b 5^c) - 1 = 29` down to Zaremba's sharp conjectured bound `5`). -/
theorem zarembaBounded_five_smooth_five {a b c : ℕ}
    (hnz : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) (hs : HyperbinarySmooth5 a b c) :
    ZarembaBounded (2 ^ a * 3 ^ b * 5 ^ c) 5 := by
  obtain ⟨ds, seed, hs2, hs6, hds, hval⟩ := exists_tower_of_hyperbinarySmooth5 hs hnz
  have hq2 : 2 ≤ 2 ^ a * 3 ^ b * 5 ^ c := by
    rw [← hval]
    exact dyadicTowerVal_ge_two hs2 (fun d hd => (hds d hd).1)
  have hhr : hyperbinaryRadical (2 ^ a * 3 ^ b * 5 ^ c) ≤ 6 :=
    hyperbinaryRadical_le_of_tower hs2 hs6 hds hval
  exact zarembaBounded_of_hyperbinaryRadical_le hq2 (by decide) hhr

/-- **Three-Prime Bound-`3` Cone over `5`** (`topSeedCost 5 = 3`): every dyadic tower
`dyadicTowerVal ds 5` with multipliers `d ∈ {1, 2, 3, 4}` satisfies `ZarembaBounded q 3`; in
particular `ZarembaBounded (5 ^ (2 ^ N)) 3` for all `N : ℕ` (sharpening Niederreiter's bound `4`
on powers of `5` to `3` on all dyadic powers). -/
theorem zarembaBounded_five_dyadic_cone_three {ds : List ℕ}
    (hds : ∀ d ∈ ds, 1 ≤ d ∧ d ≤ 4) :
    ZarembaBounded (dyadicTowerVal ds 5) 3 :=
  zarembaBounded_of_dyadicTower (by decide) (by decide) hds

theorem zarembaBounded_five_dyadic_pow_three (N : ℕ) :
    ZarembaBounded (5 ^ (2 ^ N)) 3 := by
  rw [← dyadicTowerVal_replicate_one N 5]
  exact zarembaBounded_five_dyadic_cone_three fun d hd => by
    rw [List.mem_replicate.mp hd |>.2]; decide

/-- **Four-Prime Bound-`4` Cone over `7`** (`topSeedCost 7 = 4`): every dyadic tower
`dyadicTowerVal ds 7` with multipliers `d ∈ {1, 2, 3, 4, 5}` satisfies `ZarembaBounded q 4`; in
particular `ZarembaBounded (7 ^ (2 ^ N)) 4` for all `N : ℕ`. -/
theorem zarembaBounded_seven_dyadic_cone_four {ds : List ℕ}
    (hds : ∀ d ∈ ds, 1 ≤ d ∧ d ≤ 5) :
    ZarembaBounded (dyadicTowerVal ds 7) 4 :=
  zarembaBounded_of_dyadicTower (by decide) (by decide) hds

theorem zarembaBounded_seven_dyadic_pow_four (N : ℕ) :
    ZarembaBounded (7 ^ (2 ^ N)) 4 := by
  rw [← dyadicTowerVal_replicate_one N 7]
  exact zarembaBounded_seven_dyadic_cone_four fun d hd => by
    rw [List.mem_replicate.mp hd |>.2]; decide

/-- **Factor-of-`2` Odd Dyadic-Power Reduction**: for every odd integer `m ≥ 5` and every `N : ℕ`,
`ZarembaBounded (m ^ (2 ^ N)) ((m + 1) / 2)` (vs. Shulga's `rad(m) - 1`, halving `p - 1` for every
odd prime `p ≥ 5`). -/
theorem zarembaBounded_odd_dyadic_pow {m : ℕ} (hm5 : 5 ≤ m) (hodd : m % 2 = 1) (N : ℕ) :
    ZarembaBounded (m ^ (2 ^ N)) ((m + 1) / 2) := by
  rw [← dyadicTowerVal_replicate_one N m]
  have hcost : topSeedCost m = (m + 1) / 2 := by
    have hnot4 : ¬ m ≤ 4 := by omega
    have hne6 : m ≠ 6 := by omega
    simp [topSeedCost, hnot4, hne6, hodd]
  refine zarembaBounded_of_dyadicTower (by omega) (le_of_eq hcost) fun d hd => ?_
  rw [List.mem_replicate.mp hd |>.2]
  exact ⟨le_rfl, by omega⟩

/-- **Factor-of-`4` Divisible-by-`4` Dyadic-Power Reduction**: for every `k ≥ 2` and `N : ℕ`,
`ZarembaBounded ((4 * k) ^ (2 ^ N)) (max 3 (k - 1))`. -/
theorem zarembaBounded_four_mul_dyadic_pow {k : ℕ} (hk2 : 2 ≤ k) (N : ℕ) :
    ZarembaBounded ((4 * k) ^ (2 ^ N)) (max 3 (k - 1)) := by
  rw [← dyadicTowerVal_replicate_one N (4 * k)]
  have hcost : topSeedCost (4 * k) = max 3 (k - 1) := by
    have hnot4 : ¬ 4 * k ≤ 4 := by omega
    have hne6 : 4 * k ≠ 6 := by omega
    have hodd : ¬ (4 * k) % 2 = 1 := by omega
    have hmod4 : (4 * k) % 4 = 0 := by omega
    have hdiv : (4 * k) / 4 = k := by omega
    simp [topSeedCost, hnot4, hne6, hodd, hmod4, hdiv]
  refine zarembaBounded_of_dyadicTower (by omega) (le_of_eq hcost) fun d hd => ?_
  rw [List.mem_replicate.mp hd |>.2]
  exact ⟨le_rfl, by omega⟩

/-- **Factor-of-`8` (`6 mod 8`) Dyadic-Power Reduction**: for every `j ≥ 1` and `N : ℕ`,
`ZarembaBounded ((8 * j + 6) ^ (2 ^ N)) (max 5 j)`. -/
theorem zarembaBounded_eight_mod_six_dyadic_pow {j : ℕ} (hj1 : 1 ≤ j) (N : ℕ) :
    ZarembaBounded ((8 * j + 6) ^ (2 ^ N)) (max 5 j) := by
  rw [← dyadicTowerVal_replicate_one N (8 * j + 6)]
  have hcost : topSeedCost (8 * j + 6) = max 5 j := by
    have hnot4 : ¬ 8 * j + 6 ≤ 4 := by omega
    have hne6 : 8 * j + 6 ≠ 6 := by omega
    have hodd : ¬ (8 * j + 6) % 2 = 1 := by omega
    have hmod4 : ¬ (8 * j + 6) % 4 = 0 := by omega
    have hne10 : 8 * j + 6 ≠ 10 := by omega
    have hmod8 : (8 * j + 6) % 8 = 6 := by omega
    simp only [topSeedCost, hnot4, hne6, hodd, hmod4, hne10, hmod8, ↓reduceIte]
    omega
  refine zarembaBounded_of_dyadicTower (by omega) (le_of_eq hcost) fun d hd => ?_
  rw [List.mem_replicate.mp hd |>.2]
  exact ⟨le_rfl, by omega⟩

/-- **Factor-of-`8` (`2 mod 8`) Dyadic-Power Reduction**: for every `j ≥ 1` and `N : ℕ`,
`ZarembaBounded ((8 * j + 10) ^ (2 ^ N)) (max 4 j)`. -/
theorem zarembaBounded_eight_mod_two_dyadic_pow {j : ℕ} (hj1 : 1 ≤ j) (N : ℕ) :
    ZarembaBounded ((8 * j + 10) ^ (2 ^ N)) (max 4 j) := by
  rw [← dyadicTowerVal_replicate_one N (8 * j + 10)]
  have hcost : topSeedCost (8 * j + 10) = max 4 j := by
    have hnot4 : ¬ 8 * j + 10 ≤ 4 := by omega
    have hne6 : 8 * j + 10 ≠ 6 := by omega
    have hodd : ¬ (8 * j + 10) % 2 = 1 := by omega
    have hmod4 : ¬ (8 * j + 10) % 4 = 0 := by omega
    have hne10 : 8 * j + 10 ≠ 10 := by omega
    have hmod8 : ¬ (8 * j + 10) % 8 = 6 := by omega
    simp only [topSeedCost, hnot4, hne6, hodd, hmod4, hne10, hmod8, ↓reduceIte]
    omega
  refine zarembaBounded_of_dyadicTower (by omega) (le_of_eq hcost) fun d hd => ?_
  rw [List.mem_replicate.mp hd |>.2]
  exact ⟨le_rfl, by omega⟩

/-- Whenever every `1`-bit of `c` is `0` in both `a` and `b`, `(a, b, c)` satisfies
`HyperbinarySmooth5 a b c` (without even needing `clear_d2` carries; `clear_d2` strictly enlarges
this set further). -/
theorem hyperbinarySmooth5_of_five_bit_disjoint (a b c : ℕ)
    (hdisj : ∀ i : ℕ, c.testBit i = true → a.testBit i = false ∧ b.testBit i = false) :
    HyperbinarySmooth5 a b c := by
  suffices h : ∀ s a b c : ℕ, a + b + c = s →
      (∀ i : ℕ, c.testBit i = true → a.testBit i = false ∧ b.testBit i = false) →
      HyperbinarySmooth5 a b c from
    h (a + b + c) a b c rfl hdisj
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro a b c hs hdisj
    by_cases h0 : a = 0 ∧ b = 0 ∧ c = 0
    · rw [h0.1, h0.2.1, h0.2.2]; exact HyperbinarySmooth5.zero
    · have hsub : ∀ i : ℕ, (c / 2).testBit i = true →
          (a / 2).testBit i = false ∧ (b / 2).testBit i = false := by
        intro i hci
        rw [← Nat.testBit_succ] at hci
        have ⟨hai, hbi⟩ := hdisj (i + 1) hci
        rw [Nat.testBit_succ] at hai hbi
        exact ⟨hai, hbi⟩
      have hlt : a / 2 + b / 2 + c / 2 < s := by omega
      have hrec := ih (a / 2 + b / 2 + c / 2) hlt (a / 2) (b / 2) (c / 2) rfl hsub
      have ha0 := testBit_zero_eq_decide a
      have hb0 := testBit_zero_eq_decide b
      have hc0 := testBit_zero_eq_decide c
      by_cases hco : c % 2 = 1
      · have hct : c.testBit 0 = true := by rw [hc0]; simp [hco]
        have ⟨haf, hbf⟩ := hdisj 0 hct
        rw [ha0] at haf
        rw [hb0] at hbf
        have hae : a % 2 = 0 := by have := of_decide_eq_false haf; omega
        have hbe : b % 2 = 0 := by have := of_decide_eq_false hbf; omega
        have ha_eq : a = 2 * (a / 2) := by omega
        have hb_eq : b = 2 * (b / 2) := by omega
        have hc_eq : c = 2 * (c / 2) + 1 := by omega
        rw [ha_eq, hb_eq, hc_eq]
        exact HyperbinarySmooth5.five_bit hrec
      · have hc_eq : c = 2 * (c / 2) := by omega
        by_cases hbo : b % 2 = 1
        · have hb_eq : b = 2 * (b / 2) + 1 := by omega
          by_cases hao : a % 2 = 1
          · have ha_eq : a = 2 * (a / 2) + 1 := by omega
            rw [ha_eq, hb_eq, hc_eq]
            exact HyperbinarySmooth5.three_d1 hrec
          · have ha_eq : a = 2 * (a / 2) := by omega
            rw [ha_eq, hb_eq, hc_eq]
            exact HyperbinarySmooth5.three_d0 hrec
        · have hb_eq : b = 2 * (b / 2) := by omega
          by_cases hao : a % 2 = 1
          · have ha_eq : a = 2 * (a / 2) + 1 := by omega
            rw [ha_eq, hb_eq, hc_eq]
            exact HyperbinarySmooth5.clear_d1 hrec
          · have ha_eq : a = 2 * (a / 2) := by omega
            have hnz : a / 2 ≠ 0 ∨ b / 2 ≠ 0 ∨ c / 2 ≠ 0 := by omega
            rw [ha_eq, hb_eq, hc_eq]
            exact HyperbinarySmooth5.clear_d0 hnz hrec

/-- **Strict Four-Level Separation Witness (`q = 240100 = 2^2 · 5^2 · 7^4`)**:
on the single integer `q = 240100`, all four radical bounds separate strictly:
`seedReducedBound 240100 ≤ 4 < hyperbinaryRadical 240100 - 1 = 6 < bitwiseRadical 240100 - 1 = 9 < radical 240100 - 1 = 69`,
and `ZarembaBounded 240100 4` holds. -/
theorem strict_four_level_hierarchy_240100 :
    seedReducedBound 240100 ≤ 4 ∧
    hyperbinaryRadical 240100 = 7 ∧
    bitwiseRadical 240100 = 10 ∧
    radical 240100 = 70 ∧
    ZarembaBounded 240100 4 := by
  have hsrad : seedReducedBound 240100 ≤ 4 :=
    seedReducedBound_le_of_tower (ds := [4, 5]) (seed := 7)
      (by decide) (by decide) (by decide) (by decide)
  have hhrad_le : hyperbinaryRadical 240100 ≤ 7 :=
    hyperbinaryRadical_le_of_tower (ds := [4, 5]) (seed := 7)
      (by decide) (by decide) (by decide) (by decide)
  have hhrad_ge : 7 ≤ hyperbinaryRadical 240100 := by
    obtain ⟨ds, seed, hs2, hsR, hds, hval⟩ := hyperbinaryRadical_mem (q := 240100) (by decide)
    have h7_dvd : 7 ∣ dyadicTowerVal ds seed := by rw [hval]; decide
    have h7_mem : ∀ l : List ℕ, 7 ∣ dyadicTowerVal l seed → 7 ∣ seed ∨ ∃ d ∈ l, 7 ∣ d := by
      intro l
      induction l with
      | nil => intro h; exact Or.inl h
      | cons d l ih =>
        intro h
        simp only [dyadicTowerVal] at h
        have hp7 : Nat.Prime 7 := by decide
        rcases hp7.dvd_mul.mp h with hd7 | hmsq7
        · exact Or.inr ⟨d, List.mem_cons_self .., hd7⟩
        · rcases ih (hp7.dvd_of_dvd_pow hmsq7) with hs7 | ⟨x, hx, hx7⟩
          · exact Or.inl hs7
          · exact Or.inr ⟨x, List.mem_cons_of_mem d hx, hx7⟩
    rcases h7_mem ds h7_dvd with hs7 | ⟨d, hd, hd7⟩
    · exact le_trans (Nat.le_of_dvd (by omega) hs7) hsR
    · have ⟨hd1, hdR⟩ := hds d hd
      exact le_trans (Nat.le_of_dvd (by omega) hd7) hdR
  have hfact_eq : (240100 : ℕ) = 2 ^ 2 * 5 ^ 2 * 7 ^ 4 := by decide
  have hpf : (240100 : ℕ).primeFactors = ({2, 5, 7} : Finset ℕ) := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hp, hdvd, _⟩
      rw [hfact_eq] at hdvd
      rcases hp.dvd_mul.mp hdvd with h25 | h7
      · rcases hp.dvd_mul.mp h25 with h2 | h5
        · left; exact (Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow h2) |>.resolve_left hp.ne_one
        · right; left; exact (Nat.dvd_prime (by decide : Nat.Prime 5)).mp (hp.dvd_of_dvd_pow h5) |>.resolve_left hp.ne_one
      · right; right; exact (Nat.dvd_prime (by decide : Nat.Prime 7)).mp (hp.dvd_of_dvd_pow h7) |>.resolve_left hp.ne_one
    · rintro (rfl | rfl | rfl)
      · exact ⟨Nat.prime_two, by decide, by decide⟩
      · exact ⟨by decide, by decide, by decide⟩
      · exact ⟨by decide, by decide, by decide⟩
  have hrad : radical 240100 = 70 := by
    unfold radical
    rw [hpf]
    decide
  have hf2 : (240100 : ℕ).factorization 2 = 2 := by
    rw [hfact_eq, Nat.factorization_mul (by decide) (by decide),
      Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two,
      Nat.Prime.factorization_pow (by decide : Nat.Prime 5),
      Nat.Prime.factorization_pow (by decide : Nat.Prime 7)]
    simp
  have hf5 : (240100 : ℕ).factorization 5 = 2 := by
    rw [hfact_eq, Nat.factorization_mul (by decide) (by decide),
      Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two,
      Nat.Prime.factorization_pow (by decide : Nat.Prime 5),
      Nat.Prime.factorization_pow (by decide : Nat.Prime 7)]
    simp
  have hf7 : (240100 : ℕ).factorization 7 = 4 := by
    rw [hfact_eq, Nat.factorization_mul (by decide) (by decide),
      Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two,
      Nat.Prime.factorization_pow (by decide : Nat.Prime 5),
      Nat.Prime.factorization_pow (by decide : Nat.Prime 7)]
    simp
  have hbd1 : bitwiseDigit 240100 1 = 10 := by
    unfold bitwiseDigit
    rw [hpf]
    have hfilt : ({2, 5, 7} : Finset ℕ).filter
        (fun p => ((240100 : ℕ).factorization p).testBit 1) = ({2, 5} : Finset ℕ) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, htb⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · rw [hf7] at htb; revert htb; decide
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, by rw [hf2]; decide⟩
        · exact ⟨Or.inr (Or.inl rfl), by rw [hf5]; decide⟩
    rw [hfilt]
    decide
  have hbd_le10 : ∀ i : ℕ, bitwiseDigit 240100 i ≤ 10 := by
    intro i
    by_cases hi0 : i = 0
    · subst hi0
      unfold bitwiseDigit; rw [hpf]
      have hf0 : ({2, 5, 7} : Finset ℕ).filter
          (fun p => ((240100 : ℕ).factorization p).testBit 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        · rw [hf2]; decide
        · rw [hf5]; decide
        · rw [hf7]; decide
      rw [hf0]; decide
    · by_cases hi1 : i = 1
      · subst hi1; rw [hbd1]
      · by_cases hi2 : i = 2
        · subst hi2
          unfold bitwiseDigit; rw [hpf]
          have hf2_set : ({2, 5, 7} : Finset ℕ).filter
              (fun p => ((240100 : ℕ).factorization p).testBit 2) = ({7} : Finset ℕ) := by
            ext p
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl, htb⟩
              · rw [hf2] at htb; revert htb; decide
              · rw [hf5] at htb; revert htb; decide
              · rfl
            · rintro rfl
              exact ⟨Or.inr (Or.inr rfl), by rw [hf7]; decide⟩
          rw [hf2_set]; decide
        · have hi3 : 3 ≤ i := by omega
          unfold bitwiseDigit; rw [hpf]
          have hf3_set : ({2, 5, 7} : Finset ℕ).filter
              (fun p => ((240100 : ℕ).factorization p).testBit i) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            have h8 : 8 ≤ 2 ^ i := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hi3)
            intro p hp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl | rfl
            · rw [hf2, testBit_false_of_lt_two_pow (by omega)]; decide
            · rw [hf5, testBit_false_of_lt_two_pow (by omega)]; decide
            · rw [hf7, testBit_false_of_lt_two_pow (by omega)]; decide
          rw [hf3_set]; decide
  have hbrad : bitwiseRadical 240100 = 10 := by
    apply le_antisymm
    · unfold bitwiseRadical
      exact Finset.sup_le fun i _ => hbd_le10 i
    · rw [← hbd1]
      exact bitwiseDigit_le_bitwiseRadical 240100 1
  exact ⟨hsrad, le_antisymm hhrad_le hhrad_ge, hbrad, hrad,
    (zarembaBounded_seedReducedBound (q := 240100) (by decide)).mono hsrad⟩

end TruthMines.Results.ZarembaHyperbinaryRadical
