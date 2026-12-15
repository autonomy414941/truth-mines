module

public import TruthMines.TwinPrimeParityBarrier.DivisorExprModulusBridge

/-!
# Minimal Admissible Wheel `∏_{p ≤ 73} p`, Combined-Modulus Classification, and `p = 79` Baseline

Because all `34` shifts of `narrowTuple34Vec` (`D(34) = 156`) are even, any odd prime `q ≥ 79`
(`2 * 79 = 158 > 156`) separates all `34` shifts modulo `q`. In particular, without presieving
primes up to `73`, the single-band Depth-0 expression `F' = U' = 1 - S_79` (`V' = 0`) has combined
modulus `79 ≤ 157` and achieves prime-to-ordinary ratio `79 / 78 ≈ 1.012821`.

This module constructs the presieving wheel `wheel73 = ∏_{p ≤ 73} p` and establishes:
1. **Wheel Admissibility & Complete Squarefree Combined-Modulus Classification up to `6557 = 79 * 83`
   (`admissible_wheel73_narrowTuple34Vec`, `prime_ge_79_of_coprime_wheel73`,
   `dvd_79_of_coprime_wheel73_le_79`, `dvd_6557_of_coprime_wheel73_le_83`,
   `dvd_6557_or_prime_ge_89_of_squarefree_coprime_wheel73_le_6557`)**:
   Every prime coprime to `wheel73` satisfies `p ≥ 79`; hence any `M ≤ 79` coprime to `wheel73`
   divides `79`, any `M ≤ 83` coprime to `wheel73` divides `6557`, and any squarefree `M ≤ 6557`
   coprime to `wheel73` either divides `6557 = 79 * 83` or is a single prime `q ≥ 89`.
2. **Shift Injectivity Modulo Every Prime `q ≥ 79` & Residue Hit/Free Partition
   (`shifts34_mod_distinct_of_prime_ge_79`, `card_hitModSet_and_freeModSet`,
   `bandDivisorExpr_eval_on_hit_and_free`, `sum_range_mul_crt_eq`)**.
3. **Exact `DivisorExpr 34` Evaluation of the `p = 79` Counterexample Baseline (`1 - S_79`)
   (`singleBand79_primeScore_and_ordinaryForm`)**:
   Evaluates `primeErasedScoreForm = 45 / 78` and `wheel73 * tiltedOrdinaryForm = 45 / 79`
   (`ratio = 79 / 78 ≈ 1.012821`) directly on `singleBand79Expr : DivisorExpr 34`.
-/

@[expose] public section

namespace TruthMines.TwinPrimeParityBarrier

open scoped BigOperators

/-! ### Part 1: Wheel `∏_{p ≤ 73} p`, Distinctness Modulo All Primes `≥ 79`, and Modulus Classification -/

/-- All primes up to `73` (`156 / 2 = 78` has largest prime `≤ 78` equal to `73`). -/
def primesUpTo73 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73]

/-- Product of all primes `p ≤ 73`. -/
def wheel73 : ℕ := 40729680599249024150621323470

/-- Admissible base residue modulo `wheel73` for `narrowTuple34Vec`. -/
def b0_wheel73 : ℕ := 7033526196859933732700689397

lemma wheel73_pos : 1 ≤ wheel73 := by decide

lemma wheel73_eq_prod : primesUpTo73.prod = wheel73 := by decide

private lemma coprime_primes73_shifts :
    ∀ p ∈ primesUpTo73, ∀ i : Fin 34, Nat.Coprime p (b0_wheel73 % p + narrowTuple34Vec i) := by
  decide

lemma coprime_list_prod_left :
    ∀ (L : List ℕ) (m : ℕ), (∀ p ∈ L, Nat.Coprime p m) → Nat.Coprime L.prod m
  | [], _, _ => Nat.coprime_one_left _
  | p :: ps, m, h => by
    rw [List.prod_cons]
    exact (h p List.mem_cons_self).mul_left
      (coprime_list_prod_left ps m fun q hq => h q (List.mem_cons_of_mem p hq))

/-- Wheel admissibility of `(wheel73, b0_wheel73)` for `narrowTuple34Vec`. -/
theorem admissible_wheel73_narrowTuple34Vec :
    ∀ i : Fin 34, Nat.Coprime wheel73 (b0_wheel73 + narrowTuple34Vec i) := by
  intro i
  rw [← wheel73_eq_prod]
  refine coprime_list_prod_left primesUpTo73 _ fun p hp => ?_
  have hc := coprime_primes73_shifts p hp i
  have h1 : (b0_wheel73 % p + narrowTuple34Vec i) % p = (b0_wheel73 + narrowTuple34Vec i) % p := by
    rw [Nat.mod_add_mod]
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec p] at hc ⊢
  rwa [← h1]

private lemma primes_lt_79_mem :
    ∀ p ∈ (Finset.range 79).filter Nat.Prime, p ∈ primesUpTo73 := by decide

/-- Every prime coprime to `wheel73` is at least `79`. -/
theorem prime_ge_79_of_coprime_wheel73 {p : ℕ} (hp : Nat.Prime p)
    (hcop : Nat.Coprime wheel73 p) : 79 ≤ p := by
  by_contra hlt
  have hlt' : p < 79 := Nat.lt_of_not_ge hlt
  have hmem : p ∈ primesUpTo73 :=
    primes_lt_79_mem p (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt', hp⟩)
  have hdvd : p ∣ wheel73 := wheel73_eq_prod ▸ List.dvd_prod hmem
  have h1 : p ∣ 1 := (Nat.coprime_iff_gcd_eq_one.mp hcop) ▸ Nat.dvd_gcd hdvd (dvd_refl p)
  exact hp.ne_one (Nat.dvd_one.mp h1)

/-- Product of two distinct primes is squarefree. -/
lemma squarefree_mul_of_prime_ne {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q) :
    Squarefree (p * q) := by
  intro d hd
  rw [Nat.isUnit_iff]
  by_contra hd1
  let r := d.minFac
  have hr : Nat.Prime r := Nat.minFac_prime hd1
  have hrd : r ∣ d := Nat.minFac_dvd d
  have hrr : r * r ∣ p * q := dvd_trans (Nat.mul_dvd_mul hrd hrd) hd
  rcases hr.dvd_mul.mp (dvd_trans (dvd_mul_right r r) hrr) with hrp | hrq
  · have hp_eq : p = r := (hp.dvd_iff_eq hr.ne_one).mp hrp
    subst hp_eq
    have hrq2 : r ∣ q := (Nat.mul_dvd_mul_iff_left hr.pos).mp hrr
    exact hne ((hq.dvd_iff_eq hr.ne_one).mp hrq2).symm
  · have hq_eq : q = r := (hq.dvd_iff_eq hr.ne_one).mp hrq
    subst hq_eq
    have hrr' : r * r ∣ r * p := by rw [mul_comm r p]; exact hrr
    have hrp2 : r ∣ p := (Nat.mul_dvd_mul_iff_left hr.pos).mp hrr'
    exact hne ((hp.dvd_iff_eq hr.ne_one).mp hrp2)

/-- Every `M ∈ [1, 79]` coprime to `wheel73` divides `79` (`M ∈ {1, 79}`). -/
theorem dvd_79_of_coprime_wheel73_le_79 {M : ℕ} (hM1 : 1 ≤ M) (hM79 : M ≤ 79)
    (hcop : Nat.Coprime wheel73 M) : M ∣ 79 := by
  by_cases h1 : M = 1
  · subst h1; exact one_dvd 79
  · have hp : Nat.Prime M.minFac := Nat.minFac_prime h1
    have hd : M.minFac ∣ M := Nat.minFac_dvd M
    have hge : 79 ≤ M.minFac :=
      prime_ge_79_of_coprime_wheel73 hp (hcop.coprime_dvd_right hd)
    have hle : M.minFac ≤ M := Nat.le_of_dvd hM1 hd
    have heq : M = 79 := by omega
    subst heq; exact dvd_refl 79

private lemma primes_79_88_eq : ((Finset.Icc 79 88).filter Nat.Prime) = {79, 83} := by decide

/-- Every `M ∈ [1, 83]` coprime to `wheel73` divides `6557 = 79 * 83` (`M ∈ {1, 79, 83}`). -/
theorem dvd_6557_of_coprime_wheel73_le_83 {M : ℕ} (hM1 : 1 ≤ M) (hM83 : M ≤ 83)
    (hcop : Nat.Coprime wheel73 M) : M ∣ 6557 := by
  by_cases h1 : M = 1
  · subst h1; exact one_dvd 6557
  · let p := M.minFac
    have hp : Nat.Prime p := Nat.minFac_prime h1
    have hpd : p ∣ M := Nat.minFac_dvd M
    have hp79 : 79 ≤ p := prime_ge_79_of_coprime_wheel73 hp (hcop.coprime_dvd_right hpd)
    let Q := M / p
    have hpQ : p * Q = M := Nat.mul_div_cancel' hpd
    have hQ1 : Q = 1 := by
      by_contra hQne1
      have hQ0 : Q ≠ 0 := by intro h0; rw [h0, mul_zero] at hpQ; omega
      have hq : Nat.Prime Q.minFac := Nat.minFac_prime hQne1
      have hqM : Q.minFac ∣ M := dvd_trans (Nat.minFac_dvd Q) ⟨p, by rw [mul_comm, hpQ]⟩
      have hq79 : 79 ≤ Q.minFac :=
        prime_ge_79_of_coprime_wheel73 hq (hcop.coprime_dvd_right hqM)
      have hQge : 79 ≤ Q := hq79.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hQ0) (Nat.minFac_dvd Q))
      have : 79 * 79 ≤ p * Q := Nat.mul_le_mul hp79 hQge
      omega
    rw [hQ1, mul_one] at hpQ
    have hmem : p ∈ ({79, 83} : Finset ℕ) := by
      rw [← primes_79_88_eq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp79, by omega⟩, hp⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with hp_eq | hp_eq <;> (rw [← hpQ, hp_eq]; decide)

/-- **Complete Squarefree Combined-Modulus Classification up to `6557`**:
Every squarefree `M ∈ [1, 6557]` coprime to `wheel73` either divides `6557 = 79 * 83` or is a
single prime `q ≥ 89`. -/
theorem dvd_6557_or_prime_ge_89_of_squarefree_coprime_wheel73_le_6557
    {M : ℕ} (hM1 : 1 ≤ M) (hM : M ≤ 6557) (hsq : Squarefree M)
    (hcop : Nat.Coprime wheel73 M) :
    M ∣ 6557 ∨ (Nat.Prime M ∧ 89 ≤ M) := by
  by_cases h1 : M = 1
  · subst h1; exact Or.inl (one_dvd 6557)
  · let p := M.minFac
    have hp : Nat.Prime p := Nat.minFac_prime h1
    have hpd : p ∣ M := Nat.minFac_dvd M
    have hp79 : 79 ≤ p := prime_ge_79_of_coprime_wheel73 hp (hcop.coprime_dvd_right hpd)
    let Q := M / p
    have hpQ : p * Q = M := Nat.mul_div_cancel' hpd
    by_cases hQ1 : Q = 1
    · rw [hQ1, mul_one] at hpQ
      by_cases hp89 : 89 ≤ p
      · exact Or.inr ⟨hpQ ▸ hp, hpQ ▸ hp89⟩
      · have hmem : p ∈ ({79, 83} : Finset ℕ) := by
          rw [← primes_79_88_eq]
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp79, by omega⟩, hp⟩
        left
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with hp_eq | hp_eq <;> (rw [← hpQ, hp_eq]; decide)
    · have hQ0 : Q ≠ 0 := by intro h0; rw [h0, mul_zero] at hpQ; omega
      let q := Q.minFac
      have hq : Nat.Prime q := Nat.minFac_prime hQ1
      have hqd : q ∣ Q := Nat.minFac_dvd Q
      have hqM : q ∣ M := dvd_trans hqd ⟨p, by rw [mul_comm, hpQ]⟩
      have hq79 : 79 ≤ q := prime_ge_79_of_coprime_wheel73 hq (hcop.coprime_dvd_right hqM)
      have hp_ne_q : p ≠ q := by
        intro heq
        have hpp : p * p ∣ M := by rw [← hpQ]; exact Nat.mul_dvd_mul_left p (heq ▸ hqd)
        exact hp.ne_one (Nat.isUnit_iff.mp (hsq p hpp))
      have hp_lt_q : p < q := lt_of_le_of_ne (Nat.minFac_le_of_dvd hq.two_le hqM) hp_ne_q
      let R := Q / q
      have hqR : q * R = Q := Nat.mul_div_cancel' hqd
      have hR1 : R = 1 := by
        by_contra hRne1
        have hR0 : R ≠ 0 := by intro h0; rw [h0, mul_zero] at hqR; omega
        have hr : Nat.Prime R.minFac := Nat.minFac_prime hRne1
        have hrM : R.minFac ∣ M :=
          dvd_trans (Nat.minFac_dvd R) ⟨p * q, by rw [← hpQ, ← hqR]; ring⟩
        have hr79 : 79 ≤ R.minFac :=
          prime_ge_79_of_coprime_wheel73 hr (hcop.coprime_dvd_right hrM)
        have hRge : 79 ≤ R :=
          hr79.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hR0) (Nat.minFac_dvd R))
        have hprod : 79 * (79 * 79) ≤ p * (q * R) :=
          Nat.mul_le_mul hp79 (Nat.mul_le_mul hq79 hRge)
        rw [hqR, hpQ] at hprod
        omega
      rw [hR1, mul_one] at hqR
      have hq_lt89 : q < 89 := by
        by_contra hge
        have : 79 * 89 ≤ p * Q := Nat.mul_le_mul hp79 (by omega)
        omega
      have hp_mem : p ∈ ({79, 83} : Finset ℕ) := by
        rw [← primes_79_88_eq]
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp79, by omega⟩, hp⟩
      have hq_mem : q ∈ ({79, 83} : Finset ℕ) := by
        rw [← primes_79_88_eq]
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq79, by omega⟩, hq⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp_mem hq_mem
      left
      have hp79_eq : p = 79 := by rcases hp_mem with h | h <;> rcases hq_mem with h' | h' <;> omega
      have hq83_eq : q = 83 := by rcases hp_mem with h | h <;> rcases hq_mem with h' | h' <;> omega
      have hM_eq : M = 6557 := by rw [← hpQ, ← hqR, hp79_eq, hq83_eq]
      rw [hM_eq]

private lemma even_narrowTuple34Vec : ∀ i : Fin 34, 2 ∣ narrowTuple34Vec i := by decide

/-- All `34` shifts of `narrowTuple34Vec` are pairwise distinct modulo **every** prime `q ≥ 79`. -/
theorem shifts34_mod_distinct_of_prime_ge_79 {q : ℕ} (hq : Nat.Prime q) (hge : 79 ≤ q) :
    Function.Injective (fun i : Fin 34 => (narrowTuple34Vec i) % q) := by
  intro i j heq
  dsimp at heq
  by_contra hij
  have hne_val : narrowTuple34Vec i ≠ narrowTuple34Vec j :=
    fun hv => hij (injective_narrowTuple34Vec hv)
  have hcop2q : Nat.Coprime 2 q :=
    Nat.prime_two.coprime_iff_not_dvd.mpr fun h2d => by
      rcases (Nat.dvd_prime hq).mp h2d with h1 | h2 <;> omega
  suffices hsym : ∀ a b : Fin 34, narrowTuple34Vec a < narrowTuple34Vec b →
      (narrowTuple34Vec a) % q = (narrowTuple34Vec b) % q → False by
    rcases lt_or_gt_of_ne hne_val with hlt | hgt
    · exact hsym i j hlt heq
    · exact hsym j i hgt heq.symm
  intro a b hlt hmod
  have hd2 : 2 ∣ (narrowTuple34Vec b - narrowTuple34Vec a) :=
    Nat.dvd_sub (even_narrowTuple34Vec b) (even_narrowTuple34Vec a)
  have hdq : q ∣ (narrowTuple34Vec b - narrowTuple34Vec a) := by
    have := Nat.div_add_mod (narrowTuple34Vec a) q
    have := Nat.div_add_mod (narrowTuple34Vec b) q
    have : narrowTuple34Vec a / q ≤ narrowTuple34Vec b / q := Nat.div_le_div_right hlt.le
    refine ⟨narrowTuple34Vec b / q - narrowTuple34Vec a / q, ?_⟩
    rw [Nat.mul_sub_left_distrib]; omega
  have hd2q : 2 * q ∣ (narrowTuple34Vec b - narrowTuple34Vec a) :=
    hcop2q.mul_dvd_of_dvd_of_dvd hd2 hdq
  have hle : 2 * q ≤ narrowTuple34Vec b - narrowTuple34Vec a :=
    Nat.le_of_dvd (by omega) hd2q
  have hhi := narrowTuple34Vec_le_156 b
  omega

/-! ### Part 2: Residue Hit/Free Partition, CRT Lookup Splitting, and `p = 79` Baseline -/

/-- Residues `r ∈ range q` hitting some shift `q ∣ (r + h i)`. -/
def hitModSet {k : ℕ} (h : Fin k → ℕ) (q : ℕ) : Finset ℕ :=
  (Finset.range q).filter (fun r => ∃ i : Fin k, q ∣ (r + h i))

/-- Residues `r ∈ range q` missing all shifts `∀ i, ¬ (q ∣ (r + h i))`. -/
def freeModSet {k : ℕ} (h : Fin k → ℕ) (q : ℕ) : Finset ℕ :=
  (Finset.range q).filter (fun r => ¬ ∃ i : Fin k, q ∣ (r + h i))

lemma neg_mod_involutive {q x : ℕ} (hx : x < q) : (q - (q - x) % q) % q = x := by
  by_cases hx0 : x = 0
  · subst hx0; simp
  · have hsub : q - x < q := by omega
    rw [Nat.mod_eq_of_lt hsub, show q - (q - x) = x by omega, Nat.mod_eq_of_lt hx]

lemma mod_dvd_add_iff_eq_neg_mod {q r s : ℕ} (hq : 1 ≤ q) (hr : r < q) :
    q ∣ (r + s) ↔ r = (q - s % q) % q := by
  have hs_lt : s % q < q := Nat.mod_lt s hq
  have hdiv := Nat.div_add_mod s q
  constructor
  · rintro ⟨m, hm⟩
    by_cases hs0 : s % q = 0
    · rw [hs0, Nat.sub_zero, Nat.mod_self]
      have h0 : (r + s) % q = 0 := by rw [hm, Nat.mul_mod_right]
      rw [Nat.add_mod, Nat.mod_eq_of_lt hr, hs0, add_zero, Nat.mod_eq_of_lt hr] at h0
      exact h0
    · have hsub_lt : q - s % q < q := by omega
      rw [Nat.mod_eq_of_lt hsub_lt]
      have hmod0 : (r + s) % q = 0 := by rw [hm, Nat.mul_mod_right]
      rw [Nat.add_mod, Nat.mod_eq_of_lt hr] at hmod0
      have hsum_lt : r + s % q < 2 * q := by omega
      have hsum_ge : q ≤ r + s % q := by
        by_contra hlt
        have hlt' : r + s % q < q := by omega
        rw [Nat.mod_eq_of_lt hlt'] at hmod0
        omega
      have h1 : r + s % q - q < q := by omega
      have h2 : r + s % q = q * 1 + (r + s % q - q) := by omega
      rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt h1] at hmod0
      omega
  · rintro rfl
    by_cases hs0 : s % q = 0
    · rw [hs0, Nat.sub_zero, Nat.mod_self, zero_add]
      exact Nat.dvd_of_mod_eq_zero hs0
    · have hsub_lt : q - s % q < q := by omega
      rw [Nat.mod_eq_of_lt hsub_lt]
      refine ⟨s / q + 1, ?_⟩
      rw [Nat.mul_add, Nat.mul_one]
      omega

lemma sum_range_split_hit_free {k q : ℕ} (h : Fin k → ℕ) (f : ℕ → ℝ) :
    (∑ r ∈ Finset.range q, f r) =
      (∑ r ∈ hitModSet h q, f r) + (∑ r ∈ freeModSet h q, f r) :=
  (Finset.sum_filter_add_sum_filter_not (Finset.range q)
    (fun r => ∃ i : Fin k, q ∣ (r + h i)) f).symm

lemma card_hitModSet_and_freeModSet {k q : ℕ} (hq : 1 ≤ q)
    (h : Fin k → ℕ) (hinj : Function.Injective (fun i : Fin k => (h i) % q)) :
    (hitModSet h q).card = k ∧ (freeModSet h q).card = q - k ∧ k ≤ q := by
  have hcard_hit : (hitModSet h q).card = k := by
    calc
      (hitModSet h q).card = (Finset.univ : Finset (Fin k)).card := by
        symm
        refine Finset.card_bij (fun (i : Fin k) _ => (q - (h i) % q) % q) ?_ ?_ ?_
        · intro i _
          have hlt : (q - (h i) % q) % q < q := Nat.mod_lt _ hq
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt,
            ⟨i, (mod_dvd_add_iff_eq_neg_mod hq hlt).mpr rfl⟩⟩
        · intro i₁ _ i₂ _ heq
          have h1 : (h i₁) % q < q := Nat.mod_lt _ hq
          have h2 : (h i₂) % q < q := Nat.mod_lt _ hq
          have hm : (h i₁) % q = (h i₂) % q := by
            rw [← neg_mod_involutive h1, heq, neg_mod_involutive h2]
          exact hinj hm
        · intro r hr
          rcases Finset.mem_filter.mp hr with ⟨hr_r, i, hdiv⟩
          exact ⟨i, Finset.mem_univ i,
            ((mod_dvd_add_iff_eq_neg_mod hq (Finset.mem_range.mp hr_r)).mp hdiv).symm⟩
      _ = k := by simp
  have hsum_r := sum_range_split_hit_free h (q := q) (fun _ => (1 : ℝ))
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum_r
  have hsum : (hitModSet h q).card + (freeModSet h q).card = q := by exact_mod_cast hsum_r.symm
  exact ⟨hcard_hit, by omega, by omega⟩

lemma bandDivisorExpr_eval_on_hit_and_free {k q : ℕ} (hq : 1 < q)
    (h : Fin k → ℕ) (hinj : Function.Injective (fun i : Fin k => (h i) % q)) (r : ℕ) :
    (r % q ∈ hitModSet h q → (bandDivisorExpr k q).eval h r = 1) ∧
    (r % q ∈ freeModSet h q → (bandDivisorExpr k q).eval h r = 0) := by
  have hq1 : 1 ≤ q := by omega
  have hmod_eq : (bandDivisorExpr k q).eval h (r % q) = (bandDivisorExpr k q).eval h r := by
    refine DivisorExpr.eval_mod_eq_of_dvd h (bandDivisorExpr k q) ?_ r
    refine DivisorExpr.combinedModulus_dvd fun d hd => ?_
    rcases Finset.mem_image.mp hd with ⟨i, _, rfl⟩
    refine tupleLcm_dvd _ fun j => ?_
    by_cases hj : j = i
    · subst hj; simp [singleCoordTuple]
    · simp [singleCoordTuple, hj]
  rw [← hmod_eq, bandDivisorExpr_eval_eq hq h (r % q)]
  have hr_lt : r % q < q := Nat.mod_lt r hq1
  constructor
  · intro hhit
    rcases (Finset.mem_filter.mp hhit).2 with ⟨i₀, hi₀⟩
    have huniq : ∀ i : Fin k, q ∣ (r % q + h i) ↔ i = i₀ := fun i => by
      constructor
      · intro hi
        have e1 := (mod_dvd_add_iff_eq_neg_mod hq1 hr_lt).mp hi
        have e2 := (mod_dvd_add_iff_eq_neg_mod hq1 hr_lt).mp hi₀
        have heq_neg : (q - (h i) % q) % q = (q - (h i₀) % q) % q := e1.symm.trans e2
        have h1 : (h i) % q < q := Nat.mod_lt _ hq1
        have h2 : (h i₀) % q < q := Nat.mod_lt _ hq1
        have hm : (h i) % q = (h i₀) % q := by
          rw [← neg_mod_involutive h1, heq_neg, neg_mod_involutive h2]
        exact hinj hm
      · rintro rfl; exact hi₀
    have hrew : (∑ i : Fin k, if q ∣ (r % q + h i) then (1 : ℝ) else 0) =
        ∑ i : Fin k, if i = i₀ then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun i _ => by
        by_cases h_eq : i = i₀
        · rw [(ite_eq_left_of_eq_true _ _ (eq_true ((huniq i).mpr h_eq))),
            (ite_eq_left_of_eq_true _ _ (eq_true h_eq))]
        · rw [(ite_eq_right_of_eq_false _ _ (eq_false fun hd => h_eq ((huniq i).mp hd))),
            (ite_eq_right_of_eq_false _ _ (eq_false h_eq))]
    rw [hrew]; simp
  · intro hfree
    have hnone := (Finset.mem_filter.mp hfree).2
    refine Finset.sum_eq_zero fun i _ => ?_
    have hni : ¬ (q ∣ (r % q + h i)) := fun hd => hnone ⟨i, hd⟩
    rw [(ite_eq_right_of_eq_false _ _ (eq_false hni))]

lemma card_surviving_shifts_on_hit_and_free {k q : ℕ} (hq : 1 ≤ q)
    (h : Fin k → ℕ) (hinj : Function.Injective (fun i : Fin k => (h i) % q))
    {r : ℕ} (hr : r < q) :
    (r ∈ hitModSet h q →
      ((Finset.univ : Finset (Fin k)).filter (fun i => ¬ (q ∣ r + h i))).card = k - 1) ∧
    (r ∈ freeModSet h q →
      ((Finset.univ : Finset (Fin k)).filter (fun i => ¬ (q ∣ r + h i))).card = k) := by
  constructor
  · intro hhit
    rcases (Finset.mem_filter.mp hhit).2 with ⟨i₀, hi₀⟩
    have heq_set : ((Finset.univ : Finset (Fin k)).filter (fun i => ¬ (q ∣ r + h i))) =
        Finset.univ.erase i₀ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      constructor
      · intro hnd heq; subst heq; exact hnd hi₀
      · intro hne hd
        have e1 := (mod_dvd_add_iff_eq_neg_mod hq hr).mp hd
        have e2 := (mod_dvd_add_iff_eq_neg_mod hq hr).mp hi₀
        have heq_neg : (q - (h i) % q) % q = (q - (h i₀) % q) % q := e1.symm.trans e2
        have h1 : (h i) % q < q := Nat.mod_lt _ hq
        have h2 : (h i₀) % q < q := Nat.mod_lt _ hq
        have hm : (h i) % q = (h i₀) % q := by
          rw [← neg_mod_involutive h1, heq_neg, neg_mod_involutive h2]
        exact hne (hinj hm)
    rw [heq_set, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
  · intro hfree
    have hnone := (Finset.mem_filter.mp hfree).2
    have heq_set : ((Finset.univ : Finset (Fin k)).filter (fun i => ¬ (q ∣ r + h i))) =
        Finset.univ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact fun hd => hnone ⟨i, hd⟩
    rw [heq_set, Finset.card_univ, Fintype.card_fin]

/-- Canonical CRT index `crtLookup hcop r₁ r₂ ∈ [0, A * B)` with `idx % A = r₁` and `idx % B = r₂`. -/
def crtLookup {A B : ℕ} (hcop : Nat.Coprime A B) (r₁ r₂ : ℕ) : ℕ :=
  (Nat.chineseRemainder hcop r₁ r₂).val % (A * B)

lemma crtLookup_mod_left {A B : ℕ} (hcop : Nat.Coprime A B) {r₁ : ℕ} (hr₁ : r₁ < A) (r₂ : ℕ) :
    (crtLookup hcop r₁ r₂) % A = r₁ := by
  unfold crtLookup
  rcases Nat.chineseRemainder hcop r₁ r₂ with ⟨z, hzA, _⟩
  dsimp; rw [Nat.mod_mod_of_dvd z (dvd_mul_right A B), hzA, Nat.mod_eq_of_lt hr₁]

lemma crtLookup_mod_right {A B : ℕ} (hcop : Nat.Coprime A B) (r₁ : ℕ) {r₂ : ℕ} (hr₂ : r₂ < B) :
    (crtLookup hcop r₁ r₂) % B = r₂ := by
  unfold crtLookup
  rcases Nat.chineseRemainder hcop r₁ r₂ with ⟨z, _, hzB⟩
  dsimp; rw [Nat.mod_mod_of_dvd z (dvd_mul_left B A), hzB, Nat.mod_eq_of_lt hr₂]

/-- Direct CRT double-sum reindexing without higher-order unification overhead. -/
theorem sum_range_mul_crt_eq {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hcop : Nat.Coprime A B) (F : ℕ → ℝ) :
    (∑ r ∈ Finset.range (A * B), F r) =
      ∑ r₁ ∈ Finset.range A, ∑ r₂ ∈ Finset.range B, F (crtLookup hcop r₁ r₂) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => crtLookup hcop p.1 p.2) ?_ ?_ ?_ ?_
  · intro p _
    exact Finset.mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos hA hB))
  · intro p₁ hp₁ p₂ hp₂ heq
    have h1A := Finset.mem_range.mp (Finset.mem_product.mp hp₁).1
    have h1B := Finset.mem_range.mp (Finset.mem_product.mp hp₁).2
    have h2A := Finset.mem_range.mp (Finset.mem_product.mp hp₂).1
    have h2B := Finset.mem_range.mp (Finset.mem_product.mp hp₂).2
    have eA : p₁.1 = p₂.1 := by
      rw [← crtLookup_mod_left hcop h1A p₁.2, heq, crtLookup_mod_left hcop h2A p₂.2]
    have eB : p₁.2 = p₂.2 := by
      rw [← crtLookup_mod_right hcop p₁.1 h1B, heq, crtLookup_mod_right hcop p₂.1 h2B]
    exact Prod.ext eA eB
  · intro r hr
    have hr_lt := Finset.mem_range.mp hr
    refine ⟨(r % A, r % B), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.mod_lt r hA), Finset.mem_range.mpr (Nat.mod_lt r hB)⟩, ?_⟩
    have hm1 : (crtLookup hcop (r % A) (r % B)) % A = r % A :=
      crtLookup_mod_left hcop (Nat.mod_lt r hA) (r % B)
    have hm2 : (crtLookup hcop (r % A) (r % B)) % B = r % B :=
      crtLookup_mod_right hcop (r % A) (Nat.mod_lt r hB)
    have hlt_c : crtLookup hcop (r % A) (r % B) < A * B := Nat.mod_lt _ (Nat.mul_pos hA hB)
    suffices hsym : ∀ x y : ℕ, x ≤ y → y < A * B → x % A = y % A → x % B = y % B → x = y by
      rcases le_total (crtLookup hcop (r % A) (r % B)) r with hle | hle
      · exact hsym _ _ hle hr_lt hm1 hm2
      · exact (hsym _ _ hle hlt_c hm1.symm hm2.symm).symm
    intro x y hxy hy hxA hxB
    have hdA : A ∣ (y - x) := by
      have := Nat.div_add_mod x A; have := Nat.div_add_mod y A
      have : x / A ≤ y / A := Nat.div_le_div_right hxy
      refine ⟨y / A - x / A, ?_⟩; rw [Nat.mul_sub_left_distrib]; omega
    have hdB : B ∣ (y - x) := by
      have := Nat.div_add_mod x B; have := Nat.div_add_mod y B
      have : x / B ≤ y / B := Nat.div_le_div_right hxy
      refine ⟨y / B - x / B, ?_⟩; rw [Nat.mul_sub_left_distrib]; omega
    have hz : y - x = 0 :=
      Nat.eq_zero_of_dvd_of_lt (hcop.mul_dvd_of_dvd_of_dvd hdA hdB) (by omega)
    omega
  · intro _ _; rfl

/-- Single-band Depth-0 expression `1 - S_79` at `k = 34`. -/
def singleBand79Expr : DivisorExpr 34 :=
  DivisorExpr.linComb 1 (-1) (DivisorExpr.const 1) (bandDivisorExpr 34 79)

lemma combinedModulus_bandDivisorExpr_dvd {k p : ℕ} :
    (bandDivisorExpr k p).combinedModulus ∣ p := by
  refine DivisorExpr.combinedModulus_dvd fun d hd => ?_
  rcases Finset.mem_image.mp hd with ⟨i, _, rfl⟩
  refine tupleLcm_dvd _ fun j => ?_
  by_cases hj : j = i
  · subst hj; simp [singleCoordTuple]
  · simp [singleCoordTuple, hj]

lemma pos_bandDivisorExpr {k p : ℕ} (hp : 1 ≤ p) :
    ∀ d ∈ (bandDivisorExpr k p).supp, ∀ i : Fin k, 1 ≤ d i := by
  intro d hd j
  rcases Finset.mem_image.mp hd with ⟨i, _, rfl⟩
  by_cases hj : j = i
  · subst hj; simpa [singleCoordTuple] using hp
  · simp [singleCoordTuple, hj]

/-- **Exact `DivisorExpr 34` Evaluation of Single-Prime `p = 79` Baseline (`1 - S_79`)**:
Evaluates `primeErasedScoreForm = 45 / 78` and `wheel73 * tiltedOrdinaryForm = 45 / 79`
(`ratio = 79 / 78 ≈ 1.012821`) directly on `singleBand79Expr`. -/
theorem singleBand79_primeScore_and_ordinaryForm :
    singleBand79Expr.combinedModulus ∣ 79 ∧
    (wheel73 : ℝ) * tiltedOrdinaryForm 1 0 wheel73 b0_wheel73 narrowTuple34Vec
        singleBand79Expr singleBand79Expr (DivisorExpr.const 0) = 45 / 79 ∧
    (∀ i₀ : Fin 34,
      primeErasedScoreForm wheel73 b0_wheel73 narrowTuple34Vec i₀
        singleBand79Expr singleBand79Expr = 45 / 78) := by
  have hp79 : Nat.Prime 79 := by decide
  have hsq79 : Squarefree 79 := hp79.squarefree
  have hcopW79 : Nat.Coprime wheel73 79 := by
    rw [← wheel73_eq_prod]
    exact coprime_list_prod_left primesUpTo73 79 (by decide)
  have hd79 : singleBand79Expr.combinedModulus ∣ 79 := by
    unfold singleBand79Expr
    refine dvd_trans (DivisorExpr.combinedModulus_linComb_dvd 1 (-1) _ _) (Nat.lcm_dvd ?_ ?_)
    · rw [DivisorExpr.combinedModulus_const]; exact one_dvd 79
    · exact combinedModulus_bandDivisorExpr_dvd
  have hpE : ∀ d ∈ singleBand79Expr.supp, ∀ i : Fin 34, 1 ≤ d i :=
    linCombSupport_pos (DivisorExpr.wellFormed_const wheel73 1).1
      (pos_bandDivisorExpr (by norm_num))
  have hinj79 := shifts34_mod_distinct_of_prime_ge_79 hp79 (le_refl 79)
  have hcards := card_hitModSet_and_freeModSet (by norm_num : 1 ≤ 79) narrowTuple34Vec hinj79
  have heval : ∀ r < 79,
      (r ∈ hitModSet narrowTuple34Vec 79 → singleBand79Expr.eval narrowTuple34Vec r = 0) ∧
      (r ∈ freeModSet narrowTuple34Vec 79 → singleBand79Expr.eval narrowTuple34Vec r = 1) := by
    intro r hr
    have hb := bandDivisorExpr_eval_on_hit_and_free (by norm_num : 1 < 79) narrowTuple34Vec hinj79 r
    rw [Nat.mod_eq_of_lt hr] at hb
    unfold singleBand79Expr
    simp only [DivisorExpr.eval_linComb, DivisorExpr.eval_const]
    exact ⟨fun hh => by rw [hb.1 hh]; norm_num, fun hf => by rw [hb.2 hf]; norm_num⟩
  refine ⟨hd79, ?_, ?_⟩
  · rw [mul_tiltedOrdinaryForm_eq_mod_avg wheel73_pos (by norm_num : 1 ≤ 79) hcopW79
      1 0 b0_wheel73 narrowTuple34Vec singleBand79Expr singleBand79Expr (DivisorExpr.const 0)
      hpE hpE (DivisorExpr.wellFormed_const wheel73 0).1 hd79 hd79
      (by rw [DivisorExpr.combinedModulus_const]; exact one_dvd 79)]
    rw [sum_range_split_hit_free narrowTuple34Vec]
    have hhit0 : (∑ r ∈ hitModSet narrowTuple34Vec 79,
        tiltedTwoSquareCost 1 0 (singleBand79Expr.eval narrowTuple34Vec r)
          (singleBand79Expr.eval narrowTuple34Vec r - singleBand79Expr.eval narrowTuple34Vec r)
          ((DivisorExpr.const 0).eval narrowTuple34Vec r)) = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      have hr_lt := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
      rw [(heval r hr_lt).1 hr, DivisorExpr.eval_const]
      unfold tiltedTwoSquareCost; norm_num
    have hfree1 : (∑ r ∈ freeModSet narrowTuple34Vec 79,
        tiltedTwoSquareCost 1 0 (singleBand79Expr.eval narrowTuple34Vec r)
          (singleBand79Expr.eval narrowTuple34Vec r - singleBand79Expr.eval narrowTuple34Vec r)
          ((DivisorExpr.const 0).eval narrowTuple34Vec r)) = 45 := by
      calc
        _ = ∑ _r ∈ freeModSet narrowTuple34Vec 79, (1 : ℝ) := by
              refine Finset.sum_congr rfl fun r hr => ?_
              have hr_lt := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
              rw [(heval r hr_lt).2 hr, DivisorExpr.eval_const]
              unfold tiltedTwoSquareCost; norm_num
        _ = 45 := by rw [Finset.sum_const, hcards.2.1]; norm_num
    rw [hhit0, hfree1]; norm_num
  · intro i₀
    rw [primeErasedScoreForm_eq_unitMod_avg wheel73_pos (by norm_num : 1 ≤ 79) hsq79 hcopW79
      b0_wheel73 narrowTuple34Vec admissible_wheel73_narrowTuple34Vec i₀
      singleBand79Expr singleBand79Expr hpE hpE hd79 hd79,
      Nat.totient_prime hp79]
    have hsum_eq :
        (∑ r ∈ (Finset.range 79).filter (fun r => Nat.Coprime 79 (r + narrowTuple34Vec i₀)),
          (2 * singleBand79Expr.eval narrowTuple34Vec r *
              singleBand79Expr.eval narrowTuple34Vec r -
            singleBand79Expr.eval narrowTuple34Vec r ^ 2)) =
        ∑ _r ∈ freeModSet narrowTuple34Vec 79, (1 : ℝ) := by
      rw [Finset.sum_filter, sum_range_split_hit_free narrowTuple34Vec]
      have hh0 : (∑ r ∈ hitModSet narrowTuple34Vec 79,
          if Nat.Coprime 79 (r + narrowTuple34Vec i₀) then
            2 * singleBand79Expr.eval narrowTuple34Vec r *
                singleBand79Expr.eval narrowTuple34Vec r -
              singleBand79Expr.eval narrowTuple34Vec r ^ 2
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun r hr => ?_
        have hr_lt := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
        rw [(heval r hr_lt).1 hr]; simp
      have hf1 : (∑ r ∈ freeModSet narrowTuple34Vec 79,
          if Nat.Coprime 79 (r + narrowTuple34Vec i₀) then
            2 * singleBand79Expr.eval narrowTuple34Vec r *
                singleBand79Expr.eval narrowTuple34Vec r -
              singleBand79Expr.eval narrowTuple34Vec r ^ 2
          else 0) = ∑ _r ∈ freeModSet narrowTuple34Vec 79, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun r hr => ?_
        have hr_lt := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
        have hnone := (Finset.mem_filter.mp hr).2
        have hcop : Nat.Coprime 79 (r + narrowTuple34Vec i₀) :=
          hp79.coprime_iff_not_dvd.mpr fun hd => hnone ⟨i₀, hd⟩
        rw [(ite_eq_left_of_eq_true _ _ (eq_true hcop)), (heval r hr_lt).2 hr]; norm_num
      rw [hh0, zero_add, hf1]
    rw [hsum_eq, Finset.sum_const, hcards.2.1]; norm_num

end TruthMines.TwinPrimeParityBarrier
