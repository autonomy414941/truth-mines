import TruthMines.GrimmConjecture.Defs

set_option autoImplicit false

namespace TruthMines.GrimmConjecture

/-!
# Sharp `k ≥ 6` Triple-Smooth Theorem, Unconditional Lengths `k ≤ 5`, and All-Length Composite Corollary

Proves:
1. **Pólya–Erdős–Selfridge Two-Prime Valuation Drop**:
   - `start_le_sq_of_three_subset_two_primes`: any `3`-element subset `T ⊆ [n, n + k - 1]` (`n ≥ 2`)
     whose prime support has size `≤ 2` forces `n ≤ (k - 1)^2`.
   - `five_mul_start_le_three_mul_sq_of_three_subset_two_primes`: when `12 ≤ k ≤ n`, a power-of-two
     dyadic sandwich sharpens this to `5 * n ≤ 3 * (k - 1)^2` with zero Baker/transcendence input.
2. **Disjoint Coprime-Divisor Smoothness Lower Bound** (`card_smoothKernel_ge_of_pairwise_coprime`)
   and **Universal Odd-Shift Coprime Quadruple** (`four_le_card_smoothKernel_of_large_length`).
3. **Sharp Triple-Smooth Theorem (`k ≥ 6`)** (`hasDistinctPrimeDivisors_of_smoothKernel_card_le_three`):
   for every `n ≥ 2` and `k ≥ 6`, `(smoothKernel n k).card ≤ 3 → HasDistinctPrimeDivisors n k`,
   lowering Yi Yu's Dec 3, 2026 threshold (`k ≥ 64`, `doi:10.5281/zenodo.24774846`, unformalized)
   down to the exact sharp threshold `k ≥ 6` (paired with `smoothKernel_eight_five_card_and_failure`).
4. **Unconditional Lengths `k ≤ 5` and All-Length Composite Triple-Smooth Theorem**
   (`grimm_of_length_le_five`, `grimm_of_smoothKernel_card_le_three`).
-/

/-! ## Part 1: Two-Prime Factorization and Pólya–Erdős–Selfridge Valuation Bounds -/

/-- Any positive integer `x` whose prime divisors lie in `{p, q}` (`p ≠ q` primes) factors as
`p ^ (x.factorization p) * q ^ (x.factorization q)`. -/
theorem eq_pow_mul_pow_of_primeFactors_subset_pair {x p q : ℕ} (hx : 0 < x)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hsub : x.primeFactors ⊆ {p, q}) :
    p ^ (x.factorization p) * q ^ (x.factorization q) = x := by
  have hdp : p ^ (x.factorization p) ∣ x := Nat.ordProj_dvd x p
  have hdq : q ^ (x.factorization q) ∣ x := Nat.ordProj_dvd x q
  have hnot_p_succ : ¬ (p ^ (x.factorization p + 1) ∣ x) :=
    Nat.pow_succ_factorization_not_dvd (by omega) hp
  have hnot_q_succ : ¬ (q ^ (x.factorization q + 1) ∣ x) :=
    Nat.pow_succ_factorization_not_dvd (by omega) hq
  generalize hep : x.factorization p = ep at hdp hnot_p_succ ⊢
  generalize heq : x.factorization q = eq at hdq hnot_q_succ ⊢
  have hcop_pq : Nat.Coprime p q := (hp.coprime_iff_not_dvd).mpr fun h =>
    hpq ((Nat.dvd_prime hq).mp h |>.resolve_left hp.ne_one)
  have hcop_pow : Nat.Coprime (p ^ ep) (q ^ eq) := hcop_pq.pow _ _
  rcases hcop_pow.mul_dvd_of_dvd_of_dvd hdp hdq with ⟨c, hcx⟩
  have hc1 : c = 1 := by
    by_contra hne1
    set r := c.minFac
    have hrp : r.Prime := Nat.minFac_prime hne1
    have hrd_c : r ∣ c := Nat.minFac_dvd c
    have hrd_x : r ∣ x := by
      rw [hcx]
      exact dvd_mul_of_dvd_right hrd_c _
    have hrmem : r ∈ x.primeFactors := Nat.mem_primeFactors.mpr ⟨hrp, hrd_x, by omega⟩
    rcases Finset.mem_insert.mp (hsub hrmem) with hr_eq_p | hrq
    · rw [hr_eq_p] at hrd_c
      rcases hrd_c with ⟨u, hcu⟩
      apply hnot_p_succ
      refine ⟨q ^ eq * u, ?_⟩
      rw [hcx, hcu, pow_succ]
      ring
    · rw [Finset.mem_singleton.mp hrq] at hrd_c
      rcases hrd_c with ⟨u, hcu⟩
      apply hnot_q_succ
      refine ⟨p ^ ep * u, ?_⟩
      rw [hcx, hcu, pow_succ]
      ring
  rw [hcx, hc1, mul_one]

/-- If `x` (`x ≥ 1`) has no prime factors outside `{p}` (`p` prime), then `x = p ^ (x.factorization p)`. -/
theorem eq_pow_of_primeFactors_subset_singleton {x p : ℕ} (hx : 0 < x) (hp : p.Prime)
    (hsub : x.primeFactors ⊆ {p}) : p ^ (x.factorization p) = x := by
  by_cases hp2 : p = 2
  · subst hp2
    have hsub2 : x.primeFactors ⊆ {2, 3} :=
      Finset.Subset.trans hsub (by intro r hr; simp [Finset.mem_singleton.mp hr])
    have h3not : 3 ∉ x.primeFactors := fun h => by
      have := Finset.mem_singleton.mp (hsub h); omega
    have h3z : x.factorization 3 = 0 := by
      rw [← Nat.support_factorization] at h3not
      exact Finsupp.notMem_support_iff.mp h3not
    have heq := eq_pow_mul_pow_of_primeFactors_subset_pair hx Nat.prime_two Nat.prime_three
      (by decide) hsub2
    simpa [h3z] using heq
  · have hsub2 : x.primeFactors ⊆ {p, 2} :=
      Finset.Subset.trans hsub (by intro r hr; simp [Finset.mem_singleton.mp hr])
    have h2not : 2 ∉ x.primeFactors := fun h =>
      hp2 (Finset.mem_singleton.mp (hsub h)).symm
    have h2z : x.factorization 2 = 0 := by
      rw [← Nat.support_factorization] at h2not
      exact Finsupp.notMem_support_iff.mp h2not
    have heq := eq_pow_mul_pow_of_primeFactors_subset_pair hx hp Nat.prime_two hp2 hsub2
    simpa [h2z] using heq

/-- If `x ≠ y` in `[n, n + k - 1]` satisfy `x.factorization p ≤ y.factorization p`, then
`p ^ (x.factorization p)` divides `|y - x|` and satisfies `p ^ (x.factorization p) ≤ k - 1`. -/
theorem pow_factorization_dvd_diff_and_le {n k x y p : ℕ}
    (hx : x ∈ Finset.Ico n (n + k)) (hy : y ∈ Finset.Ico n (n + k))
    (hne : x ≠ y) (hle_f : x.factorization p ≤ y.factorization p) :
    (p ^ (x.factorization p) ∣ (max x y - min x y)) ∧ p ^ (x.factorization p) ≤ k - 1 := by
  have hdx : p ^ (x.factorization p) ∣ x := Nat.ordProj_dvd x p
  have hdy : p ^ (x.factorization p) ∣ y :=
    dvd_trans (Nat.pow_dvd_pow p hle_f) (Nat.ordProj_dvd y p)
  have hd_diff : p ^ (x.factorization p) ∣ (max x y - min x y) := by
    rcases le_total x y with hxy | hyx
    · simp [max_eq_right hxy, min_eq_left hxy, Nat.dvd_sub hdy hdx]
    · simp [max_eq_left hyx, min_eq_right hyx, Nat.dvd_sub hdx hdy]
  rw [Finset.mem_Ico] at hx hy
  have hdiff_pos : 0 < max x y - min x y := by omega
  have hdiff_le : max x y - min x y ≤ k - 1 := by omega
  exact ⟨hd_diff, le_trans (Nat.le_of_dvd hdiff_pos hd_diff) hdiff_le⟩

/-- Helper extracting two distinct primes `{p, q}` containing any prime set `P` of size `≤ 2`. -/
theorem exists_distinct_prime_pair_superset {P : Finset ℕ}
    (hprime : ∀ r ∈ P, r.Prime) (hcard : P.card ≤ 2) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ P ⊆ {p, q} := by
  interval_cases hc : P.card
  · rw [Finset.card_eq_zero] at hc
    subst hc
    exact ⟨2, 3, Nat.prime_two, Nat.prime_three, by decide, Finset.empty_subset _⟩
  · rcases Finset.card_eq_one.mp hc with ⟨p, rfl⟩
    have hp : p.Prime := hprime p (Finset.mem_singleton_self p)
    by_cases hp2 : p = 2
    · subst hp2
      exact ⟨2, 3, Nat.prime_two, Nat.prime_three, by decide,
        by intro r hr; simp [Finset.mem_singleton.mp hr]⟩
    · exact ⟨p, 2, hp, Nat.prime_two, hp2,
        by intro r hr; simp [Finset.mem_singleton.mp hr]⟩
  · rcases Finset.card_eq_two.mp hc with ⟨p, q, hpq, rfl⟩
    exact ⟨p, q, hprime p (by simp), hprime q (by simp), hpq, Finset.Subset.refl _⟩

/-- Given a `3`-element subset `T`, extract `xp, xq, xs ∈ T` with `xs ≠ xp`, `xs ≠ xq`,
where `xp` maximizes `v_p` and `xq` maximizes `v_q`. -/
theorem exists_maximizers_and_witness {T : Finset ℕ} (hcard : T.card = 3) (p q : ℕ) :
    ∃ xp xq xs : ℕ,
      xp ∈ T ∧ xq ∈ T ∧ xs ∈ T ∧
      xs ≠ xp ∧ xs ≠ xq ∧
      (∀ z ∈ T, z.factorization p ≤ xp.factorization p) ∧
      (∀ z ∈ T, z.factorization q ≤ xq.factorization q) := by
  have hne : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨xp, hxpT, hxp_max⟩ := Finset.exists_max_image T (fun z => z.factorization p) hne
  obtain ⟨xq, hxqT, hxq_max⟩ := Finset.exists_max_image T (fun z => z.factorization q) hne
  have hpair_card : ({xp, xq} : Finset ℕ).card ≤ 2 := Finset.card_le_two
  have hsdiff_pos : 0 < (T \ {xp, xq}).card := by
    have hunion : T ⊆ (T \ {xp, xq}) ∪ {xp, xq} := by
      intro z hz
      by_cases hzm : z ∈ ({xp, xq} : Finset ℕ)
      · exact Finset.mem_union_right _ hzm
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz, hzm⟩)
    have hcu := le_trans (Finset.card_le_card hunion) (Finset.card_union_le _ _)
    omega
  rcases Finset.card_pos.mp hsdiff_pos with ⟨xs, hxs_sd⟩
  rw [Finset.mem_sdiff] at hxs_sd
  refine ⟨xp, xq, xs, hxpT, hxqT, hxs_sd.1, ?_, ?_, hxp_max, hxq_max⟩
  · intro h; exact hxs_sd.2 (by simp [h])
  · intro h; exact hxs_sd.2 (by simp [h])

/-- **Universal Quadratic Valuation Drop (`n ≤ (k - 1)^2`)**:
If `T ⊆ [n, n + k - 1]` (`n ≥ 2`) has `T.card = 3` and `(T.biUnion Nat.primeFactors).card ≤ 2`,
then `n ≤ (k - 1)^2`. -/
theorem start_le_sq_of_three_subset_two_primes {n k : ℕ} (hn : 2 ≤ n)
    {T : Finset ℕ} (hT : T ⊆ Finset.Ico n (n + k)) (hcard : T.card = 3)
    (hprimes : (T.biUnion Nat.primeFactors).card ≤ 2) :
    n ≤ (k - 1) ^ 2 := by
  have hP_prime : ∀ r ∈ T.biUnion Nat.primeFactors, r.Prime := by
    intro r hr
    rcases Finset.mem_biUnion.mp hr with ⟨x, _, hrx⟩
    exact Nat.prime_of_mem_primeFactors hrx
  obtain ⟨p, q, hp, hq, hpq, hPsub⟩ := exists_distinct_prime_pair_superset hP_prime hprimes
  obtain ⟨xp, xq, xs, hxpT, hxqT, hxsT, hne_p, hne_q, hmax_p, hmax_q⟩ :=
    exists_maximizers_and_witness hcard p q
  have hxs_ico := hT hxsT
  have hxp_ico := hT hxpT
  have hxq_ico := hT hxqT
  have hxs_pos : 0 < xs := by have := Finset.mem_Ico.mp hxs_ico; omega
  have hxs_sub : xs.primeFactors ⊆ {p, q} :=
    Finset.Subset.trans (Finset.subset_biUnion_of_mem Nat.primeFactors hxsT) hPsub
  have hfac := eq_pow_mul_pow_of_primeFactors_subset_pair hxs_pos hp hq hpq hxs_sub
  have hle_p := (pow_factorization_dvd_diff_and_le hxs_ico hxp_ico hne_p (hmax_p xs hxsT)).2
  have hle_q := (pow_factorization_dvd_diff_and_le hxs_ico hxq_ico hne_q (hmax_q xs hxsT)).2
  have hn_le_xs : n ≤ xs := (Finset.mem_Ico.mp hxs_ico).1
  calc
    n ≤ xs := hn_le_xs
    _ = p ^ (xs.factorization p) * q ^ (xs.factorization q) := hfac.symm
    _ ≤ (k - 1) * (k - 1) := Nat.mul_le_mul hle_p hle_q
    _ = (k - 1) ^ 2 := by ring

private theorem pow_mod_two_eq_one {m : ℕ} (hm : m % 2 = 1) :
    ∀ e : ℕ, (m ^ e) % 2 = 1
  | 0 => rfl
  | e + 1 => by
      rw [pow_succ, Nat.mul_mod, pow_mod_two_eq_one hm e, hm]

/-- Core dyadic power-of-two sandwich contradiction when `p = 2` and `q ≠ 2` is an odd prime. -/
private theorem dyadic_sandwich_contradiction {k a b q u v : ℕ}
    (hk : 12 ≤ k) (hq : q.Prime) (hq2 : q ≠ 2)
    (hA_le : 2 ^ a ≤ k - 1) (hB_le : q ^ b ≤ k - 1)
    (hA_gt : 3 * (k - 1) < 5 * 2 ^ a) (hB_gt : 3 * (k - 1) < 5 * q ^ b)
    (hcases : (q ^ b + 1 = 2 ^ u ∧ 2 ^ a + 1 = q ^ v) ∨
              (q ^ b - 1 = 2 ^ u ∧ 2 ^ a - 1 = q ^ v)) : False := by
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hb_pos : 1 ≤ b := by
    rcases b with _ | b'
    · simp at hB_gt; omega
    · exact Nat.succ_le_succ (Nat.zero_le _)
  have hq_dvd_B : q ∣ q ^ b := dvd_pow_self q (by omega)
  have hnot_q_two : ¬ (q ∣ 2) := by
    intro hdiv
    have := Nat.le_of_dvd (by decide) hdiv
    omega
  rcases hcases with ⟨hBp, hAp⟩ | ⟨hBm, hAm⟩
  · have hu_lt : ¬ (u + 1 ≤ a) := by
      intro hle
      have hpow : 2 ^ (u + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) hle
      have hpow' : 2 * 2 ^ u ≤ 2 ^ a := by simpa [pow_succ, mul_comm] using hpow
      omega
    have ha_lt : ¬ (a + 1 ≤ u) := by
      intro hle
      have hpow : 2 ^ (a + 1) ≤ 2 ^ u := Nat.pow_le_pow_right (by decide) hle
      have hpow' : 2 * 2 ^ a ≤ 2 ^ u := by simpa [pow_succ, mul_comm] using hpow
      omega
    have hua : u = a := by omega
    have hAB : q ^ b + 1 = 2 ^ a := by rwa [hua] at hBp
    have hv_pos : 1 ≤ v := by
      rcases v with _ | v'
      · simp at hAp
      · exact Nat.succ_le_succ (Nat.zero_le _)
    have hq_dvd_Ap : q ∣ q ^ v := dvd_pow_self q (by omega)
    rw [← hAp, ← hAB] at hq_dvd_Ap
    have h2eq : q ^ b + 1 + 1 = q ^ b + 2 := by ring
    rw [h2eq] at hq_dvd_Ap
    exact hnot_q_two ((Nat.dvd_add_right hq_dvd_B).mp hq_dvd_Ap)
  · have hu_lt : ¬ (u + 1 ≤ a) := by
      intro hle
      have hpow : 2 ^ (u + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) hle
      have hpow' : 2 * 2 ^ u ≤ 2 ^ a := by simpa [pow_succ, mul_comm] using hpow
      omega
    have ha_lt : ¬ (a + 1 ≤ u) := by
      intro hle
      have hpow : 2 ^ (a + 1) ≤ 2 ^ u := Nat.pow_le_pow_right (by decide) hle
      have hpow' : 2 * 2 ^ a ≤ 2 ^ u := by simpa [pow_succ, mul_comm] using hpow
      omega
    have hua : u = a := by omega
    have hAB : q ^ b - 1 = 2 ^ a := by rwa [hua] at hBm
    have hv_pos : 1 ≤ v := by
      rcases v with _ | v'
      · have h1 : 2 ^ a - 1 = 1 := by rwa [pow_zero] at hAm
        omega
      · exact Nat.succ_le_succ (Nat.zero_le _)
    have hq_dvd_Am : q ∣ q ^ v := dvd_pow_self q (by omega)
    rw [← hAm, ← hAB] at hq_dvd_Am
    have h2eq : (q ^ b - 1 - 1) + 2 = q ^ b := by omega
    rw [← h2eq] at hq_dvd_B
    exact hnot_q_two ((Nat.dvd_add_right hq_dvd_Am).mp hq_dvd_B)

/-- **Sharpened `3/5` Quadratic Valuation Drop (`5 * n ≤ 3 * (k - 1)^2` for `12 ≤ k ≤ n`)**. -/
theorem five_mul_start_le_three_mul_sq_of_three_subset_two_primes {n k : ℕ}
    (hk : 12 ≤ k) (hkn : k ≤ n)
    {T : Finset ℕ} (hT : T ⊆ Finset.Ico n (n + k)) (hcard : T.card = 3)
    (hprimes : (T.biUnion Nat.primeFactors).card ≤ 2) :
    5 * n ≤ 3 * (k - 1) ^ 2 := by
  have hP_prime : ∀ r ∈ T.biUnion Nat.primeFactors, r.Prime := by
    intro r hr
    rcases Finset.mem_biUnion.mp hr with ⟨x, _, hrx⟩
    exact Nat.prime_of_mem_primeFactors hrx
  obtain ⟨p, q, hp, hq, hpq, hPsub⟩ := exists_distinct_prime_pair_superset hP_prime hprimes
  obtain ⟨xp, xq, xs, hxpT, hxqT, hxsT, hne_p, hne_q, hmax_p, hmax_q⟩ :=
    exists_maximizers_and_witness hcard p q
  have hxs_ico := hT hxsT
  have hxp_ico := hT hxpT
  have hxq_ico := hT hxqT
  have hxs_pos : 0 < xs := by have := Finset.mem_Ico.mp hxs_ico; omega
  have hxs_sub : xs.primeFactors ⊆ {p, q} :=
    Finset.Subset.trans (Finset.subset_biUnion_of_mem Nat.primeFactors hxsT) hPsub
  have hxp_sub : xp.primeFactors ⊆ {p, q} :=
    Finset.Subset.trans (Finset.subset_biUnion_of_mem Nat.primeFactors hxpT) hPsub
  have hxq_sub : xq.primeFactors ⊆ {p, q} :=
    Finset.Subset.trans (Finset.subset_biUnion_of_mem Nat.primeFactors hxqT) hPsub
  obtain ⟨hdvd_p, hA_le⟩ :=
    pow_factorization_dvd_diff_and_le hxs_ico hxp_ico hne_p (hmax_p xs hxsT)
  obtain ⟨hdvd_q, hB_le⟩ :=
    pow_factorization_dvd_diff_and_le hxs_ico hxq_ico hne_q (hmax_q xs hxsT)
  have hfac := eq_pow_mul_pow_of_primeFactors_subset_pair hxs_pos hp hq hpq hxs_sub
  generalize ha_def : xs.factorization p = a at hdvd_p hA_le hfac
  generalize hb_def : xs.factorization q = b at hdvd_q hB_le hfac
  obtain ⟨A, hA_def⟩ : ∃ A, p ^ a = A := ⟨p ^ a, rfl⟩
  obtain ⟨B, hB_def⟩ : ∃ B, q ^ b = B := ⟨q ^ b, rfl⟩
  rw [hA_def] at hdvd_p hA_le hfac
  rw [hB_def] at hdvd_q hB_le hfac
  have hn_le_xs : n ≤ xs := (Finset.mem_Ico.mp hxs_ico).1
  by_contra hnot
  have hsq_eq : (k - 1) ^ 2 = (k - 1) * (k - 1) := sq (k - 1)
  have hAB_gt : 3 * ((k - 1) * (k - 1)) < 5 * (A * B) := by omega
  have hA_gt : 3 * (k - 1) < 5 * A := by
    by_contra hle
    have : 5 * (A * B) ≤ 3 * ((k - 1) * (k - 1)) := by nlinarith
    omega
  have hB_gt : 3 * (k - 1) < 5 * B := by
    by_contra hle
    have : 5 * (A * B) ≤ 3 * ((k - 1) * (k - 1)) := by nlinarith
    omega
  have hxs_bounds := Finset.mem_Ico.mp hxs_ico
  have hxp_bounds := Finset.mem_Ico.mp hxp_ico
  have hxq_bounds := Finset.mem_Ico.mp hxq_ico
  have hdiff_p_eq : max xs xp - min xs xp = A := by
    rcases hdvd_p with ⟨c, hc⟩
    have hpos : 0 < max xs xp - min xs xp := by omega
    have hle : max xs xp - min xs xp ≤ k - 1 := by omega
    have hc1 : c = 1 := by
      rcases c with _ | _ | c'
      · simp at hc; omega
      · rfl
      · have h2A : 2 * A ≤ max xs xp - min xs xp := by rw [hc]; nlinarith
        omega
    rw [hc, hc1, mul_one]
  have hdiff_q_eq : max xs xq - min xs xq = B := by
    rcases hdvd_q with ⟨c, hc⟩
    have hpos : 0 < max xs xq - min xs xq := by omega
    have hle : max xs xq - min xs xq ≤ k - 1 := by omega
    have hc1 : c = 1 := by
      rcases c with _ | _ | c'
      · simp at hc; omega
      · rfl
      · have h2B : 2 * B ≤ max xs xq - min xs xq := by rw [hc]; nlinarith
        omega
    rw [hc, hc1, mul_one]
  have halign : (xp = A * (B + 1) ∧ xq = B * (A + 1)) ∨
                (xp = A * (B - 1) ∧ xq = B * (A - 1)) := by
    rcases lt_or_gt_of_ne hne_p with hlt_p | hgt_p <;>
      rcases lt_or_gt_of_ne hne_q with hlt_q | hgt_q
    · left
      have h1 : xp - xs = A := by
        simpa [max_eq_right (le_of_lt hlt_p), min_eq_left (le_of_lt hlt_p)] using hdiff_p_eq
      have h2 : xq - xs = B := by
        simpa [max_eq_right (le_of_lt hlt_q), min_eq_left (le_of_lt hlt_q)] using hdiff_q_eq
      have hxp_eq : xp = xs + A := by omega
      have hxq_eq : xq = xs + B := by omega
      refine ⟨?_, ?_⟩
      · rw [hxp_eq, ← hfac]; ring
      · rw [hxq_eq, ← hfac]; ring
    · exfalso
      have h1 : xp - xs = A := by
        simpa [max_eq_right (le_of_lt hlt_p), min_eq_left (le_of_lt hlt_p)] using hdiff_p_eq
      have h2 : xs - xq = B := by
        simpa [max_eq_left (le_of_lt hgt_q), min_eq_right (le_of_lt hgt_q)] using hdiff_q_eq
      omega
    · exfalso
      have h1 : xs - xp = A := by
        simpa [max_eq_left (le_of_lt hgt_p), min_eq_right (le_of_lt hgt_p)] using hdiff_p_eq
      have h2 : xq - xs = B := by
        simpa [max_eq_right (le_of_lt hlt_q), min_eq_left (le_of_lt hlt_q)] using hdiff_q_eq
      omega
    · right
      have h1 : xs - xp = A := by
        simpa [max_eq_left (le_of_lt hgt_p), min_eq_right (le_of_lt hgt_p)] using hdiff_p_eq
      have h2 : xs - xq = B := by
        simpa [max_eq_left (le_of_lt hgt_q), min_eq_right (le_of_lt hgt_q)] using hdiff_q_eq
      have hxp_add : xp + A = xs := by omega
      have hxq_add : xq + B = xs := by omega
      have hB_cancel : A * (B - 1) + A = A * B := by
        rcases B with _ | B'
        · omega
        · change A * B' + A = A * (B' + 1); ring
      have hA_cancel : B * (A - 1) + B = A * B := by
        rcases A with _ | A'
        · omega
        · change B * A' + B = (A' + 1) * B; ring
      omega
  have hb_pos : 1 ≤ b := by
    rcases b with _ | b'
    · rw [pow_zero] at hB_def; omega
    · exact Nat.succ_le_succ (Nat.zero_le _)
  have ha_pos : 1 ≤ a := by
    rcases a with _ | a'
    · rw [pow_zero] at hA_def; omega
    · exact Nat.succ_le_succ (Nat.zero_le _)
  have hq_dvd_B : q ∣ B := hB_def ▸ dvd_pow_self q (by omega)
  have hp_dvd_A : p ∣ A := hA_def ▸ dvd_pow_self p (by omega)
  have hxp_ne0 : xp ≠ 0 := by omega
  have hxq_ne0 : xq ≠ 0 := by omega
  have hpow_forms :
      ∃ u v : ℕ, (B + 1 = p ^ u ∧ A + 1 = q ^ v) ∨ (B - 1 = p ^ u ∧ A - 1 = q ^ v) := by
    rcases halign with ⟨hxp_eq, hxq_eq⟩ | ⟨hxp_eq, hxq_eq⟩
    · have hBp_sub : (B + 1).primeFactors ⊆ {p} := by
        intro r hr
        have hr_p := Nat.prime_of_mem_primeFactors hr
        have hr_d := Nat.dvd_of_mem_primeFactors hr
        have hr_xp : r ∈ xp.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hr_p, hxp_eq ▸ dvd_mul_of_dvd_right hr_d A, hxp_ne0⟩
        rcases Finset.mem_insert.mp (hxp_sub hr_xp) with rfl | hrq
        · exact Finset.mem_singleton_self _
        · rw [Finset.mem_singleton.mp hrq] at hr_d hr_p
          exact False.elim (hr_p.not_dvd_one ((Nat.dvd_add_right hq_dvd_B).mp hr_d))
      have hAp_sub : (A + 1).primeFactors ⊆ {q} := by
        intro r hr
        have hr_p := Nat.prime_of_mem_primeFactors hr
        have hr_d := Nat.dvd_of_mem_primeFactors hr
        have hr_xq : r ∈ xq.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hr_p, hxq_eq ▸ dvd_mul_of_dvd_right hr_d B, hxq_ne0⟩
        rcases Finset.mem_insert.mp (hxq_sub hr_xq) with rfl | hrq
        · exact False.elim (hr_p.not_dvd_one ((Nat.dvd_add_right hp_dvd_A).mp hr_d))
        · exact hrq
      exact ⟨(B + 1).factorization p, (A + 1).factorization q, Or.inl
        ⟨(eq_pow_of_primeFactors_subset_singleton (by omega) hp hBp_sub).symm,
         (eq_pow_of_primeFactors_subset_singleton (by omega) hq hAp_sub).symm⟩⟩
    · have hBm_sub : (B - 1).primeFactors ⊆ {p} := by
        intro r hr
        have hr_p := Nat.prime_of_mem_primeFactors hr
        have hr_d := Nat.dvd_of_mem_primeFactors hr
        have hr_xp : r ∈ xp.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hr_p, hxp_eq ▸ dvd_mul_of_dvd_right hr_d A, hxp_ne0⟩
        rcases Finset.mem_insert.mp (hxp_sub hr_xp) with rfl | hrq
        · exact Finset.mem_singleton_self _
        · rw [Finset.mem_singleton.mp hrq] at hr_d hr_p
          have hBeq : (B - 1) + 1 = B := by omega
          rw [← hBeq] at hq_dvd_B
          exact False.elim (hr_p.not_dvd_one ((Nat.dvd_add_right hr_d).mp hq_dvd_B))
      have hAm_sub : (A - 1).primeFactors ⊆ {q} := by
        intro r hr
        have hr_p := Nat.prime_of_mem_primeFactors hr
        have hr_d := Nat.dvd_of_mem_primeFactors hr
        have hr_xq : r ∈ xq.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hr_p, hxq_eq ▸ dvd_mul_of_dvd_right hr_d B, hxq_ne0⟩
        rcases Finset.mem_insert.mp (hxq_sub hr_xq) with rfl | hrq
        · have hAeq : (A - 1) + 1 = A := by omega
          rw [← hAeq] at hp_dvd_A
          exact False.elim (hr_p.not_dvd_one ((Nat.dvd_add_right hr_d).mp hp_dvd_A))
        · exact hrq
      exact ⟨(B - 1).factorization p, (A - 1).factorization q, Or.inr
        ⟨(eq_pow_of_primeFactors_subset_singleton (by omega) hp hBm_sub).symm,
         (eq_pow_of_primeFactors_subset_singleton (by omega) hq hAm_sub).symm⟩⟩
  rcases hpow_forms with ⟨u, v, hforms⟩
  subst hA_def; subst hB_def
  by_cases hp2 : p = 2
  · subst hp2
    exact dyadic_sandwich_contradiction hk hq hpq.symm hA_le hB_le hA_gt hB_gt hforms
  · by_cases hq2 : q = 2
    · subst hq2
      have hforms_symm : (p ^ a + 1 = 2 ^ v ∧ 2 ^ b + 1 = p ^ u) ∨
                         (p ^ a - 1 = 2 ^ v ∧ 2 ^ b - 1 = p ^ u) := by
        rcases hforms with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h2, h1⟩
        · exact Or.inr ⟨h2, h1⟩
      exact dyadic_sandwich_contradiction hk hp hp2 hB_le hA_le hB_gt hA_gt hforms_symm
    · have hp_mod : p % 2 = 1 := by
        rcases hp.eq_two_or_odd with rfl | hodd
        · exact False.elim (hp2 rfl)
        · exact hodd
      have hq_mod : q % 2 = 1 := by
        rcases hq.eq_two_or_odd with rfl | hodd
        · exact False.elim (hq2 rfl)
        · exact hodd
      have hB_mod : (q ^ b) % 2 = 1 := pow_mod_two_eq_one hq_mod b
      have hpu_mod : (p ^ u) % 2 = 1 := pow_mod_two_eq_one hp_mod u
      rcases hforms with ⟨hBp, _⟩ | ⟨hBm, _⟩
      · have : (q ^ b + 1) % 2 = 1 := by rw [hBp]; exact hpu_mod
        omega
      · have hqb_ge : 1 ≤ q ^ b := by omega
        have : (q ^ b - 1) % 2 = 1 := by rw [hBm]; exact hpu_mod
        omega

/-! ## Part 2: Disjoint Coprime-Divisor Smoothness Lemma and Universal Length-10 Quadruple -/

theorem card_smoothKernel_ge_of_pairwise_coprime {n k : ℕ} (hn : 2 ≤ n)
    (D : Finset ℕ)
    (hD_range : ∀ d ∈ D, 1 ≤ d ∧ d ≤ k - 1)
    (hD_sq : ∀ d ∈ D, n + k - 1 < d * d)
    (hD_cop : ∀ d₁ ∈ D, ∀ d₂ ∈ D, d₁ ≠ d₂ → Nat.Coprime d₁ d₂) :
    D.card ≤ (smoothKernel n k).card := by
  let mult : ℕ → ℕ := fun d => ((n + d - 1) / d) * d
  have hmult_ico : ∀ d ∈ D, mult d ∈ Finset.Ico n (n + k) := by
    intro d hd
    obtain ⟨hd1, hdk⟩ := hD_range d hd
    dsimp [mult]
    rw [Finset.mem_Ico]
    have hdiv := Nat.div_add_mod (n + d - 1) d
    have hcomm : d * ((n + d - 1) / d) = ((n + d - 1) / d) * d := mul_comm _ _
    rw [hcomm] at hdiv
    have hmod := Nat.mod_lt (n + d - 1) (by omega : 0 < d)
    omega
  have hmult_smooth : ∀ d ∈ D, mult d ∈ smoothKernel n k := by
    intro d hd
    obtain ⟨hd1, hdk⟩ := hD_range d hd
    have hico := hmult_ico d hd
    have hsq := hD_sq d hd
    rw [mem_smoothKernel]
    refine ⟨hico, ?_⟩
    obtain ⟨m, hm_def⟩ : ∃ m, (n + d - 1) / d = m := ⟨(n + d - 1) / d, rfl⟩
    have hmd_bounds := Finset.mem_Ico.mp hico
    have hmd_eq : m * d = mult d := by dsimp [mult]; rw [hm_def]
    have hm_lt_d : m < d := by
      by_contra hge
      have hmul : d * d ≤ m * d := Nat.mul_le_mul_right d (by omega)
      rw [hmd_eq] at hmul
      omega
    have hm_pos : 1 ≤ m := by
      rcases m with _ | m'
      · rw [zero_mul] at hmd_eq
        omega
      · exact Nat.succ_le_succ (Nat.zero_le _)
    intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ m * d := hmd_eq.symm ▸ Nat.dvd_of_mem_primeFactors hp
    rcases hp_prime.dvd_mul.mp hp_dvd with hpm | hpd
    · have := Nat.le_of_dvd (by omega) hpm
      omega
    · have := Nat.le_of_dvd (by omega) hpd
      omega
  have hinj : Set.InjOn mult ↑D := by
    intro d₁ hd₁ d₂ hd₂ heq
    by_contra hne
    have hcop := hD_cop d₁ hd₁ d₂ hd₂ hne
    have hdvd1 : d₁ ∣ mult d₁ := dvd_mul_left d₁ _
    have hdvd2 : d₂ ∣ mult d₁ := heq ▸ dvd_mul_left d₂ _
    have hmul_dvd : d₁ * d₂ ∣ mult d₁ := hcop.mul_dvd_of_dvd_of_dvd hdvd1 hdvd2
    have hico := Finset.mem_Ico.mp (hmult_ico d₁ hd₁)
    have hle : d₁ * d₂ ≤ mult d₁ := Nat.le_of_dvd (by omega) hmul_dvd
    have hsq1 := hD_sq d₁ hd₁
    have hsq2 := hD_sq d₂ hd₂
    rcases le_total d₁ d₂ with h12 | h21
    · have hmul12 : d₁ * d₁ ≤ d₁ * d₂ := Nat.mul_le_mul_left d₁ h12
      omega
    · have hmul21 : d₂ * d₂ ≤ d₁ * d₂ := Nat.mul_le_mul_right d₂ h21
      omega
  calc
    D.card = (D.image mult).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (smoothKernel n k).card := Finset.card_le_card (by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
          exact hmult_smooth d hd)

theorem pairwise_coprime_odd_quadruple {s : ℕ} (hodd : s % 2 = 1) (hmod3 : s % 3 ≠ 0) :
    ∀ d₁ ∈ ({s, s + 2, s + 4, s + 6} : Finset ℕ),
      ∀ d₂ ∈ ({s, s + 2, s + 4, s + 6} : Finset ℕ),
        d₁ ≠ d₂ → Nat.Coprime d₁ d₂ := by
  have hnot2 : ∀ d ∈ ({s, s + 2, s + 4, s + 6} : Finset ℕ), ¬ (2 ∣ d) := by
    intro d hd hdiv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> omega
  have hhelper : ∀ a b : ℕ, a ∈ ({s, s + 2, s + 4, s + 6} : Finset ℕ) →
      b ∈ ({s, s + 2, s + 4, s + 6} : Finset ℕ) → a < b → Nat.Coprime a b := by
    intro a b ha hb hlt
    by_contra hnc
    obtain ⟨p, hp, hpa, hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hp_ne2 : p ≠ 2 := fun h => hnot2 a ha (h ▸ hpa)
    have hp_diff : p ∣ (b - a) := Nat.dvd_sub hpb hpa
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    have hdiff_cases : b - a = 2 ∨ b - a = 4 ∨ (a = s ∧ b - a = 6) := by
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> omega
    rcases hdiff_cases with hd2 | hd4 | ⟨rfl, hd6⟩
    · rw [hd2] at hp_diff
      have := Nat.le_of_dvd (by decide) hp_diff
      have := hp.two_le
      omega
    · rw [hd4] at hp_diff
      have h4 : 4 = 2 * 2 := rfl
      rw [h4] at hp_diff
      rcases hp.dvd_mul.mp hp_diff with h2 | h2 <;>
        · have := Nat.le_of_dvd (by decide) h2; have := hp.two_le; omega
    · rw [hd6] at hp_diff
      have h6 : 6 = 2 * 3 := rfl
      rw [h6] at hp_diff
      rcases hp.dvd_mul.mp hp_diff with h2 | h3
      · have := Nat.le_of_dvd (by decide) h2; have := hp.two_le; omega
      · have hp3 : p = 3 := by
          rcases (Nat.dvd_prime Nat.prime_three).mp h3 with h1 | h3'
          · exact False.elim (hp.ne_one h1)
          · exact h3'
        rw [hp3] at hpa
        exact hmod3 (Nat.mod_eq_zero_of_dvd hpa)
  intro d₁ hd₁ d₂ hd₂ hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hhelper d₁ d₂ hd₁ hd₂ hlt
  · exact (hhelper d₂ d₁ hd₂ hd₁ hgt).symm

/-- **Analytic Tail (`k ≥ 44`)**:
Whenever `44 ≤ k`, `2 ≤ n`, and `5 * n ≤ 3 * (k - 1)^2`, `4 ≤ (smoothKernel n k).card`. -/
theorem four_le_card_smoothKernel_of_large_length {n k : ℕ}
    (hk : 44 ≤ k) (hn : 2 ≤ n) (hbound : 5 * n ≤ 3 * (k - 1) ^ 2) :
    4 ≤ (smoothKernel n k).card := by
  set A := k - 11
  let m := if A % 2 = 0 then A + 1 else A + 2
  let s := if m % 3 = 0 then m + 2 else m
  have hs_odd : s % 2 = 1 := by dsimp [s, m]; split_ifs <;> omega
  have hs_mod3 : s % 3 ≠ 0 := by dsimp [s, m]; split_ifs <;> omega
  have hs_lo : k - 10 ≤ s := by dsimp [s, m, A]; split_ifs <;> omega
  have hs_hi : s + 6 ≤ k - 1 := by dsimp [s, m, A]; split_ifs <;> omega
  let D : Finset ℕ := {s, s + 2, s + 4, s + 6}
  have hD_card : D.card = 4 := by
    have hne1 : s ∉ ({s + 2, s + 4, s + 6} : Finset ℕ) := by simp
    have hne2 : s + 2 ∉ ({s + 4, s + 6} : Finset ℕ) := by simp
    have hne3 : s + 4 ∉ ({s + 6} : Finset ℕ) := by simp
    dsimp [D]
    rw [Finset.card_insert_of_notMem hne1, Finset.card_insert_of_notMem hne2,
        Finset.card_insert_of_notMem hne3, Finset.card_singleton]
  rw [← hD_card]
  refine card_smoothKernel_ge_of_pairwise_coprime hn D ?_ ?_
    (pairwise_coprime_odd_quadruple hs_odd hs_mod3)
  · intro d hd
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> omega
  · intro d hd
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hd
    have hd_ge : k - 10 ≤ d := by rcases hd with rfl | rfl | rfl | rfl <;> omega
    set j := k - 44
    have hk1 : k - 1 = j + 43 := by omega
    have hk10 : k - 10 = j + 34 := by omega
    rw [hk1] at hbound
    have hsq_k : 5 * (n + (j + 43)) < 5 * ((j + 34) * (j + 34)) := by nlinarith
    have hsq_d : (j + 34) * (j + 34) ≤ d * d := by
      rw [← hk10]
      exact Nat.mul_le_mul hd_ge hd_ge
    omega

/-! ## Part 3: Medium Lengths (`26 ≤ k ≤ 43`) and Structurally Recursive Small Lengths (`6 ≤ k ≤ 25`) -/

def mediumCoprimeQuadruple (k : ℕ) : Finset ℕ :=
  if k ≤ 27 then {21, 22, 23, 25}
  else if k = 28 then {22, 23, 25, 27}
  else if k = 29 then {23, 25, 26, 27}
  else if k ≤ 32 then {25, 26, 27, 29}
  else if k = 33 then {26, 27, 29, 31}
  else if k ≤ 35 then {27, 28, 29, 31}
  else if k = 36 then {28, 29, 31, 33}
  else if k = 37 then {29, 31, 32, 33}
  else if k ≤ 40 then {31, 32, 33, 35}
  else if k = 41 then {32, 33, 35, 37}
  else if k = 42 then {33, 34, 35, 37}
  else {34, 35, 37, 39}

theorem mediumCoprimeQuadruple_valid :
    ∀ k ∈ Finset.Icc 26 43,
      (mediumCoprimeQuadruple k).card = 4 ∧
      (∀ d ∈ mediumCoprimeQuadruple k, 1 ≤ d ∧ d ≤ k - 1) ∧
      (∀ d ∈ mediumCoprimeQuadruple k, (3 * (k - 1) ^ 2) / 5 + (k - 1) < d * d) ∧
      (∀ d₁ ∈ mediumCoprimeQuadruple k, ∀ d₂ ∈ mediumCoprimeQuadruple k,
        d₁ ≠ d₂ → Nat.Coprime d₁ d₂) := by
  decide

theorem four_le_card_smoothKernel_of_medium_length {n k : ℕ}
    (hk_lo : 26 ≤ k) (hk_hi : k ≤ 43) (hn : 2 ≤ n) (hbound : 5 * n ≤ 3 * (k - 1) ^ 2) :
    4 ≤ (smoothKernel n k).card := by
  have hk_mem : k ∈ Finset.Icc 26 43 := Finset.mem_Icc.mpr ⟨hk_lo, hk_hi⟩
  obtain ⟨hcard, hrange, hsq, hcop⟩ := mediumCoprimeQuadruple_valid k hk_mem
  rw [← hcard]
  refine card_smoothKernel_ge_of_pairwise_coprime hn (mediumCoprimeQuadruple k) hrange ?_ hcop
  intro d hd
  have hn_div : n ≤ (3 * (k - 1) ^ 2) / 5 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
  have h1 := hsq d hd
  omega

/-- The nine primes strictly less than `25`. -/
def primesListBelowTwentyFive : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23]

/-- Strip primes `< k` from `primesListBelowTwentyFive` with fuel `9` (`2^9 = 512 > 370`). -/
def stripSmallPrimes (k x : ℕ) : ℕ :=
  primesListBelowTwentyFive.foldl
    (fun acc p => if p < k then stripFactor p 9 acc else acc) x

theorem stripSmallPrimes_eq_one_iff {x k : ℕ} (hx1 : 1 ≤ x) (hx_lt : x < 512) (hk25 : k ≤ 25) :
    stripSmallPrimes k x = 1 ↔ ∀ p ∈ x.primeFactors, p < k := by
  have hstep : ∀ (ps : List ℕ) (acc : ℕ),
      1 ≤ acc →
      (∀ p ∈ acc.primeFactors, p < k → p ∈ ps) →
      (∀ p ∈ ps, p.Prime) →
      (acc < 512) →
      (ps.foldl (fun a p => if p < k then stripFactor p 9 a else a) acc = 1 ↔
        ∀ p ∈ acc.primeFactors, p < k) := by
    intro ps
    induction ps with
    | nil =>
        intro acc hacc hrem _ _
        simp only [List.foldl_nil]
        constructor
        · rintro rfl p hp
          exact False.elim ((Nat.prime_of_mem_primeFactors hp).not_dvd_one
            (Nat.dvd_of_mem_primeFactors hp))
        · intro hall
          by_contra hne1
          set q := acc.minFac
          have hqp : q.Prime := Nat.minFac_prime hne1
          have hqmem : q ∈ acc.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hqp, Nat.minFac_dvd acc, by omega⟩
          exact List.not_mem_nil (hrem q hqmem (hall q hqmem))
    | cons p ps ih =>
        intro acc hacc hrem hps_prime hacc_lt
        have hp_prime : p.Prime := hps_prime p List.mem_cons_self
        have hps_prime' : ∀ q ∈ ps, q.Prime :=
          fun q hq => hps_prime q (List.mem_cons_of_mem p hq)
        simp only [List.foldl_cons]
        by_cases hpk : p < k
        · simp only [hpk, ↓reduceIte]
          set nxt := stripFactor p 9 acc
          obtain ⟨hnxt_pos, hnxt_dvd⟩ := stripFactor_pos_and_dvd hp_prime.two_le 9 acc hacc
          have hnxt_lt : nxt < 512 := lt_of_le_of_lt (Nat.le_of_dvd hacc hnxt_dvd) hacc_lt
          have hnot_p_nxt : ¬ (p ∣ nxt) := by
            have hpow : ∀ (f m : ℕ), 0 < m → m < 2 ^ f → ¬ (p ∣ stripFactor p f m) := by
              intro f
              induction f with
              | zero => intro m hm hlt; omega
              | succ f ihf =>
                  intro m hm hlt
                  unfold stripFactor
                  split_ifs with hmod
                  · rcases Nat.dvd_of_mod_eq_zero hmod with ⟨q_div, hmq⟩
                    have hp2 := hp_prime.two_le
                    have hq_eq : m / p = q_div := by
                      rw [hmq]
                      exact Nat.mul_div_cancel_left q_div (by omega)
                    rw [hq_eq]
                    have hqpos : 0 < q_div := by
                      rcases q_div with _ | q'
                      · simp at hmq; omega
                      · exact Nat.succ_pos _
                    have hqlt : q_div < 2 ^ f := by
                      have h2q : 2 * q_div ≤ p * q_div := Nat.mul_le_mul_right q_div hp2
                      rw [pow_succ, hmq] at hlt
                      omega
                    exact ihf q_div hqpos hqlt
                  · intro hd; exact hmod (Nat.mod_eq_zero_of_dvd hd)
            exact hpow 9 acc hacc (by norm_num at hacc_lt ⊢; exact hacc_lt)
          have hrem_nxt : ∀ q ∈ nxt.primeFactors, q < k → q ∈ ps := by
            intro q hqm hqk
            have hqp := Nat.prime_of_mem_primeFactors hqm
            have hqd_nxt := Nat.dvd_of_mem_primeFactors hqm
            have hq_acc : q ∈ acc.primeFactors :=
              Nat.mem_primeFactors.mpr ⟨hqp, dvd_trans hqd_nxt hnxt_dvd, by omega⟩
            rcases List.mem_cons.mp (hrem q hq_acc hqk) with rfl | hqps
            · exact False.elim (hnot_p_nxt hqd_nxt)
            · exact hqps
          rw [ih nxt hnxt_pos hrem_nxt hps_prime' hnxt_lt]
          constructor
          · intro hn q hq_acc
            have hqp := Nat.prime_of_mem_primeFactors hq_acc
            have hqd := Nat.dvd_of_mem_primeFactors hq_acc
            rcases stripFactor_prime_dvd (d := p) 9 acc hqp hqd with hqp_dvd | hqn
            · have hqe : q = p := (Nat.dvd_prime hp_prime).mp hqp_dvd |>.resolve_left hqp.ne_one
              omega
            · exact hn q (Nat.mem_primeFactors.mpr ⟨hqp, hqn, by omega⟩)
          · intro hall q hqn
            have hqp := Nat.prime_of_mem_primeFactors hqn
            have hqd := Nat.dvd_of_mem_primeFactors hqn
            exact hall q (Nat.mem_primeFactors.mpr ⟨hqp, dvd_trans hqd hnxt_dvd, by omega⟩)
        · simp only [hpk, ↓reduceIte]
          have hrem' : ∀ q ∈ acc.primeFactors, q < k → q ∈ ps := by
            intro q hqm hqk
            rcases List.mem_cons.mp (hrem q hqm hqk) with rfl | hqps
            · exact False.elim (hpk hqk)
            · exact hqps
          exact ih acc hacc hrem' hps_prime' hacc_lt
  refine hstep primesListBelowTwentyFive x hx1 ?_ (by decide) hx_lt
  intro p hp hpk
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hmem_icc : p ∈ (List.range 25).filter (fun q => decide q.Prime) := by
    rw [List.mem_filter, List.mem_range]
    exact ⟨by omega, decide_eq_true hpp⟩
  have hlist_eq : (List.range 25).filter (fun q => decide q.Prime) = primesListBelowTwentyFive := by
    decide
  rwa [hlist_eq] at hmem_icc

def fastSmoothList (n k : ℕ) : List ℕ :=
  (List.range' n k).filter (fun x => stripSmallPrimes k x == 1)

theorem fastSmoothList_toFinset_eq_smoothKernel {n k : ℕ}
    (hn : 1 ≤ n) (htop : n + k ≤ 512) (hk25 : k ≤ 25) :
    (fastSmoothList n k).toFinset = smoothKernel n k := by
  ext x
  simp only [fastSmoothList, List.toFinset_filter, Finset.mem_filter, List.mem_toFinset,
    List.mem_range', beq_iff_eq, smoothKernel, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, hstr⟩
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    exact (stripSmallPrimes_eq_one_iff (by omega) (by omega) hk25).mp hstr
  · rintro ⟨⟨hlo, hhi⟩, hall⟩
    refine ⟨⟨x - n, by omega, by omega⟩, ?_⟩
    exact (stripSmallPrimes_eq_one_iff (by omega) (by omega) hk25).mpr hall

theorem fastSmoothList_nodup (n k : ℕ) : (fastSmoothList n k).Nodup :=
  (List.nodup_range' (s := n) (n := k)).filter _

def checkSmoothSliceValid (s : List ℕ) : Bool :=
  if s.length == 3 then
    3 ≤ (primesListBelowTwentyFive.filter (fun p => s.any (fun x => x % p == 0))).length
  else
    true

/-- Pure structurally recursive balanced-tree sliding-window checker (`O(log count)` recursion depth,
single-pass precomputed tag list, zero `WellFounded.fix`). -/
def checkSlidingWindows (k : ℕ) (winPred : List ℕ → Bool) : ℕ → ℕ → List (Option ℕ) → Bool
  | _, 0, _ => true
  | _, 1, xs => winPred ((xs.take k).filterMap id)
  | 0, _ + 2, _ => false
  | depth + 1, count + 2, xs =>
      let half := (count + 2) / 2
      checkSlidingWindows k winPred depth half xs &&
        checkSlidingWindows k winPred depth ((count + 2) - half) (xs.drop half)

theorem filterMap_map_smoothTag (p : ℕ → Bool) :
    ∀ (xs : List ℕ),
      (xs.map (fun x => if p x then some x else none)).filterMap id = xs.filter p
  | [] => rfl
  | x :: xs => by
      cases hp : p x
      · rw [List.map_cons, List.filter_cons, hp]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact filterMap_map_smoothTag p xs
      · rw [List.map_cons, List.filter_cons, hp]
        simp only [↓reduceIte, id_eq]
        exact congrArg (List.cons x) (filterMap_map_smoothTag p xs)

theorem take_range'_of_le :
    ∀ (k total lo : ℕ), k ≤ total → (List.range' lo total).take k = List.range' lo k
  | 0, _, _, _ => rfl
  | _ + 1, 0, _, h => by omega
  | k + 1, total + 1, lo, h => by
      simp [List.range', take_range'_of_le k total (lo + 1) (by omega)]

theorem drop_range'_of_le :
    ∀ (d total lo : ℕ), d ≤ total → (List.range' lo total).drop d = List.range' (lo + d) (total - d)
  | 0, total, lo, _ => by simp
  | _ + 1, 0, _, h => by omega
  | d + 1, total + 1, lo, h => by
      rw [List.range', List.drop_succ_cons, drop_range'_of_le d total (lo + 1) (by omega)]
      have h1 : lo + 1 + d = lo + (d + 1) := by omega
      have h2 : total + 1 - (d + 1) = total - d := by omega
      rw [h1, h2]

theorem checkSlidingWindows_sound (k : ℕ) (p : ℕ → Bool) (winPred : List ℕ → Bool) :
    ∀ (depth count lo total : ℕ),
      count + k ≤ total →
      checkSlidingWindows k winPred depth count
        ((List.range' lo total).map (fun x => if p x then some x else none)) = true →
      ∀ n : ℕ, lo ≤ n → n < lo + count → winPred ((List.range' n k).filter p) = true
  | _, 0, _, _, _, _, _, hlo, hhi => by omega
  | _, 1, lo, total, hle, hchk, n, hlo, hhi => by
      have hneq : n = lo := by omega
      subst hneq
      simp only [checkSlidingWindows] at hchk
      have htake :
          (((List.range' n total).map (fun x => if p x then some x else none)).take k).filterMap id =
            (List.range' n k).filter p := by
        rw [← List.map_take, take_range'_of_le k total n (by omega), filterMap_map_smoothTag]
      rwa [htake] at hchk
  | 0, _ + 2, _, _, _, hchk, _, _, _ => by simp [checkSlidingWindows] at hchk
  | depth + 1, count + 2, lo, total, hle, hchk, n, hlo, hhi => by
      simp only [checkSlidingWindows, Bool.and_eq_true] at hchk
      set half := (count + 2) / 2
      by_cases hnh : n < lo + half
      · exact checkSlidingWindows_sound k p winPred depth half lo total
          (by omega) hchk.1 n hlo hnh
      · have hdrop :
            ((List.range' lo total).map (fun x => if p x then some x else none)).drop half =
              (List.range' (lo + half) (total - half)).map (fun x => if p x then some x else none) := by
          rw [← List.map_drop, drop_range'_of_le half total lo (by omega)]
        have hright := hchk.2
        rw [hdrop] at hright
        exact checkSlidingWindows_sound k p winPred depth ((count + 2) - half)
          (lo + half) (total - half) (by omega) hright n (by omega) (by omega)

def runSmoothWindowScan (k lo count : ℕ) (winPred : List ℕ → Bool) : Bool :=
  checkSlidingWindows k winPred 10 count
    ((List.range' lo (count + k)).map
      (fun x => if stripSmallPrimes k x == 1 then some x else none))

theorem runSmoothWindowScan_sound {k lo count : ℕ} {winPred : List ℕ → Bool}
    (h : runSmoothWindowScan k lo count winPred = true)
    {n : ℕ} (hlo : lo ≤ n) (hhi : n < lo + count) :
    winPred (fastSmoothList n k) = true :=
  checkSlidingWindows_sound k (fun x => stripSmallPrimes k x == 1) winPred
    10 count lo (count + k) (le_refl _) h n hlo hhi

def smallLengthStartCap (k : ℕ) : ℕ :=
  if k < 12 then (k - 1) ^ 2 else (3 * (k - 1) ^ 2) / 5

/-- Pure-kernel `rfl` verification over `6 ≤ k ≤ 7` (`n < k`) and `6 ≤ k ≤ 25` (`k ≤ n ≤ cap(k)`),
evaluating `stripSmallPrimes` only once per `(k, x)` (`< 3,000` calls total). -/
theorem small_length_short_start_verified :
    (List.range' 6 2).all (fun k =>
      runSmoothWindowScan k 2 (k - 2) (fun s => decide (4 ≤ s.length))) = true :=
  rfl

theorem small_length_main_scan_verified :
    (List.range' 6 20).all (fun k =>
      runSmoothWindowScan k k (smallLengthStartCap k + 1 - k) checkSmoothSliceValid) = true :=
  rfl

/-! ## Part 4: Master Sharp `k ≥ 6` Triple-Smooth Theorem and All-Length Composite Resolutions -/

/-- **Sharp Triple-Smooth Theorem (`k ≥ 6`)**:
For every `n ≥ 2` and `k ≥ 6`, if `(smoothKernel n k).card ≤ 3`, then `HasDistinctPrimeDivisors n k` holds. -/
theorem hasDistinctPrimeDivisors_of_smoothKernel_card_le_three {n k : ℕ}
    (hn : 2 ≤ n) (hk : 6 ≤ k) (hcard : (smoothKernel n k).card ≤ 3) :
    HasDistinctPrimeDivisors n k := by
  have hkn : k ≤ n := by
    by_contra hlt
    by_cases hk8 : 8 ≤ k
    · have hhalf : k / 2 ≤ (smoothKernel n k).card :=
        half_le_card_smoothKernel_of_le_sub_one (by omega) hn (by omega)
      omega
    · have hk_mem : k ∈ List.range' 6 2 := List.mem_range'.mpr ⟨k - 6, by omega, by omega⟩
      have htree1 : runSmoothWindowScan k 2 (k - 2) (fun s => decide (4 ≤ s.length)) = true :=
        (List.all_eq_true.mp small_length_short_start_verified) k hk_mem
      have htree2 := runSmoothWindowScan_sound htree1 hn (by omega)
      have hlen4 : 4 ≤ (fastSmoothList n k).length := of_decide_eq_true htree2
      have hcard_eq : (smoothKernel n k).card = (fastSmoothList n k).length := by
        rw [← fastSmoothList_toFinset_eq_smoothKernel (by omega) (by omega) (by omega),
            List.toFinset_card_of_nodup (fastSmoothList_nodup n k)]
      omega
  rw [hasDistinctPrimeDivisors_iff_smoothKernel_hall hn]
  intro T hT
  have hTc : T.card ≤ 3 := le_trans (Finset.card_le_card hT) hcard
  have hTB : T ⊆ Finset.Ico n (n + k) := fun x hx => (mem_smoothKernel.mp (hT hx)).1
  interval_cases h : T.card
  · omega
  · rcases Finset.card_eq_one.mp h with ⟨x, rfl⟩
    have hx_ico := hTB (Finset.mem_singleton_self x)
    have hx2 : 2 ≤ x := by have := Finset.mem_Ico.mp hx_ico; omega
    simpa using one_le_card_primeFactors hx2
  · exact two_le_card_biUnion_primeFactors_of_card_eq_two hn hkn hTB h
  · have hTeq : T = smoothKernel n k :=
      Finset.eq_of_subset_of_card_le hT (by omega)
    by_contra hlt3
    have hprimes2 : (T.biUnion Nat.primeFactors).card ≤ 2 := by omega
    by_cases hk44 : 44 ≤ k
    · have hbound := five_mul_start_le_three_mul_sq_of_three_subset_two_primes
        (by omega) hkn hTB h hprimes2
      have h4 := four_le_card_smoothKernel_of_large_length hk44 hn hbound
      omega
    · by_cases hk26 : 26 ≤ k
      · have hbound := five_mul_start_le_three_mul_sq_of_three_subset_two_primes
          (by omega) hkn hTB h hprimes2
        have h4 := four_le_card_smoothKernel_of_medium_length hk26 (by omega) hn hbound
        omega
      · have hn_cap : n ≤ smallLengthStartCap k := by
          unfold smallLengthStartCap
          split_ifs with hk12
          · exact start_le_sq_of_three_subset_two_primes hn hTB h hprimes2
          · have hb := five_mul_start_le_three_mul_sq_of_three_subset_two_primes
              (by omega) hkn hTB h hprimes2
            exact (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
        have htop : n + k ≤ 512 := by
          unfold smallLengthStartCap at hn_cap
          split_ifs at hn_cap with hk12
          · have : (k - 1) ^ 2 ≤ 100 := by interval_cases k <;> decide
            omega
          · have : (3 * (k - 1) ^ 2) / 5 ≤ 345 := by interval_cases k <;> decide
            omega
        have hk_mem : k ∈ List.range' 6 20 := List.mem_range'.mpr ⟨k - 6, by omega, by omega⟩
        have htree1 :
            runSmoothWindowScan k k (smallLengthStartCap k + 1 - k) checkSmoothSliceValid = true :=
          (List.all_eq_true.mp small_length_main_scan_verified) k hk_mem
        have htree2 := runSmoothWindowScan_sound htree1 hkn (by omega)
        have hlen_eq : (fastSmoothList n k).length = 3 := by
          have hc : (smoothKernel n k).card = (fastSmoothList n k).length := by
            rw [← fastSmoothList_toFinset_eq_smoothKernel (by omega) htop (by omega),
                List.toFinset_card_of_nodup (fastSmoothList_nodup n k)]
          rw [← hTeq, h] at hc
          exact hc.symm
        unfold checkSmoothSliceValid at htree2
        simp only [hlen_eq, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at htree2
        set activeList :=
          primesListBelowTwentyFive.filter (fun p => (fastSmoothList n k).any (fun x => x % p == 0))
        have hact_nodup : activeList.Nodup :=
          (by decide : primesListBelowTwentyFive.Nodup).filter _
        have hact_sub : activeList.toFinset ⊆ T.biUnion Nat.primeFactors := by
          intro p hp_fin
          rw [List.mem_toFinset] at hp_fin
          unfold activeList at hp_fin
          rw [List.mem_filter] at hp_fin
          rcases hp_fin with ⟨hp_pr, hany⟩
          rw [List.any_eq_true] at hany
          rcases hany with ⟨x, hx_list, hmod⟩
          rw [beq_iff_eq] at hmod
          have hpp : p.Prime := by
            have : ∀ q ∈ primesListBelowTwentyFive, q.Prime := by decide
            exact this p hp_pr
          have hx_ker : x ∈ smoothKernel n k := by
            rw [← fastSmoothList_toFinset_eq_smoothKernel (by omega) htop (by omega)]
            exact List.mem_toFinset.mpr hx_list
          rw [hTeq]
          have hx_ico := (mem_smoothKernel.mp hx_ker).1
          have hx_ne0 : x ≠ 0 := by have := Finset.mem_Ico.mp hx_ico; omega
          exact Finset.mem_biUnion.mpr
            ⟨x, hx_ker, Nat.mem_primeFactors.mpr ⟨hpp, Nat.dvd_of_mod_eq_zero hmod, hx_ne0⟩⟩
        have hcard3 : 3 ≤ (T.biUnion Nat.primeFactors).card := by
          calc
            3 ≤ activeList.length := htree2
            _ = activeList.toFinset.card := (List.toFinset_card_of_nodup hact_nodup).symm
            _ ≤ (T.biUnion Nat.primeFactors).card := Finset.card_le_card hact_sub
        omega

/-- **Sharpness of `k ≥ 6` (`n = 8, k = 5`)**:
`(smoothKernel 8 5).card = 3` (`{8, 9, 12}`), yet `¬ HasDistinctPrimeDivisors 8 5`. -/
theorem smoothKernel_eight_five_card_and_failure :
    (smoothKernel 8 5).card = 3 ∧ ¬ HasDistinctPrimeDivisors 8 5 := by
  have hker : smoothKernel 8 5 = {8, 9, 12} := by
    rw [← fastSmoothList_toFinset_eq_smoothKernel (by decide) (by decide) (by decide)]
    decide
  refine ⟨by rw [hker]; decide, ?_⟩
  rw [hasDistinctPrimeDivisors_iff_smoothKernel_hall (by decide)]
  intro h
  have hsub := h (smoothKernel 8 5) (Finset.Subset.refl _)
  have hbi : ((smoothKernel 8 5).biUnion Nat.primeFactors) ⊆ {2, 3} := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨x, hx, hpx⟩
    have hlt5 : p < 5 := (mem_smoothKernel.mp hx).2 p hpx
    have hp_prime := Nat.prime_of_mem_primeFactors hpx
    have hp2 := hp_prime.two_le
    have hp_ne4 : p ≠ 4 := fun h4 => by subst h4; exact absurd hp_prime (by decide)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hc1 : ((smoothKernel 8 5).biUnion Nat.primeFactors).card ≤ ({2, 3} : Finset ℕ).card :=
    Finset.card_le_card hbi
  have hc2 : (smoothKernel 8 5).card = 3 := by rw [hker]; decide
  have hc3 : ({2, 3} : Finset ℕ).card = 2 := by decide
  omega

/-- No composite block of length `4` or `5` begins at `n ≤ 16` (the first is `[24, 25, 26, 27, 28]`). -/
theorem not_isCompositeBlock_length_four_or_five_le_sixteen :
    ∀ k ∈ ({4, 5} : Finset ℕ), ∀ n ∈ Finset.Icc 0 16, ¬ IsCompositeBlock n k := by
  decide

/-- **Unconditional Grimm's Conjecture for Lengths `k ≤ 5`**. -/
theorem grimm_of_length_le_five {n k : ℕ} (hk : k ≤ 5) (hcomp : IsCompositeBlock n k) :
    HasDistinctPrimeDivisors n k := by
  by_cases hk3 : k ≤ 3
  · exact grimm_of_length_le_three hk3 hcomp
  · have hk_mem : k ∈ ({4, 5} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have hkn_ge := add_two_le_start_of_isCompositeBlock (by omega) hcomp
    have hn17 : 17 ≤ n := by
      by_contra hlt
      exact not_isCompositeBlock_length_four_or_five_le_sixteen k hk_mem
        n (Finset.mem_Icc.mpr ⟨Nat.zero_le n, by omega⟩) hcomp
    rw [hasDistinctPrimeDivisors_iff_smoothKernel_hall (by omega)]
    intro T hT
    have hTB : T ⊆ Finset.Ico n (n + k) := fun x hx => (mem_smoothKernel.mp (hT hx)).1
    have hsub_23 : T.biUnion Nat.primeFactors ⊆ {2, 3} := by
      intro p hp
      rcases Finset.mem_biUnion.mp hp with ⟨x, hxT, hpx⟩
      have hltk : p < k := (mem_smoothKernel.mp (hT hxT)).2 p hpx
      have hp_prime := Nat.prime_of_mem_primeFactors hpx
      have hp2 := hp_prime.two_le
      have hp_ne4 : p ≠ 4 := fun h4 => by subst h4; exact absurd hp_prime (by decide)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    by_cases hTc2 : T.card ≤ 2
    · interval_cases h : T.card
      · omega
      · rcases Finset.card_eq_one.mp h with ⟨x, rfl⟩
        have hx_ico := hTB (Finset.mem_singleton_self x)
        have hx2 : 2 ≤ x := by have := Finset.mem_Ico.mp hx_ico; omega
        simpa using one_le_card_primeFactors hx2
      · exact two_le_card_biUnion_primeFactors_of_card_eq_two (by omega) (by omega) hTB h
    · exfalso
      obtain ⟨S, hST, hScard⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ T.card)
      have hS_primes : (S.biUnion Nat.primeFactors).card ≤ 2 := by
        have hS23 : S.biUnion Nat.primeFactors ⊆ {2, 3} := by
          intro p hp
          rcases Finset.mem_biUnion.mp hp with ⟨x, hxS, hpx⟩
          exact hsub_23 (Finset.mem_biUnion.mpr ⟨x, hST hxS, hpx⟩)
        exact le_trans (Finset.card_le_card hS23) (by decide)
      have hn_le := start_le_sq_of_three_subset_two_primes (by omega)
        (Finset.Subset.trans hST hTB) hScard hS_primes
      have hsq16 : (k - 1) ^ 2 ≤ 16 := by interval_cases k <;> decide
      omega

/-- **Unconditional All-Length Composite Triple-Smooth Theorem**:
Every block `[n, n + k - 1]` of consecutive composite integers (of *any* length `k`) having at most
three `(k - 1)`-smooth members satisfies Grimm's Conjecture unconditionally. -/
theorem grimm_of_smoothKernel_card_le_three {n k : ℕ} (hcomp : IsCompositeBlock n k)
    (hcard : (smoothKernel n k).card ≤ 3) : HasDistinctPrimeDivisors n k := by
  by_cases hk5 : k ≤ 5
  · exact grimm_of_length_le_five hk5 hcomp
  · have hn_ge := add_two_le_start_of_isCompositeBlock (by omega) hcomp
    exact hasDistinctPrimeDivisors_of_smoothKernel_card_le_three (by omega) (by omega) hcard

end TruthMines.GrimmConjecture
