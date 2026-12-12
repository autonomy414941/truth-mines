import TruthMines.TotientDivisorJumpShifts.InvariantsAndPrimePowerRigidity

/-!
# Unconditional Primality Characterization of Simultaneous Jumps for `4 ∤ h`

Blume and Mayle (`arXiv:2612.11267v1`, Theorem 1, December 2026) proved that if `8 ∤ h` and
both `n` and `n + h` are **squarefree** composite positive integers satisfying

`φ(n + h) = φ(n) + h` and `σ(n + h) = σ(n) + h`,

then `h = a^2 - b^2` with `a - b` and `a + b` even, forcing `4 ∣ h` and `h ≥ 12`.

In this module we remove the squarefree hypothesis completely for every shift `h` not divisible
by `4`: for **all** integers `n ≥ 2` and `h ≥ 1` with `¬ 4 ∣ h`,

`SimultaneousJump n h ↔ Nat.Prime n ∧ Nat.Prime (n + h)`.

In particular, no composite integer (squarefree or non-squarefree) satisfies the simultaneous
jump equations for any odd shift `h` or any shift `h ≡ 2 (mod 4)` (such as the twin-prime shift
`h = 2` or the sexy-prime shift `h = 6`).
-/

set_option autoImplicit false

namespace TruthMines.TotientDivisorJumpShifts

/-! ## Binary factorization and `¬ 4 ∣ φ(m)` classification -/

theorem exists_two_pow_mul_odd : ∀ {m : ℕ}, 1 ≤ m → ∃ c B, Odd B ∧ 1 ≤ B ∧ m = 2 ^ c * B := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    rcases Nat.even_or_odd m with he | ho
    · rcases he with ⟨k, rfl⟩
      have hk1 : 1 ≤ k := by omega
      have hklt : k < k + k := by omega
      obtain ⟨c, B, hBo, hB1, hkeq⟩ := ih k hklt hk1
      refine ⟨c + 1, B, hBo, hB1, ?_⟩
      rw [show k + k = 2 * k by ring, hkeq, pow_succ']
      ring
    · exact ⟨0, m, ho, hm, by simp⟩

theorem coprime_two_pow_of_odd {B : ℕ} (c : ℕ) (hB : Odd B) : Nat.Coprime (2 ^ c) B :=
  (Nat.prime_two.coprime_iff_not_dvd.mpr (fun hd =>
    (Nat.not_even_iff_odd.mpr hB) (even_iff_two_dvd.mpr hd))).pow_left c

theorem odd_prime_mod_four {p : ℕ} (_hp : Nat.Prime p) (ho : Odd p) :
    p % 4 = 1 ∨ p % 4 = 3 := by
  rcases ho with ⟨k, hk⟩
  omega

theorem odd_not_four_dvd_totient : ∀ {B : ℕ}, 1 ≤ B → Odd B → ¬ 4 ∣ Nat.totient B →
    B = 1 ∨ ∃ p k, Nat.Prime p ∧ p % 4 = 3 ∧ 1 ≤ k ∧ B = p ^ k := by
  intro B hB1 hBo hnot4
  induction B using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => exact Or.inl rfl
  | prime_pow p k hp hk =>
    have hpo : Odd p := by
      rcases Nat.even_or_odd p with he | ho
      · exfalso
        have h2 : p = 2 := (hp.even_iff).mp he
        subst h2
        exact (Nat.not_even_iff_odd.mpr hBo) (Even.pow_of_ne_zero even_two (by omega))
      · exact ho
    rcases odd_prime_mod_four hp hpo with hp1 | hp3
    · exfalso
      apply hnot4
      rw [Nat.totient_prime_pow hp hk]
      refine dvd_mul_of_dvd_right ?_ (p ^ (k - 1))
      exact ⟨(p - 1) / 4, by omega⟩
    · exact Or.inr ⟨p, k, hp, hp3, hk, rfl⟩
  | coprime a b ha hb hcop _ _ =>
    exfalso
    apply hnot4
    rw [Nat.totient_mul hcop]
    have ha3 : 3 ≤ a := by
      have hao : Odd a := (Nat.odd_mul.mp hBo).1
      rcases hao with ⟨u, hu⟩; omega
    have hb3 : 3 ≤ b := by
      have hbo : Odd b := (Nat.odd_mul.mp hBo).2
      rcases hbo with ⟨v, hv⟩; omega
    rcases Nat.totient_even (show 2 < a by omega) with ⟨ua, hua⟩
    rcases Nat.totient_even (show 2 < b by omega) with ⟨ub, hub⟩
    refine ⟨ua * ub, ?_⟩
    rw [hua, hub]
    ring

theorem composite_not_four_dvd_totient_shapes {m : ℕ} (hm : IsCompositeNat m)
    (hnot4 : ¬ 4 ∣ Nat.totient m) :
    m = 4 ∨
      (∃ p k, Nat.Prime p ∧ p % 4 = 3 ∧ 2 ≤ k ∧ m = p ^ k) ∨
      (∃ p k, Nat.Prime p ∧ p % 4 = 3 ∧ 1 ≤ k ∧ m = 2 * p ^ k) := by
  have hm4 : 4 ≤ m := four_le_of_isCompositeNat hm
  obtain ⟨c, B, hBo, hB1, hmeq⟩ := exists_two_pow_mul_odd (show 1 ≤ m by omega)
  have hcop : Nat.Coprime (2 ^ c) B := coprime_two_pow_of_odd c hBo
  rcases c with _ | _ | _ | c'
  · -- c = 0: m = B odd composite ≥ 4
    simp only [pow_zero, one_mul] at hmeq
    subst hmeq
    rcases odd_not_four_dvd_totient hB1 hBo hnot4 with rfl | ⟨p, k, hp, hp3, hk1, rfl⟩
    · omega
    · rcases eq_or_lt_of_le hk1 with rfl | hk2
      · exfalso; rw [pow_one] at hm; exact hm.2 hp
      · exact Or.inr (Or.inl ⟨p, k, hp, hp3, hk2, rfl⟩)
  · -- c = 1: m = 2 * B
    simp only [zero_add, pow_one] at hmeq hcop
    have hphi : Nat.totient m = Nat.totient B := by
      rw [hmeq, Nat.totient_mul hcop, Nat.totient_prime Nat.prime_two]
      ring
    rw [hphi] at hnot4
    rcases odd_not_four_dvd_totient hB1 hBo hnot4 with rfl | ⟨p, k, hp, hp3, hk1, rfl⟩
    · omega
    · exact Or.inr (Or.inr ⟨p, k, hp, hp3, hk1, hmeq⟩)
  · -- c = 2: m = 4 * B
    rcases eq_or_lt_of_le hB1 with rfl | hB2
    · left; omega
    · exfalso
      apply hnot4
      have hB3 : 2 < B := by rcases hBo with ⟨u, hu⟩; omega
      rw [hmeq, Nat.totient_mul hcop,
          Nat.totient_prime_pow Nat.prime_two (show 0 < 2 by decide)]
      rcases Nat.totient_even hB3 with ⟨u, hu⟩
      rw [hu]
      exact ⟨u, by ring⟩
  · -- c = c' + 3 ≥ 3: 4 ∣ 2^(c'+2) = φ(2^(c'+3)) ∣ φ(m)
    exfalso
    apply hnot4
    rw [hmeq, Nat.totient_mul hcop,
        Nat.totient_prime_pow Nat.prime_two (show 0 < c' + 3 by omega)]
    refine dvd_mul_of_dvd_left ?_ (Nat.totient B)
    have hsub : c' + 3 - 1 = c' + 2 := rfl
    rw [hsub]
    exact ⟨2 ^ c', by ring⟩

/-! ## Divisor-sum mod 4 structure lemmas -/

theorem four_dvd_geom_sum_odd_exp_of_mod_four_three {p j : ℕ} (hp3 : p % 4 = 3) :
    4 ∣ ∑ i ∈ Finset.range (2 * j + 1 + 1), p ^ i := by
  have hfact : ∑ i ∈ Finset.range (2 * j + 1 + 1), p ^ i =
      (1 + p) * ∑ t ∈ Finset.range (j + 1), p ^ (2 * t) := by
    induction j with
    | zero =>
      simp [Finset.sum_range_succ]
    | succ j ih =>
      have hsplit : 2 * (j + 1) + 1 + 1 = (2 * j + 1 + 1) + 1 + 1 := by omega
      rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      rw [Finset.sum_range_succ (n := j + 1)]
      have hp1 : p ^ (2 * j + 1 + 1) = p ^ (2 * (j + 1)) := by ring_nf
      have hp2 : p ^ (2 * j + 1 + 1 + 1) = p * p ^ (2 * (j + 1)) := by
        rw [pow_succ']; ring_nf
      rw [hp1, hp2]
      ring
  rw [hfact]
  refine dvd_mul_of_dvd_left ?_ _
  exact ⟨(1 + p) / 4, by omega⟩

theorem four_dvd_divisorSum_odd_pow_of_mod_four_three {p j : ℕ} (hp : Nat.Prime p)
    (hp3 : p % 4 = 3) :
    4 ∣ divisorSum (p ^ (2 * j + 1)) := by
  rw [divisorSum_prime_pow hp]
  exact four_dvd_geom_sum_odd_exp_of_mod_four_three hp3

theorem odd_divisorSum_eq_prime_even_pow {p : ℕ} (hp : Nat.Prime p) :
    ∀ {b : ℕ}, 1 ≤ b → Odd b → (∀ r, Nat.Prime r → r ^ 2 ∣ b → r = p) →
      Odd (divisorSum b) → ∃ c, b = p ^ (2 * c) := by
  intro b hb1 hbo hsq hsig
  induction b using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => exact ⟨0, by simp⟩
  | prime_pow s e hs he =>
    have hso : Odd s := by
      rcases Nat.even_or_odd s with hev | hod
      · exfalso
        have h2 : s = 2 := (hs.even_iff).mp hev
        subst h2
        exact (Nat.not_even_iff_odd.mpr hbo) (Even.pow_of_ne_zero even_two (by omega))
      · exact hod
    rw [divisorSum_prime_pow hs, odd_geom_sum_of_odd hso] at hsig
    rcases hsig with ⟨c, hc⟩
    have hc1 : 1 ≤ c := by omega
    have hs2 : s ^ 2 ∣ s ^ e := by
      rw [hc]
      exact pow_dvd_pow s (by omega)
    have hsp : s = p := hsq s hs hs2
    subst hsp
    exact ⟨c, by rw [hc]; ring_nf⟩
  | coprime u v hu hv hcop ihu ihv =>
    rw [divisorSum_mul_of_coprime hcop] at hsig
    rcases Nat.odd_mul.mp hsig with ⟨hsu, hsv⟩
    obtain ⟨cu, hcu⟩ := ihu (by omega) (Nat.odd_mul.mp hbo).1
      (fun r hr hrd => hsq r hr (dvd_trans hrd (dvd_mul_right u v))) hsu
    obtain ⟨cv, hcv⟩ := ihv (by omega) (Nat.odd_mul.mp hbo).2
      (fun r hr hrd => hsq r hr (dvd_trans hrd (dvd_mul_left v u))) hsv
    exfalso
    have hcu1 : 1 ≤ 2 * cu := by
      by_contra h0
      have : cu = 0 := by omega
      subst this; simp at hcu; omega
    have hcv1 : 1 ≤ 2 * cv := by
      by_contra h0
      have : cv = 0 := by omega
      subst this; simp at hcv; omega
    have hpu : p ∣ u := by rw [hcu]; exact dvd_pow_self p (by omega)
    have hpv : p ∣ v := by rw [hcv]; exact dvd_pow_self p (by omega)
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpu hpv)

theorem odd_divisorSum_two_not_four_eq_prime_mul_even_pow {p : ℕ} (hp : Nat.Prime p)
    (hp3 : p % 4 = 3) :
    ∀ {N : ℕ}, 1 ≤ N → Odd N → (∀ r, Nat.Prime r → r ^ 2 ∣ N → r = p) →
      2 ∣ divisorSum N → ¬ 4 ∣ divisorSum N →
      ∃ q c, Nat.Prime q ∧ q % 4 = 1 ∧ N = q * p ^ (2 * c) := by
  intro N hN1 hNo hsq h2 hnot4
  induction N using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp at h2
  | prime_pow q e hq he =>
    have hqo : Odd q := by
      rcases Nat.even_or_odd q with hev | hod
      · exfalso
        have h2q : q = 2 := (hq.even_iff).mp hev
        subst h2q
        exact (Nat.not_even_iff_odd.mpr hNo) (Even.pow_of_ne_zero even_two (by omega))
      · exact hod
    rcases Nat.even_or_odd e with hee | heo
    · exfalso
      have ho : Odd (divisorSum (q ^ e)) := by
        rw [divisorSum_prime_pow hq, odd_geom_sum_of_odd hqo]
        exact hee
      exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr h2)
    · rcases odd_prime_mod_four hq hqo with hq1 | hq3
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt he) with rfl | he2
        · exact ⟨q, 0, hq, hq1, by simp⟩
        · exfalso
          have hqp : q = p := hsq q hq (pow_dvd_pow q he2)
          omega
      · exfalso
        rcases heo with ⟨j, rfl⟩
        exact hnot4 (four_dvd_divisorSum_odd_pow_of_mod_four_three hq hq3)
  | coprime a b ha hb hcop iha ihb =>
    rw [divisorSum_mul_of_coprime hcop] at h2 hnot4
    have hao : Odd a := (Nat.odd_mul.mp hNo).1
    have hbo : Odd b := (Nat.odd_mul.mp hNo).2
    have hsq_a : ∀ r, Nat.Prime r → r ^ 2 ∣ a → r = p :=
      fun r hr hrd => hsq r hr (dvd_trans hrd (dvd_mul_right a b))
    have hsq_b : ∀ r, Nat.Prime r → r ^ 2 ∣ b → r = p :=
      fun r hr hrd => hsq r hr (dvd_trans hrd (dvd_mul_left b a))
    rcases Nat.even_or_odd (divisorSum a) with hea | hoa
    · have h2a : 2 ∣ divisorSum a := even_iff_two_dvd.mp hea
      rcases Nat.even_or_odd (divisorSum b) with heb | hob
      · exfalso
        rcases hea with ⟨ua, hua⟩
        rcases heb with ⟨ub, hub⟩
        apply hnot4
        refine ⟨ua * ub, ?_⟩
        rw [hua, hub]; ring
      · have hnot4a : ¬ 4 ∣ divisorSum a := fun h4a => hnot4 (dvd_mul_of_dvd_left h4a _)
        obtain ⟨q, c1, hq, hq1, ha_eq⟩ := iha (by omega) hao hsq_a h2a hnot4a
        obtain ⟨c2, hb_eq⟩ := odd_divisorSum_eq_prime_even_pow hp (by omega) hbo hsq_b hob
        refine ⟨q, c1 + c2, hq, hq1, ?_⟩
        rw [ha_eq, hb_eq]
        have : p ^ (2 * (c1 + c2)) = p ^ (2 * c1) * p ^ (2 * c2) := by
          rw [← pow_add]; ring_nf
        rw [this]
        ring
    · rcases Nat.even_or_odd (divisorSum b) with heb | hob
      · have h2b : 2 ∣ divisorSum b := even_iff_two_dvd.mp heb
        have hnot4b : ¬ 4 ∣ divisorSum b := fun h4b => hnot4 (dvd_mul_of_dvd_right h4b _)
        obtain ⟨q, c2, hq, hq1, hb_eq⟩ := ihb (by omega) hbo hsq_b h2b hnot4b
        obtain ⟨c1, ha_eq⟩ := odd_divisorSum_eq_prime_even_pow hp (by omega) hao hsq_a hoa
        refine ⟨q, c1 + c2, hq, hq1, ?_⟩
        rw [ha_eq, hb_eq]
        have : p ^ (2 * (c1 + c2)) = p ^ (2 * c1) * p ^ (2 * c2) := by
          rw [← pow_add]; ring_nf
        rw [this]
        ring
      · exfalso
        have hod : Odd (divisorSum a * divisorSum b) := Nat.odd_mul.mpr ⟨hoa, hob⟩
        exact (Nat.not_even_iff_odd.mpr hod) (even_iff_two_dvd.mpr h2)

/-! ## Exclusion of each `¬ 4 ∣ φ(M)` composite branch -/

private theorem not_four_dvd_diff_odd_squares {a b h : ℕ} (ha : Odd a) (hb : Odd b)
    (hd : a * a = b * b + h ∨ b * b = a * a + h) :
    4 ∣ h := by
  rcases ha with ⟨u, rfl⟩
  rcases hb with ⟨v, rfl⟩
  rcases hd with h1 | h2
  · refine ⟨(u * u + u) - (v * v + v), ?_⟩
    have : (2 * v + 1) * (2 * v + 1) ≤ (2 * u + 1) * (2 * u + 1) := by omega
    have hle : v * v + v ≤ u * u + u := by nlinarith
    zify [hle] at h1 ⊢
    linarith
  · refine ⟨(v * v + v) - (u * u + u), ?_⟩
    have : (2 * u + 1) * (2 * u + 1) ≤ (2 * v + 1) * (2 * v + 1) := by omega
    have hle : u * u + u ≤ v * v + v := by nlinarith
    zify [hle] at h2 ⊢
    linarith

private theorem exclude_odd_prime_pow_partner {p k N h : ℕ}
    (hp : Nat.Prime p) (hp3 : p % 4 = 3) (hk : 2 ≤ k)
    (hN_comp : IsCompositeNat N) (hN_odd : Odd N)
    (_hh1 : 1 ≤ h) (hh_even : Even h) (hnot4h : ¬ 4 ∣ h)
    (hdist : N = p ^ k + h ∨ p ^ k = N + h)
    (hcot : N - Nat.totient N = p ^ k - Nat.totient (p ^ k))
    (hali : divisorSum N - N = divisorSum (p ^ k) - p ^ k)
    (hsig_diff : divisorSum N = divisorSum (p ^ k) + h ∨
                 divisorSum (p ^ k) = divisorSum N + h) :
    False := by
  have hpo : Odd p := ⟨p / 2, by omega⟩
  rcases Nat.even_or_odd k with hek | hok
  · -- k = 2 * j even: both p^k and N are odd squares, forcing 4 ∣ h
    rcases hek with ⟨j, rfl⟩
    have hM_odd_sig : Odd (divisorSum (p ^ (j + j))) := by
      rw [divisorSum_prime_pow hp, odd_geom_sum_of_odd hpo]
      exact ⟨j, by ring⟩
    have hN_odd_sig : Odd (divisorSum N) := by
      rcases hM_odd_sig with ⟨u, hu⟩
      rcases hh_even with ⟨v, hv⟩
      rcases hsig_diff with hs1 | hs2
      · exact ⟨u + v, by omega⟩
      · exact ⟨u - v, by omega⟩
    have hN4 : 4 ≤ N := four_le_of_isCompositeNat hN_comp
    obtain ⟨r, hr⟩ := (odd_divisorSum_of_odd_iff_isSquare (by omega) hN_odd).mp hN_odd_sig
    subst hr
    have hr_odd : Odd r := (Nat.odd_mul.mp hN_odd).1
    have hpj_odd : Odd (p ^ j) := hpo.pow
    have hpk_sq : p ^ (j + j) = p ^ j * p ^ j := by rw [← pow_add]
    rw [hpk_sq] at hdist
    exact hnot4h (not_four_dvd_diff_odd_squares hr_odd hpj_odd hdist)
  · -- k = 2 * j + 1 odd (j ≥ 1): 4 ∣ σ(p^k) forces N = q * p^(2c) with q % 4 = 1
    rcases hok with ⟨j, rfl⟩
    have hj1 : 1 ≤ j := by omega
    have h4sigM : 4 ∣ divisorSum (p ^ (2 * j + 1)) :=
      four_dvd_divisorSum_odd_pow_of_mod_four_three hp hp3
    have h2sigN : 2 ∣ divisorSum N := by
      rcases h4sigM with ⟨u, hu⟩
      rcases hh_even with ⟨v, hv⟩
      rcases hsig_diff with hs1 | hs2
      · exact ⟨2 * u + v, by omega⟩
      · exact ⟨2 * u - v, by omega⟩
    have hnot4sigN : ¬ 4 ∣ divisorSum N := by
      intro h4N
      apply hnot4h
      rcases h4sigM with ⟨u, hu⟩
      rcases h4N with ⟨v, hv⟩
      rcases hsig_diff with hs1 | hs2
      · exact ⟨v - u, by omega⟩
      · exact ⟨u - v, by omega⟩
    have hcotM : p ^ (2 * j + 1) - Nat.totient (p ^ (2 * j + 1)) = p ^ (2 * j) := by
      rw [Nat.totient_prime_pow hp (by omega)]
      have hsub : 2 * j + 1 - 1 = 2 * j := rfl
      rw [hsub]
      have hm : p ^ (2 * j) * (p - 1) + p ^ (2 * j) = p ^ (2 * j + 1) := by
        obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
        simp only [Nat.add_sub_cancel]; ring
      omega
    have hsq_p : ∀ r, Nat.Prime r → r ^ 2 ∣ N → r = p := by
      intro r hr hrd
      have hdvd : r ∣ p ^ (2 * j) := by
        rw [← hcotM, ← hcot]
        exact dvd_cototient_of_prime_sq_dvd hr hrd
      exact (Nat.Prime.dvd_iff_eq hp hr.ne_one).mp (hr.dvd_of_dvd_pow hdvd) |>.symm
    have hN4 : 4 ≤ N := four_le_of_isCompositeNat hN_comp
    obtain ⟨q, c, hq, hq1, hNeq⟩ :=
      odd_divisorSum_two_not_four_eq_prime_mul_even_pow hp hp3 (by omega) hN_odd hsq_p h2sigN hnot4sigN
    rcases eq_or_lt_of_le (Nat.zero_le c) with rfl | hc1
    · simp only [mul_zero, pow_zero, mul_one] at hNeq
      subst hNeq
      exact hN_comp.2 hq
    · have hqp : q ≠ p := by omega
      have hcop_qp : Nat.Coprime q (p ^ (2 * c)) :=
        ((hq.coprime_iff_not_dvd).mpr (fun hd => hqp ((Nat.Prime.dvd_iff_eq hp hq.ne_one).mp hd).symm)).pow_right _
      have hcotN : N - Nat.totient N = p ^ (2 * c - 1) * (p + q - 1) := by
        rw [hNeq, Nat.totient_mul hcop_qp, Nat.totient_prime hq,
            Nat.totient_prime_pow hp (by omega)]
        obtain ⟨c', hc'⟩ : ∃ c', 2 * c = c' + 1 := ⟨2 * c - 1, by omega⟩
        rw [hc']
        simp only [Nat.add_sub_cancel]
        obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
        obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by have := hq.two_le; omega⟩
        simp only [Nat.add_sub_cancel]
        have hpow_succ : (p' + 1) ^ (c' + 1) = (p' + 1) ^ c' * (p' + 1) := pow_succ _ _
        have hpq_sub : p' + 1 + (q' + 1) - 1 = p' + q' + 1 := by omega
        rw [hpow_succ, hpq_sub]
        have hle : q' * ((p' + 1) ^ c' * p') ≤ (q' + 1) * ((p' + 1) ^ c' * (p' + 1)) :=
          Nat.mul_le_mul (Nat.le_succ q') (Nat.mul_le_mul_left ((p' + 1) ^ c') (Nat.le_succ p'))
        zify [hle]
        ring
      rw [hcotN, hcotM] at hcot
      -- Divide both sides of p^(2c - 1) * (p + q - 1) = p^(2j) by p^(2c - 1)
      have h2c_le : 2 * c - 1 ≤ 2 * j := by
        by_contra hgt
        have hpow_gt : p ^ (2 * j) < p ^ (2 * c - 1) :=
          Nat.pow_lt_pow_right hp.one_lt (by omega)
        have hpos : 1 ≤ p + q - 1 := by have := hp.two_le; have := hq.two_le; omega
        have : p ^ (2 * c - 1) ≤ p ^ (2 * c - 1) * (p + q - 1) := Nat.le_mul_of_pos_right _ hpos
        omega
      set d := 2 * j - (2 * c - 1)
      have hd_split : 2 * j = (2 * c - 1) + d := by omega
      have hpow_split : p ^ (2 * j) = p ^ (2 * c - 1) * p ^ d := by rw [hd_split, pow_add]
      rw [hpow_split] at hcot
      have hp_pos : 0 < p ^ (2 * c - 1) := Nat.pos_of_ne_zero (pow_ne_zero _ hp.ne_zero)
      have hpq_eq : p + q - 1 = p ^ d := Nat.eq_of_mul_eq_mul_left hp_pos hcot
      -- Compare (p - 1) * (divisorSum N - N) and (p - 1) * (divisorSum (p^(2j+1)) - p^(2j+1))
      have hvM : (divisorSum (p ^ (2 * j + 1)) - p ^ (2 * j + 1)) * (p - 1) = p ^ (2 * j + 1) - 1 := by
        have hgm := divisorSum_prime_pow_mul_pred (k := 2 * j + 1) hp
        have hle : p ^ (2 * j + 1) ≤ divisorSum (p ^ (2 * j + 1)) := by
          rw [divisorSum_prime_pow hp, Finset.sum_range_succ]
          omega
        obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
        simp only [Nat.add_sub_cancel] at hgm ⊢
        rw [Nat.sub_mul]
        have hle_mul : (p' + 1) ^ (2 * j + 1) * p' ≤ divisorSum ((p' + 1) ^ (2 * j + 1)) * p' :=
          Nat.mul_le_mul_right p' hle
        have hps : (p' + 1) ^ (2 * j + 1 + 1) =
            (p' + 1) ^ (2 * j + 1) * p' + (p' + 1) ^ (2 * j + 1) := by
          rw [pow_succ]; ring
        rw [hps] at hgm
        have hpos_pow : 1 ≤ (p' + 1) ^ (2 * j + 1) := Nat.one_le_pow _ _ (by omega)
        omega
      have hvN : (divisorSum N - N) * (p - 1) + p ^ d + 2 = p ^ (2 * j + 1) + p ^ (2 * c) + p := by
        rw [hNeq, divisorSum_mul_of_coprime hcop_qp, divisorSum_prime hq]
        have hgm := divisorSum_prime_pow_mul_pred (k := 2 * c) hp
        have hleN : q * p ^ (2 * c) ≤ (q + 1) * divisorSum (p ^ (2 * c)) := by
          have h1 : p ^ (2 * c) ≤ divisorSum (p ^ (2 * c)) := by
            rw [divisorSum_prime_pow hp, Finset.sum_range_succ]; omega
          nlinarith
        have h2j1 : 2 * j + 1 = 2 * c + d := by omega
        have hp_2j1 : p ^ (2 * j + 1) = p ^ (2 * c) * p ^ d := by rw [h2j1, pow_add]
        rw [hp_2j1]
        obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
        simp only [Nat.add_sub_cancel] at hgm ⊢
        have hpq_clean : q + p' = (p' + 1) ^ d := by omega
        have hps : (p' + 1) ^ (2 * c + 1) = (p' + 1) ^ (2 * c) * (p' + 1) := pow_succ _ _
        rw [hps] at hgm
        zify [hleN] at hgm hpq_clean ⊢
        have hsp : (divisorSum ((p' + 1) ^ (2 * c)) : ℤ) * (p' : ℤ) =
            ((p' : ℤ) + 1) ^ (2 * c) * ((p' : ℤ) + 1) - 1 := by linarith
        have hqd : (q : ℤ) = ((p' : ℤ) + 1) ^ d - (p' : ℤ) := by linarith
        calc (((q : ℤ) + 1) * (divisorSum ((p' + 1) ^ (2 * c)) : ℤ) -
                (q : ℤ) * ((p' : ℤ) + 1) ^ (2 * c)) * (p' : ℤ) + ((p' : ℤ) + 1) ^ d + 2
            = ((q : ℤ) + 1) * ((divisorSum ((p' + 1) ^ (2 * c)) : ℤ) * (p' : ℤ)) -
                (q : ℤ) * ((p' : ℤ) + 1) ^ (2 * c) * (p' : ℤ) + ((p' : ℤ) + 1) ^ d + 2 := by ring
          _ = ((p' : ℤ) + 1) ^ (2 * c) * ((p' : ℤ) + 1) ^ d +
                ((p' : ℤ) + 1) ^ (2 * c) + ((p' : ℤ) + 1) := by
              rw [hsp, hqd]; ring
      rw [hali, hvM] at hvN
      have hpd_eq : p ^ d + 1 = p ^ (2 * c) + p := by
        have : 1 ≤ p ^ (2 * j + 1) := Nat.one_le_pow _ p hp.one_lt.le
        omega
      -- Notice d = 2*j - 2*c + 1 is odd, whereas 2*c is even, so d ≠ 2*c
      have hd_odd : d % 2 = 1 := by omega
      rcases lt_trichotomy d (2 * c) with hlt | heq | hgt
      · have hd_le : d + 1 ≤ 2 * c := by omega
        have hpow_le : p ^ (d + 1) ≤ p ^ (2 * c) := Nat.pow_le_pow_right hp.one_lt.le hd_le
        have hp2 := hp.two_le
        have : p ^ d * 2 ≤ p ^ d * p := Nat.mul_le_mul_left (p ^ d) hp2
        rw [pow_succ] at hpow_le
        have hpd1 : 1 ≤ p ^ d := Nat.one_le_pow d p hp.one_lt.le
        omega
      · omega
      · have hc_le : 2 * c + 1 ≤ d := by omega
        have hpow_le : p ^ (2 * c + 1) ≤ p ^ d := Nat.pow_le_pow_right hp.one_lt.le hc_le
        have hp2 := hp.two_le
        have : p ^ (2 * c) * 2 ≤ p ^ (2 * c) * p := Nat.mul_le_mul_left _ hp2
        rw [pow_succ] at hpow_le
        have hpc1 : p < p ^ (2 * c) := by
          calc p = p ^ 1 := (pow_one p).symm
            _ < p ^ (2 * c) := Nat.pow_lt_pow_right hp.one_lt (by omega)
        omega

/-! ## Exclusion of the even branch `M = 2 * p^k` -/

private theorem two_aliquot_gt_three_cototient_of_four_dvd {a B : ℕ}
    (ha : 2 ≤ a) (hB : 3 ≤ B) (hBo : Odd B) :
    3 * (2 ^ a * B - Nat.totient (2 ^ a * B)) < 2 * (divisorSum (2 ^ a * B) - 2 ^ a * B) := by
  have hcop : Nat.Coprime (2 ^ a) B := coprime_two_pow_of_odd a hBo
  have hphi : Nat.totient (2 ^ a * B) = 2 ^ (a - 1) * Nat.totient B := by
    rw [Nat.totient_mul hcop, Nat.totient_prime_pow Nat.prime_two (by omega)]
    ring
  have hsig : divisorSum (2 ^ a * B) = (2 ^ (a + 1) - 1) * divisorSum B := by
    rw [divisorSum_mul_of_coprime hcop]
    have h2 := divisorSum_prime_pow_mul_pred (k := a) Nat.prime_two
    have : divisorSum (2 ^ a) = 2 ^ (a + 1) - 1 := by omega
    rw [this]
  have hdef : 2 * B ≤ Nat.totient B + divisorSum B :=
    two_mul_le_totient_add_divisorSum (by omega)
  have hsB : B + 1 ≤ divisorSum B := add_one_le_divisorSum (by omega)
  have hpB : Nat.totient B ≤ B := Nat.totient_le B
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 2 := ⟨a - 2, by omega⟩
  have hsub : a' + 2 - 1 = a' + 1 := rfl
  rw [hsub] at hphi
  have hpow1 : 2 ^ (a' + 2) = 2 * 2 ^ (a' + 1) := by rw [pow_succ']
  have hpow2 : 2 ^ (a' + 2 + 1) = 4 * 2 ^ (a' + 1) := by
    calc 2 ^ (a' + 2 + 1) = 2 * 2 ^ (a' + 2) := pow_succ' 2 (a' + 2)
      _ = 4 * 2 ^ (a' + 1) := by rw [hpow1]; ring
  have h2pos : 2 ≤ 2 ^ (a' + 1) := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (a' + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hcot_le : Nat.totient (2 ^ (a' + 2) * B) ≤ 2 ^ (a' + 2) * B := Nat.totient_le _
  have hali_le : 2 ^ (a' + 2) * B ≤ divisorSum (2 ^ (a' + 2) * B) := by
    have := add_one_le_divisorSum (m := 2 ^ (a' + 2) * B) (by nlinarith)
    omega
  rw [hpow1] at hcot_le hali_le hphi hsig ⊢
  rw [hpow2] at hsig
  zify [hcot_le, hali_le, show 1 ≤ 4 * 2 ^ (a' + 1) by omega] at hB hphi hsig hdef hsB hpB h2pos ⊢
  nlinarith

private theorem two_aliquot_lt_three_cototient_two_mul_prime_pow {p k : ℕ}
    (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hk : 1 ≤ k) :
    2 * (divisorSum (2 * p ^ k) - 2 * p ^ k) < 3 * (2 * p ^ k - Nat.totient (2 * p ^ k)) := by
  have hpo : Odd p := by
    rcases Nat.even_or_odd p with he | ho
    · have := (hp.even_iff).mp he; omega
    · exact ho
  have hcop : Nat.Coprime 2 (p ^ k) := by
    simpa using coprime_two_pow_of_odd 1 hpo.pow
  have hphi : Nat.totient (2 * p ^ k) = p ^ (k - 1) * (p - 1) := by
    rw [Nat.totient_mul hcop, Nat.totient_prime Nat.prime_two, Nat.totient_prime_pow hp hk]
    ring
  have hsig : divisorSum (2 * p ^ k) = 3 * divisorSum (p ^ k) := by
    rw [divisorSum_mul_of_coprime hcop, divisorSum_prime Nat.prime_two]
  have hgm := divisorSum_prime_pow_mul_pred (k := k) hp
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hphi
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 5 := ⟨p - 5, by omega⟩
  have hsubp : q + 5 - 1 = q + 4 := by omega
  rw [hsubp] at hphi hgm
  have hpk1 : (q + 5) ^ (k' + 1) = (q + 5) ^ k' * (q + 5) := pow_succ _ _
  have hpk2 : (q + 5) ^ (k' + 1 + 1) = (q + 5) ^ k' * (q + 5) * (q + 5) := by
    rw [pow_succ, hpk1]
  have hcot_le : Nat.totient (2 * (q + 5) ^ (k' + 1)) ≤ 2 * (q + 5) ^ (k' + 1) := Nat.totient_le _
  have hali_le : 2 * (q + 5) ^ (k' + 1) ≤ divisorSum (2 * (q + 5) ^ (k' + 1)) := by
    have := add_one_le_divisorSum (m := 2 * (q + 5) ^ (k' + 1)) (by
      have : 1 ≤ (q + 5) ^ (k' + 1) := Nat.one_le_pow _ _ (by omega)
      omega)
    omega
  have hkpos : 1 ≤ (q + 5) ^ k' := Nat.one_le_pow k' (q + 5) (by omega)
  -- Multiply strict inequality by (q + 4) > 0
  suffices hmul :
      2 * (divisorSum (2 * (q + 5) ^ (k' + 1)) - 2 * (q + 5) ^ (k' + 1)) * (q + 4) <
        3 * (2 * (q + 5) ^ (k' + 1) - Nat.totient (2 * (q + 5) ^ (k' + 1))) * (q + 4) by
    exact Nat.lt_of_mul_lt_mul_right hmul
  rw [hpk1] at hcot_le hali_le hphi hsig hgm ⊢
  rw [hpk2] at hgm
  zify [hcot_le, hali_le] at hkpos hphi hsig hgm ⊢
  have hq0 : (0 : ℤ) ≤ (q : ℤ) := Nat.cast_nonneg q
  nlinarith

private theorem divisorSum_ge_add_third_of_three_dvd {B : ℕ} (hB : 3 ≤ B) (hd3 : 3 ∣ B) :
    3 * divisorSum B ≥ 4 * B := by
  rcases hd3 with ⟨t, rfl⟩
  rcases eq_or_lt_of_le (show 1 ≤ t by omega) with rfl | ht2
  · simp only [mul_one]
    rw [divisorSum_prime Nat.prime_three]
  · rw [divisorSum_apply]
    have hne0 : 3 * t ≠ 0 := by omega
    have ht_mem : t ∈ (3 * t).divisors := Nat.mem_divisors.mpr ⟨⟨3, mul_comm 3 t⟩, hne0⟩
    have hself_mem : 3 * t ∈ (3 * t).divisors := Nat.mem_divisors_self _ hne0
    have h1_mem : 1 ∈ (3 * t).divisors := Nat.one_mem_divisors.mpr hne0
    have hsub : ({t, 3 * t} : Finset ℕ) ⊆ (3 * t).divisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hsum : ∑ x ∈ ({t, 3 * t} : Finset ℕ), x ≤ ∑ d ∈ (3 * t).divisors, d :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair (by omega)] at hsum
    omega

private theorem squarefree_odd_even_divisorSum_and_four_if_composite :
    ∀ {B : ℕ}, 3 ≤ B → Odd B → (∀ r, Nat.Prime r → ¬ r ^ 2 ∣ B) →
      2 ∣ divisorSum B ∧ (¬ Nat.Prime B → 4 ∣ divisorSum B) := by
  intro B hB3 hBo hsf
  induction B using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => omega
  | prime_pow q e hq he =>
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt he) with rfl | he2
    · rw [pow_one, divisorSum_prime hq]
      have hqo : Odd q := by simpa using hBo
      refine ⟨?_, fun hnp => (hnp hq).elim⟩
      rcases hqo with ⟨u, rfl⟩
      exact ⟨u + 1, by ring⟩
    · exfalso
      exact hsf q hq (pow_dvd_pow q he2)
  | coprime u v hu hv hcop ihu ihv =>
    have huo : Odd u := (Nat.odd_mul.mp hBo).1
    have hvo : Odd v := (Nat.odd_mul.mp hBo).2
    have hu3 : 3 ≤ u := by rcases huo with ⟨x, hx⟩; omega
    have hv3 : 3 ≤ v := by rcases hvo with ⟨y, hy⟩; omega
    have h2u : 2 ∣ divisorSum u :=
      (ihu hu3 huo (fun r hr hrd => hsf r hr (dvd_trans hrd (dvd_mul_right u v)))).1
    have h2v : 2 ∣ divisorSum v :=
      (ihv hv3 hvo (fun r hr hrd => hsf r hr (dvd_trans hrd (dvd_mul_left v u)))).1
    rw [divisorSum_mul_of_coprime hcop]
    rcases h2u with ⟨au, hau⟩
    rcases h2v with ⟨av, hav⟩
    refine ⟨⟨2 * au * av, by rw [hau, hav]; ring⟩, fun _ => ⟨au * av, by rw [hau, hav]; ring⟩⟩

private theorem exclude_two_mul_prime_pow_partner {p k N h : ℕ}
    (hp : Nat.Prime p) (hp3 : p % 4 = 3) (hk : 1 ≤ k)
    (hN_comp : IsCompositeNat N) (h4phiN : 4 ∣ Nat.totient N)
    (_hh1 : 1 ≤ h) (hh_even : Even h) (hnot4h : ¬ 4 ∣ h)
    (hdist : N = 2 * p ^ k + h ∨ 2 * p ^ k = N + h)
    (hcot : N - Nat.totient N = 2 * p ^ k - Nat.totient (2 * p ^ k))
    (hali : divisorSum N - N = divisorSum (2 * p ^ k) - 2 * p ^ k)
    (hsig_diff : divisorSum N = divisorSum (2 * p ^ k) + h ∨
                 divisorSum (2 * p ^ k) = divisorSum N + h) :
    False := by
  have hpo : Odd p := ⟨p / 2, by omega⟩
  have hM_mod4 : (2 * p ^ k) % 4 = 2 := by
    rcases hpo.pow (n := k) with ⟨u, hu⟩
    rw [hu]; omega
  have hh_mod4 : h % 4 = 2 := by
    rcases hh_even with ⟨u, rfl⟩
    have : ¬ 2 ∣ u := fun ⟨v, hv⟩ => hnot4h ⟨v, by omega⟩
    omega
  have h4N : 4 ∣ N := by
    have : N % 4 = 0 := by omega
    exact Nat.dvd_of_mod_eq_zero this
  have hN4 : 4 ≤ N := four_le_of_isCompositeNat hN_comp
  obtain ⟨a, B, hBo, hB1, hNeq⟩ := exists_two_pow_mul_odd (show 1 ≤ N by omega)
  have ha2 : 2 ≤ a := by
    rcases a with _ | _ | a'
    · exfalso
      simp only [pow_zero, one_mul] at hNeq
      subst hNeq
      rcases h4N with ⟨u, hu⟩
      exact (Nat.not_even_iff_odd.mpr hBo) ⟨2 * u, by omega⟩
    · exfalso
      simp only [zero_add, pow_one] at hNeq
      rcases h4N with ⟨u, hu⟩
      rcases hBo with ⟨v, hv⟩
      omega
    · omega
  -- Exclude B = 1 (pure power of 2)
  have hB3 : 3 ≤ B := by
    rcases eq_or_lt_of_le hB1 with rfl | hB2
    · exfalso
      simp only [mul_one] at hNeq
      have ha3 : 3 ≤ a := by
        by_contra hlt
        have ha_eq : a = 2 := by omega
        subst ha_eq
        rw [hNeq] at h4phiN
        exact absurd h4phiN (by decide)
      have hcotN : N - Nat.totient N = 2 ^ (a - 1) := by
        rw [hNeq, Nat.totient_prime_pow Nat.prime_two (by omega)]
        obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
        simp only [Nat.add_sub_cancel, pow_succ]
        omega
      have hcop2p : Nat.Coprime 2 (p ^ k) := by
        simpa using coprime_two_pow_of_odd 1 hpo.pow
      have hcotM : 2 * p ^ k - Nat.totient (2 * p ^ k) = p ^ (k - 1) * (p + 1) := by
        rw [Nat.totient_mul hcop2p, Nat.totient_prime Nat.prime_two,
            Nat.totient_prime_pow hp hk]
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by have := hp.two_le; omega⟩
        simp only [Nat.add_sub_cancel, pow_succ]
        have hle : 1 * ((p' + 1) ^ k' * p') ≤ 2 * ((p' + 1) ^ k' * (p' + 1)) :=
          Nat.mul_le_mul (by decide) (Nat.mul_le_mul_left ((p' + 1) ^ k') (Nat.le_succ p'))
        zify [hle]; ring
      rw [hcotN, hcotM] at hcot
      rcases eq_or_lt_of_le hk with rfl | hk2
      · -- k = 1: M = 2 * p is squarefree semiprime (defect 2), while N = 2^a (a ≥ 3) has defect ≥ 3
        have hdM : jumpDefect (2 * p ^ 1) = 2 := by
          rw [pow_one]
          exact (jumpDefect_eq_two_iff_squarefree_semiprime (by have := hp.two_le; omega)).mpr
            ⟨2, p, Nat.prime_two, hp, by omega, rfl⟩
        have hdN : 3 ≤ jumpDefect N := by
          rw [hNeq]
          exact jumpDefect_prime_pow_ge_three Nat.prime_two ha3
        have hd_eq : jumpDefect N = jumpDefect (2 * p ^ 1) := by
          unfold jumpDefect
          have h1 : Nat.totient N ≤ N := Nat.totient_le N
          have h2 : N + 1 ≤ divisorSum N := add_one_le_divisorSum (by omega)
          have h3 : Nat.totient (2 * p ^ 1) ≤ 2 * p ^ 1 := Nat.totient_le _
          have h4 : 2 * p ^ 1 + 1 ≤ divisorSum (2 * p ^ 1) :=
            add_one_le_divisorSum (by have := hp.two_le; omega)
          omega
        omega
      · -- k ≥ 2: odd prime p divides p^(k-1)*(p+1) = 2^(a-1), impossible
        have hp_dvd : p ∣ 2 ^ (a - 1) := by
          rw [hcot]
          refine dvd_mul_of_dvd_left ?_ (p + 1)
          obtain ⟨k', hk'⟩ : ∃ k', k - 1 = k' + 1 := ⟨k - 2, by omega⟩
          rw [hk', pow_succ]
          exact dvd_mul_left p (p ^ k')
        have hp2_eq : p = 2 :=
          (Nat.Prime.dvd_iff_eq Nat.prime_two hp.ne_one).mp (hp.dvd_of_dvd_pow hp_dvd) |>.symm
        omega
    · rcases hBo with ⟨u, hu⟩; omega
  -- Now B ≥ 3 is odd. Split on p ≥ 5 vs p = 3.
  rcases lt_or_ge p 5 with hp_lt5 | hp5
  · -- p < 5 and p % 4 = 3 forces p = 3
    have hp_eq3 : p = 3 := by have := hp.two_le; omega
    subst hp_eq3
    have hcop23 : Nat.Coprime 2 (3 ^ k) := by
      simpa using coprime_two_pow_of_odd 1 (Odd.pow (by decide))
    have hcotM : 2 * 3 ^ k - Nat.totient (2 * 3 ^ k) = 4 * 3 ^ (k - 1) := by
      rw [Nat.totient_mul hcop23, Nat.totient_prime Nat.prime_two,
          Nat.totient_prime_pow Nat.prime_three hk]
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simp only [Nat.add_sub_cancel, pow_succ]
      omega
    have hcopN : Nat.Coprime (2 ^ a) B := coprime_two_pow_of_odd a hBo
    have hcotN : N - Nat.totient N = 2 ^ (a - 1) * (2 * B - Nat.totient B) := by
      rw [hNeq, Nat.totient_mul hcopN, Nat.totient_prime_pow Nat.prime_two (by omega)]
      obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      have h21 : 2 - 1 = 1 := rfl
      simp only [Nat.add_sub_cancel, pow_succ, h21, mul_one]
      have hle1 : Nat.totient B ≤ 2 * B := le_trans (Nat.totient_le B) (by omega)
      have hle2 : 2 ^ a' * Nat.totient B ≤ 2 ^ a' * 2 * B := by
        rw [mul_assoc (2 ^ a') 2 B]
        exact Nat.mul_le_mul_left (2 ^ a') hle1
      zify [hle1, hle2]; ring
    -- Since B ≥ 3 is odd, 2 ∣ φ(B), so 2^a ∣ N - φ(N) = 4 * 3^(k - 1), forcing a = 2
    have ha_eq2 : a = 2 := by
      by_contra hne2
      have ha3 : 3 ≤ a := by omega
      rcases Nat.totient_even (show 2 < B by omega) with ⟨uB, huB⟩
      have h8_dvd : 8 ∣ N - Nat.totient N := by
        rw [hcotN]
        have hle : uB ≤ B := by have := Nat.totient_le B; omega
        have h2B : 2 * B - Nat.totient B = 2 * (B - uB) := by omega
        rw [h2B]
        obtain ⟨a', ha'⟩ : ∃ a', a - 1 = a' + 2 := ⟨a - 3, by omega⟩
        rw [ha']
        refine ⟨2 ^ a' * (B - uB), ?_⟩
        ring
      rw [hcot, hcotM] at h8_dvd
      rcases h8_dvd with ⟨w, hw⟩
      have h2_dvd_3 : 2 ∣ 3 ^ (k - 1) := ⟨w, by omega⟩
      have h3o : Odd (3 ^ (k - 1)) := Odd.pow (by decide)
      exact (Nat.not_even_iff_odd.mpr h3o) (even_iff_two_dvd.mpr h2_dvd_3)
    subst ha_eq2
    -- Now N = 4 * B with 2 * B - φ(B) = 2 * 3^(k - 1)
    have hcotB : 2 * B - Nat.totient B = 2 * 3 ^ (k - 1) := by
      rw [hcotN, hcotM] at hcot
      omega
    have hvM2 : 2 * (divisorSum (2 * 3 ^ k) - 2 * 3 ^ k) + 3 = 15 * 3 ^ (k - 1) := by
      rw [divisorSum_mul_of_coprime hcop23, divisorSum_prime Nat.prime_two]
      have hgm := divisorSum_prime_pow_mul_pred (k := k) Nat.prime_three
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      have hle : 2 * 3 ^ (k' + 1) ≤ (2 + 1) * divisorSum (3 ^ (k' + 1)) := by
        have := add_one_le_divisorSum (m := 3 ^ (k' + 1)) (by
          have : 3 ^ 1 ≤ 3 ^ (k' + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega)
        omega
      have hp1 : 3 ^ (k' + 1) = 3 ^ k' * 3 := pow_succ _ _
      have hp2 : 3 ^ (k' + 1 + 1) = 3 ^ k' * 9 := by rw [pow_succ, hp1]; ring
      rw [hp2] at hgm
      rw [hp1] at hle hgm ⊢
      zify [hle] at hgm ⊢
      linarith
    have hvN : divisorSum N - N = 7 * divisorSum B - 4 * B := by
      rw [hNeq, divisorSum_mul_of_coprime hcopN, divisorSum_prime_sq Nat.prime_two]
      norm_num
    -- Combine into 28 * σ(B) + 15 * φ(B) + 6 = 46 * B
    have hlinB : 28 * divisorSum B + 15 * Nat.totient B + 6 = 46 * B := by
      have hle1 : Nat.totient B ≤ B := Nat.totient_le B
      have hle2 : B + 1 ≤ divisorSum B := add_one_le_divisorSum (by omega)
      have hv_eq : 2 * (7 * divisorSum B - 4 * B) + 3 = 15 * 3 ^ (k - 1) := by
        rw [← hvN, hali, hvM2]
      zify [hle1, show 4 * B ≤ 7 * divisorSum B by omega, show Nat.totient B ≤ 2 * B by omega]
        at hcotB hv_eq ⊢
      linarith
    -- Hence 13 * σ(B) < 16 * B, excluding 3 ∣ B
    have hnot3B : ¬ 3 ∣ B := by
      intro hd3
      have h43 : 4 * B ≤ 3 * divisorSum B := divisorSum_ge_add_third_of_three_dvd hB3 hd3
      have hdefB : 2 * B ≤ Nat.totient B + divisorSum B :=
        two_mul_le_totient_add_divisorSum (by omega)
      omega
    -- Hence B is squarefree: r^2 ∣ B ⇒ r ∣ B - φ(B) and r ∣ B ⇒ r ∣ 2B - φ(B) = 2 * 3^(k-1)
    have hsfB : ∀ r, Nat.Prime r → ¬ r ^ 2 ∣ B := by
      intro r hr hrd
      have hrB : r ∣ B := dvd_trans (dvd_pow_self r (by decide)) hrd
      have hrphi : r ∣ Nat.totient B := dvd_totient_of_prime_sq_dvd hr hrd
      have hr2B : r ∣ 2 * B - Nat.totient B :=
        Nat.dvd_sub (dvd_mul_of_dvd_right hrB 2) hrphi
      rw [hcotB] at hr2B
      have hro : Odd r := by
        rcases Nat.even_or_odd r with he | ho
        · exfalso
          have h2r : r = 2 := (hr.even_iff).mp he
          subst h2r
          exact (Nat.not_even_iff_odd.mpr hBo) (even_iff_two_dvd.mpr hrB)
        · exact ho
      have hr_cop2 : Nat.Coprime r 2 :=
        Nat.prime_two.coprime_iff_not_dvd.mpr (fun hd =>
          (Nat.not_even_iff_odd.mpr hro) (even_iff_two_dvd.mpr hd)) |>.symm
      have hr3pow : r ∣ 3 ^ (k - 1) := hr_cop2.dvd_of_dvd_mul_left hr2B
      have hr3 : r = 3 :=
        (Nat.Prime.dvd_iff_eq Nat.prime_three hr.ne_one).mp (hr.dvd_of_dvd_pow hr3pow) |>.symm
      subst hr3
      exact hnot3B hrB
    obtain ⟨h2sigB, h4sigB_if_comp⟩ :=
      squarefree_odd_even_divisorSum_and_four_if_composite hB3 hBo hsfB
    -- Check if B is prime vs composite
    by_cases hBp : Nat.Prime B
    · rw [Nat.totient_prime hBp, divisorSum_prime hBp] at hlinB
      have := hBp.two_le
      omega
    · have h4sigN : 4 ∣ divisorSum N := by
        rw [hNeq, divisorSum_mul_of_coprime hcopN, divisorSum_prime_sq Nat.prime_two]
        exact dvd_mul_of_dvd_right (h4sigB_if_comp hBp) _
      rcases Nat.even_or_odd k with hek | hok
      · -- Even k: σ(2 * 3^k) = 3 * σ(3^k) is odd, whereas 4 ∣ σ(N) (even), contradicting Even h
        rcases hek with ⟨j, rfl⟩
        have hoM : Odd (divisorSum (2 * 3 ^ (j + j))) := by
          rw [divisorSum_mul_of_coprime hcop23, divisorSum_prime Nat.prime_two]
          refine Nat.odd_mul.mpr ⟨by decide, ?_⟩
          rw [divisorSum_prime_pow Nat.prime_three, odd_geom_sum_of_odd (by decide)]
          exact ⟨j, by ring⟩
        rcases h4sigN with ⟨u, hu⟩
        rcases hh_even with ⟨v, hv⟩
        have heM : Even (divisorSum (2 * 3 ^ (j + j))) := by
          rcases hsig_diff with hs1 | hs2
          · exact ⟨2 * u - v, by omega⟩
          · exact ⟨2 * u + v, by omega⟩
        exact (Nat.not_even_iff_odd.mpr hoM) heM
      · -- Odd k: 4 ∣ σ(3^k) ∣ σ(2 * 3^k) and 4 ∣ σ(N), forcing 4 ∣ h
        rcases hok with ⟨j, rfl⟩
        have h4sigM : 4 ∣ divisorSum (2 * 3 ^ (2 * j + 1)) := by
          rw [divisorSum_mul_of_coprime hcop23]
          exact dvd_mul_of_dvd_right
            (four_dvd_divisorSum_odd_pow_of_mod_four_three Nat.prime_three (by decide)) _
        rcases h4sigN with ⟨u, hu⟩
        rcases h4sigM with ⟨v, hv⟩
        apply hnot4h
        rcases hsig_diff with hs1 | hs2
        · exact ⟨u - v, by omega⟩
        · exact ⟨v - u, by omega⟩
  · -- p ≥ 5: 3 * u(N) < 2 * v(N) whereas 2 * v(M) < 3 * u(M)
    have hltN : 3 * (N - Nat.totient N) < 2 * (divisorSum N - N) := by
      rw [hNeq]
      exact two_aliquot_gt_three_cototient_of_four_dvd ha2 hB3 hBo
    have hltM : 2 * (divisorSum (2 * p ^ k) - 2 * p ^ k) <
        3 * (2 * p ^ k - Nat.totient (2 * p ^ k)) :=
      two_aliquot_lt_three_cototient_two_mul_prime_pow hp hp5 hk
    omega

/-! ## Unified composite partner exclusion and Main Theorem 1 -/

private theorem exclude_not_four_dvd_totient_partner {M N h : ℕ}
    (hM_comp : IsCompositeNat M) (hN_comp : IsCompositeNat N)
    (hnot4M : ¬ 4 ∣ Nat.totient M) (h4N : 4 ∣ Nat.totient N)
    (hh1 : 1 ≤ h) (hh_even : Even h) (hnot4h : ¬ 4 ∣ h)
    (hdist : N = M + h ∨ M = N + h)
    (hcot : N - Nat.totient N = M - Nat.totient M)
    (hali : divisorSum N - N = divisorSum M - M)
    (hsig_diff : divisorSum N = divisorSum M + h ∨ divisorSum M = divisorSum N + h)
    (hsq4_excl : M ≠ 4) :
    False := by
  rcases composite_not_four_dvd_totient_shapes hM_comp hnot4M with
      hM4 | ⟨p, k, hp, hp3, hk2, rfl⟩ | ⟨p, k, hp, hp3, hk1, rfl⟩
  · exact hsq4_excl hM4
  · have hpo : Odd p := ⟨p / 2, by omega⟩
    have hMo : Odd (p ^ k) := hpo.pow
    have hNo : Odd N := by
      rcases hMo with ⟨u, hu⟩
      rcases hh_even with ⟨v, hv⟩
      rcases hdist with hd1 | hd2
      · exact ⟨u + v, by omega⟩
      · exact ⟨u - v, by omega⟩
    exact exclude_odd_prime_pow_partner hp hp3 hk2 hN_comp hNo hh1 hh_even hnot4h
      hdist hcot hali hsig_diff
  · exact exclude_two_mul_prime_pow_partner hp hp3 hk1 hN_comp h4N hh1 hh_even hnot4h
      hdist hcot hali hsig_diff

/-- **Main Theorem 1 (Unconditional Primality Characterization for `4 ∤ h`)**:
For every integer `n ≥ 2` and every shift `h ≥ 1` not divisible by `4` (with zero squarefree
hypothesis on `n` or `n + h`), `φ(n + h) = φ(n) + h` and `σ(n + h) = σ(n) + h` hold
if and only if both `n` and `n + h` are prime. -/
theorem simultaneousJump_iff_prime_pair_of_not_four_dvd {n h : ℕ}
    (hn : 2 ≤ n) (hh : 1 ≤ h) (hnot4 : ¬ 4 ∣ h) :
    SimultaneousJump n h ↔ Nat.Prime n ∧ Nat.Prime (n + h) := by
  refine ⟨fun hj => ?_, fun ⟨hpn, hpnh⟩ => simultaneousJump_of_prime_pair hpn hpnh⟩
  by_cases hpn : Nat.Prime n
  · exact ⟨hpn, (prime_iff_prime_add_of_simultaneousJump hn hj).mp hpn⟩
  · exfalso
    have hcn : IsCompositeNat n := ⟨hn, hpn⟩
    have hcnh : IsCompositeNat (n + h) :=
      (composite_iff_composite_add_of_simultaneousJump hn hj).mp hcn
    have hn4 : 4 ≤ n := four_le_of_isCompositeNat hcn
    have hh_even : Even h := even_shift_of_composite_simultaneousJump hcn hj
    have he_phin : Even (Nat.totient n) := Nat.totient_even (by omega)
    have he_phinh : Even (Nat.totient (n + h)) := Nat.totient_even (by omega)
    have hh_mod4 : h % 4 = 2 := by
      rcases hh_even with ⟨u, rfl⟩
      have : ¬ 2 ∣ u := fun ⟨v, hv⟩ => hnot4 ⟨v, by omega⟩
      omega
    have hcot := cototient_eq_of_simultaneousJump hj
    have hali := aliquot_eq_of_simultaneousJump (by omega) hj
    have hn_ne4 : n ≠ 4 := fun h4 => by
      subst h4
      exact not_prime_sq_left_of_simultaneousJump Nat.prime_two hh hj
    have hnh_ne4 : n + h ≠ 4 := fun h4 =>
      not_prime_sq_right_of_simultaneousJump (p := 2) (by omega) Nat.prime_two hh h4 hj
    by_cases h4phin : 4 ∣ Nat.totient n
    · have hnot4_phinh : ¬ 4 ∣ Nat.totient (n + h) := by
        intro h4nh
        apply hnot4
        rcases h4phin with ⟨u, hu⟩
        rcases h4nh with ⟨v, hv⟩
        have := hj.1
        exact ⟨v - u, by omega⟩
      exact exclude_not_four_dvd_totient_partner hcnh hcn hnot4_phinh h4phin hh hh_even hnot4
        (Or.inr rfl) hcot.symm hali.symm (Or.inr hj.2) hnh_ne4
    · have h4_phinh : 4 ∣ Nat.totient (n + h) := by
        rcases he_phin with ⟨u, hu⟩
        have hu_odd : u % 2 = 1 := by
          by_contra heu
          apply h4phin
          exact ⟨u / 2, by omega⟩
        have hnh_phi := hj.1
        exact Nat.dvd_of_mod_eq_zero (by omega)
      exact exclude_not_four_dvd_totient_partner hcn hcnh h4phin h4_phinh hh hh_even hnot4
        (Or.inl rfl) hcot hali (Or.inl hj.2) hn_ne4

end TruthMines.TotientDivisorJumpShifts
