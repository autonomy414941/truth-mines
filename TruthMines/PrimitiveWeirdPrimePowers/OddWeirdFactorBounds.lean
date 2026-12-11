import TruthMines.PrimitiveWeirdPrimePowers.DefsAndBinaryBasis

/-!
# Pure-Kernel Prime-Factor and Squarefree Baseline Bounds for Odd Weird Numbers (Erdős Problem #470)

Erdős Problem #470 (Benkoski and Erdős, *"On weird and pseudoperfect numbers"*, *Mathematics of
Computation* 28 (1974), 617–623; also Open Question 6.6 of Amato, Hasler, Melfi, and Parton,
*Journal of Number Theory* 201 (2019), 436–459, `arXiv:1802.07178`; OEIS `A006037` / `A287728`)
asks whether any odd weird number exists. In the literature, Patrick M. Liddy and Jeffrey M. Riedl
(2018; building on Douglas E. Iannucci, 2015) proved that any odd weird number has at least six
distinct prime factors (`ω(n) ≥ 6`, hence `Ω(n) ≥ 6`).

As a self-contained pure-kernel Lean 4 companion baseline for `NoOddWeirdNumberConjecture`, this
module machine-checks four unconditional theorems without external tables:

1. **Three-Prime Odd Non-Deficient Classification (`odd_not_deficient_three_prime_support`)**:
   Every odd non-deficient (`2n ≤ σ(n)`) integer `n = u^a * v^b * w^c` (`a, b, c ≥ 1`,
   `3 ≤ u < v < w` primes) has prime support `{3, 5, 7}`, `{3, 5, 11}`, or `{3, 5, 13}`.
2. **Five-Factor Multiplicity Lower Bound (`five_le_omegaCount_of_odd_not_deficient`)**:
   Every odd integer `n ≥ 1` with `2n ≤ σ(n)` satisfies `5 ≤ Ω(n)` (`omegaCount n`).
3. **Squarefree Prime-Count Bounds (`five_le_card_primeFactors_of_odd_squarefree_isWeird` and
   `eight_le_card_primeFactors_of_odd_squarefree_not_three_dvd`)**:
   Every odd squarefree non-deficient (hence every odd squarefree weird) number has at least `5`
   distinct prime factors, and at least `8` distinct prime factors whenever `3 ∤ n`.
4. **Complete `Ω(n) = 5` Odd Weird Exclusion (`six_le_omegaCount_of_odd_isWeird`)**:
   Every odd non-deficient integer with `Ω(n) = 5` (all `121` odd primitive abundant numbers at
   `Ω = 5`, OEIS `A287728`) is semiperfect; consequently, **every odd weird number satisfies
   `6 ≤ Ω(n)`**.
-/

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.PrimitiveWeirdPrimePowers

/-! ## Sorted Odd-Prime Peeling via `Nat.minFac` -/

theorem omegaCount_eq_zero_iff_eq_one {n : ℕ} (hn : 1 ≤ n) :
    omegaCount n = 0 ↔ n = 1 := by
  constructor
  · intro h0
    by_contra hne
    have hn2 : 2 ≤ n := by omega
    let p := n.minFac
    have hp : Nat.Prime p := Nat.minFac_prime (by omega)
    have hdvd : p ∣ n := Nat.minFac_dvd n
    have hpos : 1 ≤ n.factorization p :=
      Nat.Prime.factorization_pos_of_dvd hp (by omega) hdvd
    have hmem : p ∈ n.factorization.support := Finsupp.mem_support_iff.mpr (by omega)
    have hle : n.factorization p ≤ omegaCount n :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
    omega
  · rintro rfl
    simp [omegaCount]

theorem peel_minFac_odd {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) :
    let p := n.minFac
    let m := n / p
    Nat.Prime p ∧ 3 ≤ p ∧ 1 ≤ m ∧ Odd m ∧ n = p * m ∧
      omegaCount n = omegaCount m + 1 ∧
      (∀ q : ℕ, Nat.Prime q → q ∣ m → p ≤ q) := by
  dsimp only
  set p := n.minFac
  set m := n / p
  have hp : Nat.Prime p := Nat.minFac_prime (by omega)
  have hdvd : p ∣ n := Nat.minFac_dvd n
  have hpm : p * m = n := Nat.mul_div_cancel' hdvd
  have hp_ne2 : p ≠ 2 := by
    intro h2
    have hev : Even n := even_iff_two_dvd.mpr (h2 ▸ hdvd)
    exact (Nat.not_even_iff_odd.mpr hodd) hev
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hm_pos : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with hm0 | hpos
    · exfalso
      rw [hm0, mul_zero] at hpm
      omega
    · exact hpos
  have hm_odd : Odd m := by
    have hodd' : Odd (p * m) := hpm.symm ▸ hodd
    exact (Nat.odd_mul.mp hodd').2
  have homega : omegaCount n = omegaCount m + 1 := by
    rw [← hpm, omegaCount_mul hp.ne_zero (by omega), omegaCount_prime hp, add_comm]
  refine ⟨hp, hp3, hm_pos, hm_odd, hpm.symm, homega, ?_⟩
  intro q hq hqm
  exact Nat.minFac_le_of_dvd hq.two_le (dvd_trans hqm ⟨p, by rw [← hpm]; ring⟩)

private theorem next_odd_prime_ge_five {p : ℕ} (hp : Nat.Prime p) (h : 3 < p) : 5 ≤ p := by
  have h4 : p ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ hp)
  omega

private theorem next_odd_prime_ge_seven {p : ℕ} (hp : Nat.Prime p) (h : 5 < p) : 7 ≤ p := by
  have h6 : p ≠ 6 := fun e => (by decide : ¬ Nat.Prime 6) (e ▸ hp)
  omega

private theorem next_odd_prime_ge_eleven {p : ℕ} (hp : Nat.Prime p) (h : 7 < p) : 11 ≤ p := by
  have h8 : p ≠ 8 := fun e => (by decide : ¬ Nat.Prime 8) (e ▸ hp)
  have h9 : p ≠ 9 := fun e => (by decide : ¬ Nat.Prime 9) (e ▸ hp)
  have h10 : p ≠ 10 := fun e => (by decide : ¬ Nat.Prime 10) (e ▸ hp)
  omega

private theorem next_odd_prime_ge_thirteen {p : ℕ} (hp : Nat.Prime p) (h : 11 < p) : 13 ≤ p := by
  have h12 : p ≠ 12 := fun e => (by decide : ¬ Nat.Prime 12) (e ▸ hp)
  omega

private theorem next_odd_prime_ge_seventeen {p : ℕ} (hp : Nat.Prime p) (h : 13 < p) : 17 ≤ p := by
  have h14 : p ≠ 14 := fun e => (by decide : ¬ Nat.Prime 14) (e ▸ hp)
  have h15 : p ≠ 15 := fun e => (by decide : ¬ Nat.Prime 15) (e ▸ hp)
  have h16 : p ≠ 16 := fun e => (by decide : ¬ Nat.Prime 16) (e ▸ hp)
  omega

private theorem next_odd_prime_ge_nineteen {p : ℕ} (hp : Nat.Prime p) (h : 17 < p) : 19 ≤ p := by
  have h18 : p ≠ 18 := fun e => (by decide : ¬ Nat.Prime 18) (e ▸ hp)
  omega

private theorem next_odd_prime_ge_twentythree {p : ℕ} (hp : Nat.Prime p) (h : 19 < p) : 23 ≤ p := by
  have h20 : p ≠ 20 := fun e => (by decide : ¬ Nat.Prime 20) (e ▸ hp)
  have h21 : p ≠ 21 := fun e => (by decide : ¬ Nat.Prime 21) (e ▸ hp)
  have h22 : p ≠ 22 := fun e => (by decide : ¬ Nat.Prime 22) (e ▸ hp)
  omega

private theorem next_odd_prime_ge_twentynine {p : ℕ} (hp : Nat.Prime p) (h : 23 < p) : 29 ≤ p := by
  have h24 : p ≠ 24 := fun e => (by decide : ¬ Nat.Prime 24) (e ▸ hp)
  have h25 : p ≠ 25 := fun e => (by decide : ¬ Nat.Prime 25) (e ▸ hp)
  have h26 : p ≠ 26 := fun e => (by decide : ¬ Nat.Prime 26) (e ▸ hp)
  have h27 : p ≠ 27 := fun e => (by decide : ¬ Nat.Prime 27) (e ▸ hp)
  have h28 : p ≠ 28 := fun e => (by decide : ¬ Nat.Prime 28) (e ▸ hp)
  omega

private theorem twelve_mul_one_add_sq_le {x : ℕ} (hx : 3 ≤ x) :
    12 * (1 + x + x ^ 2) ≤ 13 * x * (x + 1) := by
  have hsq : 9 ≤ x * x := Nat.mul_le_mul hx hx
  have hexp : 12 * (1 + x + x ^ 2) + (x * x + x) = 13 * x * (x + 1) + 12 := by ring
  omega

/-! ## Three-Prime Odd Non-Deficient Classification (`{3, 5, 7|11|13}`) -/

/-- **Three-Prime Odd Non-Deficient Classification**:
If `n = u^a * v^b * w^c` (`a, b, c ≥ 1`) with odd primes `3 ≤ u < v < w` satisfies
`2 * n ≤ divisorSum n`, then `u = 3`, `v = 5`, and `w ∈ {7, 11, 13}`. -/
theorem odd_not_deficient_three_prime_support
    {u v w a b c : ℕ} (hu : Nat.Prime u) (hv : Nat.Prime v) (hw : Nat.Prime w)
    (hu3 : 3 ≤ u) (huv : u < v) (hvw : v < w)
    (_ha : 1 ≤ a) (_hb : 1 ≤ b) (_hc : 1 ≤ c)
    (hab : 2 * (u ^ a * v ^ b * w ^ c) ≤ divisorSum (u ^ a * v ^ b * w ^ c)) :
    u = 3 ∧ v = 5 ∧ (w = 7 ∨ w = 11 ∨ w = 13) := by
  have hcop_uv : Nat.Coprime (u ^ a) (v ^ b) :=
    ((hu.coprime_iff_not_dvd.mpr fun h => by
      rcases hv.eq_one_or_self_of_dvd u h with h1 | h2
      · exact hu.ne_one h1
      · omega).pow_left a).pow_right b
  have hcop_uw : Nat.Coprime (u ^ a) (w ^ c) :=
    ((hu.coprime_iff_not_dvd.mpr fun h => by
      rcases hw.eq_one_or_self_of_dvd u h with h1 | h2
      · exact hu.ne_one h1
      · omega).pow_left a).pow_right c
  have hcop_vw : Nat.Coprime (v ^ b) (w ^ c) :=
    ((hv.coprime_iff_not_dvd.mpr fun h => by
      rcases hw.eq_one_or_self_of_dvd v h with h1 | h2
      · exact hv.ne_one h1
      · omega).pow_left b).pow_right c
  have hsig : divisorSum (u ^ a * v ^ b * w ^ c) =
      divisorSum (u ^ a) * divisorSum (v ^ b) * divisorSum (w ^ c) := by
    rw [divisorSum_mul_of_coprime (hcop_uw.mul_left hcop_vw), divisorSum_mul_of_coprime hcop_uv]
  rw [hsig] at hab
  have hid_u := divisorSum_prime_pow_mul_pred (e := a) hu
  have hid_v := divisorSum_prime_pow_mul_pred (e := b) hv
  have hid_w := divisorSum_prime_pow_mul_pred (e := c) hw
  have hu_pos : 1 ≤ u ^ a := Nat.one_le_pow a u hu.pos
  have hv_pos : 1 ≤ v ^ b := Nat.one_le_pow b v hv.pos
  have hw_pos : 1 ≤ w ^ c := Nat.one_le_pow c w hw.pos
  have hlt_u : divisorSum (u ^ a) * (u - 1) < u * u ^ a := by
    have : 1 ≤ u * u ^ a := Nat.mul_pos hu.pos hu_pos
    rw [hid_u, pow_succ']; omega
  have hlt_v : divisorSum (v ^ b) * (v - 1) < v * v ^ b := by
    have : 1 ≤ v * v ^ b := Nat.mul_pos hv.pos hv_pos
    rw [hid_v, pow_succ']; omega
  have hlt_w : divisorSum (w ^ c) * (w - 1) < w * w ^ c := by
    have : 1 ≤ w * w ^ c := Nat.mul_pos hw.pos hw_pos
    rw [hid_w, pow_succ']; omega
  have hprod_lt :
      (divisorSum (u ^ a) * (u - 1)) * (divisorSum (v ^ b) * (v - 1)) *
        (divisorSum (w ^ c) * (w - 1)) <
      (u * u ^ a) * (v * v ^ b) * (w * w ^ c) :=
    Nat.mul_lt_mul'' (Nat.mul_lt_mul'' hlt_u hlt_v) hlt_w
  have hscaled := Nat.mul_le_mul_right ((u - 1) * (v - 1) * (w - 1)) hab
  have hkey_n :
      (2 * ((u - 1) * (v - 1) * (w - 1))) * (u ^ a * v ^ b * w ^ c) <
        (u * v * w) * (u ^ a * v ^ b * w ^ c) := by
    calc (2 * ((u - 1) * (v - 1) * (w - 1))) * (u ^ a * v ^ b * w ^ c)
        = (2 * (u ^ a * v ^ b * w ^ c)) * ((u - 1) * (v - 1) * (w - 1)) := by ring
      _ ≤ (divisorSum (u ^ a) * divisorSum (v ^ b) * divisorSum (w ^ c)) *
            ((u - 1) * (v - 1) * (w - 1)) := hscaled
      _ = (divisorSum (u ^ a) * (u - 1)) * (divisorSum (v ^ b) * (v - 1)) *
            (divisorSum (w ^ c) * (w - 1)) := by ring
      _ < (u * u ^ a) * (v * v ^ b) * (w * w ^ c) := hprod_lt
      _ = (u * v * w) * (u ^ a * v ^ b * w ^ c) := by ring
  have hN_pos : 0 < u ^ a * v ^ b * w ^ c := Nat.mul_pos (Nat.mul_pos hu_pos hv_pos) hw_pos
  have hkey : 2 * ((u - 1) * (v - 1) * (w - 1)) < u * v * w :=
    (Nat.mul_lt_mul_right hN_pos).mp hkey_n
  have hu_eq : u = 3 := by
    by_contra hu_ne
    have hu5 : 5 ≤ u := next_odd_prime_ge_five hu (by omega)
    have hv7 : 7 ≤ v := next_odd_prime_ge_seven hv (lt_of_le_of_lt hu5 huv)
    have hw11 : 11 ≤ w := next_odd_prime_ge_eleven hw (lt_of_le_of_lt hv7 hvw)
    have h1 : 4 * u ≤ 5 * (u - 1) := by omega
    have h2 : 6 * v ≤ 7 * (v - 1) := by omega
    have h3 : 10 * w ≤ 11 * (w - 1) := by omega
    have hm := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    have hL : (4 * u) * (6 * v) * (10 * w) = 240 * (u * v * w) := by ring
    have hR : (5 * (u - 1)) * (7 * (v - 1)) * (11 * (w - 1)) =
        385 * ((u - 1) * (v - 1) * (w - 1)) := by ring
    rw [hL, hR] at hm
    omega
  subst hu_eq
  have hv5 : 5 ≤ v := next_odd_prime_ge_five hv huv
  have hv_eq : v = 5 := by
    by_contra hv_ne
    have hv7 : 7 ≤ v := next_odd_prime_ge_seven hv (by omega)
    have hw11 : 11 ≤ w := next_odd_prime_ge_eleven hw (lt_of_le_of_lt hv7 hvw)
    have h2 : 6 * v ≤ 7 * (v - 1) := by omega
    have h3 : 10 * w ≤ 11 * (w - 1) := by omega
    have hm := Nat.mul_le_mul h2 h3
    have hL : (6 * v) * (10 * w) = 60 * (v * w) := by ring
    have hR : (7 * (v - 1)) * (11 * (w - 1)) = 77 * ((v - 1) * (w - 1)) := by ring
    rw [hL, hR] at hm
    have hkey' : 4 * ((v - 1) * (w - 1)) < 3 * (v * w) := by
      have h1 : 2 * ((3 - 1) * (v - 1) * (w - 1)) = 4 * ((v - 1) * (w - 1)) := by ring
      have h2' : 3 * v * w = 3 * (v * w) := by ring
      rw [h1, h2'] at hkey
      exact hkey
    omega
  subst hv_eq
  have hw7 : 7 ≤ w := next_odd_prime_ge_seven hw hvw
  have hw_le15 : w ≤ 15 := by omega
  refine ⟨rfl, rfl, ?_⟩
  have h8 : w ≠ 8 := fun e => (by decide : ¬ Nat.Prime 8) (e ▸ hw)
  have h9 : w ≠ 9 := fun e => (by decide : ¬ Nat.Prime 9) (e ▸ hw)
  have h10 : w ≠ 10 := fun e => (by decide : ¬ Nat.Prime 10) (e ▸ hw)
  have h12 : w ≠ 12 := fun e => (by decide : ¬ Nat.Prime 12) (e ▸ hw)
  have h14 : w ≠ 14 := fun e => (by decide : ¬ Nat.Prime 14) (e ▸ hw)
  have h15 : w ≠ 15 := fun e => (by decide : ¬ Nat.Prime 15) (e ▸ hw)
  omega

/-! ## Universal `5 ≤ Ω(n)` Lower Bound for Odd Non-Deficient Integers -/

private theorem isDeficient_three_distinct_odd_primes {u v w : ℕ}
    (hu : Nat.Prime u) (hv : Nat.Prime v) (hw : Nat.Prime w)
    (hu3 : 3 ≤ u) (huv : u < v) (hvw : v < w) :
    IsDeficient (u * v * w) := by
  have hv5 : 5 ≤ v := next_odd_prime_ge_five hv (lt_of_le_of_lt hu3 huv)
  have hw7 : 7 ≤ w := next_odd_prime_ge_seven hw (lt_of_le_of_lt hv5 hvw)
  have hcop_uv : Nat.Coprime u v :=
    hu.coprime_iff_not_dvd.mpr fun h => by
      rcases hv.eq_one_or_self_of_dvd u h with h1 | h2; exact hu.ne_one h1; omega
  have hcop_uw : Nat.Coprime u w :=
    hu.coprime_iff_not_dvd.mpr fun h => by
      rcases hw.eq_one_or_self_of_dvd u h with h1 | h2; exact hu.ne_one h1; omega
  have hcop_vw : Nat.Coprime v w :=
    hv.coprime_iff_not_dvd.mpr fun h => by
      rcases hw.eq_one_or_self_of_dvd v h with h1 | h2; exact hv.ne_one h1; omega
  have hpos : 1 ≤ u * v * w := Nat.mul_pos (Nat.mul_pos hu.pos hv.pos) hw.pos
  refine ⟨hpos, ?_⟩
  rw [divisorSum_mul_of_coprime (hcop_uw.mul_left hcop_vw), divisorSum_mul_of_coprime hcop_uv,
    divisorSum_prime hu, divisorSum_prime hv, divisorSum_prime hw]
  have h1 : (u + 1) * 3 ≤ 4 * u := by omega
  have h2 : (v + 1) * 5 ≤ 6 * v := by omega
  have h3 : (w + 1) * 7 ≤ 8 * w := by omega
  have h123 := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
  have hL : ((u + 1) * 3) * ((v + 1) * 5) * ((w + 1) * 7) =
      105 * ((u + 1) * (v + 1) * (w + 1)) := by ring
  have hR : (4 * u) * (6 * v) * (8 * w) = 192 * (u * v * w) := by ring
  rw [hL, hR] at h123
  linarith

private theorem isDeficient_four_distinct_odd_primes {u v w z : ℕ}
    (hu : Nat.Prime u) (hv : Nat.Prime v) (hw : Nat.Prime w) (hz : Nat.Prime z)
    (hu3 : 3 ≤ u) (huv : u < v) (hvw : v < w) (hwz : w < z) :
    IsDeficient (u * v * w * z) := by
  have hv5 : 5 ≤ v := next_odd_prime_ge_five hv (lt_of_le_of_lt hu3 huv)
  have hw7 : 7 ≤ w := next_odd_prime_ge_seven hw (lt_of_le_of_lt hv5 hvw)
  have hz11 : 11 ≤ z := next_odd_prime_ge_eleven hz (lt_of_le_of_lt hw7 hwz)
  have hc_uv : Nat.Coprime u v :=
    hu.coprime_iff_not_dvd.mpr fun h => by
      rcases hv.eq_one_or_self_of_dvd u h with h1 | h2; exact hu.ne_one h1; omega
  have hc_uw : Nat.Coprime u w :=
    hu.coprime_iff_not_dvd.mpr fun h => by
      rcases hw.eq_one_or_self_of_dvd u h with h1 | h2; exact hu.ne_one h1; omega
  have hc_uz : Nat.Coprime u z :=
    hu.coprime_iff_not_dvd.mpr fun h => by
      rcases hz.eq_one_or_self_of_dvd u h with h1 | h2; exact hu.ne_one h1; omega
  have hc_vw : Nat.Coprime v w :=
    hv.coprime_iff_not_dvd.mpr fun h => by
      rcases hw.eq_one_or_self_of_dvd v h with h1 | h2; exact hv.ne_one h1; omega
  have hc_vz : Nat.Coprime v z :=
    hv.coprime_iff_not_dvd.mpr fun h => by
      rcases hz.eq_one_or_self_of_dvd v h with h1 | h2; exact hv.ne_one h1; omega
  have hc_wz : Nat.Coprime w z :=
    hw.coprime_iff_not_dvd.mpr fun h => by
      rcases hz.eq_one_or_self_of_dvd w h with h1 | h2; exact hw.ne_one h1; omega
  have hpos : 1 ≤ u * v * w * z :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hu.pos hv.pos) hw.pos) hz.pos
  refine ⟨hpos, ?_⟩
  rw [divisorSum_mul_of_coprime ((hc_uz.mul_left hc_vz).mul_left hc_wz),
    divisorSum_mul_of_coprime (hc_uw.mul_left hc_vw),
    divisorSum_mul_of_coprime hc_uv,
    divisorSum_prime hu, divisorSum_prime hv, divisorSum_prime hw, divisorSum_prime hz]
  have h1 : (u + 1) * 3 ≤ 4 * u := by omega
  have h2 : (v + 1) * 5 ≤ 6 * v := by omega
  have h3 : (w + 1) * 7 ≤ 8 * w := by omega
  have h4 : (z + 1) * 11 ≤ 12 * z := by omega
  have h1234 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
  have hL : (((u + 1) * 3) * ((v + 1) * 5) * ((w + 1) * 7)) * ((z + 1) * 11) =
      1155 * ((u + 1) * (v + 1) * (w + 1) * (z + 1)) := by ring
  have hR : ((4 * u) * (6 * v) * (8 * w)) * (12 * z) = 2304 * (u * v * w * z) := by ring
  rw [hL, hR] at h1234
  linarith

private theorem isDeficient_prime_sq_mul_two_odd_primes {q r s : ℕ}
    (hq : Nat.Prime q) (hr : Nat.Prime r) (hs : Nat.Prime s)
    (hq3 : 3 ≤ q) (hr3 : 3 ≤ r) (hrs : r < s) (hqr : q ≠ r) (hqs : q ≠ s) :
    IsDeficient (q ^ 2 * r * s) := by
  by_contra hnot
  have hpos_q2rs : 1 ≤ q ^ 2 * r * s :=
    Nat.mul_pos (Nat.mul_pos (pow_pos hq.pos 2) hr.pos) hs.pos
  have hab : 2 * (q ^ 2 * r * s) ≤ divisorSum (q ^ 2 * r * s) := by
    unfold IsDeficient at hnot
    omega
  have hc_qr : Nat.Coprime (q ^ 2) r :=
    (hq.coprime_iff_not_dvd.mpr fun h => hqr ((hr.eq_one_or_self_of_dvd q h).resolve_left hq.ne_one)).pow_left 2
  have hc_qs : Nat.Coprime (q ^ 2) s :=
    (hq.coprime_iff_not_dvd.mpr fun h => hqs ((hs.eq_one_or_self_of_dvd q h).resolve_left hq.ne_one)).pow_left 2
  have hc_rs : Nat.Coprime r s :=
    hr.coprime_iff_not_dvd.mpr fun h => by
      rcases hs.eq_one_or_self_of_dvd r h with h1 | h2; exact hr.ne_one h1; omega
  rw [divisorSum_mul_of_coprime (hc_qs.mul_left hc_rs), divisorSum_mul_of_coprime hc_qr,
    divisorSum_prime_sq hq, divisorSum_prime hr, divisorSum_prime hs] at hab
  have h12 := twelve_mul_one_add_sq_le hq3
  have h24 : 24 * (q * r * s) ≤ 13 * ((q + 1) * (r + 1) * (s + 1)) := by
    have h1 := Nat.mul_le_mul_left 12 hab
    have h2 := Nat.mul_le_mul_right ((r + 1) * (s + 1)) h12
    have h3 : (24 * (q * r * s)) * q ≤ (13 * ((q + 1) * (r + 1) * (s + 1))) * q := by
      calc (24 * (q * r * s)) * q = 12 * (2 * (q ^ 2 * r * s)) := by ring
        _ ≤ 12 * ((1 + q + q ^ 2) * (r + 1) * (s + 1)) := h1
        _ = (12 * (1 + q + q ^ 2)) * ((r + 1) * (s + 1)) := by ring
        _ ≤ (13 * q * (q + 1)) * ((r + 1) * (s + 1)) := h2
        _ = (13 * ((q + 1) * (r + 1) * (s + 1))) * q := by ring
    exact Nat.le_of_mul_le_mul_right h3 hq.pos
  have hpos : 1 ≤ q * r * s := Nat.mul_pos (Nat.mul_pos hq.pos hr.pos) hs.pos
  rcases lt_or_gt_of_ne hqr with hq_lt_r | hr_lt_q
  · have hr5 : 5 ≤ r := next_odd_prime_ge_five hr (lt_of_le_of_lt hq3 hq_lt_r)
    have hs7 : 7 ≤ s := next_odd_prime_ge_seven hs (lt_of_le_of_lt hr5 hrs)
    have h1 : (q + 1) * 3 ≤ 4 * q := by omega
    have h2 : (r + 1) * 5 ≤ 6 * r := by omega
    have h3 : (s + 1) * 7 ≤ 8 * s := by omega
    have hm := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    have hL : ((q + 1) * 3) * ((r + 1) * 5) * ((s + 1) * 7) =
        105 * ((q + 1) * (r + 1) * (s + 1)) := by ring
    have hR : (4 * q) * (6 * r) * (8 * s) = 192 * (q * r * s) := by ring
    rw [hL, hR] at hm
    linarith
  · have hq5 : 5 ≤ q := next_odd_prime_ge_five hq (lt_of_le_of_lt hr3 hr_lt_q)
    rcases lt_or_gt_of_ne hqs with hq_lt_s | hs_lt_q
    · have hs7 : 7 ≤ s := next_odd_prime_ge_seven hs (lt_of_le_of_lt hq5 hq_lt_s)
      have h1 : (r + 1) * 3 ≤ 4 * r := by omega
      have h2 : (q + 1) * 5 ≤ 6 * q := by omega
      have h3 : (s + 1) * 7 ≤ 8 * s := by omega
      have hm := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
      have hL : ((r + 1) * 3) * ((q + 1) * 5) * ((s + 1) * 7) =
          105 * ((q + 1) * (r + 1) * (s + 1)) := by ring
      have hR : (4 * r) * (6 * q) * (8 * s) = 192 * (q * r * s) := by ring
      rw [hL, hR] at hm
      linarith
    · have hs5 : 5 ≤ s := next_odd_prime_ge_five hs (lt_of_le_of_lt hr3 hrs)
      have hq7 : 7 ≤ q := next_odd_prime_ge_seven hq (lt_of_le_of_lt hs5 hs_lt_q)
      have h1 : (r + 1) * 3 ≤ 4 * r := by omega
      have h2 : (s + 1) * 5 ≤ 6 * s := by omega
      have h3 : (q + 1) * 7 ≤ 8 * q := by omega
      have hm := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
      have hL : ((r + 1) * 3) * ((s + 1) * 5) * ((q + 1) * 7) =
          105 * ((q + 1) * (r + 1) * (s + 1)) := by ring
      have hR : (4 * r) * (6 * s) * (8 * q) = 192 * (q * r * s) := by ring
      rw [hL, hR] at hm
      linarith

/-- **Unconditional `5 ≤ Ω(n)` Lower Bound for Odd Non-Deficient Integers**:
Every odd integer `n ≥ 1` with `2 * n ≤ divisorSum n` satisfies `5 ≤ omegaCount n`. -/
theorem five_le_omegaCount_of_odd_not_deficient {n : ℕ}
    (hn : 1 ≤ n) (hodd : Odd n) (hab : 2 * n ≤ divisorSum n) :
    5 ≤ omegaCount n := by
  by_contra hlt5
  have hle4 : omegaCount n ≤ 4 := by omega
  suffices hdef : IsDeficient n by
    have := hdef.2
    omega
  by_cases hn1 : n = 1
  · subst hn1; exact ⟨le_rfl, by simp⟩
  obtain ⟨hp₁, hp₁3, hm₁_pos, hm₁_odd, hn_eq1, hom1, hmin1⟩ := peel_minFac_odd (by omega) hodd
  set p₁ := n.minFac
  set m₁ := n / p₁
  by_cases hm₁1 : m₁ = 1
  · rw [hn_eq1, hm₁1, mul_one]
    simpa using isDeficient_prime_pow (a := 1) hp₁
  obtain ⟨hp₂, hp₂3, hm₂_pos, hm₂_odd, hm₁_eq, hom2, hmin2⟩ := peel_minFac_odd (by omega) hm₁_odd
  set p₂ := m₁.minFac
  set m₂ := m₁ / p₂
  have hp₁₂ : p₁ ≤ p₂ := hmin1 p₂ hp₂ (Nat.minFac_dvd m₁)
  by_cases hm₂1 : m₂ = 1
  · rw [hn_eq1, hm₁_eq, hm₂1, mul_one]
    by_cases heq12 : p₁ = p₂
    · have : p₁ * p₂ = p₁ ^ 2 := by rw [← heq12]; ring
      rw [this]; exact isDeficient_prime_pow hp₁
    · simpa using isDeficient_mul_odd_prime_pows (a := 1) (b := 1) hp₁ hp₂ hp₁3
        (lt_of_le_of_ne hp₁₂ heq12)
  obtain ⟨hp₃, hp₃3, hm₃_pos, hm₃_odd, hm₂_eq, hom3, hmin3⟩ := peel_minFac_odd (by omega) hm₂_odd
  set p₃ := m₂.minFac
  set m₃ := m₂ / p₃
  have hp₂₃ : p₂ ≤ p₃ := hmin2 p₃ hp₃ (Nat.minFac_dvd m₂)
  by_cases hm₃1 : m₃ = 1
  · rw [hn_eq1, hm₁_eq, hm₂_eq, hm₃1, mul_one, ← mul_assoc]
    by_cases h12 : p₁ = p₂
    · by_cases h13 : p₁ = p₃
      · have : p₁ * p₂ * p₃ = p₁ ^ 3 := by rw [← h12, ← h13]; ring
        rw [this]; exact isDeficient_prime_pow hp₁
      · have : p₁ * p₂ * p₃ = p₁ ^ 2 * p₃ ^ 1 := by rw [← h12]; ring
        rw [this]; exact isDeficient_mul_odd_prime_pows hp₁ hp₃ hp₁3 (by omega)
    · by_cases h23 : p₂ = p₃
      · have : p₁ * p₂ * p₃ = p₁ ^ 1 * p₂ ^ 2 := by rw [← h23]; ring
        rw [this]; exact isDeficient_mul_odd_prime_pows hp₁ hp₂ hp₁3 (by omega)
      · exact isDeficient_three_distinct_odd_primes hp₁ hp₂ hp₃ hp₁3 (by omega) (by omega)
  obtain ⟨hp₄, hp₄3, hm₄_pos, _, hm₃_eq, hom4, _⟩ := peel_minFac_odd (by omega) hm₃_odd
  set p₄ := m₃.minFac
  set m₄ := m₃ / p₄
  have hp₃₄ : p₃ ≤ p₄ := hmin3 p₄ hp₄ (Nat.minFac_dvd m₃)
  have hom_m4 : omegaCount m₄ = 0 := by omega
  have hm₄1 : m₄ = 1 := (omegaCount_eq_zero_iff_eq_one hm₄_pos).mp hom_m4
  rw [hn_eq1, hm₁_eq, hm₂_eq, hm₃_eq, hm₄1, mul_one]
  by_cases h12 : p₁ = p₂
  · by_cases h13 : p₁ = p₃
    · by_cases h14 : p₁ = p₄
      · have : p₁ * (p₂ * (p₃ * p₄)) = p₁ ^ 4 := by rw [← h12, ← h13, ← h14]; ring
        rw [this]; exact isDeficient_prime_pow hp₁
      · have : p₁ * (p₂ * (p₃ * p₄)) = p₁ ^ 3 * p₄ ^ 1 := by rw [← h12, ← h13]; ring
        rw [this]; exact isDeficient_mul_odd_prime_pows hp₁ hp₄ hp₁3 (by omega)
    · by_cases h34 : p₃ = p₄
      · have : p₁ * (p₂ * (p₃ * p₄)) = p₁ ^ 2 * p₃ ^ 2 := by rw [← h12, ← h34]; ring
        rw [this]; exact isDeficient_mul_odd_prime_pows hp₁ hp₃ hp₁3 (by omega)
      · have : p₁ * (p₂ * (p₃ * p₄)) = p₁ ^ 2 * p₃ * p₄ := by rw [← h12]; ring
        rw [this]
        exact isDeficient_prime_sq_mul_two_odd_primes hp₁ hp₃ hp₄ hp₁3 hp₃3
          (by omega) (by omega) (by omega)
  · by_cases h23 : p₂ = p₃
    · by_cases h24 : p₂ = p₄
      · have : p₁ * (p₂ * (p₃ * p₄)) = p₁ ^ 1 * p₂ ^ 3 := by rw [← h23, ← h24]; ring
        rw [this]; exact isDeficient_mul_odd_prime_pows hp₁ hp₂ hp₁3 (by omega)
      · have : p₁ * (p₂ * (p₃ * p₄)) = p₂ ^ 2 * p₁ * p₄ := by rw [← h23]; ring
        rw [this]
        exact isDeficient_prime_sq_mul_two_odd_primes hp₂ hp₁ hp₄ hp₂3 hp₁3
          (by omega) (by omega) (by omega)
    · by_cases h34 : p₃ = p₄
      · have : p₁ * (p₂ * (p₃ * p₄)) = p₃ ^ 2 * p₁ * p₂ := by rw [← h34]; ring
        rw [this]
        exact isDeficient_prime_sq_mul_two_odd_primes hp₃ hp₁ hp₂ hp₃3 hp₁3
          (by omega) (by omega) (by omega)
      · have : p₁ * (p₂ * (p₃ * p₄)) = p₁ * p₂ * p₃ * p₄ := by ring
        rw [this]
        exact isDeficient_four_distinct_odd_primes hp₁ hp₂ hp₃ hp₄ hp₁3
          (by omega) (by omega) (by omega)

theorem five_le_omegaCount_of_odd_isAbundant {n : ℕ} (hodd : Odd n) (hab : IsAbundant n) :
    5 ≤ omegaCount n :=
  five_le_omegaCount_of_odd_not_deficient hab.1 hodd (le_of_lt hab.2)

/-! ## Squarefree Odd Abundant and Weird Prime-Count Bounds -/

theorem card_primeFactors_eq_omegaCount_of_squarefree {n : ℕ} (hsf : Squarefree n) :
    n.primeFactors.card = omegaCount n := by
  unfold omegaCount
  rw [← Nat.support_factorization]
  have heq : ∑ p ∈ n.factorization.support, n.factorization p =
      ∑ _p ∈ n.factorization.support, 1 := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpos : 1 ≤ n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    have hle1 : n.factorization p ≤ 1 := hsf.natFactorization_le_one p
    omega
  rw [heq]
  simp

theorem five_le_card_primeFactors_of_odd_squarefree_not_deficient {n : ℕ}
    (hn : 1 ≤ n) (hodd : Odd n) (hsf : Squarefree n) (hab : 2 * n ≤ divisorSum n) :
    5 ≤ n.primeFactors.card := by
  rw [card_primeFactors_eq_omegaCount_of_squarefree hsf]
  exact five_le_omegaCount_of_odd_not_deficient hn hodd hab

theorem five_le_card_primeFactors_of_odd_squarefree_isWeird {n : ℕ}
    (hodd : Odd n) (hsf : Squarefree n) (hw : IsWeird n) :
    5 ≤ n.primeFactors.card :=
  five_le_card_primeFactors_of_odd_squarefree_not_deficient hw.1.1 hodd hsf (le_of_lt hw.1.2)

private def oddPrimeGe5 : ℕ → ℕ
  | 0 => 5
  | 1 => 7
  | 2 => 11
  | 3 => 13
  | 4 => 17
  | 5 => 19
  | _ => 23

private def denomProdGe5 (i r : ℕ) : ℕ :=
  ∏ j ∈ Finset.range r, oddPrimeGe5 (i + j)

private def numerProdGe5 (i r : ℕ) : ℕ :=
  ∏ j ∈ Finset.range r, (oddPrimeGe5 (i + j) + 1)

private theorem oddPrimeGe5_step {i p : ℕ} (hi : i < 6) (hp : Nat.Prime p)
    (hlt : oddPrimeGe5 i < p) : oddPrimeGe5 (i + 1) ≤ p := by
  interval_cases i
  · exact next_odd_prime_ge_seven hp hlt
  · exact next_odd_prime_ge_eleven hp hlt
  · exact next_odd_prime_ge_thirteen hp hlt
  · exact next_odd_prime_ge_seventeen hp hlt
  · exact next_odd_prime_ge_nineteen hp hlt
  · exact next_odd_prime_ge_twentythree hp hlt

private theorem squarefree_divisorSum_prod_bound :
    ∀ (r i : ℕ), i + r ≤ 7 →
      ∀ {m : ℕ}, 1 ≤ m → Odd m → Squarefree m → omegaCount m = r →
        (∀ q : ℕ, Nat.Prime q → q ∣ m → oddPrimeGe5 i ≤ q) →
        divisorSum m * denomProdGe5 i r ≤ numerProdGe5 i r * m
  | 0, i, _, m, hm1, _, _, hom0, _ => by
    have hm_eq1 : m = 1 := (omegaCount_eq_zero_iff_eq_one hm1).mp hom0
    subst hm_eq1
    simp [denomProdGe5, numerProdGe5]
  | r + 1, i, hir, m, _hm1, hodd, hsf, hom, hge => by
    have hm2 : 2 ≤ m := by
      by_contra h1
      have hm_eq1 : m = 1 := by
        rcases hodd with ⟨k, rfl⟩
        omega
      rw [hm_eq1] at hom
      simp [omegaCount] at hom
    obtain ⟨hp, _, hm'_pos, hm'_odd, hm_eq, hom', hmin⟩ := peel_minFac_odd hm2 hodd
    set p := m.minFac
    set m' := m / p
    have hp_ge : oddPrimeGe5 i ≤ p := hge p hp (Nat.minFac_dvd m)
    have hnot_pm' : ¬ p ∣ m' := by
      rintro ⟨t, htm⟩
      exact hp.ne_one (Nat.isUnit_iff.mp (hsf p ⟨t, by rw [hm_eq, htm]; ring⟩))
    have hcop : Nat.Coprime p m' := hp.coprime_iff_not_dvd.mpr hnot_pm'
    have hsf' : Squarefree m' := hsf.squarefree_of_dvd ⟨p, by rw [hm_eq]; ring⟩
    have hge' : ∀ q : ℕ, Nat.Prime q → q ∣ m' → oddPrimeGe5 (i + 1) ≤ q := by
      intro q hq hqm'
      by_cases hr0 : r = 0
      · have hm'_eq1 : m' = 1 := (omegaCount_eq_zero_iff_eq_one hm'_pos).mp (by omega)
        rw [hm'_eq1] at hqm'
        exact False.elim (hq.not_dvd_one hqm')
      · have hp_lt_q : p < q :=
          lt_of_le_of_ne (hmin q hq hqm') (fun e => hnot_pm' (e ▸ hqm'))
        exact oddPrimeGe5_step (by omega) hq (lt_of_le_of_lt hp_ge hp_lt_q)
    have hih := squarefree_divisorSum_prod_bound r (i + 1) (by omega)
      hm'_pos hm'_odd hsf' (by omega) hge'
    have hD : denomProdGe5 i (r + 1) = oddPrimeGe5 i * denomProdGe5 (i + 1) r := by
      dsimp [denomProdGe5]
      rw [Finset.prod_range_succ']
      have hc : ∏ k ∈ Finset.range r, oddPrimeGe5 (i + (k + 1)) =
          ∏ k ∈ Finset.range r, oddPrimeGe5 (i + 1 + k) :=
        Finset.prod_congr rfl fun k _ => by congr 1; omega
      rw [hc, mul_comm]
      simp only [Nat.add_zero]
    have hN : numerProdGe5 i (r + 1) = (oddPrimeGe5 i + 1) * numerProdGe5 (i + 1) r := by
      dsimp [numerProdGe5]
      rw [Finset.prod_range_succ']
      have hc : ∏ k ∈ Finset.range r, (oddPrimeGe5 (i + (k + 1)) + 1) =
          ∏ k ∈ Finset.range r, (oddPrimeGe5 (i + 1 + k) + 1) :=
        Finset.prod_congr rfl fun k _ => by congr 2; omega
      rw [hc, mul_comm]
      simp only [Nat.add_zero]
    rw [hm_eq, divisorSum_mul_of_coprime hcop, divisorSum_prime hp, hD, hN]
    have hp_ineq : (p + 1) * oddPrimeGe5 i ≤ (oddPrimeGe5 i + 1) * p := by
      have : (p + 1) * oddPrimeGe5 i + p = (oddPrimeGe5 i + 1) * p + oddPrimeGe5 i := by ring
      omega
    calc
      ((p + 1) * divisorSum m') * (oddPrimeGe5 i * denomProdGe5 (i + 1) r)
          = ((p + 1) * oddPrimeGe5 i) * (divisorSum m' * denomProdGe5 (i + 1) r) := by ring
      _ ≤ ((oddPrimeGe5 i + 1) * p) * (numerProdGe5 (i + 1) r * m') := Nat.mul_le_mul hp_ineq hih
      _ = ((oddPrimeGe5 i + 1) * numerProdGe5 (i + 1) r) * (p * m') := by ring

/-- **Unconditional `8 ≤ ω(n)` Bound for Odd Squarefree Non-Deficient Integers Not Divisible by `3`**:
Every odd squarefree integer `n ≥ 1` with `¬ 3 ∣ n` and `2 * n ≤ divisorSum n` has at least `8`
distinct prime factors (`3981312 < 4056234`). -/
theorem eight_le_card_primeFactors_of_odd_squarefree_not_three_dvd {n : ℕ}
    (hn : 1 ≤ n) (hodd : Odd n) (hsf : Squarefree n) (hnot3 : ¬ 3 ∣ n)
    (hab : 2 * n ≤ divisorSum n) :
    8 ≤ n.primeFactors.card := by
  rw [card_primeFactors_eq_omegaCount_of_squarefree hsf]
  by_contra hlt8
  have hr : omegaCount n ≤ 7 := by omega
  set r := omegaCount n
  have hge5 : ∀ q : ℕ, Nat.Prime q → q ∣ n → oddPrimeGe5 0 ≤ q := by
    intro q hq hqn
    have hq_ne2 : q ≠ 2 := fun e =>
      (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (e ▸ hqn))
    have hq_ne3 : q ≠ 3 := fun e => hnot3 (e ▸ hqn)
    have hq_gt3 : 3 < q := by have := hq.two_le; omega
    exact next_odd_prime_ge_five hq hq_gt3
  have hbd := squarefree_divisorSum_prod_bound r 0 (by omega) hn hodd hsf rfl hge5
  have hstrict : numerProdGe5 0 r < 2 * denomProdGe5 0 r := by
    interval_cases r <;> decide
  have hmul : (2 * denomProdGe5 0 r) * n ≤ numerProdGe5 0 r * n := by
    calc (2 * denomProdGe5 0 r) * n
        = (2 * n) * denomProdGe5 0 r := by ring
      _ ≤ divisorSum n * denomProdGe5 0 r := Nat.mul_le_mul_right _ hab
      _ ≤ numerProdGe5 0 r * n := hbd
  have := Nat.le_of_mul_le_mul_right hmul (by omega : 0 < n)
  omega

/-! ## Complete `Ω(n) = 5` Odd Semiperfectness and `6 ≤ Ω(n)` for Odd Weird Numbers -/

private def allPow2Odd (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, i => f i
  | d + 1, lo => allPow2Odd f d lo && allPow2Odd f d (lo + 2 ^ d)

private theorem allPow2Odd_sound (f : ℕ → Bool) :
    ∀ (d lo i : ℕ), allPow2Odd f d lo = true → lo ≤ i → i < lo + 2 ^ d → f i = true
  | 0, lo, i, h, hlo, hhi => by
    have hi : i = lo := by simp at hhi; omega
    subst hi
    exact h
  | d + 1, lo, i, h, hlo, hhi => by
    simp only [allPow2Odd, Bool.and_eq_true] at h
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    by_cases hlt : i < lo + 2 ^ d
    · exact allPow2Odd_sound f d lo i h.1 hlo hlt
    · exact allPow2Odd_sound f d (lo + 2 ^ d) i h.2 (by omega) (by omega)

private def insertDesc (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if y ≤ x then x :: y :: ys else y :: insertDesc x ys

private def sortDesc : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertDesc x (sortDesc xs)

private def smallPrimes19 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19]

private def hasSmallFactor19 (x : ℕ) : Bool :=
  smallPrimes19.any (fun f => decide (2 ≤ f ∧ f < x ∧ f ∣ x))

private theorem not_prime_of_hasSmallFactor19 {x : ℕ} (h : hasSmallFactor19 x = true) :
    ¬ Nat.Prime x := by
  unfold hasSmallFactor19 at h
  rcases List.any_eq_true.mp h with ⟨f, _, hf⟩
  rcases of_decide_eq_true hf with ⟨hf2, hflt, hfdvd⟩
  intro hpx
  rcases hpx.eq_one_or_self_of_dvd f hfdvd with rfl | rfl <;> omega

private def findSubsetSum : List ℕ → ℕ → Option (List ℕ)
  | _, 0 => some []
  | [], _ + 1 => none
  | d :: ds, target + 1 =>
    if d ≤ target + 1 then
      match findSubsetSum ds (target + 1 - d) with
      | some res => some (d :: res)
      | none => findSubsetSum ds (target + 1)
    else
      findSubsetSum ds (target + 1)

private def checkVerifiedSubsetSum (n target : ℕ) (candidates : List ℕ) : Bool :=
  match findSubsetSum candidates target with
  | none => false
  | some res =>
    decide res.Nodup && res.all (fun d => decide (d ∣ n ∧ d < n)) && (res.sum == target)

private theorem isSemiperfect_of_checkVerifiedSubsetSum {n : ℕ}
    (hn : 1 ≤ n) (hab : 2 * n ≤ divisorSum n) (candidates : List ℕ)
    (hchk : checkVerifiedSubsetSum n (divisorSum n - 2 * n) candidates = true) :
    IsSemiperfect n := by
  unfold checkVerifiedSubsetSum at hchk
  cases hf : findSubsetSum candidates (divisorSum n - 2 * n) with
  | none => simp [hf] at hchk
  | some res =>
    simp only [hf, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨hnodup, hall⟩, hsum⟩
    rw [isSemiperfect_iff_subsetSum_abundance hn hab]
    refine ⟨res.toFinset, ?_, ?_⟩
    · intro d hd
      have hmem : d ∈ res := List.mem_toFinset.mp hd
      have hprop := of_decide_eq_true (List.all_eq_true.mp hall d hmem)
      exact Nat.mem_properDivisors.mpr hprop
    · have hid := List.sum_toFinset (fun d => d) hnodup
      simp only [List.map_id'] at hid
      rw [hid]
      exact hsum

/-! ### Shape C & D (`ω(n) = 3`, `Ω(n) = 5`): Only `945`, `1575`, and `2205` -/

private theorem isSemiperfect_945 : IsSemiperfect 945 := by
  have hn : (1 : ℕ) ≤ 945 := by decide
  have hsig : divisorSum 945 = 1920 := by
    have : (945 : ℕ) = 3 ^ 3 * 5 * 7 := by norm_num
    rw [this,
      divisorSum_mul_of_coprime (by decide : Nat.Coprime (3 ^ 3 * 5) 7),
      divisorSum_mul_of_coprime (by decide : Nat.Coprime (3 ^ 3) 5),
      divisorSum_prime_cube (by decide), divisorSum_prime (by decide), divisorSum_prime (by decide)]
    norm_num
  refine isSemiperfect_of_checkVerifiedSubsetSum hn (by omega) [15, 9, 5, 1] ?_
  rw [hsig]
  decide

private theorem isSemiperfect_1575 : IsSemiperfect 1575 := by
  have hn : (1 : ℕ) ≤ 1575 := by decide
  have hsig : divisorSum 1575 = 3224 := by
    have : (1575 : ℕ) = 3 ^ 2 * 5 ^ 2 * 7 := by norm_num
    rw [this,
      divisorSum_mul_of_coprime (by decide : Nat.Coprime (3 ^ 2 * 5 ^ 2) 7),
      divisorSum_mul_of_coprime (by decide : Nat.Coprime (3 ^ 2) (5 ^ 2)),
      divisorSum_prime_sq (by decide), divisorSum_prime_sq (by decide), divisorSum_prime (by decide)]
    norm_num
  refine isSemiperfect_of_checkVerifiedSubsetSum hn (by omega) [45, 21, 7, 1] ?_
  rw [hsig]
  decide

private theorem isSemiperfect_2205 : IsSemiperfect 2205 := by
  have hn : (1 : ℕ) ≤ 2205 := by decide
  have hsig : divisorSum 2205 = 4446 := by
    have : (2205 : ℕ) = 3 ^ 2 * 5 * 7 ^ 2 := by norm_num
    rw [this,
      divisorSum_mul_of_coprime (by decide : Nat.Coprime (3 ^ 2 * 5) (7 ^ 2)),
      divisorSum_mul_of_coprime (by decide : Nat.Coprime (3 ^ 2) 5),
      divisorSum_prime_sq (by decide), divisorSum_prime (by decide), divisorSum_prime_sq (by decide)]
    norm_num
  refine isSemiperfect_of_checkVerifiedSubsetSum hn (by omega) [21, 9, 5, 1] ?_
  rw [hsig]
  decide

private theorem isSemiperfect_omega5_three_primes {u v w a b c : ℕ}
    (hu : Nat.Prime u) (hv : Nat.Prime v) (hw : Nat.Prime w)
    (hu3 : 3 ≤ u) (huv : u < v) (hvw : v < w)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hsum : a + b + c = 5)
    (hab : 2 * (u ^ a * v ^ b * w ^ c) ≤ divisorSum (u ^ a * v ^ b * w ^ c)) :
    IsSemiperfect (u ^ a * v ^ b * w ^ c) := by
  obtain ⟨rfl, rfl, hw_cases⟩ :=
    odd_not_deficient_three_prime_support hu hv hw hu3 huv hvw ha hb hc hab
  have hcop35 : Nat.Coprime (3 ^ a) (5 ^ b) :=
    ((by decide : Nat.Coprime 3 5).pow_left a).pow_right b
  have hcop3w : Nat.Coprime (3 ^ a) (w ^ c) :=
    (((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr fun h => by
      rcases hw_cases with rfl | rfl | rfl <;> revert h <;> decide).pow_left a).pow_right c
  have hcop5w : Nat.Coprime (5 ^ b) (w ^ c) :=
    (((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr fun h => by
      rcases hw_cases with rfl | rfl | rfl <;> revert h <;> decide).pow_left b).pow_right c
  rw [divisorSum_mul_of_coprime (hcop3w.mul_left hcop5w), divisorSum_mul_of_coprime hcop35] at hab
  have ha_le : a ≤ 3 := by omega
  have hb_le : b ≤ 3 := by omega
  have hc_le : c ≤ 3 := by omega
  interval_cases a <;> interval_cases b <;> interval_cases c
  all_goals try omega
  all_goals (
    rcases hw_cases with rfl | rfl | rfl <;> (
      simp only [divisorSum_prime_pow (by decide : Nat.Prime 3),
        divisorSum_prime_pow (by decide : Nat.Prime 5),
        divisorSum_prime_pow (by decide : Nat.Prime 7),
        divisorSum_prime_pow (by decide : Nat.Prime 11),
        divisorSum_prime_pow (by decide : Nat.Prime 13),
        Finset.sum_range_succ, Finset.sum_range_zero] at hab
      try omega
      try (simpa using isSemiperfect_945)
      try (simpa using isSemiperfect_1575)
      try (simpa using isSemiperfect_2205)
    )
  )

/-! ### Shape B (`ω(n) = 4`, `Ω(n) = 5`): 31 Numbers Checked Purely in the Kernel -/

private def shapeBDivsDesc (w z sqIdx : ℕ) : List ℕ :=
  let e0 := if sqIdx == 0 then 2 else 1
  let e1 := if sqIdx == 1 then 2 else 1
  let e2 := if sqIdx == 2 then 2 else 1
  let e3 := if sqIdx == 3 then 2 else 1
  let n := 3 ^ e0 * 5 ^ e1 * w ^ e2 * z ^ e3
  let raw := (List.range (e0 + 1)).flatMap fun i0 =>
    (List.range (e1 + 1)).flatMap fun i1 =>
      (List.range (e2 + 1)).flatMap fun i2 =>
        (List.range (e3 + 1)).filterMap fun i3 =>
          let d := 3 ^ i0 * 5 ^ i1 * w ^ i2 * z ^ i3
          if d < n then some d else none
  sortDesc raw

private def checkShapeBEntry (w z sqIdx : ℕ) : Bool :=
  if hasSmallFactor19 z then true
  else
    let n :=
      if sqIdx == 0 then 3 ^ 2 * 5 * w * z
      else if sqIdx == 1 then 3 * 5 ^ 2 * w * z
      else if sqIdx == 2 then 3 * 5 * w ^ 2 * z
      else 3 * 5 * w * z ^ 2
    let sig :=
      if sqIdx == 0 then 13 * 6 * (w + 1) * (z + 1)
      else if sqIdx == 1 then 4 * 31 * (w + 1) * (z + 1)
      else if sqIdx == 2 then 4 * 6 * (1 + w + w ^ 2) * (z + 1)
      else 4 * 6 * (w + 1) * (1 + z + z ^ 2)
    if !(2 * n ≤ sig) then true
    else checkVerifiedSubsetSum n (sig - 2 * n) (shapeBDivsDesc w z sqIdx)

private def checkAllShapeB : Bool :=
  ([7, 11, 13] : List ℕ).all fun w =>
    allPow2Odd (fun z =>
      if !(w < z && z < 105 && z % 2 == 1) then true
      else ([0, 1, 2, 3] : List ℕ).all fun sqIdx =>
        checkShapeBEntry w z sqIdx) 7 0

private theorem checkAllShapeB_true : checkAllShapeB = true := by decide

private theorem isSemiperfect_omega5_shapeB {u v w z : ℕ}
    (hu : Nat.Prime u) (hv : Nat.Prime v) (hw : Nat.Prime w) (hz : Nat.Prime z)
    (hu3 : 3 ≤ u) (huv : u < v) (hvw : v < w) (hwz : w < z)
    {n : ℕ}
    (hshape : n = u ^ 2 * v * w * z ∨ n = u * v ^ 2 * w * z ∨
              n = u * v * w ^ 2 * z ∨ n = u * v * w * z ^ 2)
    (hab : 2 * n ≤ divisorSum n) :
    IsSemiperfect n := by
  have hv3 : 3 ≤ v := by omega
  have hw3 : 3 ≤ w := by omega
  have hz3 : 3 ≤ z := by omega
  have hc_uv : Nat.Coprime u v :=
    hu.coprime_iff_not_dvd.mpr fun h => by
      rcases hv.eq_one_or_self_of_dvd u h with h1 | h2; exact hu.ne_one h1; omega
  have hc_uw : Nat.Coprime u w :=
    hu.coprime_iff_not_dvd.mpr fun h => by
      rcases hw.eq_one_or_self_of_dvd u h with h1 | h2; exact hu.ne_one h1; omega
  have hc_uz : Nat.Coprime u z :=
    hu.coprime_iff_not_dvd.mpr fun h => by
      rcases hz.eq_one_or_self_of_dvd u h with h1 | h2; exact hu.ne_one h1; omega
  have hc_vw : Nat.Coprime v w :=
    hv.coprime_iff_not_dvd.mpr fun h => by
      rcases hw.eq_one_or_self_of_dvd v h with h1 | h2; exact hv.ne_one h1; omega
  have hc_vz : Nat.Coprime v z :=
    hv.coprime_iff_not_dvd.mpr fun h => by
      rcases hz.eq_one_or_self_of_dvd v h with h1 | h2; exact hv.ne_one h1; omega
  have hc_wz : Nat.Coprime w z :=
    hw.coprime_iff_not_dvd.mpr fun h => by
      rcases hz.eq_one_or_self_of_dvd w h with h1 | h2; exact hw.ne_one h1; omega
  have h24 : 24 * (u * v * w * z) ≤ 13 * ((u + 1) * (v + 1) * (w + 1) * (z + 1)) := by
    rcases hshape with rfl | rfl | rfl | rfl
    · have hs : divisorSum (u ^ 2 * v * w * z) = (1 + u + u ^ 2) * (v + 1) * (w + 1) * (z + 1) := by
        rw [divisorSum_mul_of_coprime (((hc_uz.pow_left 2).mul_left hc_vz).mul_left hc_wz),
          divisorSum_mul_of_coprime ((hc_uw.pow_left 2).mul_left hc_vw),
          divisorSum_mul_of_coprime (hc_uv.pow_left 2),
          divisorSum_prime_sq hu, divisorSum_prime hv, divisorSum_prime hw, divisorSum_prime hz]
      rw [hs] at hab
      have h12 := twelve_mul_one_add_sq_le hu3
      have h1 := Nat.mul_le_mul_left 12 hab
      have h2 := Nat.mul_le_mul_right ((v + 1) * (w + 1) * (z + 1)) h12
      have h3 : (24 * (u * v * w * z)) * u ≤ (13 * ((u + 1) * (v + 1) * (w + 1) * (z + 1))) * u := by
        calc (24 * (u * v * w * z)) * u = 12 * (2 * (u ^ 2 * v * w * z)) := by ring
          _ ≤ 12 * ((1 + u + u ^ 2) * (v + 1) * (w + 1) * (z + 1)) := h1
          _ = (12 * (1 + u + u ^ 2)) * ((v + 1) * (w + 1) * (z + 1)) := by ring
          _ ≤ (13 * u * (u + 1)) * ((v + 1) * (w + 1) * (z + 1)) := h2
          _ = (13 * ((u + 1) * (v + 1) * (w + 1) * (z + 1))) * u := by ring
      exact Nat.le_of_mul_le_mul_right h3 hu.pos
    · have hs : divisorSum (u * v ^ 2 * w * z) = (u + 1) * (1 + v + v ^ 2) * (w + 1) * (z + 1) := by
        rw [divisorSum_mul_of_coprime ((hc_uz.mul_left (hc_vz.pow_left 2)).mul_left hc_wz),
          divisorSum_mul_of_coprime (hc_uw.mul_left (hc_vw.pow_left 2)),
          divisorSum_mul_of_coprime (hc_uv.pow_right 2),
          divisorSum_prime hu, divisorSum_prime_sq hv, divisorSum_prime hw, divisorSum_prime hz]
      rw [hs] at hab
      have h12 := twelve_mul_one_add_sq_le hv3
      have h1 := Nat.mul_le_mul_left 12 hab
      have h2 := Nat.mul_le_mul_right ((u + 1) * (w + 1) * (z + 1)) h12
      have h3 : (24 * (u * v * w * z)) * v ≤ (13 * ((u + 1) * (v + 1) * (w + 1) * (z + 1))) * v := by
        calc (24 * (u * v * w * z)) * v = 12 * (2 * (u * v ^ 2 * w * z)) := by ring
          _ ≤ 12 * ((u + 1) * (1 + v + v ^ 2) * (w + 1) * (z + 1)) := h1
          _ = (12 * (1 + v + v ^ 2)) * ((u + 1) * (w + 1) * (z + 1)) := by ring
          _ ≤ (13 * v * (v + 1)) * ((u + 1) * (w + 1) * (z + 1)) := h2
          _ = (13 * ((u + 1) * (v + 1) * (w + 1) * (z + 1))) * v := by ring
      exact Nat.le_of_mul_le_mul_right h3 hv.pos
    · have hs : divisorSum (u * v * w ^ 2 * z) = (u + 1) * (v + 1) * (1 + w + w ^ 2) * (z + 1) := by
        rw [divisorSum_mul_of_coprime ((hc_uz.mul_left hc_vz).mul_left (hc_wz.pow_left 2)),
          divisorSum_mul_of_coprime ((hc_uw.pow_right 2).mul_left (hc_vw.pow_right 2)),
          divisorSum_mul_of_coprime hc_uv,
          divisorSum_prime hu, divisorSum_prime hv, divisorSum_prime_sq hw, divisorSum_prime hz]
      rw [hs] at hab
      have h12 := twelve_mul_one_add_sq_le hw3
      have h1 := Nat.mul_le_mul_left 12 hab
      have h2 := Nat.mul_le_mul_right ((u + 1) * (v + 1) * (z + 1)) h12
      have h3 : (24 * (u * v * w * z)) * w ≤ (13 * ((u + 1) * (v + 1) * (w + 1) * (z + 1))) * w := by
        calc (24 * (u * v * w * z)) * w = 12 * (2 * (u * v * w ^ 2 * z)) := by ring
          _ ≤ 12 * ((u + 1) * (v + 1) * (1 + w + w ^ 2) * (z + 1)) := h1
          _ = (12 * (1 + w + w ^ 2)) * ((u + 1) * (v + 1) * (z + 1)) := by ring
          _ ≤ (13 * w * (w + 1)) * ((u + 1) * (v + 1) * (z + 1)) := h2
          _ = (13 * ((u + 1) * (v + 1) * (w + 1) * (z + 1))) * w := by ring
      exact Nat.le_of_mul_le_mul_right h3 hw.pos
    · have hs : divisorSum (u * v * w * z ^ 2) = (u + 1) * (v + 1) * (w + 1) * (1 + z + z ^ 2) := by
        rw [divisorSum_mul_of_coprime (((hc_uz.pow_right 2).mul_left (hc_vz.pow_right 2)).mul_left (hc_wz.pow_right 2)),
          divisorSum_mul_of_coprime (hc_uw.mul_left hc_vw),
          divisorSum_mul_of_coprime hc_uv,
          divisorSum_prime hu, divisorSum_prime hv, divisorSum_prime hw, divisorSum_prime_sq hz]
      rw [hs] at hab
      have h12 := twelve_mul_one_add_sq_le hz3
      have h1 := Nat.mul_le_mul_left 12 hab
      have h2 := Nat.mul_le_mul_right ((u + 1) * (v + 1) * (w + 1)) h12
      have h3 : (24 * (u * v * w * z)) * z ≤ (13 * ((u + 1) * (v + 1) * (w + 1) * (z + 1))) * z := by
        calc (24 * (u * v * w * z)) * z = 12 * (2 * (u * v * w * z ^ 2)) := by ring
          _ ≤ 12 * ((u + 1) * (v + 1) * (w + 1) * (1 + z + z ^ 2)) := h1
          _ = (12 * (1 + z + z ^ 2)) * ((u + 1) * (v + 1) * (w + 1)) := by ring
          _ ≤ (13 * z * (z + 1)) * ((u + 1) * (v + 1) * (w + 1)) := h2
          _ = (13 * ((u + 1) * (v + 1) * (w + 1) * (z + 1))) * z := by ring
      exact Nat.le_of_mul_le_mul_right h3 hz.pos
  have hu_eq : u = 3 := by
    by_contra hu_ne
    have hu5 : 5 ≤ u := next_odd_prime_ge_five hu (by omega)
    have hv7 : 7 ≤ v := next_odd_prime_ge_seven hv (lt_of_le_of_lt hu5 huv)
    have hw11 : 11 ≤ w := next_odd_prime_ge_eleven hw (lt_of_le_of_lt hv7 hvw)
    have hz13 : 13 ≤ z := next_odd_prime_ge_thirteen hz (lt_of_le_of_lt hw11 hwz)
    have h1 : (u + 1) * 5 ≤ 6 * u := by omega
    have h2 : (v + 1) * 7 ≤ 8 * v := by omega
    have h3 : (w + 1) * 11 ≤ 12 * w := by omega
    have h4 : (z + 1) * 13 ≤ 14 * z := by omega
    have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
    have hL : (((u + 1) * 5) * ((v + 1) * 7) * ((w + 1) * 11)) * ((z + 1) * 13) =
        5005 * ((u + 1) * (v + 1) * (w + 1) * (z + 1)) := by ring
    have hR : ((6 * u) * (8 * v) * (12 * w)) * (14 * z) = 8064 * (u * v * w * z) := by ring
    rw [hL, hR] at hm
    have hpos : 1 ≤ u * v * w * z :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hu.pos hv.pos) hw.pos) hz.pos
    linarith
  subst hu_eq
  have hv5 : 5 ≤ v := next_odd_prime_ge_five hv huv
  have hv_eq : v = 5 := by
    by_contra hv_ne
    have hv7 : 7 ≤ v := next_odd_prime_ge_seven hv (by omega)
    have hw11 : 11 ≤ w := next_odd_prime_ge_eleven hw (lt_of_le_of_lt hv7 hvw)
    have hz13 : 13 ≤ z := next_odd_prime_ge_thirteen hz (lt_of_le_of_lt hw11 hwz)
    have h2 : (v + 1) * 7 ≤ 8 * v := by omega
    have h3 : (w + 1) * 11 ≤ 12 * w := by omega
    have h4 : (z + 1) * 13 ≤ 14 * z := by omega
    have hm := Nat.mul_le_mul (Nat.mul_le_mul h2 h3) h4
    have hL : ((v + 1) * 7) * ((w + 1) * 11) * ((z + 1) * 13) =
        1001 * ((v + 1) * (w + 1) * (z + 1)) := by ring
    have hR : (8 * v) * (12 * w) * (14 * z) = 1344 * (v * w * z) := by ring
    rw [hL, hR] at hm
    have h24' : 72 * (v * w * z) ≤ 52 * ((v + 1) * (w + 1) * (z + 1)) := by
      have h1 : 24 * (3 * v * w * z) = 72 * (v * w * z) := by ring
      have h2' : 13 * ((3 + 1) * (v + 1) * (w + 1) * (z + 1)) =
          52 * ((v + 1) * (w + 1) * (z + 1)) := by ring
      omega
    have hpos : 1 ≤ v * w * z := Nat.mul_pos (Nat.mul_pos hv.pos hw.pos) hz.pos
    linarith
  subst hv_eq
  have hw7 : 7 ≤ w := next_odd_prime_ge_seven hw hvw
  have h15_13 : 15 * (w * z) ≤ 13 * ((w + 1) * (z + 1)) := by
    have h1 : 24 * (3 * 5 * w * z) = 24 * (15 * (w * z)) := by ring
    have h2' : 13 * ((3 + 1) * (5 + 1) * (w + 1) * (z + 1)) =
        24 * (13 * ((w + 1) * (z + 1))) := by ring
    omega
  have hw_le13 : w ≤ 13 := by
    by_contra hw_gt
    have hw17 : 17 ≤ w := next_odd_prime_ge_seventeen hw (by omega)
    have hz19 : 19 ≤ z := next_odd_prime_ge_nineteen hz (lt_of_le_of_lt hw17 hwz)
    have h3 : (w + 1) * 17 ≤ 18 * w := by omega
    have h4 : (z + 1) * 19 ≤ 20 * z := by omega
    have hm := Nat.mul_le_mul h3 h4
    have hL : ((w + 1) * 17) * ((z + 1) * 19) = 323 * ((w + 1) * (z + 1)) := by ring
    have hR : (18 * w) * (20 * z) = 360 * (w * z) := by ring
    rw [hL, hR] at hm
    have hpos : 1 ≤ w * z := Nat.mul_pos hw.pos hz.pos
    linarith
  have hw_mem : w ∈ ([7, 11, 13] : List ℕ) := by
    have h8 : w ≠ 8 := fun e => (by decide : ¬ Nat.Prime 8) (e ▸ hw)
    have h9 : w ≠ 9 := fun e => (by decide : ¬ Nat.Prime 9) (e ▸ hw)
    have h10 : w ≠ 10 := fun e => (by decide : ¬ Nat.Prime 10) (e ▸ hw)
    have h12 : w ≠ 12 := fun e => (by decide : ¬ Nat.Prime 12) (e ▸ hw)
    have : w = 7 ∨ w = 11 ∨ w = 13 := by omega
    rcases this with rfl | rfl | rfl <;> simp
  have hz_le104 : z < 105 := by
    have h3 : (w + 1) * 7 ≤ 8 * w := by omega
    have h3z := Nat.mul_le_mul_right (z + 1) h3
    have hL : ((w + 1) * 7) * (z + 1) = 7 * ((w + 1) * (z + 1)) := by ring
    have hR : (8 * w) * (z + 1) = 8 * (w * z) + 8 * w := by ring
    rw [hL, hR] at h3z
    have hwz_le : w * z ≤ w * 104 := by
      have : w * z ≤ 104 * w := by linarith
      simpa [mul_comm] using this
    have hz104 : z ≤ 104 := Nat.le_of_mul_le_mul_left hwz_le hw.pos
    omega
  have hz_mod : z % 2 = 1 := Nat.odd_iff.mp (hz.odd_of_ne_two (by omega))
  have hfz : hasSmallFactor19 z = false :=
    Bool.eq_false_iff.mpr fun h => not_prime_of_hasSmallFactor19 h hz
  have hall_w := List.all_eq_true.mp checkAllShapeB_true w hw_mem
  have hall_z := allPow2Odd_sound
    (fun z' =>
      if !(w < z' && z' < 105 && z' % 2 == 1) then true
      else ([0, 1, 2, 3] : List ℕ).all fun sqIdx => checkShapeBEntry w z' sqIdx)
    7 0 z hall_w (Nat.zero_le z) (by norm_num; omega)
  have hz_cond : (!(decide (w < z) && decide (z < 105) && (z % 2 == 1))) = false := by
    simp [hwz, hz_le104, hz_mod]
  simp only [hz_cond, Bool.false_eq_true, ↓reduceIte] at hall_z
  have hall_sq := List.all_eq_true.mp hall_z
  rcases hshape with rfl | rfl | rfl | rfl
  · have h0 := hall_sq 0 (by simp)
    unfold checkShapeBEntry at h0
    have hs : divisorSum (3 ^ 2 * 5 * w * z) = 13 * 6 * (w + 1) * (z + 1) := by
      rw [divisorSum_mul_of_coprime (((hc_uz.pow_left 2).mul_left hc_vz).mul_left hc_wz),
        divisorSum_mul_of_coprime ((hc_uw.pow_left 2).mul_left hc_vw),
        divisorSum_mul_of_coprime (hc_uv.pow_left 2),
        divisorSum_prime_sq hu, divisorSum_prime hv, divisorSum_prime hw, divisorSum_prime hz]
      norm_num
    simp only [hfz, Bool.false_eq_true, ↓reduceIte] at h0
    change (if !(2 * (3 ^ 2 * 5 * w * z) ≤ 13 * 6 * (w + 1) * (z + 1)) then true
      else checkVerifiedSubsetSum (3 ^ 2 * 5 * w * z)
        (13 * 6 * (w + 1) * (z + 1) - 2 * (3 ^ 2 * 5 * w * z)) (shapeBDivsDesc w z 0)) = true at h0
    rw [← hs] at h0
    have hnc : (!(decide (2 * (3 ^ 2 * 5 * w * z) ≤ divisorSum (3 ^ 2 * 5 * w * z)))) = false := by
      rw [decide_eq_true hab]; rfl
    simp only [hnc, Bool.false_eq_true, ↓reduceIte] at h0
    exact isSemiperfect_of_checkVerifiedSubsetSum
      (Nat.mul_pos (Nat.mul_pos (by decide) hw.pos) hz.pos) hab _ h0
  · have h1 := hall_sq 1 (by simp)
    unfold checkShapeBEntry at h1
    have hs : divisorSum (3 * 5 ^ 2 * w * z) = 4 * 31 * (w + 1) * (z + 1) := by
      rw [divisorSum_mul_of_coprime ((hc_uz.mul_left (hc_vz.pow_left 2)).mul_left hc_wz),
        divisorSum_mul_of_coprime (hc_uw.mul_left (hc_vw.pow_left 2)),
        divisorSum_mul_of_coprime (hc_uv.pow_right 2),
        divisorSum_prime hu, divisorSum_prime_sq hv, divisorSum_prime hw, divisorSum_prime hz]
      norm_num
    simp only [hfz, Bool.false_eq_true, ↓reduceIte] at h1
    change (if !(2 * (3 * 5 ^ 2 * w * z) ≤ 4 * 31 * (w + 1) * (z + 1)) then true
      else checkVerifiedSubsetSum (3 * 5 ^ 2 * w * z)
        (4 * 31 * (w + 1) * (z + 1) - 2 * (3 * 5 ^ 2 * w * z)) (shapeBDivsDesc w z 1)) = true at h1
    rw [← hs] at h1
    have hnc : (!(decide (2 * (3 * 5 ^ 2 * w * z) ≤ divisorSum (3 * 5 ^ 2 * w * z)))) = false := by
      rw [decide_eq_true hab]; rfl
    simp only [hnc, Bool.false_eq_true, ↓reduceIte] at h1
    exact isSemiperfect_of_checkVerifiedSubsetSum
      (Nat.mul_pos (Nat.mul_pos (by decide) hw.pos) hz.pos) hab _ h1
  · have h2 := hall_sq 2 (by simp)
    unfold checkShapeBEntry at h2
    have hs : divisorSum (3 * 5 * w ^ 2 * z) = 4 * 6 * (1 + w + w ^ 2) * (z + 1) := by
      rw [divisorSum_mul_of_coprime ((hc_uz.mul_left hc_vz).mul_left (hc_wz.pow_left 2)),
        divisorSum_mul_of_coprime ((hc_uw.pow_right 2).mul_left (hc_vw.pow_right 2)),
        divisorSum_mul_of_coprime hc_uv,
        divisorSum_prime hu, divisorSum_prime hv, divisorSum_prime_sq hw, divisorSum_prime hz]
    simp only [hfz, Bool.false_eq_true, ↓reduceIte] at h2
    change (if !(2 * (3 * 5 * w ^ 2 * z) ≤ 4 * 6 * (1 + w + w ^ 2) * (z + 1)) then true
      else checkVerifiedSubsetSum (3 * 5 * w ^ 2 * z)
        (4 * 6 * (1 + w + w ^ 2) * (z + 1) - 2 * (3 * 5 * w ^ 2 * z)) (shapeBDivsDesc w z 2)) = true at h2
    rw [← hs] at h2
    have hnc : (!(decide (2 * (3 * 5 * w ^ 2 * z) ≤ divisorSum (3 * 5 * w ^ 2 * z)))) = false := by
      rw [decide_eq_true hab]; rfl
    simp only [hnc, Bool.false_eq_true, ↓reduceIte] at h2
    exact isSemiperfect_of_checkVerifiedSubsetSum
      (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hw.pos 2)) hz.pos) hab _ h2
  · have h3 := hall_sq 3 (by simp)
    unfold checkShapeBEntry at h3
    have hs : divisorSum (3 * 5 * w * z ^ 2) = 4 * 6 * (w + 1) * (1 + z + z ^ 2) := by
      rw [divisorSum_mul_of_coprime (((hc_uz.pow_right 2).mul_left (hc_vz.pow_right 2)).mul_left (hc_wz.pow_right 2)),
        divisorSum_mul_of_coprime (hc_uw.mul_left hc_vw),
        divisorSum_mul_of_coprime hc_uv,
        divisorSum_prime hu, divisorSum_prime hv, divisorSum_prime hw, divisorSum_prime_sq hz]
    simp only [hfz, Bool.false_eq_true, ↓reduceIte] at h3
    change (if !(2 * (3 * 5 * w * z ^ 2) ≤ 4 * 6 * (w + 1) * (1 + z + z ^ 2)) then true
      else checkVerifiedSubsetSum (3 * 5 * w * z ^ 2)
        (4 * 6 * (w + 1) * (1 + z + z ^ 2) - 2 * (3 * 5 * w * z ^ 2)) (shapeBDivsDesc w z 3)) = true at h3
    rw [← hs] at h3
    have hnc : (!(decide (2 * (3 * 5 * w * z ^ 2) ≤ divisorSum (3 * 5 * w * z ^ 2)))) = false := by
      rw [decide_eq_true hab]; rfl
    simp only [hnc, Bool.false_eq_true, ↓reduceIte] at h3
    exact isSemiperfect_of_checkVerifiedSubsetSum
      (Nat.mul_pos (Nat.mul_pos (by decide) hw.pos) (pow_pos hz.pos 2)) hab _ h3

/-! ### Shape A (`ω(n) = 5`, `Ω(n) = 5`): 87 Squarefree Numbers Checked Purely in the Kernel -/

private def shapeADivs16Desc (w x : ℕ) : List ℕ :=
  let raw := ([1, 3] : List ℕ).flatMap fun a =>
    ([1, 5] : List ℕ).flatMap fun b =>
      ([1, w] : List ℕ).flatMap fun c =>
        ([1, x] : List ℕ).map fun d => a * b * c * d
  sortDesc raw

private def checkShapeAEntry (w x y : ℕ) : Bool :=
  if hasSmallFactor19 x || hasSmallFactor19 y then true
  else
    let n := 3 * 5 * w * x * y
    let sig := 4 * 6 * (w + 1) * (x + 1) * (y + 1)
    if !(2 * n ≤ sig) then true
    else checkVerifiedSubsetSum n (sig - 2 * n) (shapeADivs16Desc w x)

private def checkAllShapeA : Bool :=
  ([7, 11] : List ℕ).all fun w =>
    allPow2Odd (fun x =>
      if !(w < x && x < 20 && x % 2 == 1) then true
      else allPow2Odd (fun y =>
        if !(x < y && y < 385 && y % 2 == 1) then true
        else checkShapeAEntry w x y) 9 0) 5 0

private theorem checkAllShapeA_true : checkAllShapeA = true := by decide

private theorem isSemiperfect_omega5_shapeA {u v w x y : ℕ}
    (hu : Nat.Prime u) (hv : Nat.Prime v) (hw : Nat.Prime w) (hx : Nat.Prime x) (hy : Nat.Prime y)
    (_hu3 : 3 ≤ u) (huv : u < v) (hvw : v < w) (hwx : w < x) (hxy : x < y)
    (hab : 2 * (u * v * w * x * y) ≤ divisorSum (u * v * w * x * y)) :
    IsSemiperfect (u * v * w * x * y) := by
  have hc_uv : Nat.Coprime u v := hu.coprime_iff_not_dvd.mpr fun h => by
    rcases hv.eq_one_or_self_of_dvd u h with h1 | h2; exact hu.ne_one h1; omega
  have hc_uw : Nat.Coprime u w := hu.coprime_iff_not_dvd.mpr fun h => by
    rcases hw.eq_one_or_self_of_dvd u h with h1 | h2; exact hu.ne_one h1; omega
  have hc_ux : Nat.Coprime u x := hu.coprime_iff_not_dvd.mpr fun h => by
    rcases hx.eq_one_or_self_of_dvd u h with h1 | h2; exact hu.ne_one h1; omega
  have hc_uy : Nat.Coprime u y := hu.coprime_iff_not_dvd.mpr fun h => by
    rcases hy.eq_one_or_self_of_dvd u h with h1 | h2; exact hu.ne_one h1; omega
  have hc_vw : Nat.Coprime v w := hv.coprime_iff_not_dvd.mpr fun h => by
    rcases hw.eq_one_or_self_of_dvd v h with h1 | h2; exact hv.ne_one h1; omega
  have hc_vx : Nat.Coprime v x := hv.coprime_iff_not_dvd.mpr fun h => by
    rcases hx.eq_one_or_self_of_dvd v h with h1 | h2; exact hv.ne_one h1; omega
  have hc_vy : Nat.Coprime v y := hv.coprime_iff_not_dvd.mpr fun h => by
    rcases hy.eq_one_or_self_of_dvd v h with h1 | h2; exact hv.ne_one h1; omega
  have hc_wx : Nat.Coprime w x := hw.coprime_iff_not_dvd.mpr fun h => by
    rcases hx.eq_one_or_self_of_dvd w h with h1 | h2; exact hw.ne_one h1; omega
  have hc_wy : Nat.Coprime w y := hw.coprime_iff_not_dvd.mpr fun h => by
    rcases hy.eq_one_or_self_of_dvd w h with h1 | h2; exact hw.ne_one h1; omega
  have hc_xy : Nat.Coprime x y := hx.coprime_iff_not_dvd.mpr fun h => by
    rcases hy.eq_one_or_self_of_dvd x h with h1 | h2; exact hx.ne_one h1; omega
  have hs : divisorSum (u * v * w * x * y) = (u + 1) * (v + 1) * (w + 1) * (x + 1) * (y + 1) := by
    rw [divisorSum_mul_of_coprime (((hc_uy.mul_left hc_vy).mul_left hc_wy).mul_left hc_xy),
      divisorSum_mul_of_coprime ((hc_ux.mul_left hc_vx).mul_left hc_wx),
      divisorSum_mul_of_coprime (hc_uw.mul_left hc_vw),
      divisorSum_mul_of_coprime hc_uv,
      divisorSum_prime hu, divisorSum_prime hv, divisorSum_prime hw, divisorSum_prime hx, divisorSum_prime hy]
  have hab_prod : 2 * (u * v * w * x * y) ≤ (u + 1) * (v + 1) * (w + 1) * (x + 1) * (y + 1) := by
    rwa [← hs]
  have hu_eq : u = 3 := by
    by_contra hu_ne
    have hu5 : 5 ≤ u := next_odd_prime_ge_five hu (by omega)
    have hv7 : 7 ≤ v := next_odd_prime_ge_seven hv (lt_of_le_of_lt hu5 huv)
    have hw11 : 11 ≤ w := next_odd_prime_ge_eleven hw (lt_of_le_of_lt hv7 hvw)
    have hx13 : 13 ≤ x := next_odd_prime_ge_thirteen hx (lt_of_le_of_lt hw11 hwx)
    have hy17 : 17 ≤ y := next_odd_prime_ge_seventeen hy (lt_of_le_of_lt hx13 hxy)
    have h1 : (u + 1) * 5 ≤ 6 * u := by omega
    have h2 : (v + 1) * 7 ≤ 8 * v := by omega
    have h3 : (w + 1) * 11 ≤ 12 * w := by omega
    have h4 : (x + 1) * 13 ≤ 14 * x := by omega
    have h5 : (y + 1) * 17 ≤ 18 * y := by omega
    have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5
    have hL : ((((u + 1) * 5) * ((v + 1) * 7) * ((w + 1) * 11)) * ((x + 1) * 13)) * ((y + 1) * 17) =
        85085 * ((u + 1) * (v + 1) * (w + 1) * (x + 1) * (y + 1)) := by ring
    have hR : (((6 * u) * (8 * v) * (12 * w)) * (14 * x)) * (18 * y) =
        145152 * (u * v * w * x * y) := by ring
    rw [hL, hR] at hm
    have hpos : 1 ≤ u * v * w * x * y :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hu.pos hv.pos) hw.pos) hx.pos) hy.pos
    linarith
  subst hu_eq
  have hv5 : 5 ≤ v := next_odd_prime_ge_five hv huv
  have hv_eq : v = 5 := by
    by_contra hv_ne
    have hv7 : 7 ≤ v := next_odd_prime_ge_seven hv (by omega)
    have hw11 : 11 ≤ w := next_odd_prime_ge_eleven hw (lt_of_le_of_lt hv7 hvw)
    have hx13 : 13 ≤ x := next_odd_prime_ge_thirteen hx (lt_of_le_of_lt hw11 hwx)
    have hy17 : 17 ≤ y := next_odd_prime_ge_seventeen hy (lt_of_le_of_lt hx13 hxy)
    have h2 : (v + 1) * 7 ≤ 8 * v := by omega
    have h3 : (w + 1) * 11 ≤ 12 * w := by omega
    have h4 : (x + 1) * 13 ≤ 14 * x := by omega
    have h5 : (y + 1) * 17 ≤ 18 * y := by omega
    have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h2 h3) h4) h5
    have hL : (((v + 1) * 7) * ((w + 1) * 11) * ((x + 1) * 13)) * ((y + 1) * 17) =
        17017 * ((v + 1) * (w + 1) * (x + 1) * (y + 1)) := by ring
    have hR : ((8 * v) * (12 * w) * (14 * x)) * (18 * y) =
        24192 * (v * w * x * y) := by ring
    rw [hL, hR] at hm
    have hab_prod' : 6 * (v * w * x * y) ≤ 4 * ((v + 1) * (w + 1) * (x + 1) * (y + 1)) := by
      have h1 : 2 * (3 * v * w * x * y) = 6 * (v * w * x * y) := by ring
      have h2' : (3 + 1) * (v + 1) * (w + 1) * (x + 1) * (y + 1) =
          4 * ((v + 1) * (w + 1) * (x + 1) * (y + 1)) := by ring
      omega
    have hpos : 1 ≤ v * w * x * y :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hv.pos hw.pos) hx.pos) hy.pos
    linarith
  subst hv_eq
  have hw7 : 7 ≤ w := next_odd_prime_ge_seven hw hvw
  have h5_4 : 5 * (w * x * y) ≤ 4 * ((w + 1) * (x + 1) * (y + 1)) := by
    have h1 : 2 * (3 * 5 * w * x * y) = 6 * (5 * (w * x * y)) := by ring
    have h2' : (3 + 1) * (5 + 1) * (w + 1) * (x + 1) * (y + 1) =
        6 * (4 * ((w + 1) * (x + 1) * (y + 1))) := by ring
    omega
  have hw_le11 : w ≤ 11 := by
    by_contra hw_gt
    have hw13 : 13 ≤ w := next_odd_prime_ge_thirteen hw (by omega)
    have hx17 : 17 ≤ x := next_odd_prime_ge_seventeen hx (lt_of_le_of_lt hw13 hwx)
    have hy19 : 19 ≤ y := next_odd_prime_ge_nineteen hy (lt_of_le_of_lt hx17 hxy)
    have h3 : (w + 1) * 13 ≤ 14 * w := by omega
    have h4 : (x + 1) * 17 ≤ 18 * x := by omega
    have h5 : (y + 1) * 19 ≤ 20 * y := by omega
    have hm := Nat.mul_le_mul (Nat.mul_le_mul h3 h4) h5
    have hL : ((w + 1) * 13) * ((x + 1) * 17) * ((y + 1) * 19) =
        4199 * ((w + 1) * (x + 1) * (y + 1)) := by ring
    have hR : (14 * w) * (18 * x) * (20 * y) = 5040 * (w * x * y) := by ring
    rw [hL, hR] at hm
    have hpos : 1 ≤ w * x * y := Nat.mul_pos (Nat.mul_pos hw.pos hx.pos) hy.pos
    linarith
  have hw_mem : w ∈ ([7, 11] : List ℕ) := by
    have h8 : w ≠ 8 := fun e => (by decide : ¬ Nat.Prime 8) (e ▸ hw)
    have h9 : w ≠ 9 := fun e => (by decide : ¬ Nat.Prime 9) (e ▸ hw)
    have h10 : w ≠ 10 := fun e => (by decide : ¬ Nat.Prime 10) (e ▸ hw)
    have : w = 7 ∨ w = 11 := by omega
    rcases this with rfl | rfl <;> simp
  have hx_lt20 : x < 20 := by
    by_contra hx_ge
    have hx23 : 23 ≤ x := next_odd_prime_ge_twentythree hx (by omega)
    have hy29 : 29 ≤ y := next_odd_prime_ge_twentynine hy (lt_of_le_of_lt hx23 hxy)
    have h3 : (w + 1) * 7 ≤ 8 * w := by omega
    have h4 : (x + 1) * 23 ≤ 24 * x := by omega
    have h5 : (y + 1) * 29 ≤ 30 * y := by omega
    have hm := Nat.mul_le_mul (Nat.mul_le_mul h3 h4) h5
    have hL : ((w + 1) * 7) * ((x + 1) * 23) * ((y + 1) * 29) =
        4669 * ((w + 1) * (x + 1) * (y + 1)) := by ring
    have hR : (8 * w) * (24 * x) * (30 * y) = 5760 * (w * x * y) := by ring
    rw [hL, hR] at hm
    have hpos : 1 ≤ w * x * y := Nat.mul_pos (Nat.mul_pos hw.pos hx.pos) hy.pos
    linarith
  have hy_lt385 : y < 385 := by
    have hx11 : 11 ≤ x := next_odd_prime_ge_eleven hx (lt_of_le_of_lt hw7 hwx)
    have h3 : (w + 1) * 7 ≤ 8 * w := by omega
    have h4 : (x + 1) * 11 ≤ 12 * x := by omega
    have hm := Nat.mul_le_mul_right (y + 1) (Nat.mul_le_mul h3 h4)
    have hL : (((w + 1) * 7) * ((x + 1) * 11)) * (y + 1) =
        77 * ((w + 1) * (x + 1) * (y + 1)) := by ring
    have hR : ((8 * w) * (12 * x)) * (y + 1) =
        96 * (w * x * y) + 96 * (w * x) := by ring
    rw [hL, hR] at hm
    have hwxy_le : (w * x) * y ≤ (w * x) * 384 := by
      have : w * x * y ≤ 384 * (w * x) := by linarith
      simpa [mul_comm, mul_assoc] using this
    have hy384 : y ≤ 384 := Nat.le_of_mul_le_mul_left hwxy_le (Nat.mul_pos hw.pos hx.pos)
    omega
  have hx_mod : x % 2 = 1 := Nat.odd_iff.mp (hx.odd_of_ne_two (by omega))
  have hy_mod : y % 2 = 1 := Nat.odd_iff.mp (hy.odd_of_ne_two (by omega))
  have hfx : hasSmallFactor19 x = false :=
    Bool.eq_false_iff.mpr fun h => not_prime_of_hasSmallFactor19 h hx
  have hfy : hasSmallFactor19 y = false :=
    Bool.eq_false_iff.mpr fun h => not_prime_of_hasSmallFactor19 h hy
  have hall_w := List.all_eq_true.mp checkAllShapeA_true w hw_mem
  have hall_x := allPow2Odd_sound
    (fun x' =>
      if !(w < x' && x' < 20 && x' % 2 == 1) then true
      else allPow2Odd (fun y' =>
        if !(x' < y' && y' < 385 && y' % 2 == 1) then true
        else checkShapeAEntry w x' y') 9 0)
    5 0 x hall_w (Nat.zero_le x) (by norm_num; omega)
  have hx_cond : (!(decide (w < x) && decide (x < 20) && (x % 2 == 1))) = false := by
    simp [hwx, hx_lt20, hx_mod]
  simp only [hx_cond, Bool.false_eq_true, ↓reduceIte] at hall_x
  have hchk := allPow2Odd_sound
    (fun y' =>
      if !(x < y' && y' < 385 && y' % 2 == 1) then true
      else checkShapeAEntry w x y')
    9 0 y hall_x (Nat.zero_le y) (by norm_num; omega)
  have hy_cond : (!(decide (x < y) && decide (y < 385) && (y % 2 == 1))) = false := by
    simp [hxy, hy_lt385, hy_mod]
  simp only [hy_cond, Bool.false_eq_true, ↓reduceIte] at hchk
  unfold checkShapeAEntry at hchk
  simp only [hfx, hfy, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hchk
  have hs' : 4 * 6 * (w + 1) * (x + 1) * (y + 1) = divisorSum (3 * 5 * w * x * y) := by
    rw [hs]
  rw [hs'] at hchk
  have hnc : (!(decide (2 * (3 * 5 * w * x * y) ≤ divisorSum (3 * 5 * w * x * y)))) = false := by
    rw [decide_eq_true hab]; rfl
  simp only [hnc, Bool.false_eq_true, ↓reduceIte] at hchk
  exact isSemiperfect_of_checkVerifiedSubsetSum
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hw.pos) hx.pos) hy.pos) hab _ hchk

/-- **Every Odd Non-Deficient Integer with `Ω(n) = 5` is Semiperfect**:
Covers all `121` odd primitive abundant numbers at `Ω = 5` (`87` squarefree + `31` single-square +
`2` double-square + `1` cubic). -/
theorem isSemiperfect_of_odd_omegaCount_eq_five {n : ℕ}
    (_hn : 1 ≤ n) (hodd : Odd n) (hom : omegaCount n = 5) (hab : 2 * n ≤ divisorSum n) :
    IsSemiperfect n := by
  have hn2 : 2 ≤ n := by
    by_contra h1
    have hn_eq1 : n = 1 := by rcases hodd with ⟨k, rfl⟩; omega
    rw [hn_eq1] at hom
    simp [omegaCount] at hom
  obtain ⟨hp₁, hp₁3, hm₁_pos, hm₁_odd, hn_eq1, hom1, hmin1⟩ := peel_minFac_odd hn2 hodd
  set p₁ := n.minFac
  set m₁ := n / p₁
  have hm₁2 : 2 ≤ m₁ := by
    by_contra h1
    have hom_z : omegaCount m₁ = 0 := (omegaCount_eq_zero_iff_eq_one hm₁_pos).mpr (by omega)
    omega
  obtain ⟨hp₂, _, hm₂_pos, hm₂_odd, hm₁_eq, hom2, hmin2⟩ := peel_minFac_odd hm₁2 hm₁_odd
  set p₂ := m₁.minFac
  set m₂ := m₁ / p₂
  have hp₁₂ : p₁ ≤ p₂ := hmin1 p₂ hp₂ (Nat.minFac_dvd m₁)
  have hm₂2 : 2 ≤ m₂ := by
    by_contra h1
    have hom_z : omegaCount m₂ = 0 := (omegaCount_eq_zero_iff_eq_one hm₂_pos).mpr (by omega)
    omega
  obtain ⟨hp₃, _, hm₃_pos, hm₃_odd, hm₂_eq, hom3, hmin3⟩ := peel_minFac_odd hm₂2 hm₂_odd
  set p₃ := m₂.minFac
  set m₃ := m₂ / p₃
  have hp₂₃ : p₂ ≤ p₃ := hmin2 p₃ hp₃ (Nat.minFac_dvd m₂)
  have hm₃2 : 2 ≤ m₃ := by
    by_contra h1
    have hom_z : omegaCount m₃ = 0 := (omegaCount_eq_zero_iff_eq_one hm₃_pos).mpr (by omega)
    omega
  obtain ⟨hp₄, _, hm₄_pos, hm₄_odd, hm₃_eq, hom4, hmin4⟩ := peel_minFac_odd hm₃2 hm₃_odd
  set p₄ := m₃.minFac
  set m₄ := m₃ / p₄
  have hp₃₄ : p₃ ≤ p₄ := hmin3 p₄ hp₄ (Nat.minFac_dvd m₃)
  have hm₄2 : 2 ≤ m₄ := by
    by_contra h1
    have hom_z : omegaCount m₄ = 0 := (omegaCount_eq_zero_iff_eq_one hm₄_pos).mpr (by omega)
    omega
  obtain ⟨hp₅, _, hm₅_pos, _, hm₄_eq, hom5, _⟩ := peel_minFac_odd hm₄2 hm₄_odd
  set p₅ := m₄.minFac
  set m₅ := m₄ / p₅
  have hp₄₅ : p₄ ≤ p₅ := hmin4 p₅ hp₅ (Nat.minFac_dvd m₄)
  have hm₅1 : m₅ = 1 := (omegaCount_eq_zero_iff_eq_one hm₅_pos).mp (by omega)
  have hprod : n = p₁ * p₂ * p₃ * p₄ * p₅ := by
    rw [hn_eq1, hm₁_eq, hm₂_eq, hm₃_eq, hm₄_eq, hm₅1]; ring
  by_cases h12 : p₁ = p₂ <;> by_cases h23 : p₂ = p₃ <;>
    by_cases h34 : p₃ = p₄ <;> by_cases h45 : p₄ = p₅
  · -- `(T,T,T,T)`: `p₁^5`
    have hn_p : n = p₁ ^ 5 := by rw [hprod, ← h45, ← h34, ← h23, ← h12]; ring
    exfalso; have := (isDeficient_prime_pow (a := 5) hp₁).2; rw [← hn_p] at this; omega
  · -- `(T,T,T,F)`: `p₁^4 * p₅`
    have hlt : p₁ < p₅ := by omega
    have hn_p : n = p₁ ^ 4 * p₅ ^ 1 := by rw [hprod, ← h34, ← h23, ← h12]; ring
    exfalso; have := (isDeficient_mul_odd_prime_pows (a := 4) (b := 1) hp₁ hp₅ hp₁3 hlt).2
    rw [← hn_p] at this; omega
  · -- `(T,T,F,T)`: `p₁^3 * p₄^2`
    have hlt : p₁ < p₄ := by omega
    have hn_p : n = p₁ ^ 3 * p₄ ^ 2 := by rw [hprod, ← h45, ← h23, ← h12]; ring
    exfalso; have := (isDeficient_mul_odd_prime_pows (a := 3) (b := 2) hp₁ hp₄ hp₁3 hlt).2
    rw [← hn_p] at this; omega
  · -- `(T,T,F,F)`: `p₁^3 * p₄ * p₅` (`ω = 3`)
    have hn_p : n = p₁ ^ 3 * p₄ ^ 1 * p₅ ^ 1 := by rw [hprod, ← h23, ← h12]; ring
    rw [hn_p] at hab ⊢
    exact isSemiperfect_omega5_three_primes hp₁ hp₄ hp₅ hp₁3 (by omega) (by omega)
      (by decide) (by decide) (by decide) rfl hab
  · -- `(T,F,T,T)`: `p₁^2 * p₃^3`
    have hlt : p₁ < p₃ := by omega
    have hn_p : n = p₁ ^ 2 * p₃ ^ 3 := by rw [hprod, ← h12, ← h45, ← h34]; ring
    exfalso; have := (isDeficient_mul_odd_prime_pows (a := 2) (b := 3) hp₁ hp₃ hp₁3 hlt).2
    rw [← hn_p] at this; omega
  · -- `(T,F,T,F)`: `p₁^2 * p₃^2 * p₅` (`ω = 3`)
    have hn_p : n = p₁ ^ 2 * p₃ ^ 2 * p₅ ^ 1 := by rw [hprod, ← h12, ← h34]; ring
    rw [hn_p] at hab ⊢
    exact isSemiperfect_omega5_three_primes hp₁ hp₃ hp₅ hp₁3 (by omega) (by omega)
      (by decide) (by decide) (by decide) rfl hab
  · -- `(T,F,F,T)`: `p₁^2 * p₃ * p₄^2` (`ω = 3`)
    have hn_p : n = p₁ ^ 2 * p₃ ^ 1 * p₄ ^ 2 := by rw [hprod, ← h12, ← h45]; ring
    rw [hn_p] at hab ⊢
    exact isSemiperfect_omega5_three_primes hp₁ hp₃ hp₄ hp₁3 (by omega) (by omega)
      (by decide) (by decide) (by decide) rfl hab
  · -- `(T,F,F,F)`: `p₁^2 * p₃ * p₄ * p₅` (Shape B)
    have hn_p : n = p₁ ^ 2 * p₃ * p₄ * p₅ := by rw [hprod, ← h12]; ring
    exact isSemiperfect_omega5_shapeB hp₁ hp₃ hp₄ hp₅ hp₁3 (by omega) (by omega) (by omega)
      (Or.inl hn_p) hab
  · -- `(F,T,T,T)`: `p₁ * p₂^4`
    have hlt : p₁ < p₂ := by omega
    have hn_p : n = p₁ ^ 1 * p₂ ^ 4 := by rw [hprod, ← h45, ← h34, ← h23]; ring
    exfalso; have := (isDeficient_mul_odd_prime_pows (a := 1) (b := 4) hp₁ hp₂ hp₁3 hlt).2
    rw [← hn_p] at this; omega
  · -- `(F,T,T,F)`: `p₁ * p₂^3 * p₅` (`ω = 3`)
    have hn_p : n = p₁ ^ 1 * p₂ ^ 3 * p₅ ^ 1 := by rw [hprod, ← h34, ← h23]; ring
    rw [hn_p] at hab ⊢
    exact isSemiperfect_omega5_three_primes hp₁ hp₂ hp₅ hp₁3 (by omega) (by omega)
      (by decide) (by decide) (by decide) rfl hab
  · -- `(F,T,F,T)`: `p₁ * p₂^2 * p₄^2` (`ω = 3`)
    have hn_p : n = p₁ ^ 1 * p₂ ^ 2 * p₄ ^ 2 := by rw [hprod, ← h23, ← h45]; ring
    rw [hn_p] at hab ⊢
    exact isSemiperfect_omega5_three_primes hp₁ hp₂ hp₄ hp₁3 (by omega) (by omega)
      (by decide) (by decide) (by decide) rfl hab
  · -- `(F,T,F,F)`: `p₁ * p₂^2 * p₄ * p₅` (Shape B)
    have hn_p : n = p₁ * p₂ ^ 2 * p₄ * p₅ := by rw [hprod, ← h23]; ring
    exact isSemiperfect_omega5_shapeB hp₁ hp₂ hp₄ hp₅ hp₁3 (by omega) (by omega) (by omega)
      (Or.inr (Or.inl hn_p)) hab
  · -- `(F,F,T,T)`: `p₁ * p₂ * p₃^3` (`ω = 3`)
    have hn_p : n = p₁ ^ 1 * p₂ ^ 1 * p₃ ^ 3 := by rw [hprod, ← h45, ← h34]; ring
    rw [hn_p] at hab ⊢
    exact isSemiperfect_omega5_three_primes hp₁ hp₂ hp₃ hp₁3 (by omega) (by omega)
      (by decide) (by decide) (by decide) rfl hab
  · -- `(F,F,T,F)`: `p₁ * p₂ * p₃^2 * p₅` (Shape B)
    have hn_p : n = p₁ * p₂ * p₃ ^ 2 * p₅ := by rw [hprod, ← h34]; ring
    exact isSemiperfect_omega5_shapeB hp₁ hp₂ hp₃ hp₅ hp₁3 (by omega) (by omega) (by omega)
      (Or.inr (Or.inr (Or.inl hn_p))) hab
  · -- `(F,F,F,T)`: `p₁ * p₂ * p₃ * p₄^2` (Shape B)
    have hn_p : n = p₁ * p₂ * p₃ * p₄ ^ 2 := by rw [hprod, ← h45]; ring
    exact isSemiperfect_omega5_shapeB hp₁ hp₂ hp₃ hp₄ hp₁3 (by omega) (by omega) (by omega)
      (Or.inr (Or.inr (Or.inr hn_p))) hab
  · -- `(F,F,F,F)`: `p₁ * p₂ * p₃ * p₄ * p₅` (Shape A)
    rw [hprod] at hab ⊢
    exact isSemiperfect_omega5_shapeA hp₁ hp₂ hp₃ hp₄ hp₅ hp₁3
      (by omega) (by omega) (by omega) (by omega) hab

/-- **Unconditional `6 ≤ Ω(n)` Lower Bound for Odd Weird Numbers (Erdős Problem #470)**:
Every odd weird number has at least `6` prime factors counted with multiplicity. -/
theorem six_le_omegaCount_of_odd_isWeird {n : ℕ} (hodd : Odd n) (hw : IsWeird n) :
    6 ≤ omegaCount n := by
  have h5 : 5 ≤ omegaCount n := five_le_omegaCount_of_odd_isAbundant hodd hw.1
  by_contra hlt6
  have heq5 : omegaCount n = 5 := by omega
  exact hw.2 (isSemiperfect_of_odd_omegaCount_eq_five hw.1.1 hodd heq5 (le_of_lt hw.1.2))

end TruthMines.PrimitiveWeirdPrimePowers
