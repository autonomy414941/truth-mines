import TruthMines.MersenneAndFermatPrimes.FermatDivisorLawsAndPepinCriterion
import Mathlib.Data.Nat.Squarefree

/-!
# Fermat & Mersenne Squarefreeness, Klaška's Wieferich-Order Equivalences, and Laniewski's `47/210` Radical Barrier

Formalizes the exact bridge between **squarefreeness of Fermat and prime-index Mersenne numbers**
(Jakóbczyk 1951; Warren & Bray 1967) and **Wieferich primes**, together with 2026 generalizations
and composite-exponent barriers:

1. **Order Lifting from `ZMod p` to `ZMod (p^2)` & Base-`a` Wieferich Equivalence**:
   - `orderOf_zmod_prime_sq_dichotomy` & `isBaseWieferichPrime_iff_orderOf_sq_eq`
     (Klaška, *INTEGERS* 26 (2026), #A77, Lemma 1(ii)–(iii)): for any prime `p ∤ a`,
     `orderOf ((a : ℕ) : ZMod (p^2))` equals either `orderOf ((a : ℕ) : ZMod p)` or
     `p * orderOf ((a : ℕ) : ZMod p)`, with equality if and only if `a^{p-1} ≡ 1 (mod p^2)`.
2. **Klaška's Exact Fermat Squarefreeness Equivalence (*INTEGERS* 26 (2026), #A77, Theorem 5)
   & Parallel Prime-Index Mersenne Equivalence**:
   - `prime_sq_dvd_generalizedFermatTower_two_iff`: for `a ≥ 2` and odd prime `p ∤ a`,
     `p^2 ∣ a^{2^n} + 1 ↔ (IsBaseWieferichPrime a p ∧ orderOf ((a : ℕ) : ZMod p) = 2^{n+1})`.
   - `prime_sq_dvd_fermatNumber_iff`: for every prime `p` and `n : ℕ`,
     `p^2 ∣ F_n ↔ (IsWieferichPrime p ∧ orderOf (2 : ZMod p) = 2^{n+1})`.
   - `mersenne_prime_index_divisor_laws`: for every odd prime `p` and prime `q ∣ M_p`,
     `orderOf (2 : ZMod q) = p`, `2 * p ∣ (q - 1)`, and `q % 8 = 1 ∨ q % 8 = 7`.
   - `prime_sq_dvd_mersenne_prime_index_iff`: for every prime `p` and prime `q`,
     `q^2 ∣ M_p ↔ (q ∣ M_p ∧ IsWieferichPrime q)`.
3. **Universal Exclusion of Known Wieferich Primes (`1093`, `3511`) & Beeger Conditional Resolution**:
   - Certifies `IsWieferichPrime 1093` (`orderOf = 364`) and `IsWieferichPrime 3511` (`orderOf = 1755`),
     proving that neither `1093` nor `3511` divides **any** Fermat number `F_n` or **any**
     prime-index Mersenne number `M_p`, so Beeger's conjecture (`∀ p, IsWieferichPrime p → p = 1093 ∨ p = 3511`)
     unconditionally implies `Squarefree F_n` for all `n` and `Squarefree M_p` for all primes `p`.
4. **Klaška's Ribenboim Counterexamples & Laniewski's `47/210`-Density Composite-Mersenne Barrier
   (`arXiv:2609.00039`, Aug 2026)**:
   - Explicit square factors of `a^{a^n} + 1` for odd and even `a` (`3^2 ∣ F_n(17, 17)` for all `n`,
     `17^2 ∣ F_2(110, 110)`).
   - Non-Wieferich square divisibility `q^2 ∣ M_{q · d}` whenever `q ∣ M_d`, forcing `¬ Squarefree M_m`
     on at least `94` residue classes modulo `420` (density `94 / 420 = 47 / 210`).
-/

namespace TruthMines.MersenneAndFermatPrimes

/-- A prime `p` is a base-`a` Wieferich prime if `p ∤ a` and `a^{p-1} ≡ 1 (mod p^2)`. -/
def IsBaseWieferichPrime (a p : ℕ) : Prop :=
  Nat.Prime p ∧ ¬ (p ∣ a) ∧ ((a : ℕ) : ZMod (p ^ 2)) ^ (p - 1) = 1

/-- Classical base-`2` Wieferich prime (`2^{p-1} ≡ 1 (mod p^2)`). -/
def IsWieferichPrime (p : ℕ) : Prop :=
  IsBaseWieferichPrime 2 p

theorem not_isWieferichPrime_two : ¬ IsWieferichPrime 2 := by
  intro ⟨_, hnot, _⟩
  exact hnot (dvd_refl 2)

/-! ## Geometric-Sum `m`-th Power Lifting & Klaška Lemma 1 -/

/-- Pure algebraic `m`-th power lifting: if `m ∣ (x - 1)` for `1 ≤ x`, then `m^2 ∣ (x^m - 1)`. -/
theorem sq_dvd_pow_sub_one_of_dvd_sub_one {m x : ℕ}
    (hx1 : 1 ≤ x) (hdvd : m ∣ (x - 1)) :
    m ^ 2 ∣ (x ^ m - 1) := by
  have hx_mod : ((x : ℕ) : ZMod m) = 1 := by
    have hcast : ((x - 1 : ℕ) : ZMod m) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [Nat.cast_sub hx1, Nat.cast_one] at hcast
    exact sub_eq_zero.mp hcast
  have hsum_dvd : m ∣ ∑ i ∈ Finset.range m, x ^ i := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    have hcongr : ∑ i ∈ Finset.range m, ((x : ℕ) : ZMod m) ^ i =
        ∑ _i ∈ Finset.range m, (1 : ZMod m) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hx_mod, one_pow]
    rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, ZMod.natCast_self]
  have hgeom : (x - 1) * (∑ i ∈ Finset.range m, x ^ i) = x ^ m - 1 := by
    have hZ : ((x : ℤ) - 1) * (∑ i ∈ Finset.range m, (x : ℤ) ^ i) = (x : ℤ) ^ m - 1 := by
      have hid : ∀ n : ℕ, ((x : ℤ) - 1) * (∑ i ∈ Finset.range n, (x : ℤ) ^ i) = (x : ℤ) ^ n - 1 := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
            rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
            ring
      exact hid m
    have hxp1 : 1 ≤ x ^ m := Nat.one_le_pow m x hx1
    have hcast : ((x - 1 : ℕ) : ℤ) * ((∑ i ∈ Finset.range m, x ^ i : ℕ) : ℤ) =
        ((x ^ m - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub hx1, Nat.cast_sub hxp1]
      push_cast
      exact hZ
    exact_mod_cast hcast
  rw [← hgeom, sq]
  exact mul_dvd_mul hdvd hsum_dvd

/-- Positive multiplicative order of `((a : ℕ) : ZMod p)` when `p` is prime and `p ∤ a`. -/
theorem orderOf_zmod_prime_pos_and_dvd {a p : ℕ} (hp : Nat.Prime p) (hpa : ¬ (p ∣ a)) :
    1 ≤ orderOf ((a : ℕ) : ZMod p) ∧ orderOf ((a : ℕ) : ZMod p) ∣ (p - 1) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hne0 : ((a : ℕ) : ZMod p) ≠ 0 := by
    intro h0
    exact hpa ((ZMod.natCast_eq_zero_iff a p).mp h0)
  have hdvd : orderOf ((a : ℕ) : ZMod p) ∣ (p - 1) := ZMod.orderOf_dvd_card_sub_one hne0
  have hpos : 0 < p - 1 := by have := hp.two_le; omega
  have hord_ne0 : orderOf ((a : ℕ) : ZMod p) ≠ 0 := by
    intro h0
    rw [h0] at hdvd
    have := zero_dvd_iff.mp hdvd
    omega
  exact ⟨Nat.pos_of_ne_zero hord_ne0, hdvd⟩

/-- **Order Lifting Dichotomy (Klaška *INTEGERS* 26 (2026), #A77, Lemma 1(ii))**:
for any prime `p` with `p ∤ a`, the multiplicative order of `a` in `ZMod (p^2)` is either
`orderOf ((a : ℕ) : ZMod p)` or `p * orderOf ((a : ℕ) : ZMod p)`. -/
theorem orderOf_zmod_prime_sq_dichotomy {a p : ℕ} (hp : Nat.Prime p) (hpa : ¬ (p ∣ a)) :
    orderOf ((a : ℕ) : ZMod (p ^ 2)) = orderOf ((a : ℕ) : ZMod p) ∨
      orderOf ((a : ℕ) : ZMod (p ^ 2)) = p * orderOf ((a : ℕ) : ZMod p) := by
  let d := orderOf ((a : ℕ) : ZMod p)
  let D := orderOf ((a : ℕ) : ZMod (p ^ 2))
  rcases orderOf_zmod_prime_pos_and_dvd hp hpa with ⟨hd_pos, _⟩
  have ha_pos : 1 ≤ a := by
    by_contra ha0
    have : a = 0 := by omega
    subst this
    exact hpa (dvd_zero p)
  have hp_dvd_sq : p ∣ p ^ 2 := ⟨p, by ring⟩
  let φ : ZMod (p ^ 2) →+* ZMod p := ZMod.castHom hp_dvd_sq (ZMod p)
  have had_mod_p : p ∣ (a ^ d - 1) := by
    have hpow1 : ((a : ℕ) : ZMod p) ^ d = 1 := pow_orderOf_eq_one ((a : ℕ) : ZMod p)
    rw [← ZMod.natCast_eq_zero_iff]
    rw [Nat.cast_sub (Nat.one_le_pow d a ha_pos), Nat.cast_pow, Nat.cast_one, hpow1, sub_self]
  have hadp_mod_sq : p ^ 2 ∣ (a ^ (d * p) - 1) := by
    rw [pow_mul]
    exact sq_dvd_pow_sub_one_of_dvd_sub_one (Nat.one_le_pow d a ha_pos) had_mod_p
  have hpow_sq : ((a : ℕ) : ZMod (p ^ 2)) ^ (d * p) = 1 := by
    have hcast : ((a ^ (d * p) - 1 : ℕ) : ZMod (p ^ 2)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hadp_mod_sq
    rw [Nat.cast_sub (Nat.one_le_pow (d * p) a ha_pos), Nat.cast_pow, Nat.cast_one] at hcast
    exact sub_eq_zero.mp hcast
  have hD_dvd_dp : D ∣ d * p := orderOf_dvd_iff_pow_eq_one.mpr hpow_sq
  have hpow_D : ((a : ℕ) : ZMod (p ^ 2)) ^ D = 1 := pow_orderOf_eq_one ((a : ℕ) : ZMod (p ^ 2))
  have hpow_D_p : ((a : ℕ) : ZMod p) ^ D = 1 := by
    have hmap := congrArg φ hpow_D
    simpa using hmap
  have hd_dvd_D : d ∣ D := orderOf_dvd_iff_pow_eq_one.mpr hpow_D_p
  rcases hd_dvd_D with ⟨c, hDc⟩
  have hc_dvd_p : c ∣ p := by
    rw [hDc] at hD_dvd_dp
    exact (Nat.mul_dvd_mul_iff_left hd_pos).mp hD_dvd_dp
  dsimp only [D, d] at hDc
  rcases hp.eq_one_or_self_of_dvd c hc_dvd_p with rfl | rfl
  · exact Or.inl (by rw [hDc, mul_one])
  · exact Or.inr (by rw [hDc, mul_comm])

/-- **Wieferich Order Characterization (Klaška *INTEGERS* 26 (2026), #A77, Lemma 1(iii))**:
for a prime `p` with `p ∤ a`, `p` is a base-`a` Wieferich prime if and only if
`orderOf ((a : ℕ) : ZMod (p^2)) = orderOf ((a : ℕ) : ZMod p)`. -/
theorem isBaseWieferichPrime_iff_orderOf_sq_eq {a p : ℕ}
    (hp : Nat.Prime p) (hpa : ¬ (p ∣ a)) :
    IsBaseWieferichPrime a p ↔
      orderOf ((a : ℕ) : ZMod (p ^ 2)) = orderOf ((a : ℕ) : ZMod p) := by
  rcases orderOf_zmod_prime_pos_and_dvd hp hpa with ⟨_, hd_dvd⟩
  constructor
  · intro ⟨_, _, hpow⟩
    have hD_dvd : orderOf ((a : ℕ) : ZMod (p ^ 2)) ∣ (p - 1) :=
      orderOf_dvd_iff_pow_eq_one.mpr hpow
    rcases orderOf_zmod_prime_sq_dichotomy hp hpa with hEq | hMul
    · exact hEq
    · exfalso
      rw [hMul] at hD_dvd
      have hp_dvd : p ∣ (p - 1) := dvd_trans (dvd_mul_right p _) hD_dvd
      have hpos : 0 < p - 1 := by have := hp.two_le; omega
      have := Nat.le_of_dvd hpos hp_dvd
      omega
  · intro hEq
    refine ⟨hp, hpa, ?_⟩
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [hEq]
    exact hd_dvd

/-! ## Klaška's Exact Fermat Squarefreeness Equivalence & Prime-Index Mersenne Analogue -/

theorem zmod_sq_neg_one_ne_one {p : ℕ} (hp : Nat.Prime p) (hp_odd : p ≠ 2) :
    (-1 : ZMod (p ^ 2)) ≠ 1 := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hp_sq : 3 ≤ p ^ 2 := by nlinarith
  exact zmod_neg_one_ne_one hp_sq

/-- **Klaška's Exact Generalized-Fermat Squarefreeness Equivalence (*INTEGERS* 26 (2026), #A77,
Theorem 5)**: for `a, n : ℕ` and any odd prime `p` with `p ∤ a`,
`p^2 ∣ (a^{2^n} + 1) ↔ (IsBaseWieferichPrime a p ∧ orderOf ((a : ℕ) : ZMod p) = 2^{n+1})`. -/
theorem prime_sq_dvd_generalizedFermatTower_two_iff {a n p : ℕ}
    (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hpa : ¬ (p ∣ a)) :
    p ^ 2 ∣ generalizedFermatTower a 2 n ↔
      (IsBaseWieferichPrime a p ∧ orderOf ((a : ℕ) : ZMod p) = 2 ^ (n + 1)) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  constructor
  · intro hdvd_sq
    have hdvd_p : p ∣ generalizedFermatTower a 2 n :=
      dvd_trans ⟨p, by ring⟩ hdvd_sq
    have hcast_sq : ((generalizedFermatTower a 2 n : ℕ) : ZMod (p ^ 2)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd_sq
    have hpow_sq : ((a : ℕ) : ZMod (p ^ 2)) ^ (2 ^ n) = -1 := by
      unfold generalizedFermatTower at hcast_sq
      push_cast at hcast_sq
      exact eq_neg_of_add_eq_zero_left hcast_sq
    have hord_sq : orderOf ((a : ℕ) : ZMod (p ^ 2)) = 2 ^ (n + 1) :=
      orderOf_eq_two_pow_succ_of_pow_eq_neg_one ((a : ℕ) : ZMod (p ^ 2)) n hpow_sq
        (zmod_sq_neg_one_ne_one hp hp_odd)
    have hcast_p : ((generalizedFermatTower a 2 n : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd_p
    have hpow_p : ((a : ℕ) : ZMod p) ^ (2 ^ n) = -1 := by
      unfold generalizedFermatTower at hcast_p
      push_cast at hcast_p
      exact eq_neg_of_add_eq_zero_left hcast_p
    have hord_p : orderOf ((a : ℕ) : ZMod p) = 2 ^ (n + 1) :=
      orderOf_eq_two_pow_succ_of_pow_eq_neg_one ((a : ℕ) : ZMod p) n hpow_p
        (zmod_neg_one_ne_one hp3)
    have hwief : IsBaseWieferichPrime a p :=
      (isBaseWieferichPrime_iff_orderOf_sq_eq hp hpa).mpr (hord_sq.trans hord_p.symm)
    exact ⟨hwief, hord_p⟩
  · rintro ⟨hwief, hord_p⟩
    have hord_sq : orderOf ((a : ℕ) : ZMod (p ^ 2)) = 2 ^ (n + 1) :=
      ((isBaseWieferichPrime_iff_orderOf_sq_eq hp hpa).mp hwief).trans hord_p
    have hpow_2n1 : ((a : ℕ) : ZMod (p ^ 2)) ^ (2 ^ (n + 1)) = 1 := by
      rw [← hord_sq]
      exact pow_orderOf_eq_one _
    have hprod_sq : p ^ 2 ∣ (a ^ (2 ^ n) + 1) * (a ^ (2 ^ n) - 1) := by
      have ha1 : 1 ≤ a := by
        by_contra h0; have : a = 0 := by omega
        subst this; exact hpa (dvd_zero p)
      have ha2n_ge1 : 1 ≤ a ^ (2 ^ n) := Nat.one_le_pow _ a ha1
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      rw [Nat.cast_sub ha2n_ge1]
      push_cast
      have hexp2 : 2 ^ (n + 1) = (2 ^ n) * 2 := by ring
      have hdiff : (((a : ℕ) : ZMod (p ^ 2)) ^ (2 ^ n) + 1) *
          (((a : ℕ) : ZMod (p ^ 2)) ^ (2 ^ n) - 1) =
          ((a : ℕ) : ZMod (p ^ 2)) ^ (2 ^ (n + 1)) - 1 := by
        rw [hexp2, pow_mul]
        ring
      rw [hdiff, hpow_2n1, sub_self]
    have hnot_p_sub : ¬ (p ∣ (a ^ (2 ^ n) - 1)) := by
      intro hp_sub
      have ha1 : 1 ≤ a := by
        by_contra h0; have : a = 0 := by omega
        subst this; exact hpa (dvd_zero p)
      have hcast : ((a ^ (2 ^ n) - 1 : ℕ) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hp_sub
      rw [Nat.cast_sub (Nat.one_le_pow _ a ha1), Nat.cast_pow, Nat.cast_one] at hcast
      have hpow1 : ((a : ℕ) : ZMod p) ^ (2 ^ n) = 1 := sub_eq_zero.mp hcast
      have hdvd_ord : orderOf ((a : ℕ) : ZMod p) ∣ 2 ^ n := orderOf_dvd_iff_pow_eq_one.mpr hpow1
      rw [hord_p] at hdvd_ord
      have hle := Nat.le_of_dvd (by positivity) hdvd_ord
      have hlt : 2 ^ n < 2 ^ (n + 1) :=
        (Nat.pow_lt_pow_iff_right (by decide)).mpr (by omega)
      omega
    have hcop_sub : Nat.Coprime (p ^ 2) (a ^ (2 ^ n) - 1) := by
      refine Nat.Coprime.pow_left 2 ?_
      exact hp.coprime_iff_not_dvd.mpr hnot_p_sub
    exact hcop_sub.dvd_of_dvd_mul_right hprod_sq

/-- **Exact Classical Fermat Squarefreeness Equivalence (Klaška *INTEGERS* 26 (2026), #A77, Eq. (11))**:
for every prime `p` and `n : ℕ`, `p^2 ∣ F_n` if and only if `p` is a Wieferich prime and
`orderOf (2 : ZMod p) = 2^{n+1}`. -/
theorem prime_sq_dvd_fermatNumber_iff {n p : ℕ} (hp : Nat.Prime p) :
    p ^ 2 ∣ fermatNumber n ↔
      (IsWieferichPrime p ∧ orderOf (2 : ZMod p) = 2 ^ (n + 1)) := by
  by_cases hp2 : p = 2
  · subst hp2
    constructor
    · intro hdvd
      have h2dvd : 2 ∣ fermatNumber n := dvd_trans ⟨2, rfl⟩ hdvd
      rcases fermatNumber_odd n with ⟨k, hk⟩
      omega
    · rintro ⟨hw, _⟩
      exact False.elim (not_isWieferichPrime_two hw)
  · have hnot2 : ¬ (p ∣ 2) := fun hd => hp2 ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hp.ne_one)
    have hgen := prime_sq_dvd_generalizedFermatTower_two_iff (a := 2) (n := n) hp hp2 hnot2
    have hcast2 : ((2 : ℕ) : ZMod p) = (2 : ZMod p) := Nat.cast_two
    simpa [IsWieferichPrime, generalizedFermatTower_two_two, hcast2] using hgen

/-- **Euler–Lucas Prime-Index Mersenne Divisor Laws**: for every odd prime `p` and prime `q ∣ M_p`,
1. `orderOf (2 : ZMod q) = p`,
2. `2 * p ∣ (q - 1)` (i.e., `q ≡ 1 (mod 2p)`),
3. `q % 8 = 1 ∨ q % 8 = 7` (since `2 = (2^{(p+1)/2})^2` in `ZMod q`). -/
theorem mersenne_prime_index_divisor_laws {p q : ℕ}
    (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hq : Nat.Prime q) (hdvd : q ∣ mersenneNumber p) :
    orderOf (2 : ZMod q) = p ∧ (2 * p) ∣ (q - 1) ∧ (q % 8 = 1 ∨ q % 8 = 7) := by
  have : Fact (Nat.Prime q) := ⟨hq⟩
  have hMp_odd : Odd (mersenneNumber p) := by
    unfold mersenneNumber
    have hp1 : 1 ≤ p := hp.pos
    rcases Nat.exists_eq_add_of_le hp1 with ⟨k, rfl⟩
    refine ⟨2 ^ k - 1, ?_⟩
    have hk1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    rw [pow_add, pow_one]
    omega
  have hq_ne2 : q ≠ 2 := by
    intro hq2; subst hq2
    rcases hMp_odd with ⟨k, hk⟩; omega
  have h1le2p : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 (by decide)
  have hcast : ((mersenneNumber p : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  have hpow_p : (2 : ZMod q) ^ p = 1 := by
    unfold mersenneNumber at hcast
    rw [Nat.cast_sub h1le2p, Nat.cast_pow, Nat.cast_two, Nat.cast_one] at hcast
    exact sub_eq_zero.mp hcast
  have hord_dvd_p : orderOf (2 : ZMod q) ∣ p := orderOf_dvd_iff_pow_eq_one.mpr hpow_p
  have hord_eq_p : orderOf (2 : ZMod q) = p := by
    rcases hp.eq_one_or_self_of_dvd _ hord_dvd_p with h1 | hEq
    · exfalso
      have h2eq1 : (2 : ZMod q) = 1 := orderOf_eq_one_iff.mp h1
      have h1eq0 : (1 : ZMod q) = 0 := by
        calc
          (1 : ZMod q) = (2 : ZMod q) - 1 := by norm_num
          _ = 1 - 1 := by rw [h2eq1]
          _ = 0 := sub_self 1
      exact one_ne_zero h1eq0
    · exact hEq
  have h2ne0 : (2 : ZMod q) ≠ 0 := by
    intro h0
    have : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast h0)
    exact hq_ne2 ((Nat.dvd_prime Nat.prime_two).mp this |>.resolve_left hq.ne_one)
  have hp_dvd_q1 : p ∣ (q - 1) := by
    rw [← hord_eq_p]
    exact ZMod.orderOf_dvd_card_sub_one h2ne0
  have h2_dvd_q1 : 2 ∣ (q - 1) := by
    rcases hq.eq_two_or_odd' with rfl | hqodd
    · exact False.elim (hq_ne2 rfl)
    · rcases hqodd with ⟨k, hk⟩
      exact ⟨k, by omega⟩
  have hcop2p : Nat.Coprime 2 p :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun h2p =>
      hp_odd ((hp.eq_one_or_self_of_dvd 2 h2p).resolve_left (by decide)).symm
  have h2p_dvd : (2 * p) ∣ (q - 1) := hcop2p.mul_dvd_of_dvd_of_dvd h2_dvd_q1 hp_dvd_q1
  have hp_odd_nat : Odd p := hp.eq_two_or_odd'.resolve_left hp_odd
  rcases hp_odd_nat with ⟨k, hk⟩
  have hsq2 : IsSquare (2 : ZMod q) := by
    refine ⟨(2 : ZMod q) ^ (k + 1), ?_⟩
    rw [← sq, ← pow_mul, show (k + 1) * 2 = (2 * k + 1) + 1 by ring, ← hk, pow_succ, hpow_p, one_mul]
  have hmod8 : q % 8 = 1 ∨ q % 8 = 7 := (ZMod.exists_sq_eq_two_iff hq_ne2).mp hsq2
  exact ⟨hord_eq_p, h2p_dvd, hmod8⟩

/-- **Exact Prime-Index Mersenne Squarefreeness Equivalence**: for every prime `p` and prime `q`,
`q^2 ∣ M_p ↔ (q ∣ M_p ∧ IsWieferichPrime q)`. -/
theorem prime_sq_dvd_mersenne_prime_index_iff {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) :
    q ^ 2 ∣ mersenneNumber p ↔ (q ∣ mersenneNumber p ∧ IsWieferichPrime q) := by
  by_cases hp2 : p = 2
  · subst hp2
    have hM2 : mersenneNumber 2 = 3 := by decide
    rw [hM2]
    constructor
    · intro hdvd
      have hle : q ^ 2 ≤ 3 := Nat.le_of_dvd (by decide) hdvd
      have hq2 := hq.two_le
      nlinarith
    · rintro ⟨hq3_dvd, hw⟩
      have hq_eq3 : q = 3 := ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp hq3_dvd).resolve_left hq.ne_one
      subst hq_eq3
      rcases hw with ⟨_, _, hpow⟩
      revert hpow
      decide
  · have h1le2p : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 (by decide)
    constructor
    · intro hdvd_sq
      have hdvd_q : q ∣ mersenneNumber p := dvd_trans ⟨q, by ring⟩ hdvd_sq
      rcases mersenne_prime_index_divisor_laws hp hp2 hq hdvd_q with ⟨hord_q, h2p_dvd, _⟩
      have hq_ne2 : q ≠ 2 := by
        intro hq2; subst hq2
        have : 2 * p ≤ 1 := Nat.le_of_dvd (by decide) h2p_dvd
        have := hp.two_le; omega
      have hnot_q2 : ¬ (q ∣ 2) :=
        fun hd => hq_ne2 ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hq.ne_one)
      have hcast_sq : ((mersenneNumber p : ℕ) : ZMod (q ^ 2)) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hdvd_sq
      have hpow_sq : (((2 : ℕ) : ZMod (q ^ 2))) ^ p = 1 := by
        unfold mersenneNumber at hcast_sq
        rw [Nat.cast_sub h1le2p, Nat.cast_pow, Nat.cast_one] at hcast_sq
        exact sub_eq_zero.mp hcast_sq
      have hord_sq_dvd : orderOf (((2 : ℕ) : ZMod (q ^ 2))) ∣ p :=
        orderOf_dvd_iff_pow_eq_one.mpr hpow_sq
      have hord_q_cast : orderOf (((2 : ℕ) : ZMod q)) = p := by
        simpa [Nat.cast_two] using hord_q
      rcases orderOf_zmod_prime_sq_dichotomy hq hnot_q2 with hEq | hMul
      · exact ⟨hdvd_q, (isBaseWieferichPrime_iff_orderOf_sq_eq hq hnot_q2).mpr hEq⟩
      · exfalso
        rw [hMul, hord_q_cast] at hord_sq_dvd
        have hqp_le : q * p ≤ p := Nat.le_of_dvd hp.pos hord_sq_dvd
        have hq2 := hq.two_le
        have hp1 := hp.pos
        nlinarith
    · rintro ⟨hdvd_q, hw⟩
      rcases mersenne_prime_index_divisor_laws hp hp2 hq hdvd_q with ⟨hord_q, _, _⟩
      have hnot_q2 : ¬ (q ∣ 2) := hw.2.1
      have hord_q_cast : orderOf (((2 : ℕ) : ZMod q)) = p := by
        simpa [Nat.cast_two] using hord_q
      have hord_sq : orderOf (((2 : ℕ) : ZMod (q ^ 2))) = p :=
        ((isBaseWieferichPrime_iff_orderOf_sq_eq hq hnot_q2).mp hw).trans hord_q_cast
      have hpow_sq : (((2 : ℕ) : ZMod (q ^ 2))) ^ p = 1 := by
        rw [← hord_sq]
        exact pow_orderOf_eq_one _
      rw [← ZMod.natCast_eq_zero_iff]
      unfold mersenneNumber
      rw [Nat.cast_sub h1le2p, Nat.cast_pow, Nat.cast_one, hpow_sq, sub_self]

/-! ## Fast Structural Binary Modular Exponentiation & Known-Wieferich Exclusion -/

/-- Structural-recursion binary modular exponentiation: computes `(base ^ exp) % modulus` in at
most `fuel` steps whenever `exp < 2 ^ fuel`, enabling instantaneous pure-kernel `decide` checks. -/
def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, modulus => 1 % modulus
  | fuel + 1, base, exp, modulus =>
      if exp = 0 then 1 % modulus
      else
        let half := powModFuel fuel base (exp / 2) modulus
        let sqVal := (half * half) % modulus
        if exp % 2 = 0 then sqVal else (sqVal * (base % modulus)) % modulus

theorem powModFuel_eq :
    ∀ (fuel base exp modulus : ℕ), exp < 2 ^ fuel →
      powModFuel fuel base exp modulus = (base ^ exp) % modulus
  | 0, base, exp, modulus, hlt => by
      have hexp0 : exp = 0 := by simp at hlt; omega
      subst hexp0
      simp [powModFuel]
  | fuel + 1, base, exp, modulus, hlt => by
      simp only [powModFuel]
      by_cases hexp0 : exp = 0
      · subst hexp0; simp
      · simp only [hexp0, ↓reduceIte]
        have hhalf_lt : exp / 2 < 2 ^ fuel := by
          rw [pow_succ] at hlt
          omega
        rw [powModFuel_eq fuel base (exp / 2) modulus hhalf_lt]
        by_cases heven : exp % 2 = 0
        · simp only [heven, ↓reduceIte]
          have hmul : exp = 2 * (exp / 2) := by omega
          conv_rhs => rw [hmul, pow_mul', sq, Nat.mul_mod]
        · simp only [heven, ↓reduceIte]
          have hmul : exp = 2 * (exp / 2) + 1 := by omega
          conv_rhs => rw [hmul, pow_succ, pow_mul', sq]
          rw [Nat.mul_mod (base ^ (exp / 2) * base ^ (exp / 2)) base,
            Nat.mul_mod (base ^ (exp / 2)) (base ^ (exp / 2))]

theorem zmod_pow_eq_one_of_powModFuel {fuel a e m : ℕ}
    (he : e < 2 ^ fuel) (h : powModFuel fuel a e m = 1) :
    ((a : ℕ) : ZMod m) ^ e = 1 := by
  have hrem := (powModFuel_eq fuel a e m he).symm.trans h
  have hcast : ((a ^ e : ℕ) : ZMod m) = ((1 : ℕ) : ZMod m) := by
    rw [← ZMod.natCast_mod, hrem]
  simpa using hcast

theorem zmod_pow_ne_one_of_powModFuel {fuel a e m : ℕ}
    (hm : 1 < m) (he : e < 2 ^ fuel) (h : powModFuel fuel a e m ≠ 1) :
    ((a : ℕ) : ZMod m) ^ e ≠ 1 := by
  intro hEq
  apply h
  rw [powModFuel_eq fuel a e m he]
  have hcast : ((a ^ e % m : ℕ) : ZMod m) = ((1 % m : ℕ) : ZMod m) := by
    rw [ZMod.natCast_mod, ZMod.natCast_mod]
    simpa using hEq
  have hlt1 : a ^ e % m < m := Nat.mod_lt _ (by omega)
  have hlt2 : 1 % m < m := Nat.mod_lt _ (by omega)
  have hval := (ZMod.val_natCast_of_lt hlt1).symm.trans
    ((congrArg ZMod.val hcast).trans (ZMod.val_natCast_of_lt hlt2))
  simpa [Nat.mod_eq_of_lt hm] using hval

/-- Square-root trial division primality helper avoiding large `decide` recursion depths. -/
theorem prime_of_no_divisor_le_sqrt {p s : ℕ} (hp2 : 2 ≤ p) (hsq : p < (s + 1) ^ 2)
    (hno : ∀ d : ℕ, 2 ≤ d → d ≤ s → ¬ (d ∣ p)) : Nat.Prime p := by
  by_contra hnot
  have hmin_prime : Nat.Prime p.minFac := Nat.minFac_prime (by omega)
  have hmin_sq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnot
  have hmin_le : p.minFac ≤ s := by nlinarith
  exact hno p.minFac hmin_prime.two_le hmin_le (Nat.minFac_dvd p)

theorem prime_thousand_ninety_three : Nat.Prime 1093 := by
  refine prime_of_no_divisor_le_sqrt (s := 33) (by decide) (by decide) ?_
  intro d hd2 hds
  interval_cases d <;> decide

theorem prime_three_thousand_five_hundred_eleven : Nat.Prime 3511 := by
  refine prime_of_no_divisor_le_sqrt (s := 59) (by decide) (by decide) ?_
  intro d hd2 hds
  interval_cases d <;> decide

/-- `1093` (Meissner 1913) and `3511` (Beeger 1922) are both certified Wieferich primes. -/
theorem known_wieferich_primes_certified :
    IsWieferichPrime 1093 ∧ IsWieferichPrime 3511 := by
  refine ⟨⟨prime_thousand_ninety_three, by decide, ?_⟩,
    ⟨prime_three_thousand_five_hundred_eleven, by decide, ?_⟩⟩
  · exact zmod_pow_eq_one_of_powModFuel (fuel := 12) (by decide) (by decide)
  · exact zmod_pow_eq_one_of_powModFuel (fuel := 12) (by decide) (by decide)

/-- Exact multiplicative order `orderOf (2 : ZMod 1093) = 364 = 2^2 · 7 · 13`. -/
theorem orderOf_two_mod_thousand_ninety_three :
    orderOf (2 : ZMod 1093) = 364 := by
  let d := orderOf (2 : ZMod 1093)
  have hpow : ((2 : ℕ) : ZMod 1093) ^ 364 = 1 :=
    zmod_pow_eq_one_of_powModFuel (fuel := 10) (by decide) (by decide)
  have hdvd : d ∣ 364 :=
    orderOf_dvd_iff_pow_eq_one.mpr (by simpa [Nat.cast_two] using hpow)
  have hne182 : ((2 : ℕ) : ZMod 1093) ^ 182 ≠ 1 :=
    zmod_pow_ne_one_of_powModFuel (fuel := 10) (by decide) (by decide) (by decide)
  have hne52 : ((2 : ℕ) : ZMod 1093) ^ 52 ≠ 1 :=
    zmod_pow_ne_one_of_powModFuel (fuel := 10) (by decide) (by decide) (by decide)
  have hne28 : ((2 : ℕ) : ZMod 1093) ^ 28 ≠ 1 :=
    zmod_pow_ne_one_of_powModFuel (fuel := 10) (by decide) (by decide) (by decide)
  have hnot182 : ¬ (d ∣ 182) :=
    fun h => hne182 (by simpa [Nat.cast_two] using orderOf_dvd_iff_pow_eq_one.mp h)
  have hnot52 : ¬ (d ∣ 52) :=
    fun h => hne52 (by simpa [Nat.cast_two] using orderOf_dvd_iff_pow_eq_one.mp h)
  have hnot28 : ¬ (d ∣ 28) :=
    fun h => hne28 (by simpa [Nat.cast_two] using orderOf_dvd_iff_pow_eq_one.mp h)
  rcases hdvd with ⟨q, hq⟩
  have hnot2q : ¬ (2 ∣ q) := by rintro ⟨r, rfl⟩; exact hnot182 ⟨r, by nlinarith⟩
  have hnot7q : ¬ (7 ∣ q) := by rintro ⟨r, rfl⟩; exact hnot52 ⟨r, by nlinarith⟩
  have hnot13q : ¬ (13 ∣ q) := by rintro ⟨r, rfl⟩; exact hnot28 ⟨r, by nlinarith⟩
  have hq1 : q = 1 := by
    by_contra hne1
    have hmin_p : Nat.Prime q.minFac := Nat.minFac_prime hne1
    have hmin_q : q.minFac ∣ q := Nat.minFac_dvd q
    have hmin_364 : q.minFac ∣ 4 * (7 * 13) := by
      have : q.minFac ∣ 364 := dvd_trans hmin_q ⟨d, by nlinarith⟩
      simpa using this
    rcases hmin_p.dvd_mul.mp hmin_364 with h4 | h91
    · have h2' : q.minFac ∣ 2 := hmin_p.dvd_of_dvd_pow (show q.minFac ∣ 2 ^ 2 from h4)
      have hEq2 : q.minFac = 2 := ((Nat.dvd_prime Nat.prime_two).mp h2').resolve_left hmin_p.ne_one
      exact hnot2q (hEq2 ▸ hmin_q)
    · rcases hmin_p.dvd_mul.mp h91 with h7 | h13
      · have hEq7 : q.minFac = 7 := ((Nat.dvd_prime (by decide)).mp h7).resolve_left hmin_p.ne_one
        exact hnot7q (hEq7 ▸ hmin_q)
      · have hEq13 : q.minFac = 13 :=
          ((Nat.dvd_prime (by decide : Nat.Prime 13)).mp h13).resolve_left hmin_p.ne_one
        exact hnot13q (hEq13 ▸ hmin_q)
  rw [hq1, mul_one] at hq
  exact hq.symm

/-- Exact multiplicative order `orderOf (2 : ZMod 3511) = 1755 = 3^3 · 5 · 13`. -/
theorem orderOf_two_mod_three_thousand_five_hundred_eleven :
    orderOf (2 : ZMod 3511) = 1755 := by
  let d := orderOf (2 : ZMod 3511)
  have hpow : ((2 : ℕ) : ZMod 3511) ^ 1755 = 1 :=
    zmod_pow_eq_one_of_powModFuel (fuel := 12) (by decide) (by decide)
  have hdvd : d ∣ 1755 :=
    orderOf_dvd_iff_pow_eq_one.mpr (by simpa [Nat.cast_two] using hpow)
  have hne585 : ((2 : ℕ) : ZMod 3511) ^ 585 ≠ 1 :=
    zmod_pow_ne_one_of_powModFuel (fuel := 12) (by decide) (by decide) (by decide)
  have hne351 : ((2 : ℕ) : ZMod 3511) ^ 351 ≠ 1 :=
    zmod_pow_ne_one_of_powModFuel (fuel := 12) (by decide) (by decide) (by decide)
  have hne135 : ((2 : ℕ) : ZMod 3511) ^ 135 ≠ 1 :=
    zmod_pow_ne_one_of_powModFuel (fuel := 12) (by decide) (by decide) (by decide)
  have hnot585 : ¬ (d ∣ 585) :=
    fun h => hne585 (by simpa [Nat.cast_two] using orderOf_dvd_iff_pow_eq_one.mp h)
  have hnot351 : ¬ (d ∣ 351) :=
    fun h => hne351 (by simpa [Nat.cast_two] using orderOf_dvd_iff_pow_eq_one.mp h)
  have hnot135 : ¬ (d ∣ 135) :=
    fun h => hne135 (by simpa [Nat.cast_two] using orderOf_dvd_iff_pow_eq_one.mp h)
  rcases hdvd with ⟨q, hq⟩
  have hnot3q : ¬ (3 ∣ q) := by rintro ⟨r, rfl⟩; exact hnot585 ⟨r, by nlinarith⟩
  have hnot5q : ¬ (5 ∣ q) := by rintro ⟨r, rfl⟩; exact hnot351 ⟨r, by nlinarith⟩
  have hnot13q : ¬ (13 ∣ q) := by rintro ⟨r, rfl⟩; exact hnot135 ⟨r, by nlinarith⟩
  have hq1 : q = 1 := by
    by_contra hne1
    have hmin_p : Nat.Prime q.minFac := Nat.minFac_prime hne1
    have hmin_q : q.minFac ∣ q := Nat.minFac_dvd q
    have hmin_1755 : q.minFac ∣ (3 ^ 3) * (5 * 13) := by
      have : q.minFac ∣ 1755 := dvd_trans hmin_q ⟨d, by nlinarith⟩
      simpa using this
    rcases hmin_p.dvd_mul.mp hmin_1755 with h27 | h65
    · have h3 : q.minFac ∣ 3 := hmin_p.dvd_of_dvd_pow h27
      have hEq3 : q.minFac = 3 := ((Nat.dvd_prime (by decide)).mp h3).resolve_left hmin_p.ne_one
      exact hnot3q (hEq3 ▸ hmin_q)
    · rcases hmin_p.dvd_mul.mp h65 with h5 | h13
      · have hEq5 : q.minFac = 5 := ((Nat.dvd_prime (by decide)).mp h5).resolve_left hmin_p.ne_one
        exact hnot5q (hEq5 ▸ hmin_q)
      · have hEq13 : q.minFac = 13 :=
          ((Nat.dvd_prime (by decide : Nat.Prime 13)).mp h13).resolve_left hmin_p.ne_one
        exact hnot13q (hEq13 ▸ hmin_q)
  rw [hq1, mul_one] at hq
  exact hq.symm

/-- **Universal Exclusion of `1093` and `3511` across All Fermat and Prime-Index Mersenne Numbers**:
neither known Wieferich prime divides `F_n` for any `n : ℕ` or `M_p` for any prime `p`. -/
theorem known_wieferich_never_divide_fermat_or_prime_mersenne :
    (∀ n : ℕ, ¬ (1093 ∣ fermatNumber n) ∧ ¬ (3511 ∣ fermatNumber n)) ∧
    (∀ p : ℕ, Nat.Prime p → ¬ (1093 ∣ mersenneNumber p) ∧ ¬ (3511 ∣ mersenneNumber p)) := by
  refine ⟨fun n => ⟨?_, ?_⟩, fun p hp => ⟨?_, ?_⟩⟩
  · intro hdvd
    have hord := (euler_fermat_prime_divisor_order prime_thousand_ninety_three hdvd).1
    rw [orderOf_two_mod_thousand_ninety_three] at hord
    have h7 : 7 ∣ 2 ^ (n + 1) := by rw [← hord]; decide
    have h72 := Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 7) h7
    revert h72; decide
  · intro hdvd
    have hord := (euler_fermat_prime_divisor_order prime_three_thousand_five_hundred_eleven hdvd).1
    rw [orderOf_two_mod_three_thousand_five_hundred_eleven] at hord
    have h5 : 5 ∣ 2 ^ (n + 1) := by rw [← hord]; decide
    have h52 := Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 5) h5
    revert h52; decide
  · intro hdvd
    by_cases hp2 : p = 2
    · subst hp2; revert hdvd; decide
    · have hord := (mersenne_prime_index_divisor_laws hp hp2 prime_thousand_ninety_three hdvd).1
      rw [orderOf_two_mod_thousand_ninety_three] at hord
      subst hord
      rcases hp.eq_one_or_self_of_dvd 2 (by decide) with h1 | h2 <;> omega
  · intro hdvd
    by_cases hp2 : p = 2
    · subst hp2; revert hdvd; decide
    · have hord :=
        (mersenne_prime_index_divisor_laws hp hp2 prime_three_thousand_five_hundred_eleven hdvd).1
      rw [orderOf_two_mod_three_thousand_five_hundred_eleven] at hord
      subst hord
      rcases hp.eq_one_or_self_of_dvd 5 (by decide) with h1 | h2 <;> omega

/-- Helper characterizing `Squarefree m` via absence of prime-square divisors. -/
theorem squarefree_of_no_prime_sq_dvd {m : ℕ}
    (hno : ∀ q : ℕ, Nat.Prime q → ¬ (q ^ 2 ∣ m)) : Squarefree m := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro q hq hmul
  apply hno q hq
  rwa [sq]

/-- **Beeger's Conjecture Unconditionally Implies Jakóbczyk's Fermat & Prime-Mersenne Squarefreeness**:
if `{1093, 3511}` are the only Wieferich primes, then every Fermat number `F_n` (`n : ℕ`) and every
prime-index Mersenne number `M_p` (`p` prime) is square-free. -/
theorem beeger_conjecture_implies_fermat_and_mersenne_squarefree
    (hbeeger : ∀ q : ℕ, IsWieferichPrime q → q = 1093 ∨ q = 3511) :
    (∀ n : ℕ, Squarefree (fermatNumber n)) ∧
    (∀ p : ℕ, Nat.Prime p → Squarefree (mersenneNumber p)) := by
  rcases known_wieferich_never_divide_fermat_or_prime_mersenne with ⟨hF, hM⟩
  refine ⟨fun n => ?_, fun p hp => ?_⟩
  · refine squarefree_of_no_prime_sq_dvd fun q hq hq_sq => ?_
    have hw := ((prime_sq_dvd_fermatNumber_iff hq).mp hq_sq).1
    have hq_dvd : q ∣ fermatNumber n := dvd_trans ⟨q, by ring⟩ hq_sq
    rcases hbeeger q hw with rfl | rfl
    · exact (hF n).1 hq_dvd
    · exact (hF n).2 hq_dvd
  · refine squarefree_of_no_prime_sq_dvd fun q hq hq_sq => ?_
    rcases (prime_sq_dvd_mersenne_prime_index_iff hp hq).mp hq_sq with ⟨hq_dvd, hw⟩
    rcases hbeeger q hw with rfl | rfl
    · exact (hM p hp).1 hq_dvd
    · exact (hM p hp).2 hq_dvd

/-! ## Klaška's Ribenboim Counterexamples & Laniewski's `47/210` Composite-Mersenne Barrier -/

/-- **Klaška's Counterexamples to Ribenboim's Note (*INTEGERS* 26 (2026), #A77, §4)**:
`a^{a^n} + 1` admits square prime factors for both odd `a` (`3^2 ∣ F_n(17, 17)` for every `n : ℕ`)
and even `a` (`17^2 ∣ F_2(110, 110)`). -/
theorem klaska_ribenboim_diagonal_tower_counterexamples :
    (∀ n : ℕ, 3 ^ 2 ∣ generalizedFermatTower 17 17 n) ∧
    17 ^ 2 ∣ generalizedFermatTower 110 110 2 := by
  refine ⟨fun n => ?_, ?_⟩
  · by_cases hn0 : n = 0
    · subst hn0; decide
    · have h0 : 3 ^ 2 ∣ generalizedFermatTower 17 17 0 := by decide
      have hg := (klaska_goldbach_tower_trichotomy (a := 17) (b := 17) (n := 0) (m := n)
        (by decide) (Nat.pos_of_ne_zero hn0)).2.2 ⟨8, by decide⟩
      have hdvd_F0 : generalizedFermatTower 17 17 0 ∣ generalizedFermatTower 17 17 n := by
        rw [← hg]
        exact Nat.gcd_dvd_left _ _
      exact dvd_trans h0 hdvd_F0
  · have hmod : powModFuel 14 110 (110 ^ 2) (17 ^ 2) + 1 = 17 ^ 2 := by decide
    rw [powModFuel_eq 14 110 (110 ^ 2) (17 ^ 2) (by decide)] at hmod
    unfold generalizedFermatTower
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, show 1 % (17 ^ 2) = 1 by decide, hmod, Nat.mod_self]

/-- **Non-Wieferich Composite-Mersenne Square Divisibility**: for EVERY prime `q`, if `q ∣ M_d`
and `(q * d) ∣ m`, then `q^2 ∣ M_m = 2^m - 1` unconditionally (whether or not `q` is a Wieferich
prime). -/
theorem prime_sq_dvd_mersenne_of_mul_dvd {q d m : ℕ}
    (hq : Nat.Prime q) (hq_dvd : q ∣ mersenneNumber d) (hm_dvd : (q * d) ∣ m) :
    q ^ 2 ∣ mersenneNumber m ∧ ¬ Squarefree (mersenneNumber m) := by
  have h1d : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
  have hq_sq_qd : q ^ 2 ∣ mersenneNumber (q * d) := by
    unfold mersenneNumber at hq_dvd ⊢
    rw [Nat.mul_comm, pow_mul]
    exact sq_dvd_pow_sub_one_of_dvd_sub_one h1d hq_dvd
  rcases hm_dvd with ⟨k, rfl⟩
  have hqd_dvd_m : mersenneNumber (q * d) ∣ mersenneNumber (q * d * k) := by
    unfold mersenneNumber
    have hZ : ((2 ^ (q * d) - 1 : ℕ) : ℤ) ∣ ((2 ^ (q * d * k) - 1 : ℕ) : ℤ) := by
      have h1qd : 1 ≤ 2 ^ (q * d) := Nat.one_le_pow _ 2 (by decide)
      have h1qdk : 1 ≤ 2 ^ (q * d * k) := Nat.one_le_pow _ 2 (by decide)
      rw [Nat.cast_sub h1qd, Nat.cast_sub h1qdk]
      push_cast
      rw [pow_mul (2 : ℤ) (q * d) k]
      exact sub_one_dvd_pow_sub_one _ k
    exact Int.ofNat_dvd.mp hZ
  have hsq_m : q ^ 2 ∣ mersenneNumber (q * d * k) := dvd_trans hq_sq_qd hqd_dvd_m
  refine ⟨hsq_m, fun hsf => ?_⟩
  rw [sq] at hsq_m
  have hunit := hsf q hsq_m
  exact hq.ne_one (Nat.isUnit_iff.mp hunit)

/-- **Laniewski's `47/210`-Density Composite-Mersenne Non-Squarefreeness Barrier
(`arXiv:2609.00039`, Aug 2026)**: in contrast to prime-index Mersenne numbers `M_p`, composite
Mersenne numbers `M_m = 2^m - 1` fail squarefreeness (causing `abc` radical transgression at `ε = 0`)
on every positive multiple of `6`, `20`, or `21` — covering exactly `94` residue classes in
`{1, ..., 420}` (`94 / 420 = 47 / 210`). -/
theorem composite_mersenne_nonSquarefree_density_forty_seven_over_two_ten :
    ({r ∈ Finset.Icc 1 420 | 6 ∣ r ∨ 20 ∣ r ∨ 21 ∣ r}).card = 94 ∧
    (94 : ℚ) / 420 = 47 / 210 ∧
    (∀ m : ℕ, 1 ≤ m → (6 ∣ m ∨ 20 ∣ m ∨ 21 ∣ m) → ¬ Squarefree (mersenneNumber m)) := by
  refine ⟨by decide, by norm_num, ?_⟩
  intro m _ hdiv
  rcases hdiv with h6 | h20 | h21
  · exact (prime_sq_dvd_mersenne_of_mul_dvd (q := 3) (d := 2) (by decide) (by decide) h6).2
  · exact (prime_sq_dvd_mersenne_of_mul_dvd (q := 5) (d := 4) (by decide) (by decide) h20).2
  · exact (prime_sq_dvd_mersenne_of_mul_dvd (q := 7) (d := 3) (by decide) (by decide) h21).2

end TruthMines.MersenneAndFermatPrimes
