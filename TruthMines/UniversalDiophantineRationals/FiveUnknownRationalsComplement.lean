import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fin.VecNotation
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Tactic.FinCases
import TruthMines.UniversalDiophantineRationals.QuaternionTraceAndHilbertReciprocity
import TruthMines.UniversalDiophantineRationals.DyadicParametersAndTargetWitnesses
import TruthMines.UniversalDiophantineRationals.LegendreAndQuaternaryHasse

/-!
# Five-Unknown Diophantine Definition of `ℚ \ ℤ`, `∀₅`-Definability of `ℤ`, `∀₉∃₅` Compilation, and the Dyadic Split-Discriminant Obstruction

This module assembles the quaternion trace-sum integrality theorems, universal `5 (mod 8)` dyadic
parameter families, Cassels's finite-box Legendre theorem, `{2, w}` stereographic weak
approximation, and Serre two-ternary Dirichlet gluing into a single explicit six-variable integer
polynomial `fiveUnknownComplementPoly : MvPolynomial (Fin 6) ℤ` defining `ℚ \ ℤ` over `ℚ` with
**five unknowns**:

$$\forall x \in \mathbb{Q},\quad x \notin \mathbb{Z} \iff
  \exists y_1, y_2, y_3, y_4, y_5 \in \mathbb{Q},\;
  F(x, y_1, y_2, y_3, y_4, y_5) = 0.$$

This improves Zhi-Wei Sun's July 30, 2026 record of `7` unknowns (`arXiv:2607.28606`) and Nicolas
Daans's 2024 record of `10` unknowns (`arXiv:2301.02107v2`, *J. London Math. Soc.* **109**(2),
e12864), narrowing Daans's Question 5.7 (the minimum number `m` of universal quantifiers needed to
define `ℤ` in `ℚ`) to `2 ≤ m ≤ 5`.

We further establish:
- `integers_universally_definable_5_quantifiers`: universal `∀₅` polynomial definition of `ℤ`
  inside `ℚ`;
- `naturals_exists4_forall5_definable`, `forall9_exists5_integer_compilation`, and
  `forall9_exists5_lagrange_compilation`: explicit polynomial compilations over `ℚ` using
  Lagrange's four-square theorem (`Nat.sum_four_squares`);
- `dyadic_split_discriminant_odd_valuation_obstruction`: sharp `2`-adic split-discriminant parity
  obstruction proving that every `D_L ∈ 1 + 8 ℤ_{(2)}` admits `s ∈ {0, 2}` violating
  `HasEvenDyadicVal (dehomogB D_L s)`, and exhibiting the global split collapse `(5, 2 · dehomogB 9 0)_ℚ`
  which is unramified at every odd prime `w`.
-/

set_option autoImplicit false

namespace TruthMines.UniversalDiophantineRationals

/-! ## Section 1: Local-to-Global Characterization of `ℤ` in `ℚ` -/

/-- A rational number `x : ℚ` lies in `Set.range (Int.cast : ℤ → ℚ)` if and only if `x.den = 1`. -/
theorem mem_range_intCast_iff_den_eq_one (x : ℚ) :
    x ∈ Set.range (Int.cast : ℤ → ℚ) ↔ x.den = 1 := by
  constructor
  · rintro ⟨n, rfl⟩
    have hden_ne : ((n : ℚ).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (n : ℚ).den_nz
    have hmul_q : ((n : ℚ).num : ℚ) = (n : ℚ) * ((n : ℚ).den : ℚ) :=
      (div_eq_iff hden_ne).mp (Rat.num_div_den (n : ℚ))
    have hmul_z : (n : ℚ).num = n * ((n : ℚ).den : ℤ) := by exact_mod_cast hmul_q
    have hdvd_z : ((n : ℚ).den : ℤ) ∣ (n : ℚ).num := ⟨n, by linarith⟩
    have hdvd_nat : (n : ℚ).den ∣ (n : ℚ).num.natAbs := Int.natAbs_dvd_natAbs.mpr hdvd_z
    have hdvd_gcd : (n : ℚ).den ∣ Nat.gcd (n : ℚ).num.natAbs (n : ℚ).den :=
      Nat.dvd_gcd hdvd_nat (dvd_refl _)
    rw [(n : ℚ).reduced] at hdvd_gcd
    exact Nat.eq_one_of_dvd_one hdvd_gcd
  · intro hden
    refine ⟨x.num, ?_⟩
    have h := Rat.num_div_den x
    rw [hden, Nat.cast_one, div_one] at h
    exact h

/-- Global integrality over `ℤ` is equivalent to local integrality `IsLocalInt p x` at every prime
`p`. -/
theorem mem_range_intCast_iff_forall_prime_isLocalInt (x : ℚ) :
    x ∈ Set.range (Int.cast : ℤ → ℚ) ↔ ∀ p : ℕ, p.Prime → IsLocalInt p x := by
  rw [mem_range_intCast_iff_den_eq_one]
  constructor
  · intro hden p hp
    rw [isLocalInt_iff_not_dvd_den hp x, hden]
    exact hp.not_dvd_one
  · intro hall
    by_contra hne
    have hp : (Nat.minFac x.den).Prime := Nat.minFac_prime hne
    have hdvd : Nat.minFac x.den ∣ x.den := Nat.minFac_dvd x.den
    exact ((isLocalInt_iff_not_dvd_den hp x).mp (hall (Nat.minFac x.den) hp)) hdvd

/-- A rational number `x : ℚ` lies in `ℚ \ ℤ` if and only if `¬ IsLocalInt p x` for at least one
prime `p`. -/
theorem not_mem_range_intCast_iff_exists_prime_not_isLocalInt (x : ℚ) :
    x ∉ Set.range (Int.cast : ℤ → ℚ) ↔ ∃ p : ℕ, p.Prime ∧ ¬ IsLocalInt p x := by
  rw [mem_range_intCast_iff_forall_prime_isLocalInt]
  push Not
  rfl

/-! ## Section 2: The Rational Bridge `cBridge` and Odd-Ramified Soundness -/

/-- The universal rational bridge mapping `(A, b, x)` to the trace parameter `c`:
`cBridge A b x = ((A - 1) / ((2 * x^2 - 1)^2 - A)) * ((A - 1)^2 / A - (b - 1)^4 / b^2)`. -/
def cBridge (A b x : ℚ) : ℚ :=
  ((A - 1) / ((2 * x ^ 2 - 1) ^ 2 - A)) * ((A - 1) ^ 2 / A - (b - 1) ^ 4 / b ^ 2)

/-- Unconditional maximal prime-power extraction `n = p^k * m` (`k ≥ 0`, `¬ (p ∣ m)`) for any
`1 < p` and `0 < n`. -/
private lemma exists_pow_mul_not_dvd_any {p n : ℕ} (hp : 1 < p) (hn : 0 < n) :
    ∃ k m : ℕ, 0 < m ∧ ¬ (p ∣ m) ∧ n = p ^ k * m := by
  by_cases hpn : p ∣ n
  · obtain ⟨k, m, _, hm, hnd, heq⟩ := exists_pow_mul_not_dvd hp hn hpn
    exact ⟨k, m, hm, hnd, heq⟩
  · exact ⟨0, n, hn, hpn, by simp⟩

/-- Polar trichotomy at a prime `w` for any nonzero rational `q ≠ 0`: `q` either has strictly
positive `w`-valuation (`w^e * (u / v)` with `1 ≤ e`), is a `w`-unit (`u / v`), or has a strict
`w`-adic pole (`u / (w^e * v)` with `1 ≤ e`). -/
lemma exists_local_polar_rep {w : ℕ} (hwp : w.Prime) {q : ℚ} (hq : q ≠ 0) :
    (∃ (e : ℕ) (u v : ℤ), 1 ≤ e ∧ ¬ ((w : ℤ) ∣ u) ∧ ¬ ((w : ℤ) ∣ v) ∧ v ≠ 0 ∧
      q = (w : ℚ) ^ e * ((u : ℚ) / (v : ℚ))) ∨
    (∃ (u v : ℤ), ¬ ((w : ℤ) ∣ u) ∧ ¬ ((w : ℤ) ∣ v) ∧ v ≠ 0 ∧
      q = (u : ℚ) / (v : ℚ)) ∨
    (∃ (e : ℕ) (u v : ℤ), 1 ≤ e ∧ ¬ ((w : ℤ) ∣ u) ∧ ¬ ((w : ℤ) ∣ v) ∧ v ≠ 0 ∧
      q = (u : ℚ) / ((w : ℚ) ^ e * (v : ℚ))) := by
  have hnum_ne : q.num ≠ 0 := Rat.num_ne_zero.mpr hq
  have hnum_abs_pos : 0 < q.num.natAbs := Int.natAbs_pos.mpr hnum_ne
  obtain ⟨eN, mN, hmN_pos, hnw_mN, hnum_abs_eq⟩ :=
    exists_pow_mul_not_dvd_any hwp.one_lt hnum_abs_pos
  obtain ⟨eD, mD, hmD_pos, hnw_mD, hden_eq⟩ :=
    exists_pow_mul_not_dvd_any hwp.one_lt q.den_pos
  let u : ℤ := if 0 ≤ q.num then (mN : ℤ) else -(mN : ℤ)
  let v : ℤ := (mD : ℤ)
  have hv_ne : v ≠ 0 := Int.natCast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hmD_pos)
  have hnw_v : ¬ ((w : ℤ) ∣ v) := fun hd => hnw_mD (Int.ofNat_dvd.mp hd)
  have hnw_u : ¬ ((w : ℤ) ∣ u) := by
    dsimp [u]
    split_ifs
    · exact fun hd => hnw_mN (Int.ofNat_dvd.mp hd)
    · exact fun hd => hnw_mN (Int.ofNat_dvd.mp (dvd_neg.mp hd))
  have hnum_eq : q.num = (w : ℤ) ^ eN * u := by
    dsimp [u]
    split_ifs with hnonneg
    · have habs : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg hnonneg
      rw [← habs, hnum_abs_eq]
      push_cast; rfl
    · have habs : (q.num.natAbs : ℤ) = -q.num := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hnonneg)
      have hqneg : q.num = -(q.num.natAbs : ℤ) := by linarith
      rw [hqneg, hnum_abs_eq]
      push_cast; ring
  have hnot_both : ¬ (1 ≤ eN ∧ 1 ≤ eD) := by
    rintro ⟨heN, heD⟩
    have hdN : w ∣ q.num.natAbs := by
      rw [hnum_abs_eq]
      exact dvd_mul_of_dvd_left (dvd_pow_self w (by omega)) mN
    have hdD : w ∣ q.den := by
      rw [hden_eq]
      exact dvd_mul_of_dvd_left (dvd_pow_self w (by omega)) mD
    have hg : w ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd hdN hdD
    rw [q.reduced] at hg
    exact hwp.not_dvd_one hg
  have hw_q : (w : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hwp.ne_zero
  have hv_q : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hv_ne
  rcases Nat.eq_zero_or_pos eN with rfl | heN_pos
  · rcases Nat.eq_zero_or_pos eD with rfl | heD_pos
    · right; left
      refine ⟨u, v, hnw_u, hnw_v, hv_ne, ?_⟩
      rw [← Rat.num_div_den q, hnum_eq, hden_eq]
      simp [v]
    · right; right
      refine ⟨eD, u, v, heD_pos, hnw_u, hnw_v, hv_ne, ?_⟩
      rw [← Rat.num_div_den q, hnum_eq, hden_eq]
      simp [v]
  · have heD0 : eD = 0 := by omega
    subst heD0
    left
    refine ⟨eN, u, v, heN_pos, hnw_u, hnw_v, hv_ne, ?_⟩
    rw [← Rat.num_div_den q, hnum_eq, hden_eq]
    push_cast
    simp [v, mul_div_assoc]

/-- Parity obstruction against odd `w`-valuation factorizations `r^2 * (w * mUnit) = u / v` when
`u` and `v` are both coprime to `w`. -/
private lemma not_odd_factor_of_unit_frac {w : ℕ} (hwp : w.Prime) {r : ℚ} {mUnit u v : ℤ}
    (hr : r ≠ 0) (hnm : ¬ ((w : ℤ) ∣ mUnit))
    (hu : ¬ ((w : ℤ) ∣ u)) (hv : ¬ ((w : ℤ) ∣ v)) (hv_ne : v ≠ 0)
    (heq : r ^ 2 * ((w : ℚ) * (mUnit : ℚ)) = (u : ℚ) / (v : ℚ)) :
    False := by
  have hrnum_ne : r.num ≠ 0 := Rat.num_ne_zero.mpr hr
  have hrden_ne : (r.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr r.den_nz
  have hrden_q : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hv_q : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hv_ne
  have hm_ne : mUnit ≠ 0 := fun h0 => hnm (h0 ▸ dvd_zero _)
  have hu_ne : u ≠ 0 := fun h0 => hu (h0 ▸ dvd_zero _)
  have hw_ne : (w : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hwp.ne_zero
  have hcross_q :
      (r.num : ℚ) ^ 2 * (v : ℚ) * (w : ℚ) * (mUnit : ℚ) = (u : ℚ) * (r.den : ℚ) ^ 2 := by
    have h1 : ((r.den : ℚ) ^ 2 * r ^ 2) * (v : ℚ) * (w : ℚ) * (mUnit : ℚ) =
        ((u : ℚ) / (v : ℚ)) * (v : ℚ) * (r.den : ℚ) ^ 2 := by
      calc ((r.den : ℚ) ^ 2 * r ^ 2) * (v : ℚ) * (w : ℚ) * (mUnit : ℚ)
          = (r ^ 2 * ((w : ℚ) * (mUnit : ℚ))) * (v : ℚ) * (r.den : ℚ) ^ 2 := by ring
        _ = ((u : ℚ) / (v : ℚ)) * (v : ℚ) * (r.den : ℚ) ^ 2 := by rw [heq]
    rw [rat_den_sq_mul_sq r, div_mul_cancel₀ _ hv_q] at h1
    exact h1
  have hcross : r.num ^ 2 * v * (w : ℤ) * mUnit = u * (r.den : ℤ) ^ 2 := by
    exact_mod_cast hcross_q
  have : Fact w.Prime := ⟨hwp⟩
  have hval := congrArg (padicValInt w) hcross
  have hodd : Odd (padicValInt w (r.num ^ 2 * v * (w : ℤ) * mUnit)) := by
    have hsq_ne : r.num ^ 2 ≠ 0 := pow_ne_zero 2 hrnum_ne
    rw [padicValInt.mul (mul_ne_zero (mul_ne_zero hsq_ne hv_ne) hw_ne) hm_ne,
      padicValInt.mul (mul_ne_zero hsq_ne hv_ne) hw_ne,
      padicValInt.mul hsq_ne hv_ne,
      sq, padicValInt.mul hrnum_ne hrnum_ne,
      padicValInt.eq_zero_of_not_dvd hv,
      padicValInt.self hwp.one_lt,
      padicValInt.eq_zero_of_not_dvd hnm]
    exact ⟨padicValInt w r.num, by ring⟩
  have heven : Even (padicValInt w (u * (r.den : ℤ) ^ 2)) := by
    rw [padicValInt.mul hu_ne (pow_ne_zero 2 hrden_ne),
      padicValInt.eq_zero_of_not_dvd hu,
      sq, padicValInt.mul hrden_ne hrden_ne]
    exact ⟨padicValInt w (r.den : ℤ), by ring⟩
  rw [hval] at hodd
  exact (Nat.not_odd_iff_even.mpr heven) hodd

/-- An odd prime `w` cannot ramify in `(A, B)_ℚ` when both `A` and `B` are `w`-adic units. -/
lemma not_ramified_odd_of_both_units {w : ℕ} {A B : ℚ} {uA vA uB vB : ℤ}
    (hram : IsLocallyRamifiedOdd w A B)
    (huA : ¬ ((w : ℤ) ∣ uA)) (hvA : ¬ ((w : ℤ) ∣ vA)) (hvA_ne : vA ≠ 0)
    (hA : A = (uA : ℚ) / (vA : ℚ))
    (huB : ¬ ((w : ℤ) ∣ uB)) (hvB : ¬ ((w : ℤ) ∣ vB)) (hvB_ne : vB ≠ 0)
    (hB : B = (uB : ℚ) / (vB : ℚ)) :
    False := by
  rcases hram with ⟨hwp, _, rA, rB, aInt, bInt, hrA, hrB, hAeq, hBeq, hcases⟩
  rcases hcases with ⟨aUnit, haInt, hnaU, _, _⟩ |
      ⟨bUnit, _, hbInt, hnbU, _⟩ |
      ⟨aUnit, _, haInt, _, hnaU, _, _⟩
  · apply not_odd_factor_of_unit_frac hwp hrA hnaU huA hvA hvA_ne
    calc rA ^ 2 * ((w : ℚ) * (aUnit : ℚ))
        = rA ^ 2 * (aInt : ℚ) := by rw [haInt]; push_cast; rfl
      _ = (uA : ℚ) / (vA : ℚ) := hAeq.symm.trans hA
  · apply not_odd_factor_of_unit_frac hwp hrB hnbU huB hvB hvB_ne
    calc rB ^ 2 * ((w : ℚ) * (bUnit : ℚ))
        = rB ^ 2 * (bInt : ℚ) := by rw [hbInt]; push_cast; rfl
      _ = (uB : ℚ) / (vB : ℚ) := hBeq.symm.trans hB
  · apply not_odd_factor_of_unit_frac hwp hrA hnaU huA hvA hvA_ne
    calc rA ^ 2 * ((w : ℚ) * (aUnit : ℚ))
        = rA ^ 2 * (aInt : ℚ) := by rw [haInt]; push_cast; rfl
      _ = (uA : ℚ) / (vA : ℚ) := hAeq.symm.trans hA

/-- First factor of `cBridge` when `IsLocalInt w x` and `IsLocallyRamifiedOdd w A B`: its `w`-adic
valuation is non-positive (`(A - 1) / ((2 * x^2 - 1)^2 - A) = u / (w^e * v)` with `w ∤ u, v`). -/
private lemma cBridge_first_factor_nonpos_val {w : ℕ} {A B x : ℚ}
    (hA_dyadic : IsDyadicFiveModEight A)
    (hram : IsLocallyRamifiedOdd w A B)
    (hx : IsLocalInt w x) :
    ∃ (e : ℕ) (u v : ℤ), ¬ ((w : ℤ) ∣ u) ∧ ¬ ((w : ℤ) ∣ v) ∧ v ≠ 0 ∧
      (A - 1) / ((2 * x ^ 2 - 1) ^ 2 - A) = (u : ℚ) / ((w : ℚ) ^ e * (v : ℚ)) := by
  have hwp : w.Prime := hram.1
  have hA_ne : A ≠ 0 := ne_of_gt hA_dyadic.1
  have hA_ne_one : A - 1 ≠ 0 := by
    intro h0
    have h1 : (1 : ℚ) ^ 2 = A := by linarith
    exact not_isSquare_rat_of_dyadic_five hA_dyadic 1 h1
  let z : ℚ := 2 * x ^ 2 - 1
  have hz_ne_A : z ^ 2 - A ≠ 0 :=
    sub_ne_zero.mpr (not_isSquare_rat_of_dyadic_five hA_dyadic z)
  have hz_loc : IsLocalInt w z := by
    have htwo : IsLocalInt w 2 :=
      ⟨2, 1, fun hd => hwp.not_dvd_one (Int.ofNat_dvd.mp hd), one_ne_zero, by simp⟩
    have hone : IsLocalInt w (-1) :=
      ⟨-1, 1, fun hd => hwp.not_dvd_one (Int.ofNat_dvd.mp hd), one_ne_zero, by simp⟩
    simpa [z, sq, sub_eq_add_neg] using
      isLocalInt_add hwp (isLocalInt_mul hwp htwo (isLocalInt_mul hwp hx hx)) hone
  rcases hz_loc with ⟨uz, vz, hnw_vz, hvz_ne, hz_eq⟩
  have hvz_q : (vz : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hvz_ne
  have hw_q : (w : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hwp.ne_zero
  rcases exists_local_polar_rep hwp hA_ne with
      ⟨eA, uA, vA, heA, hnw_uA, hnw_vA, hvA_ne, hA_pos_val⟩ |
      ⟨uA, vA, hnw_uA, hnw_vA, hvA_ne, hA_unit⟩ |
      ⟨eA, uA, vA, heA, hnw_uA, hnw_vA, hvA_ne, hA_pole⟩
  · -- Subcase 1: `A = w^eA * (uA / vA)` with `1 ≤ eA`
    have hvA_q : (vA : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hvA_ne
    let numA1 : ℤ := (w : ℤ) ^ eA * uA - vA
    have hnw_numA1 : ¬ ((w : ℤ) ∣ numA1) := by
      intro hd
      have hw_pow : (w : ℤ) ∣ ((w : ℤ) ^ eA * uA) :=
        dvd_mul_of_dvd_left (dvd_pow_self (w : ℤ) (by omega)) uA
      have hw_vA : (w : ℤ) ∣ vA := by
        have hid : vA = (w : ℤ) ^ eA * uA - numA1 := by dsimp [numA1]; ring
        rw [hid]; exact dvd_sub hw_pow hd
      exact hnw_vA hw_vA
    let rawDen : ℤ := uz ^ 2 * vA - (w : ℤ) ^ eA * uA * vz ^ 2
    have hrawDen_ne : rawDen ≠ 0 := by
      intro h0
      apply hz_ne_A
      have hcalc : z ^ 2 - A = (rawDen : ℚ) / ((vz : ℚ) ^ 2 * (vA : ℚ)) := by
        dsimp [rawDen]
        rw [hz_eq, hA_pos_val]
        field_simp [hvz_q, hvA_q]
        push_cast; ring
      rw [hcalc, h0]; simp
    obtain ⟨eDen, mDen, hmDen_pos, hnw_mDen, hraw_abs⟩ :=
      exists_pow_mul_not_dvd_any hwp.one_lt (Int.natAbs_pos.mpr hrawDen_ne)
    let uDen : ℤ := if 0 ≤ rawDen then (mDen : ℤ) else -(mDen : ℤ)
    have huDen_ne : uDen ≠ 0 := by
      dsimp [uDen]
      split_ifs <;> simp [Nat.pos_iff_ne_zero.mp hmDen_pos]
    have hnw_uDen : ¬ ((w : ℤ) ∣ uDen) := by
      dsimp [uDen]
      split_ifs
      · exact fun hd => hnw_mDen (Int.ofNat_dvd.mp hd)
      · exact fun hd => hnw_mDen (Int.ofNat_dvd.mp (dvd_neg.mp hd))
    have hraw_eq : rawDen = (w : ℤ) ^ eDen * uDen := by
      dsimp [uDen]
      split_ifs with hnonneg
      · have habs : (rawDen.natAbs : ℤ) = rawDen := Int.natAbs_of_nonneg hnonneg
        rw [← habs, hraw_abs]; push_cast; rfl
      · have habs : (rawDen.natAbs : ℤ) = -rawDen :=
          Int.ofNat_natAbs_of_nonpos (le_of_not_ge hnonneg)
        have hneg : rawDen = -(rawDen.natAbs : ℤ) := by linarith
        rw [hneg, hraw_abs]; push_cast; ring
    refine ⟨eDen, numA1 * vz ^ 2, uDen, ?_, hnw_uDen, huDen_ne, ?_⟩
    · intro hd
      rcases int_prime_dvd_mul hwp hd with h1 | h2
      · exact hnw_numA1 h1
      · exact hnw_vz ((int_prime_dvd_mul hwp (by simpa [sq] using h2)).elim id id)
    · have hraw_q : (rawDen : ℚ) = (w : ℚ) ^ eDen * (uDen : ℚ) := by exact_mod_cast hraw_eq
      have huDen_q : (uDen : ℚ) ≠ 0 := Int.cast_ne_zero.mpr huDen_ne
      have hA1_eq : A - 1 = (numA1 : ℚ) / (vA : ℚ) := by
        dsimp [numA1]; rw [hA_pos_val]; field_simp [hvA_q]; push_cast; ring
      have hzA_eq : z ^ 2 - A = ((w : ℚ) ^ eDen * (uDen : ℚ)) / ((vz : ℚ) ^ 2 * (vA : ℚ)) := by
        rw [← hraw_q]; dsimp [rawDen]; rw [hz_eq, hA_pos_val]
        field_simp [hvz_q, hvA_q]; push_cast; ring
      change (A - 1) / (z ^ 2 - A) = _
      rw [hA1_eq, hzA_eq]
      field_simp [hvA_q, hvz_q, hw_q, huDen_q]
      push_cast; ring
  · -- Subcase 2: `A = uA / vA` is a `w`-unit
    have hvA_q : (vA : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hvA_ne
    have huA_ne : uA ≠ 0 := fun h0 => hnw_uA (h0 ▸ dvd_zero _)
    have huA_q : (uA : ℚ) ≠ 0 := Int.cast_ne_zero.mpr huA_ne
    have hnw_diff1 : ¬ ((w : ℤ) ∣ (uA - vA)) := by
      intro hd
      apply not_local_square_congruence_at_ramified_odd hram (q := 1)
      refine ⟨vA - uA, uA, by simpa using dvd_neg.mpr hd, hnw_uA, huA_ne, ?_⟩
      rw [hA_unit]; field_simp [hvA_q, huA_q]; push_cast; ring
    let denUnit : ℤ := uz ^ 2 * vA - uA * vz ^ 2
    have hnw_denUnit : ¬ ((w : ℤ) ∣ denUnit) := by
      intro hd
      apply not_local_square_congruence_at_ramified_odd hram (q := z)
      refine ⟨denUnit, uA * vz ^ 2, hd,
        fun h => (int_prime_dvd_mul hwp h).elim hnw_uA fun h2 =>
          hnw_vz ((int_prime_dvd_mul hwp (by simpa [sq] using h2)).elim id id),
        mul_ne_zero huA_ne (pow_ne_zero 2 hvz_ne), ?_⟩
      dsimp [denUnit]; rw [hz_eq, hA_unit]
      field_simp [hvz_q, hvA_q, huA_q]; push_cast; ring
    have hdenUnit_ne : denUnit ≠ 0 := fun h0 => hnw_denUnit (h0 ▸ dvd_zero _)
    refine ⟨0, (uA - vA) * vz ^ 2, denUnit, ?_, hnw_denUnit, hdenUnit_ne, ?_⟩
    · intro hd
      rcases int_prime_dvd_mul hwp hd with h1 | h2
      · exact hnw_diff1 h1
      · exact hnw_vz ((int_prime_dvd_mul hwp (by simpa [sq] using h2)).elim id id)
    · have hdenUnit_q : (denUnit : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdenUnit_ne
      change (A - 1) / (z ^ 2 - A) = _
      dsimp [denUnit]
      rw [hz_eq, hA_unit]
      simp only [pow_zero, one_mul]
      field_simp [hvA_q, hvz_q, hdenUnit_q]
      push_cast; ring
  · -- Subcase 3: `A = uA / (w^eA * vA)` with `1 ≤ eA`
    have hvA_q : (vA : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hvA_ne
    let numPole : ℤ := uA - (w : ℤ) ^ eA * vA
    let denPole : ℤ := (w : ℤ) ^ eA * vA * uz ^ 2 - uA * vz ^ 2
    have hw_pow : (w : ℤ) ∣ (w : ℤ) ^ eA := dvd_pow_self (w : ℤ) (by omega)
    have hnw_numPole : ¬ ((w : ℤ) ∣ numPole) := by
      intro hd
      have : (w : ℤ) ∣ uA := by
        have hid : uA = numPole + (w : ℤ) ^ eA * vA := by dsimp [numPole]; ring
        rw [hid]; exact dvd_add hd (dvd_mul_of_dvd_left hw_pow vA)
      exact hnw_uA this
    have hnw_denPole : ¬ ((w : ℤ) ∣ denPole) := by
      intro hd
      have hprod : (w : ℤ) ∣ (uA * vz ^ 2) := by
        have hid : uA * vz ^ 2 = (w : ℤ) ^ eA * vA * uz ^ 2 - denPole := by dsimp [denPole]; ring
        rw [hid]; exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hw_pow vA) _) hd
      exact (int_prime_dvd_mul hwp hprod).elim hnw_uA fun h2 =>
        hnw_vz ((int_prime_dvd_mul hwp (by simpa [sq] using h2)).elim id id)
    have hdenPole_ne : denPole ≠ 0 := fun h0 => hnw_denPole (h0 ▸ dvd_zero _)
    refine ⟨0, numPole * vz ^ 2, denPole, ?_, hnw_denPole, hdenPole_ne, ?_⟩
    · intro hd
      rcases int_prime_dvd_mul hwp hd with h1 | h2
      · exact hnw_numPole h1
      · exact hnw_vz ((int_prime_dvd_mul hwp (by simpa [sq] using h2)).elim id id)
    · have hdenPole_q : (denPole : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdenPole_ne
      change (A - 1) / (z ^ 2 - A) = _
      dsimp [numPole, denPole]
      rw [hz_eq, hA_pole]
      simp only [pow_zero, one_mul]
      field_simp [hw_q, hvA_q, hvz_q, hdenPole_q]
      push_cast; ring

/-- Polar decomposition of `(q - 1)^2 / q` for `q ≠ 0`: either `q` is a `w`-unit (and `(q - 1)^2 / q`
is `w`-integral), or `(q - 1)^2 / q` has a strict pole `pQ / (w^e * rQ)` with `1 ≤ e` and `w ∤ pQ, rQ`. -/
private lemma polar_rep_sq_sub_one_div {w : ℕ} (hwp : w.Prime) {q : ℚ} (hq : q ≠ 0) :
    (∃ u v : ℤ, ¬ ((w : ℤ) ∣ u) ∧ ¬ ((w : ℤ) ∣ v) ∧ v ≠ 0 ∧ q = (u : ℚ) / (v : ℚ) ∧
      ∃ numT denT : ℤ, ¬ ((w : ℤ) ∣ denT) ∧ denT ≠ 0 ∧
        (q - 1) ^ 2 / q = (numT : ℚ) / (denT : ℚ)) ∨
    (∃ (e : ℕ) (pQ rQ : ℤ), 1 ≤ e ∧ ¬ ((w : ℤ) ∣ pQ) ∧ ¬ ((w : ℤ) ∣ rQ) ∧ rQ ≠ 0 ∧
      (q - 1) ^ 2 / q = (pQ : ℚ) / ((w : ℚ) ^ e * (rQ : ℚ))) := by
  have hw_q : (w : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hwp.ne_zero
  rcases exists_local_polar_rep hwp hq with
      ⟨e, u, v, he, hnw_u, hnw_v, hv_ne, hpos⟩ |
      ⟨u, v, hnw_u, hnw_v, hv_ne, hunit⟩ |
      ⟨e, u, v, he, hnw_u, hnw_v, hv_ne, hpole⟩
  · right
    have hu_ne : u ≠ 0 := fun h0 => hnw_u (h0 ▸ dvd_zero _)
    have hv_q : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hv_ne
    have hu_q : (u : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hu_ne
    have hw_pow : (w : ℤ) ∣ (w : ℤ) ^ e := dvd_pow_self (w : ℤ) (by omega)
    let pQ : ℤ := ((w : ℤ) ^ e * u - v) ^ 2
    let rQ : ℤ := u * v
    have hnw_pQ : ¬ ((w : ℤ) ∣ pQ) := by
      intro hd
      have h1 := (int_prime_dvd_mul hwp (by simpa [pQ, sq] using hd)).elim id id
      have : (w : ℤ) ∣ v := by
        have hid : v = (w : ℤ) ^ e * u - ((w : ℤ) ^ e * u - v) := by ring
        rw [hid]; exact dvd_sub (dvd_mul_of_dvd_left hw_pow u) h1
      exact hnw_v this
    have hnw_rQ : ¬ ((w : ℤ) ∣ rQ) := fun hd => (int_prime_dvd_mul hwp hd).elim hnw_u hnw_v
    refine ⟨e, pQ, rQ, he, hnw_pQ, hnw_rQ, mul_ne_zero hu_ne hv_ne, ?_⟩
    dsimp [pQ, rQ]; rw [hpos]
    field_simp [hw_q, hu_q, hv_q]; push_cast; ring
  · left
    have hu_ne : u ≠ 0 := fun h0 => hnw_u (h0 ▸ dvd_zero _)
    have hv_q : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hv_ne
    have hu_q : (u : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hu_ne
    refine ⟨u, v, hnw_u, hnw_v, hv_ne, hunit, (u - v) ^ 2, u * v,
      fun hd => (int_prime_dvd_mul hwp hd).elim hnw_u hnw_v, mul_ne_zero hu_ne hv_ne, ?_⟩
    rw [hunit]; field_simp [hu_q, hv_q]; push_cast; ring
  · right
    have hu_ne : u ≠ 0 := fun h0 => hnw_u (h0 ▸ dvd_zero _)
    have hv_q : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hv_ne
    have hu_q : (u : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hu_ne
    have hw_pow : (w : ℤ) ∣ (w : ℤ) ^ e := dvd_pow_self (w : ℤ) (by omega)
    let pQ : ℤ := (u - (w : ℤ) ^ e * v) ^ 2
    let rQ : ℤ := u * v
    have hnw_pQ : ¬ ((w : ℤ) ∣ pQ) := by
      intro hd
      have h1 := (int_prime_dvd_mul hwp (by simpa [pQ, sq] using hd)).elim id id
      have : (w : ℤ) ∣ u := by
        have hid : u = (u - (w : ℤ) ^ e * v) + (w : ℤ) ^ e * v := by ring
        rw [hid]; exact dvd_add h1 (dvd_mul_of_dvd_left hw_pow v)
      exact hnw_u this
    have hnw_rQ : ¬ ((w : ℤ) ∣ rQ) := fun hd => (int_prime_dvd_mul hwp hd).elim hnw_u hnw_v
    refine ⟨e, pQ, rQ, he, hnw_pQ, hnw_rQ, mul_ne_zero hu_ne hv_ne, ?_⟩
    dsimp [pQ, rQ]; rw [hpole]
    field_simp [hw_q, hu_q, hv_q]; push_cast; ring

/-- Second factor of `cBridge` at an odd ramified prime `w` of `(A, 2 * b)_ℚ`: it always has a
strict `w`-adic pole `u / (w^e * v)` with `1 ≤ e` and `w ∤ u, v`. -/
private lemma cBridge_second_factor_strict_pole {w : ℕ} {A b : ℚ}
    (hA_dyadic : IsDyadicFiveModEight A)
    (hb_ne : b ≠ 0)
    (hram : IsLocallyRamifiedOdd w A (2 * b)) :
    ∃ (e : ℕ) (u v : ℤ), 1 ≤ e ∧ ¬ ((w : ℤ) ∣ u) ∧ ¬ ((w : ℤ) ∣ v) ∧ v ≠ 0 ∧
      ((A - 1) ^ 2 / A - (b - 1) ^ 4 / b ^ 2) = (u : ℚ) / ((w : ℚ) ^ e * (v : ℚ)) := by
  have hwp : w.Prime := hram.1
  have hwne2 : w ≠ 2 := hram.2.1
  have hw_q : (w : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hwp.ne_zero
  have hA_ne : A ≠ 0 := ne_of_gt hA_dyadic.1
  have hA1_ne : A - 1 ≠ 0 := by
    intro h0
    exact not_isSquare_rat_of_dyadic_five hA_dyadic 1 (by linarith)
  have hnot_w_2 : ¬ ((w : ℤ) ∣ (2 : ℤ)) := fun hd =>
    hwne2 ((Nat.dvd_prime Nat.prime_two).mp (Int.ofNat_dvd.mp hd) |>.resolve_left hwp.ne_one)
  have hTb_sq : (b - 1) ^ 4 / b ^ 2 = ((b - 1) ^ 2 / b) ^ 2 := by ring
  rcases polar_rep_sq_sub_one_div hwp hA_ne with
      ⟨uA, vA, hnw_uA, hnw_vA, hvA_ne, hA_unit, numTA, denTA, hnw_denTA, hdenTA_ne, hTA_int⟩ |
      ⟨eA, pA, qA, heA, hnw_pA, hnw_qA, hqA_ne, hTA_pole⟩
  · -- `A` is a `w`-unit: `b` cannot also be a `w`-unit!
    rcases polar_rep_sq_sub_one_div hwp hb_ne with
        ⟨ub, vb, hnw_ub, hnw_vb, hvb_ne, hb_unit, _, _, _, _, _⟩ |
        ⟨eb0, pb0, qb0, heb0, hnw_pb0, hnw_qb0, hqb0_ne, hTb0_pole⟩
    · exfalso
      have h2b_unit : 2 * b = ((2 * ub : ℤ) : ℚ) / (vb : ℚ) := by
        rw [hb_unit]; push_cast; ring
      exact not_ramified_odd_of_both_units hram hnw_uA hnw_vA hvA_ne hA_unit
        (fun hd => (int_prime_dvd_mul hwp hd).elim hnot_w_2 hnw_ub) hnw_vb hvb_ne h2b_unit
    · -- `T_b` has strict pole of order `2 * eb0 ≥ 2` while `T_A = numTA / denTA` is `w`-integral!
      let e : ℕ := 2 * eb0
      let pb : ℤ := pb0 ^ 2
      let qb : ℤ := qb0 ^ 2
      have he : 1 ≤ e := by dsimp [e]; omega
      have hnw_pb : ¬ ((w : ℤ) ∣ pb) := fun hd =>
        hnw_pb0 ((int_prime_dvd_mul hwp (by simpa [pb, sq] using hd)).elim id id)
      have hnw_qb : ¬ ((w : ℤ) ∣ qb) := fun hd =>
        hnw_qb0 ((int_prime_dvd_mul hwp (by simpa [qb, sq] using hd)).elim id id)
      have hqb_ne : qb ≠ 0 := pow_ne_zero 2 hqb0_ne
      have hTb_pole : (b - 1) ^ 4 / b ^ 2 = (pb : ℚ) / ((w : ℚ) ^ e * (qb : ℚ)) := by
        rw [hTb_sq, hTb0_pole, div_pow, mul_pow, ← pow_mul, mul_comm eb0 2]
        dsimp [e, pb, qb]; push_cast; rfl
      let uOut : ℤ := (w : ℤ) ^ e * qb * numTA - pb * denTA
      let vOut : ℤ := denTA * qb
      have hw_pow : (w : ℤ) ∣ (w : ℤ) ^ e := dvd_pow_self (w : ℤ) (by omega)
      have hnw_uOut : ¬ ((w : ℤ) ∣ uOut) := by
        intro hd
        have hpbd : (w : ℤ) ∣ (pb * denTA) := by
          have hid : pb * denTA = (w : ℤ) ^ e * qb * numTA - uOut := by dsimp [uOut]; ring
          rw [hid]; exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hw_pow qb) _) hd
        exact (int_prime_dvd_mul hwp hpbd).elim hnw_pb hnw_denTA
      refine ⟨e, uOut, vOut, he, hnw_uOut,
        fun hd => (int_prime_dvd_mul hwp hd).elim hnw_denTA hnw_qb,
        mul_ne_zero hdenTA_ne hqb_ne, ?_⟩
      have hdenTA_q : (denTA : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdenTA_ne
      have hqb_q : (qb : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hqb_ne
      rw [hTA_int, hTb_pole]
      dsimp [uOut, vOut]; field_simp [hw_q, hdenTA_q, hqb_q]; push_cast; ring
  · -- `T_A` has strict pole of order `eA ≥ 1`
    have hqA_q : (qA : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hqA_ne
    rcases polar_rep_sq_sub_one_div hwp hb_ne with
        ⟨_, _, _, _, _, _, numTb0, denTb0, hnw_denTb0, hdenTb0_ne, hTb0_int⟩ |
        ⟨eb0, pb0, qb0, heb0, hnw_pb0, hnw_qb0, hqb0_ne, hTb0_pole⟩
    · -- `T_b` is `w`-integral (`(numTb0 / denTb0)^2`), `T_A` has strict pole `eA ≥ 1`
      let numTb : ℤ := numTb0 ^ 2
      let denTb : ℤ := denTb0 ^ 2
      have hnw_denTb : ¬ ((w : ℤ) ∣ denTb) := fun hd =>
        hnw_denTb0 ((int_prime_dvd_mul hwp (by simpa [denTb, sq] using hd)).elim id id)
      have hdenTb_ne : denTb ≠ 0 := pow_ne_zero 2 hdenTb0_ne
      have hTb_int : (b - 1) ^ 4 / b ^ 2 = (numTb : ℚ) / (denTb : ℚ) := by
        rw [hTb_sq, hTb0_int, div_pow]; dsimp [numTb, denTb]; push_cast; rfl
      let uOut : ℤ := pA * denTb - (w : ℤ) ^ eA * qA * numTb
      let vOut : ℤ := qA * denTb
      have hw_pow : (w : ℤ) ∣ (w : ℤ) ^ eA := dvd_pow_self (w : ℤ) (by omega)
      have hnw_uOut : ¬ ((w : ℤ) ∣ uOut) := by
        intro hd
        have hpad : (w : ℤ) ∣ (pA * denTb) := by
          have hid : pA * denTb = uOut + (w : ℤ) ^ eA * qA * numTb := by dsimp [uOut]; ring
          rw [hid]; exact dvd_add hd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hw_pow qA) _)
        exact (int_prime_dvd_mul hwp hpad).elim hnw_pA hnw_denTb
      refine ⟨eA, uOut, vOut, heA, hnw_uOut,
        fun hd => (int_prime_dvd_mul hwp hd).elim hnw_qA hnw_denTb,
        mul_ne_zero hqA_ne hdenTb_ne, ?_⟩
      have hdenTb_q : (denTb : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdenTb_ne
      rw [hTA_pole, hTb_int]
      dsimp [uOut, vOut]; field_simp [hw_q, hqA_q, hdenTb_q]; push_cast; ring
    · -- Both `T_A` (pole `eA ≥ 1`) and `T_b` (pole `eb = 2 * eb0 ≥ 2`) have strict poles!
      let eb : ℕ := 2 * eb0
      let pb : ℤ := pb0 ^ 2
      let qb : ℤ := qb0 ^ 2
      have heb : 1 ≤ eb := by dsimp [eb]; omega
      have hnw_pb : ¬ ((w : ℤ) ∣ pb) := fun hd =>
        hnw_pb0 ((int_prime_dvd_mul hwp (by simpa [pb, sq] using hd)).elim id id)
      have hnw_qb : ¬ ((w : ℤ) ∣ qb) := fun hd =>
        hnw_qb0 ((int_prime_dvd_mul hwp (by simpa [qb, sq] using hd)).elim id id)
      have hqb_ne : qb ≠ 0 := pow_ne_zero 2 hqb0_ne
      have hqb_q : (qb : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hqb_ne
      have hTb_pole : (b - 1) ^ 4 / b ^ 2 = (pb : ℚ) / ((w : ℚ) ^ eb * (qb : ℚ)) := by
        rw [hTb_sq, hTb0_pole, div_pow, mul_pow, ← pow_mul, mul_comm eb0 2]
        dsimp [eb, pb, qb]; push_cast; rfl
      rcases lt_trichotomy eA eb with hlt | heq_e | hgt
      · -- `eA < eb`: pole order is `eb`!
        let d : ℕ := eb - eA
        have hd_pos : 1 ≤ d := by omega
        have hd_add : eA + d = eb := by omega
        have hw_pow : (w : ℤ) ∣ (w : ℤ) ^ d := dvd_pow_self (w : ℤ) (by omega)
        let uOut : ℤ := (w : ℤ) ^ d * pA * qb - pb * qA
        let vOut : ℤ := qA * qb
        have hnw_uOut : ¬ ((w : ℤ) ∣ uOut) := by
          intro hdvd
          have hpq : (w : ℤ) ∣ (pb * qA) := by
            have hid : pb * qA = (w : ℤ) ^ d * pA * qb - uOut := by dsimp [uOut]; ring
            rw [hid]; exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hw_pow pA) qb) hdvd
          exact (int_prime_dvd_mul hwp hpq).elim hnw_pb hnw_qA
        refine ⟨eb, uOut, vOut, heb, hnw_uOut,
          fun hd => (int_prime_dvd_mul hwp hd).elim hnw_qA hnw_qb,
          mul_ne_zero hqA_ne hqb_ne, ?_⟩
        rw [hTA_pole, hTb_pole, ← hd_add, pow_add]
        dsimp [uOut, vOut]; field_simp [hw_q, hqA_q, hqb_q]; push_cast; ring
      · -- `eA = eb`: equal pole order — cancellation mod `w` is refuted by `not_local_square_congruence_at_ramified_odd`!
        have hTb_pole' : (b - 1) ^ 4 / b ^ 2 = (pb : ℚ) / ((w : ℚ) ^ eA * (qb : ℚ)) := by
          rwa [← heq_e] at hTb_pole
        let uOut : ℤ := pA * qb - pb * qA
        let vOut : ℤ := qA * qb
        have hpA_ne : pA ≠ 0 := fun h0 => hnw_pA (h0 ▸ dvd_zero _)
        have hpA_q : (pA : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hpA_ne
        have hnw_uOut : ¬ ((w : ℤ) ∣ uOut) := by
          intro hdvd
          let qTest : ℚ := (A * (b - 1) ^ 2) / ((A - 1) * b)
          apply not_local_square_congruence_at_ramified_odd hram (q := qTest)
          refine ⟨-uOut, pA * qb, dvd_neg.mpr hdvd,
            fun h => (int_prime_dvd_mul hwp h).elim hnw_pA hnw_qb,
            mul_ne_zero hpA_ne hqb_ne, ?_⟩
          have hdiff_eq :
              (A - 1) ^ 2 / A - (b - 1) ^ 4 / b ^ 2 =
                (uOut : ℚ) / ((w : ℚ) ^ eA * ((qA : ℚ) * (qb : ℚ))) := by
            rw [hTA_pole, hTb_pole']; dsimp [uOut]; field_simp [hw_q, hqA_q, hqb_q]; push_cast; ring
          have hratio :
              (((-uOut : ℤ) : ℚ) / ((pA * qb : ℤ) : ℚ)) =
                -(((A - 1) ^ 2 / A - (b - 1) ^ 4 / b ^ 2) / ((A - 1) ^ 2 / A)) := by
            rw [hdiff_eq, hTA_pole]
            push_cast; field_simp [hw_q, hqA_q, hqb_q, hpA_q]
          rw [hratio]
          dsimp [qTest]
          field_simp [hA_ne, hA1_ne, hb_ne]
          ring
        refine ⟨eA, uOut, vOut, heA, hnw_uOut,
          fun hd => (int_prime_dvd_mul hwp hd).elim hnw_qA hnw_qb,
          mul_ne_zero hqA_ne hqb_ne, ?_⟩
        rw [hTA_pole, hTb_pole']
        dsimp [uOut, vOut]; field_simp [hw_q, hqA_q, hqb_q]; push_cast; ring
      · -- `eb < eA`: pole order is `eA`!
        let d : ℕ := eA - eb
        have hd_pos : 1 ≤ d := by omega
        have hd_add : eb + d = eA := by omega
        have hw_pow : (w : ℤ) ∣ (w : ℤ) ^ d := dvd_pow_self (w : ℤ) (by omega)
        let uOut : ℤ := pA * qb - (w : ℤ) ^ d * pb * qA
        let vOut : ℤ := qA * qb
        have hnw_uOut : ¬ ((w : ℤ) ∣ uOut) := by
          intro hdvd
          have hpq : (w : ℤ) ∣ (pA * qb) := by
            have hid : pA * qb = uOut + (w : ℤ) ^ d * pb * qA := by dsimp [uOut]; ring
            rw [hid]; exact dvd_add hdvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hw_pow pb) qA)
          exact (int_prime_dvd_mul hwp hpq).elim hnw_pA hnw_qb
        refine ⟨eA, uOut, vOut, heA, hnw_uOut,
          fun hd => (int_prime_dvd_mul hwp hd).elim hnw_qA hnw_qb,
          mul_ne_zero hqA_ne hqb_ne, ?_⟩
        rw [hTA_pole, hTb_pole, ← hd_add, pow_add]
        dsimp [uOut, vOut]; field_simp [hw_q, hqA_q, hqb_q]; push_cast; ring

/-- **Universal Odd-Ramified Soundness of `cBridge`**:
Whenever `A ∈ 5 + 8 ℤ_{(2)}`, `b ≠ 0`, `(A, 2 * b)_ℚ` ramifies at an odd prime `w`, and `x ∈ ℤ_{(w)}`,
the trace target `cBridge A b x` cannot be `w`-integral (`¬ IsLocalInt w (cBridge A b x)`). -/
theorem not_isLocalInt_cBridge_of_ramified_odd {w : ℕ} {A b x : ℚ}
    (hA_dyadic : IsDyadicFiveModEight A)
    (hb_ne : b ≠ 0)
    (hram : IsLocallyRamifiedOdd w A (2 * b))
    (hx : IsLocalInt w x) :
    ¬ IsLocalInt w (cBridge A b x) := by
  have hwp : w.Prime := hram.1
  have hw_q : (w : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hwp.ne_zero
  obtain ⟨e1, u1, v1, hnw_u1, hnw_v1, hv1_ne, hF1⟩ :=
    cBridge_first_factor_nonpos_val hA_dyadic hram hx
  obtain ⟨e2, u2, v2, he2, hnw_u2, hnw_v2, hv2_ne, hF2⟩ :=
    cBridge_second_factor_strict_pole hA_dyadic hb_ne hram
  rintro ⟨u, v, hnw_v, hv_ne, hc_eq⟩
  have hv1_q : (v1 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hv1_ne
  have hv2_q : (v2 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hv2_ne
  have hv_q : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hv_ne
  have hprod_q :
      ((u1 : ℚ) * (u2 : ℚ)) * (v : ℚ) =
        (w : ℚ) ^ (e1 + e2) * ((v1 : ℚ) * (v2 : ℚ)) * (u : ℚ) := by
    have hcb : cBridge A b x =
        ((u1 : ℚ) * (u2 : ℚ)) / ((w : ℚ) ^ (e1 + e2) * ((v1 : ℚ) * (v2 : ℚ))) := by
      unfold cBridge
      rw [hF1, hF2, pow_add]
      field_simp [hw_q, hv1_q, hv2_q]
    rw [hc_eq] at hcb
    have hcross0 := (div_eq_div_iff hv_q
      (mul_ne_zero (pow_ne_zero _ hw_q) (mul_ne_zero hv1_q hv2_q))).mp hcb
    linarith
  have hprod_z : (u1 * u2) * v = (w : ℤ) ^ (e1 + e2) * (v1 * v2) * u := by
    exact_mod_cast hprod_q
  have hw_dvd : (w : ℤ) ∣ ((u1 * u2) * v) := by
    rw [hprod_z]
    exact dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_pow_self (w : ℤ) (by omega)) (v1 * v2)) u
  rcases int_prime_dvd_mul hwp hw_dvd with hu12 | hwv
  · exact (int_prime_dvd_mul hwp hu12).elim hnw_u1 hnw_u2
  · exact hnw_v hwv

/-! ## Section 3: `{2, w}`-adic Valuation Bounds on `cBridge` for Completeness -/

/-- **Dyadic Valuation Bound on `cBridge`**:
Whenever `A ∈ 5 + 8 ℤ_{(2)}`, `b` is an odd `2`-adic unit, and `IsLocalInt 2 x`, we have
`IsLocalInt 2 (cBridge A b x / 16)`. -/
theorem isLocalInt_two_cBridge_div_sixteen {A b x : ℚ} {ubTwo vbTwo : ℤ}
    (hA : IsDyadicFiveModEight A)
    (hub : ¬ ((2 : ℤ) ∣ ubTwo)) (hvb : ¬ ((2 : ℤ) ∣ vbTwo))
    (hb : b = (ubTwo : ℚ) / (vbTwo : ℚ))
    (hx : IsLocalInt 2 x) :
    IsLocalInt 2 (cBridge A b x / 16) := by
  rcases hA with ⟨_, kA, vA, hvA_odd, hvA_ne, hA_eq⟩
  rcases hx with ⟨ux, vx, hvx_odd, hvx_ne, hx_eq⟩
  have hvA_q : (vA : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hvA_ne
  have hvx_q : (vx : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hvx_ne
  have hub_ne : ubTwo ≠ 0 := fun h0 => hub (h0 ▸ dvd_zero 2)
  have hvb_ne : vbTwo ≠ 0 := fun h0 => hvb (h0 ▸ dvd_zero 2)
  have hub_q : (ubTwo : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hub_ne
  have hvb_q : (vbTwo : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hvb_ne
  let uA : ℤ := 5 * vA + 8 * kA
  have huA_odd : ¬ ((2 : ℤ) ∣ uA) := by
    intro hd
    have hm := Int.emod_eq_zero_of_dvd hd
    dsimp [uA] at hm; omega
  have huA_ne : uA ≠ 0 := fun h0 => huA_odd (h0 ▸ dvd_zero 2)
  have huA_q : (uA : ℚ) ≠ 0 := Int.cast_ne_zero.mpr huA_ne
  -- Factor 1: `F1 = (A - 1) / ((2 * x^2 - 1)^2 - A)` is in `ℤ_{(2)}`!
  let zNum : ℤ := 2 * ux ^ 2 - vx ^ 2
  let zDen : ℤ := vx ^ 2
  have hzDen_odd : ¬ ((2 : ℤ) ∣ zDen) := fun hd =>
    hvx_odd ((int_prime_dvd_mul Nat.prime_two (by simpa [zDen, sq] using hd)).elim id id)
  have hzNum_odd : ¬ ((2 : ℤ) ∣ zNum) := by
    intro hd
    have : (2 : ℤ) ∣ zDen := by
      have hid : zDen = 2 * ux ^ 2 - zNum := by dsimp [zNum, zDen]; ring
      rw [hid]; exact dvd_sub (dvd_mul_right 2 _) hd
    exact hzDen_odd this
  have hzNum_sq8 : zNum ^ 2 % 8 = 1 := odd_sq_mod_eight_int hzNum_odd
  have hzDen_sq8 : zDen ^ 2 % 8 = 1 := odd_sq_mod_eight_int hzDen_odd
  let rawDen : ℤ := vA * zNum ^ 2 - uA * zDen ^ 2
  have hfour_dvd_raw : (4 : ℤ) ∣ rawDen := by
    apply Int.dvd_of_emod_eq_zero
    dsimp [rawDen, uA]
    have h1 : zNum ^ 2 % 4 = 1 := by omega
    have h2 : zDen ^ 2 % 4 = 1 := by omega
    have hr : (vA * zNum ^ 2 - (5 * vA + 8 * kA) * zDen ^ 2) =
        vA * (zNum ^ 2 - zDen ^ 2) - 4 * (vA + 2 * kA) * zDen ^ 2 := by ring
    rw [hr]
    have hdiff4 : (zNum ^ 2 - zDen ^ 2) % 4 = 0 := by omega
    rcases Int.dvd_of_emod_eq_zero hdiff4 with ⟨m4, hm4⟩
    rw [hm4]
    have : vA * (4 * m4) - 4 * (vA + 2 * kA) * zDen ^ 2 =
        4 * (vA * m4 - (vA + 2 * kA) * zDen ^ 2) := by ring
    rw [this, Int.mul_emod_right]
  rcases hfour_dvd_raw with ⟨denF1, hraw_eq⟩
  have hdenF1_odd : ¬ ((2 : ℤ) ∣ denF1) := by
    intro hd2
    rcases hd2 with ⟨m2, hm2⟩
    have h8 : rawDen % 8 = 0 := by
      rw [hraw_eq, hm2]
      have : 4 * (2 * m2) = 8 * m2 := by ring
      rw [this, Int.mul_emod_right]
    dsimp [rawDen, uA] at h8
    obtain ⟨qN, hqN⟩ : ∃ qN : ℤ, zNum ^ 2 = 8 * qN + 1 := ⟨zNum ^ 2 / 8, by omega⟩
    obtain ⟨qD, hqD⟩ : ∃ qD : ℤ, zDen ^ 2 = 8 * qD + 1 := ⟨zDen ^ 2 / 8, by omega⟩
    have hlin :
        vA * zNum ^ 2 - (5 * vA + 8 * kA) * zDen ^ 2 =
          -4 * vA + 8 * (vA * qN - 5 * vA * qD - kA * (8 * qD + 1)) := by
      rw [hqN, hqD]; ring
    rw [hlin, Int.add_mul_emod_self_left] at h8
    have : ¬ (vA % 2 = 0) := fun h => hvA_odd (Int.dvd_of_emod_eq_zero h)
    omega
  have hdenF1_ne : denF1 ≠ 0 := fun h0 => hdenF1_odd (h0 ▸ dvd_zero 2)
  have hdenF1_q : (denF1 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdenF1_ne
  have hF1_loc : IsLocalInt 2 ((A - 1) / ((2 * x ^ 2 - 1) ^ 2 - A)) := by
    refine ⟨(vA + 2 * kA) * zDen ^ 2, denF1, hdenF1_odd, hdenF1_ne, ?_⟩
    have hraw_q : (vA : ℚ) * (zNum : ℚ) ^ 2 - (uA : ℚ) * (zDen : ℚ) ^ 2 = 4 * (denF1 : ℚ) := by
      exact_mod_cast hraw_eq
    have hden_val :
        (2 * x ^ 2 - 1) ^ 2 - A = (4 * (denF1 : ℚ)) / ((vA : ℚ) * (zDen : ℚ) ^ 2) := by
      rw [← hraw_q]
      dsimp [zNum, zDen, uA]
      rw [hx_eq, hA_eq]
      field_simp [hvx_q, hvA_q]; push_cast; ring
    have hnum_val : A - 1 = (4 * ((vA : ℚ) + 2 * (kA : ℚ))) / (vA : ℚ) := by
      rw [hA_eq]; field_simp [hvA_q]; push_cast; ring
    rw [hnum_val, hden_val]
    field_simp [hvA_q, hvx_q, hdenF1_q]
    dsimp [zDen]; push_cast; ring
  -- Factor 2a: `((A - 1)^2 / A) / 16` is in `ℤ_{(2)}`!
  have hTA_loc : IsLocalInt 2 (((A - 1) ^ 2 / A) / 16) := by
    refine ⟨(vA + 2 * kA) ^ 2, uA * vA,
      fun hd => (int_prime_dvd_mul Nat.prime_two hd).elim huA_odd hvA_odd,
      mul_ne_zero huA_ne hvA_ne, ?_⟩
    dsimp [uA] at huA_q ⊢
    rw [hA_eq]
    push_cast at huA_q ⊢
    field_simp [hvA_q, huA_q]; ring
  -- Factor 2b: `((b - 1)^4 / b^2) / 16` is in `ℤ_{(2)}`!
  have htwo_dvd_bdiff : (2 : ℤ) ∣ (ubTwo - vbTwo) := by
    apply Int.dvd_of_emod_eq_zero
    have h1 : ¬ (ubTwo % 2 = 0) := fun h => hub (Int.dvd_of_emod_eq_zero h)
    have h2 : ¬ (vbTwo % 2 = 0) := fun h => hvb (Int.dvd_of_emod_eq_zero h)
    omega
  rcases htwo_dvd_bdiff with ⟨kb, hkb⟩
  have hTb_loc : IsLocalInt 2 (((b - 1) ^ 4 / b ^ 2) / 16) := by
    refine ⟨kb ^ 4, ubTwo ^ 2 * vbTwo ^ 2,
      fun hd => (int_prime_dvd_mul Nat.prime_two hd).elim
        (fun h1 => hub ((int_prime_dvd_mul Nat.prime_two (by simpa [sq] using h1)).elim id id))
        (fun h2 => hvb ((int_prime_dvd_mul Nat.prime_two (by simpa [sq] using h2)).elim id id)),
      mul_ne_zero (pow_ne_zero 2 hub_ne) (pow_ne_zero 2 hvb_ne), ?_⟩
    have hkb_q : (ubTwo : ℚ) - (vbTwo : ℚ) = 2 * (kb : ℚ) := by exact_mod_cast hkb
    have hb1 : b - 1 = (2 * (kb : ℚ)) / (vbTwo : ℚ) := by
      rw [hb, ← hkb_q]; field_simp [hvb_q]
    rw [hb1, hb]
    field_simp [hub_q, hvb_q]; push_cast; ring
  have hsplit :
      cBridge A b x / 16 =
        ((A - 1) / ((2 * x ^ 2 - 1) ^ 2 - A)) *
          ((((A - 1) ^ 2 / A) / 16) + -(((b - 1) ^ 4 / b ^ 2) / 16)) := by
    unfold cBridge; ring
  rw [hsplit]
  exact isLocalInt_mul Nat.prime_two hF1_loc
    (isLocalInt_add Nat.prime_two hTA_loc (isLocalInt_neg hTb_loc))

/-- **Odd-Prime Valuation Bound on `cBridge` (Regime 1: `A` unit, `b` simple zero `v_w(b) = 1`)**:
Whenever `w` is an odd prime, `¬ IsLocalInt w x`, `A = uAW / vAW` is a `w`-unit, and
`b = w * (ubW / vbW)` with `w ∤ ubW, vbW`, we have `IsLocalInt w (cBridge A b x / w^2)`. -/
theorem isLocalInt_odd_cBridge_div_sq_unit_pole {w : ℕ} {A b x : ℚ} {uAW vAW ubW vbW : ℤ}
    (hwp : w.Prime) (hwne2 : w ≠ 2)
    (hx : ¬ IsLocalInt w x)
    (huA : ¬ ((w : ℤ) ∣ uAW)) (hvA : ¬ ((w : ℤ) ∣ vAW))
    (hA : A = (uAW : ℚ) / (vAW : ℚ))
    (hub : ¬ ((w : ℤ) ∣ ubW)) (hvb : ¬ ((w : ℤ) ∣ vbW))
    (hb : b = (w : ℚ) * ((ubW : ℚ) / (vbW : ℚ))) :
    IsLocalInt w (cBridge A b x / (w : ℚ) ^ 2) := by
  have hw_dvd_den : w ∣ x.den := by
    by_contra hnd
    exact hx ((isLocalInt_iff_not_dvd_den hwp x).mpr hnd)
  rcases hw_dvd_den with ⟨kx, hkx⟩
  have hkx_pos : 0 < kx := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at hkx; exact x.den_nz hkx
  have hnw_xnum : ¬ ((w : ℤ) ∣ x.num) := by
    intro hd
    have hg : w ∣ Nat.gcd x.num.natAbs x.den :=
      Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hd) ⟨kx, hkx⟩
    rw [x.reduced] at hg
    exact hwp.not_dvd_one hg
  have hnot_w_2 : ¬ ((w : ℤ) ∣ (2 : ℤ)) := fun hd =>
    hwne2 ((Nat.dvd_prime Nat.prime_two).mp (Int.ofNat_dvd.mp hd) |>.resolve_left hwp.ne_one)
  have huA_ne : uAW ≠ 0 := fun h0 => huA (h0 ▸ dvd_zero _)
  have hvA_ne : vAW ≠ 0 := fun h0 => hvA (h0 ▸ dvd_zero _)
  have hub_ne : ubW ≠ 0 := fun h0 => hub (h0 ▸ dvd_zero _)
  have hvb_ne : vbW ≠ 0 := fun h0 => hvb (h0 ▸ dvd_zero _)
  have hw_q : (w : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hwp.ne_zero
  have hkx_q : (kx : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hkx_pos)
  have huA_q : (uAW : ℚ) ≠ 0 := Int.cast_ne_zero.mpr huA_ne
  have hvA_q : (vAW : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hvA_ne
  have hub_q : (ubW : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hub_ne
  have hvb_q : (vbW : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hvb_ne
  -- `F1 / w^4` is `w`-integral:
  let denF1 : ℤ := (2 * x.num ^ 2 - (w : ℤ) ^ 2 * (kx : ℤ) ^ 2) ^ 2 * vAW -
      (w : ℤ) ^ 4 * (kx : ℤ) ^ 4 * uAW
  have hnw_denF1 : ¬ ((w : ℤ) ∣ denF1) := by
    intro hd
    have hlead : (w : ℤ) ∣ (4 * x.num ^ 4 * vAW) := by
      have hid : 4 * x.num ^ 4 * vAW =
          denF1 + (w : ℤ) * ((w : ℤ) * (kx : ℤ) ^ 2 *
            ((4 * x.num ^ 2 - (w : ℤ) ^ 2 * (kx : ℤ) ^ 2) * vAW +
              (w : ℤ) ^ 2 * (kx : ℤ) ^ 2 * uAW)) := by
        dsimp [denF1]; ring
      rw [hid]; exact dvd_add hd (dvd_mul_right (w : ℤ) _)
    rcases int_prime_dvd_mul hwp hlead with h4x | hv
    · rcases int_prime_dvd_mul hwp h4x with h4 | hx4
      · exact (int_prime_dvd_mul hwp (by simpa [ show (4 : ℤ) = 2 * 2 by norm_num ] using h4)).elim
          hnot_w_2 hnot_w_2
      · have hx2 := (int_prime_dvd_mul hwp (by simpa [show x.num ^ 4 = x.num ^ 2 * x.num ^ 2 by ring] using hx4)).elim id id
        exact hnw_xnum ((int_prime_dvd_mul hwp (by simpa [sq] using hx2)).elim id id)
    · exact hvA hv
  have hdenF1_ne : denF1 ≠ 0 := fun h0 => hnw_denF1 (h0 ▸ dvd_zero _)
  have hdenF1_q : (denF1 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdenF1_ne
  have hF1_loc : IsLocalInt w (((A - 1) / ((2 * x ^ 2 - 1) ^ 2 - A)) / (w : ℚ) ^ 4) := by
    refine ⟨(uAW - vAW) * (kx : ℤ) ^ 4, denF1, hnw_denF1, hdenF1_ne, ?_⟩
    have hx_frac : x = (x.num : ℚ) / ((w : ℚ) * (kx : ℚ)) := by
      conv_lhs => rw [← Rat.num_div_den x]
      rw [hkx]; push_cast; rfl
    have hnum_eq : A - 1 = ((uAW : ℚ) - (vAW : ℚ)) / (vAW : ℚ) := by
      rw [hA]; field_simp [hvA_q]
    have hden_eq :
        (2 * x ^ 2 - 1) ^ 2 - A =
          (denF1 : ℚ) / ((w : ℚ) ^ 4 * (kx : ℚ) ^ 4 * (vAW : ℚ)) := by
      rw [hx_frac, hA]
      dsimp [denF1]
      field_simp [hw_q, hkx_q, hvA_q]
      push_cast; ring
    rw [hnum_eq, hden_eq]
    field_simp [hw_q, hkx_q, hvA_q, hdenF1_q]
    push_cast; ring
  -- `w^2 * F2` is `w`-integral:
  have hTA_loc : IsLocalInt w ((w : ℚ) ^ 2 * ((A - 1) ^ 2 / A)) := by
    refine ⟨(w : ℤ) ^ 2 * (uAW - vAW) ^ 2, uAW * vAW,
      fun hd => (int_prime_dvd_mul hwp hd).elim huA hvA,
      mul_ne_zero huA_ne hvA_ne, ?_⟩
    rw [hA]; field_simp [huA_q, hvA_q]; push_cast; ring
  have hTb_loc : IsLocalInt w ((w : ℚ) ^ 2 * ((b - 1) ^ 4 / b ^ 2)) := by
    refine ⟨((w : ℤ) * ubW - vbW) ^ 4, ubW ^ 2 * vbW ^ 2,
      fun hd => (int_prime_dvd_mul hwp hd).elim
        (fun h1 => hub ((int_prime_dvd_mul hwp (by simpa [sq] using h1)).elim id id))
        (fun h2 => hvb ((int_prime_dvd_mul hwp (by simpa [sq] using h2)).elim id id)),
      mul_ne_zero (pow_ne_zero 2 hub_ne) (pow_ne_zero 2 hvb_ne), ?_⟩
    rw [hb]; field_simp [hw_q, hub_q, hvb_q]; push_cast; ring
  have hsplit :
      cBridge A b x / (w : ℚ) ^ 2 =
        (((A - 1) / ((2 * x ^ 2 - 1) ^ 2 - A)) / (w : ℚ) ^ 4) *
          ((w : ℚ) ^ 2 * ((A - 1) ^ 2 / A) + -((w : ℚ) ^ 2 * ((b - 1) ^ 4 / b ^ 2))) := by
    unfold cBridge; field_simp [hw_q]; ring
  rw [hsplit]
  exact isLocalInt_mul hwp hF1_loc (isLocalInt_add hwp hTA_loc (isLocalInt_neg hTb_loc))

/-- **Odd-Prime Valuation Bound on `cBridge` (Regime 2: `A` simple pole `v_w(A) = -1`, `b` unit)**:
Whenever `w` is an odd prime, `¬ IsLocalInt w x`, `A = numA / (w * qDen)` (`w ∤ numA, qDen`), and
`b = ubW / vbW` (`w ∤ ubW, vbW`), we have `IsLocalInt w (cBridge A b x / w^2)`. -/
theorem isLocalInt_odd_cBridge_div_sq_pole_unit {w : ℕ} {A b x : ℚ} {numA qDen ubW vbW : ℤ}
    (hwp : w.Prime) (hwne2 : w ≠ 2)
    (hx : ¬ IsLocalInt w x)
    (hnumA : ¬ ((w : ℤ) ∣ numA)) (hqDen : ¬ ((w : ℤ) ∣ qDen))
    (hA : A = (numA : ℚ) / ((w : ℚ) * (qDen : ℚ)))
    (hub : ¬ ((w : ℤ) ∣ ubW)) (hvb : ¬ ((w : ℤ) ∣ vbW))
    (hb : b = (ubW : ℚ) / (vbW : ℚ)) :
    IsLocalInt w (cBridge A b x / (w : ℚ) ^ 2) := by
  have hw_dvd_den : w ∣ x.den := by
    by_contra hnd
    exact hx ((isLocalInt_iff_not_dvd_den hwp x).mpr hnd)
  rcases hw_dvd_den with ⟨kx, hkx⟩
  have hkx_pos : 0 < kx := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at hkx; exact x.den_nz hkx
  have hnw_xnum : ¬ ((w : ℤ) ∣ x.num) := by
    intro hd
    have hg : w ∣ Nat.gcd x.num.natAbs x.den :=
      Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hd) ⟨kx, hkx⟩
    rw [x.reduced] at hg
    exact hwp.not_dvd_one hg
  have hnot_w_2 : ¬ ((w : ℤ) ∣ (2 : ℤ)) := fun hd =>
    hwne2 ((Nat.dvd_prime Nat.prime_two).mp (Int.ofNat_dvd.mp hd) |>.resolve_left hwp.ne_one)
  have hnumA_ne : numA ≠ 0 := fun h0 => hnumA (h0 ▸ dvd_zero _)
  have hqDen_ne : qDen ≠ 0 := fun h0 => hqDen (h0 ▸ dvd_zero _)
  have hub_ne : ubW ≠ 0 := fun h0 => hub (h0 ▸ dvd_zero _)
  have hvb_ne : vbW ≠ 0 := fun h0 => hvb (h0 ▸ dvd_zero _)
  have hw_q : (w : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hwp.ne_zero
  have hkx_q : (kx : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hkx_pos)
  have hnumA_q : (numA : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hnumA_ne
  have hqDen_q : (qDen : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hqDen_ne
  have hub_q : (ubW : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hub_ne
  have hvb_q : (vbW : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hvb_ne
  -- `F1 / w^3` is `w`-integral:
  let denF1 : ℤ := (2 * x.num ^ 2 - (w : ℤ) ^ 2 * (kx : ℤ) ^ 2) ^ 2 * qDen -
      (w : ℤ) ^ 3 * (kx : ℤ) ^ 4 * numA
  have hnw_denF1 : ¬ ((w : ℤ) ∣ denF1) := by
    intro hd
    have hlead : (w : ℤ) ∣ (4 * x.num ^ 4 * qDen) := by
      have hid : 4 * x.num ^ 4 * qDen =
          denF1 + (w : ℤ) * ((w : ℤ) * (kx : ℤ) ^ 2 *
            ((4 * x.num ^ 2 - (w : ℤ) ^ 2 * (kx : ℤ) ^ 2) * qDen +
              (w : ℤ) * (kx : ℤ) ^ 2 * numA)) := by
        dsimp [denF1]; ring
      rw [hid]; exact dvd_add hd (dvd_mul_right (w : ℤ) _)
    rcases int_prime_dvd_mul hwp hlead with h4x | hq
    · rcases int_prime_dvd_mul hwp h4x with h4 | hx4
      · exact (int_prime_dvd_mul hwp (by simpa [show (4 : ℤ) = 2 * 2 by norm_num] using h4)).elim
          hnot_w_2 hnot_w_2
      · have hx2 := (int_prime_dvd_mul hwp
          (by simpa [show x.num ^ 4 = x.num ^ 2 * x.num ^ 2 by ring] using hx4)).elim id id
        exact hnw_xnum ((int_prime_dvd_mul hwp (by simpa [sq] using hx2)).elim id id)
    · exact hqDen hq
  have hdenF1_ne : denF1 ≠ 0 := fun h0 => hnw_denF1 (h0 ▸ dvd_zero _)
  have hdenF1_q : (denF1 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdenF1_ne
  have hF1_loc : IsLocalInt w (((A - 1) / ((2 * x ^ 2 - 1) ^ 2 - A)) / (w : ℚ) ^ 3) := by
    refine ⟨(numA - (w : ℤ) * qDen) * (kx : ℤ) ^ 4, denF1, hnw_denF1, hdenF1_ne, ?_⟩
    have hx_frac : x = (x.num : ℚ) / ((w : ℚ) * (kx : ℚ)) := by
      conv_lhs => rw [← Rat.num_div_den x]
      rw [hkx]; push_cast; rfl
    have hnum_eq :
        A - 1 = ((numA : ℚ) - (w : ℚ) * (qDen : ℚ)) / ((w : ℚ) * (qDen : ℚ)) := by
      rw [hA]; field_simp [hw_q, hqDen_q]
    have hden_eq :
        (2 * x ^ 2 - 1) ^ 2 - A =
          (denF1 : ℚ) / ((w : ℚ) ^ 4 * (kx : ℚ) ^ 4 * (qDen : ℚ)) := by
      rw [hx_frac, hA]
      dsimp [denF1]
      field_simp [hw_q, hkx_q, hqDen_q]
      push_cast; ring
    rw [hnum_eq, hden_eq]
    field_simp [hw_q, hkx_q, hqDen_q, hdenF1_q]
    push_cast; ring
  -- `w * F2` is `w`-integral:
  have hTA_loc : IsLocalInt w ((w : ℚ) * ((A - 1) ^ 2 / A)) := by
    refine ⟨(numA - (w : ℤ) * qDen) ^ 2, numA * qDen,
      fun hd => (int_prime_dvd_mul hwp hd).elim hnumA hqDen,
      mul_ne_zero hnumA_ne hqDen_ne, ?_⟩
    rw [hA]; field_simp [hw_q, hnumA_q, hqDen_q]; push_cast; ring
  have hTb_loc : IsLocalInt w ((w : ℚ) * ((b - 1) ^ 4 / b ^ 2)) := by
    refine ⟨(w : ℤ) * (ubW - vbW) ^ 4, ubW ^ 2 * vbW ^ 2,
      fun hd => (int_prime_dvd_mul hwp hd).elim
        (fun h1 => hub ((int_prime_dvd_mul hwp (by simpa [sq] using h1)).elim id id))
        (fun h2 => hvb ((int_prime_dvd_mul hwp (by simpa [sq] using h2)).elim id id)),
      mul_ne_zero (pow_ne_zero 2 hub_ne) (pow_ne_zero 2 hvb_ne), ?_⟩
    rw [hb]; field_simp [hub_q, hvb_q]; push_cast; ring
  have hsplit :
      cBridge A b x / (w : ℚ) ^ 2 =
        (((A - 1) / ((2 * x ^ 2 - 1) ^ 2 - A)) / (w : ℚ) ^ 3) *
          ((w : ℚ) * ((A - 1) ^ 2 / A) + -((w : ℚ) * ((b - 1) ^ 4 / b ^ 2))) := by
    unfold cBridge; field_simp [hw_q]; ring
  rw [hsplit]
  exact isLocalInt_mul hwp hF1_loc (isLocalInt_add hwp hTA_loc (isLocalInt_neg hTb_loc))

/-! ## Section 4: Six-Variable Integer Polynomial Compiler and `fiveUnknownComplementPoly` -/

/-- Rational expression represented as an explicit numerator/denominator pair of six-variable
integer polynomials (`MvPolynomial (Fin 6) ℤ`). -/
structure RatPolyExpr where
  num : MvPolynomial (Fin 6) ℤ
  den : MvPolynomial (Fin 6) ℤ

/-- Predicate stating that `f : RatPolyExpr` has non-vanishing denominator at `v : Fin 6 → ℚ` and
evaluates to `val : ℚ`. -/
def RatPolyRepresents (f : RatPolyExpr) (v : Fin 6 → ℚ) (val : ℚ) : Prop :=
  MvPolynomial.aeval v f.den ≠ 0 ∧
    MvPolynomial.aeval v f.num / MvPolynomial.aeval v f.den = val

/-- Constant integer expression `n / 1`. -/
noncomputable def ratPolyConst (n : ℤ) : RatPolyExpr :=
  ⟨MvPolynomial.C n, 1⟩

/-- Constant rational expression `n / d`. -/
noncomputable def ratPolyFrac (n d : ℤ) : RatPolyExpr :=
  ⟨MvPolynomial.C n, MvPolynomial.C d⟩

/-- Coordinate variable expression `X_i / 1`. -/
noncomputable def ratPolyVar (i : Fin 6) : RatPolyExpr :=
  ⟨MvPolynomial.X i, 1⟩

/-- Addition of rational polynomial expressions. -/
noncomputable def ratPolyAdd (f g : RatPolyExpr) : RatPolyExpr :=
  ⟨f.num * g.den + g.num * f.den, f.den * g.den⟩

/-- Subtraction of rational polynomial expressions. -/
noncomputable def ratPolySub (f g : RatPolyExpr) : RatPolyExpr :=
  ⟨f.num * g.den - g.num * f.den, f.den * g.den⟩

/-- Multiplication of rational polynomial expressions. -/
noncomputable def ratPolyMul (f g : RatPolyExpr) : RatPolyExpr :=
  ⟨f.num * g.num, f.den * g.den⟩

/-- Division of rational polynomial expressions. -/
noncomputable def ratPolyDiv (f g : RatPolyExpr) : RatPolyExpr :=
  ⟨f.num * g.den, f.den * g.num⟩

/-- Square of a rational polynomial expression. -/
noncomputable def ratPolySq (f : RatPolyExpr) : RatPolyExpr :=
  ⟨f.num ^ 2, f.den ^ 2⟩

/-- Fourth power of a rational polynomial expression. -/
noncomputable def ratPolyFourthPow (f : RatPolyExpr) : RatPolyExpr :=
  ⟨f.num ^ 4, f.den ^ 4⟩

/-- Cleared integer polynomial `lhs.num * rhs.den - rhs.num * lhs.den ∈ ℤ[X_0, ..., X_5]`. -/
noncomputable def ratPolyClearEq (lhs rhs : RatPolyExpr) : MvPolynomial (Fin 6) ℤ :=
  lhs.num * rhs.den - rhs.num * lhs.den

lemma ratPolyRepresents_const (n : ℤ) (v : Fin 6 → ℚ) :
    RatPolyRepresents (ratPolyConst n) v (n : ℚ) := by
  refine ⟨by simp [ratPolyConst], ?_⟩
  simp [ratPolyConst]

lemma ratPolyRepresents_frac (n d : ℤ) (hd : (d : ℚ) ≠ 0) (v : Fin 6 → ℚ) :
    RatPolyRepresents (ratPolyFrac n d) v ((n : ℚ) / (d : ℚ)) := by
  refine ⟨by simpa [ratPolyFrac] using hd, ?_⟩
  simp [ratPolyFrac]

lemma ratPolyRepresents_var (i : Fin 6) (v : Fin 6 → ℚ) :
    RatPolyRepresents (ratPolyVar i) v (v i) := by
  refine ⟨by simp [ratPolyVar], ?_⟩
  simp [ratPolyVar]

lemma ratPolyRepresents_add {f g : RatPolyExpr} {v : Fin 6 → ℚ} {a b : ℚ}
    (hf : RatPolyRepresents f v a) (hg : RatPolyRepresents g v b) :
    RatPolyRepresents (ratPolyAdd f g) v (a + b) := by
  rcases hf with ⟨hfd, hfv⟩
  rcases hg with ⟨hgd, hgv⟩
  refine ⟨by simpa [ratPolyAdd, map_mul] using mul_ne_zero hfd hgd, ?_⟩
  dsimp [ratPolyAdd]
  simp only [map_add, map_mul]
  rw [← hfv, ← hgv]
  field_simp [hfd, hgd]

lemma ratPolyRepresents_sub {f g : RatPolyExpr} {v : Fin 6 → ℚ} {a b : ℚ}
    (hf : RatPolyRepresents f v a) (hg : RatPolyRepresents g v b) :
    RatPolyRepresents (ratPolySub f g) v (a - b) := by
  rcases hf with ⟨hfd, hfv⟩
  rcases hg with ⟨hgd, hgv⟩
  refine ⟨by simpa [ratPolySub, map_mul] using mul_ne_zero hfd hgd, ?_⟩
  dsimp [ratPolySub]
  simp only [map_sub, map_mul]
  rw [← hfv, ← hgv]
  field_simp [hfd, hgd]

lemma ratPolyRepresents_mul {f g : RatPolyExpr} {v : Fin 6 → ℚ} {a b : ℚ}
    (hf : RatPolyRepresents f v a) (hg : RatPolyRepresents g v b) :
    RatPolyRepresents (ratPolyMul f g) v (a * b) := by
  rcases hf with ⟨hfd, hfv⟩
  rcases hg with ⟨hgd, hgv⟩
  refine ⟨by simpa [ratPolyMul, map_mul] using mul_ne_zero hfd hgd, ?_⟩
  dsimp [ratPolyMul]
  simp only [map_mul]
  rw [← hfv, ← hgv, div_mul_div_comm]

lemma ratPolyRepresents_div {f g : RatPolyExpr} {v : Fin 6 → ℚ} {a b : ℚ}
    (hf : RatPolyRepresents f v a) (hg : RatPolyRepresents g v b) (hb : b ≠ 0) :
    RatPolyRepresents (ratPolyDiv f g) v (a / b) := by
  rcases hf with ⟨hfd, hfv⟩
  rcases hg with ⟨hgd, hgv⟩
  have hgn : MvPolynomial.aeval v g.num ≠ 0 := by
    intro h0
    rw [h0, zero_div] at hgv
    exact hb hgv.symm
  refine ⟨by simpa [ratPolyDiv, map_mul] using mul_ne_zero hfd hgn, ?_⟩
  dsimp [ratPolyDiv]
  simp only [map_mul]
  rw [← hfv, ← hgv]
  field_simp [hfd, hgd, hgn]

lemma ratPolyRepresents_sq {f : RatPolyExpr} {v : Fin 6 → ℚ} {a : ℚ}
    (hf : RatPolyRepresents f v a) :
    RatPolyRepresents (ratPolySq f) v (a ^ 2) := by
  rcases hf with ⟨hfd, hfv⟩
  refine ⟨by simpa [ratPolySq, map_pow] using pow_ne_zero 2 hfd, ?_⟩
  dsimp [ratPolySq]
  simp only [map_pow]
  rw [← hfv, div_pow]

lemma ratPolyRepresents_fourthPow {f : RatPolyExpr} {v : Fin 6 → ℚ} {a : ℚ}
    (hf : RatPolyRepresents f v a) :
    RatPolyRepresents (ratPolyFourthPow f) v (a ^ 4) := by
  rcases hf with ⟨hfd, hfv⟩
  refine ⟨by simpa [ratPolyFourthPow, map_pow] using pow_ne_zero 4 hfd, ?_⟩
  dsimp [ratPolyFourthPow]
  simp only [map_pow]
  rw [← hfv, div_pow]

lemma ratPolyClearEq_aeval_eq_zero_iff {lhs rhs : RatPolyExpr} {v : Fin 6 → ℚ} {a b : ℚ}
    (hlhs : RatPolyRepresents lhs v a) (hrhs : RatPolyRepresents rhs v b) :
    MvPolynomial.aeval v (ratPolyClearEq lhs rhs) = 0 ↔ a = b := by
  rcases hlhs with ⟨hld, hlv⟩
  rcases hrhs with ⟨hrd, hrv⟩
  dsimp [ratPolyClearEq]
  simp only [map_sub, map_mul]
  rw [sub_eq_zero, ← div_eq_div_iff hld hrd, hlv, hrv]

/-! ### Explicit `RatPolyExpr` ASTs for the Six Coordinates, Four Parameter Families, and `cBridge` -/

noncomputable def exprVarX : RatPolyExpr := ratPolyVar 0
noncomputable def exprVarT : RatPolyExpr := ratPolyVar 1
noncomputable def exprVarS : RatPolyExpr := ratPolyVar 2
noncomputable def exprVarY : RatPolyExpr := ratPolyVar 3
noncomputable def exprVarR : RatPolyExpr := ratPolyVar 4
noncomputable def exprVarSPrime : RatPolyExpr := ratPolyVar 5

/-- AST for `t^2 + t + 1`. -/
noncomputable def exprCycloDen : RatPolyExpr :=
  ratPolyAdd (ratPolyAdd (ratPolySq exprVarT) exprVarT) (ratPolyConst 1)

/-- AST for `t^2 + 3 * t + 1`. -/
noncomputable def exprSecondDen : RatPolyExpr :=
  ratPolyAdd (ratPolyAdd (ratPolySq exprVarT) (ratPolyMul (ratPolyConst 3) exprVarT))
    (ratPolyConst 1)

/-- AST for `aFirstParam t = 1 + (2 * t) / (t^2 + t + 1)`. -/
noncomputable def exprSmallAFirst : RatPolyExpr :=
  ratPolyAdd (ratPolyConst 1)
    (ratPolyDiv (ratPolyMul (ratPolyConst 2) exprVarT) exprCycloDen)

/-- AST for `1 + 4 * a^2` from any `a : RatPolyExpr`. -/
noncomputable def exprOneAddFourSq (aExpr : RatPolyExpr) : RatPolyExpr :=
  ratPolyAdd (ratPolyConst 1) (ratPolyMul (ratPolyConst 4) (ratPolySq aExpr))

/-- AST for `AFirstParam t = 1 + 4 * (aFirstParam t)^2`. -/
noncomputable def exprCapAFirst : RatPolyExpr :=
  exprOneAddFourSq exprSmallAFirst

/-- AST for `aSecondParam t = 1 + 2 * (-16 * t^2 - 13 * t - 8/3) / (t^2 + 3 * t + 1)`. -/
noncomputable def exprSmallASecond : RatPolyExpr :=
  ratPolyAdd (ratPolyConst 1)
    (ratPolyDiv
      (ratPolyMul (ratPolyConst 2)
        (ratPolySub
          (ratPolySub (ratPolyMul (ratPolyConst (-16)) (ratPolySq exprVarT))
            (ratPolyMul (ratPolyConst 13) exprVarT))
          (ratPolyFrac 8 3)))
      exprSecondDen)

/-- AST for `ASecondParam t = 1 + 4 * (aSecondParam t)^2`. -/
noncomputable def exprCapASecond : RatPolyExpr :=
  exprOneAddFourSq exprSmallASecond

/-- AST for `AThirdParam t = 5 + (8 * t^2) / (t^2 + t + 1)`. -/
noncomputable def exprCapAThird : RatPolyExpr :=
  ratPolyAdd (ratPolyConst 5)
    (ratPolyDiv (ratPolyMul (ratPolyConst 8) (ratPolySq exprVarT)) exprCycloDen)

/-- AST for `DLFourthParam t = 5 + (8 * t^2) / (5 * (t^2 + t + 1))`. -/
noncomputable def exprDLFourth : RatPolyExpr :=
  ratPolyAdd (ratPolyConst 5)
    (ratPolyDiv (ratPolyMul (ratPolyConst 8) (ratPolySq exprVarT))
      (ratPolyMul (ratPolyConst 5) exprCycloDen))

/-- AST for `dehomogB DL s = s^2 + s - (DL - 1) / 4`. -/
noncomputable def exprDehomogB (dlExpr : RatPolyExpr) : RatPolyExpr :=
  ratPolySub (ratPolyAdd (ratPolySq exprVarS) exprVarS)
    (ratPolyDiv (ratPolySub dlExpr (ratPolyConst 1)) (ratPolyConst 4))

/-- AST for `cBridge A b x`. -/
noncomputable def exprCBridge (aExpr bExpr : RatPolyExpr) : RatPolyExpr :=
  let zExpr := ratPolySub (ratPolyMul (ratPolyConst 2) (ratPolySq exprVarX)) (ratPolyConst 1)
  let firstFactor :=
    ratPolyDiv (ratPolySub aExpr (ratPolyConst 1)) (ratPolySub (ratPolySq zExpr) aExpr)
  let secondFactor :=
    ratPolySub
      (ratPolyDiv (ratPolySq (ratPolySub aExpr (ratPolyConst 1))) aExpr)
      (ratPolyDiv (ratPolyFourthPow (ratPolySub bExpr (ratPolyConst 1))) (ratPolySq bExpr))
  ratPolyMul firstFactor secondFactor

/-- Cleared integer polynomial for `τ = 0`:
`c^2 - A * y^2 - 16 * (2 * b) * (r^2 - A * s'^2) = 16`. -/
noncomputable def quatFactorTauZero (aExpr dlExpr : RatPolyExpr) : MvPolynomial (Fin 6) ℤ :=
  let bExpr := exprDehomogB dlExpr
  let bigBExpr := ratPolyMul (ratPolyConst 2) bExpr
  let cExpr := exprCBridge aExpr bExpr
  let lhs :=
    ratPolySub
      (ratPolySub (ratPolySq cExpr) (ratPolyMul aExpr (ratPolySq exprVarY)))
      (ratPolyMul (ratPolyMul (ratPolyConst 16) bigBExpr)
        (ratPolySub (ratPolySq exprVarR) (ratPolyMul aExpr (ratPolySq exprVarSPrime))))
  ratPolyClearEq lhs (ratPolyConst 16)

/-- Cleared integer polynomial for `τ = 2 * a / (1 + 4 * a^2)` (`A = 1 + 4 * a^2`):
`c^2 - A * y^2 - 16 * A * (2 * b) * (r^2 - A * s'^2) = 16 * A`. -/
noncomputable def quatFactorTauParam (smallAExpr dlExpr : RatPolyExpr) : MvPolynomial (Fin 6) ℤ :=
  let aExpr := exprOneAddFourSq smallAExpr
  let bExpr := exprDehomogB dlExpr
  let bigBExpr := ratPolyMul (ratPolyConst 2) bExpr
  let cExpr := exprCBridge aExpr bExpr
  let lhs :=
    ratPolySub
      (ratPolySub (ratPolySq cExpr) (ratPolyMul aExpr (ratPolySq exprVarY)))
      (ratPolyMul (ratPolyMul (ratPolyMul (ratPolyConst 16) aExpr) bigBExpr)
        (ratPolySub (ratPolySq exprVarR) (ratPolyMul aExpr (ratPolySq exprVarSPrime))))
  let rhs := ratPolyMul (ratPolyConst 16) aExpr
  ratPolyClearEq lhs rhs

/-- Cleared integer polynomial for `τ = 4`:
`(1 - 16 * A) * (c^2 - A * y^2) - 16 * (2 * b) * (r^2 - A * s'^2) = 16`. -/
noncomputable def quatFactorTauFour (aExpr dlExpr : RatPolyExpr) : MvPolynomial (Fin 6) ℤ :=
  let bExpr := exprDehomogB dlExpr
  let bigBExpr := ratPolyMul (ratPolyConst 2) bExpr
  let cExpr := exprCBridge aExpr bExpr
  let lhs :=
    ratPolySub
      (ratPolyMul (ratPolySub (ratPolyConst 1) (ratPolyMul (ratPolyConst 16) aExpr))
        (ratPolySub (ratPolySq cExpr) (ratPolyMul aExpr (ratPolySq exprVarY))))
      (ratPolyMul (ratPolyMul (ratPolyConst 16) bigBExpr)
        (ratPolySub (ratPolySq exprVarR) (ratPolyMul aExpr (ratPolySq exprVarSPrime))))
  ratPolyClearEq lhs (ratPolyConst 16)

/-- Dyadic three-square integer polynomial factor `Y_1^2 + Y_2^2 + Y_3^2 - (7 + 8 * X^2)`. -/
noncomputable def factorDyadicThreeSquares : MvPolynomial (Fin 6) ℤ :=
  ratPolyClearEq
    (ratPolyAdd (ratPolyAdd (ratPolySq exprVarT) (ratPolySq exprVarS)) (ratPolySq exprVarY))
    (ratPolyAdd (ratPolyConst 7) (ratPolyMul (ratPolyConst 8) (ratPolySq exprVarX)))

/-- Branch factor for `w = 3` and `w > 3` with `IsSquare (-3 : ZMod w)` (`A = AThirdParam t`, `DL = 5`, `τ = 4`). -/
noncomputable def factorThirdPoleTauFour : MvPolynomial (Fin 6) ℤ :=
  quatFactorTauFour exprCapAThird (ratPolyConst 5)

/-- Branch factor for `w = 5` (`A = AFirstParam t`, `DL = 29`, `τ = τ_param`). -/
noncomputable def factorAtFiveTauParam : MvPolynomial (Fin 6) ℤ :=
  quatFactorTauParam exprSmallAFirst (ratPolyConst 29)

/-- Branch factor for `A = AFirstParam t`, `DL = 5`, `τ = 0` (`w % 4 = 3`). -/
noncomputable def factorFirstParamTauZero : MvPolynomial (Fin 6) ℤ :=
  quatFactorTauZero exprCapAFirst (ratPolyConst 5)

/-- Branch factor for `A = AFirstParam t`, `DL = 5`, `τ = τ_param` (`w % 4 = 1`). -/
noncomputable def factorFirstParamTauParam : MvPolynomial (Fin 6) ℤ :=
  quatFactorTauParam exprSmallAFirst (ratPolyConst 5)

/-- Branch factor for `A = ASecondParam t`, `DL = 5`, `τ = 0` (`w % 4 = 3`). -/
noncomputable def factorSecondParamTauZero : MvPolynomial (Fin 6) ℤ :=
  quatFactorTauZero exprCapASecond (ratPolyConst 5)

/-- Branch factor for `A = ASecondParam t`, `DL = 5`, `τ = τ_param` (`w % 4 = 1`). -/
noncomputable def factorSecondParamTauParam : MvPolynomial (Fin 6) ℤ :=
  quatFactorTauParam exprSmallASecond (ratPolyConst 5)

/-- Branch factor for `A = 5`, `DL = DLFourthParam t`, `τ = 0` (`w % 4 = 3`). -/
noncomputable def factorFourthParamTauZero : MvPolynomial (Fin 6) ℤ :=
  quatFactorTauZero (ratPolyConst 5) exprDLFourth

/-- Branch factor for `A = 5 = 1 + 4 * 1^2`, `DL = DLFourthParam t`, `τ = 2 / 5` (`w % 4 = 1`). -/
noncomputable def factorFourthParamTauParam : MvPolynomial (Fin 6) ℤ :=
  quatFactorTauParam (ratPolyConst 1) exprDLFourth

/-- **The Explicit Six-Variable Integer Polynomial Defining `ℚ \ ℤ` over `ℚ` with Five Unknowns**:
product of the dyadic three-square factor and the eight odd-prime quaternion trace factors. -/
noncomputable def fiveUnknownComplementPoly : MvPolynomial (Fin 6) ℤ :=
  factorDyadicThreeSquares *
    factorThirdPoleTauFour *
    factorAtFiveTauParam *
    factorFirstParamTauZero *
    factorFirstParamTauParam *
    factorSecondParamTauZero *
    factorSecondParamTauParam *
    factorFourthParamTauZero *
    factorFourthParamTauParam

/-! ### Universal Representation and Non-Vanishing Denominators on `ℚ^6` -/

private lemma ratPolyRepresents_congr {f : RatPolyExpr} {v : Fin 6 → ℚ} {a b : ℚ}
    (hf : RatPolyRepresents f v a) (hab : a = b) :
    RatPolyRepresents f v b :=
  hab ▸ hf

lemma ratPolyRepresents_exprVarX (v : Fin 6 → ℚ) :
    RatPolyRepresents exprVarX v (v 0) :=
  ratPolyRepresents_var 0 v

lemma ratPolyRepresents_exprVarT (v : Fin 6 → ℚ) :
    RatPolyRepresents exprVarT v (v 1) :=
  ratPolyRepresents_var 1 v

lemma ratPolyRepresents_exprVarS (v : Fin 6 → ℚ) :
    RatPolyRepresents exprVarS v (v 2) :=
  ratPolyRepresents_var 2 v

lemma ratPolyRepresents_exprVarY (v : Fin 6 → ℚ) :
    RatPolyRepresents exprVarY v (v 3) :=
  ratPolyRepresents_var 3 v

lemma ratPolyRepresents_exprVarR (v : Fin 6 → ℚ) :
    RatPolyRepresents exprVarR v (v 4) :=
  ratPolyRepresents_var 4 v

lemma ratPolyRepresents_exprVarSPrime (v : Fin 6 → ℚ) :
    RatPolyRepresents exprVarSPrime v (v 5) :=
  ratPolyRepresents_var 5 v

lemma ratPolyRepresents_cycloDen (v : Fin 6 → ℚ) :
    RatPolyRepresents exprCycloDen v ((v 1) ^ 2 + v 1 + 1) :=
  ratPolyRepresents_congr
    (ratPolyRepresents_add
      (ratPolyRepresents_add (ratPolyRepresents_sq (ratPolyRepresents_exprVarT v))
        (ratPolyRepresents_exprVarT v))
      (ratPolyRepresents_const 1 v))
    (by norm_num)

lemma ratPolyRepresents_secondDen (v : Fin 6 → ℚ) :
    RatPolyRepresents exprSecondDen v ((v 1) ^ 2 + 3 * v 1 + 1) :=
  ratPolyRepresents_congr
    (ratPolyRepresents_add
      (ratPolyRepresents_add (ratPolyRepresents_sq (ratPolyRepresents_exprVarT v))
        (ratPolyRepresents_mul (ratPolyRepresents_const 3 v) (ratPolyRepresents_exprVarT v)))
      (ratPolyRepresents_const 1 v))
    (by norm_num)

lemma ratPolyRepresents_smallAFirst (v : Fin 6 → ℚ) :
    RatPolyRepresents exprSmallAFirst v (aFirstParam (v 1)) := by
  unfold exprSmallAFirst aFirstParam
  exact ratPolyRepresents_congr
    (ratPolyRepresents_add (ratPolyRepresents_const 1 v)
      (ratPolyRepresents_div
        (ratPolyRepresents_mul (ratPolyRepresents_const 2 v) (ratPolyRepresents_exprVarT v))
        (ratPolyRepresents_cycloDen v)
        (sq_add_self_add_one_ne_zero (v 1))))
    (by norm_num)

lemma ratPolyRepresents_oneAddFourSq {aExpr : RatPolyExpr} {v : Fin 6 → ℚ} {a : ℚ}
    (ha : RatPolyRepresents aExpr v a) :
    RatPolyRepresents (exprOneAddFourSq aExpr) v (1 + 4 * a ^ 2) := by
  unfold exprOneAddFourSq
  exact ratPolyRepresents_congr
    (ratPolyRepresents_add (ratPolyRepresents_const 1 v)
      (ratPolyRepresents_mul (ratPolyRepresents_const 4 v) (ratPolyRepresents_sq ha)))
    (by norm_num)

lemma ratPolyRepresents_capAFirst (v : Fin 6 → ℚ) :
    RatPolyRepresents exprCapAFirst v (AFirstParam (v 1)) := by
  unfold exprCapAFirst AFirstParam
  exact ratPolyRepresents_oneAddFourSq (ratPolyRepresents_smallAFirst v)

lemma ratPolyRepresents_smallASecond (v : Fin 6 → ℚ) :
    RatPolyRepresents exprSmallASecond v (aSecondParam (v 1)) := by
  unfold exprSmallASecond aSecondParam
  have hnum : RatPolyRepresents
      (ratPolyMul (ratPolyConst 2)
        (ratPolySub
          (ratPolySub (ratPolyMul (ratPolyConst (-16)) (ratPolySq exprVarT))
            (ratPolyMul (ratPolyConst 13) exprVarT))
          (ratPolyFrac 8 3)))
      v (2 * (-16 * (v 1) ^ 2 - 13 * v 1 - 8 / 3)) :=
    ratPolyRepresents_congr
      (ratPolyRepresents_mul (ratPolyRepresents_const 2 v)
        (ratPolyRepresents_sub
          (ratPolyRepresents_sub
            (ratPolyRepresents_mul (ratPolyRepresents_const (-16) v)
              (ratPolyRepresents_sq (ratPolyRepresents_exprVarT v)))
            (ratPolyRepresents_mul (ratPolyRepresents_const 13 v) (ratPolyRepresents_exprVarT v)))
          (ratPolyRepresents_frac 8 3 (by norm_num) v)))
      (by norm_num)
  exact ratPolyRepresents_congr
    (ratPolyRepresents_add (ratPolyRepresents_const 1 v)
      (ratPolyRepresents_div hnum (ratPolyRepresents_secondDen v)
        (sq_add_three_mul_add_one_ne_zero (v 1))))
    (by norm_num)

lemma ratPolyRepresents_capASecond (v : Fin 6 → ℚ) :
    RatPolyRepresents exprCapASecond v (ASecondParam (v 1)) := by
  unfold exprCapASecond ASecondParam
  exact ratPolyRepresents_oneAddFourSq (ratPolyRepresents_smallASecond v)

lemma ratPolyRepresents_capAThird (v : Fin 6 → ℚ) :
    RatPolyRepresents exprCapAThird v (AThirdParam (v 1)) := by
  unfold exprCapAThird AThirdParam
  exact ratPolyRepresents_congr
    (ratPolyRepresents_add (ratPolyRepresents_const 5 v)
      (ratPolyRepresents_div
        (ratPolyRepresents_mul (ratPolyRepresents_const 8 v)
          (ratPolyRepresents_sq (ratPolyRepresents_exprVarT v)))
        (ratPolyRepresents_cycloDen v)
        (sq_add_self_add_one_ne_zero (v 1))))
    (by norm_num)

lemma ratPolyRepresents_dlFourth (v : Fin 6 → ℚ) :
    RatPolyRepresents exprDLFourth v (DLFourthParam (v 1)) := by
  unfold exprDLFourth DLFourthParam
  have h5den : RatPolyRepresents (ratPolyMul (ratPolyConst 5) exprCycloDen) v
      (5 * ((v 1) ^ 2 + v 1 + 1)) :=
    ratPolyRepresents_congr
      (ratPolyRepresents_mul (ratPolyRepresents_const 5 v) (ratPolyRepresents_cycloDen v))
      (by norm_num)
  have h5den_ne : (5 : ℚ) * ((v 1) ^ 2 + v 1 + 1) ≠ 0 :=
    mul_ne_zero (by norm_num) (sq_add_self_add_one_ne_zero (v 1))
  exact ratPolyRepresents_congr
    (ratPolyRepresents_add (ratPolyRepresents_const 5 v)
      (ratPolyRepresents_div
        (ratPolyRepresents_mul (ratPolyRepresents_const 8 v)
          (ratPolyRepresents_sq (ratPolyRepresents_exprVarT v)))
        h5den h5den_ne))
    (by norm_num)

lemma ratPolyRepresents_dehomogB {dlExpr : RatPolyExpr} {v : Fin 6 → ℚ} {dl : ℚ}
    (hdl : RatPolyRepresents dlExpr v dl) :
    RatPolyRepresents (exprDehomogB dlExpr) v (dehomogB dl (v 2)) := by
  unfold exprDehomogB dehomogB
  exact ratPolyRepresents_congr
    (ratPolyRepresents_sub
      (ratPolyRepresents_add (ratPolyRepresents_sq (ratPolyRepresents_exprVarS v))
        (ratPolyRepresents_exprVarS v))
      (ratPolyRepresents_div
        (ratPolyRepresents_sub hdl (ratPolyRepresents_const 1 v))
        (ratPolyRepresents_const 4 v) (by norm_num)))
    (by norm_num)

lemma ratPolyRepresents_cBridge {aExpr bExpr : RatPolyExpr} {v : Fin 6 → ℚ} {A b : ℚ}
    (hA_rep : RatPolyRepresents aExpr v A)
    (hb_rep : RatPolyRepresents bExpr v b)
    (hA_dyadic : IsDyadicFiveModEight A)
    (hb_ne : b ≠ 0) :
    RatPolyRepresents (exprCBridge aExpr bExpr) v (cBridge A b (v 0)) := by
  unfold exprCBridge cBridge
  have hA_ne : A ≠ 0 := ne_of_gt hA_dyadic.1
  have hz_ne_A : (2 * (v 0) ^ 2 - 1) ^ 2 - A ≠ 0 :=
    sub_ne_zero.mpr (not_isSquare_rat_of_dyadic_five hA_dyadic (2 * (v 0) ^ 2 - 1))
  have hz : RatPolyRepresents
      (ratPolySub (ratPolyMul (ratPolyConst 2) (ratPolySq exprVarX)) (ratPolyConst 1))
      v (2 * (v 0) ^ 2 - 1) :=
    ratPolyRepresents_congr
      (ratPolyRepresents_sub
        (ratPolyRepresents_mul (ratPolyRepresents_const 2 v)
          (ratPolyRepresents_sq (ratPolyRepresents_exprVarX v)))
        (ratPolyRepresents_const 1 v))
      (by norm_num)
  have hfirst : RatPolyRepresents
      (ratPolyDiv (ratPolySub aExpr (ratPolyConst 1))
        (ratPolySub (ratPolySq (ratPolySub (ratPolyMul (ratPolyConst 2) (ratPolySq exprVarX))
          (ratPolyConst 1))) aExpr))
      v ((A - 1) / ((2 * (v 0) ^ 2 - 1) ^ 2 - A)) :=
    ratPolyRepresents_congr
      (ratPolyRepresents_div
        (ratPolyRepresents_sub hA_rep (ratPolyRepresents_const 1 v))
        (ratPolyRepresents_sub (ratPolyRepresents_sq hz) hA_rep)
        hz_ne_A)
      (by norm_num)
  have hsecond : RatPolyRepresents
      (ratPolySub
        (ratPolyDiv (ratPolySq (ratPolySub aExpr (ratPolyConst 1))) aExpr)
        (ratPolyDiv (ratPolyFourthPow (ratPolySub bExpr (ratPolyConst 1))) (ratPolySq bExpr)))
      v ((A - 1) ^ 2 / A - (b - 1) ^ 4 / b ^ 2) :=
    ratPolyRepresents_congr
      (ratPolyRepresents_sub
        (ratPolyRepresents_div
          (ratPolyRepresents_sq (ratPolyRepresents_sub hA_rep (ratPolyRepresents_const 1 v)))
          hA_rep hA_ne)
        (ratPolyRepresents_div
          (ratPolyRepresents_fourthPow (ratPolyRepresents_sub hb_rep (ratPolyRepresents_const 1 v)))
          (ratPolyRepresents_sq hb_rep) (pow_ne_zero 2 hb_ne)))
      (by norm_num)
  exact ratPolyRepresents_mul hfirst hsecond

lemma quatFactorTauZero_aeval_eq_zero_iff {aExpr dlExpr : RatPolyExpr} {v : Fin 6 → ℚ}
    {A DL : ℚ}
    (hA_rep : RatPolyRepresents aExpr v A)
    (hDL_rep : RatPolyRepresents dlExpr v DL)
    (hA_dyadic : IsDyadicFiveModEight A)
    (hDL_dyadic : IsDyadicFiveModEight DL) :
    MvPolynomial.aeval v (quatFactorTauZero aExpr dlExpr) = 0 ↔
      (cBridge A (dehomogB DL (v 2)) (v 0)) ^ 2 - A * (v 3) ^ 2 -
        16 * (2 * dehomogB DL (v 2)) * ((v 4) ^ 2 - A * (v 5) ^ 2) = 16 := by
  unfold quatFactorTauZero
  have hb_rep := ratPolyRepresents_dehomogB hDL_rep
  have hb_ne := dehomogB_ne_zero hDL_dyadic (v 2)
  have hc_rep := ratPolyRepresents_cBridge hA_rep hb_rep hA_dyadic hb_ne
  have hbigB_rep : RatPolyRepresents (ratPolyMul (ratPolyConst 2) (exprDehomogB dlExpr)) v
      (2 * dehomogB DL (v 2)) :=
    ratPolyRepresents_congr (ratPolyRepresents_mul (ratPolyRepresents_const 2 v) hb_rep)
      (by norm_num)
  have h16B : RatPolyRepresents
      (ratPolyMul (ratPolyConst 16) (ratPolyMul (ratPolyConst 2) (exprDehomogB dlExpr))) v
      (16 * (2 * dehomogB DL (v 2))) :=
    ratPolyRepresents_congr (ratPolyRepresents_mul (ratPolyRepresents_const 16 v) hbigB_rep)
      (by norm_num)
  have hlhs :=
    ratPolyRepresents_sub
      (ratPolyRepresents_sub (ratPolyRepresents_sq hc_rep)
        (ratPolyRepresents_mul hA_rep (ratPolyRepresents_sq (ratPolyRepresents_exprVarY v))))
      (ratPolyRepresents_mul h16B
        (ratPolyRepresents_sub (ratPolyRepresents_sq (ratPolyRepresents_exprVarR v))
          (ratPolyRepresents_mul hA_rep (ratPolyRepresents_sq (ratPolyRepresents_exprVarSPrime v)))))
  have hrhs : RatPolyRepresents (ratPolyConst 16) v 16 :=
    ratPolyRepresents_congr (ratPolyRepresents_const 16 v) (by norm_num)
  exact ratPolyClearEq_aeval_eq_zero_iff hlhs hrhs

lemma quatFactorTauParam_aeval_eq_zero_iff {smallAExpr dlExpr : RatPolyExpr} {v : Fin 6 → ℚ}
    {a DL : ℚ}
    (ha_rep : RatPolyRepresents smallAExpr v a)
    (hDL_rep : RatPolyRepresents dlExpr v DL)
    (hA_dyadic : IsDyadicFiveModEight (1 + 4 * a ^ 2))
    (hDL_dyadic : IsDyadicFiveModEight DL) :
    MvPolynomial.aeval v (quatFactorTauParam smallAExpr dlExpr) = 0 ↔
      (cBridge (1 + 4 * a ^ 2) (dehomogB DL (v 2)) (v 0)) ^ 2 -
        (1 + 4 * a ^ 2) * (v 3) ^ 2 -
        16 * (1 + 4 * a ^ 2) * (2 * dehomogB DL (v 2)) *
          ((v 4) ^ 2 - (1 + 4 * a ^ 2) * (v 5) ^ 2) =
        16 * (1 + 4 * a ^ 2) := by
  unfold quatFactorTauParam
  have hA_rep := ratPolyRepresents_oneAddFourSq ha_rep
  have hb_rep := ratPolyRepresents_dehomogB hDL_rep
  have hb_ne := dehomogB_ne_zero hDL_dyadic (v 2)
  have hc_rep := ratPolyRepresents_cBridge hA_rep hb_rep hA_dyadic hb_ne
  have hbigB_rep : RatPolyRepresents (ratPolyMul (ratPolyConst 2) (exprDehomogB dlExpr)) v
      (2 * dehomogB DL (v 2)) :=
    ratPolyRepresents_congr (ratPolyRepresents_mul (ratPolyRepresents_const 2 v) hb_rep)
      (by norm_num)
  have h16A : RatPolyRepresents (ratPolyMul (ratPolyConst 16) (exprOneAddFourSq smallAExpr)) v
      (16 * (1 + 4 * a ^ 2)) :=
    ratPolyRepresents_congr (ratPolyRepresents_mul (ratPolyRepresents_const 16 v) hA_rep)
      (by norm_num)
  have hlhs :=
    ratPolyRepresents_sub
      (ratPolyRepresents_sub (ratPolyRepresents_sq hc_rep)
        (ratPolyRepresents_mul hA_rep (ratPolyRepresents_sq (ratPolyRepresents_exprVarY v))))
      (ratPolyRepresents_mul
        (ratPolyRepresents_mul h16A hbigB_rep)
        (ratPolyRepresents_sub (ratPolyRepresents_sq (ratPolyRepresents_exprVarR v))
          (ratPolyRepresents_mul hA_rep (ratPolyRepresents_sq (ratPolyRepresents_exprVarSPrime v)))))
  exact ratPolyClearEq_aeval_eq_zero_iff hlhs h16A

lemma quatFactorTauFour_aeval_eq_zero_iff {aExpr dlExpr : RatPolyExpr} {v : Fin 6 → ℚ}
    {A DL : ℚ}
    (hA_rep : RatPolyRepresents aExpr v A)
    (hDL_rep : RatPolyRepresents dlExpr v DL)
    (hA_dyadic : IsDyadicFiveModEight A)
    (hDL_dyadic : IsDyadicFiveModEight DL) :
    MvPolynomial.aeval v (quatFactorTauFour aExpr dlExpr) = 0 ↔
      (1 - 16 * A) * ((cBridge A (dehomogB DL (v 2)) (v 0)) ^ 2 - A * (v 3) ^ 2) -
        16 * (2 * dehomogB DL (v 2)) * ((v 4) ^ 2 - A * (v 5) ^ 2) = 16 := by
  unfold quatFactorTauFour
  have hb_rep := ratPolyRepresents_dehomogB hDL_rep
  have hb_ne := dehomogB_ne_zero hDL_dyadic (v 2)
  have hc_rep := ratPolyRepresents_cBridge hA_rep hb_rep hA_dyadic hb_ne
  have hbigB_rep : RatPolyRepresents (ratPolyMul (ratPolyConst 2) (exprDehomogB dlExpr)) v
      (2 * dehomogB DL (v 2)) :=
    ratPolyRepresents_congr (ratPolyRepresents_mul (ratPolyRepresents_const 2 v) hb_rep)
      (by norm_num)
  have hdelta : RatPolyRepresents
      (ratPolySub (ratPolyConst 1) (ratPolyMul (ratPolyConst 16) aExpr)) v
      (1 - 16 * A) :=
    ratPolyRepresents_congr
      (ratPolyRepresents_sub (ratPolyRepresents_const 1 v)
        (ratPolyRepresents_mul (ratPolyRepresents_const 16 v) hA_rep))
      (by norm_num)
  have h16B : RatPolyRepresents
      (ratPolyMul (ratPolyConst 16) (ratPolyMul (ratPolyConst 2) (exprDehomogB dlExpr))) v
      (16 * (2 * dehomogB DL (v 2))) :=
    ratPolyRepresents_congr (ratPolyRepresents_mul (ratPolyRepresents_const 16 v) hbigB_rep)
      (by norm_num)
  have hlhs :=
    ratPolyRepresents_sub
      (ratPolyRepresents_mul hdelta
        (ratPolyRepresents_sub (ratPolyRepresents_sq hc_rep)
          (ratPolyRepresents_mul hA_rep (ratPolyRepresents_sq (ratPolyRepresents_exprVarY v)))))
      (ratPolyRepresents_mul h16B
        (ratPolyRepresents_sub (ratPolyRepresents_sq (ratPolyRepresents_exprVarR v))
          (ratPolyRepresents_mul hA_rep (ratPolyRepresents_sq (ratPolyRepresents_exprVarSPrime v)))))
  have hrhs : RatPolyRepresents (ratPolyConst 16) v 16 :=
    ratPolyRepresents_congr (ratPolyRepresents_const 16 v) (by norm_num)
  exact ratPolyClearEq_aeval_eq_zero_iff hlhs hrhs

lemma factorDyadicThreeSquares_aeval_eq_zero_iff (v : Fin 6 → ℚ) :
    MvPolynomial.aeval v factorDyadicThreeSquares = 0 ↔
      (v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2 = 7 + 8 * (v 0) ^ 2 := by
  unfold factorDyadicThreeSquares
  have hlhs :=
    ratPolyRepresents_add
      (ratPolyRepresents_add (ratPolyRepresents_sq (ratPolyRepresents_exprVarT v))
        (ratPolyRepresents_sq (ratPolyRepresents_exprVarS v)))
      (ratPolyRepresents_sq (ratPolyRepresents_exprVarY v))
  have hrhs : RatPolyRepresents
      (ratPolyAdd (ratPolyConst 7) (ratPolyMul (ratPolyConst 8) (ratPolySq exprVarX))) v
      (7 + 8 * (v 0) ^ 2) :=
    ratPolyRepresents_congr
      (ratPolyRepresents_add (ratPolyRepresents_const 7 v)
        (ratPolyRepresents_mul (ratPolyRepresents_const 8 v)
          (ratPolyRepresents_sq (ratPolyRepresents_exprVarX v))))
      (by norm_num)
  exact ratPolyClearEq_aeval_eq_zero_iff hlhs hrhs

attribute [irreducible] quatFactorTauZero quatFactorTauParam quatFactorTauFour
  factorDyadicThreeSquares

/-! ### Universal Soundness of the Three Quaternion Shapes and `fiveUnknownComplementPoly` -/

private lemma soundness_quat_tau_zero {A DL x s y r s' : ℚ}
    (hx_int : x ∈ Set.range (Int.cast : ℤ → ℚ))
    (hA : IsDyadicFiveModEight A) (hDL : IsDyadicFiveModEight DL)
    (heq : (cBridge A (dehomogB DL s) x) ^ 2 - A * y ^ 2 -
      16 * (2 * dehomogB DL s) * (r ^ 2 - A * s' ^ 2) = 16) :
    False := by
  obtain ⟨w, hram⟩ :=
    exists_odd_ramified_prime_of_dyadic_five_and_even_val hA (hasEvenDyadicVal_dehomogB hDL s)
  have hc_int : IsLocalInt w (cBridge A (dehomogB DL s) x) :=
    integral_at_ramified_odd_of_tau_zero hram heq
  have hx_loc : IsLocalInt w x :=
    (mem_range_intCast_iff_forall_prime_isLocalInt x).mp hx_int w hram.1
  exact not_isLocalInt_cBridge_of_ramified_odd hA (dehomogB_ne_zero hDL s) hram hx_loc hc_int

private lemma soundness_quat_tau_param {a DL x s y r s' : ℚ}
    (hx_int : x ∈ Set.range (Int.cast : ℤ → ℚ))
    (hA : IsDyadicFiveModEight (1 + 4 * a ^ 2)) (hDL : IsDyadicFiveModEight DL)
    (heq : (cBridge (1 + 4 * a ^ 2) (dehomogB DL s) x) ^ 2 -
      (1 + 4 * a ^ 2) * y ^ 2 -
      16 * (1 + 4 * a ^ 2) * (2 * dehomogB DL s) *
        (r ^ 2 - (1 + 4 * a ^ 2) * s' ^ 2) =
      16 * (1 + 4 * a ^ 2)) :
    False := by
  obtain ⟨w, hram⟩ :=
    exists_odd_ramified_prime_of_dyadic_five_and_even_val hA (hasEvenDyadicVal_dehomogB hDL s)
  have hc_int : IsLocalInt w (cBridge (1 + 4 * a ^ 2) (dehomogB DL s) x) :=
    integral_at_ramified_odd_of_tau_param hram heq
  have hx_loc : IsLocalInt w x :=
    (mem_range_intCast_iff_forall_prime_isLocalInt x).mp hx_int w hram.1
  exact not_isLocalInt_cBridge_of_ramified_odd hA (dehomogB_ne_zero hDL s) hram hx_loc hc_int

private lemma soundness_quat_tau_four {A DL x s y r s' : ℚ}
    (hx_int : x ∈ Set.range (Int.cast : ℤ → ℚ))
    (hA : IsDyadicFiveModEight A) (hδ : 1 - 16 * A ≠ 0) (hDL : IsDyadicFiveModEight DL)
    (heq : (1 - 16 * A) * ((cBridge A (dehomogB DL s) x) ^ 2 - A * y ^ 2) -
      16 * (2 * dehomogB DL s) * (r ^ 2 - A * s' ^ 2) = 16) :
    False := by
  obtain ⟨w, hram⟩ :=
    exists_odd_ramified_prime_of_dyadic_five_and_even_val hA (hasEvenDyadicVal_dehomogB hDL s)
  have hc_int : IsLocalInt w (cBridge A (dehomogB DL s) x) :=
    integral_at_ramified_odd_of_tau_four hram hδ heq
  have hx_loc : IsLocalInt w x :=
    (mem_range_intCast_iff_forall_prime_isLocalInt x).mp hx_int w hram.1
  exact not_isLocalInt_cBridge_of_ramified_odd hA (dehomogB_ne_zero hDL s) hram hx_loc hc_int

private lemma aeval_prod9_eq_zero_iff (v : Fin 6 → ℚ)
    (f0 f1 f2 f3 f4 f5 f6 f7 f8 : MvPolynomial (Fin 6) ℤ) :
    MvPolynomial.aeval v (f0 * f1 * f2 * f3 * f4 * f5 * f6 * f7 * f8) = 0 ↔
      ((((((((MvPolynomial.aeval v f0 = 0 ∨ MvPolynomial.aeval v f1 = 0) ∨
        MvPolynomial.aeval v f2 = 0) ∨ MvPolynomial.aeval v f3 = 0) ∨
        MvPolynomial.aeval v f4 = 0) ∨ MvPolynomial.aeval v f5 = 0) ∨
        MvPolynomial.aeval v f6 = 0) ∨ MvPolynomial.aeval v f7 = 0) ∨
        MvPolynomial.aeval v f8 = 0) := by
  simp only [map_mul, mul_eq_zero]

private lemma aeval_prod9_eq_zero_of_or (v : Fin 6 → ℚ)
    (f0 f1 f2 f3 f4 f5 f6 f7 f8 : MvPolynomial (Fin 6) ℤ)
    (h : MvPolynomial.aeval v f0 = 0 ∨ MvPolynomial.aeval v f1 = 0 ∨
         MvPolynomial.aeval v f2 = 0 ∨ MvPolynomial.aeval v f3 = 0 ∨
         MvPolynomial.aeval v f4 = 0 ∨ MvPolynomial.aeval v f5 = 0 ∨
         MvPolynomial.aeval v f6 = 0 ∨ MvPolynomial.aeval v f7 = 0 ∨
         MvPolynomial.aeval v f8 = 0) :
    MvPolynomial.aeval v (f0 * f1 * f2 * f3 * f4 * f5 * f6 * f7 * f8) = 0 := by
  simp only [map_mul]
  rcases h with h | h | h | h | h | h | h | h | h <;> simp [h]

/-- **Soundness of `fiveUnknownComplementPoly`**:
Whenever `MvPolynomial.aeval v fiveUnknownComplementPoly = 0`, we have `v 0 ∉ Set.range Int.cast`. -/
theorem fiveUnknownComplementPoly_sound (v : Fin 6 → ℚ)
    (hzero : MvPolynomial.aeval v fiveUnknownComplementPoly = 0) :
    v 0 ∉ Set.range (Int.cast : ℤ → ℚ) := by
  intro hx_int
  have hzero' := (aeval_prod9_eq_zero_iff v
    factorDyadicThreeSquares factorThirdPoleTauFour factorAtFiveTauParam
    factorFirstParamTauZero factorFirstParamTauParam factorSecondParamTauZero
    factorSecondParamTauParam factorFourthParamTauZero factorFourthParamTauParam).mp hzero
  rcases hzero' with ((((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7) | h8)
  · have h3sq := (factorDyadicThreeSquares_aeval_eq_zero_iff v).mp h0
    have hnot2 := not_isLocalInt_two_of_three_squares h3sq
    exact hnot2 ((mem_range_intCast_iff_forall_prime_isLocalInt (v 0)).mp hx_int 2 Nat.prime_two)
  · have heq := (quatFactorTauFour_aeval_eq_zero_iff
      (ratPolyRepresents_capAThird v) (by simpa using ratPolyRepresents_const 5 v)
      (isDyadicFiveModEight_AThirdParam (v 1)) isDyadicFiveModEight_five).mp h1
    exact soundness_quat_tau_four hx_int (isDyadicFiveModEight_AThirdParam (v 1))
      (one_sub_sixteen_AThirdParam_ne_zero (v 1)) isDyadicFiveModEight_five heq
  · have heq := (quatFactorTauParam_aeval_eq_zero_iff
      (ratPolyRepresents_smallAFirst v) (by simpa using ratPolyRepresents_const 29 v)
      (isDyadicFiveModEight_AFirstParam (v 1)) isDyadicFiveModEight_twentyNine).mp h2
    exact soundness_quat_tau_param hx_int (isDyadicFiveModEight_AFirstParam (v 1))
      isDyadicFiveModEight_twentyNine heq
  · have heq := (quatFactorTauZero_aeval_eq_zero_iff
      (ratPolyRepresents_capAFirst v) (by simpa using ratPolyRepresents_const 5 v)
      (isDyadicFiveModEight_AFirstParam (v 1)) isDyadicFiveModEight_five).mp h3
    exact soundness_quat_tau_zero hx_int (isDyadicFiveModEight_AFirstParam (v 1))
      isDyadicFiveModEight_five heq
  · have heq := (quatFactorTauParam_aeval_eq_zero_iff
      (ratPolyRepresents_smallAFirst v) (by simpa using ratPolyRepresents_const 5 v)
      (isDyadicFiveModEight_AFirstParam (v 1)) isDyadicFiveModEight_five).mp h4
    exact soundness_quat_tau_param hx_int (isDyadicFiveModEight_AFirstParam (v 1))
      isDyadicFiveModEight_five heq
  · have heq := (quatFactorTauZero_aeval_eq_zero_iff
      (ratPolyRepresents_capASecond v) (by simpa using ratPolyRepresents_const 5 v)
      (isDyadicFiveModEight_ASecondParam (v 1)) isDyadicFiveModEight_five).mp h5
    exact soundness_quat_tau_zero hx_int (isDyadicFiveModEight_ASecondParam (v 1))
      isDyadicFiveModEight_five heq
  · have heq := (quatFactorTauParam_aeval_eq_zero_iff
      (ratPolyRepresents_smallASecond v) (by simpa using ratPolyRepresents_const 5 v)
      (isDyadicFiveModEight_ASecondParam (v 1)) isDyadicFiveModEight_five).mp h6
    exact soundness_quat_tau_param hx_int (isDyadicFiveModEight_ASecondParam (v 1))
      isDyadicFiveModEight_five heq
  · have heq := (quatFactorTauZero_aeval_eq_zero_iff
      (by simpa using ratPolyRepresents_const 5 v) (ratPolyRepresents_dlFourth v)
      isDyadicFiveModEight_five (isDyadicFiveModEight_DLFourthParam (v 1))).mp h7
    exact soundness_quat_tau_zero hx_int isDyadicFiveModEight_five
      (isDyadicFiveModEight_DLFourthParam (v 1)) heq
  · have h5eq : (1 : ℚ) + 4 * (1 : ℚ) ^ 2 = 5 := by norm_num
    have hA5 : IsDyadicFiveModEight (1 + 4 * (1 : ℚ) ^ 2) := by
      rw [h5eq]; exact isDyadicFiveModEight_five
    have heq := (quatFactorTauParam_aeval_eq_zero_iff
      (by simpa using ratPolyRepresents_const 1 v) (ratPolyRepresents_dlFourth v)
      hA5 (isDyadicFiveModEight_DLFourthParam (v 1))).mp h8
    exact soundness_quat_tau_param hx_int hA5 (isDyadicFiveModEight_DLFourthParam (v 1)) heq

/-! ### Unit-Represented Witness Wrappers and Completeness of `fiveUnknownComplementPoly` -/

/-- Unit-represented witness for `5 < w` prime with `IsSquare (5 : ZMod w)` and
`¬ IsSquare (-3 : ZMod w)`: produces `t : ℚ` together with an explicit `w`-unit representation
`uAW / vAW` of `AFirstParam t` or `ASecondParam t`. -/
private theorem exists_witness_first_or_second_unit {w : ℕ} (hwp : w.Prime) (hwgt : 5 < w)
    (hfive : IsSquare (5 : ZMod w)) (hnotThree : ¬ IsSquare (-3 : ZMod w)) :
    @legendreSym w ⟨hwp⟩ 5 = 1 ∧ ¬ (w ∣ 5) ∧
    ((∃ (t : ℚ) (uAW vAW : ℤ),
        ¬ ((w : ℤ) ∣ uAW) ∧ ¬ ((w : ℤ) ∣ vAW) ∧ vAW ≠ 0 ∧
        AFirstParam t = (uAW : ℚ) / (vAW : ℚ) ∧
        ∀ (r : ℚ) (U : ℕ), r ≠ 0 → Squarefree U → AFirstParam t = r ^ 2 * (U : ℚ) →
          ¬ (w ∣ U) ∧ ¬ (5 ∣ U) ∧ @legendreSym w ⟨hwp⟩ (U : ℤ) = -1) ∨
     (∃ (t : ℚ) (uAW vAW : ℤ),
        ¬ ((w : ℤ) ∣ uAW) ∧ ¬ ((w : ℤ) ∣ vAW) ∧ vAW ≠ 0 ∧
        ASecondParam t = (uAW : ℚ) / (vAW : ℚ) ∧
        ∀ (r : ℚ) (U : ℕ), r ≠ 0 → Squarefree U → ASecondParam t = r ^ 2 * (U : ℚ) →
          ¬ (w ∣ U) ∧ ¬ (5 ∣ U) ∧ @legendreSym w ⟨hwp⟩ (U : ℤ) = -1)) := by
  have : Fact w.Prime := ⟨hwp⟩
  have hwnot5 : ¬ (w ∣ 5) := fun hdvd => by
    have hle5 : w ≤ 5 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hfive_ne : ((5 : ℤ) : ZMod w) ≠ 0 := by
    simpa using zmod_natCast_ne_zero_of_lt 5 (by omega) hwgt
  have hleg5 : legendreSym w 5 = 1 :=
    (legendreSym.eq_one_iff w hfive_ne).mpr (by simpa using hfive)
  refine ⟨hleg5, hwnot5, ?_⟩
  obtain ⟨aTarget, haTarget⟩ := exists_nonsquare_one_add_four_sq (by omega) hnotThree
  rcases mem_image_aFirst_or_aSecond_zmod hwgt hfive hnotThree aTarget with
    ⟨tMod, hdenMod, haEq⟩ | ⟨tMod, hdenMod, haEq⟩
  · left
    have hcop : Nat.Coprime w 5 := (hwp.coprime_iff_not_dvd).mpr hwnot5
    let crt := Nat.chineseRemainder hcop tMod.val 2
    let tInt : ℤ := (crt.val : ℤ)
    have ht_zmod : (tInt : ZMod w) = tMod := by
      have hnat : crt.val ≡ tMod.val [MOD w] := crt.property.1
      have hcast : (crt.val : ZMod w) = (tMod.val : ZMod w) :=
        (ZMod.natCast_eq_natCast_iff _ _ w).mpr hnat
      simpa [tInt, ZMod.natCast_zmod_val] using hcast
    have ht_mod5 : tInt % 5 = 2 := by
      have hm : crt.val % 5 = 2 % 5 := crt.property.2
      dsimp [tInt]; omega
    let denA : ℤ := tInt ^ 2 + tInt + 1
    let numA : ℤ := denA ^ 2 + 4 * (denA + 2 * tInt) ^ 2
    have hfrac : AFirstParam (tInt : ℚ) = (numA : ℚ) / (denA : ℚ) ^ 2 := by
      unfold AFirstParam aFirstParam
      have hden_ne : (tInt : ℚ) ^ 2 + (tInt : ℚ) + 1 ≠ 0 := sq_add_self_add_one_ne_zero _
      have hdenA_eq : (denA : ℚ) = (tInt : ℚ) ^ 2 + (tInt : ℚ) + 1 := by
        dsimp [denA]; push_cast; rfl
      rw [hdenA_eq, eq_div_iff (pow_ne_zero 2 hden_ne)]
      have hstep :
          (1 + (2 * (tInt : ℚ)) / ((tInt : ℚ) ^ 2 + (tInt : ℚ) + 1)) *
            ((tInt : ℚ) ^ 2 + (tInt : ℚ) + 1) =
          ((tInt : ℚ) ^ 2 + (tInt : ℚ) + 1) + 2 * (tInt : ℚ) := by
        rw [add_mul, one_mul, div_mul_cancel₀ _ hden_ne]
      have hsq_step :
          (1 + (2 * (tInt : ℚ)) / ((tInt : ℚ) ^ 2 + (tInt : ℚ) + 1)) ^ 2 *
            ((tInt : ℚ) ^ 2 + (tInt : ℚ) + 1) ^ 2 =
          (((tInt : ℚ) ^ 2 + (tInt : ℚ) + 1) + 2 * (tInt : ℚ)) ^ 2 := by
        rw [← mul_pow, hstep]
      dsimp [numA, denA]
      push_cast
      linear_combination 4 * hsq_step
    have hden_zmod : (denA : ZMod w) = tMod ^ 2 + tMod + 1 := by
      dsimp [denA]; push_cast; rw [ht_zmod]
    have hnw_den : ¬ ((w : ℤ) ∣ denA) := fun hdvd =>
      hdenMod (hden_zmod ▸ (ZMod.intCast_zmod_eq_zero_iff_dvd _ w).mpr hdvd)
    have hnw_den_sq : ¬ ((w : ℤ) ∣ denA ^ 2) := fun hdvd =>
      hnw_den ((int_prime_dvd_mul hwp (by simpa [sq] using hdvd)).elim id id)
    have hden_sq_ne : denA ^ 2 ≠ 0 := fun h0 => hnw_den_sq (h0 ▸ dvd_zero _)
    have hnum_zmod : (numA : ZMod w) = (tMod ^ 2 + tMod + 1) ^ 2 * (1 + 4 * aTarget ^ 2) := by
      have ha_mul :
          aTarget * (tMod ^ 2 + tMod + 1) = (tMod ^ 2 + tMod + 1) + 2 * tMod := by
        rw [← haEq, add_mul, one_mul, div_mul_cancel₀ _ hdenMod]
      have ha_sq :
          aTarget ^ 2 * (tMod ^ 2 + tMod + 1) ^ 2 = ((tMod ^ 2 + tMod + 1) + 2 * tMod) ^ 2 := by
        rw [← mul_pow, ha_mul]
      dsimp [numA, denA]; push_cast; rw [ht_zmod]
      linear_combination -4 * ha_sq
    have hnum_nsq : ¬ IsSquare (numA : ZMod w) := by
      rw [hnum_zmod]
      rintro ⟨rq, hrq⟩
      apply haTarget
      refine ⟨rq / (tMod ^ 2 + tMod + 1), ?_⟩
      rw [div_mul_div_comm, ← sq (tMod ^ 2 + tMod + 1), ← hrq,
        mul_div_cancel_left₀ _ (pow_ne_zero 2 hdenMod)]
    have hnw_num : ¬ ((w : ℤ) ∣ numA) := fun hdvd =>
      hnum_nsq ((ZMod.intCast_zmod_eq_zero_iff_dvd _ w).mpr hdvd ▸ ⟨0, by ring⟩)
    refine ⟨(tInt : ℚ), numA, denA ^ 2, hnw_num, hnw_den_sq, hden_sq_ne,
      by simpa [Int.cast_pow] using hfrac, ?_⟩
    intro r U hr hUsq hAeq
    have hw_res := legendre_squarefree_of_sq_den_frac hwp hUsq hr hAeq hfrac hnw_num hnw_den
    have hleg_num : legendreSym w numA = -1 := (legendreSym.eq_neg_one_iff w).mpr hnum_nsq
    have hnot5_den : ¬ ((5 : ℤ) ∣ denA ^ 2) := by
      intro hdvd5
      have hd5 : (5 : ℤ) ∣ denA :=
        (int_prime_dvd_mul (by decide) (by simpa [sq] using hdvd5)).elim id id
      have hm : denA % 5 = 0 := Int.emod_eq_zero_of_dvd hd5
      dsimp [denA] at hm
      have htsq : tInt ^ 2 % 5 = 4 := by rw [sq, Int.mul_emod, ht_mod5]; norm_num
      omega
    have hnot5_num : ¬ ((5 : ℤ) ∣ numA) := by
      intro hdvd5
      have hm : numA % 5 = 0 := Int.emod_eq_zero_of_dvd hdvd5
      dsimp [numA, denA] at hm
      have htsq : tInt ^ 2 % 5 = 4 := by rw [sq, Int.mul_emod, ht_mod5]; norm_num
      have hden5 : (tInt ^ 2 + tInt + 1) % 5 = 2 := by omega
      have hlin5 : (tInt ^ 2 + tInt + 1 + 2 * tInt) % 5 = 1 := by omega
      have h1 : (tInt ^ 2 + tInt + 1) ^ 2 % 5 = 4 := by rw [sq, Int.mul_emod, hden5]; norm_num
      have h2 : (tInt ^ 2 + tInt + 1 + 2 * tInt) ^ 2 % 5 = 1 := by
        rw [sq, Int.mul_emod, hlin5]; norm_num
      omega
    have hnot5U : ¬ (5 ∣ U) :=
      not_prime_dvd_squarefree_of_unit_frac (by decide) hUsq hr hAeq
        (by simpa [Int.cast_pow] using hfrac) hnot5_num hnot5_den
    exact ⟨hw_res.1, hnot5U, hw_res.2.trans hleg_num⟩
  · right
    have hcop5 : Nat.Coprime w 5 := (hwp.coprime_iff_not_dvd).mpr hwnot5
    have hcop25 : Nat.Coprime w 25 := by simpa using hcop5.pow_right 2
    let crt := Nat.chineseRemainder hcop25 tMod.val 1
    let kNat : ℕ := crt.val / 25
    have hcrt_eq : crt.val = 25 * kNat + 1 := by
      have hm25 : crt.val % 25 = 1 := by
        have h1 : crt.val % 25 = 1 % 25 := crt.property.2
        omega
      have hdiv := Nat.div_add_mod crt.val 25
      dsimp [kNat]; omega
    let tInt : ℤ := (crt.val : ℤ)
    let kInt : ℤ := (kNat : ℤ)
    have ht_k : tInt = 25 * kInt + 1 := by dsimp [tInt, kInt]; exact_mod_cast hcrt_eq
    have ht_zmod : (tInt : ZMod w) = tMod := by
      have hnat : crt.val ≡ tMod.val [MOD w] := crt.property.1
      have hcast : (crt.val : ZMod w) = (tMod.val : ZMod w) :=
        (ZMod.natCast_eq_natCast_iff _ _ w).mpr hnat
      simpa [tInt, ZMod.natCast_zmod_val] using hcast
    let denRed : ℤ := 3 * (125 * kInt ^ 2 + 25 * kInt + 1)
    let linRed : ℤ := -11625 * kInt ^ 2 - 1275 * kInt - 35
    let numRed : ℤ := denRed ^ 2 + 4 * linRed ^ 2
    have hden5_eq : 3 * (tInt ^ 2 + 3 * tInt + 1) = 5 * denRed := by
      dsimp [denRed]; rw [ht_k]; ring
    have hlin5_eq :
        3 * (tInt ^ 2 + 3 * tInt + 1) + 2 * (-48 * tInt ^ 2 - 39 * tInt - 8) = 5 * linRed := by
      dsimp [linRed]; rw [ht_k]; ring
    have hfrac : ASecondParam (tInt : ℚ) = (numRed : ℚ) / (denRed : ℚ) ^ 2 := by
      unfold ASecondParam aSecondParam
      have hden_ne : (tInt : ℚ) ^ 2 + 3 * (tInt : ℚ) + 1 ≠ 0 :=
        sq_add_three_mul_add_one_ne_zero _
      have hdenRed_ne : (denRed : ℚ) ≠ 0 := by
        intro hz
        have : ((3 * (tInt ^ 2 + 3 * tInt + 1) : ℤ) : ℚ) = 0 := by
          rw [hden5_eq]; push_cast; rw [hz]; ring
        push_cast at this
        exact mul_ne_zero (by norm_num) hden_ne this
      have hEq1 : (3 : ℚ) * ((tInt : ℚ) ^ 2 + 3 * (tInt : ℚ) + 1) = 5 * (denRed : ℚ) := by
        exact_mod_cast hden5_eq
      have hEq2 :
          (3 : ℚ) * ((tInt : ℚ) ^ 2 + 3 * (tInt : ℚ) + 1) +
            2 * (-48 * (tInt : ℚ) ^ 2 - 39 * (tInt : ℚ) - 8) = 5 * (linRed : ℚ) := by
        exact_mod_cast hlin5_eq
      have ha_step :
          (1 + 2 * (-16 * (tInt : ℚ) ^ 2 - 13 * (tInt : ℚ) - 8 / 3) /
              ((tInt : ℚ) ^ 2 + 3 * (tInt : ℚ) + 1)) * (5 * (denRed : ℚ)) =
          5 * (linRed : ℚ) := by
        rw [← hEq1, ← hEq2]
        have hmul_den :
            (2 * (-16 * (tInt : ℚ) ^ 2 - 13 * (tInt : ℚ) - 8 / 3) /
              ((tInt : ℚ) ^ 2 + 3 * (tInt : ℚ) + 1)) *
              ((3 : ℚ) * ((tInt : ℚ) ^ 2 + 3 * (tInt : ℚ) + 1)) =
            (3 : ℚ) * (2 * (-16 * (tInt : ℚ) ^ 2 - 13 * (tInt : ℚ) - 8 / 3)) := by
          rw [mul_comm (3 : ℚ) ((tInt : ℚ) ^ 2 + 3 * (tInt : ℚ) + 1), ← mul_assoc,
            div_mul_cancel₀ _ hden_ne, mul_comm]
        calc (1 + 2 * (-16 * (tInt : ℚ) ^ 2 - 13 * (tInt : ℚ) - 8 / 3) /
              ((tInt : ℚ) ^ 2 + 3 * (tInt : ℚ) + 1)) *
              ((3 : ℚ) * ((tInt : ℚ) ^ 2 + 3 * (tInt : ℚ) + 1))
            = (3 : ℚ) * ((tInt : ℚ) ^ 2 + 3 * (tInt : ℚ) + 1) +
                (2 * (-16 * (tInt : ℚ) ^ 2 - 13 * (tInt : ℚ) - 8 / 3) /
                  ((tInt : ℚ) ^ 2 + 3 * (tInt : ℚ) + 1)) *
                  ((3 : ℚ) * ((tInt : ℚ) ^ 2 + 3 * (tInt : ℚ) + 1)) := by
              rw [add_mul, one_mul]
          _ = (3 : ℚ) * ((tInt : ℚ) ^ 2 + 3 * (tInt : ℚ) + 1) +
                2 * (-48 * (tInt : ℚ) ^ 2 - 39 * (tInt : ℚ) - 8) := by
              rw [hmul_den]; ring
      have ha_sq :
          (1 + 2 * (-16 * (tInt : ℚ) ^ 2 - 13 * (tInt : ℚ) - 8 / 3) /
              ((tInt : ℚ) ^ 2 + 3 * (tInt : ℚ) + 1)) ^ 2 * (denRed : ℚ) ^ 2 =
          (linRed : ℚ) ^ 2 := by
        apply mul_left_cancel₀ (by norm_num : (25 : ℚ) ≠ 0)
        have hsq25 :
            (25 : ℚ) * ((1 + 2 * (-16 * (tInt : ℚ) ^ 2 - 13 * (tInt : ℚ) - 8 / 3) /
              ((tInt : ℚ) ^ 2 + 3 * (tInt : ℚ) + 1)) ^ 2 * (denRed : ℚ) ^ 2) =
            ((1 + 2 * (-16 * (tInt : ℚ) ^ 2 - 13 * (tInt : ℚ) - 8 / 3) /
              ((tInt : ℚ) ^ 2 + 3 * (tInt : ℚ) + 1)) * (5 * (denRed : ℚ))) ^ 2 := by ring
        rw [hsq25, ha_step]; ring
      rw [eq_div_iff (pow_ne_zero 2 hdenRed_ne)]
      dsimp [numRed]; push_cast
      linear_combination 4 * ha_sq
    have hthree_zmod : (3 : ZMod w) ≠ 0 := by
      simpa using zmod_natCast_ne_zero_of_lt 3 (by omega) (by omega)
    have hdenRed_zmod :
        (5 : ZMod w) * (denRed : ZMod w) = 3 * (tMod ^ 2 + 3 * tMod + 1) := by
      have hcast := congrArg (fun n : ℤ => (n : ZMod w)) hden5_eq
      push_cast at hcast; rw [ht_zmod] at hcast; exact hcast.symm
    have hnw_denRed : ¬ ((w : ℤ) ∣ denRed) := by
      intro hdvd
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ w).mpr hdvd
      rw [hz, mul_zero] at hdenRed_zmod
      exact mul_ne_zero hthree_zmod hdenMod hdenRed_zmod.symm
    have hnw_denRed_sq : ¬ ((w : ℤ) ∣ denRed ^ 2) := fun hdvd =>
      hnw_denRed ((int_prime_dvd_mul hwp (by simpa [sq] using hdvd)).elim id id)
    have hdenRed_sq_ne : denRed ^ 2 ≠ 0 := fun h0 => hnw_denRed_sq (h0 ▸ dvd_zero _)
    have hlinRed_zmod :
        (5 : ZMod w) * (linRed : ZMod w) =
          3 * (tMod ^ 2 + 3 * tMod + 1) * aTarget := by
      have hcast := congrArg (fun n : ℤ => (n : ZMod w)) hlin5_eq
      push_cast at hcast; rw [ht_zmod] at hcast
      have hcast' :
          3 * (tMod ^ 2 + 3 * tMod + 1) + 2 * (-48 * tMod ^ 2 - 39 * tMod - 8) =
            (5 : ZMod w) * (linRed : ZMod w) := by linear_combination hcast
      have hmul_den :
          (3 * (tMod ^ 2 + 3 * tMod + 1)) *
            (2 * (-16 * tMod ^ 2 - 13 * tMod - 8 * (3 : ZMod w)⁻¹) / (tMod ^ 2 + 3 * tMod + 1)) =
          3 * (2 * (-16 * tMod ^ 2 - 13 * tMod - 8 * (3 : ZMod w)⁻¹)) := by
        rw [mul_assoc, mul_div_cancel₀ _ hdenMod]
      have hinv8 : (3 : ZMod w) * (8 * (3 : ZMod w)⁻¹) = 8 := by
        rw [← mul_assoc, mul_comm (3 : ZMod w) 8, mul_assoc, mul_inv_cancel₀ hthree_zmod, mul_one]
      calc (5 : ZMod w) * (linRed : ZMod w)
          = 3 * (tMod ^ 2 + 3 * tMod + 1) + 2 * (-48 * tMod ^ 2 - 39 * tMod - 8) := hcast'.symm
        _ = 3 * (tMod ^ 2 + 3 * tMod + 1) +
              3 * (2 * (-16 * tMod ^ 2 - 13 * tMod - 8 * (3 : ZMod w)⁻¹)) := by
            linear_combination 2 * hinv8
        _ = (3 * (tMod ^ 2 + 3 * tMod + 1)) *
              (1 + 2 * (-16 * tMod ^ 2 - 13 * tMod - 8 * (3 : ZMod w)⁻¹) /
                (tMod ^ 2 + 3 * tMod + 1)) := by
            linear_combination -hmul_den
        _ = 3 * (tMod ^ 2 + 3 * tMod + 1) * aTarget := by rw [haEq]
    have hnumRed_zmod :
        (25 : ZMod w) * (numRed : ZMod w) =
          (3 * (tMod ^ 2 + 3 * tMod + 1)) ^ 2 * (1 + 4 * aTarget ^ 2) := by
      dsimp [numRed]; push_cast
      have hcalc :
          (25 : ZMod w) * ((denRed : ZMod w) ^ 2 + 4 * (linRed : ZMod w) ^ 2) =
            ((5 : ZMod w) * (denRed : ZMod w)) ^ 2 +
              4 * ((5 : ZMod w) * (linRed : ZMod w)) ^ 2 := by ring
      rw [hcalc, hdenRed_zmod, hlinRed_zmod]; ring
    have hnumRed_nsq : ¬ IsSquare (numRed : ZMod w) := by
      rintro ⟨rq, hrq⟩
      have h25_sq : IsSquare ((25 : ZMod w) * (numRed : ZMod w)) := ⟨5 * rq, by rw [hrq]; ring⟩
      rw [hnumRed_zmod] at h25_sq
      rcases h25_sq with ⟨s, hs⟩
      apply haTarget
      have hfac_ne : (3 : ZMod w) * (tMod ^ 2 + 3 * tMod + 1) ≠ 0 :=
        mul_ne_zero hthree_zmod hdenMod
      refine ⟨s / (3 * (tMod ^ 2 + 3 * tMod + 1)), ?_⟩
      rw [div_mul_div_comm, ← sq (3 * (tMod ^ 2 + 3 * tMod + 1)), ← hs,
        mul_div_cancel_left₀ _ (pow_ne_zero 2 hfac_ne)]
    have hnw_numRed : ¬ ((w : ℤ) ∣ numRed) := fun hdvd =>
      hnumRed_nsq ((ZMod.intCast_zmod_eq_zero_iff_dvd _ w).mpr hdvd ▸ ⟨0, by ring⟩)
    refine ⟨(tInt : ℚ), numRed, denRed ^ 2, hnw_numRed, hnw_denRed_sq, hdenRed_sq_ne,
      by simpa [Int.cast_pow] using hfrac, ?_⟩
    intro r U hr hUsq hAeq
    have hw_res := legendre_squarefree_of_sq_den_frac hwp hUsq hr hAeq hfrac hnw_numRed hnw_denRed
    have hleg_num : legendreSym w numRed = -1 := (legendreSym.eq_neg_one_iff w).mpr hnumRed_nsq
    have hnot5_den : ¬ ((5 : ℤ) ∣ denRed ^ 2) := by
      intro hdvd5
      have hd5 : (5 : ℤ) ∣ denRed :=
        (int_prime_dvd_mul (by decide) (by simpa [sq] using hdvd5)).elim id id
      have hm : denRed % 5 = 0 := Int.emod_eq_zero_of_dvd hd5
      dsimp [denRed] at hm; omega
    have hnot5_num : ¬ ((5 : ℤ) ∣ numRed) := by
      intro hdvd5
      have hm : numRed % 5 = 0 := Int.emod_eq_zero_of_dvd hdvd5
      dsimp [numRed, denRed, linRed] at hm
      have hd_mod : (3 * (125 * kInt ^ 2 + 25 * kInt + 1)) % 5 = 3 := by omega
      have hl_mod : (-11625 * kInt ^ 2 - 1275 * kInt - 35) % 5 = 0 := by omega
      have hd_sq : (3 * (125 * kInt ^ 2 + 25 * kInt + 1)) ^ 2 % 5 = 4 := by
        rw [sq, Int.mul_emod, hd_mod]; norm_num
      have hl_sq : (-11625 * kInt ^ 2 - 1275 * kInt - 35) ^ 2 % 5 = 0 := by
        rw [sq, Int.mul_emod, hl_mod]; norm_num
      omega
    have hnot5U : ¬ (5 ∣ U) :=
      not_prime_dvd_squarefree_of_unit_frac (by decide) hUsq hr hAeq
        (by simpa [Int.cast_pow] using hfrac) hnot5_num hnot5_den
    exact ⟨hw_res.1, hnot5U, hw_res.2.trans hleg_num⟩

/-- Unit-represented witness for `5 < w` prime with `¬ IsSquare (5 : ZMod w)` and
`¬ IsSquare (-3 : ZMod w)` (Branch `A = 5`, `DL = DLFourthParam t`): produces `tNat : ℕ` with
`tNat % 5 = 4` together with an explicit `w`-unit representation `uDW / vDW` of
`DLFourthParam (tNat : ℚ)`. -/
private theorem exists_witness_fourth_unit {w : ℕ} (hwp : w.Prime) (hwgt : 5 < w)
    (hnotFive : ¬ IsSquare (5 : ZMod w)) (hnotThree : ¬ IsSquare (-3 : ZMod w)) :
    @legendreSym w ⟨hwp⟩ 5 = -1 ∧ ¬ (w ∣ 5) ∧
    ∃ (tNat : ℕ) (uDW vDW : ℤ),
      tNat % 5 = 4 ∧
      ¬ ((w : ℤ) ∣ uDW) ∧ ¬ ((w : ℤ) ∣ vDW) ∧
      DLFourthParam (tNat : ℚ) = (uDW : ℚ) / (vDW : ℚ) ∧
      (∀ (r : ℚ) (UD : ℕ), r ≠ 0 → Squarefree UD →
        DLFourthParam (tNat : ℚ) = r ^ 2 * (UD : ℚ) →
        ¬ (w ∣ UD) ∧ @legendreSym w ⟨hwp⟩ (UD : ℤ) = 1) := by
  have : Fact w.Prime := ⟨hwp⟩
  have hwnot5 : ¬ (w ∣ 5) := fun hdvd => by
    have hle5 : w ≤ 5 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hleg5 : legendreSym w 5 = -1 :=
    (legendreSym.eq_neg_one_iff w).mpr (by simpa using hnotFive)
  obtain ⟨tMod, hdenMod, hnumMod, hsqMod⟩ :=
    exists_zmod_witness_DLFourthParam hwgt hnotFive hnotThree
  have hcop : Nat.Coprime w 5 := (hwp.coprime_iff_not_dvd).mpr hwnot5
  let crt := Nat.chineseRemainder hcop tMod.val 4
  let tInt : ℤ := (crt.val : ℤ)
  have ht_zmod : (tInt : ZMod w) = tMod := by
    have hnat : crt.val ≡ tMod.val [MOD w] := crt.property.1
    have hcast : (crt.val : ZMod w) = (tMod.val : ZMod w) :=
      (ZMod.natCast_eq_natCast_iff _ _ w).mpr hnat
    simpa [tInt, ZMod.natCast_zmod_val] using hcast
  have ht_mod5 : crt.val % 5 = 4 := by
    have hm : crt.val % 5 = 4 % 5 := crt.property.2
    omega
  let denD : ℤ := 5 * (tInt ^ 2 + tInt + 1)
  let numD : ℤ := (33 * tInt ^ 2 + 25 * tInt + 25) * denD
  have hfrac : DLFourthParam (crt.val : ℚ) = (numD : ℚ) / (denD : ℚ) ^ 2 := by
    unfold DLFourthParam
    have hden_ne : (crt.val : ℚ) ^ 2 + (crt.val : ℚ) + 1 ≠ 0 := sq_add_self_add_one_ne_zero _
    have hdenD_ne_q : (denD : ℚ) ≠ 0 := by
      dsimp [denD, tInt]; push_cast; exact mul_ne_zero (by norm_num) hden_ne
    rw [eq_div_iff (pow_ne_zero 2 hdenD_ne_q)]
    dsimp [numD, denD, tInt]; push_cast; field_simp; ring
  have hfive_zmod : (5 : ZMod w) ≠ 0 := by
    simpa using zmod_natCast_ne_zero_of_lt 5 (by omega) hwgt
  have hdenD_zmod : (denD : ZMod w) = 5 * (tMod ^ 2 + tMod + 1) := by
    dsimp [denD]; push_cast; rw [ht_zmod]
  have hdenD_ne : (denD : ZMod w) ≠ 0 := by
    rw [hdenD_zmod]; exact mul_ne_zero hfive_zmod hdenMod
  have hnw_denD : ¬ ((w : ℤ) ∣ denD) := fun hdvd =>
    hdenD_ne ((ZMod.intCast_zmod_eq_zero_iff_dvd _ w).mpr hdvd)
  have hnw_denD_sq : ¬ ((w : ℤ) ∣ denD ^ 2) := fun hdvd =>
    hnw_denD ((int_prime_dvd_mul hwp (by simpa [sq] using hdvd)).elim id id)
  have hnumD_zmod :
      (numD : ZMod w) =
        (5 * (tMod ^ 2 + tMod + 1)) ^ 2 *
          ((33 * tMod ^ 2 + 25 * tMod + 25) / (5 * (tMod ^ 2 + tMod + 1))) := by
    dsimp [numD, denD]; push_cast; rw [ht_zmod]
    have hd5 : (5 : ZMod w) * (tMod ^ 2 + tMod + 1) ≠ 0 := mul_ne_zero hfive_zmod hdenMod
    field_simp [hd5]
  have hnumD_ne : (numD : ZMod w) ≠ 0 := by
    dsimp [numD, denD]; push_cast; rw [ht_zmod]
    exact mul_ne_zero hnumMod (mul_ne_zero hfive_zmod hdenMod)
  have hnw_numD : ¬ ((w : ℤ) ∣ numD) := fun hdvd =>
    hnumD_ne ((ZMod.intCast_zmod_eq_zero_iff_dvd _ w).mpr hdvd)
  have hnumD_sq : IsSquare (numD : ZMod w) := by
    rw [hnumD_zmod]
    rcases hsqMod with ⟨rq, hrq⟩
    exact ⟨(5 * (tMod ^ 2 + tMod + 1)) * rq, by rw [hrq]; ring⟩
  refine ⟨hleg5, hwnot5, crt.val, numD, denD ^ 2, ht_mod5, hnw_numD, hnw_denD_sq,
    by simpa [Int.cast_pow] using hfrac, ?_⟩
  intro r UD hr hUDsq hDLeq
  have hw_res := legendre_squarefree_of_sq_den_frac hwp hUDsq hr hDLeq hfrac hnw_numD hnw_denD
  have hleg_num : legendreSym w numD = 1 :=
    (legendreSym.eq_one_iff w hnumD_ne).mpr hnumD_sq
  exact ⟨hw_res.1, hw_res.2.trans hleg_num⟩

/-- Helper turning a zero of any one of the nine factors into a zero of `fiveUnknownComplementPoly`. -/
private lemma aeval_fiveUnknownComplementPoly_eq_zero_of_factor (v : Fin 6 → ℚ)
    (h : MvPolynomial.aeval v factorDyadicThreeSquares = 0 ∨
         MvPolynomial.aeval v factorThirdPoleTauFour = 0 ∨
         MvPolynomial.aeval v factorAtFiveTauParam = 0 ∨
         MvPolynomial.aeval v factorFirstParamTauZero = 0 ∨
         MvPolynomial.aeval v factorFirstParamTauParam = 0 ∨
         MvPolynomial.aeval v factorSecondParamTauZero = 0 ∨
         MvPolynomial.aeval v factorSecondParamTauParam = 0 ∨
         MvPolynomial.aeval v factorFourthParamTauZero = 0 ∨
         MvPolynomial.aeval v factorFourthParamTauParam = 0) :
    MvPolynomial.aeval v fiveUnknownComplementPoly = 0 :=
  aeval_prod9_eq_zero_of_or v
    factorDyadicThreeSquares factorThirdPoleTauFour factorAtFiveTauParam
    factorFirstParamTauZero factorFirstParamTauParam factorSecondParamTauZero
    factorSecondParamTauParam factorFourthParamTauZero factorFourthParamTauParam h

/-- **Completeness of `fiveUnknownComplementPoly`**:
Whenever `x ∉ Set.range (Int.cast : ℤ → ℚ)`, there exist five rational numbers
`y₁, y₂, y₃, y₄, y₅ ∈ ℚ` such that `MvPolynomial.aeval ![x, y₁, y₂, y₃, y₄, y₅] fiveUnknownComplementPoly = 0`. -/
theorem fiveUnknownComplementPoly_complete {x : ℚ}
    (hx_not_int : x ∉ Set.range (Int.cast : ℤ → ℚ)) :
    ∃ y1 y2 y3 y4 y5 : ℚ,
      MvPolynomial.aeval ![x, y1, y2, y3, y4, y5] fiveUnknownComplementPoly = 0 := by
  by_cases hx2 : IsLocalInt 2 x
  · -- `x ∈ ℤ_{(2)}`, so `¬ IsLocalInt w x` at some odd prime `w ≥ 3`!
    obtain ⟨w, hwp, hnot_wx⟩ :=
      (not_mem_range_intCast_iff_exists_prime_not_isLocalInt x).mp hx_not_int
    have hwne2 : w ≠ 2 := fun h2 => hnot_wx (h2 ▸ hx2)
    have hw_ge3 : 3 ≤ w := by
      have := hwp.two_le
      omega
    -- Exhaustive odd-prime dispatch across `w = 3`, `w = 5`, and `5 < w`:
    by_cases hcond_third : w = 3 ∨ (3 < w ∧ IsSquare (-3 : ZMod w))
    · -- Regime A: `factorThirdPoleTauFour` (`A = AThirdParam t`, `DL = 5`, `τ = 4`)
      obtain ⟨t, numA, qDen, hnw_numA, hnw_qDen, hqDen_ne, hA_pole, hwnot5, hUA_prop⟩ :=
        exists_witness_third_pole hwp hcond_third
      have hwne5 : w ≠ 5 := by
        rintro rfl
        exact hwnot5 (dvd_refl 5)
      have hA_dyadic : IsDyadicFiveModEight (AThirdParam t) := isDyadicFiveModEight_AThirdParam t
      obtain ⟨rA, UA, hrA_ne, hUA_pos, hUA_sq, hUA8, hA_eq⟩ :=
        exists_squarefree_five_mod_eight_of_dyadic_five hA_dyadic
      obtain ⟨hw_dvd_UA, hnot5_UA⟩ := hUA_prop rA UA hrA_ne hUA_pos hUA_sq hA_eq
      obtain ⟨ℓ, hℓp, s, rB, ubTwo, vbTwo, ubW, vbW, hℓ_gt, hrB_ne, hcong_UAp, hleg_ℓ_UA,
        hB_eq, hub2, hvb2, hb_two, hubW, hvbW, hb_w, _⟩ :=
        exists_param_s_case_second hwp hwne2 hwne5 hUA_pos hUA_sq hUA8 hw_dvd_UA hnot5_UA hrA_ne hA_eq
      let b : ℚ := dehomogB 5 s
      let c : ℚ := cBridge (AThirdParam t) b x
      have hc2 : IsLocalInt 2 (c / 16) :=
        isLocalInt_two_cBridge_div_sixteen hA_dyadic hub2 hvb2 hb_two hx2
      have hcw : IsLocalInt w (c / (w : ℚ) ^ 2) :=
        isLocalInt_odd_cBridge_div_sq_pole_unit hwp hwne2 hnot_wx hnw_numA hnw_qDen hA_pole
          hubW hvbW hb_w
      rcases hA_dyadic with ⟨_, kA2, vA2, hvA2_odd, _, hA_two_raw⟩
      let uA2 : ℤ := 5 * vA2 + 8 * kA2
      have huA2_odd : ¬ ((2 : ℤ) ∣ uA2) := by
        intro hd; have hm := Int.emod_eq_zero_of_dvd hd; dsimp [uA2] at hm; omega
      have huA2_vA2 : (uA2 * vA2) % 8 = 5 := by
        have hv8 := odd_sq_mod_eight_int hvA2_odd
        have hid : uA2 * vA2 = 5 * vA2 ^ 2 + 8 * (kA2 * vA2) := by dsimp [uA2]; ring
        rw [hid, Int.add_mul_emod_self_left, Int.mul_emod, hv8]; norm_num
      have hA_gt : (1 : ℚ) / 16 < AThirdParam t := by
        have hge5 := AThirdParam_ge_five t
        linarith
      obtain ⟨y, r, s', hQuat⟩ :=
        exists_quaternary_solution_tau_four hwp hwne2 hℓp hℓ_gt hUA_pos hUA_sq hUA8 hw_dvd_UA
          hcong_UAp hleg_ℓ_UA hrA_ne hA_eq hA_gt hrB_ne hB_eq huA2_odd hvA2_odd huA2_vA2
          hA_two_raw hnw_numA hnw_qDen hqDen_ne hA_pole hc2 hcw
      refine ⟨t, s, y, r, s', ?_⟩
      apply aeval_fiveUnknownComplementPoly_eq_zero_of_factor
      right; left
      unfold factorThirdPoleTauFour
      exact (quatFactorTauFour_aeval_eq_zero_iff
        (ratPolyRepresents_capAThird ![x, t, s, y, r, s'])
        (by simpa using ratPolyRepresents_const 5 ![x, t, s, y, r, s'])
        (isDyadicFiveModEight_AThirdParam t) isDyadicFiveModEight_five).mpr hQuat
    · -- `w ≠ 3` and `¬ IsSquare (-3 : ZMod w)`
      have hw_gt3 : 3 < w := by omega
      have hnotThree : ¬ IsSquare (-3 : ZMod w) := fun hsq => hcond_third (Or.inr ⟨hw_gt3, hsq⟩)
      by_cases hw5 : w = 5
      · -- Regime B: `w = 5`, `factorAtFiveTauParam` (`t = 2`, `A = AFirstParam 2`, `DL = 29`)
        subst hw5
        obtain ⟨t, hUA_prop, hleg5_29⟩ := exists_witness_at_five
        -- Actually use explicit `t0 := 2` so `AFirstParam 2 = 533 / 49` gives the `5`-unit form directly!
        let t0 : ℚ := 2
        have hA_dyadic : IsDyadicFiveModEight (AFirstParam t0) := isDyadicFiveModEight_AFirstParam t0
        have hA_unit5 : AFirstParam t0 = (533 : ℚ) / (49 : ℚ) := by
          dsimp [t0]; unfold AFirstParam aFirstParam; norm_num
        have hA_sq5 : AFirstParam t0 = ((533 : ℤ) : ℚ) / ((7 : ℤ) : ℚ) ^ 2 := by
          dsimp [t0]; unfold AFirstParam aFirstParam; norm_num
        obtain ⟨rA, UA, hrA_ne, hUA_pos, hUA_sq, hUA8, hA_eq⟩ :=
          exists_squarefree_five_mod_eight_of_dyadic_five hA_dyadic
        have hfive_res := legendre_squarefree_of_sq_den_frac (p := 5) (by decide) hUA_sq hrA_ne
          hA_eq hA_sq5 (by omega) (by omega)
        have hnot29_UA : ¬ (29 ∣ UA) :=
          not_prime_dvd_squarefree_of_unit_frac (p := 29) (by decide) hUA_sq hrA_ne hA_eq
            (show AFirstParam t0 = ((533 : ℤ) : ℚ) / ((49 : ℤ) : ℚ) by
              dsimp [t0]; unfold AFirstParam aFirstParam; norm_num)
            (by omega) (by omega)
        have hleg5_UA : @legendreSym 5 ⟨by decide⟩ (UA : ℤ) = -1 :=
          hfive_res.2.trans (by decide : @legendreSym 5 ⟨by decide⟩ 533 = -1)
        have hcop_UA_29 : Nat.Coprime UA 29 :=
          ((show Nat.Prime 29 by decide).coprime_iff_not_dvd.mpr hnot29_UA).symm
        obtain ⟨ℓ, hℓp, s, rB, ubTwo, vbTwo, ubW, vbW, hℓ_gt, hrB_ne, hcong_UA, hleg_ℓ_UA,
          hB_eq, hub2, hvb2, hb_two, hubW, hvbW, hb_w, _⟩ :=
          exists_param_s_case_first (w := 5) (UA := UA) (UD := 29) (εSign := 1)
            (by decide) (by decide) (Or.inl rfl)
            hUA_pos hUA_sq hUA8 (by decide) (prime_squarefree (by decide)) (by decide)
            hcop_UA_29 hfive_res.1 hleg5_UA (by decide) hleg5_29 hrA_ne hA_eq
        let b : ℚ := dehomogB 29 s
        let c : ℚ := cBridge (AFirstParam t0) b x
        have hc2 : IsLocalInt 2 (c / 16) :=
          isLocalInt_two_cBridge_div_sixteen hA_dyadic hub2 hvb2
            (by simpa [b] using hb_two) hx2
        have hcw : IsLocalInt 5 (c / (5 : ℚ) ^ 2) :=
          isLocalInt_odd_cBridge_div_sq_unit_pole (w := 5) (by decide) (by decide) hnot_wx
            (uAW := 533) (vAW := 49) (by omega) (by omega) (by simpa using hA_unit5)
            hubW hvbW (by simpa [b] using hb_w)
        obtain ⟨y, r, s', hQuat⟩ :=
          exists_quaternary_solution_case_first_param (w := 5) (by decide) (by decide) hℓp
            (by omega : UA + 5 < ℓ) hUA_pos hUA_sq hUA8 hfive_res.1 hleg5_UA hleg_ℓ_UA
            hcong_UA hrA_ne hA_eq hA_dyadic (uAW := 533) (vAW := 49) (by omega) (by omega)
            (by norm_num) (by simpa using hA_unit5) hrB_ne (by simpa [b] using hB_eq) hc2 hcw
        refine ⟨t0, s, y, r, s', ?_⟩
        apply aeval_fiveUnknownComplementPoly_eq_zero_of_factor
        right; right; left
        unfold factorAtFiveTauParam
        have hQuat' :
            (cBridge (1 + 4 * (aFirstParam t0) ^ 2) (dehomogB 29 s) x) ^ 2 -
              (1 + 4 * (aFirstParam t0) ^ 2) * y ^ 2 -
              16 * (1 + 4 * (aFirstParam t0) ^ 2) * (2 * dehomogB 29 s) *
                (r ^ 2 - (1 + 4 * (aFirstParam t0) ^ 2) * s' ^ 2) =
              16 * (1 + 4 * (aFirstParam t0) ^ 2) := by
          dsimp only [c, b] at hQuat
          unfold AFirstParam at hQuat
          exact hQuat
        exact (quatFactorTauParam_aeval_eq_zero_iff
          (ratPolyRepresents_smallAFirst ![x, t0, s, y, r, s'])
          (by simpa using ratPolyRepresents_const 29 ![x, t0, s, y, r, s'])
          hA_dyadic isDyadicFiveModEight_twentyNine).mpr hQuat'
      · -- `5 < w` and `¬ IsSquare (-3 : ZMod w)`
        have hw_odd : w % 2 = 1 := hwp.eq_two_or_odd.resolve_left hwne2
        have hw_gt5 : 5 < w := by omega
        have hw_mod4 : w % 4 = 3 ∨ w % 4 = 1 := by omega
        by_cases hfive_sq : IsSquare (5 : ZMod w)
        · -- Regime C: `IsSquare (5 : ZMod w)`, `AFirstParam` or `ASecondParam` (`DL = 5`)
          obtain ⟨hleg_w_5, hwnot5, hbranch⟩ :=
            exists_witness_first_or_second_unit hwp hw_gt5 hfive_sq hnotThree
          rcases hbranch with
            ⟨t, uAW, vAW, huAW, hvAW, hvAW_ne, hA_w, hUA_prop⟩ |
            ⟨t, uAW, vAW, huAW, hvAW, hvAW_ne, hA_w, hUA_prop⟩
          · -- `AFirstParam t`:
            have hA_dyadic := isDyadicFiveModEight_AFirstParam t
            obtain ⟨rA, UA, hrA_ne, hUA_pos, hUA_sq, hUA8, hA_eq⟩ :=
              exists_squarefree_five_mod_eight_of_dyadic_five hA_dyadic
            obtain ⟨hnot_w_UA, hnot5_UA, hleg_w_UA⟩ := hUA_prop rA UA hrA_ne hUA_sq hA_eq
            have hcop_UA_5 : Nat.Coprime UA 5 :=
              ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr hnot5_UA).symm
            rcases hw_mod4 with hw3 | hw1
            · obtain ⟨ℓ, hℓp, s, rB, ubTwo, vbTwo, ubW, vbW, hℓ_gt, hrB_ne, hcong_UA, hleg_ℓ_UA,
                hB_eq, hub2, hvb2, hb_two, hubW, hvbW, hb_w, _⟩ :=
                exists_param_s_case_first (UD := 5) (εSign := -1) hwp hwne2 (Or.inr rfl)
                  hUA_pos hUA_sq hUA8 (by decide) (prime_squarefree (by decide)) (by decide)
                  hcop_UA_5 hnot_w_UA hleg_w_UA hwnot5 hleg_w_5 hrA_ne hA_eq
              let c : ℚ := cBridge (AFirstParam t) (dehomogB 5 s) x
              have hc2 := isLocalInt_two_cBridge_div_sixteen hA_dyadic hub2 hvb2
                (by simpa using hb_two) hx2
              have hcw := isLocalInt_odd_cBridge_div_sq_unit_pole hwp hwne2 hnot_wx
                huAW hvAW hA_w hubW hvbW (by simpa using hb_w)
              obtain ⟨y, r, s', hQuat⟩ :=
                exists_quaternary_solution_case_first_zero hwp hw3 hℓp (by omega)
                  hUA_pos hUA_sq hUA8 hnot_w_UA hleg_w_UA hleg_ℓ_UA hcong_UA hrA_ne hA_eq
                  hrB_ne (by simpa using hB_eq) hc2 hcw
              refine ⟨t, s, y, r, s', ?_⟩
              apply aeval_fiveUnknownComplementPoly_eq_zero_of_factor
              right; right; right; left
              unfold factorFirstParamTauZero
              exact (quatFactorTauZero_aeval_eq_zero_iff
                (ratPolyRepresents_capAFirst ![x, t, s, y, r, s'])
                (by simpa using ratPolyRepresents_const 5 ![x, t, s, y, r, s'])
                hA_dyadic isDyadicFiveModEight_five).mpr hQuat
            · obtain ⟨ℓ, hℓp, s, rB, ubTwo, vbTwo, ubW, vbW, hℓ_gt, hrB_ne, hcong_UA, hleg_ℓ_UA,
                hB_eq, hub2, hvb2, hb_two, hubW, hvbW, hb_w, _⟩ :=
                exists_param_s_case_first (UD := 5) (εSign := 1) hwp hwne2 (Or.inl rfl)
                  hUA_pos hUA_sq hUA8 (by decide) (prime_squarefree (by decide)) (by decide)
                  hcop_UA_5 hnot_w_UA hleg_w_UA hwnot5 hleg_w_5 hrA_ne hA_eq
              let c : ℚ := cBridge (AFirstParam t) (dehomogB 5 s) x
              have hc2 := isLocalInt_two_cBridge_div_sixteen hA_dyadic hub2 hvb2
                (by simpa using hb_two) hx2
              have hcw := isLocalInt_odd_cBridge_div_sq_unit_pole hwp hwne2 hnot_wx
                huAW hvAW hA_w hubW hvbW (by simpa using hb_w)
              obtain ⟨y, r, s', hQuat⟩ :=
                exists_quaternary_solution_case_first_param hwp hw1 hℓp (by omega)
                  hUA_pos hUA_sq hUA8 hnot_w_UA hleg_w_UA hleg_ℓ_UA hcong_UA hrA_ne hA_eq
                  hA_dyadic huAW hvAW hvAW_ne hA_w hrB_ne (by simpa using hB_eq) hc2 hcw
              refine ⟨t, s, y, r, s', ?_⟩
              apply aeval_fiveUnknownComplementPoly_eq_zero_of_factor
              right; right; right; right; left
              unfold factorFirstParamTauParam
              exact (quatFactorTauParam_aeval_eq_zero_iff
                (ratPolyRepresents_smallAFirst ![x, t, s, y, r, s'])
                (by simpa using ratPolyRepresents_const 5 ![x, t, s, y, r, s'])
                hA_dyadic isDyadicFiveModEight_five).mpr (by simpa [AFirstParam] using hQuat)
          · -- `ASecondParam t`:
            have hA_dyadic := isDyadicFiveModEight_ASecondParam t
            obtain ⟨rA, UA, hrA_ne, hUA_pos, hUA_sq, hUA8, hA_eq⟩ :=
              exists_squarefree_five_mod_eight_of_dyadic_five hA_dyadic
            obtain ⟨hnot_w_UA, hnot5_UA, hleg_w_UA⟩ := hUA_prop rA UA hrA_ne hUA_sq hA_eq
            have hcop_UA_5 : Nat.Coprime UA 5 :=
              ((show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr hnot5_UA).symm
            rcases hw_mod4 with hw3 | hw1
            · obtain ⟨ℓ, hℓp, s, rB, ubTwo, vbTwo, ubW, vbW, hℓ_gt, hrB_ne, hcong_UA, hleg_ℓ_UA,
                hB_eq, hub2, hvb2, hb_two, hubW, hvbW, hb_w, _⟩ :=
                exists_param_s_case_first (UD := 5) (εSign := -1) hwp hwne2 (Or.inr rfl)
                  hUA_pos hUA_sq hUA8 (by decide) (prime_squarefree (by decide)) (by decide)
                  hcop_UA_5 hnot_w_UA hleg_w_UA hwnot5 hleg_w_5 hrA_ne hA_eq
              let c : ℚ := cBridge (ASecondParam t) (dehomogB 5 s) x
              have hc2 := isLocalInt_two_cBridge_div_sixteen hA_dyadic hub2 hvb2
                (by simpa using hb_two) hx2
              have hcw := isLocalInt_odd_cBridge_div_sq_unit_pole hwp hwne2 hnot_wx
                huAW hvAW hA_w hubW hvbW (by simpa using hb_w)
              obtain ⟨y, r, s', hQuat⟩ :=
                exists_quaternary_solution_case_first_zero hwp hw3 hℓp (by omega)
                  hUA_pos hUA_sq hUA8 hnot_w_UA hleg_w_UA hleg_ℓ_UA hcong_UA hrA_ne hA_eq
                  hrB_ne (by simpa using hB_eq) hc2 hcw
              refine ⟨t, s, y, r, s', ?_⟩
              apply aeval_fiveUnknownComplementPoly_eq_zero_of_factor
              right; right; right; right; right; left
              unfold factorSecondParamTauZero
              exact (quatFactorTauZero_aeval_eq_zero_iff
                (ratPolyRepresents_capASecond ![x, t, s, y, r, s'])
                (by simpa using ratPolyRepresents_const 5 ![x, t, s, y, r, s'])
                hA_dyadic isDyadicFiveModEight_five).mpr hQuat
            · obtain ⟨ℓ, hℓp, s, rB, ubTwo, vbTwo, ubW, vbW, hℓ_gt, hrB_ne, hcong_UA, hleg_ℓ_UA,
                hB_eq, hub2, hvb2, hb_two, hubW, hvbW, hb_w, _⟩ :=
                exists_param_s_case_first (UD := 5) (εSign := 1) hwp hwne2 (Or.inl rfl)
                  hUA_pos hUA_sq hUA8 (by decide) (prime_squarefree (by decide)) (by decide)
                  hcop_UA_5 hnot_w_UA hleg_w_UA hwnot5 hleg_w_5 hrA_ne hA_eq
              let c : ℚ := cBridge (ASecondParam t) (dehomogB 5 s) x
              have hc2 := isLocalInt_two_cBridge_div_sixteen hA_dyadic hub2 hvb2
                (by simpa using hb_two) hx2
              have hcw := isLocalInt_odd_cBridge_div_sq_unit_pole hwp hwne2 hnot_wx
                huAW hvAW hA_w hubW hvbW (by simpa using hb_w)
              obtain ⟨y, r, s', hQuat⟩ :=
                exists_quaternary_solution_case_first_param hwp hw1 hℓp (by omega)
                  hUA_pos hUA_sq hUA8 hnot_w_UA hleg_w_UA hleg_ℓ_UA hcong_UA hrA_ne hA_eq
                  hA_dyadic huAW hvAW hvAW_ne hA_w hrB_ne (by simpa using hB_eq) hc2 hcw
              refine ⟨t, s, y, r, s', ?_⟩
              apply aeval_fiveUnknownComplementPoly_eq_zero_of_factor
              right; right; right; right; right; right; left
              unfold factorSecondParamTauParam
              exact (quatFactorTauParam_aeval_eq_zero_iff
                (ratPolyRepresents_smallASecond ![x, t, s, y, r, s'])
                (by simpa using ratPolyRepresents_const 5 ![x, t, s, y, r, s'])
                hA_dyadic isDyadicFiveModEight_five).mpr (by simpa [ASecondParam] using hQuat)
        · -- Regime D: `¬ IsSquare (5 : ZMod w)` and `¬ IsSquare (-3 : ZMod w)` (`A = 5`, `DL = DLFourthParam tNat`)
          obtain ⟨hleg_w_5, hwnot5, tNat, uDW, vDW, ht5, huDW, hvDW, hDL_w, hUD_prop⟩ :=
            exists_witness_fourth_unit hwp hw_gt5 hfive_sq hnotThree
          let t : ℚ := (tNat : ℚ)
          have hDL_dyadic := isDyadicFiveModEight_DLFourthParam t
          obtain ⟨rD, UD, hrD_ne, hUD_pos, hUD_sq, hUD8, hDL_eq⟩ :=
            exists_squarefree_five_mod_eight_of_dyadic_five hDL_dyadic
          obtain ⟨hnot_w_UD, hleg_w_UD⟩ := hUD_prop rD UD hrD_ne hUD_sq hDL_eq
          obtain ⟨ℓ, hℓp, s, rB, ubTwo, vbTwo, ubW, vbW, hℓ_gt, hrB_ne, hcong_5, hleg_ℓ_5,
            hB_eq, hub2, hvb2, hb_two, hubW, hvbW, hb_w, _⟩ :=
            exists_param_s_case_fourth hwp hw_gt5 hleg_w_5 ht5 hUD_pos hUD_sq hUD8
              hnot_w_UD hleg_w_UD hrD_ne hDL_eq huDW hvDW hDL_w
          let c : ℚ := cBridge 5 (dehomogB (DLFourthParam t) s) x
          have hc2 := isLocalInt_two_cBridge_div_sixteen isDyadicFiveModEight_five
            hub2 hvb2 hb_two hx2
          have hcw := isLocalInt_odd_cBridge_div_sq_unit_pole (A := 5)
            (b := dehomogB (DLFourthParam t) s) (x := x) hwp hwne2 hnot_wx
            (uAW := 5) (vAW := 1)
            (fun hd => hwnot5 (Int.ofNat_dvd.mp hd))
            (fun hd => hwp.not_dvd_one (Int.ofNat_dvd.mp hd))
            (by norm_num) hubW hvbW hb_w
          rcases hw_mod4 with hw3 | hw1
          · obtain ⟨y, r, s', hQuat⟩ :=
              exists_quaternary_solution_case_fourth_zero hwp hw_gt5 hw3 hℓp (by omega)
                hleg_w_5 hleg_ℓ_5 hcong_5 hrB_ne hB_eq hc2 hcw
            refine ⟨t, s, y, r, s', ?_⟩
            apply aeval_fiveUnknownComplementPoly_eq_zero_of_factor
            right; right; right; right; right; right; right; left
            unfold factorFourthParamTauZero
            exact (quatFactorTauZero_aeval_eq_zero_iff
              (by simpa using ratPolyRepresents_const 5 ![x, t, s, y, r, s'])
              (ratPolyRepresents_dlFourth ![x, t, s, y, r, s'])
              isDyadicFiveModEight_five hDL_dyadic).mpr hQuat
          · obtain ⟨y, r, s', hQuat⟩ :=
              exists_quaternary_solution_case_fourth_param hwp hw_gt5 hw1 hℓp (by omega)
                hleg_w_5 hleg_ℓ_5 hcong_5 hrB_ne hB_eq hc2 hcw
            refine ⟨t, s, y, r, s', ?_⟩
            apply aeval_fiveUnknownComplementPoly_eq_zero_of_factor
            right; right; right; right; right; right; right; right
            unfold factorFourthParamTauParam
            have h5eq : (1 : ℚ) + 4 * (1 : ℚ) ^ 2 = 5 := by norm_num
            have hA5 : IsDyadicFiveModEight (1 + 4 * (1 : ℚ) ^ 2) := by
              rw [h5eq]; exact isDyadicFiveModEight_five
            have hQuat' :
                (cBridge (1 + 4 * (1 : ℚ) ^ 2) (dehomogB (DLFourthParam t) s) x) ^ 2 -
                  (1 + 4 * (1 : ℚ) ^ 2) * y ^ 2 -
                  16 * (1 + 4 * (1 : ℚ) ^ 2) * (2 * dehomogB (DLFourthParam t) s) *
                    (r ^ 2 - (1 + 4 * (1 : ℚ) ^ 2) * s' ^ 2) =
                  16 * (1 + 4 * (1 : ℚ) ^ 2) := by
              have hc_eq :
                  cBridge (1 + 4 * (1 : ℚ) ^ 2) (dehomogB (DLFourthParam t) s) x =
                    cBridge 5 (dehomogB (DLFourthParam t) s) x := by
                rw [h5eq]
              rw [hc_eq]
              exact hQuat
            exact (quatFactorTauParam_aeval_eq_zero_iff
              (by simpa using ratPolyRepresents_const 1 ![x, t, s, y, r, s'])
              (ratPolyRepresents_dlFourth ![x, t, s, y, r, s'])
              hA5 hDL_dyadic).mpr hQuat'
  · -- `¬ IsLocalInt 2 x`: `factorDyadicThreeSquares` vanishes!
    obtain ⟨y1, y2, y3, h3sq⟩ := exists_three_squares_of_not_isLocalInt_two hx2
    refine ⟨y1, y2, y3, 0, 0, ?_⟩
    apply aeval_fiveUnknownComplementPoly_eq_zero_of_factor
    left
    exact (factorDyadicThreeSquares_aeval_eq_zero_iff ![x, y1, y2, y3, 0, 0]).mpr h3sq

attribute [irreducible] fiveUnknownComplementPoly

/-- **Main Theorem: `ℚ \ ℤ` Is Diophantine over `ℚ` with 5 Unknowns**.
Improves Zhi-Wei Sun's 2026 record of `7` unknowns (`arXiv:2607.28606`) and Nicolas Daans's 2024
record of `10` unknowns (`arXiv:2301.02107v2`). -/
theorem rationals_complement_diophantine_5_unknowns (x : ℚ) :
    x ∉ Set.range (Int.cast : ℤ → ℚ) ↔
      ∃ y1 y2 y3 y4 y5 : ℚ,
        MvPolynomial.aeval ![x, y1, y2, y3, y4, y5] fiveUnknownComplementPoly = 0 := by
  constructor
  · exact fiveUnknownComplementPoly_complete
  · rintro ⟨y1, y2, y3, y4, y5, hzero⟩
    exact fiveUnknownComplementPoly_sound ![x, y1, y2, y3, y4, y5] hzero

/-- **Corollary: `ℤ` Is `∀₅`-Definable in `ℚ`** (narrowing Daans's Question 5.7 to `2 ≤ m ≤ 5`). -/
theorem integers_universally_definable_5_quantifiers (x : ℚ) :
    x ∈ Set.range (Int.cast : ℤ → ℚ) ↔
      ∀ y1 y2 y3 y4 y5 : ℚ,
        MvPolynomial.aeval ![x, y1, y2, y3, y4, y5] fiveUnknownComplementPoly ≠ 0 := by
  have h := rationals_complement_diophantine_5_unknowns x
  constructor
  · intro hx y1 y2 y3 y4 y5 hzero
    exact (h.mpr ⟨y1, y2, y3, y4, y5, hzero⟩) hx
  · intro hall
    by_contra hnot
    rcases h.mp hnot with ⟨y1, y2, y3, y4, y5, hzero⟩
    exact hall y1 y2 y3 y4 y5 hzero

/-! ## Section 5: `∀₉∃₅` Polynomial Compilation via Lagrange's Four-Square Theorem and the `2`-Adic Split-Discriminant Obstruction -/

private lemma rat_natAbs_sq (m : ℤ) : (m.natAbs : ℚ) ^ 2 = (m : ℚ) ^ 2 := by
  have hz : ((m.natAbs : ℤ) : ℚ) ^ 2 = (m : ℚ) ^ 2 := by
    rcases Int.natAbs_eq m with h | h
    · conv_rhs => rw [h]
    · conv_rhs => rw [h]
      push_cast; ring
  rw [← hz]
  simp only [Int.cast_natCast]

private theorem naturals_exists4_forall5_definable_of
    (F : MvPolynomial (Fin 6) ℤ)
    (hF_int : ∀ x : ℚ,
      x ∈ Set.range (Int.cast : ℤ → ℚ) ↔
        ∀ y1 y2 y3 y4 y5 : ℚ, MvPolynomial.aeval ![x, y1, y2, y3, y4, y5] F ≠ 0)
    (x : ℚ) :
    x ∈ Set.range (Nat.cast : ℕ → ℚ) ↔
      ∃ z1 z2 z3 z4 : ℚ,
        x = z1 ^ 2 + z2 ^ 2 + z3 ^ 2 + z4 ^ 2 ∧
        ∀ y1 y2 y3 y4 y5 : ℚ,
          MvPolynomial.aeval ![z1, y1, y2, y3, y4, y5] F *
          MvPolynomial.aeval ![z2, y1, y2, y3, y4, y5] F *
          MvPolynomial.aeval ![z3, y1, y2, y3, y4, y5] F *
          MvPolynomial.aeval ![z4, y1, y2, y3, y4, y5] F ≠ 0 := by
  constructor
  · rintro ⟨n, rfl⟩
    obtain ⟨a, b, c, d, h4⟩ := Nat.sum_four_squares n
    refine ⟨(a : ℚ), (b : ℚ), (c : ℚ), (d : ℚ), ?_, ?_⟩
    · rw [← h4]; push_cast; ring
    · intro y1 y2 y3 y4 y5
      have ha := (hF_int (a : ℚ)).mp ⟨(a : ℤ), by simp⟩ y1 y2 y3 y4 y5
      have hb := (hF_int (b : ℚ)).mp ⟨(b : ℤ), by simp⟩ y1 y2 y3 y4 y5
      have hc := (hF_int (c : ℚ)).mp ⟨(c : ℤ), by simp⟩ y1 y2 y3 y4 y5
      have hd := (hF_int (d : ℚ)).mp ⟨(d : ℤ), by simp⟩ y1 y2 y3 y4 y5
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc) hd
  · rintro ⟨z1, z2, z3, z4, hx_eq, hall⟩
    have hz1 : z1 ∈ Set.range (Int.cast : ℤ → ℚ) := by
      rw [hF_int]; intro y1 y2 y3 y4 y5 h0; apply hall y1 y2 y3 y4 y5; simp [h0]
    have hz2 : z2 ∈ Set.range (Int.cast : ℤ → ℚ) := by
      rw [hF_int]; intro y1 y2 y3 y4 y5 h0; apply hall y1 y2 y3 y4 y5; simp [h0]
    have hz3 : z3 ∈ Set.range (Int.cast : ℤ → ℚ) := by
      rw [hF_int]; intro y1 y2 y3 y4 y5 h0; apply hall y1 y2 y3 y4 y5; simp [h0]
    have hz4 : z4 ∈ Set.range (Int.cast : ℤ → ℚ) := by
      rw [hF_int]; intro y1 y2 y3 y4 y5 h0; apply hall y1 y2 y3 y4 y5; simp [h0]
    rcases hz1 with ⟨m1, rfl⟩
    rcases hz2 with ⟨m2, rfl⟩
    rcases hz3 with ⟨m3, rfl⟩
    rcases hz4 with ⟨m4, rfl⟩
    refine ⟨m1.natAbs ^ 2 + m2.natAbs ^ 2 + m3.natAbs ^ 2 + m4.natAbs ^ 2, ?_⟩
    rw [hx_eq]
    push_cast
    rw [rat_natAbs_sq, rat_natAbs_sq, rat_natAbs_sq, rat_natAbs_sq]

/-- **Lagrange `∃₄∀₅` Definability of `ℕ` in `ℚ`**:
Via Lagrange's four-square theorem (`Nat.sum_four_squares`) and `fiveUnknownComplementPoly`,
`ℕ ⊆ ℚ` is defined by four existential and five universal quantifiers over `ℚ` using a single
five-variable universal non-vanishing condition. -/
theorem naturals_exists4_forall5_definable (x : ℚ) :
    x ∈ Set.range (Nat.cast : ℕ → ℚ) ↔
      ∃ z1 z2 z3 z4 : ℚ,
        x = z1 ^ 2 + z2 ^ 2 + z3 ^ 2 + z4 ^ 2 ∧
        ∀ y1 y2 y3 y4 y5 : ℚ,
          MvPolynomial.aeval ![z1, y1, y2, y3, y4, y5] fiveUnknownComplementPoly *
          MvPolynomial.aeval ![z2, y1, y2, y3, y4, y5] fiveUnknownComplementPoly *
          MvPolynomial.aeval ![z3, y1, y2, y3, y4, y5] fiveUnknownComplementPoly *
          MvPolynomial.aeval ![z4, y1, y2, y3, y4, y5] fiveUnknownComplementPoly ≠ 0 :=
  naturals_exists4_forall5_definable_of fiveUnknownComplementPoly
    integers_universally_definable_5_quantifiers x

/-- Packing map `(t, z_1, ..., z_9, y_1, ..., y_5) : Fin 15 → ℚ` for `∀₉∃₅` polynomial
compilation over `ℚ`. -/
def pack15 (t : ℚ) (z : Fin 9 → ℚ) (y : Fin 5 → ℚ) (idx : Fin 15) : ℚ :=
  if idx.val = 0 then t
  else if h9 : idx.val ≤ 9 then z ⟨idx.val - 1, by omega⟩
  else y ⟨idx.val - 10, by omega⟩

/-- Generic `∀₉∃₅` polynomial compiler parameterized by any `6`-variable complement polynomial
`F ∈ ℤ[X, Y_1, ..., Y_5]`. Keeping `F` parametric avoids unfolding `fiveUnknownComplementPoly`
in the kernel during compilation soundness proofs. -/
noncomputable def compileForall9Exists5With
    (F : MvPolynomial (Fin 6) ℤ) (P : MvPolynomial (Fin 10) ℤ) : MvPolynomial (Fin 15) ℤ :=
  let liftP : MvPolynomial (Fin 15) ℤ :=
    MvPolynomial.rename (Fin.castLE (by decide : 10 ≤ 15)) P
  let liftF (i : Fin 9) : MvPolynomial (Fin 15) ℤ :=
    MvPolynomial.rename
      (Fin.cases ⟨i.val + 1, by omega⟩ (fun k : Fin 5 => ⟨k.val + 10, by omega⟩))
      F
  (MvPolynomial.X ⟨10, by decide⟩ * liftP - 1) *
    (liftF 0 * liftF 1 * liftF 2 * liftF 3 * liftF 4 * liftF 5 * liftF 6 * liftF 7 * liftF 8)

private theorem forall9_exists5_integer_compilation_of
    (F : MvPolynomial (Fin 6) ℤ)
    (hF_comp : ∀ x : ℚ,
      x ∉ Set.range (Int.cast : ℤ → ℚ) ↔
        ∃ y1 y2 y3 y4 y5 : ℚ, MvPolynomial.aeval ![x, y1, y2, y3, y4, y5] F = 0)
    (P : MvPolynomial (Fin 10) ℤ) (t : ℚ) :
    (∀ z : Fin 9 → ℤ,
      MvPolynomial.aeval (Fin.cons t (fun i => (z i : ℚ))) P ≠ 0) ↔
    (∀ z : Fin 9 → ℚ, ∃ y : Fin 5 → ℚ,
      MvPolynomial.aeval
        (fun idx : Fin 15 =>
          if h0 : idx.val = 0 then t
          else if h9 : idx.val ≤ 9 then z ⟨idx.val - 1, by omega⟩
          else y ⟨idx.val - 10, by omega⟩)
        (compileForall9Exists5With F P) = 0) := by
  have hF_int (x : ℚ) :
      x ∈ Set.range (Int.cast : ℤ → ℚ) →
        ∀ y1 y2 y3 y4 y5 : ℚ, MvPolynomial.aeval ![x, y1, y2, y3, y4, y5] F ≠ 0 := by
    intro hx y1 y2 y3 y4 y5 h0
    exact ((hF_comp x).mpr ⟨y1, y2, y3, y4, y5, h0⟩) hx
  have hpack_eq (z : Fin 9 → ℚ) (y : Fin 5 → ℚ) :
      (fun idx : Fin 15 =>
        if h0 : idx.val = 0 then t
        else if h9 : idx.val ≤ 9 then z ⟨idx.val - 1, by omega⟩
        else y ⟨idx.val - 10, by omega⟩) = pack15 t z y := by
    ext idx
    unfold pack15
    by_cases h0 : idx.val = 0 <;> simp [h0]
  have hP_eval (z : Fin 9 → ℚ) (y : Fin 5 → ℚ) :
      MvPolynomial.aeval (pack15 t z y)
        (MvPolynomial.rename (Fin.castLE (by decide : 10 ≤ 15)) P) =
      MvPolynomial.aeval (Fin.cons t z) P := by
    have hcomp :
        (pack15 t z y ∘ Fin.castLE (by decide : 10 ≤ 15)) = Fin.cons t z := by
      ext j
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
      · simp [pack15]
      · have hle9 : (i.val + 1) ≤ 9 := by omega
        simp [pack15, hle9]
    rw [MvPolynomial.aeval_rename, hcomp]
  have hF_eval (z : Fin 9 → ℚ) (y : Fin 5 → ℚ) (i : Fin 9) :
      MvPolynomial.aeval (pack15 t z y)
        (MvPolynomial.rename
          (Fin.cases (⟨i.val + 1, by omega⟩ : Fin 15)
            (fun k : Fin 5 => (⟨k.val + 10, by omega⟩ : Fin 15)))
          F) =
      MvPolynomial.aeval ![z i, y 0, y 1, y 2, y 3, y 4] F := by
    have hcomp :
        (pack15 t z y ∘
          Fin.cases (⟨i.val + 1, by omega⟩ : Fin 15)
            (fun k : Fin 5 => (⟨k.val + 10, by omega⟩ : Fin 15))) =
        ![z i, y 0, y 1, y 2, y 3, y 4] := by
      ext ⟨m, hm⟩
      rcases m with _ | _ | _ | _ | _ | m5
      · have hle9 : i.val + 1 ≤ 9 := by omega
        change pack15 t z y ⟨i.val + 1, by omega⟩ = z i
        simp [pack15, hle9]
      · change pack15 t z y ⟨10, by omega⟩ = y 0; simp [pack15]
      · change pack15 t z y ⟨11, by omega⟩ = y 1; simp [pack15]
      · change pack15 t z y ⟨12, by omega⟩ = y 2; simp [pack15]
      · change pack15 t z y ⟨13, by omega⟩ = y 3; simp [pack15]
      · have hm5 : m5 = 0 := by omega
        subst hm5
        change pack15 t z y ⟨14, by omega⟩ = y 4; simp [pack15]
    rw [MvPolynomial.aeval_rename, hcomp]
  constructor
  · intro hall_int z
    by_cases hmem : ∀ i : Fin 9, z i ∈ Set.range (Int.cast : ℤ → ℚ)
    · choose zInt hzInt using hmem
      have hne : MvPolynomial.aeval (Fin.cons t z) P ≠ 0 := by
        have hfun : z = fun i => (zInt i : ℚ) := funext fun i => (hzInt i).symm
        rw [hfun]
        exact hall_int zInt
      let y1 : ℚ := (MvPolynomial.aeval (Fin.cons t z) P)⁻¹
      let yVec : Fin 5 → ℚ := ![y1, 0, 0, 0, 0]
      refine ⟨yVec, ?_⟩
      rw [hpack_eq z yVec]
      unfold compileForall9Exists5With
      simp only [map_mul, map_sub, map_one, MvPolynomial.aeval_X]
      rw [hP_eval z yVec]
      have hy1 : pack15 t z yVec ⟨10, by decide⟩ = y1 := by simp [pack15, yVec]
      rw [hy1, inv_mul_cancel₀ hne, sub_self, zero_mul]
    · push Not at hmem
      rcases hmem with ⟨⟨i0, hi0_lt⟩, hi0⟩
      obtain ⟨y1, y2, y3, y4, y5, hF0⟩ := (hF_comp (z ⟨i0, hi0_lt⟩)).mp hi0
      let yVec : Fin 5 → ℚ := ![y1, y2, y3, y4, y5]
      refine ⟨yVec, ?_⟩
      rw [hpack_eq z yVec]
      unfold compileForall9Exists5With
      simp only [map_mul]
      rw [hF_eval z yVec 0, hF_eval z yVec 1, hF_eval z yVec 2, hF_eval z yVec 3,
        hF_eval z yVec 4, hF_eval z yVec 5, hF_eval z yVec 6, hF_eval z yVec 7,
        hF_eval z yVec 8]
      have hvec_y (x0 : ℚ) :
          (![x0, yVec 0, yVec 1, yVec 2, yVec 3, yVec 4] : Fin 6 → ℚ) =
            ![x0, y1, y2, y3, y4, y5] := by
        ext ⟨k, hk⟩
        rcases k with _ | _ | _ | _ | _ | k5
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · have hk5 : k5 = 0 := by omega
          subst hk5; rfl
      rw [hvec_y, hvec_y, hvec_y, hvec_y, hvec_y, hvec_y, hvec_y, hvec_y, hvec_y]
      rcases i0 with _ | _ | _ | _ | _ | _ | _ | _ | i8
      · have hz0 : z ⟨0, hi0_lt⟩ = z 0 := rfl; rw [hz0] at hF0; simp [hF0]
      · have hz1 : z ⟨1, hi0_lt⟩ = z 1 := rfl; rw [hz1] at hF0; simp [hF0]
      · have hz2 : z ⟨2, hi0_lt⟩ = z 2 := rfl; rw [hz2] at hF0; simp [hF0]
      · have hz3 : z ⟨3, hi0_lt⟩ = z 3 := rfl; rw [hz3] at hF0; simp [hF0]
      · have hz4 : z ⟨4, hi0_lt⟩ = z 4 := rfl; rw [hz4] at hF0; simp [hF0]
      · have hz5 : z ⟨5, hi0_lt⟩ = z 5 := rfl; rw [hz5] at hF0; simp [hF0]
      · have hz6 : z ⟨6, hi0_lt⟩ = z 6 := rfl; rw [hz6] at hF0; simp [hF0]
      · have hz7 : z ⟨7, hi0_lt⟩ = z 7 := rfl; rw [hz7] at hF0; simp [hF0]
      · have hi8 : i8 = 0 := by omega
        subst hi8
        have hz8 : z ⟨8, hi0_lt⟩ = z 8 := rfl; rw [hz8] at hF0; simp [hF0]
  · intro hall_rat zInt hP0
    let zRat : Fin 9 → ℚ := fun i => (zInt i : ℚ)
    obtain ⟨y, hy0⟩ := hall_rat zRat
    rw [hpack_eq zRat y] at hy0
    unfold compileForall9Exists5With at hy0
    simp only [map_mul, map_sub, map_one, MvPolynomial.aeval_X] at hy0
    rw [hP_eval zRat y,
      hF_eval zRat y 0, hF_eval zRat y 1, hF_eval zRat y 2, hF_eval zRat y 3,
      hF_eval zRat y 4, hF_eval zRat y 5, hF_eval zRat y 6, hF_eval zRat y 7,
      hF_eval zRat y 8] at hy0
    simp only [mul_eq_zero] at hy0
    rcases hy0 with hfirst | ((((((((hf0 | hf1) | hf2) | hf3) | hf4) | hf5) | hf6) | hf7) | hf8)
    · dsimp only [zRat] at hfirst
      rw [hP0, mul_zero, zero_sub] at hfirst
      exact neg_ne_zero.mpr one_ne_zero hfirst
    · exact hF_int (zRat 0) ⟨zInt 0, rfl⟩ (y 0) (y 1) (y 2) (y 3) (y 4) hf0
    · exact hF_int (zRat 1) ⟨zInt 1, rfl⟩ (y 0) (y 1) (y 2) (y 3) (y 4) hf1
    · exact hF_int (zRat 2) ⟨zInt 2, rfl⟩ (y 0) (y 1) (y 2) (y 3) (y 4) hf2
    · exact hF_int (zRat 3) ⟨zInt 3, rfl⟩ (y 0) (y 1) (y 2) (y 3) (y 4) hf3
    · exact hF_int (zRat 4) ⟨zInt 4, rfl⟩ (y 0) (y 1) (y 2) (y 3) (y 4) hf4
    · exact hF_int (zRat 5) ⟨zInt 5, rfl⟩ (y 0) (y 1) (y 2) (y 3) (y 4) hf5
    · exact hF_int (zRat 6) ⟨zInt 6, rfl⟩ (y 0) (y 1) (y 2) (y 3) (y 4) hf6
    · exact hF_int (zRat 7) ⟨zInt 7, rfl⟩ (y 0) (y 1) (y 2) (y 3) (y 4) hf7
    · exact hF_int (zRat 8) ⟨zInt 8, rfl⟩ (y 0) (y 1) (y 2) (y 3) (y 4) hf8

/-- Variable substitution `Fin 7 → MvPolynomial (Fin 10) ℤ` mapping `X_0, ..., X_5` to themselves
and `X_6` to `X_6^2 + X_7^2 + X_8^2 + X_9^2`. -/
noncomputable def substMap7To10 : Fin 7 → MvPolynomial (Fin 10) ℤ
  | ⟨0, _⟩ => MvPolynomial.X 0
  | ⟨1, _⟩ => MvPolynomial.X 1
  | ⟨2, _⟩ => MvPolynomial.X 2
  | ⟨3, _⟩ => MvPolynomial.X 3
  | ⟨4, _⟩ => MvPolynomial.X 4
  | ⟨5, _⟩ => MvPolynomial.X 5
  | ⟨_ + 6, _⟩ =>
      (MvPolynomial.X 6) ^ 2 + (MvPolynomial.X 7) ^ 2 +
        (MvPolynomial.X 8) ^ 2 + (MvPolynomial.X 9) ^ 2

private lemma aeval_substMap7To10 (t : ℚ) (z : Fin 9 → ℤ) (Q : MvPolynomial (Fin 7) ℤ) :
    MvPolynomial.aeval (Fin.cons t (fun i => (z i : ℚ)))
      (MvPolynomial.eval₂ MvPolynomial.C substMap7To10 Q) =
    MvPolynomial.aeval
      ![t, (z 0 : ℚ), (z 1 : ℚ), (z 2 : ℚ), (z 3 : ℚ), (z 4 : ℚ),
        (z 5 : ℚ) ^ 2 + (z 6 : ℚ) ^ 2 + (z 7 : ℚ) ^ 2 + (z 8 : ℚ) ^ 2] Q := by
  have hcons (k : Fin 9) :
      (Fin.cons t (fun i : Fin 9 => (z i : ℚ)) : Fin 10 → ℚ) k.succ = (z k : ℚ) := by
    simp
  have hcomp :
      (fun j : Fin 7 =>
        MvPolynomial.aeval (Fin.cons t (fun i => (z i : ℚ))) (substMap7To10 j)) =
      ![t, (z 0 : ℚ), (z 1 : ℚ), (z 2 : ℚ), (z 3 : ℚ), (z 4 : ℚ),
        (z 5 : ℚ) ^ 2 + (z 6 : ℚ) ^ 2 + (z 7 : ℚ) ^ 2 + (z 8 : ℚ) ^ 2] := by
    ext ⟨j, hj⟩
    rcases j with _ | _ | _ | _ | _ | _ | j6
    · simp [substMap7To10]
    · simp [substMap7To10]
    · simp only [substMap7To10, MvPolynomial.aeval_X]; exact hcons 1
    · simp only [substMap7To10, MvPolynomial.aeval_X]; exact hcons 2
    · simp only [substMap7To10, MvPolynomial.aeval_X]; exact hcons 3
    · simp only [substMap7To10, MvPolynomial.aeval_X]; exact hcons 4
    · have hj6 : j6 = 0 := by omega
      subst hj6
      simp only [substMap7To10, map_add, map_pow, MvPolynomial.aeval_X]
      change ((Fin.cons t (fun i => (z i : ℚ)) : Fin 10 → ℚ) (Fin.succ 5)) ^ 2 +
        ((Fin.cons t (fun i => (z i : ℚ)) : Fin 10 → ℚ) (Fin.succ 6)) ^ 2 +
        ((Fin.cons t (fun i => (z i : ℚ)) : Fin 10 → ℚ) (Fin.succ 7)) ^ 2 +
        ((Fin.cons t (fun i => (z i : ℚ)) : Fin 10 → ℚ) (Fin.succ 8)) ^ 2 =
        (z 5 : ℚ) ^ 2 + (z 6 : ℚ) ^ 2 + (z 7 : ℚ) ^ 2 + (z 8 : ℚ) ^ 2
      rw [hcons 5, hcons 6, hcons 7, hcons 8]
  induction Q using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.eval₂_C]; simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
      rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul, map_mul, hp,
        MvPolynomial.aeval_X, congrFun hcomp j]

/-- Generic Lagrange `ℤ^5 × ℕ → ∀₉∃₅` polynomial compiler parameterized by `F`. -/
noncomputable def compileLagrangeForall9Exists5With
    (F : MvPolynomial (Fin 6) ℤ) (Q : MvPolynomial (Fin 7) ℤ) : MvPolynomial (Fin 15) ℤ :=
  compileForall9Exists5With F (MvPolynomial.eval₂ MvPolynomial.C substMap7To10 Q)

private theorem forall9_exists5_lagrange_compilation_of
    (F : MvPolynomial (Fin 6) ℤ)
    (hF_comp : ∀ x : ℚ,
      x ∉ Set.range (Int.cast : ℤ → ℚ) ↔
        ∃ y1 y2 y3 y4 y5 : ℚ, MvPolynomial.aeval ![x, y1, y2, y3, y4, y5] F = 0)
    (Q : MvPolynomial (Fin 7) ℤ) (t : ℚ) :
    (∀ (z : Fin 5 → ℤ) (n : ℕ),
      MvPolynomial.aeval
        ![t, (z 0 : ℚ), (z 1 : ℚ), (z 2 : ℚ), (z 3 : ℚ), (z 4 : ℚ), (n : ℚ)] Q ≠ 0) ↔
    (∀ z : Fin 9 → ℚ, ∃ y : Fin 5 → ℚ,
      MvPolynomial.aeval
        (fun idx : Fin 15 =>
          if h0 : idx.val = 0 then t
          else if h9 : idx.val ≤ 9 then z ⟨idx.val - 1, by omega⟩
          else y ⟨idx.val - 10, by omega⟩)
        (compileLagrangeForall9Exists5With F Q) = 0) := by
  unfold compileLagrangeForall9Exists5With
  rw [← forall9_exists5_integer_compilation_of F hF_comp]
  constructor
  · intro hall z
    rw [aeval_substMap7To10]
    let n : ℕ := (z 5).natAbs ^ 2 + (z 6).natAbs ^ 2 + (z 7).natAbs ^ 2 + (z 8).natAbs ^ 2
    have hn_eq : ((z 5 : ℚ) ^ 2 + (z 6 : ℚ) ^ 2 + (z 7 : ℚ) ^ 2 + (z 8 : ℚ) ^ 2) = (n : ℚ) := by
      dsimp [n]; push_cast
      rw [rat_natAbs_sq, rat_natAbs_sq, rat_natAbs_sq, rat_natAbs_sq]
    rw [hn_eq]
    let z5 : Fin 5 → ℤ := ![z 0, z 1, z 2, z 3, z 4]
    have hv5 :
        (![t, (z5 0 : ℚ), (z5 1 : ℚ), (z5 2 : ℚ), (z5 3 : ℚ), (z5 4 : ℚ), (n : ℚ)] : Fin 7 → ℚ) =
        ![t, (z 0 : ℚ), (z 1 : ℚ), (z 2 : ℚ), (z 3 : ℚ), (z 4 : ℚ), (n : ℚ)] := by
      dsimp [z5]
    rw [← hv5]
    exact hall z5 n
  · intro hall z n
    obtain ⟨a, b, c, d, h4⟩ := Nat.sum_four_squares n
    let zFull : Fin 9 → ℤ := ![z 0, z 1, z 2, z 3, z 4, (a : ℤ), (b : ℤ), (c : ℤ), (d : ℤ)]
    have hspec := hall zFull
    rw [aeval_substMap7To10] at hspec
    have hvec_eq :
        (![t, (zFull 0 : ℚ), (zFull 1 : ℚ), (zFull 2 : ℚ), (zFull 3 : ℚ), (zFull 4 : ℚ),
          (zFull 5 : ℚ) ^ 2 + (zFull 6 : ℚ) ^ 2 + (zFull 7 : ℚ) ^ 2 + (zFull 8 : ℚ) ^ 2] :
          Fin 7 → ℚ) =
        ![t, (z 0 : ℚ), (z 1 : ℚ), (z 2 : ℚ), (z 3 : ℚ), (z 4 : ℚ), (n : ℚ)] := by
      have hsum :
          (zFull 5 : ℚ) ^ 2 + (zFull 6 : ℚ) ^ 2 + (zFull 7 : ℚ) ^ 2 + (zFull 8 : ℚ) ^ 2 =
            (n : ℚ) := by
        rw [← h4]
        dsimp [zFull]
        push_cast; ring
      rw [hsum]
      dsimp [zFull]
    rwa [hvec_eq] at hspec

/-- Explicit `∀₉∃₅` compiler transforming any `10`-variable integer polynomial
`P ∈ ℤ[T, Z_1, ..., Z_9]` into a `15`-variable integer polynomial `compileForall9Exists5 P`:
`(Y_1 * P(T, Z_1, ..., Z_9) - 1) * ∏_{i = 1}^9 F(Z_i, Y_1, ..., Y_5)`. -/
noncomputable def compileForall9Exists5
    (P : MvPolynomial (Fin 10) ℤ) : MvPolynomial (Fin 15) ℤ :=
  compileForall9Exists5With fiveUnknownComplementPoly P

/-- **`∀₉∃₅` Polynomial Compilation over `ℚ` (Daans Proposition 6.1 Upgraded from `10` to `5`)**:
For every polynomial `P ∈ ℤ[T, Z_1, ..., Z_9]` and every parameter `t ∈ ℚ`, universal non-vanishing
of `P(t, z_1, ..., z_9)` over `ℤ^9` is equivalent to the `∀₉∃₅` rational Diophantine sentence
`∀ z ∈ ℚ^9, ∃ y ∈ ℚ^5, (compileForall9Exists5 P)(t, z, y) = 0`. -/
theorem forall9_exists5_integer_compilation
    (P : MvPolynomial (Fin 10) ℤ) (t : ℚ) :
    (∀ z : Fin 9 → ℤ,
      MvPolynomial.aeval (Fin.cons t (fun i => (z i : ℚ))) P ≠ 0) ↔
    (∀ z : Fin 9 → ℚ, ∃ y : Fin 5 → ℚ,
      MvPolynomial.aeval
        (fun idx : Fin 15 =>
          if h0 : idx.val = 0 then t
          else if h9 : idx.val ≤ 9 then z ⟨idx.val - 1, by omega⟩
          else y ⟨idx.val - 10, by omega⟩)
        (compileForall9Exists5 P) = 0) :=
  forall9_exists5_integer_compilation_of fiveUnknownComplementPoly
    rationals_complement_diophantine_5_unknowns P t

/-- **Lagrange `ℤ^5 × ℕ → ∀₉∃₅` Polynomial Compilation over `ℚ`**:
Combining Lagrange's four-square theorem (`Nat.sum_four_squares`) with `compileForall9Exists5`
compiles any polynomial `Q ∈ ℤ[T, Z_1, ..., Z_5, W]` over `ℤ^5 × ℕ` into an explicit `∀₉∃₅`
polynomial equation over `ℚ`. -/
noncomputable def compileLagrangeForall9Exists5
    (Q : MvPolynomial (Fin 7) ℤ) : MvPolynomial (Fin 15) ℤ :=
  compileLagrangeForall9Exists5With fiveUnknownComplementPoly Q

theorem forall9_exists5_lagrange_compilation
    (Q : MvPolynomial (Fin 7) ℤ) (t : ℚ) :
    (∀ (z : Fin 5 → ℤ) (n : ℕ),
      MvPolynomial.aeval
        ![t, (z 0 : ℚ), (z 1 : ℚ), (z 2 : ℚ), (z 3 : ℚ), (z 4 : ℚ), (n : ℚ)] Q ≠ 0) ↔
    (∀ z : Fin 9 → ℚ, ∃ y : Fin 5 → ℚ,
      MvPolynomial.aeval
        (fun idx : Fin 15 =>
          if h0 : idx.val = 0 then t
          else if h9 : idx.val ≤ 9 then z ⟨idx.val - 1, by omega⟩
          else y ⟨idx.val - 10, by omega⟩)
        (compileLagrangeForall9Exists5 Q) = 0) :=
  forall9_exists5_lagrange_compilation_of fiveUnknownComplementPoly
    rationals_complement_diophantine_5_unknowns Q t

/-! ### Sharp `2`-Adic Split-Discriminant Parity Obstruction (`D_L ≡ 1 (mod 8)`) -/

/-- Predicate `D_L ∈ 1 + 8 ℤ_{(2)}` (`2`-adic split quadratic discriminant `D_L ≡ 1 (mod 8)`). -/
def IsDyadicOneModEight (DL : ℚ) : Prop :=
  ∃ u v : ℤ, ¬ ((2 : ℤ) ∣ v) ∧ v ≠ 0 ∧ DL = ((v + 8 * u : ℤ) : ℚ) / (v : ℚ)

/-- Any rational of exact `2`-adic valuation `+1` (`2 * (u / v)` with `u, v` odd) violates
`HasEvenDyadicVal`. -/
lemma not_hasEvenDyadicVal_of_two_mul_odd_unit {b : ℚ} {u v : ℤ}
    (hu : ¬ ((2 : ℤ) ∣ u)) (hv : ¬ ((2 : ℤ) ∣ v))
    (hb : b = 2 * ((u : ℚ) / (v : ℚ))) :
    ¬ HasEvenDyadicVal b := by
  rintro ⟨r, hr, uEven, vEven, huE, hvE, hbEven⟩
  have hv_ne : v ≠ 0 := fun h0 => hv (h0 ▸ dvd_zero 2)
  have hvE_ne : vEven ≠ 0 := fun h0 => hvE (h0 ▸ dvd_zero 2)
  have hv_q : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hv_ne
  have hvE_q : (vEven : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hvE_ne
  apply not_odd_factor_of_unit_frac Nat.prime_two (inv_ne_zero hr) hu
    (fun hd => (int_prime_dvd_mul Nat.prime_two hd).elim huE hv) hvE hvE_ne
  calc (r⁻¹) ^ 2 * ((2 : ℚ) * (u : ℚ))
      = (r⁻¹) ^ 2 * ((2 * ((u : ℚ) / (v : ℚ))) * (v : ℚ)) := by field_simp [hv_q]
    _ = (r⁻¹) ^ 2 * ((r ^ 2 * ((uEven : ℚ) / (vEven : ℚ))) * (v : ℚ)) := by rw [← hb, hbEven]
    _ = ((uEven * v : ℤ) : ℚ) / (vEven : ℚ) := by push_cast; field_simp [hr, hvE_q]

/-- **Sharp `2`-Adic Split-Discriminant Parity Obstruction (`D_L ≡ 1 (mod 8)`)**:
1. For *every* `D_L ∈ 1 + 8 ℤ_{(2)}` (`IsDyadicOneModEight DL`), there exists `s ∈ ℚ` (specifically
   `s = 0` or `s = 2`) such that `¬ HasEvenDyadicVal (dehomogB DL s)`; hence no `1 (mod 8)`
   discriminant can preserve universal even `2`-adic valuation on `dehomogB DL s`.
2. At `D_L = 9 ∈ 1 + 8 ℤ_{(2)}` (`A = 5 ∈ 5 + 8 ℤ_{(2)}`, `s = 0`), `dehomogB 9 0 = -2 ≠ 0` flips
   the `2`-adic Hilbert symbol `(5, 2 * b)_{ℚ_2}` from `-1` to `+1` and splits `(5, 2 * dehomogB 9 0)_ℚ`
   at **every** odd prime `w` (`∀ w, ¬ IsLocallyRamifiedOdd w 5 (2 * dehomogB 9 0)`). -/
theorem dyadic_split_discriminant_odd_valuation_obstruction :
    (∀ DL : ℚ, IsDyadicOneModEight DL →
      ∃ s : ℚ, (s = 0 ∨ s = 2) ∧ ¬ HasEvenDyadicVal (dehomogB DL s)) ∧
    (IsDyadicFiveModEight 5 ∧ IsDyadicOneModEight 9 ∧ dehomogB 9 0 ≠ 0 ∧
      ∀ w : ℕ, ¬ IsLocallyRamifiedOdd w 5 (2 * dehomogB 9 0)) := by
  refine ⟨?_, isDyadicFiveModEight_five, ⟨1, 1, by norm_num, one_ne_zero, by norm_num⟩,
    by unfold dehomogB; norm_num, ?_⟩
  · intro DL ⟨u, v, hv_odd, hv_ne, hDL⟩
    have hv_q : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hv_ne
    by_cases hu_even : (2 : ℤ) ∣ u
    · rcases hu_even with ⟨k, rfl⟩
      refine ⟨2, Or.inr rfl, ?_⟩
      have hnum_odd : ¬ ((2 : ℤ) ∣ (3 * v - 2 * k)) := by
        intro hd
        have : (2 : ℤ) ∣ v := by
          have hid : v = (3 * v - 2 * k) - 2 * (v - k) := by ring
          rw [hid]; exact dvd_sub hd (dvd_mul_right 2 _)
        exact hv_odd this
      apply not_hasEvenDyadicVal_of_two_mul_odd_unit hnum_odd hv_odd
      unfold dehomogB
      rw [hDL]
      field_simp [hv_q]; push_cast; ring
    · refine ⟨0, Or.inl rfl, ?_⟩
      have hneg_odd : ¬ ((2 : ℤ) ∣ (-u)) := fun hd => hu_even (dvd_neg.mp hd)
      apply not_hasEvenDyadicVal_of_two_mul_odd_unit hneg_odd hv_odd
      unfold dehomogB
      rw [hDL]
      field_simp [hv_q]; push_cast; ring
  · intro w hram
    have hwp : w.Prime := hram.1
    have hwne2 : w ≠ 2 := hram.2.1
    have h2b_eq : (2 : ℚ) * dehomogB 9 0 = -4 := by unfold dehomogB; norm_num
    rw [h2b_eq] at hram
    have hnot_w_4 : ¬ ((w : ℤ) ∣ (-4 : ℤ)) := by
      intro hd
      have h4 : w ∣ 2 ^ 2 := Int.ofNat_dvd.mp (dvd_neg.mp hd)
      exact hwne2 ((Nat.dvd_prime Nat.prime_two).mp (hwp.dvd_of_dvd_pow h4)
        |>.resolve_left hwp.ne_one)
    by_cases hw5 : w = 5
    · subst hw5
      rcases hram with ⟨_, _, rA, rB, aInt, bInt, hrA, hrB, hAeq, hBeq, hcases⟩
      -- `-4 = rB^2 * bInt` has even `5`-valuation (`-4 = (-4)/1`), so `bInt` cannot have odd `5`-valuation,
      -- and `5 = rA^2 * aInt` has odd `5`-valuation (`5 = 5 / 1`), so `aInt` cannot be coprime to `5`!
      rcases hcases with ⟨aUnit, haInt, hnaU, hnbI, hlegB⟩ |
          ⟨bUnit, _, hbInt, hnbU, _⟩ |
          ⟨_, bUnit, _, hbInt, _, hnbU, _⟩
      · -- Disjunct 1 requires `legendreSym 5 bInt = -1`, whereas `-4 = rB^2 * bInt` gives `legendreSym 5 bInt = 1`!
        -- Direct mod `5` reduction of `-4 * rB.den^2 = rB.num^2 * bInt`:
        have hrB_den_q : (rB.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr rB.den_nz
        have hcross_q : (-4 : ℚ) * (rB.den : ℚ) ^ 2 = (rB.num : ℚ) ^ 2 * (bInt : ℚ) := by
          calc (-4 : ℚ) * (rB.den : ℚ) ^ 2
              = (rB ^ 2 * (bInt : ℚ)) * (rB.den : ℚ) ^ 2 := by rw [← hBeq]
            _ = ((rB.den : ℚ) ^ 2 * rB ^ 2) * (bInt : ℚ) := by ring
            _ = (rB.num : ℚ) ^ 2 * (bInt : ℚ) := by rw [rat_den_sq_mul_sq rB]
        have hcross : (-4 : ℤ) * (rB.den : ℤ) ^ 2 = rB.num ^ 2 * bInt := by exact_mod_cast hcross_q
        have hnot5_num : ¬ ((5 : ℤ) ∣ rB.num) := by
          intro hd5
          have hd5_lhs : (5 : ℤ) ∣ ((-4 : ℤ) * (rB.den : ℤ) ^ 2) := by
            rw [hcross]
            exact dvd_mul_of_dvd_left (dvd_pow hd5 two_ne_zero) bInt
          have hd5_den : (5 : ℤ) ∣ (rB.den : ℤ) :=
            (int_prime_dvd_mul (by decide)
              (by simpa [sq] using ((int_prime_dvd_mul (by decide) hd5_lhs).resolve_left
                (by norm_num)))).elim id id
          have hg : 5 ∣ Nat.gcd rB.num.natAbs rB.den :=
            Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hd5) (Int.ofNat_dvd.mp hd5_den)
          rw [rB.reduced] at hg
          exact absurd hg (by decide)
        have : Fact (Nat.Prime 5) := ⟨by decide⟩
        have hb_zmod_ne : (bInt : ZMod 5) ≠ 0 := fun hz =>
          hnbI ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp hz)
        have hnum_zmod_ne : (rB.num : ZMod 5) ≠ 0 := fun hz =>
          hnot5_num ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp hz)
        have hzmod := congrArg (fun n : ℤ => (n : ZMod 5)) hcross
        push_cast at hzmod
        have hm4_1 : (-4 : ZMod 5) = 1 := rfl
        rw [hm4_1, one_mul] at hzmod
        have hb_sq : IsSquare (bInt : ZMod 5) := by
          refine ⟨(rB.den : ZMod 5) / (rB.num : ZMod 5), ?_⟩
          rw [div_mul_div_comm, ← sq (rB.den : ZMod 5), hzmod, ← sq (rB.num : ZMod 5),
            mul_div_cancel_left₀ _ (pow_ne_zero 2 hnum_zmod_ne)]
        have hleg1 : @legendreSym 5 ⟨by decide⟩ bInt = 1 :=
          (legendreSym.eq_one_iff 5 hb_zmod_ne).mpr hb_sq
        linarith
      · apply not_odd_factor_of_unit_frac (w := 5) (by decide) hrB hnbU (u := -4) (v := 1)
          (by norm_num) (by norm_num) one_ne_zero
        calc rB ^ 2 * ((5 : ℚ) * (bUnit : ℚ))
            = rB ^ 2 * (bInt : ℚ) := by rw [hbInt]; push_cast; rfl
          _ = (-4 : ℚ) / (1 : ℚ) := by rw [← hBeq]; norm_num
      · apply not_odd_factor_of_unit_frac (w := 5) (by decide) hrB hnbU (u := -4) (v := 1)
          (by norm_num) (by norm_num) one_ne_zero
        calc rB ^ 2 * ((5 : ℚ) * (bUnit : ℚ))
            = rB ^ 2 * (bInt : ℚ) := by rw [hbInt]; push_cast; rfl
          _ = (-4 : ℚ) / (1 : ℚ) := by rw [← hBeq]; norm_num
    · -- `w ≠ 5`: both `5 = 5 / 1` and `-4 = -4 / 1` are `w`-adic units!
      have hnot_w_5 : ¬ ((w : ℤ) ∣ (5 : ℤ)) := fun hd =>
        hw5 ((Nat.dvd_prime (by decide)).mp (Int.ofNat_dvd.mp hd) |>.resolve_left hwp.ne_one)
      exact not_ramified_odd_of_both_units hram
        hnot_w_5 (fun hd => hwp.not_dvd_one (Int.ofNat_dvd.mp hd)) one_ne_zero (by norm_num)
        hnot_w_4 (fun hd => hwp.not_dvd_one (Int.ofNat_dvd.mp hd)) one_ne_zero (by norm_num)

end TruthMines.UniversalDiophantineRationals
