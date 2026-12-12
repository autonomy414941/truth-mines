import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TruthMines.SkewAndSymmetricHadamardOpenOrders.Defs

/-!
# `ZMod ℓ` Determinant Nonresidue Certificates, Constrained Split Enumerations, and `(ZMod q)ˣ` Normalizer Restrictions

This module provides pure-kernel arithmetic and finite-group certificates associated with the
smallest open orders in the December 2026 census (`arXiv:2612.12658`):
- Symmetric conference matrices of order `146` (`d = 145`),
- Skew-Hadamard matrices of order `404 = 4 × 101` (`S² = -403 I`),
- Symmetric Hadamard matrices of order `428 = 4 × 107` (`H² = 428 I`).

Specifically (scoped strictly to the proved algebraic and arithmetic statements):
1. `even_cycle_count_of_comm_sq_zmod` proves that any `c × c` matrix `A` over `ZMod ℓ` satisfying
   `A * A = d • 1` where `ℓ` is an odd prime with `(d / ℓ) = -1` must have `Even c`.
2. Pure-kernel `ZMod ℓ` quadratic-nonresidue witness tables (`conferenceWitnesses`,
   `skewFourHundredFourWitnesses`, `symWitnesses`) certify `29` odd primes `q ≤ 146` at `d = 145`,
   `72` odd primes `q ≤ 404` at `d = -403`, and `72` odd primes `q ≤ 428` at `d = 428` admitting an
   odd prime `ℓ ≡ 1 (mod q)` with `(d / ℓ) = -1`, and classify which odd primes `q ≤ n` admit an
   arithmetic split `n = f + c * q` under the constrained predicate `isAdmissiblePrimeSplit` (`Even c`,
   `c ≥ 2`, and `f ≤ c`). Note that `isAdmissiblePrimeSplit` restricts to `f ≤ c` splits and does
   not by itself exclude `f > c` decompositions (for example `(q, c, f) = (19, 20, 48)` at `n = 428`)
   or bridge a matrix automorphism to `A * A = d • 1` without additional fixed-point / compression
   hypotheses.
3. For `(ZMod q)ˣ` (`q` prime) and `Equiv.Perm (Fin 4)`:
   - `odd_prime_perm_fin_four_eq_three` proves unconditionally that any odd prime `ℓ` admitting a
     nontrivial element `τ_orb : Equiv.Perm (Fin 4)` with `τ_orb ^ ℓ = 1` satisfies `ℓ = 3`.
   - `normalizer_unit_prime_dvd_pred` proves from Lagrange's theorem in `(ZMod q)ˣ` that any prime
     `ℓ` admitting a nontrivial unit `k : (ZMod q)ˣ` with `k ^ ℓ = 1` divides `q - 1`, forcing
     `ℓ = 3` at `q = 73`, `ℓ = 5` at `q = 101`, and `ℓ = 53` at `q = 107`
     (`normalizer_unit_forced_prime`).
-/

set_option autoImplicit false

namespace TruthMines.SkewAndSymmetricHadamardOpenOrders

open scoped Matrix

/-- **Core Determinant Nonresidue Obstruction:**
If `ℓ` is an odd prime, `d` is a quadratic nonresidue modulo `ℓ` (`d ^ ((ℓ - 1) / 2) = -1` in
`ZMod ℓ`), and `A : Matrix (Fin c) (Fin c) (ZMod ℓ)` satisfies `A * A = d • 1`, then `c` is even. -/
theorem even_cycle_count_of_comm_sq_zmod {c ℓ : ℕ} {d : ℤ}
    (hp : Nat.Prime ℓ) (hodd : ℓ % 2 = 1)
    (A : Matrix (Fin c) (Fin c) (ZMod ℓ))
    (hsq : A * A = (d : ZMod ℓ) • (1 : Matrix (Fin c) (Fin c) (ZMod ℓ)))
    (hnr : (d : ZMod ℓ) ^ ((ℓ - 1) / 2) = (-1 : ZMod ℓ)) :
    Even c := by
  by_contra hk
  rw [Nat.not_even_iff_odd] at hk
  rcases hk with ⟨m, rfl⟩
  have hdet : A.det * A.det = (d : ZMod ℓ) ^ (2 * m + 1) := by
    rw [← Matrix.det_mul, hsq, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
  have hℓ_gt2 : 2 < ℓ := by
    have h2 := hp.two_le
    omega
  have hhalf_pos : 0 < (ℓ - 1) / 2 := by omega
  have hne_one_neg : (1 : ZMod ℓ) ≠ (-1 : ZMod ℓ) := by
    intro h1
    have h2 : ((2 : ℕ) : ZMod ℓ) = 0 := by
      calc ((2 : ℕ) : ZMod ℓ) = (1 : ZMod ℓ) + 1 := by norm_num
        _ = (-1 : ZMod ℓ) + 1 := by rw [← h1]
        _ = 0 := neg_add_cancel (1 : ZMod ℓ)
    rw [ZMod.natCast_eq_zero_iff] at h2
    have hle : ℓ ≤ 2 := Nat.le_of_dvd (by decide) h2
    omega
  have hrhs : ((d : ZMod ℓ) ^ (2 * m + 1)) ^ ((ℓ - 1) / 2) = -1 := by
    rw [← pow_mul, mul_comm (2 * m + 1), pow_mul, hnr]
    exact Odd.neg_one_pow ⟨m, rfl⟩
  have hdet_ne : A.det ≠ 0 := by
    intro h0
    have hlhs0 : (A.det * A.det) ^ ((ℓ - 1) / 2) = 0 := by
      rw [h0, mul_zero, zero_pow hhalf_pos.ne']
    rw [hdet, hrhs] at hlhs0
    have h10 : ((1 : ℕ) : ZMod ℓ) = 0 := by
      calc ((1 : ℕ) : ZMod ℓ) = -(-1 : ZMod ℓ) := by simp
        _ = -(0 : ZMod ℓ) := by rw [hlhs0]
        _ = 0 := neg_zero
    rw [ZMod.natCast_eq_zero_iff] at h10
    have hle1 : ℓ ≤ 1 := Nat.le_of_dvd (by decide) h10
    omega
  have hfermat : (A.det * A.det) ^ ((ℓ - 1) / 2) = 1 := by
    have hpow : (A.det * A.det) ^ ((ℓ - 1) / 2) = A.det ^ (ℓ - 1) := by
      rw [← sq, ← pow_mul]
      congr 1
      omega
    rw [hpow]
    exact @ZMod.pow_card_sub_one_eq_one ℓ ⟨hp⟩ A.det hdet_ne
  rw [hdet, hrhs] at hfermat
  exact hne_one_neg hfermat.symm

/-- Structurally recursive binary modular exponentiation over `ℕ` for fast pure-kernel reduction. -/
def modPowFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, b, e, m =>
    if e = 0 then 1 % m
    else
      let half := modPowFuel fuel b (e / 2) m
      let sq := (half * half) % m
      if e % 2 = 0 then sq else (sq * b) % m

lemma modPowFuel_cast_zmod (fuel b e m : ℕ) (hfuel : e < 2 ^ fuel) :
    (modPowFuel fuel b e m : ZMod m) = (b : ZMod m) ^ e := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e = 0 := by omega
    subst he0
    simp [modPowFuel, ZMod.natCast_mod]
  | succ fuel ih =>
    unfold modPowFuel
    split_ifs with he0 he2
    · subst he0; simp [ZMod.natCast_mod]
    · have hlt : e / 2 < 2 ^ fuel := by rw [pow_succ] at hfuel; omega
      rw [ZMod.natCast_mod, Nat.cast_mul, ih (e / 2) hlt]
      have heq : e = e / 2 + e / 2 := by omega
      conv_rhs => rw [heq, pow_add]
    · have hlt : e / 2 < 2 ^ fuel := by rw [pow_succ] at hfuel; omega
      rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul, ih (e / 2) hlt]
      have heq : e = (e / 2 + e / 2) + 1 := by omega
      conv_rhs => rw [heq, pow_add, pow_add, pow_one]

/-- Structural trial-division check avoiding `WellFounded.fix` memory blowup in kernel reduction. -/
def noDivisorFuel : ℕ → ℕ → ℕ → Bool
  | 0, d, n => decide (n < d * d)
  | fuel + 1, d, n =>
    if n < d * d then true
    else if n % d == 0 then false
    else noDivisorFuel fuel (d + 1) n

/-- Fast pure-kernel primality predicate certified exact for all `n < 40804`. -/
def isPrimeFast (n : ℕ) : Bool :=
  decide (2 ≤ n) && noDivisorFuel 200 2 n

private lemma noDivisorFuel_sound (fuel d n : ℕ) (h : noDivisorFuel fuel d n = true) :
    ∀ k, d ≤ k → k * k ≤ n → ¬ (k ∣ n) := by
  induction fuel generalizing d with
  | zero =>
    simp only [noDivisorFuel, decide_eq_true_eq] at h
    intro k hdk hkk
    nlinarith
  | succ fuel ih =>
    unfold noDivisorFuel at h
    split_ifs at h with hlt hmod
    · intro k hdk hkk; nlinarith
    · intro k hdk hkk
      rcases eq_or_lt_of_le hdk with rfl | hgt
      · intro hdvd
        rw [beq_iff_eq] at hmod
        exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
      · exact ih (d + 1) h k hgt hkk

private lemma noDivisorFuel_complete (fuel d n : ℕ)
    (hp : Nat.Prime n) (hd : 2 ≤ d) (hbound : n < (d + fuel) * (d + fuel)) :
    noDivisorFuel fuel d n = true := by
  induction fuel generalizing d with
  | zero =>
    simp only [noDivisorFuel, decide_eq_true_eq]
    rw [add_zero] at hbound
    exact hbound
  | succ fuel ih =>
    unfold noDivisorFuel
    split_ifs with hlt hmod
    · rfl
    · exfalso
      rw [beq_iff_eq] at hmod
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
      have heq : n = d := (hp.dvd_iff_eq (by omega)).mp hdvd
      subst heq
      nlinarith
    · refine ih (d + 1) (by omega) ?_
      have heq : d + 1 + fuel = d + (fuel + 1) := by omega
      rwa [heq]

lemma isPrimeFast_sound {n : ℕ} (h : isPrimeFast n = true) : Nat.Prime n := by
  simp only [isPrimeFast, Bool.and_eq_true, decide_eq_true_eq] at h
  by_contra hnp
  have hmp : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
  have hsq : n.minFac * n.minFac ≤ n := by
    have hpow := Nat.minFac_sq_le_self (by omega) hnp
    rwa [sq] at hpow
  exact noDivisorFuel_sound 200 2 n h.2 n.minFac hmp.two_le hsq (Nat.minFac_dvd n)

lemma isPrimeFast_iff_prime {n : ℕ} (hn : n < 40804) :
    isPrimeFast n = true ↔ Nat.Prime n := by
  refine ⟨isPrimeFast_sound, fun hp => ?_⟩
  simp only [isPrimeFast, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hp.two_le, noDivisorFuel_complete 200 2 n hp (le_refl 2) (by omega)⟩

/-- Predicate checking that `(q, ℓ)` is a valid odd-prime nonresidue witness for integer `d`:
`q` and `ℓ` are odd primes (`ℓ < 40804`), `q ∣ (ℓ - 1)`, and `d ^ ((ℓ - 1) / 2) ≡ -1 (mod ℓ)`. -/
def isNonresidueWitness (d : ℤ) (q ℓ : ℕ) : Bool :=
  isPrimeFast q && (q % 2 == 1) &&
  isPrimeFast ℓ && (ℓ % 2 == 1) && (ℓ < 40804) &&
  ((ℓ - 1) % q == 0) &&
  (modPowFuel 16 (Int.toNat (d % (ℓ : ℤ))) ((ℓ - 1) / 2) ℓ == ℓ - 1)

lemma isNonresidueWitness_sound {d : ℤ} {q ℓ : ℕ}
    (h : isNonresidueWitness d q ℓ = true) :
    Nat.Prime q ∧ q % 2 = 1 ∧ Nat.Prime ℓ ∧ ℓ % 2 = 1 ∧ q ∣ (ℓ - 1) ∧
      (d : ZMod ℓ) ^ ((ℓ - 1) / 2) = (-1 : ZMod ℓ) := by
  simp only [isNonresidueWitness, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hqf, hqodd⟩, hℓf⟩, hℓodd⟩, _⟩, hdvd⟩, hpow⟩
  have hq : Nat.Prime q := isPrimeFast_sound hqf
  have hℓ : Nat.Prime ℓ := isPrimeFast_sound hℓf
  refine ⟨hq, hqodd, hℓ, hℓodd, Nat.dvd_of_mod_eq_zero hdvd, ?_⟩
  have hℓpos : 0 < ℓ := hℓ.pos
  have hmod_nonneg : 0 ≤ d % (ℓ : ℤ) := Int.emod_nonneg d (by omega)
  have hcast : ((Int.toNat (d % (ℓ : ℤ)) : ℕ) : ZMod ℓ) = (d : ZMod ℓ) := by
    have h1 : ((Int.toNat (d % (ℓ : ℤ)) : ℕ) : ℤ) = d % (ℓ : ℤ) := Int.toNat_of_nonneg hmod_nonneg
    have hdiv := Int.emod_add_mul_ediv d (ℓ : ℤ)
    have heq_int : ((Int.toNat (d % (ℓ : ℤ)) : ℕ) : ℤ) + (ℓ : ℤ) * (d / (ℓ : ℤ)) = d := by
      linarith
    have hcast_div := congr_arg (Int.cast : ℤ → ZMod ℓ) heq_int
    rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_self,
      zero_mul, add_zero] at hcast_div
    exact hcast_div
  have hfuel : (ℓ - 1) / 2 < 2 ^ 16 := by norm_num; omega
  rw [← hcast, ← modPowFuel_cast_zmod 16 _ _ _ hfuel, hpow]
  have h1ℓ : 1 ≤ ℓ := hℓ.one_lt.le
  rw [Nat.cast_sub h1ℓ, ZMod.natCast_self, zero_sub, Nat.cast_one]

/-- Constrained arithmetic split predicate for an odd prime `q` at order `n`: checks whether there
exists an even integer `c ≥ 2` with `c * q ≤ n` and remainder `f = n - c * q` satisfying `f ≤ c`
(and `f = 0 ∨ f = 2 ∨ 4 ∣ f` when `isHad = true`). Note: splits with `f > c` (such as
`(q, c, f) = (19, 20, 48)` at `n = 428`) lie outside this `f ≤ c` predicate. -/
def isAdmissiblePrimeSplit (n : ℕ) (isHad : Bool) (q : ℕ) : Bool :=
  (List.range (n / q + 1)).any fun c =>
    (c ≥ 2) && (c % 2 == 0) && (c * q ≤ n) &&
    let f := n - c * q
    (f ≤ c) && (!isHad || f == 0 || f == 2 || f % 4 == 0)

/-- `ZMod ℓ` nonresidue witnesses `(q, ℓ)` for the `29` odd primes `q ≤ 146` with no `f ≤ c` even
split at `n = 146` (`d = 145`). -/
def conferenceWitnesses : List (ℕ × ℕ) :=
  [(11, 23), (13, 53), (17, 103), (19, 191), (23, 277), (29, 233), (31, 311), (37, 223),
   (41, 83), (43, 173), (47, 283), (53, 107), (59, 1181), (61, 977), (67, 269), (71, 569),
   (79, 2213), (83, 167), (89, 2137), (97, 389), (101, 809), (103, 619), (107, 643),
   (109, 1091), (113, 227), (127, 2287), (131, 787), (137, 1097), (139, 557)]

/-- `ZMod ℓ` nonresidue witnesses `(q, ℓ)` for the `72` odd primes `q ≤ 404` with no `f ≤ c` even
Hadamard split at the smallest open skew-Hadamard order `n = 404 = 4 × 101` (`d = -403`). -/
def skewFourHundredFourWitnesses : List (ℕ × ℕ) :=
  [(13, 53), (17, 307), (19, 571), (23, 47), (29, 59), (31, 683), (37, 149), (41, 1231),
   (43, 431), (47, 1787), (53, 1061), (59, 1889), (61, 367), (71, 569), (73, 293), (79, 317),
   (83, 1163), (89, 179), (97, 389), (103, 1237), (107, 1499), (109, 1091), (113, 227),
   (127, 2287), (131, 263), (137, 823), (139, 7229), (149, 1193), (151, 1511), (157, 4397),
   (163, 5869), (167, 5011), (173, 347), (179, 359), (181, 1087), (191, 6113), (193, 1931),
   (197, 4729), (199, 797), (211, 10973), (223, 2677), (227, 5903), (229, 6871), (233, 1399),
   (239, 479), (241, 1447), (251, 5021), (257, 1543), (263, 5261), (269, 2153), (271, 2711),
   (277, 1109), (281, 3373), (283, 6793), (293, 1759), (307, 1229), (311, 1867), (313, 1879),
   (317, 9511), (331, 7283), (337, 3371), (347, 2083), (349, 3491), (353, 14827), (359, 719),
   (367, 2203), (373, 1493), (379, 4549), (383, 4597), (389, 9337), (397, 2383), (401, 3209)]

/-- `ZMod ℓ` nonresidue witnesses `(q, ℓ)` for the `72` odd primes `q ≤ 428` with no `f ≤ c` even
Hadamard split at the smallest open symmetric Hadamard order `n = 428 = 4 × 107` (`d = 428`). -/
def symWitnesses : List (ℕ × ℕ) :=
  [(19, 229), (23, 47), (29, 349), (31, 683), (37, 223), (41, 83), (43, 173), (47, 283),
   (59, 709), (61, 733), (67, 269), (73, 439), (79, 317), (83, 1993), (89, 1069), (97, 389),
   (101, 809), (103, 1237), (109, 3271), (113, 227), (127, 2287), (131, 263), (137, 2741),
   (139, 557), (149, 1789), (151, 1511), (157, 3769), (163, 5869), (167, 2339), (173, 1039),
   (179, 3581), (181, 1811), (191, 383), (193, 773), (197, 3547), (199, 3583), (211, 4643),
   (223, 2677), (227, 11351), (229, 2749), (233, 467), (239, 1913), (241, 1447), (251, 503),
   (257, 9767), (263, 1579), (269, 5381), (271, 2711), (277, 9419), (281, 5059), (283, 9623),
   (293, 587), (307, 7369), (311, 1867), (313, 21911), (317, 8243), (331, 1987), (337, 5393),
   (347, 6247), (349, 8377), (353, 14827), (359, 15797), (367, 3671), (373, 2239),
   (379, 4549), (383, 4597), (389, 9337), (397, 2383), (401, 3209), (409, 1637), (419, 839),
   (421, 6737)]

/-- Odd primes `q ≤ 146` satisfying `isAdmissiblePrimeSplit 146 false q`. -/
def conferenceSurvivors : List ℕ := [3, 5, 7, 73]

/-- Odd primes `q ≤ 404` satisfying `isAdmissiblePrimeSplit 404 true q`. -/
def skewFourHundredFourSurvivors : List ℕ := [3, 5, 7, 11, 67, 101]

/-- Odd primes `q ≤ 428` satisfying `isAdmissiblePrimeSplit 428 true q`. -/
def symSurvivors : List ℕ := [3, 5, 7, 11, 13, 17, 53, 71, 107]

theorem conference_witnesses_valid :
    conferenceWitnesses.length = 29 ∧
    (conferenceWitnesses.all fun p => isNonresidueWitness 145 p.1 p.2) = true := by
  decide +kernel

theorem skewFourHundredFour_witnesses_valid :
    skewFourHundredFourWitnesses.length = 72 ∧
    (skewFourHundredFourWitnesses.all fun p => isNonresidueWitness (-403) p.1 p.2) = true := by
  decide +kernel

theorem sym_witnesses_valid :
    symWitnesses.length = 72 ∧
    (symWitnesses.all fun p => isNonresidueWitness 428 p.1 p.2) = true := by
  decide +kernel

theorem conference_spectrum_complete :
    (List.range 147).all (fun q =>
      !(isPrimeFast q && (q % 2 == 1)) ||
      (conferenceWitnesses.any (fun p => p.1 == q) && !(isAdmissiblePrimeSplit 146 false q)) ||
      (q ∈ conferenceSurvivors && isAdmissiblePrimeSplit 146 false q)) = true := by
  decide +kernel

theorem skewFourHundredFour_spectrum_complete :
    (List.range 405).all (fun q =>
      !(isPrimeFast q && (q % 2 == 1)) ||
      (skewFourHundredFourWitnesses.any (fun p => p.1 == q) && !(isAdmissiblePrimeSplit 404 true q)) ||
      (q ∈ skewFourHundredFourSurvivors && isAdmissiblePrimeSplit 404 true q)) = true := by
  decide +kernel

theorem sym_spectrum_complete :
    (List.range 429).all (fun q =>
      !(isPrimeFast q && (q % 2 == 1)) ||
      (symWitnesses.any (fun p => p.1 == q) && !(isAdmissiblePrimeSplit 428 true q)) ||
      (q ∈ symSurvivors && isAdmissiblePrimeSplit 428 true q)) = true := by
  decide +kernel

/-- Arithmetic split uniqueness at `n = 146`, `q = 73` when `c ≥ 1` is even. -/
theorem conference_seventy_three_forced_two_cycles {c f : ℕ}
    (hc_pos : 1 ≤ c) (hc_even : Even c) (hsum : f + c * 73 = 146) :
    c = 2 ∧ f = 0 := by
  rcases hc_even with ⟨k, rfl⟩
  omega

/-- Arithmetic split uniqueness at `n = 404`, `q = 101` when `c` is even and `f < 202`. -/
theorem skew_hundred_one_forced_four_cycles {c f : ℕ}
    (hc_even : Even c) (hf : f < 202) (hsum : f + c * 101 = 404) :
    c = 4 ∧ f = 0 := by
  rcases hc_even with ⟨k, rfl⟩
  omega

/-- Arithmetic split uniqueness at `n = 428`, `q = 107` when `c` is even and `f < 214`. -/
theorem sym_one_hundred_seven_forced_four_cycles {c f : ℕ}
    (hc_even : Even c) (hf : f < 214) (hsum : f + c * 107 = 428) :
    c = 4 ∧ f = 0 := by
  rcases hc_even with ⟨k, rfl⟩
  omega

/-- Every odd-exponent permutation of `Fin 2` is trivial. -/
theorem no_odd_prime_centralizer_two_orbits {ℓ : ℕ}
    (hodd : ℓ % 2 = 1) (τ_orb : Equiv.Perm (Fin 2)) (hord : τ_orb ^ ℓ = 1) :
    τ_orb = 1 := by
  have hcard : Fintype.card (Equiv.Perm (Fin 2)) = 2 := by
    simp [Fintype.card_perm]
  have h2 : τ_orb ^ 2 = 1 := by
    have hpow_card := pow_card_eq_one (x := τ_orb)
    rwa [hcard] at hpow_card
  have hpow : τ_orb ^ ℓ = τ_orb := by
    obtain ⟨m, hm⟩ : ∃ m, ℓ = 2 * m + 1 := ⟨ℓ / 2, by omega⟩
    rw [hm, pow_add, pow_mul, h2, one_pow, one_mul, pow_one]
  rwa [hpow] at hord

/-- Any odd prime `ℓ` admitting a nontrivial permutation `τ_orb : Equiv.Perm (Fin 4)` with
`τ_orb ^ ℓ = 1` satisfies `ℓ = 3` (since `|S_4| = 24 = 2³ · 3`). -/
theorem odd_prime_perm_fin_four_eq_three {ℓ : ℕ}
    (hp : Nat.Prime ℓ) (hodd_ℓ : ℓ % 2 = 1)
    (τ_orb : Equiv.Perm (Fin 4)) (hord : τ_orb ^ ℓ = 1) (hne : τ_orb ≠ 1) :
    ℓ = 3 := by
  by_contra hne3
  have hge5 : 5 ≤ ℓ := by
    have h2 := hp.two_le
    omega
  have hdvd_card : orderOf τ_orb ∣ 24 := by
    have h := orderOf_dvd_card (x := τ_orb)
    rw [Fintype.card_perm, Fintype.card_fin] at h
    exact h
  have hdvd_l : orderOf τ_orb ∣ ℓ := orderOf_dvd_of_pow_eq_one hord
  have hcop : Nat.Coprime ℓ 24 := by
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hdvd24
    have hle24 : ℓ ≤ 24 := Nat.le_of_dvd (by decide) hdvd24
    exact (by decide : ∀ x ≤ 24, Nat.Prime x → 5 ≤ x → ¬ (x ∣ 24)) ℓ hle24 hp hge5 hdvd24
  have h1 : orderOf τ_orb = 1 :=
    Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd_l hdvd_card)
  exact hne (orderOf_eq_one_iff.mp h1)

/-- **Lagrange Divisibility in `(ZMod q)ˣ`**:
if `q` and `ℓ` are primes and `k : (ZMod q)ˣ` satisfies `k ^ ℓ = 1` with `k ≠ 1` (representing a
nontrivial prime-order automorphism of `C_q`), then `ℓ ∣ (q - 1)`. -/
theorem normalizer_unit_prime_dvd_pred {q ℓ : ℕ}
    (hpq : Nat.Prime q) (hpℓ : Nat.Prime ℓ)
    (k : (ZMod q)ˣ) (hk_pow : k ^ ℓ = 1) (hk_ne : k ≠ 1) :
    ℓ ∣ (q - 1) := by
  have : Fact (Nat.Prime q) := ⟨hpq⟩
  have hdvd_l : orderOf k ∣ ℓ := orderOf_dvd_of_pow_eq_one hk_pow
  have hne1 : orderOf k ≠ 1 := fun h1 => hk_ne (orderOf_eq_one_iff.mp h1)
  have hord_eq : orderOf k = ℓ := ((Nat.dvd_prime hpℓ).mp hdvd_l).resolve_left hne1
  have hdvd_card : orderOf k ∣ Fintype.card (ZMod q)ˣ := orderOf_dvd_card (x := k)
  rw [hord_eq, ZMod.card_units_eq_totient, Nat.totient_prime hpq] at hdvd_card
  exact hdvd_card

/-- Concrete odd-prime `(ZMod q)ˣ` automorphism restrictions at `q ∈ {73, 101, 107}`:
any odd prime `ℓ` admitting `k : (ZMod q)ˣ` with `k ^ ℓ = 1` and `k ≠ 1` is uniquely `ℓ = 3`
(for `q = 73`), `ℓ = 5` (for `q = 101`), or `ℓ = 53` (for `q = 107`). -/
theorem normalizer_unit_forced_prime {q ℓ : ℕ}
    (hpq : Nat.Prime q) (hpℓ : Nat.Prime ℓ) (hodd : ℓ % 2 = 1)
    (k : (ZMod q)ˣ) (hk_pow : k ^ ℓ = 1) (hk_ne : k ≠ 1) :
    (q = 73 → ℓ = 3) ∧ (q = 101 → ℓ = 5) ∧ (q = 107 → ℓ = 53) := by
  have hdvd : ℓ ∣ (q - 1) := normalizer_unit_prime_dvd_pred hpq hpℓ k hk_pow hk_ne
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    have hle : ℓ ≤ 72 := Nat.le_of_dvd (by decide) hdvd
    exact (by decide : ∀ x ≤ 72, Nat.Prime x → x % 2 = 1 → x ∣ 72 → x = 3) ℓ hle hpℓ hodd hdvd
  · rintro rfl
    have hle : ℓ ≤ 100 := Nat.le_of_dvd (by decide) hdvd
    exact (by decide : ∀ x ≤ 100, Nat.Prime x → x % 2 = 1 → x ∣ 100 → x = 5) ℓ hle hpℓ hodd hdvd
  · rintro rfl
    have hle : ℓ ≤ 106 := Nat.le_of_dvd (by decide) hdvd
    exact (by decide : ∀ x ≤ 106, Nat.Prime x → x % 2 = 1 → x ∣ 106 → x = 53) ℓ hle hpℓ hodd hdvd

end TruthMines.SkewAndSymmetricHadamardOpenOrders
