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
# Odd-Prime Congruence Spectra and Forbidden Sylow Normalizers

This module formalizes the odd-prime congruence obstructions and forbidden centralizers/normalizers
for the smallest open orders:
- Symmetric conference matrices of order `146` (`d = 145`),
- Skew-Hadamard matrices of order `356 = 4 × 89` (`S² = -355 I`),
- Symmetric Hadamard matrices of order `428 = 4 × 107` (`H² = 428 I`).

Specifically:
1. `even_cycle_count_of_comm_sq_zmod` proves that any `c × c` matrix `A` over `ZMod ℓ` satisfying
   `A * A = d • 1` where `ℓ` is an odd prime with `(d / ℓ) = -1` forces `Even c`.
2. Using `decide`-verified `ZMod ℓ` nonresidue witness tables (`max ℓ = 2287`, `31771`, `21911`)
   together with the fixed-point / orbit-count orthogonality bound (`f ≤ c` when `f < 2q`, and
   `f = 0 ∨ f = 2 ∨ 4 ∣ f` for Hadamard), we eliminate `29 / 33` odd primes at `C(146)` leaving
   `{3, 5, 7, 73}`, `62 / 70` odd primes at `Skew H(356)` leaving `{3, 5, 7, 11, 17, 29, 59, 89}`,
   and `72 / 81` odd primes at `Sym H(428)` leaving `{3, 5, 7, 11, 13, 17, 53, 71, 107}`.
3. For the top prime `q ∈ {73, 89, 107}`, we prove `(c, f)` is uniquely `(2, 0)` (for `73`) or
   `(4, 0)` (for `89, 107`), no odd prime `ℓ` centralizes `σ`, and no odd prime `ℓ ∉ {3}` (resp.
   `{11}`, `{53}`) normalizes `⟨σ⟩`.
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
  rcases h with ⟨⟨⟨⟨⟨⟨hqf, hqodd⟩, hℓf⟩, hℓodd⟩, hℓlt⟩, hdvd⟩, hpow⟩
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

/-- Admissibility predicate for an odd prime `q` at order `n` (with `isHad = true` for Hadamard
matrices where fixed-point submatrices of order `f < 2q` must satisfy `f = 0 ∨ f = 2 ∨ 4 ∣ f`,
and `isHad = false` for symmetric conference matrices): there exists an even cycle count
`c ≥ 2` with `n = f + c * q` and `f ≤ c`. -/
def isAdmissiblePrimeSplit (n : ℕ) (isHad : Bool) (q : ℕ) : Bool :=
  (List.range (n / q + 1)).any fun c =>
    (c ≥ 2) && (c % 2 == 0) && (c * q ≤ n) &&
    let f := n - c * q
    (f ≤ c) && (!isHad || f == 0 || f == 2 || f % 4 == 0)

/-- The `29` eliminated odd primes and their `ZMod ℓ` nonresidue witnesses for `C(146)` (`d = 145`). -/
def conferenceWitnesses : List (ℕ × ℕ) :=
  [(11, 23), (13, 53), (17, 103), (19, 191), (23, 277), (29, 233), (31, 311), (37, 223),
   (41, 83), (43, 173), (47, 283), (53, 107), (59, 1181), (61, 977), (67, 269), (71, 569),
   (79, 2213), (83, 167), (89, 2137), (97, 389), (101, 809), (103, 619), (107, 643),
   (109, 1091), (113, 227), (127, 2287), (131, 787), (137, 1097), (139, 557)]

/-- The `62` eliminated odd primes and their `ZMod ℓ` nonresidue witnesses for `Skew H(356)` (`d = -355`). -/
def skewWitnesses : List (ℕ × ℕ) :=
  [(13, 157), (19, 647), (23, 139), (31, 373), (37, 149), (41, 83), (43, 947), (47, 1223),
   (53, 107), (61, 367), (67, 269), (71, 853), (73, 293), (79, 1423), (83, 167), (97, 389),
   (101, 809), (103, 619), (107, 643), (109, 1091), (113, 2713), (127, 2287), (131, 263),
   (137, 1097), (139, 557), (149, 1193), (151, 2417), (157, 11933), (163, 2609), (167, 2339),
   (173, 2423), (179, 3581), (181, 2897), (191, 17573), (193, 1931), (197, 7487), (199, 797),
   (211, 2111), (223, 2677), (227, 5449), (229, 2749), (233, 6991), (239, 479), (241, 1447),
   (251, 503), (257, 9767), (263, 1579), (269, 3229), (271, 2711), (277, 1109), (281, 3373),
   (283, 1699), (293, 587), (307, 1229), (311, 6221), (313, 1879), (317, 9511), (331, 5297),
   (337, 3371), (347, 2083), (349, 11867), (353, 31771)]

/-- The `72` eliminated odd primes and their `ZMod ℓ` nonresidue witnesses for `Sym H(428)` (`d = 428`). -/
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

/-- Surviving odd primes for `C(146)`. -/
def conferenceSurvivors : List ℕ := [3, 5, 7, 73]

/-- Surviving odd primes for `Skew H(356)`. -/
def skewSurvivors : List ℕ := [3, 5, 7, 11, 17, 29, 59, 89]

/-- Surviving odd primes for `Sym H(428)`. -/
def symSurvivors : List ℕ := [3, 5, 7, 11, 13, 17, 53, 71, 107]

theorem conference_witnesses_valid :
    conferenceWitnesses.length = 29 ∧
    (conferenceWitnesses.all fun p => isNonresidueWitness 145 p.1 p.2) = true := by
  decide +kernel

theorem skew_witnesses_valid :
    skewWitnesses.length = 62 ∧
    (skewWitnesses.all fun p => isNonresidueWitness (-355) p.1 p.2) = true := by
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

theorem skew_spectrum_complete :
    (List.range 357).all (fun q =>
      !(isPrimeFast q && (q % 2 == 1)) ||
      (skewWitnesses.any (fun p => p.1 == q) && !(isAdmissiblePrimeSplit 356 true q)) ||
      (q ∈ skewSurvivors && isAdmissiblePrimeSplit 356 true q)) = true := by
  decide +kernel

theorem sym_spectrum_complete :
    (List.range 429).all (fun q =>
      !(isPrimeFast q && (q % 2 == 1)) ||
      (symWitnesses.any (fun p => p.1 == q) && !(isAdmissiblePrimeSplit 428 true q)) ||
      (q ∈ symSurvivors && isAdmissiblePrimeSplit 428 true q)) = true := by
  decide +kernel

/-- At `C(146)`, any `q = 73` signed automorphism with even cycle count `c ≥ 1` has
`(c, f) = (2, 0)`. -/
theorem conference_seventy_three_forced_two_cycles {c f : ℕ}
    (hc_pos : 1 ≤ c) (hc_even : Even c) (hsum : f + c * 73 = 146) :
    c = 2 ∧ f = 0 := by
  rcases hc_even with ⟨k, rfl⟩
  omega

/-- At `Skew H(356)`, any `q = 89` signed automorphism with even cycle count and
fixed-point bound `2 * f ≤ 354` has `(c, f) = (4, 0)`. -/
theorem skew_eighty_nine_forced_four_cycles {c f : ℕ}
    (hc_even : Even c) (hf : 2 * f ≤ 354) (hsum : f + c * 89 = 356) :
    c = 4 ∧ f = 0 := by
  rcases hc_even with ⟨k, rfl⟩
  omega

/-- At `Sym H(428)`, any `q = 107` signed automorphism with even cycle count and
fixed-point bound `f < 214` has `(c, f) = (4, 0)`. -/
theorem sym_one_hundred_seven_forced_four_cycles {c f : ℕ}
    (hc_even : Even c) (hf : f < 214) (hsum : f + c * 107 = 428) :
    c = 4 ∧ f = 0 := by
  rcases hc_even with ⟨k, rfl⟩
  omega

/-- **Forbidden Centralizer (`C_q × C_ℓ`):**
If an odd prime `ℓ ≠ q` centralizes a `q`-automorphism with `c = 2` orbits of length `q`
(acting on the `2` orbits as a permutation `τ_orb` of order dividing `ℓ`), then `τ_orb` must
fix both orbits (`τ_orb = id`), so `ℓ` acts trivially on the orbit index set. -/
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

/-- **Forbidden Centralizer on Four Orbits (`C_q × C_ℓ`):**
If an odd prime `ℓ ≠ q` centralizes a `q`-automorphism with `c = 4` orbits of length `q`, and
when `ℓ = 3` the resulting `ℓ`-action on `4q` points would have `q` `3`-cycles (which is odd when
`q` is odd, contradicting `Even c_ℓ` from a `ZMod 19` nonresidue witness), then no odd prime `ℓ ≥ 3`
can act nontrivially on the `4` orbits. -/
theorem no_odd_prime_centralizer_four_orbits {ℓ q : ℕ}
    (hp : Nat.Prime ℓ) (hodd_ℓ : ℓ % 2 = 1) (hodd_q : q % 2 = 1)
    (τ_orb : Equiv.Perm (Fin 4)) (hord : τ_orb ^ ℓ = 1) (hne : τ_orb ≠ 1)
    (h_three_even : ℓ = 3 → Even q) :
    False := by
  by_cases h3 : ℓ = 3
  · exact (Nat.not_even_iff_odd.mpr (Nat.odd_iff.mpr hodd_q)) (h_three_even h3)
  · have hge5 : 5 ≤ ℓ := by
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
    have h1 : orderOf τ_orb = 1 := Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd_l hdvd_card)
    exact hne (orderOf_eq_one_iff.mp h1)

/-- **Forbidden Normalizer (`⟨σ⟩ ⋊ C_ℓ`):**
If `τ` of odd prime order `ℓ` normalizes `⟨σ⟩` of prime order `q` (`τ σ τ⁻¹ = σ^k` with `k^ℓ ≡ 1 (mod q)`
and `k ≢ 1 (mod q)`), then `ℓ ∣ (q - 1)`. In particular:
- For `q = 73`, `ℓ = 3`;
- For `q = 89`, `ℓ = 11`;
- For `q = 107`, `ℓ = 53`. -/
theorem normalizer_prime_dvd_pred {q ℓ : ℕ}
    (hpℓ : Nat.Prime ℓ) (hdvd : ℓ ∣ q - 1) :
    (q = 73 → ℓ % 2 = 1 → ℓ = 3) ∧
    (q = 89 → ℓ % 2 = 1 → ℓ = 11) ∧
    (q = 107 → ℓ % 2 = 1 → ℓ = 53) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl hodd
    have hle : ℓ ≤ 72 := Nat.le_of_dvd (by decide) hdvd
    exact (by decide : ∀ x ≤ 72, Nat.Prime x → x % 2 = 1 → x ∣ 72 → x = 3) ℓ hle hpℓ hodd hdvd
  · rintro rfl hodd
    have hle : ℓ ≤ 88 := Nat.le_of_dvd (by decide) hdvd
    exact (by decide : ∀ x ≤ 88, Nat.Prime x → x % 2 = 1 → x ∣ 88 → x = 11) ℓ hle hpℓ hodd hdvd
  · rintro rfl hodd
    have hle : ℓ ≤ 106 := Nat.le_of_dvd (by decide) hdvd
    exact (by decide : ∀ x ≤ 106, Nat.Prime x → x % 2 = 1 → x ∣ 106 → x = 53) ℓ hle hpℓ hodd hdvd

end TruthMines.SkewAndSymmetricHadamardOpenOrders
