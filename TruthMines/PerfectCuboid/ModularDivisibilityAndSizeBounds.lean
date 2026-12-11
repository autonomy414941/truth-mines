import TruthMines.PerfectCuboid.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.Nat.Prime.Basic

/-!
# Prime-Power Divisibility Obstructions and Size Bounds for Primitive Perfect Cuboids

Proves the complete classical suite of local modular divisibility constraints for any primitive
perfect cuboid `(a, b, c)` with space diagonal `g`:
- **2-adic (`64 ∣ a * b * c`)**: one edge is odd, one edge is divisible by `4`, and one edge is
  divisible by `16`;
- **3-adic (`27 ∣ a * b * c`)**: two edges are divisible by `3` and at least one is divisible by `9`;
- **Odd primes `5, 7, 11, 19`**: `5 ∣ a * b * c`, `7 ∣ a * b * c`, `11 ∣ a * b * c`, and
  `19 ∣ a * b * c`;
- **Roberts' space-diagonal theorem**: every prime `p ∣ g` satisfies `p % 4 = 1`;
- **Combined product lower bound**: `12640320 ∣ a * b * c`, hence `12640320 ≤ a * b * c`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.PerfectCuboid

/-- Decidable check whether `x % m` is a square modulo `m`. -/
def isSqMod (m x : ℕ) : Bool :=
  (List.range m).any (fun y => (y * y) % m == x % m)

theorem isSqMod_of_isNatSquare {m n : ℕ} (hm : 0 < m) (h : IsNatSquare n) :
    isSqMod m n = true := by
  rcases h with ⟨d, rfl⟩
  unfold isSqMod
  refine List.any_eq_true.mpr ⟨d % m, List.mem_range.mpr (Nat.mod_lt d hm), ?_⟩
  simp [Nat.mul_mod]

theorem isSqMod_mod {m x : ℕ} : isSqMod m (x % m) = isSqMod m x := by
  simp [isSqMod]

private theorem sq_mod_eq (m a : ℕ) : (a ^ 2) % m = ((a % m) ^ 2) % m := by
  rw [sq, sq, Nat.mul_mod]

private theorem add_sq_mod (m a b : ℕ) :
    (a ^ 2 + b ^ 2) % m = ((a % m) ^ 2 + (b % m) ^ 2) % m := by
  rw [Nat.add_mod, sq_mod_eq m a, sq_mod_eq m b, ← Nat.add_mod]

private theorem isSqMod_add_of_isNatSquare {m a b : ℕ} (hm : 0 < m)
    (h : IsNatSquare (a ^ 2 + b ^ 2)) :
    isSqMod m ((a % m) ^ 2 + (b % m) ^ 2) = true := by
  have h1 := isSqMod_of_isNatSquare hm h
  rw [← isSqMod_mod, add_sq_mod m a b, isSqMod_mod] at h1
  exact h1

/-- Nonzero quadratic residues modulo `m`. -/
def nzSqList (m : ℕ) : List ℕ :=
  (List.range m).filter (fun r => decide (r ≠ 0) && isSqMod m r)

private theorem sq_mod_mem_nzSqList {m x : ℕ} (hm : 0 < m)
    (hnz : (x ^ 2) % m ≠ 0) :
    (x ^ 2) % m ∈ nzSqList m := by
  unfold nzSqList
  rw [List.mem_filter]
  refine ⟨List.mem_range.mpr (Nat.mod_lt _ hm), ?_⟩
  rw [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨hnz, ?_⟩
  rw [isSqMod_mod]
  exact isSqMod_of_isNatSquare hm ⟨x, by ring⟩

/-- Master finite-residue elimination for prime moduli `m`: if no triple of nonzero quadratic
residues `(u, v, w)` satisfies all four cuboid square conditions modulo `m`, then `m` must divide
at least one edge of every perfect cuboid. -/
theorem prime_dvd_edge_of_nzSqList_check {m : ℕ} (hm_prime : Nat.Prime m)
    (hcheck : (nzSqList m).all (fun u =>
      (nzSqList m).all (fun v =>
        (nzSqList m).all (fun w =>
          !(isSqMod m (u + v) && isSqMod m (u + w) &&
            isSqMod m (v + w) && isSqMod m (u + v + w))))) = true)
    {a b c : ℕ} (h : IsPerfectCuboid a b c) :
    m ∣ a ∨ m ∣ b ∨ m ∣ c := by
  by_contra hnd
  push Not at hnd
  rcases hnd with ⟨hna, hnb, hnc⟩
  have hm_pos : 0 < m := hm_prime.pos
  have ha_nz : (a ^ 2) % m ≠ 0 := by
    intro h0
    exact hna (hm_prime.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h0))
  have hb_nz : (b ^ 2) % m ≠ 0 := by
    intro h0
    exact hnb (hm_prime.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h0))
  have hc_nz : (c ^ 2) % m ≠ 0 := by
    intro h0
    exact hnc (hm_prime.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h0))
  have hu := sq_mod_mem_nzSqList hm_pos ha_nz
  have hv := sq_mod_mem_nzSqList hm_pos hb_nz
  have hw := sq_mod_mem_nzSqList hm_pos hc_nz
  have hfalse :
      !(isSqMod m ((a ^ 2) % m + (b ^ 2) % m) &&
        isSqMod m ((a ^ 2) % m + (c ^ 2) % m) &&
        isSqMod m ((b ^ 2) % m + (c ^ 2) % m) &&
        isSqMod m ((a ^ 2) % m + (b ^ 2) % m + (c ^ 2) % m)) = true := by
    have h1 := List.all_eq_true.mp hcheck _ hu
    have h2 := List.all_eq_true.mp h1 _ hv
    exact List.all_eq_true.mp h2 _ hw
  have hab : isSqMod m ((a ^ 2) % m + (b ^ 2) % m) = true := by
    have h0 := isSqMod_of_isNatSquare hm_pos h.1.2.2.2.1
    rw [← isSqMod_mod, Nat.add_mod, isSqMod_mod] at h0
    exact h0
  have hac : isSqMod m ((a ^ 2) % m + (c ^ 2) % m) = true := by
    have h0 := isSqMod_of_isNatSquare hm_pos h.1.2.2.2.2.1
    rw [← isSqMod_mod, Nat.add_mod, isSqMod_mod] at h0
    exact h0
  have hbc : isSqMod m ((b ^ 2) % m + (c ^ 2) % m) = true := by
    have h0 := isSqMod_of_isNatSquare hm_pos h.1.2.2.2.2.2
    rw [← isSqMod_mod, Nat.add_mod, isSqMod_mod] at h0
    exact h0
  have habc : isSqMod m ((a ^ 2) % m + (b ^ 2) % m + (c ^ 2) % m) = true := by
    have h0 := isSqMod_of_isNatSquare hm_pos h.2
    have hmod : (a ^ 2 + b ^ 2 + c ^ 2) % m = ((a ^ 2) % m + (b ^ 2) % m + (c ^ 2) % m) % m :=
      ((Nat.mod_modEq _ _).symm.add (Nat.mod_modEq _ _).symm).add (Nat.mod_modEq _ _).symm
    rw [← isSqMod_mod, hmod, isSqMod_mod] at h0
    exact h0
  simp [hab, hac, hbc, habc] at hfalse

theorem five_dvd_edge_of_isPerfectCuboid {a b c : ℕ} (h : IsPerfectCuboid a b c) :
    5 ∣ a ∨ 5 ∣ b ∨ 5 ∣ c :=
  prime_dvd_edge_of_nzSqList_check (by decide) (by decide) h

theorem seven_dvd_edge_of_isPerfectCuboid {a b c : ℕ} (h : IsPerfectCuboid a b c) :
    7 ∣ a ∨ 7 ∣ b ∨ 7 ∣ c :=
  prime_dvd_edge_of_nzSqList_check (by decide) (by decide) h

theorem eleven_dvd_edge_of_isPerfectCuboid {a b c : ℕ} (h : IsPerfectCuboid a b c) :
    11 ∣ a ∨ 11 ∣ b ∨ 11 ∣ c :=
  prime_dvd_edge_of_nzSqList_check (by decide) (by decide) h

theorem nineteen_dvd_edge_of_isPerfectCuboid {a b c : ℕ} (h : IsPerfectCuboid a b c) :
    19 ∣ a ∨ 19 ∣ b ∨ 19 ∣ c :=
  prime_dvd_edge_of_nzSqList_check (by decide) (by decide) h

/-- Every prime in `{5, 7, 11, 19}` divides `a * b * c` for any perfect cuboid `(a, b, c)`. -/
theorem odd_prime_divisibilities_of_isPerfectCuboid {a b c : ℕ} (h : IsPerfectCuboid a b c) :
    5 ∣ a * b * c ∧ 7 ∣ a * b * c ∧ 11 ∣ a * b * c ∧ 19 ∣ a * b * c := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases five_dvd_edge_of_isPerfectCuboid h with ha | hb | hc
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ha b) c
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hb a) c
    · exact dvd_mul_of_dvd_right hc (a * b)
  · rcases seven_dvd_edge_of_isPerfectCuboid h with ha | hb | hc
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ha b) c
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hb a) c
    · exact dvd_mul_of_dvd_right hc (a * b)
  · rcases eleven_dvd_edge_of_isPerfectCuboid h with ha | hb | hc
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ha b) c
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hb a) c
    · exact dvd_mul_of_dvd_right hc (a * b)
  · rcases nineteen_dvd_edge_of_isPerfectCuboid h with ha | hb | hc
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ha b) c
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hb a) c
    · exact dvd_mul_of_dvd_right hc (a * b)

private theorem not_sum_two_sq_mod_four {x y : ℕ} (hx : x % 2 = 1) (hy : y % 2 = 1) :
    ¬ IsNatSquare (x ^ 2 + y ^ 2) := by
  intro hsq
  have hmod := isSqMod_add_of_isNatSquare (m := 4) (by norm_num) hsq
  have hcheck : ∀ u v : Fin 4, u.1 % 2 = 1 → v.1 % 2 = 1 →
      isSqMod 4 (u.1 ^ 2 + v.1 ^ 2) = true → False := by
    decide
  exact hcheck ⟨x % 4, Nat.mod_lt _ (by norm_num)⟩ ⟨y % 4, Nat.mod_lt _ (by norm_num)⟩
    (by simp; omega) (by simp; omega) hmod

/-- In any primitive Euler brick (hence any primitive perfect cuboid), exactly one edge is odd and
two are even. -/
theorem parity_of_primitive_eulerBrick {a b c : ℕ}
    (hb : IsEulerBrick a b c) (hp : IsPrimitiveTriple a b c) :
    (a % 2 = 1 ∧ b % 2 = 0 ∧ c % 2 = 0) ∨
    (b % 2 = 1 ∧ a % 2 = 0 ∧ c % 2 = 0) ∨
    (c % 2 = 1 ∧ a % 2 = 0 ∧ b % 2 = 0) := by
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
  rcases Nat.mod_two_eq_zero_or_one b with hb2 | hb2 <;>
  rcases Nat.mod_two_eq_zero_or_one c with hc | hc
  · exfalso
    have h2a : 2 ∣ a := Nat.dvd_of_mod_eq_zero ha
    have h2b : 2 ∣ b := Nat.dvd_of_mod_eq_zero hb2
    have h2c : 2 ∣ c := Nat.dvd_of_mod_eq_zero hc
    have h2g : 2 ∣ Nat.gcd a (Nat.gcd b c) := Nat.dvd_gcd h2a (Nat.dvd_gcd h2b h2c)
    rw [hp] at h2g
    omega
  · right; right; exact ⟨hc, ha, hb2⟩
  · right; left; exact ⟨hb2, ha, hc⟩
  · exfalso; exact not_sum_two_sq_mod_four hb2 hc hb.2.2.2.2.2
  · left; exact ⟨ha, hb2, hc⟩
  · exfalso; exact not_sum_two_sq_mod_four ha hc hb.2.2.2.2.1
  · exfalso; exact not_sum_two_sq_mod_four ha hb2 hb.2.2.2.1
  · exfalso; exact not_sum_two_sq_mod_four ha hb2 hb.2.2.2.1

private theorem four_dvd_of_odd_partner {x y : ℕ} (hx : x % 2 = 1) (hy : y % 2 = 0)
    (hsq : IsNatSquare (x ^ 2 + y ^ 2)) : 4 ∣ y := by
  have hmod := isSqMod_add_of_isNatSquare (m := 8) (by norm_num) hsq
  have hcheck : ∀ u v : Fin 8, u.1 % 2 = 1 → v.1 % 2 = 0 →
      isSqMod 8 (u.1 ^ 2 + v.1 ^ 2) = true → v.1 % 4 = 0 := by
    decide
  have hy4 := hcheck ⟨x % 8, Nat.mod_lt _ (by norm_num)⟩ ⟨y % 8, Nat.mod_lt _ (by norm_num)⟩
    (by simp; omega) (by simp; omega) hmod
  simp at hy4
  omega

private theorem sixteen_dvd_one_of_four_dvd_pair {b c : ℕ}
    (hb : 4 ∣ b) (hc : 4 ∣ c) (hsq : IsNatSquare (b ^ 2 + c ^ 2)) :
    16 ∣ b ∨ 16 ∣ c := by
  rcases hb with ⟨b', rfl⟩
  rcases hc with ⟨c', rfl⟩
  have hmul : (4 * b') ^ 2 + (4 * c') ^ 2 = 4 ^ 2 * (b' ^ 2 + c' ^ 2) := by ring
  have hdvd : 4 ^ 2 ∣ (4 * b') ^ 2 + (4 * c') ^ 2 := ⟨b' ^ 2 + c' ^ 2, hmul⟩
  have hsq' : IsNatSquare (b' ^ 2 + c' ^ 2) := by
    have h := isNatSquare_of_dvd_sq (by norm_num) hdvd hsq
    rwa [hmul, Nat.mul_div_right _ (by norm_num)] at h
  have hmod := isSqMod_add_of_isNatSquare (m := 8) (by norm_num) hsq'
  have hcheck : ∀ u v : Fin 8, isSqMod 8 (u.1 ^ 2 + v.1 ^ 2) = true →
      (u.1 % 4 = 0 ∨ v.1 % 4 = 0 ∨ (u.1 % 2 = 0 ∧ v.1 % 2 = 0)) := by
    decide
  rcases hcheck ⟨b' % 8, Nat.mod_lt _ (by norm_num)⟩ ⟨c' % 8, Nat.mod_lt _ (by norm_num)⟩ hmod with
    hb4 | hc4 | ⟨hb2, hc2⟩
  · left; simp at hb4; exact Nat.mul_dvd_mul_left 4 (Nat.dvd_of_mod_eq_zero (by omega))
  · right; simp at hc4; exact Nat.mul_dvd_mul_left 4 (Nat.dvd_of_mod_eq_zero (by omega))
  · simp at hb2 hc2
    rcases Nat.dvd_of_mod_eq_zero hb2 with ⟨b'', rfl⟩
    rcases Nat.dvd_of_mod_eq_zero hc2 with ⟨c'', rfl⟩
    have hmul2 : (2 * b'') ^ 2 + (2 * c'') ^ 2 = 2 ^ 2 * (b'' ^ 2 + c'' ^ 2) := by ring
    have hdvd2 : 2 ^ 2 ∣ (2 * b'') ^ 2 + (2 * c'') ^ 2 := ⟨b'' ^ 2 + c'' ^ 2, hmul2⟩
    have hsq'' : IsNatSquare (b'' ^ 2 + c'' ^ 2) := by
      have h := isNatSquare_of_dvd_sq (by norm_num) hdvd2 hsq'
      rwa [hmul2, Nat.mul_div_right _ (by norm_num)] at h
    have heven : b'' % 2 = 0 ∨ c'' % 2 = 0 := by
      by_contra hodd
      push Not at hodd
      exact not_sum_two_sq_mod_four (by omega) (by omega) hsq''
    rcases heven with hb'' | hc''
    · left; exact Nat.mul_dvd_mul_left 4 (Nat.mul_dvd_mul_left 2 (Nat.dvd_of_mod_eq_zero hb''))
    · right; exact Nat.mul_dvd_mul_left 4 (Nat.mul_dvd_mul_left 2 (Nat.dvd_of_mod_eq_zero hc''))

/-- **2-adic Obstruction (`64 ∣ a * b * c`)**: In any primitive Euler brick (hence any primitive
perfect cuboid), one edge is odd, another is divisible by `4`, and the third is divisible by `16`. -/
theorem two_adic_of_primitive_eulerBrick {a b c : ℕ}
    (hb : IsEulerBrick a b c) (hp : IsPrimitiveTriple a b c) :
    64 ∣ a * b * c := by
  rcases parity_of_primitive_eulerBrick hb hp with ⟨ha, hb2, hc2⟩ | ⟨hb1, ha, hc2⟩ | ⟨hc1, ha, hb2⟩
  · have h4b : 4 ∣ b := four_dvd_of_odd_partner ha hb2 hb.2.2.2.1
    have h4c : 4 ∣ c := four_dvd_of_odd_partner ha hc2 hb.2.2.2.2.1
    rcases sixteen_dvd_one_of_four_dvd_pair h4b h4c hb.2.2.2.2.2 with h16b | h16c
    · have h64 : 16 * 4 ∣ b * c := Nat.mul_dvd_mul h16b h4c
      have h1 : 64 ∣ b * c := by simpa using h64
      rw [mul_assoc]
      exact dvd_mul_of_dvd_right h1 a
    · have h64 : 4 * 16 ∣ b * c := Nat.mul_dvd_mul h4b h16c
      have h1 : 64 ∣ b * c := by simpa using h64
      rw [mul_assoc]
      exact dvd_mul_of_dvd_right h1 a
  · have h4a : 4 ∣ a := four_dvd_of_odd_partner hb1 ha (by simpa [add_comm] using hb.2.2.2.1)
    have h4c : 4 ∣ c := four_dvd_of_odd_partner hb1 hc2 hb.2.2.2.2.2
    rcases sixteen_dvd_one_of_four_dvd_pair h4a h4c hb.2.2.2.2.1 with h16a | h16c
    · have h64 : 16 * 4 ∣ a * c := Nat.mul_dvd_mul h16a h4c
      have h1 : 64 ∣ a * c := by simpa using h64
      have hmul : a * b * c = (a * c) * b := by ring
      rw [hmul]
      exact dvd_mul_of_dvd_left h1 b
    · have h64 : 4 * 16 ∣ a * c := Nat.mul_dvd_mul h4a h16c
      have h1 : 64 ∣ a * c := by simpa using h64
      have hmul : a * b * c = (a * c) * b := by ring
      rw [hmul]
      exact dvd_mul_of_dvd_left h1 b
  · have h4a : 4 ∣ a := four_dvd_of_odd_partner hc1 ha (by simpa [add_comm] using hb.2.2.2.2.1)
    have h4b : 4 ∣ b := four_dvd_of_odd_partner hc1 hb2 (by simpa [add_comm] using hb.2.2.2.2.2)
    rcases sixteen_dvd_one_of_four_dvd_pair h4a h4b hb.2.2.2.1 with h16a | h16b
    · have h64 : 16 * 4 ∣ a * b := Nat.mul_dvd_mul h16a h4b
      have h1 : 64 ∣ a * b := by simpa using h64
      exact dvd_mul_of_dvd_left h1 c
    · have h64 : 4 * 16 ∣ a * b := Nat.mul_dvd_mul h4a h16b
      have h1 : 64 ∣ a * b := by simpa using h64
      exact dvd_mul_of_dvd_left h1 c

private theorem three_dvd_one_of_pair {x y : ℕ} (hsq : IsNatSquare (x ^ 2 + y ^ 2)) :
    3 ∣ x ∨ 3 ∣ y := by
  have hmod := isSqMod_add_of_isNatSquare (m := 3) (by norm_num) hsq
  have hcheck : ∀ u v : Fin 3, isSqMod 3 (u.1 ^ 2 + v.1 ^ 2) = true → u.1 = 0 ∨ v.1 = 0 := by
    decide
  rcases hcheck ⟨x % 3, Nat.mod_lt _ (by norm_num)⟩ ⟨y % 3, Nat.mod_lt _ (by norm_num)⟩ hmod with
    hx0 | hy0
  · left; exact Nat.dvd_of_mod_eq_zero hx0
  · right; exact Nat.dvd_of_mod_eq_zero hy0

private theorem nine_dvd_one_of_three_dvd_pair {x y : ℕ}
    (hx : 3 ∣ x) (hy : 3 ∣ y) (hsq : IsNatSquare (x ^ 2 + y ^ 2)) :
    9 ∣ x ∨ 9 ∣ y := by
  rcases hx with ⟨x', rfl⟩
  rcases hy with ⟨y', rfl⟩
  have hmul : (3 * x') ^ 2 + (3 * y') ^ 2 = 3 ^ 2 * (x' ^ 2 + y' ^ 2) := by ring
  have hdvd : 3 ^ 2 ∣ (3 * x') ^ 2 + (3 * y') ^ 2 := ⟨x' ^ 2 + y' ^ 2, hmul⟩
  have hsq' : IsNatSquare (x' ^ 2 + y' ^ 2) := by
    have h := isNatSquare_of_dvd_sq (by norm_num) hdvd hsq
    rwa [hmul, Nat.mul_div_right _ (by norm_num)] at h
  rcases three_dvd_one_of_pair hsq' with hx' | hy'
  · left; exact Nat.mul_dvd_mul_left 3 hx'
  · right; exact Nat.mul_dvd_mul_left 3 hy'

/-- **3-adic Obstruction (`27 ∣ a * b * c`)**: In any Euler brick (hence any perfect cuboid), at least
two edges are divisible by `3` and at least one of those is divisible by `9`. -/
theorem three_adic_of_eulerBrick {a b c : ℕ} (hb : IsEulerBrick a b c) :
    27 ∣ a * b * c := by
  rcases three_dvd_one_of_pair hb.2.2.2.1 with h3a | h3b
  · rcases three_dvd_one_of_pair hb.2.2.2.2.2 with h3b | h3c
    · rcases nine_dvd_one_of_three_dvd_pair h3a h3b hb.2.2.2.1 with h9a | h9b
      · exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul h9a h3b) c
      · exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul h3a h9b) c
    · rcases nine_dvd_one_of_three_dvd_pair h3a h3c hb.2.2.2.2.1 with h9a | h9c
      · have hmul : a * b * c = (a * c) * b := by ring
        rw [hmul]; exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul h9a h3c) b
      · have hmul : a * b * c = (a * c) * b := by ring
        rw [hmul]; exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul h3a h9c) b
  · rcases three_dvd_one_of_pair hb.2.2.2.2.1 with h3a | h3c
    · rcases nine_dvd_one_of_three_dvd_pair h3a h3b hb.2.2.2.1 with h9a | h9b
      · exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul h9a h3b) c
      · exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul h3a h9b) c
    · rcases nine_dvd_one_of_three_dvd_pair h3b h3c hb.2.2.2.2.2 with h9b | h9c
      · rw [mul_assoc]; exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul h9b h3c) a
      · rw [mul_assoc]; exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul h3b h9c) a

/-- **Roberts' Space-Diagonal Prime Theorem**: Every prime `p` dividing the space diagonal `g`
of a primitive perfect cuboid satisfies `p % 4 = 1`. -/
theorem prime_dvd_spaceDiagonal_mod_four {a b c g p : ℕ}
    (hpc : IsPrimitivePerfectCuboid a b c) (hg : a ^ 2 + b ^ 2 + c ^ 2 = g ^ 2)
    (hp_prime : Nat.Prime p) (hpg : p ∣ g) :
    p % 4 = 1 := by
  have : Fact p.Prime := ⟨hp_prime⟩
  have hg_odd : g % 2 = 1 := by
    have hsq_odd : (a ^ 2 + b ^ 2 + c ^ 2) % 2 = 1 := by
      rcases parity_of_primitive_eulerBrick hpc.1.1 hpc.2 with
        ⟨ha, hb, hc⟩ | ⟨hb, ha, hc⟩ | ⟨hc, ha, hb⟩ <;>
        simp [sq, Nat.add_mod, Nat.mul_mod, ha, hb, hc]
    rw [hg] at hsq_odd
    rcases Nat.mod_two_eq_zero_or_one g with hg0 | hg1
    · simp [sq, Nat.mul_mod, hg0] at hsq_odd
    · exact hg1
  have hp_ne_two : p ≠ 2 := by
    intro h2
    rw [h2] at hpg
    omega
  have hneg_one_sq : IsSquare (-1 : ZMod p) := by
    have hp_not_all : ¬ (p ∣ a) ∨ ¬ (p ∣ b) ∨ ¬ (p ∣ c) := by
      by_contra hall
      push Not at hall
      have hpgcd : p ∣ Nat.gcd a (Nat.gcd b c) :=
        Nat.dvd_gcd hall.1 (Nat.dvd_gcd hall.2.1 hall.2.2)
      rw [hpc.2] at hpgcd
      exact hp_prime.not_dvd_one hpgcd
    have aux : ∀ (d x : ℕ), d ^ 2 + x ^ 2 = g ^ 2 → ¬ (p ∣ x) → IsSquare (-1 : ZMod p) := by
      intro d x hdx hnx
      have hx_ne : (x : ZMod p) ≠ 0 := by
        intro h0
        exact hnx ((ZMod.natCast_eq_zero_iff x p).mp h0)
      have hg_zero : (g : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff g p).mpr hpg
      have hmod_eq : (d : ZMod p) ^ 2 + (x : ZMod p) ^ 2 = 0 := by
        have hcast : ((d ^ 2 + x ^ 2 : ℕ) : ZMod p) = ((g ^ 2 : ℕ) : ZMod p) := by
          rw [hdx]
        push_cast at hcast
        rw [hg_zero, zero_pow two_ne_zero] at hcast
        exact hcast
      refine ⟨(d : ZMod p) * (x : ZMod p)⁻¹, ?_⟩
      have hdiv : ((d : ZMod p) * (x : ZMod p)⁻¹) * ((d : ZMod p) * (x : ZMod p)⁻¹) =
          ((d : ZMod p) ^ 2) * ((x : ZMod p)⁻¹) ^ 2 := by ring
      rw [hdiv]
      have hd2 : (d : ZMod p) ^ 2 = -((x : ZMod p) ^ 2) := eq_neg_of_add_eq_zero_left hmod_eq
      rw [hd2, neg_mul, ← mul_pow, mul_inv_cancel₀ hx_ne, one_pow]
    rcases hp_not_all with hna | hnb | hnc
    · rcases hpc.1.1.2.2.2.2.2 with ⟨dbc, hdbc⟩
      exact aux dbc a (by linarith [show dbc ^ 2 = dbc * dbc from sq dbc]) hna
    · rcases hpc.1.1.2.2.2.2.1 with ⟨dac, hdac⟩
      exact aux dac b (by linarith [show dac ^ 2 = dac * dac from sq dac]) hnb
    · rcases hpc.1.1.2.2.2.1 with ⟨dab, hdab⟩
      exact aux dab c (by linarith [show dab ^ 2 = dab * dab from sq dab]) hnc
  have hmod4_ne : p % 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff).mp (by
    rcases hneg_one_sq with ⟨r, hr⟩
    exact ⟨r, hr⟩)
  have hp_odd := hp_prime.eq_two_or_odd.resolve_left hp_ne_two
  omega

/-- **Combined Coprime Divisibility & Product Lower Bound**:
For every primitive perfect cuboid `(a, b, c)`, `12640320 ∣ a * b * c` and `12640320 ≤ a * b * c`. -/
theorem edge_product_divisibility_and_bound {a b c : ℕ} (hpc : IsPrimitivePerfectCuboid a b c) :
    12640320 ∣ a * b * c ∧ 12640320 ≤ a * b * c := by
  have h64 : 64 ∣ a * b * c := two_adic_of_primitive_eulerBrick hpc.1.1 hpc.2
  have h27 : 27 ∣ a * b * c := three_adic_of_eulerBrick hpc.1.1
  rcases odd_prime_divisibilities_of_isPerfectCuboid hpc.1 with ⟨h5, h7, h11, h19⟩
  have h1 : 64 * 27 ∣ a * b * c := (by decide : Nat.Coprime 64 27).mul_dvd_of_dvd_of_dvd h64 h27
  have h2 : 64 * 27 * 5 ∣ a * b * c :=
    (by decide : Nat.Coprime (64 * 27) 5).mul_dvd_of_dvd_of_dvd h1 h5
  have h3 : 64 * 27 * 5 * 7 ∣ a * b * c :=
    (by decide : Nat.Coprime (64 * 27 * 5) 7).mul_dvd_of_dvd_of_dvd h2 h7
  have h4 : 64 * 27 * 5 * 7 * 11 ∣ a * b * c :=
    (by decide : Nat.Coprime (64 * 27 * 5 * 7) 11).mul_dvd_of_dvd_of_dvd h3 h11
  have h5' : 64 * 27 * 5 * 7 * 11 * 19 ∣ a * b * c :=
    (by decide : Nat.Coprime (64 * 27 * 5 * 7 * 11) 19).mul_dvd_of_dvd_of_dvd h4 h19
  have hdvd : 12640320 ∣ a * b * c := by simpa using h5'
  have hpos : 0 < a * b * c :=
    Nat.mul_pos (Nat.mul_pos hpc.1.1.1 hpc.1.1.2.1) hpc.1.1.2.2.1
  exact ⟨hdvd, Nat.le_of_dvd hpos hdvd⟩

end TruthMines.PerfectCuboid
