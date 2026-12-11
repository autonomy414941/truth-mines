import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.ModEq
import TruthMines.PillaiPerfectPowerGaps.Defs

set_option autoImplicit false

namespace TruthMines.PillaiPerfectPowerGaps

/-!
# Fixed-Base `(2^x, 3^y)` Nilpotent–Cyclotomic Sieves and Universal Local Obstruction Failure

This module pairs two complementary results on Pillai equations:

1. **Exact Nilpotent–Cyclotomic Resolution of Pillai's 1936 / Stroeker–Tijdeman `(2^x, 3^y)` Equations**:
   Without Baker's linear forms in logarithms, combining `2^{k_2}`-nilpotency (`x ≥ k_2 ⟹ 2^{k_2} ∣ 2^x`)
   with a single Fermat/cyclotomic auxiliary modulus `M ∈ {5, 17, 85, 257}` eliminates all exponents
   `x ≥ k_2` across the entire infinite quadrant `ℕ_{≥ 1}^2`, yielding complete `↔` classifications of:
   - `3^y + 1 = 2^x` (`(x, y) = (2, 1)`; zero Pillai solutions with `x, y ≥ 2`),
   - `2^x + 1 = 3^y` (`(1, 1)` and Catalan's `(3, 2)`),
   - `3^y + 5 = 2^x` (`(3, 1)` and `(5, 3)` — Pillai's first positive double-collision `c = 5`),
   - `3^y + 13 = 2^x` (`(4, 1)` and `(8, 5)` — Pillai's `256 - 243 = 13` double-collision `c = 13`),
   - `3^y + 7 = 2^x` (`(4, 2)`), `2^x + 11 = 3^y` (`(4, 3)`), and `3^y + 23 = 2^x` (`(5, 2)`).

2. **Universal Local-to-Global Congruence Obstruction Failure when Bases Vary**:
   In sharp contrast to fixed bases `(a, b) = (2, 3)`, when all four variables `(a, b, x, y)` vary,
   **no finite modulus `M ≥ 1` (nor any finite system of congruences) can ever obstruct arbitrarily
   large solutions**: for every gap `c ≥ 1`, every modulus `M ≥ 1`, and every threshold `B ≥ 2`,
   there exist `a ≥ B, b ≥ B, x ≥ B, y ≥ B` such that `b^y + c ≡ a^x [MOD M]`.
-/

/-! ## Part 1: Kernel-Fast Modular Exponentiation and Nilpotent–Cyclotomic `(2^x, 3^y)` Sieve -/

/-- Structurally recursive modular exponentiation `(b ^ e) % m` for fast pure-kernel `decide`
reduction with small bounded intermediate integers. -/
def powMod (b : ℕ) : ℕ → ℕ → ℕ
  | 0, m => 1 % m
  | e + 1, m => (powMod b e m * b) % m

theorem powMod_eq (b : ℕ) : ∀ e m : ℕ, powMod b e m = (b ^ e) % m
  | 0, m => by simp [powMod]
  | e + 1, m => by
      rw [powMod, powMod_eq b e m, Nat.pow_succ]
      exact Nat.mod_mul_mod (b ^ e) b m

/-- Two-digit base-`A` decomposition `(b ^ (A * q + r)) % m` keeping `powMod` recursion depth
at `max(A, B) ≤ 16` even for period `256 = 16 * 16`. -/
def powModSplit (b A q r m : ℕ) : ℕ :=
  (powMod (powMod b A m) q m * powMod b r m) % m

theorem powModSplit_eq (b A q r m : ℕ) :
    powModSplit b A q r m = (b ^ (A * q + r)) % m := by
  unfold powModSplit
  rw [powMod_eq, powMod_eq, powMod_eq, ← Nat.pow_mod, ← Nat.mul_mod, ← pow_mul, ← pow_add]

theorem pow_mod_period {b L N : ℕ} (hN : 2 ≤ N) (hper : (b ^ L) % N = 1) (n : ℕ) :
    (b ^ n) % N = (b ^ (n % L)) % N := by
  have hmod1 : 1 % N = 1 := Nat.mod_eq_of_lt hN
  have hmodeq : b ^ L ≡ 1 [MOD N] := by
    change (b ^ L) % N = 1 % N
    rw [hper, hmod1]
  have hn_split : n = L * (n / L) + n % L := (Nat.div_add_mod n L).symm
  calc
    (b ^ n) % N = ((b ^ L) ^ (n / L) * b ^ (n % L)) % N := by
      rw [← pow_mul, ← pow_add, ← hn_split]
    _ = (1 ^ (n / L) * b ^ (n % L)) % N := by
      exact (hmodeq.pow (n / L)).mul_right (b ^ (n % L))
    _ = (b ^ (n % L)) % N := by simp

/-- Generic upper-exponent bound for `3^y + c = 2^x` with factored period `Ly = A * B` (`A, B ≤ 16`):
if `3^(A*B) ≡ 1 (mod 2^k2)`, `2^Lx ≡ 1 (mod M)`, `3^(A*B) ≡ 1 (mod M)`, and every `y mod (A*B)`
satisfying `(3^ry + c) % 2^k2 = 0` misses all `2^rx % M`, then every solution has `x < k2`. -/
theorem bound_x_of_three_pow_add_eq_two_pow {c k2 Lx A B M : ℕ}
    (hk2 : 1 ≤ k2) (hLx : 1 ≤ Lx) (hA : 1 ≤ A) (hB : 1 ≤ B) (hM : 2 ≤ M)
    (h3_2 : powModSplit 3 A B 0 (2 ^ k2) = 1)
    (h2_M : powMod 2 Lx M = 1)
    (h3_M : powModSplit 3 A B 0 M = 1)
    (hsieve : ∀ q : Fin B, ∀ r : Fin A,
      (powModSplit 3 A q.1 r.1 (2 ^ k2) + c) % (2 ^ k2) = 0 →
      ∀ rx : Fin Lx, (powModSplit 3 A q.1 r.1 M + c) % M ≠ powMod 2 rx.1 M)
    {x y : ℕ} (heq : 3 ^ y + c = 2 ^ x) :
    x < k2 := by
  by_contra hge
  have hx_ge : k2 ≤ x := Nat.le_of_not_lt hge
  have h2k_ge : 2 ≤ 2 ^ k2 := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
         _ ≤ 2 ^ k2 := Nat.pow_le_pow_right (by decide) hk2
  have hdvd : 2 ^ k2 ∣ 2 ^ x := Nat.pow_dvd_pow 2 hx_ge
  have hAB : 1 ≤ A * B := Nat.mul_le_mul hA hB
  set rem := y % (A * B)
  have hrem_lt : rem < A * B := Nat.mod_lt y hAB
  have hq_lt : rem / A < B := Nat.div_lt_of_lt_mul hrem_lt
  have hr_lt : rem % A < A := Nat.mod_lt rem hA
  have hrem_eq : A * (rem / A) + rem % A = rem := Nat.div_add_mod rem A
  let q : Fin B := ⟨rem / A, hq_lt⟩
  let r : Fin A := ⟨rem % A, hr_lt⟩
  let rx : Fin Lx := ⟨x % Lx, Nat.mod_lt x hLx⟩
  have h3_2' : (3 ^ (A * B)) % (2 ^ k2) = 1 := by
    rw [powModSplit_eq, add_zero] at h3_2; exact h3_2
  have h2_M' : (2 ^ Lx) % M = 1 := by rw [powMod_eq] at h2_M; exact h2_M
  have h3_M' : (3 ^ (A * B)) % M = 1 := by
    rw [powModSplit_eq, add_zero] at h3_M; exact h3_M
  have hry_zero : (powModSplit 3 A q.1 r.1 (2 ^ k2) + c) % (2 ^ k2) = 0 := by
    have hp := pow_mod_period h2k_ge h3_2' y
    have hsp : powModSplit 3 A q.1 r.1 (2 ^ k2) = (3 ^ y) % (2 ^ k2) := by
      rw [powModSplit_eq]; dsimp [q, r]; rw [hrem_eq, ← hp]
    calc
      (powModSplit 3 A q.1 r.1 (2 ^ k2) + c) % (2 ^ k2)
          = ((3 ^ y) % (2 ^ k2) + c % (2 ^ k2)) % (2 ^ k2) := by rw [hsp, Nat.add_mod_mod]
      _ = (3 ^ y + c) % (2 ^ k2) := (Nat.add_mod _ _ _).symm
      _ = (2 ^ x) % (2 ^ k2) := by rw [heq]
      _ = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hM_eq : (powModSplit 3 A q.1 r.1 M + c) % M = powMod 2 rx.1 M := by
    have hp3 := pow_mod_period hM h3_M' y
    have hp2 := pow_mod_period hM h2_M' x
    have hsp : powModSplit 3 A q.1 r.1 M = (3 ^ y) % M := by
      rw [powModSplit_eq]; dsimp [q, r]; rw [hrem_eq, ← hp3]
    calc
      (powModSplit 3 A q.1 r.1 M + c) % M
          = ((3 ^ y) % M + c % M) % M := by rw [hsp, Nat.add_mod_mod]
      _ = (3 ^ y + c) % M := (Nat.add_mod (3 ^ y) c M).symm
      _ = (2 ^ x) % M := by rw [heq]
      _ = (2 ^ rx.1) % M := hp2
      _ = powMod 2 rx.1 M := (powMod_eq 2 rx.1 M).symm
  exact hsieve q r hry_zero rx hM_eq

/-- Generic upper-exponent bound for `2^x + c = 3^y` (`Ly ≤ 16`). -/
theorem bound_x_of_two_pow_add_eq_three_pow {c k2 Lx Ly M : ℕ}
    (hk2 : 1 ≤ k2) (hLx : 1 ≤ Lx) (hLy : 1 ≤ Ly) (hM : 2 ≤ M)
    (h3_2 : powMod 3 Ly (2 ^ k2) = 1)
    (h2_M : powMod 2 Lx M = 1)
    (h3_M : powMod 3 Ly M = 1)
    (hsieve : ∀ ry : Fin Ly,
      powMod 3 ry.1 (2 ^ k2) = c % (2 ^ k2) →
      ∀ rx : Fin Lx, (powMod 2 rx.1 M + c) % M ≠ powMod 3 ry.1 M)
    {x y : ℕ} (heq : 2 ^ x + c = 3 ^ y) :
    x < k2 := by
  by_contra hge
  have hx_ge : k2 ≤ x := Nat.le_of_not_lt hge
  have h2k_ge : 2 ≤ 2 ^ k2 := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
         _ ≤ 2 ^ k2 := Nat.pow_le_pow_right (by decide) hk2
  have hdvd : 2 ^ k2 ∣ 2 ^ x := Nat.pow_dvd_pow 2 hx_ge
  let ry : Fin Ly := ⟨y % Ly, Nat.mod_lt y hLy⟩
  let rx : Fin Lx := ⟨x % Lx, Nat.mod_lt x hLx⟩
  have h3_2' : (3 ^ Ly) % (2 ^ k2) = 1 := by rw [powMod_eq] at h3_2; exact h3_2
  have h2_M' : (2 ^ Lx) % M = 1 := by rw [powMod_eq] at h2_M; exact h2_M
  have h3_M' : (3 ^ Ly) % M = 1 := by rw [powMod_eq] at h3_M; exact h3_M
  have hry_mod : powMod 3 ry.1 (2 ^ k2) = c % (2 ^ k2) := by
    have hp := pow_mod_period h2k_ge h3_2' y
    have h0 : (2 ^ x) % (2 ^ k2) = 0 := Nat.mod_eq_zero_of_dvd hdvd
    calc
      powMod 3 ry.1 (2 ^ k2) = (3 ^ ry.1) % (2 ^ k2) := powMod_eq 3 ry.1 (2 ^ k2)
      _ = (3 ^ y) % (2 ^ k2) := hp.symm
      _ = (2 ^ x + c) % (2 ^ k2) := by rw [heq]
      _ = ((2 ^ x) % (2 ^ k2) + c % (2 ^ k2)) % (2 ^ k2) := Nat.add_mod _ _ _
      _ = c % (2 ^ k2) := by rw [h0, zero_add, Nat.mod_mod]
  have hM_eq : (powMod 2 rx.1 M + c) % M = powMod 3 ry.1 M := by
    have hp3 := pow_mod_period hM h3_M' y
    have hp2 := pow_mod_period hM h2_M' x
    calc
      (powMod 2 rx.1 M + c) % M
          = ((2 ^ x) % M + c % M) % M := by rw [powMod_eq, ← hp2, Nat.add_mod_mod]
      _ = (2 ^ x + c) % M := (Nat.add_mod (2 ^ x) c M).symm
      _ = (3 ^ y) % M := by rw [heq]
      _ = (3 ^ ry.1) % M := hp3
      _ = powMod 3 ry.1 M := (powMod_eq 3 ry.1 M).symm
  exact hsieve ry hry_mod rx hM_eq

theorem fin_check_three_add_eq_two {c Bx By : ℕ}
    (P : ℕ × ℕ → Prop) [DecidablePred P]
    (hfin : ∀ rx : Fin Bx, ∀ ry : Fin By,
      (1 ≤ rx.1 ∧ 1 ≤ ry.1 ∧ 3 ^ ry.1 + c = 2 ^ rx.1) ↔ P (rx.1, ry.1))
    {x y : ℕ} (hbx : 1 ≤ x → 1 ≤ y → 3 ^ y + c = 2 ^ x → x < Bx ∧ y < By)
    (hp_bounds : ∀ x y, P (x, y) → 1 ≤ x ∧ 1 ≤ y ∧ x < Bx ∧ y < By) :
    (1 ≤ x ∧ 1 ≤ y ∧ 3 ^ y + c = 2 ^ x) ↔ P (x, y) := by
  constructor
  · rintro ⟨hx, hy, heq⟩
    obtain ⟨hxl, hyl⟩ := hbx hx hy heq
    exact (hfin ⟨x, hxl⟩ ⟨y, hyl⟩).mp ⟨hx, hy, heq⟩
  · intro hp
    obtain ⟨_, _, hxl, hyl⟩ := hp_bounds x y hp
    exact (hfin ⟨x, hxl⟩ ⟨y, hyl⟩).mpr hp

theorem fin_check_two_add_eq_three {c Bx By : ℕ}
    (P : ℕ × ℕ → Prop) [DecidablePred P]
    (hfin : ∀ rx : Fin Bx, ∀ ry : Fin By,
      (1 ≤ rx.1 ∧ 1 ≤ ry.1 ∧ 2 ^ rx.1 + c = 3 ^ ry.1) ↔ P (rx.1, ry.1))
    {x y : ℕ} (hbx : 1 ≤ x → 1 ≤ y → 2 ^ x + c = 3 ^ y → x < Bx ∧ y < By)
    (hp_bounds : ∀ x y, P (x, y) → 1 ≤ x ∧ 1 ≤ y ∧ x < Bx ∧ y < By) :
    (1 ≤ x ∧ 1 ≤ y ∧ 2 ^ x + c = 3 ^ y) ↔ P (x, y) := by
  constructor
  · rintro ⟨hx, hy, heq⟩
    obtain ⟨hxl, hyl⟩ := hbx hx hy heq
    exact (hfin ⟨x, hxl⟩ ⟨y, hyl⟩).mp ⟨hx, hy, heq⟩
  · intro hp
    obtain ⟨_, _, hxl, hyl⟩ := hp_bounds x y hp
    exact (hfin ⟨x, hxl⟩ ⟨y, hyl⟩).mpr hp

theorem y_lt_of_three_pow_lt {y B : ℕ} (hlt : 3 ^ y < 3 ^ B) : y < B := by
  by_contra hge
  have hle : 3 ^ B ≤ 3 ^ y := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hge)
  omega

/-- **Complete Solution of `2^x - 3^y = 1` (`3^y + 1 = 2^x`)**:
`(x, y) = (2, 1)` is the unique positive integer solution; in particular, there are zero Pillai
solutions with `x, y ≥ 2`. -/
theorem two_pow_sub_three_pow_eq_one_iff (x y : ℕ) :
    (1 ≤ x ∧ 1 ≤ y ∧ 3 ^ y + 1 = 2 ^ x) ↔ (x, y) = (2, 1) := by
  refine fin_check_three_add_eq_two (Bx := 3) (By := 3) (fun p => p = (2, 1))
    (by decide) ?_ (by rintro _ _ ⟨rfl, rfl⟩; decide)
  intro _ _ heq
  have hx : x < 3 := by
    by_contra hge
    have hdvd : 8 ∣ 2 ^ x := by
      simpa using Nat.pow_dvd_pow 2 (Nat.le_of_not_lt hge)
    have hper : (3 ^ y) % 8 = (3 ^ (y % 2)) % 8 :=
      pow_mod_period (by decide) (by decide) y
    have h0 : (3 ^ y + 1) % 8 = 0 := by rw [heq]; exact Nat.mod_eq_zero_of_dvd hdvd
    rw [Nat.add_mod, hper, ← powMod_eq] at h0
    have hr : y % 2 < 2 := Nat.mod_lt y (by decide)
    have hcheck : ∀ r : Fin 2, (powMod 3 r.1 8 + 1 % 8) % 8 ≠ 0 := by decide
    exact hcheck ⟨y % 2, hr⟩ h0
  have h2x : 2 ^ x < 8 := by
    simpa using (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr hx
  have hy : y < 3 := y_lt_of_three_pow_lt (B := 3) (by omega)
  exact ⟨hx, hy⟩

/-- **Complete Solution of `3^y - 2^x = 1` (`2^x + 1 = 3^y`, Levi ben Gerson 1342 / Catalan)**:
The only positive integer solutions are `(1, 1)` and `(3, 2)`. -/
theorem three_pow_sub_two_pow_eq_one_iff (x y : ℕ) :
    (1 ≤ x ∧ 1 ≤ y ∧ 2 ^ x + 1 = 3 ^ y) ↔ (x, y) = (1, 1) ∨ (x, y) = (3, 2) := by
  refine fin_check_two_add_eq_three (Bx := 4) (By := 3)
    (fun p => p = (1, 1) ∨ p = (3, 2))
    (by decide) ?_ (by rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide)
  intro _ _ heq
  have hx : x < 4 := bound_x_of_two_pow_add_eq_three_pow
    (k2 := 4) (Lx := 4) (Ly := 4) (M := 5)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) heq
  have h2x : 2 ^ x < 16 := by
    simpa using (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr hx
  have hy : y < 3 := y_lt_of_three_pow_lt (B := 3) (by omega)
  exact ⟨hx, hy⟩

/-- **Complete Solution of `2^x - 3^y = 5` (`3^y + 5 = 2^x`, Pillai 1936 Double-Collision `c = 5`)**:
The only positive integer solutions are `(3, 1)` (`8 - 3 = 5`) and `(5, 3)` (`32 - 27 = 5`). -/
theorem two_pow_sub_three_pow_eq_five_iff (x y : ℕ) :
    (1 ≤ x ∧ 1 ≤ y ∧ 3 ^ y + 5 = 2 ^ x) ↔ (x, y) = (3, 1) ∨ (x, y) = (5, 3) := by
  refine fin_check_three_add_eq_two (Bx := 6) (By := 4)
    (fun p => p = (3, 1) ∨ p = (5, 3))
    (by decide) ?_ (by rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide)
  intro _ _ heq
  have hx : x < 6 := bound_x_of_three_pow_add_eq_two_pow
    (k2 := 6) (Lx := 8) (A := 16) (B := 1) (M := 17)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) heq
  have h2x : 2 ^ x < 64 := by
    simpa using (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr hx
  have hy : y < 4 := y_lt_of_three_pow_lt (B := 4) (by omega)
  exact ⟨hx, hy⟩

/-- **Complete Solution of `2^x - 3^y = 13` (`3^y + 13 = 2^x`, Pillai 1936 Double-Collision `c = 13`)**:
The only positive integer solutions are `(4, 1)` (`16 - 3 = 13`) and `(8, 5)` (`256 - 243 = 13`). -/
theorem two_pow_sub_three_pow_eq_thirteen_iff (x y : ℕ) :
    (1 ≤ x ∧ 1 ≤ y ∧ 3 ^ y + 13 = 2 ^ x) ↔ (x, y) = (4, 1) ∨ (x, y) = (8, 5) := by
  refine fin_check_three_add_eq_two (Bx := 9) (By := 6)
    (fun p => p = (4, 1) ∨ p = (8, 5))
    (by decide) ?_ (by rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide)
  intro _ _ heq
  have hx : x < 9 := bound_x_of_three_pow_add_eq_two_pow
    (k2 := 9) (Lx := 16) (A := 16) (B := 16) (M := 257)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) heq
  have h2x : 2 ^ x < 512 := by
    simpa using (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr hx
  have hy : y < 6 := y_lt_of_three_pow_lt (B := 6) (by omega)
  exact ⟨hx, hy⟩

/-- **Complete Solution of `2^x - 3^y = 7` (`3^y + 7 = 2^x`)**:
`(x, y) = (4, 2)` (`16 - 9 = 7`) is the unique positive integer solution. -/
theorem two_pow_sub_three_pow_eq_seven_iff (x y : ℕ) :
    (1 ≤ x ∧ 1 ≤ y ∧ 3 ^ y + 7 = 2 ^ x) ↔ (x, y) = (4, 2) := by
  refine fin_check_three_add_eq_two (Bx := 5) (By := 4)
    (fun p => p = (4, 2))
    (by decide) ?_ (by rintro _ _ ⟨rfl, rfl⟩; decide)
  intro _ _ heq
  have hx : x < 5 := bound_x_of_three_pow_add_eq_two_pow
    (k2 := 5) (Lx := 8) (A := 16) (B := 1) (M := 85)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) heq
  have h2x : 2 ^ x < 32 := by
    simpa using (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr hx
  have hy : y < 4 := y_lt_of_three_pow_lt (B := 4) (by omega)
  exact ⟨hx, hy⟩

/-- **Complete Solution of `3^y - 2^x = 11` (`2^x + 11 = 3^y`)**:
`(x, y) = (4, 3)` (`27 - 16 = 11`) is the unique positive integer solution. -/
theorem three_pow_sub_two_pow_eq_eleven_iff (x y : ℕ) :
    (1 ≤ x ∧ 1 ≤ y ∧ 2 ^ x + 11 = 3 ^ y) ↔ (x, y) = (4, 3) := by
  refine fin_check_two_add_eq_three (Bx := 5) (By := 4)
    (fun p => p = (4, 3))
    (by decide) ?_ (by rintro _ _ ⟨rfl, rfl⟩; decide)
  intro _ _ heq
  have hx : x < 5 := bound_x_of_two_pow_add_eq_three_pow
    (k2 := 5) (Lx := 8) (Ly := 16) (M := 17)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) heq
  have h2x : 2 ^ x < 32 := by
    simpa using (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr hx
  have hy : y < 4 := y_lt_of_three_pow_lt (B := 4) (by omega)
  exact ⟨hx, hy⟩

/-- **Complete Solution of `2^x - 3^y = 23` (`3^y + 23 = 2^x`)**:
`(x, y) = (5, 2)` (`32 - 9 = 23`) is the unique positive integer solution. -/
theorem two_pow_sub_three_pow_eq_twentythree_iff (x y : ℕ) :
    (1 ≤ x ∧ 1 ≤ y ∧ 3 ^ y + 23 = 2 ^ x) ↔ (x, y) = (5, 2) := by
  refine fin_check_three_add_eq_two (Bx := 6) (By := 4)
    (fun p => p = (5, 2))
    (by decide) ?_ (by rintro _ _ ⟨rfl, rfl⟩; decide)
  intro _ _ heq
  have hx : x < 6 := bound_x_of_three_pow_add_eq_two_pow
    (k2 := 6) (Lx := 8) (A := 16) (B := 1) (M := 17)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) heq
  have h2x : 2 ^ x < 64 := by
    simpa using (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr hx
  have hy : y < 4 := y_lt_of_three_pow_lt (B := 4) (by omega)
  exact ⟨hx, hy⟩

/-! ## Part 2: Universal Failure of Local-to-Global Congruence Obstructions for Pillai Equations -/

/-- Elementary pigeonhole period theorem: for any `n ≥ 1` and `a` coprime to `n`, there exists a
positive exponent `L ≥ 1` such that `a^L ≡ 1 [MOD n]`. -/
theorem exists_pos_pow_modEq_one_of_coprime {a n : ℕ} (hn : 1 ≤ n) (hcop : Nat.Coprime a n) :
    ∃ L : ℕ, 1 ≤ L ∧ a ^ L ≡ 1 [MOD n] := by
  let f : Fin (n + 1) → Fin n := fun k => ⟨(a ^ k.1) % n, Nat.mod_lt _ hn⟩
  have hcard : Fintype.card (Fin n) < Fintype.card (Fin (n + 1)) := by simp
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hmod : a ^ i.1 ≡ a ^ j.1 [MOD n] := congrArg Fin.val hfeq
  have hne_val : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hne_val with hlt | hgt
  · refine ⟨j.1 - i.1, by omega, ?_⟩
    have hj_eq : j.1 = i.1 + (j.1 - i.1) := by omega
    have hmul : a ^ i.1 * 1 ≡ a ^ i.1 * a ^ (j.1 - i.1) [MOD n] := by
      rw [mul_one, ← pow_add, ← hj_eq]
      exact hmod
    have hcop_pow : Nat.Coprime n (a ^ i.1) := hcop.symm.pow_right i.1
    exact (Nat.ModEq.cancel_left_of_coprime hcop_pow hmul).symm
  · refine ⟨i.1 - j.1, by omega, ?_⟩
    have hi_eq : i.1 = j.1 + (i.1 - j.1) := by omega
    have hmul : a ^ j.1 * a ^ (i.1 - j.1) ≡ a ^ j.1 * 1 [MOD n] := by
      rw [mul_one, ← pow_add, ← hi_eq]
      exact hmod
    have hcop_pow : Nat.Coprime n (a ^ j.1) := hcop.symm.pow_right j.1
    exact Nat.ModEq.cancel_left_of_coprime hcop_pow hmul

/-- Coprime radical decomposition of any modulus `M ≥ 1` relative to `c`: `M = M₁ * M₂` where
`Coprime M₁ M₂`, `Coprime M₂ c`, and every prime factor of `M₁` divides `c`. -/
theorem exists_coprime_radical_split (c : ℕ) :
    ∀ M : ℕ, 1 ≤ M → ∃ M₁ M₂ : ℕ,
      1 ≤ M₁ ∧ 1 ≤ M₂ ∧ M₁ * M₂ = M ∧
      Nat.Coprime M₁ M₂ ∧ Nat.Coprime M₂ c ∧
      (∀ p : ℕ, Nat.Prime p → p ∣ M₁ → p ∣ c) := by
  intro M
  induction M using Nat.strong_induction_on with
  | h M ih =>
      intro hM
      set g := Nat.gcd M c
      by_cases hg1 : g = 1
      · refine ⟨1, M, le_refl 1, hM, one_mul M, Nat.coprime_one_left M,
          Nat.coprime_iff_gcd_eq_one.mpr hg1, ?_⟩
        intro p hp hp1
        exact absurd (Nat.eq_one_of_dvd_one hp1) hp.ne_one
      · have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left c hM
        have hg_ne1 : g ≠ 1 := hg1
        set p := g.minFac
        have hp : Nat.Prime p := Nat.minFac_prime hg_ne1
        have hpg : p ∣ g := Nat.minFac_dvd g
        have hpM : p ∣ M := dvd_trans hpg (Nat.gcd_dvd_left M c)
        have hpc : p ∣ c := dvd_trans hpg (Nat.gcd_dvd_right M c)
        have hM'_lt : M / p < M := Nat.div_lt_self hM hp.one_lt
        have hM'_pos : 1 ≤ M / p := Nat.div_pos (Nat.le_of_dvd hM hpM) hp.pos
        obtain ⟨M₁', M₂', hM1_pos, hM2_pos, hprod', hcop12', hcop2c', hprimes'⟩ :=
          ih (M / p) hM'_lt hM'_pos
        have hp_cop_M2 : Nat.Coprime p M₂' := by
          refine hp.coprime_iff_not_dvd.mpr fun hpM2 => ?_
          have hp1 : p ∣ Nat.gcd M₂' c := Nat.dvd_gcd hpM2 hpc
          rw [hcop2c'.gcd_eq_one] at hp1
          exact hp.ne_one (Nat.eq_one_of_dvd_one hp1)
        refine ⟨p * M₁', M₂', Nat.mul_le_mul hp.pos hM1_pos, hM2_pos, ?_,
          hp_cop_M2.mul_left hcop12', hcop2c', ?_⟩
        · calc
            (p * M₁') * M₂' = p * (M₁' * M₂') := by ring
            _ = p * (M / p) := by rw [hprod']
            _ = M := Nat.mul_div_cancel' hpM
        · intro q hq hqdvd
          rcases hq.dvd_mul.mp hqdvd with hqp | hqM1
          · have hqe : q = p := ((hp.dvd_iff_eq hq.ne_one).mp hqp).symm
            exact hqe ▸ hpc
          · exact hprimes' q hq hqM1

/-- Helper: two natural numbers are coprime iff no prime divides both. -/
theorem coprime_of_no_common_prime {u v : ℕ}
    (h : ∀ p : ℕ, Nat.Prime p → p ∣ u → p ∣ v → False) : Nat.Coprime u v := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  have hp : Nat.Prime (Nat.gcd u v).minFac := Nat.minFac_prime hne
  have hpg : (Nat.gcd u v).minFac ∣ Nat.gcd u v := Nat.minFac_dvd _
  exact h _ hp (dvd_trans hpg (Nat.gcd_dvd_left u v)) (dvd_trans hpg (Nat.gcd_dvd_right u v))

/-- **Universal Local-to-Global Congruence Obstruction Failure for Pillai's Conjecture**:
For every fixed gap `c ≥ 1`, every modulus `M ≥ 1`, and every threshold `B ≥ 2`, there exist
integers `a ≥ B`, `b ≥ B`, `x ≥ B`, and `y ≥ B` (with `a ≠ b`) such that `b^y + c ≡ a^x [MOD M]`.
Hence no finite system of modular congruences can prove finiteness of `pillaiTupleSet c` for any
`c ≥ 1`. -/
theorem exists_arbitrarily_large_pillai_local_solutions
    (c M B : ℕ) (_hc : 1 ≤ c) (hM : 1 ≤ M) (_hB : 2 ≤ B) :
    ∃ a b x y : ℕ,
      B ≤ a ∧ B ≤ b ∧ B ≤ x ∧ B ≤ y ∧ a ≠ b ∧
      b ^ y + c ≡ a ^ x [MOD M] := by
  obtain ⟨M₁, M₂, hM1, hM2, hM_eq, hcop12, hcop2c, hprimes1⟩ :=
    exists_coprime_radical_split c M hM
  let crtA := Nat.chineseRemainder hcop12 (1 + c) 0
  let crtB := Nat.chineseRemainder hcop12 1 (M₂ * c - c)
  set a := crtA.1 + B * M + M
  set b := crtB.1 + B * M + (a + 1) * M
  have ha_ge : B ≤ a := by
    have : B * 1 ≤ B * M := Nat.mul_le_mul_left B hM
    omega
  have hb_gt_a : a < b := by
    have : (a + 1) * 1 ≤ (a + 1) * M := Nat.mul_le_mul_left (a + 1) hM
    omega
  have hb_ge : B ≤ b := le_trans ha_ge (Nat.le_of_lt hb_gt_a)
  have ha_ne_b : a ≠ b := Nat.ne_of_lt hb_gt_a
  have hM1_dvd_M : M₁ ∣ M := ⟨M₂, hM_eq.symm⟩
  have hM2_dvd_M : M₂ ∣ M := ⟨M₁, by rw [mul_comm, hM_eq]⟩
  have hshift_mod : ∀ u k d : ℕ, d ∣ M → u + k * M ≡ u [MOD d] := by
    intro u k d hd
    rcases hd with ⟨q, rfl⟩
    calc
      u + k * (d * q) = u + d * (k * q) := by ring
      _ ≡ u + 0 [MOD d] := by
        refine Nat.ModEq.add_left u ?_
        change (d * (k * q)) % d = 0 % d
        simp
      _ = u := by simp
  have ha_mod1 : a ≡ 1 + c [MOD M₁] := by
    have hs : crtA.1 + (B + 1) * M = a := by dsimp [a]; ring
    rw [← hs]
    exact (hshift_mod crtA.1 (B + 1) M₁ hM1_dvd_M).trans crtA.2.1
  have ha_mod2 : a ≡ 0 [MOD M₂] := by
    have hs : crtA.1 + (B + 1) * M = a := by dsimp [a]; ring
    rw [← hs]
    exact (hshift_mod crtA.1 (B + 1) M₂ hM2_dvd_M).trans crtA.2.2
  have hb_mod1 : b ≡ 1 [MOD M₁] := by
    have hs : crtB.1 + (B + a + 1) * M = b := by dsimp [b]; ring
    rw [← hs]
    exact (hshift_mod crtB.1 (B + a + 1) M₁ hM1_dvd_M).trans crtB.2.1
  have hb_mod2 : b ≡ M₂ * c - c [MOD M₂] := by
    have hs : crtB.1 + (B + a + 1) * M = b := by dsimp [b]; ring
    rw [← hs]
    exact (hshift_mod crtB.1 (B + a + 1) M₂ hM2_dvd_M).trans crtB.2.2
  have hcop_a_M1 : Nat.Coprime a M₁ := by
    refine coprime_of_no_common_prime fun p hp hpa hpM1 => ?_
    have hpc : p ∣ c := hprimes1 p hp hpM1
    have hmod_p : a ≡ 1 + c [MOD p] := ha_mod1.of_dvd hpM1
    have hp_1c : p ∣ 1 + c := (Nat.modEq_zero_iff_dvd.mp (hmod_p.symm.trans
      (Nat.modEq_zero_iff_dvd.mpr hpa)))
    have hp_1 : p ∣ 1 := (Nat.dvd_add_iff_left hpc).mpr hp_1c
    exact hp.ne_one (Nat.eq_one_of_dvd_one hp_1)
  have hcop_b_M1 : Nat.Coprime b M₁ := by
    refine coprime_of_no_common_prime fun p hp hpb hpM1 => ?_
    have hmod_p : b ≡ 1 [MOD p] := hb_mod1.of_dvd hpM1
    have hp_1 : p ∣ 1 := (Nat.modEq_zero_iff_dvd.mp (hmod_p.symm.trans
      (Nat.modEq_zero_iff_dvd.mpr hpb)))
    exact hp.ne_one (Nat.eq_one_of_dvd_one hp_1)
  have hbc_mod2 : b + c ≡ 0 [MOD M₂] := by
    have hadd : b + c ≡ (M₂ * c - c) + c [MOD M₂] := hb_mod2.add_right c
    have hsub_add : (M₂ * c - c) + c = M₂ * c :=
      Nat.sub_add_cancel (Nat.le_mul_of_pos_left c hM2)
    rw [hsub_add] at hadd
    refine hadd.trans ?_
    change (M₂ * c) % M₂ = 0 % M₂
    simp
  have hcop_b_M2 : Nat.Coprime b M₂ := by
    refine coprime_of_no_common_prime fun p hp hpb hpM2 => ?_
    have hM2_bc : M₂ ∣ b + c := Nat.modEq_zero_iff_dvd.mp hbc_mod2
    have hp_bc : p ∣ b + c := dvd_trans hpM2 hM2_bc
    have hpc : p ∣ c := (Nat.dvd_add_iff_right hpb).mpr hp_bc
    have hp_gcd : p ∣ Nat.gcd M₂ c := Nat.dvd_gcd hpM2 hpc
    rw [hcop2c.gcd_eq_one] at hp_gcd
    exact hp.ne_one (Nat.eq_one_of_dvd_one hp_gcd)
  obtain ⟨La, hLa, hpow_a⟩ := exists_pos_pow_modEq_one_of_coprime hM1 hcop_a_M1
  obtain ⟨Lb, hLb, hpow_b⟩ :=
    exists_pos_pow_modEq_one_of_coprime hM (hM_eq ▸ hcop_b_M1.mul_right hcop_b_M2)
  set x := B * La + 1
  set y := B * Lb + 1
  have hx_ge : B ≤ x := by
    have : B * 1 ≤ B * La := Nat.mul_le_mul_left B hLa
    omega
  have hy_ge : B ≤ y := by
    have : B * 1 ≤ B * Lb := Nat.mul_le_mul_left B hLb
    omega
  have hax_mod1 : a ^ x ≡ 1 + c [MOD M₁] := by
    calc
      a ^ x = (a ^ La) ^ B * a := by dsimp [x]; rw [pow_add, mul_comm B La, pow_mul, pow_one]
      _ ≡ 1 ^ B * a [MOD M₁] := (hpow_a.pow B).mul_right a
      _ = a := by simp
      _ ≡ 1 + c [MOD M₁] := ha_mod1
  have hby_mod1 : b ^ y ≡ 1 [MOD M₁] := by
    have hpow_b1 : b ^ Lb ≡ 1 [MOD M₁] := hpow_b.of_dvd hM1_dvd_M
    calc
      b ^ y = (b ^ Lb) ^ B * b := by dsimp [y]; rw [pow_add, mul_comm B Lb, pow_mul, pow_one]
      _ ≡ 1 ^ B * b [MOD M₁] := (hpow_b1.pow B).mul_right b
      _ = b := by simp
      _ ≡ 1 [MOD M₁] := hb_mod1
  have hcong1 : b ^ y + c ≡ a ^ x [MOD M₁] :=
    (hby_mod1.add_right c).trans hax_mod1.symm
  have hax_mod2 : a ^ x ≡ 0 [MOD M₂] := by
    have hM2_a : M₂ ∣ a := Nat.modEq_zero_iff_dvd.mp ha_mod2
    have hM2_ax : M₂ ∣ a ^ x := dvd_pow hM2_a (by dsimp [x]; omega)
    exact Nat.modEq_zero_iff_dvd.mpr hM2_ax
  have hby_mod2 : b ^ y ≡ b [MOD M₂] := by
    have hpow_b2 : b ^ Lb ≡ 1 [MOD M₂] := hpow_b.of_dvd hM2_dvd_M
    calc
      b ^ y = (b ^ Lb) ^ B * b := by dsimp [y]; rw [pow_add, mul_comm B Lb, pow_mul, pow_one]
      _ ≡ 1 ^ B * b [MOD M₂] := (hpow_b2.pow B).mul_right b
      _ = b := by simp
  have hcong2 : b ^ y + c ≡ a ^ x [MOD M₂] :=
    ((hby_mod2.add_right c).trans hbc_mod2).trans hax_mod2.symm
  have hcongM : b ^ y + c ≡ a ^ x [MOD M] := by
    rw [← hM_eq]
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcop12).mp ⟨hcong1, hcong2⟩
  exact ⟨a, b, x, y, ha_ge, hb_ge, hx_ge, hy_ge, ha_ne_b, hcongM⟩

end TruthMines.PillaiPerfectPowerGaps
