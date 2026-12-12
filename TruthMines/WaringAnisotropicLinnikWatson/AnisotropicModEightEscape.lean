import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Anisotropic Weighted Ternary Quadratic Escape from the Modulo-8 Local Obstruction

In equal-half-sum three-pair six-cube reductions `∑_{j=1}^3 ((u + vⱼ)^3 + (u - vⱼ)^3) = 6 u^3 + 6 u Q`,
the isotropic ternary quadratic form `⟨1, 1, 1⟩ = v₁^2 + v₂^2 + v₃^2` hits Legendre's local 2-adic
barrier at `Q ≡ 7 (mod 8)`.

This module classifies how **unequal-weight (anisotropic) positive-definite ternary diagonal
quadratic forms `⟨c₁, c₂, c₃⟩`** escape the modulo-`8` and `2`-adic barriers—and how Hilbert
reciprocity relocates local anisotropy across finite places:

1. **Mod-8 Escape vs. Depth-16 Barrier for `⟨1, 1, 2⟩` (`mod_eight_surjective_one_one_two` and
   `not_one_one_two_mod_sixteen_eq_fourteen`)**:
   `v₁^2 + v₂^2 + 2 v₃^2` hits all `8` residue classes modulo `8` (including `7 mod 8`), yet hits a
   deeper `2`-adic obstruction at `Q ≡ 14 (mod 16)`.
2. **Complete `2`-Adic Escape Across All Powers `2^k` via Hensel Lifting for `⟨1, 1, 3⟩`
   (`mod_two_pow_surjective_one_one_three` and `not_one_one_three_mod_nine_eq_six`)**:
   `v₁^2 + v₂^2 + 3 v₃^2` is surjective modulo `2^k` for **every** `k : ℕ`, relocating local
   anisotropy from `p = 2` to `p = 3` (`Q ≡ 6 (mod 9)`).
3. **`6 u`-Compatible Simultaneous `2^a · 3^b` Local Universality of `⟨1, 3, 5⟩` and Complementary
   `{⟨1, 1, 1⟩, ⟨1, 3, 5⟩}` Genus Cover (`six_cubes_of_one_three_five_band`,
   `mod_two_pow_mul_three_pow_surjective_one_three_five`, `not_one_three_five_mod_twentyfive`, and
   `mod_five_pow_surjective_one_one_one`)**:
   because `1^3 + 3^3 + 5^3 = 153 = 3 × 51`, the weighted three-pair sum with weights `(1, 3, 5)`
   equals `6 u (51 u^2 + v₁^2 + 3 v₂^2 + 5 v₃^2)` (divisible by `6 u` with automatic nonnegativity on
   `[306 u^3, 312 u^3]`), is simultaneously surjective modulo `2^a · 3^b` for **all** `a, b : ℕ`,
   and pairs with `⟨1, 1, 1⟩` (`5^c`-surjective for all `c : ℕ`) to eliminate all local obstructions
   across `{2^a, 3^b, 5^c}`.
-/

set_option autoImplicit false

namespace TruthMines.WaringAnisotropicLinnikWatson

/-- `IsSumOfCubes s N` means `N` is a sum of `s` nonnegative integer cubes `∑_{i < s} (x i)^3`. -/
def IsSumOfCubes (s N : ℕ) : Prop :=
  ∃ x : Fin s → ℕ, (∑ i, (x i) ^ 3) = N

/-- **Waring's Problem for Six Positive Cubes (`G(3) ≤ 6`)**. -/
def WaringSixCubesConjecture : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → IsSumOfCubes 6 N

/-- **Waring's Problem for Seven Positive Cubes (`G(3) ≤ 7`)**. -/
def WaringSevenCubesConjecture : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → IsSumOfCubes 7 N

lemma isSumOfCubes_add_one {s N : ℕ} (h : IsSumOfCubes s N) (c : ℕ) :
    IsSumOfCubes (s + 1) (N + c ^ 3) := by
  rcases h with ⟨x, hx⟩
  refine ⟨Fin.cons c x, ?_⟩
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  omega

lemma isSumOfCubes_add_two {s N : ℕ} (h : IsSumOfCubes s N) (c₁ c₂ : ℕ) :
    IsSumOfCubes (s + 2) (N + c₁ ^ 3 + c₂ ^ 3) := by
  simpa [Nat.add_assoc] using isSumOfCubes_add_one (isSumOfCubes_add_one h c₁) c₂

theorem paired_cubes_eq_quadratic {u v : ℕ} (hvu : v ≤ u) :
    (u + v) ^ 3 + (u - v) ^ 3 = 2 * u ^ 3 + 6 * u * v ^ 2 := by
  zify [hvu]
  ring

private lemma le_of_sq_le_sq {v u : ℕ} (h : v ^ 2 ≤ u ^ 2) : v ≤ u := by
  by_contra hgt
  have h1 : u + 1 ≤ v := by omega
  have h2 : (u + 1) ^ 2 ≤ v ^ 2 := Nat.pow_le_pow_left h1 2
  have h3 : u ^ 2 + 2 * u + 1 ≤ v ^ 2 := by
    linarith [show (u + 1) ^ 2 = u ^ 2 + 2 * u + 1 by ring]
  omega

/-- Weighted three-pair six-cube identity for arbitrary positive weights `(c₁, c₂, c₃)`
(cf. Z. Brady, *Sums of seven octahedral numbers*, J. London Math. Soc. 94 (2016), 154–176,
`arXiv:1509.04316`, p. 2, for the general odd-cubic seven-summand analogue). -/
theorem six_cubes_of_weighted_ternary_quadratic
    {u c₁ c₂ c₃ v₁ v₂ v₃ m : ℕ}
    (hv₁ : v₁ ≤ c₁ * u) (hv₂ : v₂ ≤ c₂ * u) (hv₃ : v₃ ≤ c₃ * u)
    (hm : m = 2 * (c₁ ^ 3 + c₂ ^ 3 + c₃ ^ 3) * u ^ 3 +
      6 * u * (c₁ * v₁ ^ 2 + c₂ * v₂ ^ 2 + c₃ * v₃ ^ 2)) :
    IsSumOfCubes 6 m := by
  have h0 : IsSumOfCubes 0 0 := ⟨Fin.elim0, by simp⟩
  have h2 := isSumOfCubes_add_two h0 (c₁ * u + v₁) (c₁ * u - v₁)
  have h4 := isSumOfCubes_add_two h2 (c₂ * u + v₂) (c₂ * u - v₂)
  have h6 := isSumOfCubes_add_two h4 (c₃ * u + v₃) (c₃ * u - v₃)
  have p1 := paired_cubes_eq_quadratic hv₁
  have p2 := paired_cubes_eq_quadratic hv₂
  have p3 := paired_cubes_eq_quadratic hv₃
  have hsum :
      0 + (c₁ * u + v₁) ^ 3 + (c₁ * u - v₁) ^ 3 +
        (c₂ * u + v₂) ^ 3 + (c₂ * u - v₂) ^ 3 +
        (c₃ * u + v₃) ^ 3 + (c₃ * u - v₃) ^ 3 = m := by
    have hassoc :
        0 + (c₁ * u + v₁) ^ 3 + (c₁ * u - v₁) ^ 3 +
          (c₂ * u + v₂) ^ 3 + (c₂ * u - v₂) ^ 3 +
          (c₃ * u + v₃) ^ 3 + (c₃ * u - v₃) ^ 3 =
        ((c₁ * u + v₁) ^ 3 + (c₁ * u - v₁) ^ 3) +
          ((c₂ * u + v₂) ^ 3 + (c₂ * u - v₂) ^ 3) +
          ((c₃ * u + v₃) ^ 3 + (c₃ * u - v₃) ^ 3) := by ring
    rw [hassoc, p1, p2, p3, hm]
    ring
  rwa [hsum] at h6

/-! ## 1. Mod-8 Escape vs. Mod-16 Obstruction for `⟨1, 1, 2⟩` -/

/-- **Mod-8 Surjectivity of `⟨1, 1, 2⟩`**:
Unlike `⟨1, 1, 1⟩` (which misses `7 mod 8`), `v₁^2 + v₂^2 + 2 v₃^2` hits every residue class modulo
`8`, including `7 ≡ 1^2 + 2^2 + 2 · 1^2 (mod 8)`. -/
theorem mod_eight_surjective_one_one_two (Q : ℕ) :
    ∃ v₁ v₂ v₃ : ℕ, (v₁ ^ 2 + v₂ ^ 2 + 2 * v₃ ^ 2) % 8 = Q % 8 := by
  have h :
      Q % 8 = 0 ∨ Q % 8 = 1 ∨ Q % 8 = 2 ∨ Q % 8 = 3 ∨
      Q % 8 = 4 ∨ Q % 8 = 5 ∨ Q % 8 = 6 ∨ Q % 8 = 7 := by omega
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · exact ⟨0, 0, 0, by omega⟩
  · exact ⟨0, 1, 0, by omega⟩
  · exact ⟨0, 0, 1, by omega⟩
  · exact ⟨0, 1, 1, by omega⟩
  · exact ⟨0, 2, 0, by omega⟩
  · exact ⟨1, 2, 0, by omega⟩
  · exact ⟨0, 2, 1, by omega⟩
  · exact ⟨1, 2, 1, by omega⟩

private lemma sq_mod_sixteen (v : ℕ) :
    v ^ 2 % 16 = 0 ∨ v ^ 2 % 16 = 1 ∨ v ^ 2 % 16 = 4 ∨ v ^ 2 % 16 = 9 := by
  have hv : v = 8 * (v / 8) + v % 8 := (Nat.div_add_mod v 8).symm
  have hr :
      v % 8 = 0 ∨ v % 8 = 1 ∨ v % 8 = 2 ∨ v % 8 = 3 ∨
      v % 8 = 4 ∨ v % 8 = 5 ∨ v % 8 = 6 ∨ v % 8 = 7 := by omega
  rcases hr with hr0 | hr1 | hr2 | hr3 | hr4 | hr5 | hr6 | hr7
  · left
    have : v ^ 2 = 16 * (4 * (v / 8) ^ 2) := by (conv_lhs => rw [hv, hr0]); ring
    omega
  · right; left
    have : v ^ 2 = 16 * (4 * (v / 8) ^ 2 + (v / 8)) + 1 := by (conv_lhs => rw [hv, hr1]); ring
    omega
  · right; right; left
    have : v ^ 2 = 16 * (4 * (v / 8) ^ 2 + 2 * (v / 8)) + 4 := by (conv_lhs => rw [hv, hr2]); ring
    omega
  · right; right; right
    have : v ^ 2 = 16 * (4 * (v / 8) ^ 2 + 3 * (v / 8)) + 9 := by (conv_lhs => rw [hv, hr3]); ring
    omega
  · left
    have : v ^ 2 = 16 * (4 * (v / 8) ^ 2 + 4 * (v / 8) + 1) := by (conv_lhs => rw [hv, hr4]); ring
    omega
  · right; right; right
    have : v ^ 2 = 16 * (4 * (v / 8) ^ 2 + 5 * (v / 8) + 1) + 9 := by
      (conv_lhs => rw [hv, hr5]); ring
    omega
  · right; right; left
    have : v ^ 2 = 16 * (4 * (v / 8) ^ 2 + 6 * (v / 8) + 2) + 4 := by
      (conv_lhs => rw [hv, hr6]); ring
    omega
  · right; left
    have : v ^ 2 = 16 * (4 * (v / 8) ^ 2 + 7 * (v / 8) + 3) + 1 := by
      (conv_lhs => rw [hv, hr7]); ring
    omega

/-- **Depth-16 `2`-Adic Obstruction for `⟨1, 1, 2⟩`**:
Although `⟨1, 1, 2⟩` surjects modulo `8`, no integers `v₁, v₂, v₃` satisfy
`v₁^2 + v₂^2 + 2 v₃^2 ≡ 14 (mod 16)`. -/
theorem not_one_one_two_mod_sixteen_eq_fourteen {Q : ℕ} (hQ : Q % 16 = 14) :
    ¬ ∃ v₁ v₂ v₃ : ℕ, v₁ ^ 2 + v₂ ^ 2 + 2 * v₃ ^ 2 = Q := by
  rintro ⟨v₁, v₂, v₃, hv⟩
  rcases sq_mod_sixteen v₁ with c₁ | c₁ | c₁ | c₁ <;>
    rcases sq_mod_sixteen v₂ with c₂ | c₂ | c₂ | c₂ <;>
    rcases sq_mod_sixteen v₃ with c₃ | c₃ | c₃ | c₃ <;>
    omega

/-! ## 2. Elementary `2`-, `3`-, and `5`-Adic Hensel Square Lifting and `⟨1, 1, 3⟩` -/

private lemma mod_mul_eq_div_mod_add {u k P : ℕ} (hk : 0 < k) (hP : 0 < P) :
    u % (k * P) = P * ((u / P) % k) + u % P := by
  have h1 : u = P * (u / P) + u % P := (Nat.div_add_mod u P).symm
  have h2 : u / P = k * ((u / P) / k) + (u / P) % k := (Nat.div_add_mod (u / P) k).symm
  have hlt : P * ((u / P) % k) + u % P < k * P := by
    have hrem : (u / P) % k ≤ k - 1 := by
      have := Nat.mod_lt (u / P) hk; omega
    have hmul : P * ((u / P) % k) ≤ P * (k - 1) := Nat.mul_le_mul_left P hrem
    have hup : u % P < P := Nat.mod_lt u hP
    have htot : P * (k - 1) + P = k * P := by
      cases k with
      | zero => omega
      | succ k' => simp; ring
    omega
  have hu_eq : u = (P * ((u / P) % k) + u % P) + ((u / P) / k) * (k * P) := by
    (conv_lhs => rw [h1, h2]); ring
  conv_lhs => rw [hu_eq]
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

private lemma mod_mul_eq_of_mod_and_div_mod {u v k P : ℕ}
    (hk : 0 < k) (hP : 0 < P) (hmod : u % P = v % P) (hdiv : (u / P) % k = (v / P) % k) :
    u % (k * P) = v % (k * P) := by
  rw [mod_mul_eq_div_mod_add hk hP, mod_mul_eq_div_mod_add hk hP, hmod, hdiv]

/-- **Weighted `2`-Adic Hensel Square Lifting**:
For any odd weight `c` and any `a` with `a % 8 = c % 8`, for every `m : ℕ` there exists an odd `x`
with `(c * x^2) % 2^(3 + m) = a % 2^(3 + m)`. -/
theorem exists_weighted_odd_sq_mod_two_pow {c a : ℕ}
    (hc : c % 2 = 1) (ha : a % 8 = c % 8) :
    ∀ m : ℕ, ∃ x : ℕ, x % 2 = 1 ∧ (c * x ^ 2) % 2 ^ (3 + m) = a % 2 ^ (3 + m)
  | 0 => ⟨1, by norm_num, by simpa using ha.symm⟩
  | m + 1 => by
      rcases exists_weighted_odd_sq_mod_two_pow hc ha m with ⟨x, hx_odd, hx_mod⟩
      let P := 2 ^ (3 + m)
      have hP_pos : 0 < P := Nat.pow_pos (by norm_num)
      have h2P : 2 ^ (3 + (m + 1)) = 2 * P := by
        dsimp [P]
        have hadd : 3 + (m + 1) = (3 + m) + 1 := by omega
        rw [hadd, pow_succ']
      rw [h2P]
      let u := c * x ^ 2
      change u % P = a % P at hx_mod
      by_cases hpar : (u / P) % 2 = (a / P) % 2
      · exact ⟨x, hx_odd, mod_mul_eq_of_mod_and_div_mod (by norm_num) hP_pos hx_mod hpar⟩
      · refine ⟨x + 2 ^ (2 + m), ?_, ?_⟩
        · have h2m : 2 ^ (2 + m) = 2 * 2 ^ (1 + m) := by
            have : 2 + m = (1 + m) + 1 := by omega
            rw [this, pow_succ']
          omega
        · have hcx_odd : (c * x) % 2 = 1 := by rw [Nat.mul_mod, hc, hx_odd]
          have hcx_eq : c * x = 2 * ((c * x) / 2) + 1 := by
            have := Nat.div_add_mod (c * x) 2; omega
          have hP_half : 2 * 2 ^ (2 + m) = P := by
            dsimp [P]
            have : 3 + m = (2 + m) + 1 := by omega
            rw [this, pow_succ']
          have hP_sq : (2 ^ (2 + m)) ^ 2 = 2 ^ m * (2 * P) := by
            rw [← h2P, ← pow_mul, ← pow_add]
            have : (2 + m) * 2 = m + (3 + (m + 1)) := by omega
            rw [this]
          have hexpand :
              c * (x + 2 ^ (2 + m)) ^ 2 =
                (u + 1 * P) + ((c * x) / 2 + c * 2 ^ m) * (2 * P) := by
            calc
              c * (x + 2 ^ (2 + m)) ^ 2
                  = u + (c * x) * (2 * 2 ^ (2 + m)) + c * (2 ^ (2 + m)) ^ 2 := by
                      dsimp [u]; ring
              _ = u + (2 * ((c * x) / 2) + 1) * P + c * (2 ^ m * (2 * P)) := by
                      rw [hP_half, hP_sq]
                      conv_lhs => rw [hcx_eq]
              _ = (u + 1 * P) + ((c * x) / 2 + c * 2 ^ m) * (2 * P) := by ring
          rw [hexpand, Nat.add_mul_mod_self_right]
          refine mod_mul_eq_of_mod_and_div_mod (by norm_num) hP_pos ?_ ?_
          · rw [Nat.add_mul_mod_self_right, hx_mod]
          · rw [Nat.add_mul_div_right _ _ hP_pos]; omega

/-- **Complete `2`-Adic Surjectivity of `⟨1, 1, 3⟩` Across All Powers `2^k`**:
For every `k : ℕ` and every `Q : ℕ`, there exist `v₁, v₂, v₃ : ℕ` such that
`(v₁^2 + v₂^2 + 3 v₃^2) % 2^k = Q % 2^k`. -/
theorem mod_two_pow_surjective_one_one_three (k Q : ℕ) :
    ∃ v₁ v₂ v₃ : ℕ, (v₁ ^ 2 + v₂ ^ 2 + 3 * v₃ ^ 2) % 2 ^ k = Q % 2 ^ k := by
  let K := max k 3
  have hkK : k ≤ K := le_max_left k 3
  have h3K : 3 ≤ K := le_max_right k 3
  rcases Nat.exists_eq_add_of_le h3K with ⟨m, hm⟩
  have hsuff : ∃ v₁ v₂ v₃ : ℕ, (v₁ ^ 2 + v₂ ^ 2 + 3 * v₃ ^ 2) % 2 ^ K = Q % 2 ^ K := by
    rw [hm]
    let M := 2 ^ (3 + m)
    have h8M : 8 ∣ M := ⟨2 ^ m, by dsimp [M]; rw [pow_add]; norm_num⟩
    have hM_ge : 8 ≤ M := by
      have : 2 ^ 3 ≤ 2 ^ (3 + m) := Nat.pow_le_pow_right (by norm_num) (by omega)
      norm_num at this; exact this
    have hQ8 :
        Q % 8 = 0 ∨ Q % 8 = 1 ∨ Q % 8 = 2 ∨ Q % 8 = 3 ∨
        Q % 8 = 4 ∨ Q % 8 = 5 ∨ Q % 8 = 6 ∨ Q % 8 = 7 := by omega
    -- Helper: if `(1 * x^2) % M = a % M` with `a = Q + M - (v₂^2 + 3 v₃^2)` (where `v₂^2 + 3 v₃^2 ≤ 7 < M`),
    -- then `(x^2 + v₂^2 + 3 v₃^2) % M = Q % M`.
    have lift1 : ∀ v₂ v₃ : ℕ, v₂ ^ 2 + 3 * v₃ ^ 2 ≤ 2 * M →
        (Q + 2 * M - (v₂ ^ 2 + 3 * v₃ ^ 2)) % 8 = 1 →
        ∃ v₁ : ℕ, (v₁ ^ 2 + v₂ ^ 2 + 3 * v₃ ^ 2) % M = Q % M := by
      intro v₂ v₃ hle h8
      let a := Q + 2 * M - (v₂ ^ 2 + 3 * v₃ ^ 2)
      rcases exists_weighted_odd_sq_mod_two_pow (c := 1) (a := a) (by norm_num)
        (by simpa using h8) m with ⟨v₁, _, hv₁⟩
      refine ⟨v₁, ?_⟩
      simp only [one_mul] at hv₁
      have ha_add : a + (v₂ ^ 2 + 3 * v₃ ^ 2) = Q + 2 * M := by dsimp [a]; omega
      calc
        (v₁ ^ 2 + v₂ ^ 2 + 3 * v₃ ^ 2) % M
            = (v₁ ^ 2 + (v₂ ^ 2 + 3 * v₃ ^ 2)) % M := by rw [Nat.add_assoc]
        _ = (v₁ ^ 2 % M + (v₂ ^ 2 + 3 * v₃ ^ 2) % M) % M := Nat.add_mod _ _ _
        _ = (a % M + (v₂ ^ 2 + 3 * v₃ ^ 2) % M) % M := by rw [hv₁]
        _ = (a + (v₂ ^ 2 + 3 * v₃ ^ 2)) % M := (Nat.add_mod _ _ _).symm
        _ = (Q + 2 * M) % M := by rw [ha_add]
        _ = Q % M := Nat.add_mul_mod_self_right Q 2 M
    have lift3 : ∀ v₁ v₂ : ℕ, v₁ ^ 2 + v₂ ^ 2 ≤ M → (Q + M - (v₁ ^ 2 + v₂ ^ 2)) % 8 = 3 →
        ∃ v₃ : ℕ, (v₁ ^ 2 + v₂ ^ 2 + 3 * v₃ ^ 2) % M = Q % M := by
      intro v₁ v₂ hle h8
      let a := Q + M - (v₁ ^ 2 + v₂ ^ 2)
      rcases exists_weighted_odd_sq_mod_two_pow (c := 3) (a := a) (by norm_num)
        (by simpa using h8) m with ⟨v₃, _, hv₃⟩
      refine ⟨v₃, ?_⟩
      have ha_add : (v₁ ^ 2 + v₂ ^ 2) + a = Q + M := by dsimp [a]; omega
      calc
        (v₁ ^ 2 + v₂ ^ 2 + 3 * v₃ ^ 2) % M
            = ((v₁ ^ 2 + v₂ ^ 2) % M + (3 * v₃ ^ 2) % M) % M := Nat.add_mod _ _ _
        _ = ((v₁ ^ 2 + v₂ ^ 2) % M + a % M) % M := by rw [hv₃]
        _ = ((v₁ ^ 2 + v₂ ^ 2) + a) % M := (Nat.add_mod _ _ _).symm
        _ = (Q + M) % M := by rw [ha_add]
        _ = Q % M := Nat.add_mod_right Q M
    rcases h8M with ⟨qM, hqM⟩
    have hqM_pos : 1 ≤ qM := by rw [hqM] at hM_ge; omega
    rcases hQ8 with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
    · rcases lift1 2 1 (by rw [hqM]; omega) (by rw [hqM]; omega) with ⟨v₁, hv⟩
      exact ⟨v₁, 2, 1, hv⟩
    · rcases lift1 0 0 (by rw [hqM]; omega) (by rw [hqM]; omega) with ⟨v₁, hv⟩
      exact ⟨v₁, 0, 0, hv⟩
    · rcases lift1 1 0 (by rw [hqM]; omega) (by rw [hqM]; omega) with ⟨v₁, hv⟩
      exact ⟨v₁, 1, 0, hv⟩
    · rcases lift3 0 0 (by rw [hqM]; omega) (by rw [hqM]; omega) with ⟨v₃, hv⟩
      exact ⟨0, 0, v₃, hv⟩
    · rcases lift1 0 1 (by rw [hqM]; omega) (by rw [hqM]; omega) with ⟨v₁, hv⟩
      exact ⟨v₁, 0, 1, hv⟩
    · rcases lift1 2 0 (by rw [hqM]; omega) (by rw [hqM]; omega) with ⟨v₁, hv⟩
      exact ⟨v₁, 2, 0, hv⟩
    · rcases lift1 1 2 (by rw [hqM]; omega) (by rw [hqM]; omega) with ⟨v₁, hv⟩
      exact ⟨v₁, 1, 2, hv⟩
    · rcases lift3 2 0 (by rw [hqM]; omega) (by rw [hqM]; omega) with ⟨v₃, hv⟩
      exact ⟨2, 0, v₃, hv⟩
  rcases hsuff with ⟨v₁, v₂, v₃, hvK⟩
  rcases Nat.exists_eq_add_of_le hkK with ⟨d, hd⟩
  rw [hd, pow_add] at hvK
  have hmodEq : (v₁ ^ 2 + v₂ ^ 2 + 3 * v₃ ^ 2) ≡ Q [MOD 2 ^ k * 2 ^ d] := hvK
  exact ⟨v₁, v₂, v₃, hmodEq.of_mul_right (2 ^ d)⟩

private lemma sq_mod_nine (v : ℕ) :
    v ^ 2 % 9 = 0 ∨ v ^ 2 % 9 = 1 ∨ v ^ 2 % 9 = 4 ∨ v ^ 2 % 9 = 7 := by
  have hv : v = 9 * (v / 9) + v % 9 := (Nat.div_add_mod v 9).symm
  have hr :
      v % 9 = 0 ∨ v % 9 = 1 ∨ v % 9 = 2 ∨ v % 9 = 3 ∨ v % 9 = 4 ∨
      v % 9 = 5 ∨ v % 9 = 6 ∨ v % 9 = 7 ∨ v % 9 = 8 := by omega
  have hsq : v ^ 2 = 9 * (9 * (v / 9) ^ 2 + 2 * (v / 9) * (v % 9)) + (v % 9) ^ 2 := by
    (conv_lhs => rw [hv]); ring
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr | hr <;> rw [hr] at hsq
  · left; omega
  · right; left; omega
  · right; right; left; omega
  · left; omega
  · right; right; right; omega
  · right; right; right; omega
  · left; omega
  · right; right; left; omega
  · right; left; omega

/-- **Relocated `p = 3` Local Obstruction for `⟨1, 1, 3⟩`**:
Although `⟨1, 1, 3⟩` is locally universal at `p = 2`, no integers `v₁, v₂, v₃` satisfy
`v₁^2 + v₂^2 + 3 v₃^2 ≡ 6 (mod 9)`. -/
theorem not_one_one_three_mod_nine_eq_six {Q : ℕ} (hQ : Q % 9 = 6) :
    ¬ ∃ v₁ v₂ v₃ : ℕ, v₁ ^ 2 + v₂ ^ 2 + 3 * v₃ ^ 2 = Q := by
  rintro ⟨v₁, v₂, v₃, hv⟩
  have h3v3 : (3 * v₃ ^ 2) % 9 = 0 ∨ (3 * v₃ ^ 2) % 9 = 3 := by
    rcases sq_mod_nine v₃ with c₃ | c₃ | c₃ | c₃
    · left; omega
    · right; omega
    · right; omega
    · right; omega
  rcases sq_mod_nine v₁ with c₁ | c₁ | c₁ | c₁ <;>
    rcases sq_mod_nine v₂ with c₂ | c₂ | c₂ | c₂ <;>
    rcases h3v3 with d₃ | d₃ <;>
    omega

/-! ## 3. `6 u`-Compatible `2^a · 3^b` Local Universality of `⟨1, 3, 5⟩` and Complementary Genus Cover -/

/-- **`6 u`-Compatible Six-Cube Band Reduction for `⟨1, 3, 5⟩` (`[306 u^3, 312 u^3]`)**:
Because `1^3 + 3^3 + 5^3 = 153 = 3 × 51`, every pure multiple `m` of `6 u` (`u ≥ 1`) in
`[306 u^3, 312 u^3]` satisfies `m = 306 u^3 + 6 u Q` with `0 ≤ Q ≤ u^2`, so any representation
`v₁^2 + 3 v₂^2 + 5 v₃^2 = Q` automatically satisfies `v₁ ≤ u`, `v₂ ≤ 3 u`, `v₃ ≤ 5 u` and yields
`IsSumOfCubes 6 m`. -/
theorem six_cubes_of_one_three_five_band {u m : ℕ}
    (hu : 1 ≤ u) (hlo : 306 * u ^ 3 ≤ m) (hhi : m ≤ 312 * u ^ 3)
    (hdvd : 6 * u ∣ m)
    (hrep : ∃ v₁ v₂ v₃ : ℕ, v₁ ^ 2 + 3 * v₂ ^ 2 + 5 * v₃ ^ 2 = (m - 306 * u ^ 3) / (6 * u)) :
    IsSumOfCubes 6 m := by
  rcases hrep with ⟨v₁, v₂, v₃, hv⟩
  have hdvd_sub : 6 * u ∣ m - 306 * u ^ 3 := by
    have h306 : 6 * u ∣ 306 * u ^ 3 := ⟨51 * u ^ 2, by ring⟩
    exact Nat.dvd_sub hdvd h306
  let Q := (m - 306 * u ^ 3) / (6 * u)
  change v₁ ^ 2 + 3 * v₂ ^ 2 + 5 * v₃ ^ 2 = Q at hv
  have hQ_mul : 6 * u * Q = m - 306 * u ^ 3 := Nat.mul_div_cancel' hdvd_sub
  have hm_eq : m = 306 * u ^ 3 + 6 * u * Q := by omega
  have hQ_le : Q ≤ u ^ 2 := by
    have h1 : 6 * u * Q ≤ 6 * u * u ^ 2 := by
      have : 6 * u * u ^ 2 = 6 * u ^ 3 := by ring
      omega
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  have hv₁ : v₁ ≤ 1 * u := by simpa using le_of_sq_le_sq (by omega)
  have hv₂_u : v₂ ≤ u := le_of_sq_le_sq (by omega)
  have hv₃_u : v₃ ≤ u := le_of_sq_le_sq (by omega)
  have hv₂ : v₂ ≤ 3 * u := by omega
  have hv₃ : v₃ ≤ 5 * u := by omega
  refine six_cubes_of_weighted_ternary_quadratic hv₁ hv₂ hv₃ ?_
  rw [hm_eq, ← hv]
  ring

/-- Complete `2`-adic surjectivity of `⟨1, 3, 5⟩` across all powers `2^k`. -/
theorem mod_two_pow_surjective_one_three_five (k Q : ℕ) :
    ∃ v₁ v₂ v₃ : ℕ, (v₁ ^ 2 + 3 * v₂ ^ 2 + 5 * v₃ ^ 2) % 2 ^ k = Q % 2 ^ k := by
  let K := max k 3
  have hkK : k ≤ K := le_max_left k 3
  have h3K : 3 ≤ K := le_max_right k 3
  rcases Nat.exists_eq_add_of_le h3K with ⟨m, hm⟩
  have hsuff : ∃ v₁ v₂ v₃ : ℕ, (v₁ ^ 2 + 3 * v₂ ^ 2 + 5 * v₃ ^ 2) % 2 ^ K = Q % 2 ^ K := by
    rw [hm]
    let M := 2 ^ (3 + m)
    have h8M : 8 ∣ M := ⟨2 ^ m, by dsimp [M]; rw [pow_add]; norm_num⟩
    have hM_8 : 8 ≤ M := by
      have : 2 ^ 3 ≤ 2 ^ (3 + m) := Nat.pow_le_pow_right (by norm_num) (by omega)
      norm_num at this; exact this
    have lift1 : ∀ v₂ v₃ : ℕ, 3 * v₂ ^ 2 + 5 * v₃ ^ 2 ≤ 3 * M →
        (Q + 3 * M - (3 * v₂ ^ 2 + 5 * v₃ ^ 2)) % 8 = 1 →
        ∃ v₁ : ℕ, (v₁ ^ 2 + 3 * v₂ ^ 2 + 5 * v₃ ^ 2) % M = Q % M := by
      intro v₂ v₃ hle h8
      let a := Q + 3 * M - (3 * v₂ ^ 2 + 5 * v₃ ^ 2)
      rcases exists_weighted_odd_sq_mod_two_pow (c := 1) (a := a) (by norm_num)
        (by simpa using h8) m with ⟨v₁, _, hv₁⟩
      refine ⟨v₁, ?_⟩
      simp only [one_mul] at hv₁
      have ha_add : a + (3 * v₂ ^ 2 + 5 * v₃ ^ 2) = Q + 3 * M := by dsimp [a]; omega
      calc
        (v₁ ^ 2 + 3 * v₂ ^ 2 + 5 * v₃ ^ 2) % M
            = (v₁ ^ 2 + (3 * v₂ ^ 2 + 5 * v₃ ^ 2)) % M := by rw [Nat.add_assoc]
        _ = (v₁ ^ 2 % M + (3 * v₂ ^ 2 + 5 * v₃ ^ 2) % M) % M := Nat.add_mod _ _ _
        _ = (a % M + (3 * v₂ ^ 2 + 5 * v₃ ^ 2) % M) % M := by rw [hv₁]
        _ = (a + (3 * v₂ ^ 2 + 5 * v₃ ^ 2)) % M := (Nat.add_mod _ _ _).symm
        _ = (Q + 3 * M) % M := by rw [ha_add]
        _ = Q % M := Nat.add_mul_mod_self_right Q 3 M
    have lift3 : ∀ v₁ v₃ : ℕ, v₁ ^ 2 + 5 * v₃ ^ 2 ≤ 3 * M →
        (Q + 3 * M - (v₁ ^ 2 + 5 * v₃ ^ 2)) % 8 = 3 →
        ∃ v₂ : ℕ, (v₁ ^ 2 + 3 * v₂ ^ 2 + 5 * v₃ ^ 2) % M = Q % M := by
      intro v₁ v₃ hle h8
      let a := Q + 3 * M - (v₁ ^ 2 + 5 * v₃ ^ 2)
      rcases exists_weighted_odd_sq_mod_two_pow (c := 3) (a := a) (by norm_num)
        (by simpa using h8) m with ⟨v₂, _, hv₂⟩
      refine ⟨v₂, ?_⟩
      have ha_add : a + (v₁ ^ 2 + 5 * v₃ ^ 2) = Q + 3 * M := by dsimp [a]; omega
      calc
        (v₁ ^ 2 + 3 * v₂ ^ 2 + 5 * v₃ ^ 2) % M
            = ((3 * v₂ ^ 2) + (v₁ ^ 2 + 5 * v₃ ^ 2)) % M := by ring_nf
        _ = ((3 * v₂ ^ 2) % M + (v₁ ^ 2 + 5 * v₃ ^ 2) % M) % M := Nat.add_mod _ _ _
        _ = (a % M + (v₁ ^ 2 + 5 * v₃ ^ 2) % M) % M := by rw [hv₂]
        _ = (a + (v₁ ^ 2 + 5 * v₃ ^ 2)) % M := (Nat.add_mod _ _ _).symm
        _ = (Q + 3 * M) % M := by rw [ha_add]
        _ = Q % M := Nat.add_mul_mod_self_right Q 3 M
    rcases h8M with ⟨qM, hqM⟩
    have hqM_pos : 1 ≤ qM := by rw [hqM] at hM_8; omega
    have hQ8 :
        Q % 8 = 0 ∨ Q % 8 = 1 ∨ Q % 8 = 2 ∨ Q % 8 = 3 ∨
        Q % 8 = 4 ∨ Q % 8 = 5 ∨ Q % 8 = 6 ∨ Q % 8 = 7 := by omega
    rcases hQ8 with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
    · rcases lift1 1 2 (by rw [hqM]; omega) (by rw [hqM]; omega) with ⟨v₁, hv⟩
      exact ⟨v₁, 1, 2, hv⟩
    · rcases lift1 0 0 (by rw [hqM]; omega) (by rw [hqM]; omega) with ⟨v₁, hv⟩
      exact ⟨v₁, 0, 0, hv⟩
    · rcases lift1 2 1 (by rw [hqM]; omega) (by rw [hqM]; omega) with ⟨v₁, hv⟩
      exact ⟨v₁, 2, 1, hv⟩
    · rcases lift3 0 0 (by rw [hqM]; omega) (by rw [hqM]; omega) with ⟨v₂, hv⟩
      exact ⟨0, v₂, 0, hv⟩
    · rcases lift1 1 0 (by rw [hqM]; omega) (by rw [hqM]; omega) with ⟨v₁, hv⟩
      exact ⟨v₁, 1, 0, hv⟩
    · rcases lift1 0 2 (by rw [hqM]; omega) (by rw [hqM]; omega) with ⟨v₁, hv⟩
      exact ⟨v₁, 0, 2, hv⟩
    · rcases lift1 0 1 (by rw [hqM]; omega) (by rw [hqM]; omega) with ⟨v₁, hv⟩
      exact ⟨v₁, 0, 1, hv⟩
    · rcases lift3 0 2 (by rw [hqM]; omega) (by rw [hqM]; omega) with ⟨v₂, hv⟩
      exact ⟨0, v₂, 2, hv⟩
  rcases hsuff with ⟨v₁, v₂, v₃, hvK⟩
  rcases Nat.exists_eq_add_of_le hkK with ⟨d, hd⟩
  rw [hd, pow_add] at hvK
  have hmodEq : (v₁ ^ 2 + 3 * v₂ ^ 2 + 5 * v₃ ^ 2) ≡ Q [MOD 2 ^ k * 2 ^ d] := hvK
  exact ⟨v₁, v₂, v₃, hmodEq.of_mul_right (2 ^ d)⟩

/-- **Weighted `3`-Adic Hensel Square Lifting**:
For `c` coprime to `3` and `a % 3 = c % 3`, for every `m : ℕ` there exists `x` with `x % 3 ≠ 0` and
`(c * x^2) % 3^(1 + m) = a % 3^(1 + m)`. -/
theorem exists_weighted_coprime3_sq_mod_three_pow {c a : ℕ}
    (hc : c % 3 ≠ 0) (ha : a % 3 = c % 3) :
    ∀ m : ℕ, ∃ x : ℕ, x % 3 ≠ 0 ∧ (c * x ^ 2) % 3 ^ (1 + m) = a % 3 ^ (1 + m)
  | 0 => ⟨1, by norm_num, by simpa using ha.symm⟩
  | m + 1 => by
      rcases exists_weighted_coprime3_sq_mod_three_pow hc ha m with ⟨x, hx3, hx_mod⟩
      let P := 3 ^ (1 + m)
      have hP_pos : 0 < P := Nat.pow_pos (by norm_num)
      have h3P : 3 ^ (1 + (m + 1)) = 3 * P := by
        dsimp [P]
        have hadd : 1 + (m + 1) = (1 + m) + 1 := by omega
        rw [hadd, pow_succ']
      rw [h3P]
      let u := c * x ^ 2
      change u % P = a % P at hx_mod
      have h2cx : (2 * c * x) % 3 = 1 ∨ (2 * c * x) % 3 = 2 := by
        have hc12 : c % 3 = 1 ∨ c % 3 = 2 := by omega
        have hx12 : x % 3 = 1 ∨ x % 3 = 2 := by omega
        have hmul : (2 * c * x) % 3 = (((2 % 3) * (c % 3)) % 3 * (x % 3)) % 3 := by
          rw [Nat.mul_mod (2 * c) x 3, Nat.mul_mod 2 c 3]
        rcases hc12 with hc1 | hc2
        · rcases hx12 with hx1 | hx2
          · rw [hmul, hc1, hx1]; norm_num
          · rw [hmul, hc1, hx2]; norm_num
        · rcases hx12 with hx1 | hx2
          · rw [hmul, hc2, hx1]; norm_num
          · rw [hmul, hc2, hx2]; norm_num
      have hex_t : ∃ t < 3, (u / P + 2 * c * x * t) % 3 = (a / P) % 3 := by
        rcases h2cx with h1 | h2
        · let t := ((a / P) % 3 + 3 - (u / P) % 3) % 3
          refine ⟨t, Nat.mod_lt _ (by norm_num), ?_⟩
          have ht : (2 * c * x * t) % 3 = t % 3 := by
            rw [Nat.mul_mod, h1, one_mul, Nat.mod_mod]
          rw [Nat.add_mod, ht]; dsimp [t]; omega
        · let d := ((a / P) % 3 + 3 - (u / P) % 3) % 3
          let t := (2 * d) % 3
          have ht_lt : t < 3 := Nat.mod_lt _ (by norm_num)
          refine ⟨t, ht_lt, ?_⟩
          have ht : (2 * c * x * t) % 3 = (2 * t) % 3 := by
            rw [Nat.mul_mod, h2, Nat.mod_eq_of_lt ht_lt]
          rw [Nat.add_mod, ht]; dsimp [t, d]; omega
      rcases hex_t with ⟨t, _ht_lt, ht_div⟩
      refine ⟨x + t * P, ?_, ?_⟩
      · have hmod3 : (x + t * P) % 3 = x % 3 := by
          have hP3 : t * P = (t * 3 ^ m) * 3 := by
            dsimp [P]
            rw [Nat.add_comm 1 m, pow_succ]
            ring
          rw [hP3, Nat.add_mul_mod_self_right]
        rw [hmod3]; exact hx3
      · have hP_sq : P * P = 3 ^ m * (3 * P) := by
          rw [← h3P]
          dsimp [P]
          rw [← pow_add, ← pow_add]
          have : (1 + m) + (1 + m) = m + (1 + (m + 1)) := by omega
          rw [this]
        have hexpand :
            c * (x + t * P) ^ 2 = (u + (2 * c * x * t) * P) + (c * t ^ 2 * 3 ^ m) * (3 * P) := by
          calc
            c * (x + t * P) ^ 2 = u + (2 * c * x * t) * P + c * t ^ 2 * (P * P) := by
              dsimp [u]; ring
            _ = (u + (2 * c * x * t) * P) + (c * t ^ 2 * 3 ^ m) * (3 * P) := by
              rw [hP_sq]; ring
        rw [hexpand, Nat.add_mul_mod_self_right]
        refine mod_mul_eq_of_mod_and_div_mod (by norm_num) hP_pos ?_ ?_
        · rw [Nat.add_mul_mod_self_right, hx_mod]
        · rwa [Nat.add_mul_div_right _ _ hP_pos]

/-- Complete `3`-adic surjectivity of `⟨1, 3, 5⟩` across all powers `3^k`. -/
theorem mod_three_pow_surjective_one_three_five (k Q : ℕ) :
    ∃ v₁ v₂ v₃ : ℕ, (v₁ ^ 2 + 3 * v₂ ^ 2 + 5 * v₃ ^ 2) % 3 ^ k = Q % 3 ^ k := by
  cases k with
  | zero => exact ⟨0, 0, 0, by simp [Nat.mod_one]⟩
  | succ m =>
      have h1m : m + 1 = 1 + m := Nat.add_comm m 1
      rw [h1m]
      let M := 3 ^ (1 + m)
      have h3M : 3 ∣ M := ⟨3 ^ m, by dsimp [M]; rw [Nat.add_comm 1 m, pow_succ']⟩
      have hM_ge : 3 ≤ M := by
        have : 3 ^ 1 ≤ 3 ^ (1 + m) := Nat.pow_le_pow_right (by norm_num) (by omega)
        simpa using this
      rcases h3M with ⟨qM, hqM⟩
      have hqM_pos : 1 ≤ qM := by rw [hqM] at hM_ge; omega
      have hQ3 : Q % 3 = 0 ∨ Q % 3 = 1 ∨ Q % 3 = 2 := by omega
      rcases hQ3 with h0 | h1 | h2
      · let a := Q + 2 * M - 5
        rcases exists_weighted_coprime3_sq_mod_three_pow (c := 1) (a := a) (by norm_num)
          (by dsimp [a]; rw [hqM]; omega) m with ⟨v₁, _, hv₁⟩
        simp only [one_mul] at hv₁
        refine ⟨v₁, 0, 1, ?_⟩
        have ha_add : a + 5 = Q + 2 * M := by dsimp [a]; rw [hqM]; omega
        calc
          (v₁ ^ 2 + 3 * 0 ^ 2 + 5 * 1 ^ 2) % M = (v₁ ^ 2 + 5) % M := by ring_nf
          _ = (v₁ ^ 2 % M + 5 % M) % M := Nat.add_mod _ _ _
          _ = (a % M + 5 % M) % M := by rw [hv₁]
          _ = (a + 5) % M := (Nat.add_mod _ _ _).symm
          _ = (Q + 2 * M) % M := by rw [ha_add]
          _ = Q % M := Nat.add_mul_mod_self_right Q 2 M
      · rcases exists_weighted_coprime3_sq_mod_three_pow (c := 1) (a := Q) (by norm_num)
          (by simpa using h1) m with ⟨v₁, _, hv₁⟩
        simp only [one_mul] at hv₁
        exact ⟨v₁, 0, 0, by simpa using hv₁⟩
      · rcases exists_weighted_coprime3_sq_mod_three_pow (c := 5) (a := Q) (by norm_num)
          (by omega) m with ⟨v₃, _, hv₃⟩
        exact ⟨0, 0, v₃, by simpa using hv₃⟩

/-- **Simultaneous `2^a · 3^b` Local Universality of `⟨1, 3, 5⟩`**:
For all exponents `a, b : ℕ` and every integer `Q`, there exist `v₁, v₂, v₃ : ℕ` such that
`(v₁^2 + 3 v₂^2 + 5 v₃^2) % (2^a * 3^b) = Q % (2^a * 3^b)`. -/
theorem mod_two_pow_mul_three_pow_surjective_one_three_five (a b Q : ℕ) :
    ∃ v₁ v₂ v₃ : ℕ,
      (v₁ ^ 2 + 3 * v₂ ^ 2 + 5 * v₃ ^ 2) % (2 ^ a * 3 ^ b) = Q % (2 ^ a * 3 ^ b) := by
  rcases mod_two_pow_surjective_one_three_five a Q with ⟨x₁, x₂, x₃, hx⟩
  rcases mod_three_pow_surjective_one_three_five b Q with ⟨y₁, y₂, y₃, hy⟩
  have hcop : Nat.Coprime (2 ^ a) (3 ^ b) :=
    (Nat.Coprime.pow_left a (Nat.Coprime.pow_right b (by norm_num)))
  let c₁ := Nat.chineseRemainder hcop x₁ y₁
  let c₂ := Nat.chineseRemainder hcop x₂ y₂
  let c₃ := Nat.chineseRemainder hcop x₃ y₃
  refine ⟨c₁.val, c₂.val, c₃.val, ?_⟩
  have hm2 : c₁.val ^ 2 + 3 * c₂.val ^ 2 + 5 * c₃.val ^ 2 ≡ Q [MOD 2 ^ a] := by
    have h1 := c₁.prop.1.pow 2
    have h2 := (c₂.prop.1.pow 2).mul_left 3
    have h3 := (c₃.prop.1.pow 2).mul_left 5
    exact ((h1.add h2).add h3).trans hx
  have hm3 : c₁.val ^ 2 + 3 * c₂.val ^ 2 + 5 * c₃.val ^ 2 ≡ Q [MOD 3 ^ b] := by
    have h1 := c₁.prop.2.pow 2
    have h2 := (c₂.prop.2.pow 2).mul_left 3
    have h3 := (c₃.prop.2.pow 2).mul_left 5
    exact ((h1.add h2).add h3).trans hy
  exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hm2, hm3⟩

private lemma sq_mod_twentyfive_div5 (v : ℕ) :
    (v % 5 = 0 ∧ v ^ 2 % 25 = 0) ∨ v % 5 ≠ 0 := by
  by_cases h0 : v % 5 = 0
  · left
    refine ⟨h0, ?_⟩
    rcases Nat.dvd_of_mod_eq_zero h0 with ⟨q, rfl⟩
    have : (5 * q) ^ 2 = 25 * q ^ 2 := by ring
    omega
  · exact Or.inr h0

/-- **Relocated `p = 5` Local Obstruction for `⟨1, 3, 5⟩`**:
Although `⟨1, 3, 5⟩` is locally universal at both `p = 2` and `p = 3` (and satisfies
`3 ∣ 1^3 + 3^3 + 5^3`), Hilbert reciprocity forces finite-place anisotropy at `p = 5`: no integers
`v₁, v₂, v₃` satisfy `v₁^2 + 3 v₂^2 + 5 v₃^2 ≡ 10` or `15 (mod 25)`. -/
theorem not_one_three_five_mod_twentyfive {Q : ℕ}
    (hQ : Q % 25 = 10 ∨ Q % 25 = 15) :
    ¬ ∃ v₁ v₂ v₃ : ℕ, v₁ ^ 2 + 3 * v₂ ^ 2 + 5 * v₃ ^ 2 = Q := by
  rintro ⟨v₁, v₂, v₃, hv⟩
  have h5_v12 : (v₁ ^ 2 + 3 * v₂ ^ 2) % 5 = 0 := by omega
  have sq5 : ∀ x : ℕ, (x % 5 = 0 ∧ x ^ 2 % 5 = 0) ∨ x ^ 2 % 5 = 1 ∨ x ^ 2 % 5 = 4 := by
    intro x
    have hx : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
    have hsq : x ^ 2 % 5 = (x % 5) ^ 2 % 5 := Nat.pow_mod x 2 5
    rcases hx with h | h | h | h | h
    · left; exact ⟨h, by rw [hsq, h]; norm_num⟩
    · right; left; rw [hsq, h]; norm_num
    · right; right; rw [hsq, h]; norm_num
    · right; right; rw [hsq, h]; norm_num
    · right; left; rw [hsq, h]; norm_num
  have hv1_0 : v₁ % 5 = 0 ∧ v₂ % 5 = 0 := by
    rcases sq5 v₁ with ⟨h10, h1s⟩ | h11 | h14 <;>
      rcases sq5 v₂ with ⟨h20, h2s⟩ | h21 | h24 <;>
      omega
  rcases sq_mod_twentyfive_div5 v₁ with ⟨_, hv1_25⟩ | hne1
  · rcases sq_mod_twentyfive_div5 v₂ with ⟨_, hv2_25⟩ | hne2
    · have hv3_5 : (5 * v₃ ^ 2) % 25 = 0 ∨ (5 * v₃ ^ 2) % 25 = 5 ∨ (5 * v₃ ^ 2) % 25 = 20 := by
        rcases sq5 v₃ with ⟨_, h3s⟩ | h31 | h34
        · left
          rcases Nat.dvd_of_mod_eq_zero h3s with ⟨q, hq⟩
          omega
        · right; left
          have : v₃ ^ 2 = 5 * (v₃ ^ 2 / 5) + 1 := by
            have := Nat.div_add_mod (v₃ ^ 2) 5; omega
          omega
        · right; right
          have : v₃ ^ 2 = 5 * (v₃ ^ 2 / 5) + 4 := by
            have := Nat.div_add_mod (v₃ ^ 2) 5; omega
          omega
      rcases hv3_5 with c | c | c <;> omega
    · exact absurd hv1_0.2 hne2
  · exact absurd hv1_0.1 hne1

/-- `5`-adic Hensel square lifting for `x^2` (`a % 5 = 1`). -/
theorem exists_coprime5_sq_mod_five_pow {a : ℕ} (ha : a % 5 = 1) :
    ∀ m : ℕ, ∃ x : ℕ, x % 5 ≠ 0 ∧ (x ^ 2) % 5 ^ (1 + m) = a % 5 ^ (1 + m)
  | 0 => ⟨1, by norm_num, by simpa using ha.symm⟩
  | m + 1 => by
      rcases exists_coprime5_sq_mod_five_pow ha m with ⟨x, hx5, hx_mod⟩
      let P := 5 ^ (1 + m)
      have hP_pos : 0 < P := Nat.pow_pos (by norm_num)
      have h5P : 5 ^ (1 + (m + 1)) = 5 * P := by
        dsimp [P]
        have hadd : 1 + (m + 1) = (1 + m) + 1 := by omega
        rw [hadd, pow_succ']
      rw [h5P]
      let u := x ^ 2
      change u % P = a % P at hx_mod
      have h2x : (2 * x) % 5 = 1 ∨ (2 * x) % 5 = 2 ∨ (2 * x) % 5 = 3 ∨ (2 * x) % 5 = 4 := by
        omega
      have hex_t : ∃ t < 5, (u / P + 2 * x * t) % 5 = (a / P) % 5 := by
        let d := ((a / P) % 5 + 5 - (u / P) % 5) % 5
        rcases h2x with h1 | h2 | h3 | h4
        · refine ⟨d, Nat.mod_lt _ (by norm_num), ?_⟩
          have ht : (2 * x * d) % 5 = d % 5 := by rw [Nat.mul_mod, h1, one_mul, Nat.mod_mod]
          rw [Nat.add_mod, ht]; dsimp [d]; omega
        · let t := (3 * d) % 5
          have ht_lt : t < 5 := Nat.mod_lt _ (by norm_num)
          refine ⟨t, ht_lt, ?_⟩
          have ht : (2 * x * t) % 5 = (2 * t) % 5 := by
            rw [Nat.mul_mod, h2, Nat.mod_eq_of_lt ht_lt]
          rw [Nat.add_mod, ht]; dsimp [t, d]; omega
        · let t := (2 * d) % 5
          have ht_lt : t < 5 := Nat.mod_lt _ (by norm_num)
          refine ⟨t, ht_lt, ?_⟩
          have ht : (2 * x * t) % 5 = (3 * t) % 5 := by
            rw [Nat.mul_mod, h3, Nat.mod_eq_of_lt ht_lt]
          rw [Nat.add_mod, ht]; dsimp [t, d]; omega
        · let t := (4 * d) % 5
          have ht_lt : t < 5 := Nat.mod_lt _ (by norm_num)
          refine ⟨t, ht_lt, ?_⟩
          have ht : (2 * x * t) % 5 = (4 * t) % 5 := by
            rw [Nat.mul_mod, h4, Nat.mod_eq_of_lt ht_lt]
          rw [Nat.add_mod, ht]; dsimp [t, d]; omega
      rcases hex_t with ⟨t, _, ht_div⟩
      refine ⟨x + t * P, ?_, ?_⟩
      · have hmod5 : (x + t * P) % 5 = x % 5 := by
          have hP5 : t * P = (t * 5 ^ m) * 5 := by
            dsimp [P]
            rw [Nat.add_comm 1 m, pow_succ]
            ring
          rw [hP5, Nat.add_mul_mod_self_right]
        rw [hmod5]; exact hx5
      · have hP_sq : P * P = 5 ^ m * (5 * P) := by
          rw [← h5P]
          dsimp [P]
          rw [← pow_add, ← pow_add]
          have : (1 + m) + (1 + m) = m + (1 + (m + 1)) := by omega
          rw [this]
        have hexpand :
            (x + t * P) ^ 2 = (u + (2 * x * t) * P) + (t ^ 2 * 5 ^ m) * (5 * P) := by
          calc
            (x + t * P) ^ 2 = u + (2 * x * t) * P + t ^ 2 * (P * P) := by dsimp [u]; ring
            _ = (u + (2 * x * t) * P) + (t ^ 2 * 5 ^ m) * (5 * P) := by rw [hP_sq]; ring
        rw [hexpand, Nat.add_mul_mod_self_right]
        refine mod_mul_eq_of_mod_and_div_mod (by norm_num) hP_pos ?_ ?_
        · rw [Nat.add_mul_mod_self_right, hx_mod]
        · rwa [Nat.add_mul_div_right _ _ hP_pos]

/-- **Complementary `5`-Adic Surjectivity of `⟨1, 1, 1⟩` Across All Powers `5^c`**:
At `p = 5` (where `⟨1, 3, 5⟩` fails on `10, 15 mod 25`), `⟨1, 1, 1⟩` is surjective modulo `5^c` for
every `c : ℕ`. -/
theorem mod_five_pow_surjective_one_one_one (c Q : ℕ) :
    ∃ v₁ v₂ v₃ : ℕ, (v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2) % 5 ^ c = Q % 5 ^ c := by
  cases c with
  | zero => exact ⟨0, 0, 0, by simp [Nat.mod_one]⟩
  | succ m =>
      have h1m : m + 1 = 1 + m := Nat.add_comm m 1
      rw [h1m]
      let M := 5 ^ (1 + m)
      have h5M : 5 ∣ M := ⟨5 ^ m, by dsimp [M]; rw [Nat.add_comm 1 m, pow_succ']⟩
      have hM_ge : 5 ≤ M := by
        have : 5 ^ 1 ≤ 5 ^ (1 + m) := Nat.pow_le_pow_right (by norm_num) (by omega)
        simpa using this
      rcases h5M with ⟨qM, hqM⟩
      have hqM_pos : 1 ≤ qM := by rw [hqM] at hM_ge; omega
      have lift : ∀ v₂ v₃ : ℕ, v₂ ^ 2 + v₃ ^ 2 ≤ 2 * M →
          (Q + 2 * M - (v₂ ^ 2 + v₃ ^ 2)) % 5 = 1 →
          ∃ v₁ : ℕ, (v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2) % M = Q % M := by
        intro v₂ v₃ hle h5
        let a := Q + 2 * M - (v₂ ^ 2 + v₃ ^ 2)
        rcases exists_coprime5_sq_mod_five_pow (a := a) h5 m with ⟨v₁, _, hv₁⟩
        refine ⟨v₁, ?_⟩
        have ha_add : a + (v₂ ^ 2 + v₃ ^ 2) = Q + 2 * M := by dsimp [a]; omega
        calc
          (v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2) % M
              = (v₁ ^ 2 + (v₂ ^ 2 + v₃ ^ 2)) % M := by rw [Nat.add_assoc]
          _ = (v₁ ^ 2 % M + (v₂ ^ 2 + v₃ ^ 2) % M) % M := Nat.add_mod _ _ _
          _ = (a % M + (v₂ ^ 2 + v₃ ^ 2) % M) % M := by rw [hv₁]
          _ = (a + (v₂ ^ 2 + v₃ ^ 2)) % M := (Nat.add_mod _ _ _).symm
          _ = (Q + 2 * M) % M := by rw [ha_add]
          _ = Q % M := Nat.add_mul_mod_self_right Q 2 M
      have hQ5 : Q % 5 = 0 ∨ Q % 5 = 1 ∨ Q % 5 = 2 ∨ Q % 5 = 3 ∨ Q % 5 = 4 := by omega
      rcases hQ5 with h0 | h1 | h2 | h3 | h4
      · rcases lift 0 2 (by rw [hqM]; omega) (by rw [hqM]; omega) with ⟨v₁, hv⟩
        exact ⟨v₁, 0, 2, hv⟩
      · rcases lift 0 0 (by rw [hqM]; omega) (by rw [hqM]; omega) with ⟨v₁, hv⟩
        exact ⟨v₁, 0, 0, hv⟩
      · rcases lift 0 1 (by rw [hqM]; omega) (by rw [hqM]; omega) with ⟨v₁, hv⟩
        exact ⟨v₁, 0, 1, hv⟩
      · rcases lift 1 1 (by rw [hqM]; omega) (by rw [hqM]; omega) with ⟨v₁, hv⟩
        exact ⟨v₁, 1, 1, hv⟩
      · rcases lift 2 2 (by rw [hqM]; omega) (by rw [hqM]; omega) with ⟨v₁, hv⟩
        exact ⟨v₁, 2, 2, hv⟩

end TruthMines.WaringAnisotropicLinnikWatson
