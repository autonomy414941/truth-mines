import Mathlib.Algebra.Group.Subgroup.Basic
import TruthMines.DujellaPellianUnicity.Basic

/-!
# Sharp Phase Transition and Obstructions for 3-Prime Smooth Valuation-Direction Lattices

In the 2-prime `q`-adic valuation-direction subgroup approach to Dujella's unicity conjecture for
`k = 2^(A + 1) * p^m` (`yachi/lean-playground#64`, `Lattice.lean`, extending Le–Srinivasan 2023),
every `{2, p}`-smooth element `γ ∈ ℤ[√(k^2 + 1)]` maps to an additive subgroup `S ≤ ℤ^2` containing
the half-period vector `H = (A, m)` (from `(k - 1) + √(k^2 + 1)` of norm `-2 * k`) and full-period
vector `E = (2 * A, 2 * m)` (from `-1 + √(k^2 + 1)` of norm `-k^2`), satisfying the small-norm
descent gap `∀ u ∈ S \ {0, ±H}, 2^A * p^m < wt(u)`. For two primes (`ω(k) = 2`), those subgroup
axioms alone force `v = ±w` for all non-double-square parameters (`¬(Even A ∧ Even m)`).

This module establishes the **exact 3-prime phase transition** for `{2, p, q}`-smooth direction
subgroups `S ≤ ℤ × ℤ × ℤ`:

1. **Positive 3D Lattice Unicity Above `p^3 < 2 * q^n` (`lattice3_unicity_A1_m1`)**:
   For `A = 1, m = 1, n ≥ 1` (`k = 4 * p * q^n`, `K₀ = 2 * p * q^n`) and `3 ≤ p < q` with
   `p^3 < 2 * q^n`, **every** valid smooth direction subgroup `S ≤ ℤ^3` forces `v = w ∨ v = -w`
   across all mixed-sign solution vectors `v, w ∈ S`.
2. **Obstruction 1 — Failure of 3-Prime Valuation-Lattice Unicity Below `p^3 < 2 * q^n`
   (`three_prime_valuation_lattice_obstruction`)**:
   Right below that threshold at `(A, m, n) = (1, 1, 1)` and `(p, q) = (3, 5)` (`k = 60 = 4 * 3 * 5`,
   `K₀ = 30`, non-double-square `¬(Even 1 ∧ Even 1 ∧ Even 1)`, where `2 * q = 10 < 27 = p^3`),
   there exists an explicit valid smooth direction subgroup `S₁ ≤ ℤ^3` containing `H = (1, 1, 1)`
   and `E = (2, 2, 2)` and satisfying the exact small-norm gap `∀ u ∈ S₁ \ {0, ±H}, 30 < wt3 3 5 u`,
   yet simultaneously containing **three pairwise non-collinear** mixed-sign solution vectors
   `v₁ = (0, 2, -2)`, `v₂ = (2, -2, 0)`, and `v₃ = (2, 0, -2) = v₁ + v₂`.
3. **Obstruction 2 — Failure of 3-Split Box-Closure Generation
   (`three_prime_box_closure_obstruction`)**:
   At `(A, m, n) = (1, 2, 1)` and `(p, q) = (3, 5)` (`k = 180 = 4 * 3^2 * 5`, `K₀ = 90`,
   non-double-square), there exists an explicit valid smooth direction subgroup `S₂ ≤ ℤ^3`
   containing `H = (1, 2, 1)`, `E = (2, 4, 2)`, the imprimitive vector `v = (2, -4, 0)`, and the
   primitive vector `w = (2, 2, -2)` (`v ≠ ±w`), such that **no third mixed-sign solution vector**
   exists anywhere in `S₂ ∩ ([-2, 2] × [-4, 4] × [-2, 2])` (`u ∈ S₂ → IsMixedSolVec3 1 2 1 u →
   u ∈ {±v, ±w}`). Thus neither 2-element Pell composition nor 3-split box descent
   (`no_three_splits_coprime_factors`) can eliminate primitive–imprimitive cross-sector pairs from
   smooth valuation directions and small-norm descent alone.
-/

set_option autoImplicit false

namespace TruthMines.DujellaPellianUnicity

/-- Multiplicative `{2, p, q}`-weight of a 3D valuation-direction vector `u ∈ ℤ × ℤ × ℤ`. -/
def wt3 (p q : ℕ) (u : ℤ × ℤ × ℤ) : ℕ :=
  2 ^ u.1.natAbs * p ^ u.2.1.natAbs * q ^ u.2.2.natAbs

/-- A mixed-sign even solution vector in the 3D box `[-2A, 2A] × [-2m, 2m] × [-2n, 2n]`:
all three coordinates are even, bounded by `(2A, 2m, 2n)`, and neither all nonnegative nor all
nonpositive (encoding `not_sq_dvd_sub_or_add` and `not_half_sq_dvd_sub_or_add`, which in particular
excludes `0` and `±(2A, 2m, 2n)`). -/
def IsMixedSolVec3 (A m n : ℕ) (u : ℤ × ℤ × ℤ) : Prop :=
  Even u.1 ∧ Even u.2.1 ∧ Even u.2.2 ∧
  |u.1| ≤ 2 * (A : ℤ) ∧ |u.2.1| ≤ 2 * (m : ℤ) ∧ |u.2.2| ≤ 2 * (n : ℤ) ∧
  ¬ (0 ≤ u.1 ∧ 0 ≤ u.2.1 ∧ 0 ≤ u.2.2) ∧
  ¬ (u.1 ≤ 0 ∧ u.2.1 ≤ 0 ∧ u.2.2 ≤ 0)

/-- Axioms satisfied by the `{2, p, q}`-smooth valuation-direction subgroup `S ≤ ℤ × ℤ × ℤ` of
`ℤ[√(k^2 + 1)]` for `k = 2^(A + 1) * p^m * q^n`: `S` contains the half-period direction
`H = (A, m, n)` (from `(k - 1) + √(k^2 + 1)` of norm `-2 * k`) and full-period direction
`E = (2A, 2m, 2n)` (from `-1 + √(k^2 + 1)` of norm `-k^2`), and every `u ∈ S \ {0, ±H}` has
weight strictly exceeding `K₀ = 2^A * p^m * q^n`. -/
def IsValidSmoothDirectionSubgroup (A m n p q : ℕ) (S : AddSubgroup (ℤ × ℤ × ℤ)) : Prop :=
  ((A : ℤ), (m : ℤ), (n : ℤ)) ∈ S ∧
  (2 * (A : ℤ), 2 * (m : ℤ), 2 * (n : ℤ)) ∈ S ∧
  ∀ u ∈ S,
    u = (0, 0, 0) ∨
    u = ((A : ℤ), (m : ℤ), (n : ℤ)) ∨
    u = (-(A : ℤ), -(m : ℤ), -(n : ℤ)) ∨
    2 ^ A * p ^ m * q ^ n < wt3 p q u

lemma isMixedSolVec3_neg {A m n : ℕ} {u : ℤ × ℤ × ℤ} (h : IsMixedSolVec3 A m n u) :
    IsMixedSolVec3 A m n (-u) := by
  rcases h with ⟨he1, he2, he3, hb1, hb2, hb3, hn1, hn2⟩
  refine ⟨by simpa using he1.neg, by simpa using he2.neg, by simpa using he3.neg,
    by simpa using hb1, by simpa using hb2, by simpa using hb3, ?_, ?_⟩
  · intro ⟨h1, h2, h3⟩
    apply hn2
    simp only [Prod.fst_neg, Prod.snd_neg] at h1 h2 h3
    omega
  · intro ⟨h1, h2, h3⟩
    apply hn1
    simp only [Prod.fst_neg, Prod.snd_neg] at h1 h2 h3
    omega

lemma wt3_add (p q : ℕ) (x y : ℤ × ℤ × ℤ)
    (h1 : (0 ≤ x.1 ∧ 0 ≤ y.1) ∨ (x.1 ≤ 0 ∧ y.1 ≤ 0))
    (h2 : (0 ≤ x.2.1 ∧ 0 ≤ y.2.1) ∨ (x.2.1 ≤ 0 ∧ y.2.1 ≤ 0))
    (h3 : (0 ≤ x.2.2 ∧ 0 ≤ y.2.2) ∨ (x.2.2 ≤ 0 ∧ y.2.2 ≤ 0)) :
    wt3 p q (x + y) = wt3 p q x * wt3 p q y := by
  have e1 : (x + y).1.natAbs = x.1.natAbs + y.1.natAbs := by
    simp only [Prod.fst_add]; omega
  have e2 : (x + y).2.1.natAbs = x.2.1.natAbs + y.2.1.natAbs := by
    simp only [Prod.snd_add, Prod.fst_add]; omega
  have e3 : (x + y).2.2.natAbs = x.2.2.natAbs + y.2.2.natAbs := by
    simp only [Prod.snd_add]; omega
  unfold wt3
  rw [e1, e2, e3, pow_add, pow_add, pow_add]
  ring

lemma wt3_gt_of_valid {A m n p q : ℕ} {S : AddSubgroup (ℤ × ℤ × ℤ)}
    (hS : IsValidSmoothDirectionSubgroup A m n p q S)
    {u : ℤ × ℤ × ℤ} (hu : u ∈ S)
    (h0 : u ≠ (0, 0, 0))
    (hH : u ≠ ((A : ℤ), (m : ℤ), (n : ℤ)))
    (hnH : u ≠ (-(A : ℤ), -(m : ℤ), -(n : ℤ))) :
    2 ^ A * p ^ m * q ^ n < wt3 p q u := by
  rcases hS.2.2 u hu with h | h | h | h
  · exact False.elim (h0 h)
  · exact False.elim (hH h)
  · exact False.elim (hnH h)
  · exact h

private lemma even_abs_le_two {z : ℤ} (he : Even z) (hb : |z| ≤ 2) :
    z = -2 ∨ z = 0 ∨ z = 2 := by
  rcases he with ⟨k, rfl⟩
  have hb' := abs_le.mp hb
  omega

private lemma even_nonpos_abs_le {n : ℕ} {z : ℤ} (he : Even z) (hnp : z ≤ 0)
    (hb : |z| ≤ 2 * (n : ℤ)) :
    ∃ h : ℕ, h ≤ n ∧ z = -2 * (h : ℤ) := by
  rcases he with ⟨k, rfl⟩
  have hb' := abs_le.mp hb
  refine ⟨(-k).toNat, ?_, ?_⟩ <;> omega

private lemma wt3_le_box11 (n p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) {u : ℤ × ℤ × ℤ}
    (h1 : u.1.natAbs ≤ 2) (h2 : u.2.1.natAbs ≤ 2) (h3 : u.2.2.natAbs ≤ 2 * n) :
    wt3 p q u ≤ (2 * p * q ^ n) ^ 2 := by
  have hsq : (2 * p * q ^ n) ^ 2 = 2 ^ 2 * p ^ 2 * q ^ (2 * n) := by
    rw [mul_pow, mul_pow, ← pow_mul, Nat.mul_comm n 2]
  rw [hsq]
  unfold wt3
  exact Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) h1) (Nat.pow_le_pow_right hp h2))
    (Nat.pow_le_pow_right hq h3)

/-! ## Positive 3D Smooth Valuation-Lattice Unicity Above `p^3 < 2 * q^n` -/

/-- **Positive 3-Prime Smooth Valuation-Lattice Unicity Above `p^3 < 2 * q^n`**:
For `A = 1, m = 1, n ≥ 1` and `3 ≤ p < q` with `p^3 < 2 * q^n`, in every valid smooth direction
subgroup `S ≤ ℤ × ℤ × ℤ` (`IsValidSmoothDirectionSubgroup 1 1 n p q S`), any two mixed-sign
solution vectors `v, w ∈ S` satisfy `v = w ∨ v = -w`. -/
theorem lattice3_unicity_A1_m1 {n p q : ℕ}
    (hn : 1 ≤ n) (hp : 3 ≤ p) (hpq : p < q) (hdom : p ^ 3 < 2 * q ^ n)
    (S : AddSubgroup (ℤ × ℤ × ℤ))
    (hS : IsValidSmoothDirectionSubgroup 1 1 n p q S)
    {v w : ℤ × ℤ × ℤ} (hv : v ∈ S) (hw : w ∈ S)
    (hvs : IsMixedSolVec3 1 1 n v) (hws : IsMixedSolVec3 1 1 n w) :
    v = w ∨ v = -w := by
  have hq4 : 4 ≤ q := by omega
  have hp1 : 1 ≤ p := by omega
  have hq1 : 1 ≤ q := by omega
  have h2p_lt : 2 * p < q ^ n := by
    have hp2 : 4 < p * p := by
      have h9 : 9 ≤ p * p := Nat.mul_le_mul hp hp
      omega
    have h4p : 4 * p < p ^ 3 := by
      calc 4 * p = p * 4 := Nat.mul_comm 4 p
        _ < p * (p * p) := Nat.mul_lt_mul_of_pos_left hp2 (by omega)
        _ = p ^ 3 := by ring
    omega
  have h4p2_le : 4 * p ^ 2 ≤ 2 * p * q ^ n := by
    have h1 : 4 * p ^ 2 = (2 * p) * (2 * p) := by ring
    rw [h1]
    exact Nat.mul_le_mul_left (2 * p) (le_of_lt h2p_lt)
  have h16_lt : 16 < 2 * p * q ^ n := by
    have hqn_ge4 : 4 ≤ q ^ n := by
      calc 4 = 4 ^ 1 := by norm_num
        _ ≤ q ^ 1 := Nat.pow_le_pow_left hq4 1
        _ ≤ q ^ n := Nat.pow_le_pow_right hq1 hn
    nlinarith
  let H : ℤ × ℤ × ℤ := (1, 1, (n : ℤ))
  let E : ℤ × ℤ × ℤ := (2, 2, 2 * (n : ℤ))
  have hH_mem : H ∈ S := by simpa [H] using hS.1
  have hE_mem : E ∈ S := by simpa [E] using hS.2.1
  have kill_wt : ∀ u : ℤ × ℤ × ℤ, u ∈ S → u ≠ (0, 0, 0) → u ≠ H → u ≠ -H →
      wt3 p q u ≤ 2 * p * q ^ n → False := by
    intro u hu h0 h1 h2 hle
    have hgt : 2 * p * q ^ n < wt3 p q u := by
      simpa using wt3_gt_of_valid hS hu h0 (by simpa [H] using h1) (by simpa [H] using h2)
    omega
  have kill_H_interior : ∀ (d₁ d₂ : ℤ) (Δ : ℕ),
      1 ≤ Δ → Δ < n →
      (d₁ = -2 ∨ d₁ = 0 ∨ d₁ = 2) →
      (d₂ = -2 ∨ d₂ = 0 ∨ d₂ = 2) →
      (d₁ = -2 ∨ d₂ = -2) →
      (d₁, d₂, -2 * (Δ : ℤ)) ∈ S → False := by
    intro d₁ d₂ Δ hΔ_lo hΔ_hi hd₁ hd₂ hneg hd_mem
    have hn2 : 2 ≤ n := by omega
    let z : ℤ × ℤ × ℤ := H + (d₁, d₂, -2 * (Δ : ℤ))
    have hz_mem : z ∈ S := S.add_mem hH_mem hd_mem
    have hz3_abs : z.2.2.natAbs ≤ n - 2 := by
      change ((n : ℤ) + (-2 * (Δ : ℤ))).natAbs ≤ n - 2; omega
    have hz_ne0 : z ≠ (0, 0, 0) := by
      intro h0
      have := congrArg Prod.fst h0
      dsimp [z, H] at this
      rcases hd₁ with rfl | rfl | rfl <;> omega
    have hz_neH : z ≠ H := by
      intro h1
      have := congrArg (fun x : ℤ × ℤ × ℤ => x.2.2) h1
      dsimp [z, H] at this
      omega
    have hz_nenH : z ≠ -H := by
      intro h2
      have := congrArg (fun x : ℤ × ℤ × ℤ => x.2.2) h2
      dsimp [z, H] at this
      omega
    have hqz_le : q ^ z.2.2.natAbs ≤ q ^ (n - 2) := Nat.pow_le_pow_right hq1 hz3_abs
    have hqn_split : q ^ n = q ^ 2 * q ^ (n - 2) := by
      rw [← pow_add, show 2 + (n - 2) = n by omega]
    apply kill_wt z hz_mem hz_ne0 hz_neH hz_nenH
    have hwt_z : wt3 p q z = 2 ^ ((1 + d₁).natAbs) * p ^ ((1 + d₂).natAbs) * q ^ z.2.2.natAbs := by
      rfl
    rw [hwt_z]
    rcases hd₁ with rfl | rfl | rfl <;> rcases hd₂ with rfl | rfl | rfl
    · norm_num
      calc 2 * p * q ^ z.2.2.natAbs ≤ 2 * p * q ^ (n - 2) := Nat.mul_le_mul_left _ hqz_le
        _ ≤ 2 * p * q ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq1 (by omega))
    · norm_num
      calc 2 * p * q ^ z.2.2.natAbs ≤ 2 * p * q ^ (n - 2) := Nat.mul_le_mul_left _ hqz_le
        _ ≤ 2 * p * q ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq1 (by omega))
    · norm_num
      have hp2_le_q2 : p ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left (le_of_lt hpq) 2
      calc 2 * p ^ 3 * q ^ z.2.2.natAbs
            ≤ 2 * p ^ 3 * q ^ (n - 2) := Nat.mul_le_mul_left _ hqz_le
        _ = 2 * p * (p ^ 2 * q ^ (n - 2)) := by ring
        _ ≤ 2 * p * (q ^ 2 * q ^ (n - 2)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hp2_le_q2)
        _ = 2 * p * q ^ n := by rw [← hqn_split]
    · norm_num
      calc 2 * p * q ^ z.2.2.natAbs ≤ 2 * p * q ^ (n - 2) := Nat.mul_le_mul_left _ hqz_le
        _ ≤ 2 * p * q ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq1 (by omega))
    · exfalso; rcases hneg with h | h <;> omega
    · exfalso; rcases hneg with h | h <;> omega
    · norm_num
      have h4_le_q2 : 4 ≤ q ^ 2 := by nlinarith
      calc 8 * p * q ^ z.2.2.natAbs
            ≤ 8 * p * q ^ (n - 2) := Nat.mul_le_mul_left _ hqz_le
        _ = 2 * p * (4 * q ^ (n - 2)) := by ring
        _ ≤ 2 * p * (q ^ 2 * q ^ (n - 2)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h4_le_q2)
        _ = 2 * p * q ^ n := by rw [← hqn_split]
    · exfalso; rcases hneg with h | h <;> omega
    · exfalso; rcases hneg with h | h <;> omega
  have hno_z0 : ∀ u : ℤ × ℤ × ℤ, u ∈ S → IsMixedSolVec3 1 1 n u → u.2.2 ≠ 0 := by
    intro u hu hus hz0
    rcases hus with ⟨he1, he2, _he3, hb1, hb2, _hb3, hn1, hn2⟩
    have hc1 := even_abs_le_two he1 (by simpa using hb1)
    have hc2 := even_abs_le_two he2 (by simpa using hb2)
    have hu_eq : u = (u.1, u.2.1, 0) := by
      rcases u with ⟨a, b, c⟩; dsimp at hz0; subst hz0; rfl
    have hne0 : u ≠ (0, 0, 0) := by
      intro h0; apply hn1; rw [h0]; exact ⟨le_rfl, le_rfl, le_rfl⟩
    have hneH : u ≠ H := by
      intro h1; have := congrArg (fun x : ℤ × ℤ × ℤ => x.2.2) h1; dsimp [H] at this; omega
    have hnenH : u ≠ -H := by
      intro h2; have := congrArg (fun x : ℤ × ℤ × ℤ => x.2.2) h2; dsimp [H] at this; omega
    apply kill_wt u hu hne0 hneH hnenH
    rw [hu_eq]
    unfold wt3
    have h1a : u.1.natAbs ≤ 2 := by rcases hc1 with h | h | h <;> rw [h] <;> decide
    have h2a : u.2.1.natAbs ≤ 2 := by rcases hc2 with h | h | h <;> rw [h] <;> decide
    calc 2 ^ u.1.natAbs * p ^ u.2.1.natAbs * q ^ (0 : ℤ).natAbs
          = 2 ^ u.1.natAbs * p ^ u.2.1.natAbs := by simp
      _ ≤ 2 ^ 2 * p ^ 2 :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) h1a) (Nat.pow_le_pow_right hp1 h2a)
      _ = 4 * p ^ 2 := by ring
      _ ≤ 2 * p * q ^ n := h4p2_le
  have classify_neg : ∀ u : ℤ × ℤ × ℤ, u ∈ S → IsMixedSolVec3 1 1 n u → u.2.2 < 0 →
      (u.1 = 0 ∨ u.1 = 2) ∧ (u.2.1 = 0 ∨ u.2.1 = 2) ∧
        ∃ h : ℕ, 1 ≤ h ∧ h ≤ n ∧ u.2.2 = -2 * (h : ℤ) := by
    intro u hu hus hlt0
    rcases hus with ⟨he1, he2, he3, hb1, hb2, hb3, hn1, hn2⟩
    have hc1 := even_abs_le_two he1 (by simpa using hb1)
    have hc2 := even_abs_le_two he2 (by simpa using hb2)
    rcases even_nonpos_abs_le he3 (le_of_lt hlt0) hb3 with ⟨h, hh_le, hu3⟩
    have hh_ge1 : 1 ≤ h := by omega
    have hu_eta : u = (u.1, u.2.1, -2 * (h : ℤ)) := by
      rcases u with ⟨a, b, c⟩; dsimp at hu3 ⊢; rw [hu3]
    have h1_nonneg : u.1 = 0 ∨ u.1 = 2 := by
      rcases hc1 with h1 | h1 | h1
      · exfalso
        rcases hc2 with h2 | h2 | h2
        · -- (-2, -2, -2h): if h = n then all <= 0; if h < n then kill_H_interior
          rcases eq_or_lt_of_le hh_le with rfl | hh_lt
          · exact hn2 ⟨by omega, by omega, by omega⟩
          · have hu_v : (-2, -2, -2 * (h : ℤ)) = u := by rw [hu_eta, h1, h2]
            exact kill_H_interior (-2) (-2) h hh_ge1 hh_lt (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
              (hu_v ▸ hu)
        · -- (-2, 0, -2h): H + u = (-1, 1, n - 2h) has weight <= 2 * p * q^n
          let z : ℤ × ℤ × ℤ := H + u
          have hz_mem : z ∈ S := S.add_mem hH_mem hu
          have hz3_le : z.2.2.natAbs ≤ n := by
            change ((n : ℤ) + u.2.2).natAbs ≤ n; rw [hu3]; omega
          have hz_ne0 : z ≠ (0, 0, 0) := by
            intro hc; have := congrArg Prod.fst hc; dsimp [z, H] at this; omega
          have hz_neH : z ≠ H := by
            intro hc; have := congrArg Prod.fst hc; dsimp [z, H] at this; omega
          have hz_nenH : z ≠ -H := by
            intro hc; have := congrArg (fun x : ℤ × ℤ × ℤ => x.2.1) hc; dsimp [z, H] at this; omega
          apply kill_wt z hz_mem hz_ne0 hz_neH hz_nenH
          have hwt : wt3 p q z = 2 * p * q ^ z.2.2.natAbs := by
            unfold wt3; dsimp [z, H]; rw [h1, h2]; norm_num
          rw [hwt]
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq1 hz3_le)
        · -- (-2, 2, -2h): if h = n then E + u = (0, 4, 0); if h < n then kill_H_interior
          rcases eq_or_lt_of_le hh_le with rfl | hh_lt
          · let z : ℤ × ℤ × ℤ := E + u
            have hz_mem : z ∈ S := S.add_mem hE_mem hu
            have hz_eq : z = (0, 4, 0) := by
              dsimp [z, E]; rw [hu_eta, h1, h2]
              exact Prod.ext (by simp) (Prod.ext (by simp) (by simp))
            apply kill_wt z hz_mem (by rw [hz_eq]; decide)
              (by intro hc; rw [hz_eq] at hc; have := congrArg Prod.fst hc; dsimp [H] at this; omega)
              (by intro hc; rw [hz_eq] at hc; have := congrArg Prod.fst hc; dsimp [H] at this; omega)
            rw [hz_eq]
            unfold wt3
            have hp4_lt : p ^ 4 < 2 * p * q ^ h := by
              have : p ^ 4 = p * p ^ 3 := by ring
              have : 2 * p * q ^ h = p * (2 * q ^ h) := by ring
              nlinarith
            simpa using le_of_lt hp4_lt
          · have hu_v : (-2, 2, -2 * (h : ℤ)) = u := by rw [hu_eta, h1, h2]
            exact kill_H_interior (-2) 2 h hh_ge1 hh_lt (Or.inl rfl) (Or.inr (Or.inr rfl))
              (Or.inl rfl) (hu_v ▸ hu)
      · exact Or.inl h1
      · exact Or.inr h1
    have h2_nonneg : u.2.1 = 0 ∨ u.2.1 = 2 := by
      rcases hc2 with h2 | h2 | h2
      · exfalso
        rcases h1_nonneg with h1 | h1
        · -- (0, -2, -2h): H + u = (1, -1, n - 2h)
          let z : ℤ × ℤ × ℤ := H + u
          have hz_mem : z ∈ S := S.add_mem hH_mem hu
          have hz3_le : z.2.2.natAbs ≤ n := by
            change ((n : ℤ) + u.2.2).natAbs ≤ n; rw [hu3]; omega
          have hz_ne0 : z ≠ (0, 0, 0) := by
            intro hc; have := congrArg Prod.fst hc; dsimp [z, H] at this; omega
          have hz_neH : z ≠ H := by
            intro hc; have := congrArg (fun x : ℤ × ℤ × ℤ => x.2.1) hc; dsimp [z, H] at this; omega
          have hz_nenH : z ≠ -H := by
            intro hc; have := congrArg Prod.fst hc; dsimp [z, H] at this; omega
          apply kill_wt z hz_mem hz_ne0 hz_neH hz_nenH
          have hwt : wt3 p q z = 2 * p * q ^ z.2.2.natAbs := by
            unfold wt3; dsimp [z, H]; rw [h1, h2]; norm_num
          rw [hwt]
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq1 hz3_le)
        · -- (2, -2, -2h): if h = n then E + u = (4, 0, 0); if h < n then kill_H_interior
          rcases eq_or_lt_of_le hh_le with rfl | hh_lt
          · let z : ℤ × ℤ × ℤ := E + u
            have hz_mem : z ∈ S := S.add_mem hE_mem hu
            have hz_eq : z = (4, 0, 0) := by
              dsimp [z, E]; rw [hu_eta, h1, h2]
              exact Prod.ext (by simp) (Prod.ext (by simp) (by simp))
            apply kill_wt z hz_mem (by rw [hz_eq]; decide)
              (by intro hc; rw [hz_eq] at hc; have := congrArg Prod.fst hc; dsimp [H] at this; omega)
              (by intro hc; rw [hz_eq] at hc; have := congrArg Prod.fst hc; dsimp [H] at this; omega)
            rw [hz_eq]
            unfold wt3
            simpa using le_of_lt h16_lt
          · have hu_v : (2, -2, -2 * (h : ℤ)) = u := by rw [hu_eta, h1, h2]
            exact kill_H_interior 2 (-2) h hh_ge1 hh_lt (Or.inr (Or.inr rfl)) (Or.inl rfl)
              (Or.inr rfl) (hu_v ▸ hu)
      · exact Or.inl h2
      · exact Or.inr h2
    exact ⟨h1_nonneg, h2_nonneg, h, hh_ge1, hh_le, hu3⟩
  have same_neg_eq_le : ∀ a b : ℤ × ℤ × ℤ, a ∈ S → b ∈ S →
      IsMixedSolVec3 1 1 n a → IsMixedSolVec3 1 1 n b →
      a.2.2 < 0 → b.2.2 < 0 → b.2.2 ≤ a.2.2 → a = b := by
    intro a b ha hb has hbs ha3 hb3 hba3
    rcases classify_neg a ha has ha3 with ⟨ha1, ha2, h₁, hh₁_lo, hh₁_hi, ha3_eq⟩
    rcases classify_neg b hb hbs hb3 with ⟨hb1, hb2, h₂, hh₂_lo, hh₂_hi, hb3_eq⟩
    have hh_le : h₁ ≤ h₂ := by omega
    by_contra hne
    let d : ℤ × ℤ × ℤ := b - a
    have hd_mem : d ∈ S := S.sub_mem hb ha
    have hd_ne0 : d ≠ (0, 0, 0) := sub_ne_zero.mpr (Ne.symm hne)
    have hd1_even : d.1 = -2 ∨ d.1 = 0 ∨ d.1 = 2 := by
      dsimp [d]; rcases ha1 with h1 | h1 <;> rcases hb1 with h2 | h2 <;> omega
    have hd2_even : d.2.1 = -2 ∨ d.2.1 = 0 ∨ d.2.1 = 2 := by
      dsimp [d]; rcases ha2 with h1 | h1 <;> rcases hb2 with h2 | h2 <;> omega
    have hd_neH : d ≠ H := by
      intro hc; have := congrArg Prod.fst hc; dsimp [H] at this
      rcases hd1_even with h | h | h <;> omega
    have hd_nenH : d ≠ -H := by
      intro hc; have := congrArg Prod.fst hc; dsimp [H] at this
      rcases hd1_even with h | h | h <;> omega
    by_cases hdom_ab : a.1 ≤ b.1 ∧ a.2.1 ≤ b.2.1
    · have ha_ne0 : a ≠ (0, 0, 0) := by intro hc; rw [hc] at ha3; norm_num at ha3
      have ha_neH : a ≠ H := by
        intro hc; have := congrArg (fun x : ℤ × ℤ × ℤ => x.2.2) hc; dsimp [H] at this; omega
      have ha_nenH : a ≠ -H := by
        intro hc; have := congrArg Prod.fst hc; dsimp [H] at this
        rcases ha1 with h | h <;> omega
      have hwa : 2 * p * q ^ n < wt3 p q a := by
        by_contra hle; exact kill_wt a ha ha_ne0 ha_neH ha_nenH (by omega)
      have hwd : 2 * p * q ^ n < wt3 p q d := by
        by_contra hle; exact kill_wt d hd_mem hd_ne0 hd_neH hd_nenH (by omega)
      have hadd_eq : a + d = b := by dsimp [d]; abel
      have hmul_wt : wt3 p q b = wt3 p q a * wt3 p q d := by
        rw [← hadd_eq]
        apply wt3_add p q a d
        · left; dsimp [d]; rcases ha1 with h | h <;> omega
        · left; dsimp [d]; rcases ha2 with h | h <;> omega
        · right; dsimp [d]; omega
      have hwb_le : wt3 p q b ≤ (2 * p * q ^ n) ^ 2 := by
        apply wt3_le_box11 n p q hp1 hq1
        · rcases hb1 with h | h <;> rw [h] <;> decide
        · rcases hb2 with h | h <;> rw [h] <;> decide
        · rw [hb3_eq]; omega
      have hgt_sq : (2 * p * q ^ n) ^ 2 < wt3 p q a * wt3 p q d := by
        rw [sq]
        exact Nat.mul_lt_mul'' hwa hwd
      omega
    · have hneg_d : d.1 = -2 ∨ d.2.1 = -2 := by
        dsimp [d]
        rcases ha1 with h1 | h1 <;> rcases hb1 with h2 | h2 <;>
          rcases ha2 with h3 | h3 <;> rcases hb2 with h4 | h4 <;> omega
      rcases eq_or_lt_of_le hh_le with h_eq | h_lt
      · have hd3_0 : d.2.2 = 0 := by dsimp [d]; omega
        apply kill_wt d hd_mem hd_ne0 hd_neH hd_nenH
        have hd_eta : d = (d.1, d.2.1, 0) := by
          rcases d with ⟨x1, x2, x3⟩; dsimp at hd3_0; subst hd3_0; rfl
        rw [hd_eta]
        unfold wt3
        have h1a : d.1.natAbs ≤ 2 := by rcases hd1_even with h | h | h <;> rw [h] <;> decide
        have h2a : d.2.1.natAbs ≤ 2 := by rcases hd2_even with h | h | h <;> rw [h] <;> decide
        calc 2 ^ d.1.natAbs * p ^ d.2.1.natAbs * q ^ (0 : ℤ).natAbs
              = 2 ^ d.1.natAbs * p ^ d.2.1.natAbs := by simp
          _ ≤ 2 ^ 2 * p ^ 2 :=
              Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) h1a)
                (Nat.pow_le_pow_right hp1 h2a)
          _ = 4 * p ^ 2 := by ring
          _ ≤ 2 * p * q ^ n := h4p2_le
      · let Δ : ℕ := h₂ - h₁
        have hΔ_lo : 1 ≤ Δ := by dsimp [Δ]; omega
        have hΔ_hi : Δ < n := by dsimp [Δ]; omega
        have hd_eta : (d.1, d.2.1, -2 * (Δ : ℤ)) = d := by
          have hx3 : d.2.2 = -2 * (Δ : ℤ) := by
            dsimp [d, Δ]; rw [ha3_eq, hb3_eq]; omega
          exact Prod.ext rfl (Prod.ext rfl hx3.symm)
        exact kill_H_interior d.1 d.2.1 Δ hΔ_lo hΔ_hi hd1_even hd2_even hneg_d
          (hd_eta ▸ hd_mem)
  have same_neg_eq : ∀ a b : ℤ × ℤ × ℤ, a ∈ S → b ∈ S →
      IsMixedSolVec3 1 1 n a → IsMixedSolVec3 1 1 n b →
      a.2.2 < 0 → b.2.2 < 0 → a = b := by
    intro a b ha hb has hbs ha3 hb3
    rcases le_total b.2.2 a.2.2 with hle | hle
    · exact same_neg_eq_le a b ha hb has hbs ha3 hb3 hle
    · exact (same_neg_eq_le b a hb ha hbs has hb3 ha3 hle).symm
  have hv3_ne := hno_z0 v hv hvs
  have hw3_ne := hno_z0 w hw hws
  rcases lt_or_gt_of_ne hv3_ne with hv3 | hv3 <;> rcases lt_or_gt_of_ne hw3_ne with hw3 | hw3
  · exact Or.inl (same_neg_eq v w hv hw hvs hws hv3 hw3)
  · right
    have h := same_neg_eq v (-w) hv (S.neg_mem hw) hvs (isMixedSolVec3_neg hws) hv3
      (by simp only [Prod.snd_neg]; omega)
    exact h
  · right
    have h := same_neg_eq (-v) w (S.neg_mem hv) hw (isMixedSolVec3_neg hvs) hws
      (by simp only [Prod.snd_neg]; omega) hw3
    rw [← h]; simp
  · left
    have h := same_neg_eq (-v) (-w) (S.neg_mem hv) (S.neg_mem hw)
      (isMixedSolVec3_neg hvs) (isMixedSolVec3_neg hws)
      (by simp only [Prod.snd_neg]; omega) (by simp only [Prod.snd_neg]; omega)
    simpa using h

private lemma mul3_ge {a b c x y z : ℕ} (h1 : a ≤ x) (h2 : b ≤ y) (h3 : c ≤ z) :
    a * b * c ≤ x * y * z :=
  Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3

/-! ## Machine-Checked Obstructions to 3-Prime Smooth Valuation-Lattice and Box-Closure Methods -/

/-- Explicit valid `{2, 3, 5}`-smooth direction subgroup at `(A, m, n) = (1, 1, 1)` (`k = 60`,
`K₀ = 30`), generated by `H = (1, 1, 1)`, `v₁ = (0, 2, -2)`, and `v₂ = (2, -2, 0)`. -/
def obstructionSubgroup60 : AddSubgroup (ℤ × ℤ × ℤ) where
  carrier := {u | (2 : ℤ) ∣ (u.1 - u.2.1) ∧ (2 : ℤ) ∣ (u.2.1 - u.2.2) ∧
    (3 : ℤ) ∣ (u.1 + u.2.1 + u.2.2)}
  zero_mem' := ⟨⟨0, by simp⟩, ⟨0, by simp⟩, ⟨0, by simp⟩⟩
  add_mem' := by
    rintro a b ⟨⟨q1, hq1⟩, ⟨q2, hq2⟩, ⟨q3, hq3⟩⟩ ⟨⟨r1, hr1⟩, ⟨r2, hr2⟩, ⟨r3, hr3⟩⟩
    refine ⟨⟨q1 + r1, ?_⟩, ⟨q2 + r2, ?_⟩, ⟨q3 + r3, ?_⟩⟩
    · simp only [Prod.fst_add, Prod.snd_add]; linarith
    · simp only [Prod.snd_add, Prod.fst_add]; linarith
    · simp only [Prod.fst_add, Prod.snd_add]; linarith
  neg_mem' := by
    rintro a ⟨⟨q1, hq1⟩, ⟨q2, hq2⟩, ⟨q3, hq3⟩⟩
    refine ⟨⟨-q1, ?_⟩, ⟨-q2, ?_⟩, ⟨-q3, ?_⟩⟩
    · simp only [Prod.fst_neg, Prod.snd_neg]; linarith
    · simp only [Prod.snd_neg, Prod.fst_neg]; linarith
    · simp only [Prod.fst_neg, Prod.snd_neg]; linarith

/-- **Obstruction 1 — Failure of 3-Prime Smooth Valuation-Lattice Unicity Below `p^3 < 2 * q^n`**:
At `(A, m, n) = (1, 1, 1)` and `(p, q) = (3, 5)` (`k = 60 = 4 * 3 * 5`, `K₀ = 30`, non-double-square
`¬(Even 1 ∧ Even 1 ∧ Even 1)`, where `2 * q^n = 10 < 27 = p^3`), `obstructionSubgroup60` satisfies
all smooth direction-lattice and small-norm descent axioms
(`IsValidSmoothDirectionSubgroup 1 1 1 3 5`), yet contains **three pairwise non-collinear**
mixed-sign solution vectors `v₁ = (0, 2, -2)`, `v₂ = (2, -2, 0)`, and `v₃ = (2, 0, -2) = v₁ + v₂`. -/
theorem three_prime_valuation_lattice_obstruction :
    ¬ (Even (1 : ℕ) ∧ Even (1 : ℕ) ∧ Even (1 : ℕ)) ∧
    IsValidSmoothDirectionSubgroup 1 1 1 3 5 obstructionSubgroup60 ∧
    ∃ v₁ v₂ v₃ : ℤ × ℤ × ℤ,
      v₁ ∈ obstructionSubgroup60 ∧
      v₂ ∈ obstructionSubgroup60 ∧
      v₃ ∈ obstructionSubgroup60 ∧
      IsMixedSolVec3 1 1 1 v₁ ∧
      IsMixedSolVec3 1 1 1 v₂ ∧
      IsMixedSolVec3 1 1 1 v₃ ∧
      v₁ + v₂ = v₃ ∧
      v₁ ≠ v₂ ∧ v₁ ≠ -v₂ ∧ v₁ ≠ v₃ ∧ v₁ ≠ -v₃ ∧ v₂ ≠ v₃ ∧ v₂ ≠ -v₃ := by
  refine ⟨by decide, ?_, ?_⟩
  · refine ⟨⟨⟨0, by ring⟩, ⟨0, by ring⟩, ⟨1, by ring⟩⟩,
      ⟨⟨0, by ring⟩, ⟨0, by ring⟩, ⟨2, by ring⟩⟩, ?_⟩
    rintro ⟨u₁, u₂, u₃⟩ ⟨⟨d1, hd1⟩, ⟨d2, hd2⟩, ⟨d3, hd3⟩⟩
    dsimp only at hd1 hd2 hd3
    rcases Int.even_or_odd u₃ with ⟨k₃, hk₃⟩ | ⟨k₃, hk₃⟩
    · have hk₂ : u₂ = 2 * (k₃ + d2) := by omega
      have hk₁ : u₁ = 2 * (k₃ + d2 + d1) := by omega
      by_cases h0 : u₁ = 0 ∧ u₂ = 0 ∧ u₃ = 0
      · left; rcases h0 with ⟨rfl, rfl, rfl⟩; rfl
      · right; right; right
        unfold wt3; dsimp only
        by_cases htwo : (u₁ ≠ 0 ∧ u₂ ≠ 0) ∨ (u₁ ≠ 0 ∧ u₃ ≠ 0) ∨ (u₂ ≠ 0 ∧ u₃ ≠ 0)
        · rcases htwo with ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h2, h3⟩
          · have ha1 : 2 ≤ u₁.natAbs := by omega
            have ha2 : 2 ≤ u₂.natAbs := by omega
            have p1 : 4 ≤ 2 ^ u₁.natAbs := Nat.pow_le_pow_right (by decide : 0 < 2) ha1
            have p2 : 9 ≤ 3 ^ u₂.natAbs := Nat.pow_le_pow_right (by decide : 0 < 3) ha2
            have p3 : 1 ≤ 5 ^ u₃.natAbs := Nat.one_le_pow _ 5 (by norm_num)
            have := mul3_ge p1 p2 p3; omega
          · have ha1 : 2 ≤ u₁.natAbs := by omega
            have ha3 : 2 ≤ u₃.natAbs := by omega
            have p1 : 4 ≤ 2 ^ u₁.natAbs := Nat.pow_le_pow_right (by decide : 0 < 2) ha1
            have p2 : 1 ≤ 3 ^ u₂.natAbs := Nat.one_le_pow _ 3 (by norm_num)
            have p3 : 25 ≤ 5 ^ u₃.natAbs := Nat.pow_le_pow_right (by decide : 0 < 5) ha3
            have := mul3_ge p1 p2 p3; omega
          · have ha2 : 2 ≤ u₂.natAbs := by omega
            have ha3 : 2 ≤ u₃.natAbs := by omega
            have p1 : 1 ≤ 2 ^ u₁.natAbs := Nat.one_le_pow _ 2 (by norm_num)
            have p2 : 9 ≤ 3 ^ u₂.natAbs := Nat.pow_le_pow_right (by decide : 0 < 3) ha2
            have p3 : 25 ≤ 5 ^ u₃.natAbs := Nat.pow_le_pow_right (by decide : 0 < 5) ha3
            have := mul3_ge p1 p2 p3; omega
        · have hone : (u₁ ≠ 0 ∧ u₂ = 0 ∧ u₃ = 0) ∨ (u₁ = 0 ∧ u₂ ≠ 0 ∧ u₃ = 0) ∨
              (u₁ = 0 ∧ u₂ = 0 ∧ u₃ ≠ 0) := by omega
          rcases hone with ⟨h1, rfl, rfl⟩ | ⟨rfl, h2, rfl⟩ | ⟨rfl, rfl, h3⟩
          · have ha1 : 6 ≤ u₁.natAbs := by omega
            have p1 : 64 ≤ 2 ^ u₁.natAbs := Nat.pow_le_pow_right (by decide : 0 < 2) ha1
            simp only [Int.natAbs_zero, pow_zero, mul_one]; omega
          · have ha2 : 6 ≤ u₂.natAbs := by omega
            have p2 : 729 ≤ 3 ^ u₂.natAbs := Nat.pow_le_pow_right (by decide : 0 < 3) ha2
            simp only [Int.natAbs_zero, pow_zero, one_mul, mul_one]; omega
          · have ha3 : 6 ≤ u₃.natAbs := by omega
            have p3 : 15625 ≤ 5 ^ u₃.natAbs := Nat.pow_le_pow_right (by decide : 0 < 5) ha3
            simp only [Int.natAbs_zero, pow_zero, one_mul]; omega
    · have hk₂ : u₂ = 2 * (k₃ + d2) + 1 := by omega
      have hk₁ : u₁ = 2 * (k₃ + d2 + d1) + 1 := by omega
      by_cases hunit : u₁.natAbs ≤ 1 ∧ u₂.natAbs ≤ 1 ∧ u₃.natAbs ≤ 1
      · have hu1_pm : u₁ = 1 ∨ u₁ = -1 := by omega
        have hu2_pm : u₂ = 1 ∨ u₂ = -1 := by omega
        have hu3_pm : u₃ = 1 ∨ u₃ = -1 := by omega
        have hcases : (u₁ = 1 ∧ u₂ = 1 ∧ u₃ = 1) ∨ (u₁ = -1 ∧ u₂ = -1 ∧ u₃ = -1) := by
          rcases hu1_pm with rfl | rfl <;> rcases hu2_pm with rfl | rfl <;>
            rcases hu3_pm with rfl | rfl <;> first | decide | (exfalso; omega)
        rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · right; left; rfl
        · right; right; left; rfl
      · right; right; right
        unfold wt3; dsimp only
        have ha1 : 1 ≤ u₁.natAbs := by omega
        have ha2 : 1 ≤ u₂.natAbs := by omega
        have ha3 : 1 ≤ u₃.natAbs := by omega
        have hbig : 3 ≤ u₁.natAbs ∨ 3 ≤ u₂.natAbs ∨ 3 ≤ u₃.natAbs := by omega
        rcases hbig with hb1 | hb2 | hb3
        · have p1 : 8 ≤ 2 ^ u₁.natAbs := Nat.pow_le_pow_right (by decide : 0 < 2) hb1
          have p2 : 3 ≤ 3 ^ u₂.natAbs := Nat.pow_le_pow_right (by decide : 0 < 3) ha2
          have p3 : 5 ≤ 5 ^ u₃.natAbs := Nat.pow_le_pow_right (by decide : 0 < 5) ha3
          have := mul3_ge p1 p2 p3; omega
        · have p1 : 2 ≤ 2 ^ u₁.natAbs := Nat.pow_le_pow_right (by decide : 0 < 2) ha1
          have p2 : 27 ≤ 3 ^ u₂.natAbs := Nat.pow_le_pow_right (by decide : 0 < 3) hb2
          have p3 : 5 ≤ 5 ^ u₃.natAbs := Nat.pow_le_pow_right (by decide : 0 < 5) ha3
          have := mul3_ge p1 p2 p3; omega
        · have p1 : 2 ≤ 2 ^ u₁.natAbs := Nat.pow_le_pow_right (by decide : 0 < 2) ha1
          have p2 : 3 ≤ 3 ^ u₂.natAbs := Nat.pow_le_pow_right (by decide : 0 < 3) ha2
          have p3 : 125 ≤ 5 ^ u₃.natAbs := Nat.pow_le_pow_right (by decide : 0 < 5) hb3
          have := mul3_ge p1 p2 p3; omega
  · refine ⟨(0, 2, -2), (2, -2, 0), (2, 0, -2),
      ⟨⟨-1, by ring⟩, ⟨2, by ring⟩, ⟨0, by ring⟩⟩,
      ⟨⟨2, by ring⟩, ⟨-1, by ring⟩, ⟨0, by ring⟩⟩,
      ⟨⟨1, by ring⟩, ⟨1, by ring⟩, ⟨0, by ring⟩⟩,
      ?_, ?_, ?_, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    · refine ⟨⟨0, by ring⟩, ⟨1, by ring⟩, ⟨-1, by ring⟩, ?_, ?_, ?_, by decide, by decide⟩ <;>
        norm_num
    · refine ⟨⟨1, by ring⟩, ⟨-1, by ring⟩, ⟨0, by ring⟩, ?_, ?_, ?_, by decide, by decide⟩ <;>
        norm_num
    · refine ⟨⟨1, by ring⟩, ⟨0, by ring⟩, ⟨-1, by ring⟩, ?_, ?_, ?_, by decide, by decide⟩ <;>
        norm_num

/-- Explicit valid `{2, 3, 5}`-smooth direction subgroup at `(A, m, n) = (1, 2, 1)` (`k = 180`,
`K₀ = 90`), generated by `H = (1, 2, 1)`, `v = (2, -4, 0)`, and `w = (2, 2, -2)`. -/
def obstructionSubgroup180 : AddSubgroup (ℤ × ℤ × ℤ) where
  carrier := {u | (2 : ℤ) ∣ (u.1 - u.2.2) ∧ (2 : ℤ) ∣ u.2.1 ∧
    (14 : ℤ) ∣ (2 * u.1 + u.2.1 - 4 * u.2.2)}
  zero_mem' := ⟨⟨0, by simp⟩, ⟨0, by simp⟩, ⟨0, by simp⟩⟩
  add_mem' := by
    rintro a b ⟨⟨q1, hq1⟩, ⟨q2, hq2⟩, ⟨q3, hq3⟩⟩ ⟨⟨r1, hr1⟩, ⟨r2, hr2⟩, ⟨r3, hr3⟩⟩
    refine ⟨⟨q1 + r1, ?_⟩, ⟨q2 + r2, ?_⟩, ⟨q3 + r3, ?_⟩⟩
    · simp only [Prod.fst_add, Prod.snd_add]; linarith
    · simp only [Prod.snd_add, Prod.fst_add]; linarith
    · simp only [Prod.fst_add, Prod.snd_add]; linarith
  neg_mem' := by
    rintro a ⟨⟨q1, hq1⟩, ⟨q2, hq2⟩, ⟨q3, hq3⟩⟩
    refine ⟨⟨-q1, ?_⟩, ⟨-q2, ?_⟩, ⟨-q3, ?_⟩⟩
    · simp only [Prod.fst_neg, Prod.snd_neg]; linarith
    · simp only [Prod.snd_neg, Prod.fst_neg]; linarith
    · simp only [Prod.fst_neg, Prod.snd_neg]; linarith

/-- **Obstruction 2 — Failure of 3-Split Box-Closure Generation**:
At `(A, m, n) = (1, 2, 1)` and `(p, q) = (3, 5)` (`k = 180 = 4 * 3^2 * 5`, `K₀ = 90`,
non-double-square `¬(Even 1 ∧ Even 2 ∧ Even 1)`), `obstructionSubgroup180` satisfies
`IsValidSmoothDirectionSubgroup 1 2 1 3 5`, contains the imprimitive vector `v = (2, -4, 0)` and
primitive vector `w = (2, 2, -2)` (`v ≠ ±w`), and contains **no third mixed-sign solution vector**
anywhere in the box `[-2, 2] × [-4, 4] × [-2, 2]`. -/
theorem three_prime_box_closure_obstruction :
    ¬ (Even (1 : ℕ) ∧ Even (2 : ℕ) ∧ Even (1 : ℕ)) ∧
    IsValidSmoothDirectionSubgroup 1 2 1 3 5 obstructionSubgroup180 ∧
    (2, -4, (0 : ℤ)) ∈ obstructionSubgroup180 ∧
    (2, 2, (-2 : ℤ)) ∈ obstructionSubgroup180 ∧
    IsMixedSolVec3 1 2 1 (2, -4, 0) ∧
    IsMixedSolVec3 1 2 1 (2, 2, -2) ∧
    (((2 : ℤ), (-4 : ℤ), (0 : ℤ)) ≠ ((2 : ℤ), (2 : ℤ), (-2 : ℤ))) ∧
    (((2 : ℤ), (-4 : ℤ), (0 : ℤ)) ≠ -((2 : ℤ), (2 : ℤ), (-2 : ℤ))) ∧
    ∀ u ∈ obstructionSubgroup180, IsMixedSolVec3 1 2 1 u →
      u = (2, -4, 0) ∨ u = (-2, 4, 0) ∨ u = (2, 2, -2) ∨ u = (-2, -2, 2) := by
  refine ⟨by decide, ?_,
    ⟨⟨1, by ring⟩, ⟨-2, by ring⟩, ⟨0, by ring⟩⟩,
    ⟨⟨2, by ring⟩, ⟨1, by ring⟩, ⟨1, by ring⟩⟩,
    ?_, ?_, by decide, by decide, ?_⟩
  · refine ⟨⟨⟨0, by ring⟩, ⟨1, by ring⟩, ⟨0, by ring⟩⟩,
      ⟨⟨0, by ring⟩, ⟨2, by ring⟩, ⟨0, by ring⟩⟩, ?_⟩
    rintro ⟨u₁, u₂, u₃⟩ ⟨⟨d1, hd1⟩, ⟨d2, hd2⟩, ⟨d3, hd3⟩⟩
    dsimp only at hd1 hd2 hd3
    by_cases hb3 : 3 ≤ u₃.natAbs
    · right; right; right
      unfold wt3; dsimp only
      have p1 : 1 ≤ 2 ^ u₁.natAbs := Nat.one_le_pow _ 2 (by norm_num)
      have p2 : 1 ≤ 3 ^ u₂.natAbs := Nat.one_le_pow _ 3 (by norm_num)
      have p3 : 125 ≤ 5 ^ u₃.natAbs := Nat.pow_le_pow_right (by decide : 0 < 5) hb3
      have := mul3_ge p1 p2 p3; omega
    by_cases hb2 : 5 ≤ u₂.natAbs
    · right; right; right
      unfold wt3; dsimp only
      have p1 : 1 ≤ 2 ^ u₁.natAbs := Nat.one_le_pow _ 2 (by norm_num)
      have p2 : 243 ≤ 3 ^ u₂.natAbs := Nat.pow_le_pow_right (by decide : 0 < 3) hb2
      have p3 : 1 ≤ 5 ^ u₃.natAbs := Nat.one_le_pow _ 5 (by norm_num)
      have := mul3_ge p1 p2 p3; omega
    by_cases hb1 : 7 ≤ u₁.natAbs
    · right; right; right
      unfold wt3; dsimp only
      have p1 : 128 ≤ 2 ^ u₁.natAbs := Nat.pow_le_pow_right (by decide : 0 < 2) hb1
      have p2 : 1 ≤ 3 ^ u₂.natAbs := Nat.one_le_pow _ 3 (by norm_num)
      have p3 : 1 ≤ 5 ^ u₃.natAbs := Nat.one_le_pow _ 5 (by norm_num)
      have := mul3_ge p1 p2 p3; omega
    -- Remaining finite core: |u₁| ≤ 6, |u₂| ≤ 4 (u₂ = 2 * d2), |u₃| ≤ 2
    have hu1_b : -6 ≤ u₁ ∧ u₁ ≤ 6 := by omega
    have hd2_c : d2 = -2 ∨ d2 = -1 ∨ d2 = 0 ∨ d2 = 1 ∨ d2 = 2 := by omega
    have hu3_c : u₃ = -2 ∨ u₃ = -1 ∨ u₃ = 0 ∨ u₃ = 1 ∨ u₃ = 2 := by omega
    have hd3_c : d3 = -1 ∨ d3 = 0 ∨ d3 = 1 := by omega
    have hu1_eq : u₁ = 7 * d3 - d2 + 2 * u₃ := by omega
    have hpar : 7 * d3 - d2 + u₃ = 2 * d1 := by omega
    rw [hu1_eq, hd2]
    rcases hd3_c with rfl | rfl | rfl <;>
      rcases hd2_c with rfl | rfl | rfl | rfl | rfl <;>
      rcases hu3_c with rfl | rfl | rfl | rfl | rfl <;>
      first | decide | (exfalso; omega)
  · refine ⟨⟨1, by ring⟩, ⟨-2, by ring⟩, ⟨0, by ring⟩, ?_, ?_, ?_, by decide, by decide⟩ <;>
      norm_num
  · refine ⟨⟨1, by ring⟩, ⟨1, by ring⟩, ⟨-1, by ring⟩, ?_, ?_, ?_, by decide, by decide⟩ <;>
      norm_num
  · rintro ⟨u₁, u₂, u₃⟩ ⟨⟨d1, hd1⟩, ⟨d2, hd2⟩, ⟨d3, hd3⟩⟩
      ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩, ⟨k3, hk3⟩, hb1, hb2, hb3, hn1, hn2⟩
    dsimp only at hd1 hd2 hd3 hk1 hk2 hk3 hb1 hb2 hb3 hn1 hn2
    have b1 : -2 ≤ u₁ ∧ u₁ ≤ 2 := by simpa using abs_le.mp hb1
    have b2 : -4 ≤ u₂ ∧ u₂ ≤ 4 := by
      have hb2' : |u₂| ≤ 4 := by norm_num at hb2; exact hb2
      exact abs_le.mp hb2'
    have b3 : -2 ≤ u₃ ∧ u₃ ≤ 2 := by simpa using abs_le.mp hb3
    have hu1_c : u₁ = -2 ∨ u₁ = 0 ∨ u₁ = 2 := by omega
    have hd2_c : d2 = -2 ∨ d2 = -1 ∨ d2 = 0 ∨ d2 = 1 ∨ d2 = 2 := by omega
    have hu3_c : u₃ = -2 ∨ u₃ = 0 ∨ u₃ = 2 := by omega
    rw [hd2]
    rcases hu1_c with rfl | rfl | rfl <;>
      rcases hd2_c with rfl | rfl | rfl | rfl | rfl <;>
      rcases hu3_c with rfl | rfl | rfl <;>
      first | decide | (exfalso; omega)

end TruthMines.DujellaPellianUnicity
