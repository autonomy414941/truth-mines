/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TruthMines.SmoothPoincare4D.WidthZeroAndExactTriangle
import TruthMines.SmoothPoincare4D.ParameterIntegralityAndDiskIntegration

/-!
# Satellite Braid-Axis Orbits, Double-Twist Chebyshev Relators, Narrow Pants Markings, and Ray Reduction

Formalizes Pillar IX of the `TruthMines.SmoothPoincare4D` verification and gap-audit campaign,
machine-checking the satellite companion braid-axis root-of-unity trace disjointness, double-twist
`SL₂` matrix word and Chebyshev relator algebra, prime-selection `ℓ`-adic Galois orbit divisibility,
narrow Heegaard pants multiquadratic character independence, and separated-ray `k[r]` relative-bound
lifting of OpenAI's December 4, 2026 preprint (*Exotic four-spheres detected by Khovanov homology*,
`X-param.tex` §§3.1–3.2, 3.4–3.5 and `X-positive.tex` §10.2 Lemma `lem:positive-ray`):

1. **Satellite Companion Surgery Framing & Active Braid-Axis Trace Disjointness
   (`X-param.tex` §3.1 Eq. `(eq:param-torus)` & Lemma `lem:active-marker`)**:
   * `companion_surgery_framing_cancellation`: twisting by `+m` (`p = 2 m + 1`) at the 2-strand
     braid axis (`lk = 2`) and `-4 m` at a strand meridian (`lk = 1`) preserves the boundary framing
     (`m · 2² + (-4 m) · 1² = 0`) while realizing `p - 2 m = 1` on the torus-knot Heegaard meridian.
   * `active_braid_axis_trace_ne_four`: over *every* integral domain `K` and odd `p`, any active
     braid-axis eigenvalue `z ∈ Kˣ` (`z^p = -1`, `z ≠ -1`) has `ξ = z²` satisfying `ξ^p = 1`,
     `ξ ≠ 1`, `(z + z⁻¹)² = 2 + ξ + ξ⁻¹`, and `(z + z⁻¹)² - 4 = ξ⁻¹ (ξ - 1)² ≠ 0` — proving
     strict disjointness of the trivial squared trace `{4}` from the active set
     `{2 + ξ + ξ⁻¹ : ξ^p = 1, ξ ≠ 1}`.
   * `no_active_braid_axis_in_char_prime`: in prime characteristic `p`, `z^p = -1` forces `z = -1`,
     certifying sharpness of the `p`-invertibility (`ℓ ≠ p`) requirement.
2. **Double-Twist `SL₂` Character Curve & Chebyshev `S_n` Relator (`X-param.tex` §3.2)**:
   * `chebyshevS_cassini`, `chebyshevS_consecutive_isCoprime`, and `chebyshevS_no_common_root`:
     universal Cassini identity `S_{k+1}(X)² - S_{k+2}(X) S_k(X) = 1` and consecutive coprimality
     in `R[X]` over *every* commutative ring `R` (zero characteristic restrictions).
   * `sl2_doubleTwist_word_trace_and_commutator`: exact `2 × 2` `SL₂(R)` matrix proof of
     `X-param.tex` Eqs. `(eq:param-word)`–`(eq:param-cheb)` for `w = (v u⁻¹)² (v⁻¹ u)²`:
     `w = (2 t - t³) (v u) + c t (t - 1) (u + v) + (1 - t²) I`, `tr(w) = 2 + t² (t - 2)(t + 2 - c²)`,
     `w u - v w = (1 - t (t - 1)(t + 2 - c²)) (u - v)`, and the `n`-twist relator
     `w^n u - v w^n = (S_{n-1}(s) (1 - t (t - 1)(t + 2 - c²)) - S_{n-2}(s)) (u - v)`.
   * `doubleTwist_abelian_limit_c_sq` & `doubleTwist_abelian_limit_injective`: exact verification of
     the abelian limit `c² = 4 - 1 / (2 n)` at `(s, t) = (2, 2)` and pairwise distinctness across
     varying twist exponents `n` used for Zariski density of `(c, h)`.
3. **Prime-Selection Twist Periodicity & `ℓ`-adic Galois Orbit Survival (`X-param.tex` §3.4)**:
   * `periodic_pow_and_zpow_of_modeq` & `crt_prime_selection_existence`: periodicity `w^{±2 p} =
     w^{±2 p^*}` when `w^a = 1` and `p ≡ p^* (mod a)`, compatible with `p ≡ 1 (mod ℓ^i)` whenever
     `ℓ ∤ a`.
   * `ell_pow_dvd_orbit_across_compositum_and_quad_tower`: for any odd prime `ℓ`, odd `p` with
     `ℓ^i ∣ (p - 1)`, normal-closure degree `1 ≤ d₀ < ℓ`, and tower of `r` quadratic extensions
     (`shrinkFactor ∣ d₀ · 2^r`), `ℓ^i` divides the surviving Galois orbit size
     `orbitSize = ((p - 1) / 2) / shrinkFactor` (contrasted with `orbit_divisibility_sharpness_witnesses`
     at `ℓ = 2` and at `d₀ = ℓ`).
4. **Narrow Heegaard Pants Markings (`X-param.tex` §3.5 Proposition `prop:narrow-marking`)**:
   * `upper_triangular_pants_eigenvalue_ratios_prod_one`: reducible upper-triangular `SL₂` triples
     `A B C = I` satisfy `ρ_A ρ_B ρ_C = 1`.
   * `distinct_sign_characters_linearIndependent`: nonzero vectors transforming under pairwise
     distinct `{±1}` Galois sign characters over any field `F` (`2 ≠ 0`) are `F`-linearly
     independent.
5. **Separated-Ray `k[r]` (`|r| = (-2, 2)`) Relative-Bound Lifting (`X-positive.tex` §10.2
   Lemma `lem:positive-ray`)**:
   * `ray_torsion_tower_vanishing`, `separated_ray_relative_bound_lift`, and
     `separated_ray_unbounded_h_counterexample`: lifting `δ ≥ j` bounds from the special fiber `M / r`
     to `M` via upper `h`-boundedness and `r`-divisibility descent, plus sharpness without upper
     `h`-bounds.
-/

noncomputable section

namespace TruthMines.SmoothPoincare4D

open Polynomial

/-! ## Section 1: Satellite Companion Surgery Framing & Active Braid-Axis Trace Disjointness -/

section SatelliteCompanionAndActiveMarker

private theorem eq_zero_of_pow_eq_zero_domain {D : Type*} [CommRing D] [IsDomain D] :
    ∀ {n : ℕ} {x : D}, x ^ n = 0 → x = 0
  | 0, _, hx => by
      rw [pow_zero] at hx
      exact absurd hx one_ne_zero
  | n + 1, x, hx => by
      rw [pow_succ] at hx
      rcases mul_eq_zero.mp hx with hprev | hx0
      · exact eq_zero_of_pow_eq_zero_domain hprev
      · exact hx0

/-- **Framing-Preserving Companion Surgery Arithmetic (`X-param.tex` §3.1)**:
for `p = 1 + 2 m`, twisting by `+m` along the 2-strand braid axis (linking number `2`, shift
`m · 2² = 4 m`) and by `-4 m` along a strand meridian (linking number `1`, shift `(-4 m) · 1²`)
cancels total boundary framing shift to `0` while satisfying the torus-knot Heegaard meridian
relation `p - 2 m = 1`. -/
theorem companion_surgery_framing_cancellation (m : ℤ) :
    let p : ℤ := 1 + 2 * m
    m * (2 : ℤ) ^ 2 + (-4 * m) * (1 : ℤ) ^ 2 = 0 ∧
      p - 2 * m = 1 := by
  dsimp only
  refine ⟨by ring, by ring⟩

/-- **Active Braid-Axis Eigenvalue & Squared-Trace Disjointness
(`X-param.tex` §3.1 Lemma `lem:active-marker`)**:
over *any* integral domain `K` and any odd exponent `p` (`Odd p`), if `z ∈ Kˣ` satisfies
`z^p = -1` and `z ≠ -1` (an active eigenvalue of the companion braid axis `r` with `r^p = -I`),
then `ξ := z² ∈ Kˣ` satisfies:
1. `ξ^p = 1` and `ξ ≠ 1`,
2. `((↑z : K) + ↑(z⁻¹))² = 2 + ↑ξ + ↑(ξ⁻¹)`,
3. `2 + ↑ξ + ↑(ξ⁻¹) - 4 = ↑(ξ⁻¹) · (↑ξ - 1)² ≠ 0`, and hence
4. **`((↑z : K) + ↑(z⁻¹))² ≠ 4`** (strict disjointness of active squared traces from `{4}`). -/
theorem active_braid_axis_trace_ne_four {K : Type*} [CommRing K] [IsDomain K]
    {p : ℕ} (hp_odd : Odd p) (z : Kˣ)
    (hz_pow : (↑z : K) ^ p = -1) (hz_ne : (↑z : K) ≠ -1) :
    let ξ : Kˣ := z ^ 2
    (↑ξ : K) ^ p = 1 ∧
      (↑ξ : K) ≠ 1 ∧
      ((↑z : K) + ↑(z⁻¹)) ^ 2 = 2 + (↑ξ : K) + ↑(ξ⁻¹) ∧
      (2 + (↑ξ : K) + ↑(ξ⁻¹)) - 4 = ↑(ξ⁻¹) * ((↑ξ : K) - 1) ^ 2 ∧
      ((↑z : K) + ↑(z⁻¹)) ^ 2 ≠ 4 := by
  intro ξ
  have hξ_val : (↑ξ : K) = (↑z : K) ^ 2 := by
    dsimp only [ξ]
    rw [Units.val_pow_eq_pow_val]
  have hξ_pow : (↑ξ : K) ^ p = 1 := by
    rw [hξ_val, ← pow_mul, mul_comm, pow_mul, hz_pow]
    ring
  have hξ_ne1 : (↑ξ : K) ≠ 1 := by
    intro h1
    obtain ⟨m, rfl⟩ := hp_odd
    have hzp : (↑z : K) ^ (2 * m + 1) = (↑z : K) := by
      rw [pow_add, pow_one, pow_mul, ← hξ_val, h1, one_pow, one_mul]
    rw [hz_pow] at hzp
    exact hz_ne hzp.symm
  have hz_inv : (↑z : K) * ↑(z⁻¹) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hξ_inv : (↑ξ : K) * ↑(ξ⁻¹) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hξ_inv_val : (↑(ξ⁻¹) : K) = (↑(z⁻¹) : K) ^ 2 := by
    dsimp only [ξ]
    have hu : (z ^ 2)⁻¹ = z⁻¹ * z⁻¹ := by rw [sq, mul_inv_rev]
    rw [hu, Units.val_mul, sq]
  have htr_sq : ((↑z : K) + ↑(z⁻¹)) ^ 2 = 2 + (↑ξ : K) + ↑(ξ⁻¹) := by
    rw [hξ_val, hξ_inv_val]
    linear_combination 2 * hz_inv
  have hdiff_eq : (2 + (↑ξ : K) + ↑(ξ⁻¹)) - 4 = ↑(ξ⁻¹) * ((↑ξ : K) - 1) ^ 2 := by
    linear_combination (2 - (↑ξ : K)) * hξ_inv
  have hne4 : ((↑z : K) + ↑(z⁻¹)) ^ 2 ≠ 4 := by
    rw [htr_sq]
    intro heq4
    have h0 : ↑(ξ⁻¹) * ((↑ξ : K) - 1) ^ 2 = 0 := by
      rw [← hdiff_eq, heq4, sub_self]
    have hsq0 : ((↑ξ : K) - 1) ^ 2 = 0 :=
      (mul_eq_zero.mp h0).resolve_left (Units.ne_zero (ξ⁻¹))
    have hsub0 : (↑ξ : K) - 1 = 0 := eq_zero_of_pow_eq_zero_domain hsq0
    exact hξ_ne1 (sub_eq_zero.mp hsub0)
  exact ⟨hξ_pow, hξ_ne1, htr_sq, hdiff_eq, hne4⟩

/-- **Sharpness — Collapse of the Active Braid-Axis Locus in Characteristic `p`**:
in any integral domain `K` of prime characteristic `p`, `z^p = -1` implies `(z + 1)^p = 0`, hence
`z = -1` (so no active companion representation exists when `p = 0` in `K`, explaining why `ℓ ≠ p`
is required in `X-param.tex` Lemma `lem:active-marker` & Proposition `prop:prime-selection`). -/
theorem no_active_braid_axis_in_char_prime {K : Type*} [CommRing K] [IsDomain K]
    {p : ℕ} [Fact p.Prime] [CharP K p] (z : K) (hz : z ^ p = -1) :
    z = -1 := by
  have hpow : (z + 1) ^ p = 0 := by
    rw [add_pow_char z 1, hz, one_pow, neg_add_cancel]
  exact eq_neg_of_add_eq_zero_left (eq_zero_of_pow_eq_zero_domain hpow)

end SatelliteCompanionAndActiveMarker

/-! ## Section 2: Double-Twist `SL₂` Character Curve and Chebyshev `S_n` Relator -/

section DoubleTwistChebyshevAndMatrixWord

/-- Second-kind Chebyshev trace polynomial sequence `S_k(s) ∈ R[X]` (`S_0 = 1`, `S_1 = X`,
`S_{k+2} = X · S_{k+1} - S_k`, `X-param.tex` §3.2). -/
def chebyshevS {R : Type*} [CommRing R] : ℕ → R[X]
  | 0 => 1
  | 1 => Polynomial.X
  | k + 2 => Polynomial.X * chebyshevS (k + 1) - chebyshevS k

/-- **Universal Cassini Identity for `chebyshevS` (`S_{k+1}² - S_{k+2} S_k = 1`)**:
holds over *every* commutative ring `R` and every `k ∈ ℕ`. -/
theorem chebyshevS_cassini {R : Type*} [CommRing R] :
    ∀ k : ℕ, (chebyshevS (R := R) (k + 1)) ^ 2 -
      chebyshevS (k + 2) * chebyshevS k = 1
  | 0 => by
      dsimp only [chebyshevS]
      ring
  | k + 1 => by
      have ih := chebyshevS_cassini (R := R) k
      have hrec2 : chebyshevS (R := R) (k + 3) =
          Polynomial.X * chebyshevS (k + 2) - chebyshevS (k + 1) := rfl
      have hrec1 : chebyshevS (R := R) (k + 2) =
          Polynomial.X * chebyshevS (k + 1) - chebyshevS k := rfl
      rw [hrec2]
      calc
        (chebyshevS (R := R) (k + 2)) ^ 2 -
            (Polynomial.X * chebyshevS (k + 2) - chebyshevS (k + 1)) * chebyshevS (k + 1)
          = chebyshevS (k + 2) * (chebyshevS (k + 2) - Polynomial.X * chebyshevS (k + 1)) +
              (chebyshevS (k + 1)) ^ 2 := by ring
        _ = (chebyshevS (R := R) (k + 1)) ^ 2 - chebyshevS (k + 2) * chebyshevS k := by
          rw [hrec1]
          ring
        _ = 1 := ih

/-- **Universal Coprimality of Consecutive Chebyshev Polynomials `(S_k, S_{k+1})`**:
in `R[X]` over *any* commutative ring `R`, `IsCoprime (chebyshevS k) (chebyshevS (k + 1))` holds
for every `k ∈ ℕ` (`X-param.tex` §§3.2–3.3). -/
theorem chebyshevS_consecutive_isCoprime {R : Type*} [CommRing R] (k : ℕ) :
    IsCoprime (chebyshevS (R := R) k) (chebyshevS (R := R) (k + 1)) := by
  rcases k with _ | m
  · refine ⟨1, 0, ?_⟩
    simp [chebyshevS]
  · refine ⟨chebyshevS (m + 1), -chebyshevS m, ?_⟩
    linear_combination chebyshevS_cassini (R := R) m

/-- Consecutive Chebyshev polynomials `S_k` and `S_{k+1}` never share a root in any nontrivial
commutative ring `R` (in zero or positive characteristic). -/
theorem chebyshevS_no_common_root {R : Type*} [CommRing R] [Nontrivial R]
    (k : ℕ) (s : R)
    (h0 : Polynomial.eval s (chebyshevS (R := R) k) = 0)
    (h1 : Polynomial.eval s (chebyshevS (R := R) (k + 1)) = 0) :
    False := by
  obtain ⟨a, b, hab⟩ := chebyshevS_consecutive_isCoprime (R := R) k
  have hev := congrArg (Polynomial.eval s) hab
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, h0, h1,
    mul_zero, add_zero] at hev
  exact zero_ne_one hev

/-- Value at parabolic trace `s = 2`: `S_k(2) = k + 1` over any commutative ring `R`. -/
theorem chebyshevS_eval_two {R : Type*} [CommRing R] (k : ℕ) :
    Polynomial.eval (2 : R) (chebyshevS (R := R) k) = (k + 1 : R) := by
  have hpair : ∀ m : ℕ,
      Polynomial.eval (2 : R) (chebyshevS (R := R) m) = (m + 1 : R) ∧
        Polynomial.eval (2 : R) (chebyshevS (R := R) (m + 1)) = (m + 2 : R) := by
    intro m
    induction m with
    | zero =>
      dsimp only [chebyshevS]
      simp only [Nat.cast_zero, zero_add, Polynomial.eval_one, Polynomial.eval_X]
      exact ⟨by norm_num, by norm_num⟩
    | succ m ih =>
      refine ⟨by rw [ih.2]; push_cast; ring, ?_⟩
      change Polynomial.eval (2 : R)
          (Polynomial.X * chebyshevS (m + 1) - chebyshevS m) = ((m + 1 : ℕ) + 2 : R)
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
        ih.1, ih.2, Nat.cast_add, Nat.cast_one]
      ring
  exact (hpair k).1

/-- `2 × 2` Cayley–Hamilton identity `A * A = tr(A) • A - det(A) • I` over any commutative ring. -/
theorem mat2_cayley_hamilton {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    A * A = A.trace • A - A.det • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring

/-- Adjugate linear identity `mat2Adj A = tr(A) • I - A`, `tr(mat2Adj A) = tr(A)`, and
`det(mat2Adj A) = det(A)`. -/
theorem mat2Adj_eq_trace_sub_and_invariants {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) :
    mat2Adj A = A.trace • (1 : Matrix (Fin 2) (Fin 2) R) - A ∧
      (mat2Adj A).trace = A.trace ∧
      (mat2Adj A).det = A.det := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mat2Adj, Matrix.trace]
  · simp [mat2Adj, Matrix.trace]
    ring
  · simp [mat2Adj, Matrix.det_fin_two]
    ring

/-- **Determinant-One `2 × 2` Matrix Power Formula via `chebyshevS`**:
for any `W ∈ Matrix (Fin 2) (Fin 2) R` with `W.det = 1`, and every `m ∈ ℕ`,
`W ^ (m + 2) = S_{m+1}(tr W) • W - S_m(tr W) • I`. -/
theorem mat2_sl2_pow_chebyshevS {R : Type*} [CommRing R]
    {W : Matrix (Fin 2) (Fin 2) R} (hdet : W.det = 1) :
    ∀ m : ℕ, W ^ (m + 2) =
      (Polynomial.eval W.trace (chebyshevS (R := R) (m + 1))) • W -
        (Polynomial.eval W.trace (chebyshevS (R := R) m)) • (1 : Matrix (Fin 2) (Fin 2) R)
  | 0 => by
      rw [pow_two, mat2_cayley_hamilton W, hdet]
      dsimp only [chebyshevS]
      simp only [Polynomial.eval_X, Polynomial.eval_one]
  | m + 1 => by
      have ih := mat2_sl2_pow_chebyshevS hdet m
      have hpow : W ^ (m + 3) = W ^ (m + 2) * W := pow_succ W (m + 2)
      have hWW : W * W = W.trace • W - (1 : Matrix (Fin 2) (Fin 2) R) := by
        simpa only [hdet, one_smul] using mat2_cayley_hamilton W
      have hrec : Polynomial.eval W.trace (chebyshevS (R := R) (m + 2)) =
          W.trace * Polynomial.eval W.trace (chebyshevS (R := R) (m + 1)) -
            Polynomial.eval W.trace (chebyshevS (R := R) m) := by
        change Polynomial.eval W.trace
            (Polynomial.X * chebyshevS (m + 1) - chebyshevS m) = _
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
      rw [hpow, ih, sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul, hWW, hrec]
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring

/-- **Double-Twist `SL₂(R)` Matrix Word, Trace, and Chebyshev Relator Theorem
(`X-param.tex` §3.2 Eqs. `(eq:param-word)`–`(eq:param-cheb)`)**:
for *any* `2 × 2` matrices `u, v ∈ Matrix (Fin 2) (Fin 2) R` over *any* commutative ring `R`
satisfying `u.det = 1`, `v.det = 1`, `u.trace = c`, `v.trace = c`, let `t := tr(u v⁻¹)`,
`d₀ := (t - 2)(t + 2 - c²)`, and `w := (v u⁻¹)² (v⁻¹ u)²` (where `u⁻¹ = mat2Adj u`,
`v⁻¹ = mat2Adj v`). Then:
1. `w = (2 t - t³) • (v * u) + (c * t * (t - 1)) • (u + v) + (1 - t²) • 1`,
2. `w.det = 1` and **`w.trace = 2 + t² * d₀`**,
3. **`w * u - v * w = (1 - t * (t - 1) * (t + 2 - c²)) • (u - v)`**, and
4. For every `m ∈ ℕ` (`n = m + 2 ≥ 2`),
   **`w ^ (m + 2) * u - v * w ^ (m + 2) =
     (S_{m+1}(tr w) * (1 - t * (t - 1) * (t + 2 - c²)) - S_m(tr w)) • (u - v)`**. -/
theorem sl2_doubleTwist_word_trace_and_commutator {R : Type*} [CommRing R]
    (u v : Matrix (Fin 2) (Fin 2) R) {c : R}
    (hu_det : u.det = 1) (hv_det : v.det = 1)
    (hu_tr : u.trace = c) (hv_tr : v.trace = c) :
    let uInv := mat2Adj u
    let vInv := mat2Adj v
    let t : R := (u * vInv).trace
    let d₀ : R := (t - 2) * (t + 2 - c ^ 2)
    let w : Matrix (Fin 2) (Fin 2) R := (v * uInv) ^ 2 * (vInv * u) ^ 2
    w = (2 * t - t ^ 3) • (v * u) + (c * t * (t - 1)) • (u + v) +
        (1 - t ^ 2) • (1 : Matrix (Fin 2) (Fin 2) R) ∧
      w.det = 1 ∧
      w.trace = 2 + t ^ 2 * d₀ ∧
      w * u - v * w = (1 - t * (t - 1) * (t + 2 - c ^ 2)) • (u - v) ∧
      (∀ m : ℕ,
        w ^ (m + 2) * u - v * w ^ (m + 2) =
          (Polynomial.eval w.trace (chebyshevS (R := R) (m + 1)) *
              (1 - t * (t - 1) * (t + 2 - c ^ 2)) -
            Polynomial.eval w.trace (chebyshevS (R := R) m)) • (u - v)) := by
  intro uInv vInv t d₀ w
  have hu_adj := mat2Adj_eq_trace_sub_and_invariants u
  have hv_adj := mat2Adj_eq_trace_sub_and_invariants v
  have huInv_eq : uInv = c • (1 : Matrix (Fin 2) (Fin 2) R) - u := by
    dsimp only [uInv]; rw [hu_adj.1, hu_tr]
  have hvInv_eq : vInv = c • (1 : Matrix (Fin 2) (Fin 2) R) - v := by
    dsimp only [vInv]; rw [hv_adj.1, hv_tr]
  have hu2 : u * u = c • u - (1 : Matrix (Fin 2) (Fin 2) R) := by
    simpa only [hu_tr, hu_det, one_smul] using mat2_cayley_hamilton u
  have hv2 : v * v = c • v - (1 : Matrix (Fin 2) (Fin 2) R) := by
    simpa only [hv_tr, hv_det, one_smul] using mat2_cayley_hamilton v
  have htr_vu : (v * u).trace = c ^ 2 - t := by
    have ht_eq : t = c * c - (u * v).trace := by
      dsimp only [t]
      rw [hvInv_eq, mul_sub, mul_smul_comm, mul_one, Matrix.trace_sub, Matrix.trace_smul,
        hu_tr, smul_eq_mul]
    rw [Matrix.trace_mul_comm v u]
    linear_combination ht_eq
  have hvu_det : (v * u).det = 1 := by
    rw [Matrix.det_mul, hv_det, hu_det, mul_one]
  have hvu2 : (v * u) * (v * u) =
      (c ^ 2 - t) • (v * u) - (1 : Matrix (Fin 2) (Fin 2) R) := by
    simpa only [htr_vu, hvu_det, one_smul] using mat2_cayley_hamilton (v * u)
  have hA_eq : v * uInv = c • v - v * u := by
    rw [huInv_eq, mul_sub, mul_smul_comm, mul_one]
  have hB_eq : vInv * u = c • u - v * u := by
    rw [hvInv_eq, sub_mul, smul_mul_assoc, one_mul]
  have hA_det : (v * uInv).det = 1 := by
    dsimp only [uInv]; rw [Matrix.det_mul, hv_det, hu_adj.2.2, hu_det, mul_one]
  have hB_det : (vInv * u).det = 1 := by
    dsimp only [vInv]; rw [Matrix.det_mul, hv_adj.2.2, hv_det, hu_det, mul_one]
  have hA_tr : (v * uInv).trace = t := by
    rw [hA_eq, Matrix.trace_sub, Matrix.trace_smul, hv_tr, htr_vu, smul_eq_mul]
    ring
  have hB_tr : (vInv * u).trace = t := by
    rw [hB_eq, Matrix.trace_sub, Matrix.trace_smul, hu_tr, htr_vu, smul_eq_mul]
    ring
  have hA2 : (v * uInv) ^ 2 = t • (c • v - v * u) - (1 : Matrix (Fin 2) (Fin 2) R) := by
    rw [pow_two, mat2_cayley_hamilton (v * uInv), hA_tr, hA_det, one_smul, hA_eq]
  have hB2 : (vInv * u) ^ 2 = t • (c • u - v * u) - (1 : Matrix (Fin 2) (Fin 2) R) := by
    rw [pow_two, mat2_cayley_hamilton (vInv * u), hB_tr, hB_det, one_smul, hB_eq]
  have hv_vu : v * (v * u) = c • (v * u) - u := by
    rw [← mul_assoc, hv2, sub_mul, smul_mul_assoc, one_mul]
  have hvu_u : (v * u) * u = c • (v * u) - v := by
    rw [mul_assoc, hu2, mul_sub, mul_smul_comm, mul_one]
  have hw_lin : w = (2 * t - t ^ 3) • (v * u) + (c * t * (t - 1)) • (u + v) +
      (1 - t ^ 2) • (1 : Matrix (Fin 2) (Fin 2) R) := by
    dsimp only [w]
    rw [hA2, hB2]
    have hprod_mid : (c • v - v * u) * (c • u - v * u) =
        (-t) • (v * u) + c • (u + v) - (1 : Matrix (Fin 2) (Fin 2) R) := by
      rw [sub_mul, mul_sub, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul,
        smul_mul_assoc, hv_vu, mul_smul_comm, hvu_u, hvu2]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul,
      hprod_mid]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hw_det : w.det = 1 := by
    dsimp only [w]
    rw [Matrix.det_mul, Matrix.det_pow, Matrix.det_pow, hA_det, hB_det, one_pow, mul_one]
  have hw_tr : w.trace = 2 + t ^ 2 * d₀ := by
    have htr1 : (1 : Matrix (Fin 2) (Fin 2) R).trace = 2 := by
      simp [Matrix.trace]
    rw [hw_lin, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_add, htr_vu, hu_tr, hv_tr, htr1]
    dsimp only [d₀]
    simp only [smul_eq_mul]
    ring
  have hw_comm : w * u - v * w = (1 - t * (t - 1) * (t + 2 - c ^ 2)) • (u - v) := by
    have h1 : (v * u) * u - v * (v * u) = u - v := by
      rw [hvu_u, hv_vu]
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply]
      abel
    have h2 : (u + v) * u - v * (u + v) = c • (u - v) := by
      rw [add_mul, mul_add, hu2, hv2]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hw_lin, add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, one_mul,
      mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_one]
    have hcomb : (((2 * t - t ^ 3) • ((v * u) * u) + (c * t * (t - 1)) • ((u + v) * u) +
          (1 - t ^ 2) • u) -
        ((2 * t - t ^ 3) • (v * (v * u)) + (c * t * (t - 1)) • (v * (u + v)) +
          (1 - t ^ 2) • v)) =
        (2 * t - t ^ 3) • ((v * u) * u - v * (v * u)) +
          (c * t * (t - 1)) • ((u + v) * u - v * (u + v)) +
          (1 - t ^ 2) • (u - v) := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hcomb, h1, h2]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  refine ⟨hw_lin, hw_det, hw_tr, hw_comm, fun m => ?_⟩
  rw [mat2_sl2_pow_chebyshevS hw_det m, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
    smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  have hsub_pow : ((Polynomial.eval w.trace (chebyshevS (R := R) (m + 1))) • (w * u) -
        (Polynomial.eval w.trace (chebyshevS (R := R) m)) • u) -
      ((Polynomial.eval w.trace (chebyshevS (R := R) (m + 1))) • (v * w) -
        (Polynomial.eval w.trace (chebyshevS (R := R) m)) • v) =
      (Polynomial.eval w.trace (chebyshevS (R := R) (m + 1))) • (w * u - v * w) -
        (Polynomial.eval w.trace (chebyshevS (R := R) m)) • (u - v) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hsub_pow, hw_comm, smul_smul, ← sub_smul]

/-- **Abelian-Limit Meridian Relation `2 n (4 - c²) = 1` at `(s, t) = (2, 2)`
(`X-param.tex` §3.2 "Varying the prime")**:
for `n = m + 2 ≥ 2`, evaluating the Chebyshev double-twist relator
`S_{n-2}(s) = S_{n-1}(s) (1 - t (t - 1)(t + 2 - c²))` at `(s, t) = (2, 2)` is algebraically
equivalent over *every* commutative ring `R` to `2 · n · (4 - c²) = 1` (yielding distinct limit
values `c² = 4 - 1 / (2 n)` in characteristic zero as the prime `p` varies). -/
theorem doubleTwist_abelian_limit_c_sq {R : Type*} [CommRing R] (m : ℕ) (cSq : R) :
    (Polynomial.eval (2 : R) (chebyshevS (R := R) m) =
      Polynomial.eval (2 : R) (chebyshevS (R := R) (m + 1)) *
        (1 - (2 : R) * ((2 : R) - 1) * ((2 : R) + 2 - cSq))) ↔
      2 * ((m + 2 : ℕ) : R) * (4 - cSq) = 1 := by
  rw [chebyshevS_eval_two (R := R) m, chebyshevS_eval_two (R := R) (m + 1)]
  push_cast
  constructor <;> intro h <;> linear_combination h

/-- In characteristic zero, the abelian-limit values `c² = 4 - (2 n)⁻¹` (`n ≥ 1`) are pairwise
distinct (`X-param.tex` §3.2); combined with generic non-vanishing of `h` on each character curve,
this yields Zariski density in the `(c, h)`-plane via
`zariski_dense_of_h_nonvanishing_and_distinct_abelian_limits` below. -/
theorem doubleTwist_abelian_limit_injective {K : Type*} [Field K] [CharZero K]
    {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (heq : (4 : K) - (2 * (n₁ : K))⁻¹ = (4 : K) - (2 * (n₂ : K))⁻¹) :
    n₁ = n₂ := by
  have h2n₁ : (2 * (n₁ : K)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  have h2n₂ : (2 * (n₂ : K)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  have hinv_eq : (2 * (n₁ : K))⁻¹ = (2 * (n₂ : K))⁻¹ := by linear_combination -heq
  have hmul_eq : (2 : K) * (n₁ : K) = (2 : K) * (n₂ : K) := inv_inj.mp hinv_eq
  have hcast_eq : (n₁ : K) = (n₂ : K) := mul_left_cancel₀ two_ne_zero hmul_eq
  exact Nat.cast_injective hcast_eq

/-- Evaluation homomorphism `(K[X])[X] →+* A` sending the inner variable `X` to `c` and the outer
variable `X` to `h` (`P(c, h)`). -/
def evalBivarCH {K A : Type*} [CommRing K] [CommRing A] (ι : K →+* A) (c h : A) :
    (K[X])[X] →+* A :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom ι c) h

private theorem poly_decomp_const_add_X_mul_div {R : Type*} [CommRing R] [Nontrivial R]
    (P : R[X]) :
    P = Polynomial.C (P.coeff 0) + Polynomial.X * (P /ₘ Polynomial.X) := by
  have hmonic : (Polynomial.X : R[X]).Monic := Polynomial.monic_X
  have hdiv : P %ₘ Polynomial.X + Polynomial.X * (P /ₘ Polynomial.X) = P :=
    Polynomial.modByMonic_add_div P Polynomial.X
  have hrem_eq : P %ₘ Polynomial.X = Polynomial.C (P.coeff 0) := by
    have hc0 : (P %ₘ Polynomial.X).coeff 0 = P.coeff 0 := by
      have hc := congrArg (fun q : R[X] => q.coeff 0) hdiv
      simp only [Polynomial.coeff_add, Polynomial.coeff_X_mul_zero, add_zero] at hc
      exact hc
    by_cases hr0 : P %ₘ Polynomial.X = 0
    · rw [hr0, Polynomial.coeff_zero] at hc0
      rw [hr0, ← hc0, map_zero]
    · have hlt := Polynomial.degree_modByMonic_lt P hmonic
      rw [Polynomial.degree_X, Polynomial.degree_eq_natDegree hr0] at hlt
      have hnd0 : (P %ₘ Polynomial.X).natDegree = 0 := by
        have h1 : ((P %ₘ Polynomial.X).natDegree : WithBot ℕ) < ((1 : ℕ) : WithBot ℕ) := hlt
        have h2 : (P %ₘ Polynomial.X).natDegree < 1 := Nat.cast_lt.mp h1
        omega
      rw [Polynomial.eq_C_of_natDegree_eq_zero hnd0, hc0]
  calc P = P %ₘ Polynomial.X + Polynomial.X * (P /ₘ Polynomial.X) := hdiv.symm
    _ = Polynomial.C (P.coeff 0) + Polynomial.X * (P /ₘ Polynomial.X) := by rw [hrem_eq]

private theorem poly_exists_eval_ne_zero_of_injective {L : Type*} [Field L] :
    ∀ (d : ℕ) {q : L[X]}, q ≠ 0 → q.natDegree ≤ d →
      ∀ (c : ℕ → L), Function.Injective c → ∃ n : ℕ, Polynomial.eval (c n) q ≠ 0
  | 0, q, hq_ne, hdeg, c, _ => by
      have hq0 : q.natDegree = 0 := Nat.eq_zero_of_le_zero hdeg
      have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hq0
      have hc0_ne : q.coeff 0 ≠ 0 := by
        intro h0; apply hq_ne; rw [hqC, h0, map_zero]
      refine ⟨0, ?_⟩
      rw [hqC, Polynomial.eval_C]
      exact hc0_ne
  | d + 1, q, hq_ne, hdeg, c, hcinj => by
      by_cases hev0 : Polynomial.eval (c 0) q = 0
      · let lin : L[X] := Polynomial.X - Polynomial.C (c 0)
        have hmonic : lin.Monic := Polynomial.monic_X_sub_C (c 0)
        have hdiv : q %ₘ lin + lin * (q /ₘ lin) = q := Polynomial.modByMonic_add_div q lin
        have hrem0 : q %ₘ lin = 0 := by
          by_contra hr_ne
          have hlt := Polynomial.degree_modByMonic_lt q hmonic
          rw [Polynomial.degree_X_sub_C, Polynomial.degree_eq_natDegree hr_ne] at hlt
          have h1 : ((q %ₘ lin).natDegree : WithBot ℕ) < ((1 : ℕ) : WithBot ℕ) := hlt
          have hnd0 : (q %ₘ lin).natDegree = 0 := by
            have h2 := Nat.cast_lt.mp h1; omega
          have hrC : q %ₘ lin = Polynomial.C ((q %ₘ lin).coeff 0) :=
            Polynomial.eq_C_of_natDegree_eq_zero hnd0
          have hev_div := congrArg (Polynomial.eval (c 0)) hdiv
          rw [hrC] at hev_div
          simp only [lin, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero, hev0] at hev_div
          apply hr_ne
          rw [hrC, hev_div, map_zero]
        let q₁ : L[X] := q /ₘ lin
        have hq_fac : q = lin * q₁ := by rw [← hdiv, hrem0, zero_add]
        have hq₁_ne : q₁ ≠ 0 := by
          intro h0; apply hq_ne; rw [hq_fac, h0, mul_zero]
        have hq₁_deg : q₁.natDegree ≤ d := by
          have hlin_ne : lin ≠ 0 := hmonic.ne_zero
          have hnd := Polynomial.natDegree_mul hlin_ne hq₁_ne
          rw [← hq_fac, Polynomial.natDegree_X_sub_C] at hnd
          omega
        have hc'_inj : Function.Injective (fun m : ℕ => c (m + 1)) :=
          fun m₁ m₂ hm => Nat.succ.inj (hcinj hm)
        obtain ⟨m, hm_ne⟩ := poly_exists_eval_ne_zero_of_injective d hq₁_ne hq₁_deg _ hc'_inj
        refine ⟨m + 1, ?_⟩
        rw [hq_fac, Polynomial.eval_mul]
        have hsub_ne : Polynomial.eval (c (m + 1)) lin ≠ 0 := by
          simp only [lin, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
          intro h0
          exact absurd (hcinj (sub_eq_zero.mp h0)) (Nat.succ_ne_zero m)
        exact mul_ne_zero hsub_ne hm_ne
      · exact ⟨0, hev0⟩

/-- **Full `(c, h)`-Plane Zariski Density from Generic `h ≠ 0` Plus Distinct Abelian Limits
(`X-param.tex` §3.2 "Varying the prime", lines 318–326)**:
let `P ∈ (K[X])[X]` be a bivariate polynomial in `(c, h)` over `[Field K]`, and let `(A n)_{n : ℕ}`
be a sequence of integral-domain curve coordinate rings equipped with coordinates
`(cCurv n, hCurv n) ∈ A n × A n`, base maps `ιK n : K →+* A n`, and abelian-limit specializations
`lim n : A n →+* L` (`[Field L] [CharZero L]`, `(lim n).comp (ιK n) = ιKL`) such that on every
curve:
1. `hCurv n ≠ 0` (`h` does not vanish identically on the `n`-th irreducible character curve),
2. `lim n (hCurv n) = 0` and `(lim n (cCurv n))² = 4 - (2 · (n + 1))⁻¹` (the abelian limit at
   `(s, t) = (2, 2)`), and
3. `P` vanishes identically on `(cCurv n, hCurv n)` in `A n` (`evalBivarCH (ιK n) (cCurv n) (hCurv n) P = 0`).
Then **`P = 0`** (dividing out the largest power of `h` leaves a nonzero constant-in-`h` term
vanishing at infinitely many distinct abelian-limit `c`-values). -/
theorem zariski_dense_of_h_nonvanishing_and_distinct_abelian_limits
    {K L : Type*} [Field K] [Field L] [CharZero L]
    (ιKL : K →+* L)
    (A : ℕ → Type*) [∀ n : ℕ, CommRing (A n)] [∀ n : ℕ, IsDomain (A n)]
    (ιK : ∀ n : ℕ, K →+* A n)
    (lim : ∀ n : ℕ, A n →+* L)
    (hcomp : ∀ n : ℕ, (lim n).comp (ιK n) = ιKL)
    (cCurv hCurv : ∀ n : ℕ, A n)
    (hh_ne : ∀ n : ℕ, hCurv n ≠ 0)
    (hlim_h : ∀ n : ℕ, lim n (hCurv n) = 0)
    (hlim_c : ∀ n : ℕ, (lim n (cCurv n)) ^ 2 = (4 : L) - (2 * ((n + 1 : ℕ) : L))⁻¹)
    {P : (K[X])[X]}
    (hvan : ∀ n : ℕ, evalBivarCH (ιK n) (cCurv n) (hCurv n) P = 0) :
    P = 0 := by
  have hcLim_inj : Function.Injective (fun n : ℕ => lim n (cCurv n)) := by
    intro n₁ n₂ heq
    dsimp only at heq
    have hsq : (lim n₁ (cCurv n₁)) ^ 2 = (lim n₂ (cCurv n₂)) ^ 2 := congrArg (fun x => x ^ 2) heq
    rw [hlim_c n₁, hlim_c n₂] at hsq
    have hsucc := doubleTwist_abelian_limit_injective (K := L)
      (by omega : 1 ≤ n₁ + 1) (by omega : 1 ≤ n₂ + 1) hsq
    omega
  have hind : ∀ (D : ℕ) (Q : (K[X])[X]),
      Q.natDegree ≤ D →
      (∀ n : ℕ, evalBivarCH (ιK n) (cCurv n) (hCurv n) Q = 0) →
      Q = 0 := by
    intro D
    induction D with
    | zero =>
      intro Q hQdeg hQvan
      have hQ0 : Q.natDegree = 0 := Nat.eq_zero_of_le_zero hQdeg
      have hQC : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hQ0
      let q : K[X] := Q.coeff 0
      by_contra hQ_ne
      have hq_ne : q ≠ 0 := by
        intro h0; apply hQ_ne; rw [hQC]; change Polynomial.C q = 0; rw [h0, map_zero]
      have hqL_ne : Polynomial.map ιKL q ≠ 0 :=
        fun h0 => hq_ne ((Polynomial.map_injective ιKL ιKL.injective)
          (h0.trans (Polynomial.map_zero ιKL).symm))
      obtain ⟨n, hn_ne⟩ := poly_exists_eval_ne_zero_of_injective
        (Polynomial.map ιKL q).natDegree hqL_ne (le_refl _) _ hcLim_inj
      have hev_n := congrArg (lim n) (hQvan n)
      have hq_def : Q.coeff 0 = q := rfl
      rw [hQC, hq_def, map_zero] at hev_n
      have hc_ev : evalBivarCH (ιK n) (cCurv n) (hCurv n) (Polynomial.C q) =
          Polynomial.eval₂ (ιK n) (cCurv n) q := by
        simp [evalBivarCH]
      rw [hc_ev, Polynomial.hom_eval₂, hcomp n, ← Polynomial.eval_map] at hev_n
      exact hn_ne hev_n
    | succ D ih =>
      intro Q hQdeg hQvan
      by_cases hQ_ne : Q = 0
      · exact hQ_ne
      · by_cases hc0 : Q.coeff 0 = 0
        · have hdec := poly_decomp_const_add_X_mul_div Q
          rw [hc0, map_zero, zero_add] at hdec
          let Q₁ : (K[X])[X] := Q /ₘ Polynomial.X
          have hQ_fac : Q = Polynomial.X * Q₁ := hdec
          have hQ₁_ne : Q₁ ≠ 0 := by
            intro h0; apply hQ_ne; rw [hQ_fac, h0, mul_zero]
          have hX_ne : (Polynomial.X : (K[X])[X]) ≠ 0 := Polynomial.X_ne_zero
          have hQ₁_deg : Q₁.natDegree ≤ D := by
            have hnd := Polynomial.natDegree_mul hX_ne hQ₁_ne
            rw [← hQ_fac, Polynomial.natDegree_X] at hnd
            omega
          have hQ₁_van : ∀ n : ℕ, evalBivarCH (ιK n) (cCurv n) (hCurv n) Q₁ = 0 := by
            intro n
            have hv := hQvan n
            rw [hQ_fac, map_mul] at hv
            have hX_ev : evalBivarCH (ιK n) (cCurv n) (hCurv n) Polynomial.X = hCurv n := by
              simp [evalBivarCH]
            rw [hX_ev] at hv
            exact (mul_eq_zero.mp hv).resolve_left (hh_ne n)
          exact absurd (ih Q₁ hQ₁_deg hQ₁_van) hQ₁_ne
        · let q : K[X] := Q.coeff 0
          have hq_ne : q ≠ 0 := hc0
          have hqL_ne : Polynomial.map ιKL q ≠ 0 :=
            fun h0 => hq_ne ((Polynomial.map_injective ιKL ιKL.injective)
              (h0.trans (Polynomial.map_zero ιKL).symm))
          obtain ⟨n, hn_ne⟩ := poly_exists_eval_ne_zero_of_injective
            (Polynomial.map ιKL q).natDegree hqL_ne (le_refl _) _ hcLim_inj
          have hdec := poly_decomp_const_add_X_mul_div Q
          have hq_def : Q.coeff 0 = q := rfl
          rw [hq_def] at hdec
          have hev_n := congrArg (lim n) (hQvan n)
          rw [hdec, map_add, map_mul, map_add, map_mul, map_zero] at hev_n
          have hX_ev : lim n (evalBivarCH (ιK n) (cCurv n) (hCurv n) Polynomial.X) = 0 := by
            have hx : evalBivarCH (ιK n) (cCurv n) (hCurv n) Polynomial.X = hCurv n := by
              simp [evalBivarCH]
            rw [hx, hlim_h n]
          have hC_ev : lim n (evalBivarCH (ιK n) (cCurv n) (hCurv n) (Polynomial.C q)) =
              Polynomial.eval (lim n (cCurv n)) (Polynomial.map ιKL q) := by
            have hc_ev : evalBivarCH (ιK n) (cCurv n) (hCurv n) (Polynomial.C q) =
                Polynomial.eval₂ (ιK n) (cCurv n) q := by
              simp [evalBivarCH]
            rw [hc_ev, Polynomial.hom_eval₂, hcomp n, ← Polynomial.eval_map]
          rw [hX_ev, zero_mul, add_zero, hC_ev] at hev_n
          exact absurd hev_n hn_ne
  exact hind P.natDegree P (le_refl _) hvan

/-- **Sharpness — Distinct Abelian-Limit `c²` Values Alone Do Not Force Zariski Density Without
Generic Non-Vanishing of `h`**:
the nonzero polynomial `P(c, h) = h` (`Polynomial.X ∈ (K[X])[X]`) vanishes at every point `(c_n, 0)`
even when `c_n` is an infinite injective sequence (`h = 0` is a proper algebraic curve containing all
the abelian limit points). -/
theorem zariski_density_fails_if_h_vanishes_on_all_curves
    {K : Type*} [CommRing K] [Nontrivial K] (cSeq : ℕ → K) :
    (Polynomial.X : (K[X])[X]) ≠ 0 ∧
      ∀ n : ℕ, evalBivarCH (RingHom.id K) (cSeq n) 0 Polynomial.X = 0 := by
  refine ⟨Polynomial.X_ne_zero, fun n => ?_⟩
  simp [evalBivarCH]

end DoubleTwistChebyshevAndMatrixWord

/-! ## Section 3: Prime-Selection Twist Periodicity & `ℓ`-adic Galois Orbit Survival -/

section PrimeSelectionAndActiveOrbits

/-- **Twist-Exponent Congruence Periodicity (`X-param.tex` §3.4 Prop. `prop:prime-selection`)**:
if `w ∈ G` has order dividing `a` (`w^a = 1`) at the auxiliary algebraic point and
`p ≡ p_star [MOD a]`, then `w^(2 p) = w^(2 p_star)` and `w^(-2 p) = w^(-2 p_star)`, so the exact
same link matrices satisfy the twist-filling condition for every new prime `p` in the congruence
class. -/
theorem periodic_pow_and_zpow_of_modeq {G : Type*} [Group G]
    {w : G} {a p p_star : ℕ} (hw : w ^ a = 1) (hmod : Nat.ModEq a p p_star) :
    w ^ (2 * p) = w ^ (2 * p_star) ∧
      w ^ (-(2 * (p : ℤ))) = w ^ (-(2 * (p_star : ℤ))) := by
  have hpow_mod : ∀ k : ℕ, w ^ k = w ^ (k % a) := by
    intro k
    conv_lhs => rw [(Nat.div_add_mod k a).symm]
    rw [pow_add, pow_mul, hw, one_pow, one_mul]
  have hwp : w ^ p = w ^ p_star := by
    rw [hpow_mod p, hpow_mod p_star, hmod]
  have hw2 : w ^ (2 * p) = w ^ (2 * p_star) := by
    rw [mul_comm 2 p, pow_mul, hwp, ← pow_mul, mul_comm p_star 2]
  refine ⟨hw2, ?_⟩
  have hz : ∀ k : ℕ, w ^ (-(2 * (k : ℤ))) = ((w ^ (2 * k))⁻¹ : G) := by
    intro k
    have hcast : (-(2 * (k : ℤ))) = -((2 * k : ℕ) : ℤ) := by push_cast; ring
    rw [hcast, zpow_neg, zpow_natCast]
  rw [hz p, hz p_star, hw2]

/-- **Simultaneous Prime-Selection CRT Modulus Coprimality (`X-param.tex` §3.4)**:
whenever `ℓ` is prime and `¬ (ℓ ∣ a)`, `a` and `ℓ^i` are coprime for every `i ∈ ℕ` and the
simultaneous congruence system `x ≡ p_star [MOD a]`, `x ≡ 1 [MOD ℓ^i]` admits an explicit solution
via `Nat.chineseRemainder`. -/
theorem crt_prime_selection_existence {ℓ a : ℕ} (hℓ : Nat.Prime ℓ) (hnot : ¬ (ℓ ∣ a))
    (p_star i : ℕ) :
    Nat.Coprime a (ℓ ^ i) ∧
      ∃ x : ℕ, Nat.ModEq a x p_star ∧ Nat.ModEq (ℓ ^ i) x 1 := by
  have hcop1 : Nat.Coprime ℓ a := hℓ.coprime_iff_not_dvd.mpr hnot
  have hcop : Nat.Coprime a (ℓ ^ i) := hcop1.symm.pow_right i
  refine ⟨hcop, ?_⟩
  let sol := Nat.chineseRemainder hcop p_star 1
  exact ⟨sol.1, sol.2.1, sol.2.2⟩

/-- **Dirichlet Prime-Selection Modulus Coprimality Criterion (`X-param.tex` §3.4)**:
any integer `x` solving `x ≡ p_star [MOD a]` and `x ≡ 1 [MOD ℓ^i]` is coprime to the combined
CRT modulus `a * ℓ^i` **if and only if** `Nat.Coprime p_star a`. Note the exact scope boundary:
Chinese remainder + `crt_prime_selection_coprime_modulus` prove existence and coprimality of the
congruence class `x mod (a * ℓ^i)` in Lean, whereas choosing an actual **prime** `p` inside that
coprime arithmetic progression relies separately on Dirichlet's theorem on primes in arithmetic
progressions (and the algebraic orbit-degree theorems below take `Odd p` and `ℓ^i ∣ (p - 1)`
directly without invoking analytic number theory). -/
theorem crt_prime_selection_coprime_modulus {a m x p_star : ℕ}
    (hmod_a : Nat.ModEq a x p_star) (hmod_m : Nat.ModEq m x 1) :
    Nat.Coprime x (a * m) ↔ Nat.Coprime p_star a := by
  have hmod_cop : ∀ {n u v : ℕ}, Nat.ModEq n u v → (Nat.Coprime u n ↔ Nat.Coprime v n) := by
    intro n u v huv
    simp only [Nat.Coprime]
    have h1 : u.gcd n = (u % n).gcd n := by
      rw [Nat.gcd_comm u n, Nat.gcd_rec, Nat.gcd_comm]
    have h2 : v.gcd n = (v % n).gcd n := by
      rw [Nat.gcd_comm v n, Nat.gcd_rec, Nat.gcd_comm]
    rw [h1, h2, huv]
  rw [Nat.coprime_mul_iff_right, hmod_cop hmod_a, hmod_cop hmod_m]
  exact and_iff_left (Nat.coprime_one_left m)

/-- **General `ℓ`-adic Galois Orbit Survival Under `¬ (ℓ ∣ d₀)`
(`X-param.tex` §3.4 Proposition `prop:prime-selection`(3))**:
generalizing `1 ≤ d₀ < ℓ` to `¬ (ℓ ∣ d₀)`: for any odd prime `ℓ ≠ 2`, odd `p` with
`ℓ^i ∣ (p - 1)`, `¬ (ℓ ∣ d₀)`, and `shrinkFactor ∣ d₀ * 2^r` with
`orbitSize * shrinkFactor = (p - 1) / 2`, **`ℓ^i ∣ orbitSize`** (and `1 ≤ i → ℓ ∣ orbitSize`). -/
theorem ell_pow_dvd_orbit_of_not_dvd
    {ℓ p i d₀ r orbitSize shrinkFactor : ℕ}
    (hℓ_prime : Nat.Prime ℓ) (hℓ_ne2 : ℓ ≠ 2)
    (hp_odd : Odd p) (hval : ℓ ^ i ∣ (p - 1))
    (hnot_d0 : ¬ (ℓ ∣ d₀))
    (hprod : orbitSize * shrinkFactor = (p - 1) / 2)
    (hshrink : shrinkFactor ∣ d₀ * 2 ^ r) :
    ℓ ^ i ∣ orbitSize ∧ (1 ≤ i → ℓ ∣ orbitSize) := by
  have hcop_ℓ2 : Nat.Coprime ℓ 2 := by
    refine hℓ_prime.coprime_iff_not_dvd.mpr (fun hdvd2 => ?_)
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd2 with h1 | h2
    · exact hℓ_prime.ne_one h1
    · exact hℓ_ne2 h2
  have h2_half : 2 * ((p - 1) / 2) = p - 1 := by
    obtain ⟨m, rfl⟩ := hp_odd
    omega
  have h_half : ℓ ^ i ∣ (p - 1) / 2 := by
    rw [← h2_half] at hval
    exact (hcop_ℓ2.pow_left i).dvd_of_dvd_mul_left hval
  have hcop_ℓd0 : Nat.Coprime ℓ d₀ := hℓ_prime.coprime_iff_not_dvd.mpr hnot_d0
  have hcop_tower : Nat.Coprime (ℓ ^ i) (d₀ * 2 ^ r) :=
    (hcop_ℓd0.mul_right (hcop_ℓ2.pow_right r)).pow_left i
  have hcop_shrink : Nat.Coprime (ℓ ^ i) shrinkFactor :=
    hcop_tower.coprime_dvd_right hshrink
  have hdvd_orb : ℓ ^ i ∣ orbitSize := by
    rw [← hprod, mul_comm] at h_half
    exact hcop_shrink.dvd_of_dvd_mul_left h_half
  refine ⟨hdvd_orb, fun hi => dvd_trans (dvd_pow_self ℓ (by omega : i ≠ 0)) hdvd_orb⟩

/-- **Field-Extension Tower & Compositum Derivation of `ℓ^i ∣ [L : K]`
(`X-param.tex` §3.4 Proposition `prop:prime-selection`(3))**:
derives Galois-orbit divisibility directly from genuine field extensions without pre-assuming
`orbitSize * shrinkFactor = (p - 1) / 2`: let `E / F₀` be a field extension of degree
`Module.finrank F₀ E = (p - 1) / 2` (such as the real cyclotomic extension `F₀(ξ + ξ⁻¹)` for odd
`p` with `ℓ^i ∣ (p - 1)`), let `K₁ / F₀` satisfy `¬ (ℓ ∣ Module.finrank F₀ K₁)` (e.g.
`1 ≤ Module.finrank F₀ K₁ < ℓ`), let `K / K₁` be a tower of `r` quadratic extensions
(`Module.finrank K₁ K ∣ 2^r`), and let `L` be *any* common extension field containing `E` and `K`
(such as `L = K(ξ + ξ⁻¹)`, where `Module.finrank K L` is the size of the `Gal(K̄ / K)`-orbit of
`ξ + ξ⁻¹`). Then **`ℓ^i ∣ Module.finrank K L`** (and `1 ≤ i → ℓ ∣ Module.finrank K L`). -/
theorem field_tower_compositum_galois_orbit_dvd
    (F₀ K₁ K E L : Type*)
    [Field F₀] [Field K₁] [Field K] [Field E] [Field L]
    [Algebra F₀ K₁] [Algebra F₀ K] [Algebra K₁ K] [IsScalarTower F₀ K₁ K]
    [Algebra F₀ E] [Algebra F₀ L] [Algebra E L] [Algebra K L]
    [IsScalarTower F₀ E L] [IsScalarTower F₀ K L]
    {ℓ p i r : ℕ}
    (hℓ_prime : Nat.Prime ℓ) (hℓ_ne2 : ℓ ≠ 2)
    (hp_odd : Odd p) (hval : ℓ ^ i ∣ (p - 1))
    (hdegE : Module.finrank F₀ E = (p - 1) / 2)
    (hnot_d0 : ¬ (ℓ ∣ Module.finrank F₀ K₁))
    (hquad : Module.finrank K₁ K ∣ 2 ^ r) :
    ℓ ^ i ∣ Module.finrank K L ∧ (1 ≤ i → ℓ ∣ Module.finrank K L) := by
  have hcop_ℓ2 : Nat.Coprime ℓ 2 := by
    refine hℓ_prime.coprime_iff_not_dvd.mpr (fun hdvd2 => ?_)
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd2 with h1 | h2
    · exact hℓ_prime.ne_one h1
    · exact hℓ_ne2 h2
  have h2_half : 2 * ((p - 1) / 2) = p - 1 := by
    obtain ⟨m, rfl⟩ := hp_odd
    omega
  have h_half : ℓ ^ i ∣ (p - 1) / 2 := by
    rw [← h2_half] at hval
    exact (hcop_ℓ2.pow_left i).dvd_of_dvd_mul_left hval
  have hK_tower : Module.finrank F₀ K₁ * Module.finrank K₁ K = Module.finrank F₀ K :=
    Module.finrank_mul_finrank F₀ K₁ K
  have hcop_d0 : Nat.Coprime ℓ (Module.finrank F₀ K₁) :=
    hℓ_prime.coprime_iff_not_dvd.mpr hnot_d0
  have hcop_quad : Nat.Coprime ℓ (Module.finrank K₁ K) :=
    (hcop_ℓ2.pow_right r).coprime_dvd_right hquad
  have hcop_FK : Nat.Coprime (ℓ ^ i) (Module.finrank F₀ K) := by
    rw [← hK_tower]
    exact (hcop_d0.mul_right hcop_quad).pow_left i
  have hdiamond : Module.finrank F₀ K * Module.finrank K L =
      Module.finrank F₀ E * Module.finrank E L :=
    (Module.finrank_mul_finrank F₀ K L).trans (Module.finrank_mul_finrank F₀ E L).symm
  have hdvd_prod : ℓ ^ i ∣ Module.finrank F₀ K * Module.finrank K L := by
    rw [hdiamond, hdegE]
    exact dvd_mul_of_dvd_left h_half (Module.finrank E L)
  have hdvd_KL : ℓ ^ i ∣ Module.finrank K L :=
    hcop_FK.dvd_of_dvd_mul_left hdvd_prod
  refine ⟨hdvd_KL, fun hi => dvd_trans (dvd_pow_self ℓ (by omega : i ≠ 0)) hdvd_KL⟩

/-- **Non-Vacuous Finite-Dimensional Field-Tower & Compositum Galois Orbit Lower Bound
(`X-param.tex` §3.4 Proposition `prop:prime-selection`(3))**:
under `[Module.Finite F₀ L]` (ruling out Mathlib's infinite-dimensional sentinel
`Module.finrank K L = 0`, for which `ℓ^i ∣ 0` would hold vacuously), `0 < Module.finrank K L`,
**`ℓ^i ∣ Module.finrank K L`**, **`ℓ^i ≤ Module.finrank K L`**, and whenever `1 ≤ i`,
**`ℓ ≤ Module.finrank K L`** and **`3 ≤ Module.finrank K L`**. -/
theorem finite_field_tower_compositum_galois_orbit_dvd_and_le
    (F₀ K₁ K E L : Type*)
    [Field F₀] [Field K₁] [Field K] [Field E] [Field L]
    [Algebra F₀ K₁] [Algebra F₀ K] [Algebra K₁ K] [IsScalarTower F₀ K₁ K]
    [Algebra F₀ E] [Algebra F₀ L] [Algebra E L] [Algebra K L]
    [IsScalarTower F₀ E L] [IsScalarTower F₀ K L]
    [Module.Finite F₀ L]
    {ℓ p i r : ℕ}
    (hℓ_prime : Nat.Prime ℓ) (hℓ_ne2 : ℓ ≠ 2)
    (hp_odd : Odd p) (hval : ℓ ^ i ∣ (p - 1))
    (hdegE : Module.finrank F₀ E = (p - 1) / 2)
    (hnot_d0 : ¬ (ℓ ∣ Module.finrank F₀ K₁))
    (hquad : Module.finrank K₁ K ∣ 2 ^ r) :
    0 < Module.finrank K L ∧
      ℓ ^ i ∣ Module.finrank K L ∧
      ℓ ^ i ≤ Module.finrank K L ∧
      (1 ≤ i → ℓ ≤ Module.finrank K L ∧ 3 ≤ Module.finrank K L) := by
  have hdvd := field_tower_compositum_galois_orbit_dvd F₀ K₁ K E L
    hℓ_prime hℓ_ne2 hp_odd hval hdegE hnot_d0 hquad
  have hFL_pos : 0 < Module.finrank F₀ L := Module.finrank_pos
  have hKL_pos : 0 < Module.finrank K L := by
    have hmul : Module.finrank F₀ K * Module.finrank K L = Module.finrank F₀ L :=
      Module.finrank_mul_finrank F₀ K L
    rcases Nat.eq_zero_or_pos (Module.finrank K L) with h0 | hpos
    · rw [h0, mul_zero] at hmul
      omega
    · exact hpos
  have hle_pow : ℓ ^ i ≤ Module.finrank K L := Nat.le_of_dvd hKL_pos hdvd.1
  have hℓ_ge3 : 3 ≤ ℓ := by
    have hge2 : 2 ≤ ℓ := hℓ_prime.two_le
    omega
  refine ⟨hKL_pos, hdvd.1, hle_pow, fun hi => ?_⟩
  have hℓ_le : ℓ ≤ Module.finrank K L := Nat.le_of_dvd hKL_pos (hdvd.2 hi)
  exact ⟨hℓ_le, le_trans hℓ_ge3 hℓ_le⟩

/-- **Exact `ℓ`-adic Galois Orbit Survival Across Cyclotomic Composita and Quadratic Towers
(`X-param.tex` §3.4 Proposition `prop:prime-selection`(3))**:
let `ℓ` be an odd prime (`ℓ ≠ 2`), let `p` be an odd number (`Odd p`) with `ℓ^i ∣ (p - 1)`
(`v_ℓ(p - 1) ≥ i`), let `d₀` (`1 ≤ d₀ < ℓ`) be the normal-closure degree of the base coefficient
field `k₀`, and let `r ∈ ℕ` be the height of the subsequent tower of quadratic extensions defining
the recipient field `k`. For any degree factorization `orbitSize * shrinkFactor = (p - 1) / 2`
where `shrinkFactor ∣ d₀ * 2^r`, **`ℓ^i ∣ orbitSize`** (and for `1 ≤ i`, **`ℓ ∣ orbitSize`**). -/
theorem ell_pow_dvd_orbit_across_compositum_and_quad_tower
    {ℓ p i d₀ r orbitSize shrinkFactor : ℕ}
    (hℓ_prime : Nat.Prime ℓ) (hℓ_ne2 : ℓ ≠ 2)
    (hp_odd : Odd p) (hval : ℓ ^ i ∣ (p - 1))
    (hd0_pos : 1 ≤ d₀) (hd0_lt : d₀ < ℓ)
    (hprod : orbitSize * shrinkFactor = (p - 1) / 2)
    (hshrink : shrinkFactor ∣ d₀ * 2 ^ r) :
    ℓ ^ i ∣ orbitSize ∧ (1 ≤ i → ℓ ∣ orbitSize) := by
  have hcop_ℓ2 : Nat.Coprime ℓ 2 := by
    refine hℓ_prime.coprime_iff_not_dvd.mpr (fun hdvd2 => ?_)
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd2 with h1 | h2
    · exact hℓ_prime.ne_one h1
    · exact hℓ_ne2 h2
  have h2_half : 2 * ((p - 1) / 2) = p - 1 := by
    obtain ⟨m, rfl⟩ := hp_odd
    omega
  have h_half : ℓ ^ i ∣ (p - 1) / 2 := by
    rw [← h2_half] at hval
    exact (hcop_ℓ2.pow_left i).dvd_of_dvd_mul_left hval
  have hcop_ℓd0 : Nat.Coprime ℓ d₀ := by
    refine hℓ_prime.coprime_iff_not_dvd.mpr (fun hdvd => ?_)
    exact Nat.not_le_of_lt hd0_lt (Nat.le_of_dvd hd0_pos hdvd)
  have hcop_tower : Nat.Coprime (ℓ ^ i) (d₀ * 2 ^ r) :=
    (hcop_ℓd0.mul_right (hcop_ℓ2.pow_right r)).pow_left i
  have hcop_shrink : Nat.Coprime (ℓ ^ i) shrinkFactor :=
    hcop_tower.coprime_dvd_right hshrink
  have hdvd_orb : ℓ ^ i ∣ orbitSize := by
    rw [← hprod, mul_comm] at h_half
    exact hcop_shrink.dvd_of_dvd_mul_left h_half
  refine ⟨hdvd_orb, fun hi => ?_⟩
  have h1 : ℓ ∣ ℓ ^ i := dvd_pow_self ℓ (by omega : i ≠ 0)
  exact dvd_trans h1 hdvd_orb

/-- **Sharpness of Both `ℓ ≠ 2` and `d₀ < ℓ` (`¬ ℓ ∣ d₀`) in `prop:prime-selection`(3)**:
1. If `ℓ = 2` (`p = 5`, `i = 1`, `d₀ = 1`, `r = 1`), a single quadratic extension (`shrinkFactor = 2
   ∣ 1 · 2¹`) collapses `(p - 1) / 2 = 2` to `orbitSize = 1` (`¬ 2 ∣ 1`).
2. If `d₀ = ℓ` (`ℓ = 3`, `p = 7`, `i = 1`, `d₀ = 3`, `r = 0`), adjoining `k₀` (`shrinkFactor = 3
   ∣ 3 · 2⁰`) collapses `(p - 1) / 2 = 3` to `orbitSize = 1` (`¬ 3 ∣ 1`). -/
theorem orbit_divisibility_sharpness_witnesses :
    (Nat.Prime 2 ∧ Odd 5 ∧ 2 ^ 1 ∣ (5 - 1) ∧ 1 * 2 = (5 - 1) / 2 ∧ 2 ∣ 1 * 2 ^ 1 ∧ ¬ (2 ∣ 1)) ∧
      (Nat.Prime 3 ∧ 3 ≠ 2 ∧ Odd 7 ∧ 3 ^ 1 ∣ (7 - 1) ∧
        1 * 3 = (7 - 1) / 2 ∧ 3 ∣ 3 * 2 ^ 0 ∧ ¬ (3 ∣ 1)) := by
  refine ⟨⟨Nat.prime_two, ⟨2, rfl⟩, by decide, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, ⟨3, rfl⟩, by decide, by decide, by decide, by decide⟩⟩

end PrimeSelectionAndActiveOrbits

/-! ## Section 4: Narrow Heegaard Pants Markings & Multiquadratic Sign-Character Independence -/

section NarrowPantsMarkings

/-- **Reducible Upper-Triangular Pants Eigenvalue-Ratio Obstruction
(`X-param.tex` §3.5 lines 799–803)**:
for any upper-triangular `2 × 2` matrices `A, B, C` over a commutative ring `R` (`A 1 0 = B 1 0 =
C 1 0 = 0`) satisfying the pair-of-pants boundary relation `A * B * C = 1`, their upper-left
eigenvalues multiply to `1` (`A 0 0 * B 0 0 * C 0 0 = 1`), and for determinant-one triples their
eigenvalue ratios `ρ_A = (A 0 0)²`, `ρ_B = (B 0 0)²`, `ρ_C = (C 0 0)²` satisfy the nontrivial
multiplicative relation `ρ_A * ρ_B * ρ_C = 1`. -/
theorem upper_triangular_pants_eigenvalue_ratios_prod_one {R : Type*} [CommRing R]
    (A B C : Matrix (Fin 2) (Fin 2) R)
    (hA : A 1 0 = 0) (hB : B 1 0 = 0) (hC : C 1 0 = 0)
    (hpants : A * B * C = 1) :
    A 0 0 * B 0 0 * C 0 0 = 1 ∧
      A 1 1 * B 1 1 * C 1 1 = 1 ∧
      (A 0 0 ^ 2) * (B 0 0 ^ 2) * (C 0 0 ^ 2) = 1 := by
  have h00 := congrFun (congrFun hpants 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq, hB, hC,
    mul_zero, add_zero] at h00
  have h11 := congrFun (congrFun hpants 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq, hA, hB,
    mul_zero, zero_mul, zero_add] at h11
  refine ⟨h00, h11, ?_⟩
  linear_combination (A 0 0 * B 0 0 * C 0 0 + 1) * h00

/-- **Linear Independence of Nonzero Eigenvectors Under Pairwise Distinct `{±1}` Galois Characters
(`X-param.tex` §3.5 Proposition `prop:narrow-marking`, lines 982–994)**:
over any field `F` with `(2 : F) ≠ 0` (such as `ℚ` on `(Eˣ / k̄ˣ) ⊗_ℤ ℚ`), if a group or test family
`G` acts `F`-linearly on `V` via `act : G → (V →ₗ[F] V)` and nonzero vectors `v : ι → V` transform
by pairwise distinct `{±1}` sign characters `χ : ι → G → Bool` (`Function.Injective χ`,
`act g (v i) = boolSign (χ i g) • v i`), then `v` is `F`-linearly independent. -/
theorem distinct_sign_characters_linearIndependent
    {ι F V G : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    [AddCommGroup V] [Module F V]
    (act : G → (V →ₗ[F] V))
    (χ : ι → G → Bool) (hχ_inj : Function.Injective χ)
    (v : ι → V) (hv_ne : ∀ i : ι, v i ≠ 0)
    (heig : ∀ (g : G) (i : ι), act g (v i) = (boolSign (χ i g) : F) • v i) :
    LinearIndependent F v := by
  classical
  rw [linearIndependent_iff']
  have hind : ∀ (k : ℕ) (s : Finset ι), s.card = k →
      ∀ (c : ι → F), ∑ i ∈ s, c i • v i = 0 → ∀ i ∈ s, c i = 0 := by
    intro k
    induction k with
    | zero =>
      intro s hs _ _ i hi
      rw [Finset.card_eq_zero.mp hs] at hi
      simp at hi
    | succ k ih =>
      intro s hs c hsum i₀ hi₀
      by_cases hsingle : ∀ j ∈ s, j = i₀
      · have hsum_eq : (∑ i ∈ s, c i • v i) = c i₀ • v i₀ := by
          rw [Finset.sum_eq_single i₀]
          · intro j hj hne
            exact absurd (hsingle j hj) hne
          · intro hnot
            exact absurd hi₀ hnot
        rw [hsum_eq] at hsum
        exact (smul_eq_zero.mp hsum).resolve_right (hv_ne i₀)
      · obtain ⟨i₁, hi₁_imp⟩ := Classical.not_forall.mp hsingle
        obtain ⟨hi₁, hne10⟩ := Classical.not_imp.mp hi₁_imp
        have hχ_ne : χ i₀ ≠ χ i₁ := fun h => hne10 (hχ_inj h).symm
        have hex_g : ∃ g : G, χ i₀ g ≠ χ i₁ g :=
          Classical.not_forall.mp (fun hall => hχ_ne (funext hall))
        obtain ⟨g, hg⟩ := hex_g
        let s₁ : F := boolSign (χ i₁ g)
        let c' : ι → F := fun i => c i * ((boolSign (χ i g) : F) - s₁)
        have hsum_sub : ∑ i ∈ s.erase i₁, c' i • v i = 0 := by
          have hact : act g (∑ i ∈ s, c i • v i) - s₁ • (∑ i ∈ s, c i • v i) = 0 := by
            rw [hsum, map_zero, smul_zero, sub_zero]
          rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib] at hact
          have hact' : ∑ i ∈ s, c' i • v i = 0 := by
            rw [← hact]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [map_smul, heig g i, smul_smul, smul_smul, ← sub_smul]
            congr 1
            dsimp only [c']
            ring
          rw [← Finset.add_sum_erase s (fun i => c' i • v i) hi₁] at hact'
          have hc1 : c' i₁ = 0 := by dsimp only [c', s₁]; ring
          rw [hc1, zero_smul, zero_add] at hact'
          exact hact'
        have hcard_er : (s.erase i₁).card = k := by
          have h1 := Finset.card_erase_of_mem hi₁
          omega
        have hi0_er : i₀ ∈ s.erase i₁ :=
          Finset.mem_erase.mpr ⟨fun h => hne10 h.symm, hi₀⟩
        have hc'0 : c' i₀ = 0 := ih (s.erase i₁) hcard_er c' hsum_sub i₀ hi0_er
        have hdiff_ne : (boolSign (χ i₀ g) : F) - s₁ ≠ 0 := by
          dsimp only [s₁]
          cases h0b : χ i₀ g <;> cases h1b : χ i₁ g
          · exact absurd (h0b.trans h1b.symm) hg
          · simp only [boolSign, Bool.false_eq_true, ↓reduceIte]
            intro hneg
            have : (2 : F) = 0 := by linear_combination -hneg
            exact h2 this
          · simp only [boolSign, Bool.false_eq_true, ↓reduceIte]
            intro hpos
            have : (2 : F) = 0 := by linear_combination hpos
            exact h2 this
          · exact absurd (h0b.trans h1b.symm) hg
        exact (mul_eq_zero.mp hc'0).resolve_right hdiff_ne
  intro s c hsum i hi
  exact hind s.card s rfl c hsum i hi

end NarrowPantsMarkings

/-! ## Section 5: Separated-Ray `k[r]` (`|r| = (-2, 2)`) Relative-Bound Lifting -/

section SeparatedRayReduction

/-- Bidegree `(-2, 2)` of the separated-ray parameter `r ∈ k[r]` (`X-positive.tex` §10.1 &
Lemma `lem:positive-ray`). -/
def bidegreeRayR : ℤ × ℤ :=
  (-2, 2)

/-- Multiplication by `r` preserves total degree `δ = h + q` (`δ(-2, 2) = 0`) while lowering
cohomological degree `h` by `2` (so division by `r` raises `h` by `2`). -/
theorem deltaGrade_bidegreeRayR :
    deltaGrade bidegreeRayR = 0 ∧
      ∀ h q : ℤ, deltaGrade (h + 2, q - 2) = deltaGrade (h, q) := by
  unfold deltaGrade bidegreeRayR
  exact ⟨by decide, fun _ _ => by omega⟩

/-- **`r^n`-Torsion Fiber Tower `δ`-Bound (`X-positive.tex` Lemma `lem:positive-ray`, part 1)**:
if `K 1` (the single-step `r`-reduction fiber, tensoring over `A / r` with `M / r`) vanishes in
`δ < j`, and each `r^(n+1)`-fiber fits into a `δ`-preserving exact sequence
`K n δ →+ K (n + 1) δ →+ K 1 δ`, then `K n δ` vanishes in `δ < j` for every `n ≥ 1`. -/
theorem ray_torsion_tower_vanishing
    (K : ℕ → ℤ → Type*) [∀ (n : ℕ) (δ : ℤ), AddCommGroup (K n δ)]
    (ιStep : ∀ (n : ℕ) (δ : ℤ), K n δ →+ K (n + 1) δ)
    (πStep : ∀ (n : ℕ) (δ : ℤ), K (n + 1) δ →+ K 1 δ)
    (hexact : ∀ (n : ℕ) (δ : ℤ) (x : K (n + 1) δ),
      πStep n δ x = 0 → ∃ y : K n δ, ιStep n δ y = x)
    {j : ℤ} (hK1 : ∀ δ : ℤ, δ < j → ∀ w : K 1 δ, w = 0) :
    ∀ (n : ℕ), 1 ≤ n → ∀ (δ : ℤ), δ < j → ∀ x : K n δ, x = 0 := by
  have hind : ∀ (m : ℕ) (δ : ℤ), δ < j → ∀ x : K (m + 1) δ, x = 0 := by
    intro m
    induction m with
    | zero => exact hK1
    | succ m ih =>
      intro δ hδ x
      have hπ0 : πStep (m + 1) δ x = 0 := hK1 δ hδ (πStep (m + 1) δ x)
      obtain ⟨y, rfl⟩ := hexact (m + 1) δ x hπ0
      rw [ih δ hδ y, map_zero]
  intro n hn δ hδ x
  rcases n with _ | m
  · omega
  · exact hind m δ hδ x

/-- **Separated-Ray Special-Fiber Relative-Bound Lifting (`X-positive.tex` Lemma `lem:positive-ray`)**:
let `Z h q` be the bigraded cohomology of `Y_l ⊗_A M` and `Q h q` the bigraded cohomology of its
special-fiber reduction `(Y_l / r) ⊗_{A/r} (M / r)`, linked by `r`-multiplication
`rMul h q : Z (h + 2) (q - 2) →+ Z h q` (of bidegree `(-2, 2)`) and reduction
`red h q : Z h q →+ Q h q` exact at `Z h q`. If:
1. The special fiber `Q` is supported in `δ = h + q ≥ j` (`∀ h q, h + q < j → ∀ w : Q h q, w = 0`),
   and
2. `Z` is bounded above in cohomological degree `h` at every `δ < j`
   (`∀ δ < j, ∃ hMax, ∀ h q, h + q = δ → hMax < h → ∀ z : Z h q, z = 0`),
then **`Z` vanishes identically in `δ = h + q < j`** (transferring the single-color `r = 0` relative
bound `j` to the multi-color separated ray over `k[r]`). -/
theorem separated_ray_relative_bound_lift
    (Z Q : ℤ → ℤ → Type*)
    [∀ h q : ℤ, AddCommGroup (Z h q)] [∀ h q : ℤ, AddCommGroup (Q h q)]
    (rMul : ∀ h q : ℤ, Z (h + 2) (q - 2) →+ Z h q)
    (red : ∀ h q : ℤ, Z h q →+ Q h q)
    (hexact : ∀ (h q : ℤ) (z : Z h q),
      red h q z = 0 → ∃ y : Z (h + 2) (q - 2), rMul h q y = z)
    {j : ℤ}
    (hQ_bound : ∀ h q : ℤ, h + q < j → ∀ w : Q h q, w = 0)
    (hZ_upper : ∀ δ : ℤ, δ < j →
      ∃ hMax : ℤ, ∀ h q : ℤ, h + q = δ → hMax < h → ∀ z : Z h q, z = 0) :
    ∀ h q : ℤ, h + q < j → ∀ z : Z h q, z = 0 := by
  intro h₀ q₀ hlt z₀
  let δ : ℤ := h₀ + q₀
  obtain ⟨hMax, hvan⟩ := hZ_upper δ hlt
  have hstep : ∀ (steps : ℕ) (h q : ℤ),
      h + q = δ → hMax - (steps : ℤ) < h → ∀ z : Z h q, z = 0 := by
    intro steps
    induction steps with
    | zero =>
      intro h q hδ hgt z
      simp only [Nat.cast_zero, sub_zero] at hgt
      exact hvan h q hδ hgt z
    | succ steps ih =>
      intro h q hδ hgt z
      have hhq_lt : h + q < j := by linarith
      have hred0 : red h q z = 0 := hQ_bound h q hhq_lt (red h q z)
      obtain ⟨y, rfl⟩ := hexact h q z hred0
      have hy0 : y = 0 := ih (h + 2) (q - 2) (by omega) (by push_cast at hgt ⊢; omega) y
      rw [hy0, map_zero]
  let N : ℕ := (hMax - h₀ + 1).toNat
  have hN_gt : hMax - (N : ℤ) < h₀ := by omega
  exact hstep N h₀ q₀ rfl hN_gt z₀

/-- **Sharpness — Necessity of Upper `h`-Boundedness in `separated_ray_relative_bound_lift`**:
on the `r`-periodic Laurent model `Z h q = ℤ` (`rMul = id`) with trivial reduction `Q h q = ZMod 1`
(`red = 0`), `Q` vanishes everywhere (`h + q < 1`) and exactness holds at every `(h, q)`, yet
`(1 : Z 0 0) ≠ 0` at `0 + 0 < 1` because `Z` is unbounded above in `h`. -/
theorem separated_ray_unbounded_h_counterexample :
    let Z : ℤ → ℤ → Type := fun _ _ => ℤ
    let Q : ℤ → ℤ → Type := fun _ _ => ZMod 1
    let rMul : ∀ h q : ℤ, Z (h + 2) (q - 2) →+ Z h q := fun _ _ => AddMonoidHom.id ℤ
    let red : ∀ h q : ℤ, Z h q →+ Q h q := fun _ _ => 0
    (∀ (h q : ℤ) (z : Z h q), red h q z = 0 → ∃ y : Z (h + 2) (q - 2), rMul h q y = z) ∧
      (∀ h q : ℤ, h + q < 1 → ∀ w : Q h q, w = 0) ∧
      ((0 : ℤ) + 0 < 1 ∧ (1 : Z 0 0) ≠ 0) := by
  dsimp only
  refine ⟨fun _ _ z _ => ⟨z, rfl⟩, fun _ _ _ w => Subsingleton.elim w 0, by omega, one_ne_zero⟩

end SeparatedRayReduction

end TruthMines.SmoothPoincare4D

end
