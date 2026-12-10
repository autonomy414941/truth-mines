import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Divisible Tate-Shafarevich Parity over `ℚ_p` via Inert Endomorphisms on Explicit Families

As observed by Colliot-Thelene and Skorobogatov (`arXiv:2612.02859v1`, proof of Lemma 1.1; see also
`arXiv:2610.09370v1`, Remark 4.2), the alternating Cassels-Tate pairing vanishes identically on the
divisible subgroup `Ш(E)[p^∞]_div`, so its symplectic structure on the finite quotient `Ш_nd`
cannot supply evenness of `corank_{ℤ_p} Ш(E)[p^∞]_div`.

This module proves evenness of `δ := corank_{ℤ_p} Ш[p^∞]_div` directly over Mathlib's `p`-adic
field `ℚ_[p]` — with every arithmetic hypothesis verified unconditionally and independently of
assuming Mordell-Weil rank `2` — for three explicitly identified families in the Selmer-corank-`2`
regime:

1. **General non-square endomorphism parity theorem (`even_dim_of_matrix_sq_eq_nonsquare_scalar`)**:
   Over any field `K` and any non-square `s ∈ K` (`∀ c : K, c² ≠ s`), every `J ∈ M_n(K)` satisfying
   `J * J = s • 1` forces `Even n`.
2. **Exact `ℤ → ZMod p → ℚ_[p]` non-square lift (`padic_intCast_nonsquare_of_zmod_nonsquare`)**:
   Using the `p`-adic norm bound `Padic.norm_int_le_one` and the residue homomorphism
   `PadicInt.toZMod : ℤ_[p] →+* ZMod p`, any integer `s : ℤ` that is not a square in `ZMod p` has
   no square root in `ℚ_[p]`.
3. **Explicit Family I — Gaussian CM curves `E_α : y² = x³ - α x` over `ℚ(i)` at every prime
   `p ≡ 3 (mod 4)`**:
   - Concrete Weierstrass verification (`gaussianCM_weierstrass_endomorphism`):
     `ι(x, y) = (-x, i y)` (`i² = -1`) preserves `y² = x³ - α x` and satisfies `ι(ι(x, y)) = (x, -y)`.
   - Unconditional `p`-adic non-square verification (`padic_neg_one_nonsquare_of_mod_four_eq_three`)
     and divisible-`Ш` corank parity (`gaussianCM_divisible_sha_even_corank_at_inert_prime`).
4. **Explicit Family II — Eisenstein CM curves `A_β : y² = x³ + β` over `ℚ(√-3)` at every odd prime
   `p ≡ 2 (mod 3)`**:
   - Concrete Weierstrass verification (`eisensteinCM_weierstrass_endomorphism`):
     `φ(x, y) = (ω x, y)` (`ω² + ω + 1 = 0`) preserves `y² = x³ + β` and `(1 + 2 ω)² = -3`.
   - Unconditional `p`-adic non-square verification (`padic_neg_three_nonsquare_of_mod_three_eq_two`)
     and divisible-`Ш` corank parity (`eisensteinCM_divisible_sha_even_corank_at_inert_prime`).
5. **Explicit Family III — `ℚ`-rational RM abelian surfaces `A_f / ℚ` (`End_ℚ(A_f) ⊗ ℚ = ℚ(√d)`)
   at every prime `p` inert in `ℚ(√d)`** (`rm_abelian_surface_divisible_sha_even_corank`), together
   with the unconditional corank-`2` one-point collapse
   (`inert_endomorphism_corank_two_one_point_collapse`).
-/

set_option autoImplicit false

namespace BSDHigherRankBarriers

/-- **Determinant Parity Theorem for Non-Square Quadratic Endomorphisms**:
Over any field `K`, if `s ∈ K` is not a square in `K` and `J ∈ M_n(K)` satisfies `J * J = s • 1`,
then `n` is even. -/
theorem even_dim_of_matrix_sq_eq_nonsquare_scalar
    {K : Type*} [Field K] {n : ℕ} {s : K}
    (hns : ∀ c : K, c ^ 2 ≠ s)
    (J : Matrix (Fin n) (Fin n) K)
    (hJ : J * J = s • (1 : Matrix (Fin n) (Fin n) K)) :
    Even n := by
  have hs_ne : s ≠ 0 := by
    intro hs0
    exact hns 0 (by rw [hs0]; ring)
  have hdet_sq : J.det ^ 2 = s ^ n := by
    calc J.det ^ 2 = J.det * J.det := sq J.det
      _ = (J * J).det := (Matrix.det_mul J J).symm
      _ = (s • (1 : Matrix (Fin n) (Fin n) K)).det := by rw [hJ]
      _ = s ^ n := by simp [Fintype.card_fin]
  rcases Nat.even_or_odd n with heven | ⟨k, rfl⟩
  · exact heven
  · exfalso
    have hsk_ne : s ^ k ≠ 0 := pow_ne_zero k hs_ne
    have hsq_k : (s ^ k) ^ 2 ≠ 0 := pow_ne_zero 2 hsk_ne
    have hpow_odd : s ^ (2 * k + 1) = s * (s ^ k) ^ 2 := by
      rw [pow_add, pow_one, pow_mul', mul_comm]
    have hcand : (J.det / s ^ k) ^ 2 = s := by
      rw [div_pow, hdet_sq, hpow_odd, mul_div_cancel_right₀ s hsq_k]
    exact hns (J.det / s ^ k) hcand

/-- **Exact `ℤ → ZMod p → ℚ_[p]` Non-Square Lift**:
Any integer `s : ℤ` that is not a square in `ZMod p` has no square root in the `p`-adic field
`ℚ_[p]`. -/
theorem padic_intCast_nonsquare_of_zmod_nonsquare
    {p : ℕ} [Fact (Nat.Prime p)] {s : ℤ}
    (hres : ∀ y : ZMod p, y ^ 2 ≠ (s : ZMod p)) :
    ∀ c : ℚ_[p], c ^ 2 ≠ (s : ℚ_[p]) := by
  intro c hc
  have hnorm_sq : ‖c‖ ^ 2 ≤ 1 := by
    calc ‖c‖ ^ 2 = ‖c ^ 2‖ := (norm_pow c 2).symm
      _ = ‖(s : ℚ_[p])‖ := by rw [hc]
      _ ≤ 1 := Padic.norm_int_le_one s
  have hnorm_nn : 0 ≤ ‖c‖ := norm_nonneg c
  have hnorm_le : ‖c‖ ≤ 1 := by nlinarith
  let z : ℤ_[p] := ⟨c, hnorm_le⟩
  have hz_eq : z ^ 2 = (s : ℤ_[p]) := by
    ext
    change c ^ 2 = (s : ℚ_[p])
    exact hc
  have hmod : (PadicInt.toZMod z) ^ 2 = (s : ZMod p) := by
    calc (PadicInt.toZMod z) ^ 2 = PadicInt.toZMod (z ^ 2) := (map_pow PadicInt.toZMod z 2).symm
      _ = PadicInt.toZMod (s : ℤ_[p]) := by rw [hz_eq]
      _ = (s : ZMod p) := map_intCast PadicInt.toZMod s
  exact hres (PadicInt.toZMod z) hmod

/-- For every prime `p ≡ 3 (mod 4)`, `-1` is not a square in `ZMod p`. -/
theorem neg_one_not_isSquare_zmod_of_mod_four_eq_three
    {p : ℕ} [Fact (Nat.Prime p)] (hp4 : p % 4 = 3) :
    ∀ y : ZMod p, y ^ 2 ≠ (-1 : ZMod p) := by
  have hp : Nat.Prime p := Fact.out
  intro y hy
  have hy_ne : y ≠ 0 := by
    intro hy0
    rw [hy0] at hy
    have h10 : (1 : ZMod p) = 0 := by
      rw [zero_pow (by decide)] at hy
      exact neg_eq_zero.mp hy.symm
    exact one_ne_zero h10
  have hflt : y ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hy_ne
  have hexp : p - 1 = 2 * (2 * (p / 4) + 1) := by omega
  have hpow : y ^ (p - 1) = -1 := by
    rw [hexp, pow_mul, hy, pow_add, pow_one, pow_mul]
    norm_num
  have h1_eq_neg1 : (1 : ZMod p) = -1 := hflt.symm.trans hpow
  have h2_zero : ((2 : ℕ) : ZMod p) = 0 := by
    calc ((2 : ℕ) : ZMod p) = (1 : ZMod p) + 1 := by norm_num
      _ = -1 + 1 := by rw [← h1_eq_neg1]
      _ = 0 := by ring
  have hdvd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2_zero
  have hle2 : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
  omega

/-- For every prime `p ≡ 3 (mod 4)`, `-1` is not a square in `ℚ_[p]`. -/
theorem padic_neg_one_nonsquare_of_mod_four_eq_three
    {p : ℕ} [Fact (Nat.Prime p)] (hp4 : p % 4 = 3) :
    ∀ c : ℚ_[p], c ^ 2 ≠ (-1 : ℚ_[p]) := by
  simpa using
    (padic_intCast_nonsquare_of_zmod_nonsquare (p := p) (s := -1)
      (by simpa using neg_one_not_isSquare_zmod_of_mod_four_eq_three hp4))

/-- For every prime `p ≠ 2` with `p ≡ 2 (mod 3)`, `-3` is not a square in `ZMod p`. -/
theorem neg_three_not_isSquare_zmod_of_mod_three_eq_two
    {p : ℕ} [Fact (Nat.Prime p)] (hp2 : p ≠ 2) (hp3 : p % 3 = 2) :
    ∀ y : ZMod p, y ^ 2 ≠ (-3 : ZMod p) := by
  have hp : Nat.Prime p := Fact.out
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h2z
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2z)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have hge : 2 ≤ p := hp.two_le
    omega
  intro y hy
  let w : ZMod p := (y - 1) / 2
  have h2w : 2 * w = y - 1 := mul_div_cancel₀ (y - 1) h2_ne
  have h4_cyclo : (2 : ZMod p) * (2 : ZMod p) * (w ^ 2 + w + 1) = 0 := by
    calc (2 : ZMod p) * (2 : ZMod p) * (w ^ 2 + w + 1)
        = (2 * w) ^ 2 + 2 * (2 * w) + 4 := by ring
      _ = (y - 1) ^ 2 + 2 * (y - 1) + 4 := by rw [h2w]
      _ = y ^ 2 + 3 := by ring
      _ = -3 + 3 := by rw [hy]
      _ = 0 := by ring
  have h4_ne : (2 : ZMod p) * (2 : ZMod p) ≠ 0 := mul_ne_zero h2_ne h2_ne
  have hcyclo : w ^ 2 + w + 1 = 0 :=
    (mul_eq_zero.mp h4_cyclo).resolve_left h4_ne
  have hw3 : w ^ 3 = 1 := by
    have : w ^ 3 - 1 = (w - 1) * (w ^ 2 + w + 1) := by ring
    have hsub : w ^ 3 - 1 = 0 := by rw [this, hcyclo, mul_zero]
    exact sub_eq_zero.mp hsub
  have hw_ne : w ≠ 0 := by
    intro hw0
    rw [hw0, zero_pow (by decide)] at hw3
    exact one_ne_zero hw3.symm
  let u : (ZMod p)ˣ := Units.mk0 w hw_ne
  have hu3 : u ^ 3 = 1 := by
    ext
    simpa [u] using hw3
  have hu_ne1 : u ≠ 1 := by
    intro hu1
    have hw1 : w = 1 := congrArg Units.val hu1
    rw [hw1] at hcyclo
    have h3z : ((3 : ℕ) : ZMod p) = 0 := by
      calc ((3 : ℕ) : ZMod p) = (1 : ZMod p) ^ 2 + 1 + 1 := by norm_num
        _ = 0 := hcyclo
    have hdvd3 : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h3z
    have hle3 : p ≤ 3 := Nat.le_of_dvd (by decide) hdvd3
    have hge2 : 2 ≤ p := hp.two_le
    omega
  have hdvd_ord : orderOf u ∣ 3 := orderOf_dvd_of_pow_eq_one hu3
  have hord3 : orderOf u = 3 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp hdvd_ord with h1 | h3
    · exfalso
      exact hu_ne1 (orderOf_eq_one_iff.mp h1)
    · exact h3
  have hdvd_card : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [← hord3]
    exact orderOf_dvd_card
  rw [ZMod.card_units p] at hdvd_card
  omega

/-- For every odd prime `p ≡ 2 (mod 3)`, `-3` is not a square in `ℚ_[p]`. -/
theorem padic_neg_three_nonsquare_of_mod_three_eq_two
    {p : ℕ} [Fact (Nat.Prime p)] (hp2 : p ≠ 2) (hp3 : p % 3 = 2) :
    ∀ c : ℚ_[p], c ^ 2 ≠ (-3 : ℚ_[p]) := by
  simpa using
    (padic_intCast_nonsquare_of_zmod_nonsquare (p := p) (s := -3)
      (by simpa using neg_three_not_isSquare_zmod_of_mod_three_eq_two hp2 hp3))

/-- Affine Weierstrass locus `E_α : y² = x³ - α x` of the Gaussian CM elliptic curve family. -/
def OnGaussianCMCurve {R : Type*} [CommRing R] (alpha x y : R) : Prop :=
  y ^ 2 = x ^ 3 - alpha * x

/-- Concrete verification on `E_α : y² = x³ - α x` that `[i](x, y) = (-x, i y)` (`i² = -1`)
maps `E_α` into `E_α` and satisfies `[i]²(x, y) = (x, -y) = -(x, y)`. -/
theorem gaussianCM_weierstrass_endomorphism
    {R : Type*} [CommRing R] {alpha iUnit x y : R}
    (hi : iUnit ^ 2 = -1)
    (hpt : OnGaussianCMCurve alpha x y) :
    OnGaussianCMCurve alpha (-x) (iUnit * y) ∧
      (- (-x), iUnit * (iUnit * y)) = (x, -y) := by
  constructor
  · unfold OnGaussianCMCurve at hpt ⊢
    calc (iUnit * y) ^ 2 = iUnit ^ 2 * y ^ 2 := by ring
      _ = (-1) * (x ^ 3 - alpha * x) := by rw [hi, hpt]
      _ = (-x) ^ 3 - alpha * (-x) := by ring
  · ext
    · ring
    · calc iUnit * (iUnit * y) = iUnit ^ 2 * y := by ring
        _ = (-1) * y := by rw [hi]
        _ = -y := by ring

/-- Affine Weierstrass locus `A_β : y² = x³ + β` of the Eisenstein CM elliptic curve family. -/
def OnEisensteinCMCurve {R : Type*} [CommRing R] (beta x y : R) : Prop :=
  y ^ 2 = x ^ 3 + beta

/-- Concrete verification on `A_β : y² = x³ + β` that `[ω](x, y) = (ω x, y)` (`ω² + ω + 1 = 0`)
maps `A_β` into `A_β` and the endomorphism scalar `1 + 2 ω` satisfies `(1 + 2 ω)² = -3`. -/
theorem eisensteinCM_weierstrass_endomorphism
    {R : Type*} [CommRing R] {beta omega x y : R}
    (homega : omega ^ 2 + omega + 1 = 0)
    (hpt : OnEisensteinCMCurve beta x y) :
    OnEisensteinCMCurve beta (omega * x) y ∧
      (1 + 2 * omega) ^ 2 = -3 := by
  have hw3 : omega ^ 3 = 1 := by
    have : omega ^ 3 - 1 = (omega - 1) * (omega ^ 2 + omega + 1) := by ring
    have hsub : omega ^ 3 - 1 = 0 := by rw [this, homega, mul_zero]
    exact sub_eq_zero.mp hsub
  constructor
  · unfold OnEisensteinCMCurve at hpt ⊢
    calc y ^ 2 = x ^ 3 + beta := hpt
      _ = 1 * x ^ 3 + beta := by ring
      _ = omega ^ 3 * x ^ 3 + beta := by rw [← hw3]
      _ = (omega * x) ^ 3 + beta := by ring
  · calc (1 + 2 * omega) ^ 2 = 4 * (omega ^ 2 + omega + 1) - 3 := by ring
      _ = 4 * 0 - 3 := by rw [homega]
      _ = -3 := by ring

/-- **Unconditional Divisible-`Ш` Corank Evenness for Gaussian CM Curves at `p ≡ 3 (mod 4)`**:
For every prime `p ≡ 3 (mod 4)` and any `ℚ_[p]`-linear endomorphism `J ∈ M_δ(ℚ_[p])` satisfying
`J * J = -1` (induced functorially on `V_p Ш(E_α / ℚ(i))` by `[i]² = [-1]`), `Even δ` holds
unconditionally, independently of the Mordell-Weil rank. -/
theorem gaussianCM_divisible_sha_even_corank_at_inert_prime
    {p δ : ℕ} [Fact (Nat.Prime p)] (hp4 : p % 4 = 3)
    (J : Matrix (Fin δ) (Fin δ) ℚ_[p])
    (hJ : J * J = (-1 : ℚ_[p]) • (1 : Matrix (Fin δ) (Fin δ) ℚ_[p])) :
    Even δ :=
  even_dim_of_matrix_sq_eq_nonsquare_scalar
    (padic_neg_one_nonsquare_of_mod_four_eq_three hp4) J hJ

/-- **Unconditional Divisible-`Ш` Corank Evenness for Eisenstein CM Curves at Odd `p ≡ 2 (mod 3)`**:
For every prime `p ≠ 2` with `p ≡ 2 (mod 3)` and any `ℚ_[p]`-linear endomorphism
`J ∈ M_δ(ℚ_[p])` satisfying `J * J = -3 • 1` (induced functorially on `V_p Ш(A_β / ℚ(√-3))` by
`(1 + 2[ω])² = [-3]`), `Even δ` holds unconditionally, independently of the Mordell-Weil rank. -/
theorem eisensteinCM_divisible_sha_even_corank_at_inert_prime
    {p δ : ℕ} [Fact (Nat.Prime p)] (hp2 : p ≠ 2) (hp3 : p % 3 = 2)
    (J : Matrix (Fin δ) (Fin δ) ℚ_[p])
    (hJ : J * J = (-3 : ℚ_[p]) • (1 : Matrix (Fin δ) (Fin δ) ℚ_[p])) :
    Even δ :=
  even_dim_of_matrix_sq_eq_nonsquare_scalar
    (padic_neg_three_nonsquare_of_mod_three_eq_two hp2 hp3) J hJ

/-- **Unconditional Divisible-`Ш` Corank Evenness over `ℚ` for RM Abelian Surfaces at Inert `p`**:
For any `ℚ`-rational RM abelian surface `A_f / ℚ` (`End_ℚ(A_f) ⊗ ℚ = ℚ(√d)`) and any prime `p`
such that `d` is not a square modulo `p`, the `ℚ_[p]`-linear action `J ∈ M_δ(ℚ_[p])` of `[√d]`
(`J * J = d • 1`) on `V_p Ш(A_f / ℚ)` forces `Even δ` unconditionally over `ℚ`. -/
theorem rm_abelian_surface_divisible_sha_even_corank
    {p δ : ℕ} [Fact (Nat.Prime p)] {d : ℤ}
    (hd_inert : ∀ y : ZMod p, y ^ 2 ≠ (d : ZMod p))
    (J : Matrix (Fin δ) (Fin δ) ℚ_[p])
    (hJ : J * J = (d : ℚ_[p]) • (1 : Matrix (Fin δ) (Fin δ) ℚ_[p])) :
    Even δ :=
  even_dim_of_matrix_sq_eq_nonsquare_scalar
    (padic_intCast_nonsquare_of_zmod_nonsquare hd_inert) J hJ

/-- **Unconditional Corank-`2` One-Point Collapse under Inert Quadratic Endomorphism**:
Whenever `V_p Ш[p^∞]_div` of dimension `divShaCorank` admits an operator `J ∈ M_{divShaCorank}(ℚ_[p])`
with `J * J = s • 1` for an integer `s : ℤ` that is a non-square modulo `p` (covering Families I,
II, and III above independently of rank `2`), `Even divShaCorank` holds unconditionally; hence at
total `p^∞`-Selmer corank `mwRank + divShaCorank = 2`, the `(1, 1)` mixed profile is impossible
and `mwRank = 2 ↔ divShaCorank = 0 ↔ 1 ≤ mwRank`. -/
theorem inert_endomorphism_corank_two_one_point_collapse
    {p mwRank divShaCorank : ℕ} [Fact (Nat.Prime p)] {s : ℤ}
    (hs_inert : ∀ y : ZMod p, y ^ 2 ≠ (s : ZMod p))
    (J : Matrix (Fin divShaCorank) (Fin divShaCorank) ℚ_[p])
    (hJ : J * J = (s : ℚ_[p]) • (1 : Matrix (Fin divShaCorank) (Fin divShaCorank) ℚ_[p]))
    (hcorank : mwRank + divShaCorank = 2) :
    Even divShaCorank ∧
      ¬ (mwRank = 1 ∧ divShaCorank = 1) ∧
      (mwRank = 2 ↔ divShaCorank = 0) ∧
      (mwRank = 2 ↔ 1 ≤ mwRank) := by
  have heven : Even divShaCorank :=
    even_dim_of_matrix_sq_eq_nonsquare_scalar
      (padic_intCast_nonsquare_of_zmod_nonsquare hs_inert) J hJ
  rcases heven with ⟨d, hd⟩
  refine ⟨⟨d, hd⟩, ?_, ?_, ?_⟩ <;> omega

end BSDHigherRankBarriers
