module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.AffinePointChange
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Rational denominators on integral short Weierstrass models

The canonical denominator of a rational affine point, the square/cube factorization
of its reduced coordinate denominators, and the exact doubling numerator and
denominator arithmetic. In particular, an even denominator grows under iterated
doubling; the resulting point cannot be torsion.
-/

@[expose] public section

noncomputable section

open WeierstrassCurve WeierstrassCurve.Affine

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

/-- Canonical denominator `d(Q) ≥ 1` of a rational point `Q` on `shortWeierstrassCurve A B`
(`A, B ∈ ℤ`), characterized for `Q = some x y _` by `x.den = d(Q)²` and `y.den = d(Q)³`
(`d(0) = 1`). -/
def shortDen (A B : ℤ) : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point → ℕ
  | .zero => 1
  | .some x y _ => y.den / x.den

/-- Signed `y`-numerator `b(Q) ∈ ℤ` (`y = b(Q) / d(Q)³`) of `Q` on `shortWeierstrassCurve A B`. -/
def shortYNum (A B : ℤ) : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point → ℤ
  | .zero => 1
  | .some _ y _ => y.num

theorem short_point_den_structure (A B : ℤ) {x y : ℚ}
    (hns : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Nonsingular x y) :
    let d : ℕ := y.den / x.den
    0 < d ∧
      x.den = d ^ 2 ∧
      y.den = d ^ 3 ∧
      IsCoprime x.num (d : ℤ) ∧
      IsCoprime y.num (d : ℤ) ∧
      y.num ^ 2 = x.num ^ 3 + A * x.num * (d : ℤ) ^ 4 + B * (d : ℤ) ^ 6 := by
  have heq_rat : y ^ 2 = x ^ 3 + (A : ℚ) * x + (B : ℚ) := by
    have h1 := hns.1
    simp only [WeierstrassCurve.Affine.equation_iff, shortWeierstrassCurve] at h1
    linarith
  have hxd_ne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hyd_ne : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
  have heq_cross :
      y.num ^ 2 * (x.den : ℤ) ^ 3 =
        (y.den : ℤ) ^ 2 * (x.num ^ 3 + A * x.num * (x.den : ℤ) ^ 2 + B * (x.den : ℤ) ^ 3) := by
    have hx : x = (x.num : ℚ) / (x.den : ℚ) := x.num_div_den.symm
    have hy : y = (y.num : ℚ) / (y.den : ℚ) := y.num_div_den.symm
    have hq : ((y.num : ℚ) / (y.den : ℚ)) ^ 2 =
        ((x.num : ℚ) / (x.den : ℚ)) ^ 3 + (A : ℚ) * ((x.num : ℚ) / (x.den : ℚ)) + (B : ℚ) := by
      simpa [← hx, ← hy] using heq_rat
    have hmul : (y.num : ℚ) ^ 2 * (x.den : ℚ) ^ 3 =
        (y.den : ℚ) ^ 2 * ((x.num : ℚ) ^ 3 + (A : ℚ) * (x.num : ℚ) * (x.den : ℚ) ^ 2 +
          (B : ℚ) * (x.den : ℚ) ^ 3) := by
      field_simp [hxd_ne, hyd_ne] at hq
      linarith
    exact_mod_cast hmul
  have hy_cop : IsCoprime (y.num ^ 2) ((y.den : ℤ) ^ 2) :=
    ((Rat.isCoprime_num_den y).pow_left).pow_right
  have hyd_dvd_xd : (y.den : ℤ) ^ 2 ∣ (x.den : ℤ) ^ 3 := by
    refine hy_cop.symm.dvd_of_dvd_mul_left ?_
    exact ⟨x.num ^ 3 + A * x.num * (x.den : ℤ) ^ 2 + B * (x.den : ℤ) ^ 3, heq_cross⟩
  have hx_poly_cop :
      IsCoprime (x.num ^ 3 + A * x.num * (x.den : ℤ) ^ 2 + B * (x.den : ℤ) ^ 3)
        ((x.den : ℤ) ^ 3) := by
    have h1 : IsCoprime (x.num ^ 3) (x.den : ℤ) := (Rat.isCoprime_num_den x).pow_left
    have h2 :
        IsCoprime (x.num ^ 3 + (A * x.num * (x.den : ℤ) + B * (x.den : ℤ) ^ 2) * (x.den : ℤ))
          (x.den : ℤ) :=
      (IsCoprime.add_mul_right_left_iff).mpr h1
    have h3 :
        x.num ^ 3 + (A * x.num * (x.den : ℤ) + B * (x.den : ℤ) ^ 2) * (x.den : ℤ) =
          x.num ^ 3 + A * x.num * (x.den : ℤ) ^ 2 + B * (x.den : ℤ) ^ 3 := by ring
    rw [h3] at h2
    exact h2.pow_right
  have hxd_dvd_yd : (x.den : ℤ) ^ 3 ∣ (y.den : ℤ) ^ 2 := by
    refine hx_poly_cop.symm.dvd_of_dvd_mul_right ?_
    exact ⟨y.num ^ 2, by linarith⟩
  have hyd_eq_xd_nat : y.den ^ 2 = x.den ^ 3 := by
    have h1 : y.den ^ 2 ∣ x.den ^ 3 := Int.ofNat_dvd.mp (by simpa using hyd_dvd_xd)
    have h2 : x.den ^ 3 ∣ y.den ^ 2 := Int.ofNat_dvd.mp (by simpa using hxd_dvd_yd)
    exact Nat.dvd_antisymm h1 h2
  set g : ℕ := x.den.gcd y.den
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ x.den_pos
  set u : ℕ := x.den / g
  set v : ℕ := y.den / g
  have hux : u * g = x.den := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hvy : v * g = y.den := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have huv_cop : Nat.Coprime u v :=
    Nat.coprime_div_gcd_div_gcd hg_pos
  have hv2_eq : v ^ 2 = u ^ 3 * g := by
    have hpow := hyd_eq_xd_nat
    rw [← hux, ← hvy] at hpow
    have hcancel : (v ^ 2) * g ^ 2 = (u ^ 3 * g) * g ^ 2 := by
      calc (v ^ 2) * g ^ 2 = (v * g) ^ 2 := by ring
        _ = (u * g) ^ 3 := hpow
        _ = (u ^ 3 * g) * g ^ 2 := by ring
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hg_pos 2) hcancel
  have hu3_dvd : u ^ 3 ∣ v ^ 2 := ⟨g, hv2_eq⟩
  have hu3_one : u ^ 3 = 1 :=
    Nat.eq_one_of_dvd_coprimes (huv_cop.pow 3 2) (dvd_refl _) hu3_dvd
  have hu_one : u = 1 := by
    have hm : u * u ^ 2 = 1 := by simpa [pow_succ'] using hu3_one
    exact Nat.eq_one_of_mul_eq_one_right hm
  have hg_eq_xd : g = x.den := by simpa [hu_one] using hux
  have hxd_eq_v2 : x.den = v ^ 2 := by simpa [hu_one, hg_eq_xd] using hv2_eq.symm
  have hyd_eq_v3 : y.den = v ^ 3 := by
    calc y.den = v * g := hvy.symm
      _ = v * v ^ 2 := by rw [hg_eq_xd, hxd_eq_v2]
      _ = v ^ 3 := by ring
  have hd_eq_v : y.den / x.den = v := by
    rw [← hg_eq_xd]
  dsimp only
  rw [hd_eq_v]
  have hv_pos : 0 < v := by
    by_contra hv0
    have hvz : v = 0 := Nat.eq_zero_of_not_pos hv0
    rw [hvz] at hxd_eq_v2
    simp at hxd_eq_v2
  have hcop_x_v : IsCoprime x.num (v : ℤ) := by
    have hcop2 : IsCoprime x.num ((v : ℤ) * (v : ℤ)) := by
      simpa [hxd_eq_v2, sq] using Rat.isCoprime_num_den x
    exact hcop2.of_mul_right_left
  have hcop_y_v : IsCoprime y.num (v : ℤ) := by
    have hcop3 : IsCoprime y.num ((v : ℤ) * ((v : ℤ) ^ 2)) := by
      simpa [hyd_eq_v3, pow_succ'] using Rat.isCoprime_num_den y
    exact hcop3.of_mul_right_left
  have hcurve_int : y.num ^ 2 = x.num ^ 3 + A * x.num * (v : ℤ) ^ 4 + B * (v : ℤ) ^ 6 := by
    rw [hxd_eq_v2, hyd_eq_v3] at heq_cross
    push_cast at heq_cross
    have hv6_ne : ((v : ℤ) ^ 6) ≠ 0 := pow_ne_zero 6 (Nat.cast_ne_zero.mpr hv_pos.ne')
    apply mul_right_cancel₀ hv6_ne
    linarith
  exact ⟨hv_pos, hxd_eq_v2, hyd_eq_v3, hcop_x_v, hcop_y_v, hcurve_int⟩

theorem short_doubling_numerator_not_dvd_of_prime_dvd_den (A B a : ℤ) (d q : ℕ)
    (hq : q.Prime) (hq_dvd : q ∣ d) (hcop : IsCoprime a (d : ℤ)) :
    ¬ (q : ℤ) ∣ ((a ^ 2 - A * (d : ℤ) ^ 4) ^ 2 - 8 * B * a * (d : ℤ) ^ 6) := by
  intro hΦ_dvd
  have hqZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hq_dvd_dZ : (q : ℤ) ∣ (d : ℤ) := Int.ofNat_dvd.mpr hq_dvd
  have hdiff :
      ((a ^ 2 - A * (d : ℤ) ^ 4) ^ 2 - 8 * B * a * (d : ℤ) ^ 6) - a ^ 4 =
        (d : ℤ) * ((d : ℤ) ^ 3 * (-2 * A * a ^ 2 + A ^ 2 * (d : ℤ) ^ 4 - 8 * B * a * (d : ℤ) ^ 2)) := by
    ring
  have hq_dvd_diff :
      (q : ℤ) ∣ (((a ^ 2 - A * (d : ℤ) ^ 4) ^ 2 - 8 * B * a * (d : ℤ) ^ 6) - a ^ 4) := by
    rw [hdiff]
    exact dvd_mul_of_dvd_left hq_dvd_dZ _
  have hq_dvd_a4 : (q : ℤ) ∣ a ^ 4 := by
    have h := dvd_sub hΦ_dvd hq_dvd_diff
    simpa using h
  have hq_dvd_a : (q : ℤ) ∣ a := hqZ.dvd_of_dvd_pow hq_dvd_a4
  exact hqZ.not_isUnit (hcop.isUnit_of_dvd' hq_dvd_a hq_dvd_dZ)

theorem short_doubling_coprime_of_bad_primes_dvd (A B a b : ℤ) (d : ℕ)
    (hcop : IsCoprime a (d : ℤ))
    (hcurve : b ^ 2 = a ^ 3 + A * a * (d : ℤ) ^ 4 + B * (d : ℤ) ^ 6)
    (hbad : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ 2 * (4 * A ^ 3 + 27 * B ^ 2) → q ∣ d) :
    IsCoprime ((a ^ 2 - A * (d : ℤ) ^ 4) ^ 2 - 8 * B * a * (d : ℤ) ^ 6)
      (2 * b * (d : ℤ)) := by
  set Φ : ℤ := (a ^ 2 - A * (d : ℤ) ^ 4) ^ 2 - 8 * B * a * (d : ℤ) ^ 6
  set D : ℤ := 2 * b * (d : ℤ)
  rw [Int.isCoprime_iff_gcd_eq_one]
  by_contra hne1
  obtain ⟨q, hq_prime, hq_dvd_gcd⟩ := Nat.exists_prime_and_dvd hne1
  have hqZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq_prime
  have hq_dvd_Φ : (q : ℤ) ∣ Φ :=
    (Int.ofNat_dvd.mpr hq_dvd_gcd).trans (Int.gcd_dvd_left Φ D)
  have hq_dvd_D : (q : ℤ) ∣ D :=
    (Int.ofNat_dvd.mpr hq_dvd_gcd).trans (Int.gcd_dvd_right Φ D)
  have hq_not_dvd_d : ¬ q ∣ d := fun hqd ↦
    short_doubling_numerator_not_dvd_of_prime_dvd_den A B a d q hq_prime hqd hcop hq_dvd_Φ
  have hq_not_dvd_dZ : ¬ (q : ℤ) ∣ (d : ℤ) := fun hqdZ ↦
    hq_not_dvd_d (Int.ofNat_dvd.mp hqdZ)
  have hq_dvd_2b : (q : ℤ) ∣ 2 * b :=
    (hqZ.dvd_mul.mp hq_dvd_D).resolve_right hq_not_dvd_dZ
  rcases hqZ.dvd_mul.mp hq_dvd_2b with hq_dvd_2 | hq_dvd_b
  · exact hq_not_dvd_d (hbad q hq_prime (dvd_mul_of_dvd_left hq_dvd_2 _))
  · set F : ℤ := a ^ 3 + A * a * (d : ℤ) ^ 4 + B * (d : ℤ) ^ 6
    set G : ℤ := 3 * a ^ 2 + A * (d : ℤ) ^ 4
    have hq_dvd_F : (q : ℤ) ∣ F := by
      rw [← hcurve, sq]
      exact dvd_mul_of_dvd_left hq_dvd_b b
    have hsyz1 : Φ + 8 * a * F = G ^ 2 := by
      dsimp [Φ, F, G]; ring
    have hq_dvd_G2 : (q : ℤ) ∣ G ^ 2 := by
      rw [← hsyz1]
      exact dvd_add hq_dvd_Φ (dvd_mul_of_dvd_right hq_dvd_F _)
    have hq_dvd_G : (q : ℤ) ∣ G := hqZ.dvd_of_dvd_pow hq_dvd_G2
    have hsyz2 :
        4 * A ^ 2 * (d : ℤ) ^ 4 * G - 3 * (2 * A * a - 3 * B * (d : ℤ) ^ 2) * (3 * F - a * G) =
          (4 * A ^ 3 + 27 * B ^ 2) * (d : ℤ) ^ 8 := by
      dsimp [F, G]; ring
    have hq_dvd_disc_d8 : (q : ℤ) ∣ (4 * A ^ 3 + 27 * B ^ 2) * (d : ℤ) ^ 8 := by
      rw [← hsyz2]
      exact dvd_sub (dvd_mul_of_dvd_right hq_dvd_G _)
        (dvd_mul_of_dvd_right
          (dvd_sub (dvd_mul_of_dvd_right hq_dvd_F 3) (dvd_mul_of_dvd_right hq_dvd_G a)) _)
    have hq_dvd_disc : (q : ℤ) ∣ (4 * A ^ 3 + 27 * B ^ 2) :=
      (hqZ.dvd_mul.mp hq_dvd_disc_d8).resolve_right (fun hd8 ↦
        hq_not_dvd_dZ (hqZ.dvd_of_dvd_pow hd8))
    exact hq_not_dvd_d (hbad q hq_prime (dvd_mul_of_dvd_right hq_dvd_disc 2))

theorem short_two_nsmul_coords (A B : ℤ)
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    {x y : ℚ} (hns : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Nonsingular x y)
    (hy : y ≠ 0) :
    let E := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine
    let x₂ : ℚ := ((x ^ 2 - (A : ℚ)) ^ 2 - 8 * (B : ℚ) * x) / (4 * y ^ 2)
    let y₂ : ℚ := E.addY x x y (E.slope x x y y)
    ∃ hns₂ : E.Nonsingular x₂ y₂,
      (2 : ℕ) • (Point.some x y hns : E.Point) = Point.some x₂ y₂ hns₂ := by
  set E := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine
  have heq : y ^ 2 = x ^ 3 + (A : ℚ) * x + (B : ℚ) := by
    have h1 := hns.1
    simp only [WeierstrassCurve.Affine.equation_iff, E, shortWeierstrassCurve] at h1
    linarith
  have hy_neg : y ≠ E.negY x y := by
    have hneg : E.negY x y = -y := by simp [WeierstrassCurve.Affine.negY, E, shortWeierstrassCurve]
    rw [hneg]
    intro h
    exact hy (by linarith)
  have hslope : E.slope x x y y = (3 * x ^ 2 + (A : ℚ)) / (2 * y) := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_neg]
    simp only [E, shortWeierstrassCurve, WeierstrassCurve.Affine.negY]
    congr 1 <;> ring
  have haddX : E.addX x x (E.slope x x y y) =
      ((x ^ 2 - (A : ℚ)) ^ 2 - 8 * (B : ℚ) * x) / (4 * y ^ 2) := by
    rw [WeierstrassCurve.Affine.addX, hslope]
    simp only [E, shortWeierstrassCurve]
    field_simp [hy]
    linear_combination -32 * x * heq
  have hns_add := E.nonsingular_add hns hns (by simpa using hy_neg)
  rw [haddX] at hns_add
  dsimp only [E] at hns_add ⊢
  refine ⟨hns_add, ?_⟩
  rw [two_nsmul, Point.add_self_of_Y_ne hy_neg]
  simp only [E, haddX]

private theorem short_doubling_x_fraction (A B : ℤ) (x y : ℚ) (d : ℕ)
    (hd_pos : 0 < d) (hxd_eq : x.den = d ^ 2) (hyd_eq : y.den = d ^ 3)
    (hy_num_ne0 : y.num ≠ 0) :
    ((x ^ 2 - (A : ℚ)) ^ 2 - 8 * (B : ℚ) * x) / (4 * y ^ 2) =
      (((x.num ^ 2 - A * (d : ℤ) ^ 4) ^ 2 - 8 * B * x.num * (d : ℤ) ^ 6 : ℤ) : ℚ) /
        (((2 * y.num * (d : ℤ) : ℤ) : ℚ) ^ 2) := by
  set Φ : ℤ := (x.num ^ 2 - A * (d : ℤ) ^ 4) ^ 2 - 8 * B * x.num * (d : ℤ) ^ 6
  set D : ℤ := 2 * y.num * (d : ℤ)
  have hx_eq : x = (x.num : ℚ) / ((d : ℚ) ^ 2) := by
    calc x = (x.num : ℚ) / (x.den : ℚ) := x.num_div_den.symm
      _ = (x.num : ℚ) / ((d : ℚ) ^ 2) := by rw [hxd_eq]; push_cast; rfl
  have hy_eq : y = (y.num : ℚ) / ((d : ℚ) ^ 3) := by
    calc y = (y.num : ℚ) / (y.den : ℚ) := y.num_div_den.symm
      _ = (y.num : ℚ) / ((d : ℚ) ^ 3) := by rw [hyd_eq]; push_cast; rfl
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hynum_ne : (y.num : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hy_num_ne0
  rw [hx_eq, hy_eq]
  dsimp only [Φ, D]
  push_cast
  field_simp [hd_ne, hynum_ne]
  ring

/-- When `2^(e + 1) ∣ shortDen A B Q`, `Q` is non-zero with `y(Q) ≠ 0`, and doubling `Q` raises the
`2`-adic valuation of `shortDen A B` by at least `1` (`2^(e + 2) ∣ shortDen A B (2 • Q)`). -/
theorem shortDen_two_pow_succ_dvd_two_nsmul (A B : ℤ)
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    (Q : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point)
    (e : ℕ) (hdvd : 2 ^ (e + 1) ∣ shortDen A B Q) :
    2 ^ (e + 2) ∣ shortDen A B ((2 : ℕ) • Q) := by
  cases Q with
  | zero =>
    have h1 : 2 ^ (e + 1) ∣ 1 := hdvd
    have hge : 2 ≤ 2 ^ (e + 1) := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (e + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact absurd (Nat.le_of_dvd one_pos h1) (by omega)
  | some x y hns =>
    obtain ⟨hd_pos, hxd_eq, hyd_eq, hcop_x, hcop_y, _⟩ :=
      short_point_den_structure A B hns
    set d : ℕ := y.den / x.den
    have hd_def : shortDen A B (Point.some x y hns) = d := rfl
    rw [hd_def] at hdvd
    have h2_dvd_d : 2 ∣ d := (pow_dvd_pow 2 (Nat.succ_pos e)).trans hdvd
    have hy_num_ne0 : y.num ≠ 0 := by
      intro hy0
      exact (Nat.prime_iff_prime_int.mp Nat.prime_two).not_isUnit
        (hcop_y.isUnit_of_dvd' (by simp [hy0]) (Int.ofNat_dvd.mpr h2_dvd_d))
    have hy_ne0 : y ≠ 0 := by
      intro hy0
      exact hy_num_ne0 (by simp [hy0])
    obtain ⟨hns₂, h2Q⟩ := short_two_nsmul_coords A B hns hy_ne0
    rw [h2Q]
    set x₂ : ℚ := ((x ^ 2 - (A : ℚ)) ^ 2 - 8 * (B : ℚ) * x) / (4 * y ^ 2)
    set y₂ : ℚ := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.addY x x y
      ((shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.slope x x y y)
    obtain ⟨hd₂_pos, hx₂d_eq, _, _, _, _⟩ := short_point_den_structure A B hns₂
    set d₂ : ℕ := y₂.den / x₂.den
    change 2 ^ (e + 2) ∣ d₂
    set Φ : ℤ := (x.num ^ 2 - A * (d : ℤ) ^ 4) ^ 2 - 8 * B * x.num * (d : ℤ) ^ 6
    set D : ℤ := 2 * y.num * (d : ℤ)
    have hD_ne0 : (D : ℚ) ≠ 0 := by
      dsimp [D]
      push_cast
      exact mul_ne_zero (mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hy_num_ne0))
        (Nat.cast_ne_zero.mpr hd_pos.ne')
    have hx₂_frac : x₂ = (Φ : ℚ) / ((D : ℚ) ^ 2) :=
      short_doubling_x_fraction A B x y d hd_pos hxd_eq hyd_eq hy_num_ne0
    have hx₂_cross : x₂.num * D ^ 2 = Φ * (x₂.den : ℤ) := by
      have hx₂d_ne : (x₂.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x₂.den_nz
      have hq : (x₂.num : ℚ) / (x₂.den : ℚ) = (Φ : ℚ) / ((D : ℚ) ^ 2) :=
        x₂.num_div_den.trans hx₂_frac
      have hmul : (x₂.num : ℚ) * ((D : ℚ) ^ 2) = (Φ : ℚ) * (x₂.den : ℚ) :=
        (div_eq_div_iff hx₂d_ne (pow_ne_zero 2 hD_ne0)).mp hq
      exact_mod_cast hmul
    have h2_not_dvd_Φ : ¬ (2 : ℤ) ∣ Φ :=
      short_doubling_numerator_not_dvd_of_prime_dvd_den A B x.num d 2
        Nat.prime_two h2_dvd_d hcop_x
    have hcop_2_Φ : IsCoprime ((2 : ℤ) ^ (2 * e + 4)) Φ := by
      refine (Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp Nat.prime_two)).mpr
        h2_not_dvd_Φ |>.pow_left
    have h2pow_dvd_D2 : ((2 : ℤ) ^ (2 * e + 4)) ∣ D ^ 2 := by
      obtain ⟨k, hk⟩ := hdvd
      have hD_dvd : ((2 : ℤ) ^ (e + 2)) ∣ D := by
        dsimp [D]
        rw [hk]
        push_cast
        refine ⟨y.num * (k : ℤ), ?_⟩
        ring
      have hsq := pow_dvd_pow_of_dvd hD_dvd 2
      have hexp : ((2 : ℤ) ^ (e + 2)) ^ 2 = (2 : ℤ) ^ (2 * e + 4) := by
        rw [← pow_mul]; congr 1; omega
      rwa [hexp] at hsq
    have h2pow_dvd_Φ_x2d : ((2 : ℤ) ^ (2 * e + 4)) ∣ Φ * (x₂.den : ℤ) := by
      rw [← hx₂_cross]
      exact dvd_mul_of_dvd_right h2pow_dvd_D2 _
    have h2pow_dvd_x2d : ((2 : ℤ) ^ (2 * e + 4)) ∣ (x₂.den : ℤ) :=
      hcop_2_Φ.dvd_of_dvd_mul_left h2pow_dvd_Φ_x2d
    have hnat_dvd : (2 ^ (e + 2)) ^ 2 ∣ d₂ ^ 2 := by
      have h1 : 2 ^ (2 * e + 4) ∣ x₂.den := Int.ofNat_dvd.mp (by simpa using h2pow_dvd_x2d)
      rw [hx₂d_eq] at h1
      have hexp : (2 ^ (e + 2)) ^ 2 = 2 ^ (2 * e + 4) := by rw [← pow_mul]; congr 1; omega
      rwa [hexp]
    exact (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp hnat_dvd

/-- Any rational point `Q` on `shortWeierstrassCurve A B` (`A, B ∈ ℤ`) with even denominator
`2 ∣ shortDen A B Q` has strictly growing `2`-adic denominator under `[2ⁿ]` and is therefore of
infinite order (`¬ IsOfFinAddOrder Q`). -/
theorem not_isOfFinAddOrder_of_two_dvd_shortDen (A B : ℤ)
    [(shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    (Q : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point)
    (h2 : 2 ∣ shortDen A B Q) :
    ¬ IsOfFinAddOrder Q := by
  have hdvd_pow : ∀ n : ℕ, 2 ^ (n + 1) ∣ shortDen A B ((2 ^ n : ℕ) • Q) := by
    intro n
    induction n with
    | zero => simpa using h2
    | succ k ih =>
      have hstep := shortDen_two_pow_succ_dvd_two_nsmul A B ((2 ^ k : ℕ) • Q) k ih
      have hk : (2 ^ (k + 1) : ℕ) • Q = (2 : ℕ) • ((2 ^ k : ℕ) • Q) := by
        rw [pow_succ, mul_nsmul]
      rw [hk]
      exact hstep
  intro hfin
  have hsub1 : Set.range (fun n : ℕ ↦ (2 ^ n : ℕ) • Q) ⊆ Set.range (fun m : ℕ ↦ m • Q) := by
    intro _ h
    obtain ⟨n, rfl⟩ := h
    exact ⟨2 ^ n, rfl⟩
  have hrange_fin : (Set.range (fun n : ℕ ↦ shortDen A B ((2 ^ n : ℕ) • Q))).Finite :=
    ((hfin.finite_multiples.subset hsub1).image (shortDen A B)).subset
      (by
        intro _ h
        obtain ⟨n, rfl⟩ := h
        exact ⟨(2 ^ n : ℕ) • Q, ⟨n, rfl⟩, rfl⟩)
  set M : ℕ := hrange_fin.toFinset.sup id
  have hle_M : ∀ n : ℕ, shortDen A B ((2 ^ n : ℕ) • Q) ≤ M := fun n ↦
    Finset.le_sup (f := id) (hrange_fin.mem_toFinset.mpr ⟨n, rfl⟩)
  have hpos_den : 0 < shortDen A B ((2 ^ M : ℕ) • Q) := by
    cases hQ : ((2 ^ M : ℕ) • Q) with
    | zero => simp [shortDen]
    | some x y hns => exact (short_point_den_structure A B hns).1
  have hpow_le : 2 ^ (M + 1) ≤ M :=
    (Nat.le_of_dvd hpos_den (hdvd_pow M)).trans (hle_M M)
  have hgt : M < 2 ^ (M + 1) :=
    lt_of_lt_of_le (Nat.lt_succ_self M) (Nat.lt_two_pow_self.le)
  omega

/-- **Exact Zero-Cancellation Doubling Denominator Formula**: for any rational point `Q` on
`shortWeierstrassCurve A B` (`A, B ∈ ℤ`) such that every prime `q ∣ 2(4 A³ + 27 B²)` divides
`shortDen A B Q`, doubling `Q` incurs **zero prime cancellation**:
`shortDen A B (2 • Q) = 2 * (shortYNum A B Q).natAbs * shortDen A B Q`, and every prime dividing
`shortDen A B Q` continues to divide `shortDen A B (2 • Q)`. -/
theorem shortDen_two_nsmul_eq_of_bad_primes_dvd (A B : ℤ)
    [hEll : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).IsElliptic]
    (Q : (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.Point)
    (hbad : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ 2 * (4 * A ^ 3 + 27 * B ^ 2) →
      q ∣ shortDen A B Q) :
    shortDen A B ((2 : ℕ) • Q) =
      2 * (shortYNum A B Q).natAbs * shortDen A B Q := by
  have h2_dvd_Q : 2 ∣ shortDen A B Q :=
    hbad 2 Nat.prime_two (dvd_mul_right 2 _)
  cases Q with
  | zero =>
    have hle := Nat.le_of_dvd one_pos h2_dvd_Q
    omega
  | some x y hns =>
    obtain ⟨hd_pos, hxd_eq, hyd_eq, hcop_x, hcop_y, hcurve⟩ :=
      short_point_den_structure A B hns
    set d : ℕ := y.den / x.den
    have hd_def : shortDen A B (Point.some x y hns) = d := rfl
    rw [hd_def] at hbad h2_dvd_Q ⊢
    have hy_num_ne0 : y.num ≠ 0 := by
      intro hy0
      exact (Nat.prime_iff_prime_int.mp Nat.prime_two).not_isUnit
        (hcop_y.isUnit_of_dvd' (by simp [hy0]) (Int.ofNat_dvd.mpr h2_dvd_Q))
    have hy_ne0 : y ≠ 0 := fun hy0 ↦ hy_num_ne0 (by simp [hy0])
    obtain ⟨hns₂, h2Q⟩ := short_two_nsmul_coords A B hns hy_ne0
    rw [h2Q]
    set x₂ : ℚ := ((x ^ 2 - (A : ℚ)) ^ 2 - 8 * (B : ℚ) * x) / (4 * y ^ 2)
    set y₂ : ℚ := (shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.addY x x y
      ((shortWeierstrassCurve (A : ℚ) (B : ℚ)).toAffine.slope x x y y)
    obtain ⟨_, hx₂d_eq, _, _, _, _⟩ := short_point_den_structure A B hns₂
    set d₂ : ℕ := y₂.den / x₂.den
    change d₂ = 2 * y.num.natAbs * d
    set Φ : ℤ := (x.num ^ 2 - A * (d : ℤ) ^ 4) ^ 2 - 8 * B * x.num * (d : ℤ) ^ 6
    set D : ℤ := 2 * y.num * (d : ℤ)
    have hcop_Φ_D : IsCoprime Φ D :=
      short_doubling_coprime_of_bad_primes_dvd A B x.num y.num d hcop_x hcurve hbad
    have hcop_Φ_D2 : IsCoprime Φ (D ^ 2) := hcop_Φ_D.pow_right
    have hD_ne0 : (D : ℚ) ≠ 0 := by
      dsimp [D]; push_cast
      exact mul_ne_zero (mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hy_num_ne0))
        (Nat.cast_ne_zero.mpr hd_pos.ne')
    have hx₂_frac : x₂ = (Φ : ℚ) / ((D : ℚ) ^ 2) :=
      short_doubling_x_fraction A B x y d hd_pos hxd_eq hyd_eq hy_num_ne0
    have hx₂_cross : x₂.num * D ^ 2 = Φ * (x₂.den : ℤ) := by
      have hx₂d_ne : (x₂.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x₂.den_nz
      have hq : (x₂.num : ℚ) / (x₂.den : ℚ) = (Φ : ℚ) / ((D : ℚ) ^ 2) :=
        x₂.num_div_den.trans hx₂_frac
      have hmul : (x₂.num : ℚ) * ((D : ℚ) ^ 2) = (Φ : ℚ) * (x₂.den : ℚ) :=
        (div_eq_div_iff hx₂d_ne (pow_ne_zero 2 hD_ne0)).mp hq
      exact_mod_cast hmul
    have hx2d_dvd_D2 : (x₂.den : ℤ) ∣ D ^ 2 :=
      (Rat.isCoprime_num_den x₂).symm.dvd_of_dvd_mul_left ⟨Φ, by linarith⟩
    have hD2_dvd_x2d : D ^ 2 ∣ (x₂.den : ℤ) :=
      hcop_Φ_D2.symm.dvd_of_dvd_mul_left ⟨x₂.num, by linarith⟩
    set m : ℕ := 2 * y.num.natAbs * d
    have hD_natAbs : D.natAbs = m := by
      dsimp [D, m]
      simp [Int.natAbs_mul]
    have hD2_nat : D ^ 2 = ((m ^ 2 : ℕ) : ℤ) := by
      rw [← Int.natAbs_sq, hD_natAbs]
      push_cast
      rfl
    rw [hD2_nat] at hx2d_dvd_D2 hD2_dvd_x2d
    have hnat1 : d₂ ^ 2 ∣ m ^ 2 := by
      have h : x₂.den ∣ m ^ 2 := Int.ofNat_dvd.mp hx2d_dvd_D2
      rwa [hx₂d_eq] at h
    have hnat2 : m ^ 2 ∣ d₂ ^ 2 := by
      have h : m ^ 2 ∣ x₂.den := Int.ofNat_dvd.mp hD2_dvd_x2d
      rwa [hx₂d_eq] at h
    have hsq_eq : d₂ ^ 2 = m ^ 2 := Nat.dvd_antisymm hnat1 hnat2
    exact Nat.pow_left_injective (by norm_num : 2 ≠ 0) hsq_eq

end TruthMines.Core.NumberTheory.EllipticArithmetic
