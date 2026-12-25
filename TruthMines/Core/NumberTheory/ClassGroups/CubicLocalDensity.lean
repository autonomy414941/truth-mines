module

public import Mathlib.Data.ZMod.QuotientRing
public import TruthMines.Core.NumberTheory.ClassGroups.BhargavaCubes
public import TruthMines.Core.NumberTheory.ClassGroups.RadicandDensity

/-!
# Local prime densities and fundamental-discriminant fiber decomposition for `C₃`-surjections

This module connects the exact Davenport–Heilbronn `C₃`-surjection parametrization
`card_posHessianReducedCubicTuple_eq_surjCount` (`BhargavaCubes.lean`) across all imaginary
quadratic fields `ℚ(√d)` (`d ∈ imagQuadRadicands X`) to lattice-point counting in `ℤ⁴` with local
congruence conditions:

1. **Global fundamental-discriminant fiber sum** (`Section 1`): characterizes negative fundamental
   discriminants `-D < 0` (`(-D) % 4 ∈ {0, 1}`, `(-D) % 16 ∉ {0, 4}`, and `(l : ℤ) ^ 2 ∤ D` for all
   odd primes `l ≥ 3`), constructs the finite set `posHessianFundFinset X` of positive-`p`
   Hessian-reduced integer quadruples `(p, q₁, r₁, s) ∈ ℤ⁴` with fundamental discriminant and
   `0 < D ≤ X`, and proves `exists_const_abs_sum_surjCount_zmod_three_sub_card_le` bounding the difference
   between `∑_{d ∈ imagQuadRadicands X} imagQuadClassSurjCount C₃ d` and `(posHessianFundFinset X).card`
   by an absolute constant independent of `X` (accounting only for `d ∈ {-1, -3}`).
2. **Exact local prime densities and CRT product** (`Section 2`):
   - At `p = 2`: proves that `(-hessianAbsDiscr t) % 16 ∉ {0, 4}` depends only on `t mod 4` with
     exactly `144` admissible residue classes in `(ZMod 4)⁴` (`144 / 256 = 9 / 16`).
   - At every odd prime `l ≥ 3`: proves via rational unit parametrization of the cuspidal cubic
     `U ^ 2 = 4 * a ^ 3` in `ZMod (l ^ 2)` that exactly `l ^ 4 * (l ^ 2 - 1) ^ 2` residue classes
     in `(ZMod (l ^ 2))⁴` have `¬ ((l : ℤ) ^ 2 ∣ hessianAbsDiscr t)` (density `(1 - l ^ (-2)) ^ 2`).
   - Combines all primes `l ≤ Z` by the Chinese Remainder Theorem into modulus
     `cubicSieveModulus Z = 4 * ∏_{l ∈ oddPrimesUpTo Z} l ^ 2` and proves that the local product
     density `cubicSieveDensity Z` converges to `36 / π ^ 4` as `Z → ∞` (with effective error
     `O(1 / Z)`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.ClassGroups

open Filter Topology
open scoped ArithmeticFunction.Moebius

/-! ### Section 1: Fundamental-discriminant characterization and global `C₃`-surjection fiber sum -/

/-- Absolute Hessian discriminant `D(t) = 4 a c - b ^ 2` of `t = (p, q₁, r₁, s) ∈ ℤ⁴`, where
`(a, b, c) = hessianForm t = (q₁ ^ 2 - p r₁, q₁ r₁ - p s, r₁ ^ 2 - q₁ s)`. -/
def hessianAbsDiscr (t : ℤ × ℤ × ℤ × ℤ) : ℤ :=
  let h := hessianForm t
  4 * h.1 * h.2.2 - h.2.1 ^ 2

/-- Positive-`p` Gauss-reduced Hessian predicate on `(p, q₁, r₁, s) ∈ ℤ⁴` (independent of a fixed
fundamental discriminant `d`). -/
def IsPosHessianReduced (t : ℤ × ℤ × ℤ × ℤ) : Prop :=
  let h := hessianForm t
  0 < t.1 ∧ 0 < h.1 ∧ h.1 ≤ h.2.2 ∧ -h.1 < h.2.1 ∧ h.2.1 ≤ h.1 ∧
    (h.1 = h.2.2 → 0 ≤ h.2.1) ∧ 0 < hessianAbsDiscr t

instance decidablePred_isPosHessianReduced : DecidablePred IsPosHessianReduced := by
  intro t
  unfold IsPosHessianReduced
  infer_instance

theorem hessianAbsDiscr_eq (p q₁ r₁ s : ℤ) :
    hessianAbsDiscr (p, q₁, r₁, s) =
      4 * (q₁ ^ 2 - p * r₁) * (r₁ ^ 2 - q₁ * s) - (q₁ * r₁ - p * s) ^ 2 :=
  rfl

theorem three_mul_a_sq_le_hessianAbsDiscr {t : ℤ × ℤ × ℤ × ℤ} (ht : IsPosHessianReduced t) :
    3 * (hessianForm t).1 ^ 2 ≤ hessianAbsDiscr t := by
  obtain ⟨_, ha_pos, ha_le_c, hneg_lt_b, hb_le_a, _, _⟩ := ht
  unfold hessianAbsDiscr
  have hb_sq : (hessianForm t).2.1 ^ 2 ≤ (hessianForm t).1 ^ 2 := by nlinarith
  have hac : (hessianForm t).1 ^ 2 ≤ (hessianForm t).1 * (hessianForm t).2.2 := by nlinarith
  linarith

theorem isPosHessianReduced_cusp_ineq {t : ℤ × ℤ × ℤ × ℤ} (ht : IsPosHessianReduced t) :
    let a := (hessianForm t).1
    let b := (hessianForm t).2.1
    let p := t.1
    let q₁ := t.2.1
    p ^ 2 * hessianAbsDiscr t + (2 * a * q₁ - b * p) ^ 2 = 4 * a ^ 3 ∧
      hessianAbsDiscr t ≤ 4 * a ^ 3 ∧
      3 * p ^ 2 ≤ 4 * a ∧
      27 * p ^ 4 ≤ 16 * hessianAbsDiscr t := by
  dsimp only
  have hsyz := hessian_norm_syzygy t
  dsimp only at hsyz
  change t.1 ^ 2 * hessianAbsDiscr t +
    (2 * (hessianForm t).1 * t.2.1 - (hessianForm t).2.1 * t.1) ^ 2 =
    4 * (hessianForm t).1 ^ 3 at hsyz
  have h3a2 := three_mul_a_sq_le_hessianAbsDiscr ht
  have hp_pos : 1 ≤ t.1 := ht.1
  have ha_pos : 0 < (hessianForm t).1 := ht.2.1
  have hD_pos : 0 < hessianAbsDiscr t := ht.2.2.2.2.2.2
  have h1 : hessianAbsDiscr t ≤ 4 * (hessianForm t).1 ^ 3 := by
    have hp2 : 1 ≤ t.1 ^ 2 := by nlinarith
    nlinarith [sq_nonneg (2 * (hessianForm t).1 * t.2.1 - (hessianForm t).2.1 * t.1)]
  have h2 : 3 * t.1 ^ 2 ≤ 4 * (hessianForm t).1 := by
    have hmul : (3 * t.1 ^ 2) * (hessianForm t).1 ^ 2 ≤
        (4 * (hessianForm t).1) * (hessianForm t).1 ^ 2 := by
      have hp2D : t.1 ^ 2 * (3 * (hessianForm t).1 ^ 2) ≤ t.1 ^ 2 * hessianAbsDiscr t :=
        mul_le_mul_of_nonneg_left h3a2 (sq_nonneg _)
      nlinarith [sq_nonneg (2 * (hessianForm t).1 * t.2.1 - (hessianForm t).2.1 * t.1)]
    exact le_of_mul_le_mul_right hmul (sq_pos_of_pos ha_pos)
  have h3 : 27 * t.1 ^ 4 ≤ 16 * hessianAbsDiscr t := by
    have h9 : 9 * t.1 ^ 4 ≤ 16 * (hessianForm t).1 ^ 2 := by nlinarith [sq_nonneg t.1]
    linarith
  exact ⟨hsyz, h1, h2, h3⟩

private theorem isPosHessianReduced_coord_bounds {X : ℕ} {t : ℤ × ℤ × ℤ × ℤ}
    (ht : IsPosHessianReduced t) (hD : hessianAbsDiscr t ≤ (X : ℤ)) :
    1 ≤ t.1 ∧ t.1 ≤ 2 * (X : ℤ) ∧
      -(2 * (X : ℤ)) ≤ t.2.1 ∧ t.2.1 ≤ 2 * (X : ℤ) ∧
      -(5 * (X : ℤ) ^ 2) ≤ t.2.2.1 ∧ t.2.2.1 ≤ 5 * (X : ℤ) ^ 2 ∧
      -(11 * (X : ℤ) ^ 3) ≤ t.2.2.2 ∧ t.2.2.2 ≤ 11 * (X : ℤ) ^ 3 := by
  rcases t with ⟨p, q₁, r₁, s⟩
  obtain ⟨hsyz, _, h3p2, _⟩ := isPosHessianReduced_cusp_ineq ht
  have h3a2 := three_mul_a_sq_le_hessianAbsDiscr ht
  set a := (hessianForm (p, q₁, r₁, s)).1
  set b := (hessianForm (p, q₁, r₁, s)).2.1
  have hp1 : 1 ≤ p := ht.1
  have ha1 : 1 ≤ a := ht.2.1
  have hb_lo : -a < b := ht.2.2.2.1
  have hb_hi : b ≤ a := ht.2.2.2.2.1
  have hD_pos : 0 < hessianAbsDiscr (p, q₁, r₁, s) := ht.2.2.2.2.2.2
  have ha_le_X : a ≤ (X : ℤ) := by nlinarith
  have hp_le_2a : p ≤ 2 * a := by nlinarith
  have hp_le : p ≤ 2 * (X : ℤ) := by linarith
  have hU_sq : (2 * a * q₁ - b * p) ^ 2 ≤ (2 * a ^ 2) ^ 2 := by
    have ha3_le : 4 * a ^ 3 ≤ 4 * a ^ 4 := by nlinarith
    have hp2D_pos : 0 ≤ p ^ 2 * hessianAbsDiscr (p, q₁, r₁, s) := by positivity
    nlinarith
  have hU_abs : -(2 * a ^ 2) ≤ 2 * a * q₁ - b * p ∧ 2 * a * q₁ - b * p ≤ 2 * a ^ 2 := by
    have habs := abs_le_of_sq_le_sq' hU_sq (by positivity)
    exact habs
  have hbp_abs : -(2 * a ^ 2) ≤ b * p ∧ b * p ≤ 2 * a ^ 2 := by
    constructor <;> nlinarith
  have hq_lo : -(2 * (X : ℤ)) ≤ q₁ := by
    have : -(4 * a ^ 2) ≤ 2 * a * q₁ := by linarith
    have : -(2 * a) ≤ q₁ := by nlinarith
    linarith
  have hq_hi : q₁ ≤ 2 * (X : ℤ) := by
    have : 2 * a * q₁ ≤ 4 * a ^ 2 := by linarith
    have : q₁ ≤ 2 * a := by nlinarith
    linarith
  have ha_def : a = q₁ ^ 2 - p * r₁ := rfl
  have hb_def : b = q₁ * r₁ - p * s := rfl
  have hX1 : (1 : ℤ) ≤ (X : ℤ) := by linarith
  have hpr_eq : p * r₁ = q₁ ^ 2 - a := by linarith
  have hpr_lo : -(5 * (X : ℤ) ^ 2) ≤ p * r₁ := by
    have hq_nn : 0 ≤ q₁ ^ 2 := sq_nonneg q₁
    have ha_X2 : a ≤ 5 * (X : ℤ) ^ 2 := by
      have : (X : ℤ) ≤ (X : ℤ) ^ 2 := by exact le_self_pow₀ hX1 (by decide)
      linarith
    linarith
  have hpr_hi : p * r₁ ≤ 5 * (X : ℤ) ^ 2 := by
    have hq_abs : |q₁| ≤ 2 * (X : ℤ) := abs_le.mpr ⟨hq_lo, hq_hi⟩
    have hq2 : q₁ ^ 2 ≤ 4 * (X : ℤ) ^ 2 := by
      have hm := mul_le_mul hq_abs hq_abs (abs_nonneg _) (by positivity)
      rw [← sq, sq_abs] at hm
      linarith [show (2 * (X : ℤ)) * (2 * (X : ℤ)) = 4 * (X : ℤ) ^ 2 by ring]
    have hX2_nn : 0 ≤ (X : ℤ) ^ 2 := sq_nonneg _
    linarith
  have hr_lo : -(5 * (X : ℤ) ^ 2) ≤ r₁ := by
    by_cases hr : 0 ≤ r₁
    · have : (0 : ℤ) ≤ 5 * (X : ℤ) ^ 2 := by positivity
      linarith
    · push Not at hr
      have : p * r₁ ≤ 1 * r₁ := mul_le_mul_of_nonpos_right hp1 hr.le
      linarith
  have hr_hi : r₁ ≤ 5 * (X : ℤ) ^ 2 := by
    by_cases hr : 0 ≤ r₁
    · have : 1 * r₁ ≤ p * r₁ := mul_le_mul_of_nonneg_right hp1 hr
      linarith
    · have : (0 : ℤ) ≤ 5 * (X : ℤ) ^ 2 := by positivity
      linarith
  have hqr_abs : -(10 * (X : ℤ) ^ 3) ≤ q₁ * r₁ ∧ q₁ * r₁ ≤ 10 * (X : ℤ) ^ 3 := by
    have h1 : |q₁| ≤ 2 * (X : ℤ) := abs_le.mpr ⟨hq_lo, hq_hi⟩
    have h2 : |r₁| ≤ 5 * (X : ℤ) ^ 2 := abs_le.mpr ⟨hr_lo, hr_hi⟩
    have hmul : |q₁ * r₁| ≤ (2 * (X : ℤ)) * (5 * (X : ℤ) ^ 2) := by
      rw [abs_mul]
      exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    have hrew : (2 * (X : ℤ)) * (5 * (X : ℤ) ^ 2) = 10 * (X : ℤ) ^ 3 := by ring
    rw [hrew] at hmul
    exact abs_le.mp hmul
  have hX_le_X3 : (X : ℤ) ≤ (X : ℤ) ^ 3 := le_self_pow₀ hX1 (by decide)
  have hps_lo : -(11 * (X : ℤ) ^ 3) ≤ p * s := by linarith
  have hps_hi : p * s ≤ 11 * (X : ℤ) ^ 3 := by linarith
  have hs_lo : -(11 * (X : ℤ) ^ 3) ≤ s := by
    by_cases hs : 0 ≤ s
    · have : (0 : ℤ) ≤ 11 * (X : ℤ) ^ 3 := by positivity
      linarith
    · push Not at hs
      have : p * s ≤ 1 * s := mul_le_mul_of_nonpos_right hp1 hs.le
      linarith
  have hs_hi : s ≤ 11 * (X : ℤ) ^ 3 := by
    by_cases hs : 0 ≤ s
    · have : 1 * s ≤ p * s := mul_le_mul_of_nonneg_right hp1 hs
      linarith
    · have : (0 : ℤ) ≤ 11 * (X : ℤ) ^ 3 := by positivity
      linarith
  exact ⟨hp1, hp_le, hq_lo, hq_hi, hr_lo, hr_hi, hs_lo, hs_hi⟩

/-- Finite enumeration of all positive-`p` Hessian-reduced tuples `t ∈ ℤ⁴` with
`0 < hessianAbsDiscr t ≤ X`. -/
def posHessianBoxFinset (X : ℕ) : Finset (ℤ × ℤ × ℤ × ℤ) :=
  let P := Finset.Icc (1 : ℤ) (2 * (X : ℤ))
  let Q := Finset.Icc (-(2 * (X : ℤ))) (2 * (X : ℤ))
  let R := Finset.Icc (-(5 * (X : ℤ) ^ 2)) (5 * (X : ℤ) ^ 2)
  let S := Finset.Icc (-(11 * (X : ℤ) ^ 3)) (11 * (X : ℤ) ^ 3)
  (P ×ˢ (Q ×ˢ (R ×ˢ S))).filter fun t =>
    IsPosHessianReduced t ∧ hessianAbsDiscr t ≤ (X : ℤ)

theorem mem_posHessianBoxFinset_iff (X : ℕ) (t : ℤ × ℤ × ℤ × ℤ) :
    t ∈ posHessianBoxFinset X ↔ IsPosHessianReduced t ∧ hessianAbsDiscr t ≤ (X : ℤ) := by
  unfold posHessianBoxFinset
  rw [Finset.mem_filter]
  constructor
  · exact And.right
  · rintro ⟨ht, hD⟩
    obtain ⟨hp1, hp2, hq1, hq2, hr1, hr2, hs1, hs2⟩ := isPosHessianReduced_coord_bounds ht hD
    refine ⟨?_, ht, hD⟩
    rcases t with ⟨p, q₁, r₁, s⟩
    simp only [Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨hp1, hp2⟩, ⟨hq1, hq2⟩, ⟨hr1, hr2⟩, ⟨hs1, hs2⟩⟩

/-- Negative fundamental discriminant predicate on `Δ < 0`: `Δ % 4 ∈ {0, 1}`, `Δ % 16 ∉ {0, 4}`,
and no odd prime square `(l : ℤ) ^ 2` divides `Δ`. -/
def IsFundNegDiscr (Δ : ℤ) : Prop :=
  Δ < 0 ∧ (Δ % 4 = 0 ∨ Δ % 4 = 1) ∧ Δ % 16 ≠ 0 ∧ Δ % 16 ≠ 4 ∧
    ∀ l : ℕ, l.Prime → l ≠ 2 → ¬ ((l : ℤ) ^ 2 ∣ Δ)

/-- Recovery of the negative squarefree radicand `d < 0` from its fundamental discriminant `Δ`. -/
def radicandOfFundDiscr (Δ : ℤ) : ℤ :=
  if Δ % 4 = 1 then Δ else Δ / 4

theorem isFundNegDiscr_imagQuadDiscr {d : ℤ} (hd : d < 0) (hsf : Squarefree d) :
    IsFundNegDiscr (imagQuadDiscr d) := by
  have hnot4 : ¬ ((4 : ℤ) ∣ d) := by
    rintro ⟨k, hk⟩
    have hu : IsUnit (2 : ℤ) := hsf 2 ⟨k, by linarith⟩
    rw [Int.isUnit_iff] at hu
    omega
  have hd_mod4_ne0 : d % 4 ≠ 0 := fun h0 => hnot4 (Int.dvd_of_emod_eq_zero h0)
  unfold IsFundNegDiscr imagQuadDiscr
  split_ifs with hm
  · refine ⟨hd, Or.inr hm, by omega, by omega, fun l hl _ hldvd => ?_⟩
    rcases hldvd with ⟨k, hk⟩
    have hu : IsUnit (l : ℤ) := hsf (l : ℤ) ⟨k, by rw [hk]; ring⟩
    rw [Int.isUnit_iff] at hu
    have := hl.two_le
    omega
  · refine ⟨by omega, Or.inl (by omega), by omega, by omega, fun l hl hl2 hldvd => ?_⟩
    have hl_odd : l % 2 = 1 := hl.eq_two_or_odd.resolve_left hl2
    have hcop_nat : Nat.Coprime (l ^ 2) 4 := (Nat.coprime_two_right.mpr
      (Nat.odd_iff.mpr hl_odd)).pow 2 2
    have hcop_int : IsCoprime ((l : ℤ) ^ 2) (4 : ℤ) := by
      exact_mod_cast hcop_nat.isCoprime
    have hdvd_d : (l : ℤ) ^ 2 ∣ d := hcop_int.dvd_of_dvd_mul_left hldvd
    rcases hdvd_d with ⟨k, hk⟩
    have hu : IsUnit (l : ℤ) := hsf (l : ℤ) ⟨k, by rw [hk]; ring⟩
    rw [Int.isUnit_iff] at hu
    have := hl.two_le
    omega

theorem radicandOfFundDiscr_imagQuadDiscr {d : ℤ} :
    radicandOfFundDiscr (imagQuadDiscr d) = d := by
  unfold radicandOfFundDiscr imagQuadDiscr
  by_cases h1 : d % 4 = 1
  · simp [h1]
  · have h2 : (4 * d) % 4 ≠ 1 := by omega
    simp only [h1, ↓reduceIte, h2]
    exact Int.mul_ediv_cancel_left d (by decide : (4 : ℤ) ≠ 0)

private theorem int_squarefree_of_no_prime_sq {d : ℤ} (hd0 : d ≠ 0)
    (h2 : ¬ ((4 : ℤ) ∣ d))
    (hodd : ∀ l : ℕ, l.Prime → l ≠ 2 → ¬ ((l : ℤ) ^ 2 ∣ d)) :
    Squarefree d := by
  intro x hx
  by_contra hnu
  have hx_abs_ne1 : x.natAbs ≠ 1 := by
    intro h1
    apply hnu
    rw [Int.isUnit_iff]
    omega
  have hx_ne0 : x.natAbs ≠ 0 := by
    intro h0
    have hx0 : x = 0 := Int.natAbs_eq_zero.mp h0
    subst hx0
    rcases hx with ⟨k, hk⟩
    simp at hk
    exact hd0 hk
  let l : ℕ := x.natAbs.minFac
  have hl_prime : l.Prime := Nat.minFac_prime hx_abs_ne1
  have hl_dvd_x : (l : ℤ) ∣ x :=
    dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.minFac_dvd x.natAbs)) Int.natAbs_dvd_self
  rcases hl_dvd_x with ⟨y, hy⟩
  rcases hx with ⟨k, hk⟩
  have hl2_dvd : (l : ℤ) ^ 2 ∣ d := ⟨y ^ 2 * k, by rw [hk, hy]; ring⟩
  by_cases hl2 : l = 2
  · rw [hl2] at hl2_dvd
    exact h2 (by simpa using hl2_dvd)
  · exact hodd l hl_prime hl2 hl2_dvd

theorem radicandOfFundDiscr_spec {Δ : ℤ} (hΔ : IsFundNegDiscr Δ) :
    let d := radicandOfFundDiscr Δ
    d < 0 ∧ Squarefree d ∧ imagQuadDiscr d = Δ := by
  obtain ⟨hneg, hmod4, hne0, hne4, hodd⟩ := hΔ
  dsimp only
  unfold radicandOfFundDiscr
  rcases hmod4 with hm0 | hm1
  · have hnot1 : Δ % 4 ≠ 1 := by omega
    simp only [hnot1, ↓reduceIte]
    have hΔ_eq : 4 * (Δ / 4) = Δ := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hm0)
    have hd_neg : Δ / 4 < 0 := by omega
    have hd_not4 : ¬ ((4 : ℤ) ∣ (Δ / 4)) := by
      rintro ⟨k, hk⟩
      have : Δ = 16 * k := by linarith
      omega
    have hd_mod_ne1 : (Δ / 4) % 4 ≠ 1 := by
      intro h1
      have : Δ % 16 = 4 := by omega
      exact hne4 this
    have hd_odd : ∀ l : ℕ, l.Prime → l ≠ 2 → ¬ ((l : ℤ) ^ 2 ∣ (Δ / 4)) := by
      intro l hl hl2 ⟨k, hk⟩
      exact hodd l hl hl2 ⟨4 * k, by linarith⟩
    refine ⟨hd_neg, int_squarefree_of_no_prime_sq hd_neg.ne hd_not4 hd_odd, ?_⟩
    unfold imagQuadDiscr
    simp only [hd_mod_ne1, ↓reduceIte, hΔ_eq]
  · simp only [hm1, ↓reduceIte]
    have hd_not4 : ¬ ((4 : ℤ) ∣ Δ) := by
      rintro ⟨k, hk⟩
      omega
    refine ⟨hneg, int_squarefree_of_no_prime_sq hneg.ne hd_not4 hodd, ?_⟩
    unfold imagQuadDiscr
    simp only [hm1, ↓reduceIte]

/-- Fundamental-discriminant predicate on a tuple `t ∈ ℤ⁴` (`(-D(t)) % 16 ∉ {0, 4}` and no odd
prime square divides `D(t)`). -/
def IsFundHessianTuple (t : ℤ × ℤ × ℤ × ℤ) : Prop :=
  (-hessianAbsDiscr t) % 16 ≠ 0 ∧ (-hessianAbsDiscr t) % 16 ≠ 4 ∧
    ∀ l : ℕ, l.Prime → l ≠ 2 → ¬ ((l : ℤ) ^ 2 ∣ hessianAbsDiscr t)

/-- Effective decidable version of `IsFundHessianTuple` for `D(t) > 0` (testing odd primes up to
`(hessianAbsDiscr t).natAbs`). -/
def isFundHessianTupleBool (t : ℤ × ℤ × ℤ × ℤ) : Bool :=
  let D := hessianAbsDiscr t
  decide ((-D) % 16 ≠ 0 ∧ (-D) % 16 ≠ 4 ∧
    ∀ l ∈ (Finset.Icc 3 D.natAbs).filter Nat.Prime, ¬ ((l : ℤ) ^ 2 ∣ D))

theorem isFundHessianTupleBool_eq_true_iff {t : ℤ × ℤ × ℤ × ℤ} (hD : 0 < hessianAbsDiscr t) :
    isFundHessianTupleBool t = true ↔ IsFundHessianTuple t := by
  unfold isFundHessianTupleBool IsFundHessianTuple
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨h16_0, h16_4, hall⟩
    refine ⟨h16_0, h16_4, fun l hl hl2 hdvd => ?_⟩
    have hl3 : 3 ≤ l := by
      have := hl.two_le
      omega
    have hl_le : l ≤ (hessianAbsDiscr t).natAbs := by
      have hdvd_nat : l ^ 2 ∣ (hessianAbsDiscr t).natAbs := by
        rcases hdvd with ⟨k, hk⟩
        have hk_pos : 0 < k := by nlinarith
        have hEq : (hessianAbsDiscr t).natAbs = l ^ 2 * k.natAbs := by
          have := congrArg Int.natAbs hk
          rw [Int.natAbs_mul, Int.natAbs_pow] at this
          simpa using this
        exact ⟨k.natAbs, hEq⟩
      have hpos : 0 < (hessianAbsDiscr t).natAbs := Int.natAbs_pos.mpr hD.ne'
      have hle2 : l ^ 2 ≤ (hessianAbsDiscr t).natAbs := Nat.le_of_dvd hpos hdvd_nat
      nlinarith
    exact hall l (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl3, hl_le⟩, hl⟩) hdvd
  · rintro ⟨h16_0, h16_4, hall⟩
    refine ⟨h16_0, h16_4, fun l hl_mem => ?_⟩
    obtain ⟨hlI, hlP⟩ := Finset.mem_filter.mp hl_mem
    have hl3 := (Finset.mem_Icc.mp hlI).1
    exact hall l hlP (by omega)

/-- Finite set of all positive-`p` Hessian-reduced tuples `t ∈ ℤ⁴` with fundamental negative
discriminant `-D(t)` and `0 < D(t) ≤ X`. -/
def posHessianFundFinset (X : ℕ) : Finset (ℤ × ℤ × ℤ × ℤ) :=
  (posHessianBoxFinset X).filter fun t => isFundHessianTupleBool t = true

theorem mem_posHessianFundFinset_iff (X : ℕ) (t : ℤ × ℤ × ℤ × ℤ) :
    t ∈ posHessianFundFinset X ↔
      IsPosHessianReduced t ∧ hessianAbsDiscr t ≤ (X : ℤ) ∧ IsFundHessianTuple t := by
  unfold posHessianFundFinset
  rw [Finset.mem_filter, mem_posHessianBoxFinset_iff]
  constructor
  · rintro ⟨⟨ht, hDX⟩, hbool⟩
    exact ⟨ht, hDX, (isFundHessianTupleBool_eq_true_iff ht.2.2.2.2.2.2).mp hbool⟩
  · rintro ⟨ht, hDX, hfund⟩
    exact ⟨⟨ht, hDX⟩, (isFundHessianTupleBool_eq_true_iff ht.2.2.2.2.2.2).mpr hfund⟩

private theorem neg_hessianAbsDiscr_mod4 (t : ℤ × ℤ × ℤ × ℤ) :
    (-hessianAbsDiscr t) % 4 = 0 ∨ (-hessianAbsDiscr t) % 4 = 1 := by
  have hEq : -hessianAbsDiscr t =
      (hessianForm t).2.1 ^ 2 - 4 * (hessianForm t).1 * (hessianForm t).2.2 := by
    unfold hessianAbsDiscr; ring
  rw [hEq]
  set b := (hessianForm t).2.1
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases hb with h0 | h1
  · obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h0
    left
    have : b ^ 2 - 4 * (hessianForm t).1 * (hessianForm t).2.2 =
        4 * (k ^ 2 - (hessianForm t).1 * (hessianForm t).2.2) := by
      rw [hk]; ring
    rw [this]; omega
  · have hk : b = 2 * (b / 2) + 1 := by omega
    right
    have : b ^ 2 - 4 * (hessianForm t).1 * (hessianForm t).2.2 =
        4 * ((b / 2) ^ 2 + (b / 2) - (hessianForm t).1 * (hessianForm t).2.2) + 1 := by
      linear_combination (b + 2 * (b / 2) + 1) * hk
    rw [this]; omega

private def smallExcBox : Finset (ℤ × ℤ × ℤ × ℤ) :=
  (Finset.Icc (1 : ℤ) 1) ×ˢ
    ((Finset.Icc (-1 : ℤ) 1) ×ˢ ((Finset.Icc (-1 : ℤ) 0) ×ˢ (Finset.Icc (-2 : ℤ) 1)))

private theorem mem_smallExcBox_of_discr_le_four {t : ℤ × ℤ × ℤ × ℤ}
    (hred : IsPosHessianReduced t) (hD_le4 : hessianAbsDiscr t ≤ 4) :
    t ∈ smallExcBox := by
  rcases t with ⟨p, q₁, r₁, s⟩
  obtain ⟨hsyz, _, h3p2, _⟩ := isPosHessianReduced_cusp_ineq hred
  dsimp only at hsyz h3p2
  have h3a2 := three_mul_a_sq_le_hessianAbsDiscr hred
  set a := (hessianForm (p, q₁, r₁, s)).1
  set b := (hessianForm (p, q₁, r₁, s)).2.1
  have hp1 : 1 ≤ p := hred.1
  have ha1 : 1 ≤ a := hred.2.1
  have hb1 : -a < b := hred.2.2.2.1
  have hb2 : b ≤ a := hred.2.2.2.2.1
  have hD_pos : 0 < hessianAbsDiscr (p, q₁, r₁, s) := hred.2.2.2.2.2.2
  have ha_eq1 : a = 1 := by
    by_contra hne
    have ha2 : 2 ≤ a := by omega
    have : 12 ≤ 3 * a ^ 2 := by nlinarith
    omega
  have hp_eq1 : p = 1 := by
    by_contra hne
    have hp2 : 2 ≤ p := by omega
    have : 12 ≤ 3 * p ^ 2 := by nlinarith
    omega
  have hU2 : (2 * q₁ - b) ^ 2 ≤ 3 := by
    rw [hp_eq1] at hD_pos
    rw [ha_eq1, hp_eq1] at hsyz
    linarith
  have hqb_abs : -1 ≤ 2 * q₁ - b ∧ 2 * q₁ - b ≤ 1 := by
    constructor
    · by_contra hlt
      have : 4 ≤ (2 * q₁ - b) ^ 2 := by nlinarith
      omega
    · by_contra hgt
      have : 4 ≤ (2 * q₁ - b) ^ 2 := by nlinarith
      omega
  have hb01 : 0 ≤ b ∧ b ≤ 1 := by omega
  have hq_bounds : -1 ≤ q₁ ∧ q₁ ≤ 1 := by omega
  have ha_def : a = q₁ ^ 2 - p * r₁ := rfl
  have hb_def : b = q₁ * r₁ - p * s := rfl
  rw [ha_eq1, hp_eq1, one_mul] at ha_def
  rw [hp_eq1, one_mul] at hb_def
  have hq2_01 : 0 ≤ q₁ ^ 2 ∧ q₁ ^ 2 ≤ 1 := by
    have : q₁ = -1 ∨ q₁ = 0 ∨ q₁ = 1 := by omega
    rcases this with rfl | rfl | rfl <;> omega
  have hr_bounds : -1 ≤ r₁ ∧ r₁ ≤ 0 := by omega
  have hqr_bounds : -1 ≤ q₁ * r₁ ∧ q₁ * r₁ ≤ 1 := by
    have : q₁ = -1 ∨ q₁ = 0 ∨ q₁ = 1 := by omega
    rcases this with rfl | rfl | rfl <;> omega
  have hs_bounds : -2 ≤ s ∧ s ≤ 1 := by omega
  unfold smallExcBox
  simp only [Finset.mem_product, Finset.mem_Icc]
  exact ⟨⟨by omega, by omega⟩, hq_bounds, hr_bounds, hs_bounds⟩

private theorem real_abs_nat_sub_le {A B G C₁ C₂ : ℕ}
    (hAG : G ≤ A) (hBG : G ≤ B) (hAU : A ≤ G + C₁) (hBU : B ≤ G + C₂) :
    |(A : ℝ) - (B : ℝ)| ≤ ((C₁ + C₂ : ℕ) : ℝ) := by
  rw [abs_le]
  have h1 : (B : ℝ) ≤ (G : ℝ) + (C₂ : ℝ) := by exact_mod_cast hBU
  have h2 : (G : ℝ) ≤ (A : ℝ) := by exact_mod_cast hAG
  have h3 : (A : ℝ) ≤ (G : ℝ) + (C₁ : ℝ) := by exact_mod_cast hAU
  have h4 : (G : ℝ) ≤ (B : ℝ) := by exact_mod_cast hBG
  have h5 : (0 : ℝ) ≤ (C₁ : ℝ) := Nat.cast_nonneg _
  have h6 : (0 : ℝ) ≤ (C₂ : ℝ) := Nat.cast_nonneg _
  push_cast
  exact ⟨by linarith, by linarith⟩

private noncomputable def excSurjConst : ℕ :=
  ∑ d ∈ ({-1, -3} : Finset ℤ), imagQuadClassSurjCount (Multiplicative (ZMod 3)) d

private noncomputable def goodRadicands (X : ℕ) : Finset ℤ :=
  (imagQuadRadicands X).filter fun d => d ≠ -1 ∧ d ≠ -3

private def goodFundFinset (X : ℕ) : Finset (ℤ × ℤ × ℤ × ℤ) :=
  (posHessianFundFinset X).filter fun t =>
    radicandOfFundDiscr (-hessianAbsDiscr t) ≠ -1 ∧
      radicandOfFundDiscr (-hessianAbsDiscr t) ≠ -3

/-- Global `C₃`-surjection fiber-sum theorem: across all `X : ℕ`, the total number of `C₃`-surjections
`∑_{d ∈ imagQuadRadicands X} imagQuadClassSurjCount C₃ d` differs from `(posHessianFundFinset X).card`
by an `O(1)` constant independent of `X` (arising only from `d ∈ {-1, -3}`). -/
theorem exists_const_abs_sum_surjCount_zmod_three_sub_card_le :
    ∃ C : ℝ, ∀ X : ℕ,
      |(∑ d ∈ imagQuadRadicands X,
          (imagQuadClassSurjCount (Multiplicative (ZMod 3)) d : ℝ)) -
        ((posHessianFundFinset X).card : ℝ)| ≤ C := by
  refine ⟨((excSurjConst + smallExcBox.card : ℕ) : ℝ), fun X => ?_⟩
  -- 1. Every `t ∈ posHessianFundFinset X` maps via `radicandOfFundDiscr (-hessianAbsDiscr t)` into `imagQuadRadicands X`.
  have hmaps_all : ∀ t ∈ posHessianFundFinset X,
      radicandOfFundDiscr (-hessianAbsDiscr t) ∈ imagQuadRadicands X := by
    intro t ht
    obtain ⟨hred, hDX, hfund⟩ := (mem_posHessianFundFinset_iff X t).mp ht
    have hD_pos : 0 < hessianAbsDiscr t := hred.2.2.2.2.2.2
    have hF : IsFundNegDiscr (-hessianAbsDiscr t) :=
      ⟨neg_lt_zero.mpr hD_pos, neg_hessianAbsDiscr_mod4 t, hfund.1, hfund.2.1, fun l hl hl2 hd =>
        hfund.2.2 l hl hl2 (dvd_neg.mp hd)⟩
    obtain ⟨hd_neg, hd_sf, hdisc_eq⟩ := radicandOfFundDiscr_spec hF
    rw [mem_imagQuadRadicands_iff]
    refine ⟨hd_neg, hd_sf, ?_⟩
    have hneg_abs := imagQuadDiscr_eq_neg_absDiscr hd_neg hd_sf
    rw [hdisc_eq] at hneg_abs
    omega
  have hmaps_good : ∀ t ∈ goodFundFinset X,
      radicandOfFundDiscr (-hessianAbsDiscr t) ∈ goodRadicands X := by
    intro t ht
    obtain ⟨htF, hne⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨hmaps_all t htF, hne⟩
  -- 2. For every `d ∈ goodRadicands X`, the fiber in `goodFundFinset X` has cardinality `imagQuadClassSurjCount C₃ d`!
  have hfiber_card : ∀ d ∈ goodRadicands X,
      ((goodFundFinset X).filter fun t => radicandOfFundDiscr (-hessianAbsDiscr t) = d).card =
        imagQuadClassSurjCount (Multiplicative (ZMod 3)) d := by
    intro d hdR
    obtain ⟨hdX, hd1, hd3⟩ := Finset.mem_filter.mp hdR
    obtain ⟨hd_neg, hd_sf, hd_disc_le⟩ := (mem_imagQuadRadicands_iff X d).mp hdX
    rw [← card_posHessianReducedCubicTuple_eq_surjCount hd_neg hd_sf hd1 hd3]
    have hev : {t // t ∈ (goodFundFinset X).filter
        fun t => radicandOfFundDiscr (-hessianAbsDiscr t) = d} ≃
        PosHessianReducedCubicTuple d :=
      { toFun := fun ⟨t, htFib⟩ =>
          ⟨t, by
            obtain ⟨htFg, hrad_eq⟩ := Finset.mem_filter.mp htFib
            obtain ⟨htFund, _⟩ := Finset.mem_filter.mp htFg
            obtain ⟨hred, _, hfund⟩ := (mem_posHessianFundFinset_iff X t).mp htFund
            have hD_pos : 0 < hessianAbsDiscr t := hred.2.2.2.2.2.2
            have hF : IsFundNegDiscr (-hessianAbsDiscr t) :=
              ⟨neg_lt_zero.mpr hD_pos, neg_hessianAbsDiscr_mod4 t, hfund.1, hfund.2.1,
                fun l hl hl2 hd => hfund.2.2 l hl hl2 (dvd_neg.mp hd)⟩
            have hdisc_d : imagQuadDiscr d = -hessianAbsDiscr t := by
              rw [← hrad_eq]; exact (radicandOfFundDiscr_spec hF).2.2
            refine ⟨hred.1, ?_, hred.2.1, hred.2.2.1, hred.2.2.2.1, hred.2.2.2.2.1, hred.2.2.2.2.2.1⟩
            rw [hdisc_d]; unfold hessianAbsDiscr; ring⟩
        invFun := fun ⟨t, hp_pos, hgauss⟩ =>
          ⟨t, by
            have hdisc_eq : -hessianAbsDiscr t = imagQuadDiscr d := by
              unfold hessianAbsDiscr; linarith [hgauss.1]
            have hD_eq : hessianAbsDiscr t = (imagQuadAbsDiscr d : ℤ) := by
              have := imagQuadDiscr_eq_neg_absDiscr hd_neg hd_sf
              linarith
            have hD_pos : 0 < hessianAbsDiscr t := by
              have := three_le_imagQuadAbsDiscr hd_neg hd_sf
              omega
            have hred : IsPosHessianReduced t :=
              ⟨hp_pos, hgauss.2.1, hgauss.2.2.1, hgauss.2.2.2.1, hgauss.2.2.2.2.1,
                hgauss.2.2.2.2.2, hD_pos⟩
            have hDX : hessianAbsDiscr t ≤ (X : ℤ) := by
              rw [hD_eq]; exact_mod_cast hd_disc_le
            have hF := isFundNegDiscr_imagQuadDiscr hd_neg hd_sf
            rw [← hdisc_eq] at hF
            have hfund : IsFundHessianTuple t :=
              ⟨hF.2.2.1, hF.2.2.2.1, fun l hl hl2 hd => hF.2.2.2.2 l hl hl2 (dvd_neg.mpr hd)⟩
            have hrad_d : radicandOfFundDiscr (-hessianAbsDiscr t) = d := by
              rw [hdisc_eq]; exact radicandOfFundDiscr_imagQuadDiscr
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨(mem_posHessianFundFinset_iff X t).mpr ⟨hred, hDX, hfund⟩,
                by rw [hrad_d]; exact ⟨hd1, hd3⟩⟩, hrad_d⟩⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    let _ : Fintype (PosHessianReducedCubicTuple d) := Fintype.ofEquiv _ hev
    rw [Nat.card_eq_fintype_card,
      ← Fintype.card_coe ((goodFundFinset X).filter
        fun t => radicandOfFundDiscr (-hessianAbsDiscr t) = d),
      Fintype.card_congr hev]
  have hgood_eq :
      (∑ d ∈ goodRadicands X, imagQuadClassSurjCount (Multiplicative (ZMod 3)) d) =
        (goodFundFinset X).card := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps_good]
    exact Finset.sum_congr rfl fun d hd => (hfiber_card d hd).symm
  -- 3. Bound the `d ∈ {-1, -3}` remainder on both sides!
  have hsurj_diff :
      (∑ d ∈ imagQuadRadicands X, imagQuadClassSurjCount (Multiplicative (ZMod 3)) d) ≤
        (goodFundFinset X).card + excSurjConst := by
    have hsub : goodRadicands X ⊆ imagQuadRadicands X := Finset.filter_subset _ _
    have hsdiff : (imagQuadRadicands X) \ (goodRadicands X) ⊆ ({-1, -3} : Finset ℤ) := by
      intro d hd
      rw [Finset.mem_sdiff, goodRadicands, Finset.mem_filter] at hd
      rw [Finset.mem_insert, Finset.mem_singleton]
      by_cases h1 : d = -1
      · exact Or.inl h1
      · exact Or.inr (Classical.not_not.mp fun h3 => hd.2 ⟨hd.1, h1, h3⟩)
    have hadd := Finset.sum_sdiff hsub
      (f := fun d => imagQuadClassSurjCount (Multiplicative (ZMod 3)) d)
    have hle : (∑ d ∈ (imagQuadRadicands X) \ (goodRadicands X),
        imagQuadClassSurjCount (Multiplicative (ZMod 3)) d) ≤ excSurjConst :=
      Finset.sum_le_sum_of_subset hsdiff
    rw [← hadd, hgood_eq, add_comm]
    exact Nat.add_le_add_left hle _
  have hbad_sub : (posHessianFundFinset X) \ (goodFundFinset X) ⊆ smallExcBox := by
    intro t ht
    rw [Finset.mem_sdiff, goodFundFinset, Finset.mem_filter] at ht
    obtain ⟨htFund, hbad⟩ := ht
    obtain ⟨hred, _, hfund⟩ := (mem_posHessianFundFinset_iff X t).mp htFund
    have hD_pos : 0 < hessianAbsDiscr t := hred.2.2.2.2.2.2
    have hF : IsFundNegDiscr (-hessianAbsDiscr t) :=
      ⟨neg_lt_zero.mpr hD_pos, neg_hessianAbsDiscr_mod4 t, hfund.1, hfund.2.1, fun l hl hl2 hd =>
        hfund.2.2 l hl hl2 (dvd_neg.mp hd)⟩
    have hspec := (radicandOfFundDiscr_spec hF).2.2
    have hrad_13 : radicandOfFundDiscr (-hessianAbsDiscr t) = -1 ∨
        radicandOfFundDiscr (-hessianAbsDiscr t) = -3 := by
      by_cases h1 : radicandOfFundDiscr (-hessianAbsDiscr t) = -1
      · exact Or.inl h1
      · exact Or.inr (Classical.not_not.mp fun h3 => hbad ⟨htFund, h1, h3⟩)
    have hD_le4 : hessianAbsDiscr t ≤ 4 := by
      rcases hrad_13 with h1 | h3
      · rw [h1] at hspec
        have hval : imagQuadDiscr (-1) = -4 := by
          unfold imagQuadDiscr
          simp
        omega
      · rw [h3] at hspec
        have hval : imagQuadDiscr (-3) = -3 := by
          unfold imagQuadDiscr
          simp
        omega
    exact mem_smallExcBox_of_discr_le_four hred hD_le4
  have hfund_upper :
      (posHessianFundFinset X).card ≤ (goodFundFinset X).card + smallExcBox.card := by
    have hsub : goodFundFinset X ⊆ posHessianFundFinset X := Finset.filter_subset _ _
    have hsd := Finset.card_sdiff_add_card_eq_card hsub
    have hle : ((posHessianFundFinset X) \ (goodFundFinset X)).card ≤ smallExcBox.card :=
      Finset.card_le_card hbad_sub
    rw [← hsd, add_comm]
    exact Nat.add_le_add_left hle _
  have h1_ge : (goodFundFinset X).card ≤
      ∑ d ∈ imagQuadRadicands X, imagQuadClassSurjCount (Multiplicative (ZMod 3)) d := by
    rw [← hgood_eq]
    exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have h2_ge : (goodFundFinset X).card ≤ (posHessianFundFinset X).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  rw [← Nat.cast_sum]
  exact real_abs_nat_sub_le h1_ge h2_ge hsurj_diff hfund_upper

/-! ### Section 2: Exact local prime densities at `p = 2` and odd primes `l ≥ 3` -/

/-- Canonical integer lift `{0, 1, 2, 3}⁴ ⊂ ℤ⁴` of a residue class in `(ZMod 4)⁴`. -/
def zmod4Lift (x : ZMod 4 × ZMod 4 × ZMod 4 × ZMod 4) : ℤ × ℤ × ℤ × ℤ :=
  ((x.1.val : ℤ), (x.2.1.val : ℤ), (x.2.2.1.val : ℤ), (x.2.2.2.val : ℤ))

/-- Mod-`4` projection `ℤ⁴ → (ZMod 4)⁴`. -/
def toZMod4Tuple (t : ℤ × ℤ × ℤ × ℤ) : ZMod 4 × ZMod 4 × ZMod 4 × ZMod 4 :=
  ((t.1 : ZMod 4), (t.2.1 : ZMod 4), (t.2.2.1 : ZMod 4), (t.2.2.2 : ZMod 4))

/-- Decidable mod-`4` admissibility test encoding `(-hessianAbsDiscr t) % 16 ∉ {0, 4}`. -/
def isAdmissibleMod4 (x : ZMod 4 × ZMod 4 × ZMod 4 × ZMod 4) : Bool :=
  let D := hessianAbsDiscr (zmod4Lift x)
  decide ((-D) % 16 ≠ 0 ∧ (-D) % 16 ≠ 4)

private theorem hessianAbsDiscr_shift_four (p q₁ r₁ s u₀ u₁ u₂ u₃ : ℤ) :
    ∃ k : ℤ,
      hessianAbsDiscr (p + 4 * u₀, q₁ + 4 * u₁, r₁ + 4 * u₂, s + 4 * u₃) -
        hessianAbsDiscr (p, q₁, r₁, s) =
      8 * (q₁ * r₁ - p * s) * (p * u₃ + q₁ * u₂ + r₁ * u₁ + s * u₀) + 16 * k := by
  refine ⟨-p ^ 2 * u₃ ^ 2 + p * q₁ * r₁ * u₃ + 2 * p * q₁ * s * u₂ + 6 * p * q₁ * u₂ * u₃ -
    3 * p * r₁ ^ 2 * u₂ + 2 * p * r₁ * s * u₁ + 6 * p * r₁ * u₁ * u₃ - 12 * p * r₁ * u₂ ^ 2 -
    4 * p * s * u₀ * u₃ + 6 * p * s * u₁ * u₂ - 8 * p * u₀ * u₃ ^ 2 + 24 * p * u₁ * u₂ * u₃ -
    16 * p * u₂ ^ 3 - q₁ ^ 3 * u₃ + q₁ ^ 2 * r₁ * u₂ - 3 * q₁ ^ 2 * s * u₁ -
    12 * q₁ ^ 2 * u₁ * u₃ + 3 * q₁ ^ 2 * u₂ ^ 2 + q₁ * r₁ ^ 2 * u₁ + q₁ * r₁ * s * u₀ +
    6 * q₁ * r₁ * u₀ * u₃ + 12 * q₁ * r₁ * u₁ * u₂ + 6 * q₁ * s * u₀ * u₂ -
    12 * q₁ * s * u₁ ^ 2 + 24 * q₁ * u₀ * u₂ * u₃ - 48 * q₁ * u₁ ^ 2 * u₃ +
    24 * q₁ * u₁ * u₂ ^ 2 - r₁ ^ 3 * u₀ - 12 * r₁ ^ 2 * u₀ * u₂ + 3 * r₁ ^ 2 * u₁ ^ 2 +
    6 * r₁ * s * u₀ * u₁ + 24 * r₁ * u₀ * u₁ * u₃ - 48 * r₁ * u₀ * u₂ ^ 2 +
    24 * r₁ * u₁ ^ 2 * u₂ - s ^ 2 * u₀ ^ 2 - 8 * s * u₀ ^ 2 * u₃ + 24 * s * u₀ * u₁ * u₂ -
    16 * s * u₁ ^ 3 - 16 * u₀ ^ 2 * u₃ ^ 2 + 96 * u₀ * u₁ * u₂ * u₃ - 64 * u₀ * u₂ ^ 3 -
    64 * u₁ ^ 3 * u₃ + 48 * u₁ ^ 2 * u₂ ^ 2, ?_⟩
  unfold hessianAbsDiscr hessianForm
  dsimp only
  ring

private theorem mod16_zero_or_four_iff_of_shift_four (p q₁ r₁ s u₀ u₁ u₂ u₃ : ℤ) :
    ((-hessianAbsDiscr (p + 4 * u₀, q₁ + 4 * u₁, r₁ + 4 * u₂, s + 4 * u₃)) % 16 = 0 ∨
      (-hessianAbsDiscr (p + 4 * u₀, q₁ + 4 * u₁, r₁ + 4 * u₂, s + 4 * u₃)) % 16 = 4) ↔
    ((-hessianAbsDiscr (p, q₁, r₁, s)) % 16 = 0 ∨
      (-hessianAbsDiscr (p, q₁, r₁, s)) % 16 = 4) := by
  have hstep : ∀ (p' q' r' s' v₀ v₁ v₂ v₃ : ℤ),
      ((-hessianAbsDiscr (p', q', r', s')) % 16 = 0 ∨
        (-hessianAbsDiscr (p', q', r', s')) % 16 = 4) →
      ((-hessianAbsDiscr (p' + 4 * v₀, q' + 4 * v₁, r' + 4 * v₂, s' + 4 * v₃)) % 16 = 0 ∨
        (-hessianAbsDiscr (p' + 4 * v₀, q' + 4 * v₁, r' + 4 * v₂, s' + 4 * v₃)) % 16 = 4) := by
    intro p' q' r' s' v₀ v₁ v₂ v₃ h04
    obtain ⟨k, hk⟩ := hessianAbsDiscr_shift_four p' q' r' s' v₀ v₁ v₂ v₃
    have hb2 : (q' * r' - p' * s') ^ 2 =
        4 * (q' ^ 2 - p' * r') * (r' ^ 2 - q' * s') - hessianAbsDiscr (p', q', r', s') := by
      unfold hessianAbsDiscr hessianForm; dsimp only; ring
    have hb_even : (q' * r' - p' * s') % 2 = 0 := by
      by_contra hodd
      have ho : (q' * r' - p' * s') % 2 = 1 := by omega
      have hdecomp : q' * r' - p' * s' = 2 * ((q' * r' - p' * s') / 2) + 1 := by omega
      have hsq_odd : (q' * r' - p' * s') ^ 2 =
          4 * (((q' * r' - p' * s') / 2) ^ 2 + ((q' * r' - p' * s') / 2)) + 1 := by
        linear_combination ((q' * r' - p' * s') + 2 * ((q' * r' - p' * s') / 2) + 1) * hdecomp
      have hmod4 : (-hessianAbsDiscr (p', q', r', s')) % 4 = 1 := by
        have h1 : -hessianAbsDiscr (p', q', r', s') =
            (q' * r' - p' * s') ^ 2 - 4 * (q' ^ 2 - p' * r') * (r' ^ 2 - q' * s') := by linarith
        rw [h1, hsq_odd,
          show 4 * (((q' * r' - p' * s') / 2) ^ 2 + ((q' * r' - p' * s') / 2)) + 1 -
              4 * (q' ^ 2 - p' * r') * (r' ^ 2 - q' * s') =
            (1 : ℤ) + 4 * (((q' * r' - p' * s') / 2) ^ 2 + ((q' * r' - p' * s') / 2) -
              (q' ^ 2 - p' * r') * (r' ^ 2 - q' * s')) by ring,
          Int.add_mul_emod_self_left]
        rfl
      rcases h04 with h0 | h4 <;> omega
    obtain ⟨m, hm⟩ := Int.dvd_of_emod_eq_zero hb_even
    let M : ℤ := m * (p' * v₃ + q' * v₂ + r' * v₁ + s' * v₀) + k
    have hdiff16 : -hessianAbsDiscr (p' + 4 * v₀, q' + 4 * v₁, r' + 4 * v₂, s' + 4 * v₃) =
        -hessianAbsDiscr (p', q', r', s') - 16 * M := by
      dsimp [M]; rw [hm] at hk; linarith
    have hmod_eq :
        (-hessianAbsDiscr (p' + 4 * v₀, q' + 4 * v₁, r' + 4 * v₂, s' + 4 * v₃)) % 16 =
          (-hessianAbsDiscr (p', q', r', s')) % 16 := by
      rw [hdiff16,
        show -hessianAbsDiscr (p', q', r', s') - 16 * M =
          -hessianAbsDiscr (p', q', r', s') + 16 * (-M) by ring,
        Int.add_mul_emod_self_left]
    rwa [hmod_eq]
  constructor
  · intro h
    have hback := hstep (p + 4 * u₀) (q₁ + 4 * u₁) (r₁ + 4 * u₂) (s + 4 * u₃) (-u₀) (-u₁) (-u₂) (-u₃) h
    have hp : p + 4 * u₀ + 4 * (-u₀) = p := by ring
    have hq : q₁ + 4 * u₁ + 4 * (-u₁) = q₁ := by ring
    have hr : r₁ + 4 * u₂ + 4 * (-u₂) = r₁ := by ring
    have hs : s + 4 * u₃ + 4 * (-u₃) = s := by ring
    rwa [hp, hq, hr, hs] at hback
  · exact hstep p q₁ r₁ s u₀ u₁ u₂ u₃

theorem isAdmissibleMod4_toZMod4Tuple_iff (t : ℤ × ℤ × ℤ × ℤ) :
    isAdmissibleMod4 (toZMod4Tuple t) = true ↔
      (-hessianAbsDiscr t) % 16 ≠ 0 ∧ (-hessianAbsDiscr t) % 16 ≠ 4 := by
  rcases t with ⟨p, q₁, r₁, s⟩
  unfold isAdmissibleMod4 toZMod4Tuple zmod4Lift
  dsimp only
  rw [decide_eq_true_eq]
  have hz : ∀ n : ℤ, ∃ u : ℤ, n = ((n : ZMod 4).val : ℤ) + 4 * u := by
    intro n
    have hdvd : ((4 : ℕ) : ℤ) ∣ (n - ((n : ZMod 4).val : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val, sub_self]
    rcases hdvd with ⟨u, hu⟩
    have hu' : n - ((n : ZMod 4).val : ℤ) = 4 * u := hu
    exact ⟨u, by linarith⟩
  obtain ⟨u₀, hu₀⟩ := hz p
  obtain ⟨u₁, hu₁⟩ := hz q₁
  obtain ⟨u₂, hu₂⟩ := hz r₁
  obtain ⟨u₃, hu₃⟩ := hz s
  have hiff := mod16_zero_or_four_iff_of_shift_four
    ((p : ZMod 4).val : ℤ) ((q₁ : ZMod 4).val : ℤ)
    ((r₁ : ZMod 4).val : ℤ) ((s : ZMod 4).val : ℤ) u₀ u₁ u₂ u₃
  rw [← hu₀, ← hu₁, ← hu₂, ← hu₃] at hiff
  rw [← not_or, ← not_or]
  exact not_congr hiff.symm

/-- Exact count of admissible mod-`4` residue classes: `144` out of `256` (`144 / 256 = 9 / 16`). -/
theorem card_admissibleMod4_eq :
    ((Finset.univ : Finset (ZMod 4 × ZMod 4 × ZMod 4 × ZMod 4)).filter
      fun x => isAdmissibleMod4 x = true).card = 144 := by
  simp only [Finset.card_filter, Fintype.sum_prod_type]
  decide

/-! ### Subsection 2.2: Exact `ZMod (l ^ 2)` local density at odd primes `l ≥ 3` -/

/-- Ring-valued Hessian discriminant polynomial `4 (q₁^2 - p r₁)(r₁^2 - q₁ s) - (q₁ r₁ - p s)^2`
over any commutative ring `R`. -/
def hessianDiscrRing {R : Type*} [CommRing R] (x : R × R × R × R) : R :=
  4 * (x.2.1 ^ 2 - x.1 * x.2.2.1) * (x.2.2.1 ^ 2 - x.2.1 * x.2.2.2) -
    (x.2.1 * x.2.2.1 - x.1 * x.2.2.2) ^ 2

/-- Mod-`m` projection `ℤ⁴ → (ZMod m)⁴`. -/
def toZModTuple (m : ℕ) (t : ℤ × ℤ × ℤ × ℤ) : ZMod m × ZMod m × ZMod m × ZMod m :=
  ((t.1 : ZMod m), (t.2.1 : ZMod m), (t.2.2.1 : ZMod m), (t.2.2.2 : ZMod m))

theorem hessianDiscrRing_toZModTuple_eq_zero_iff (m : ℕ) (t : ℤ × ℤ × ℤ × ℤ) :
    hessianDiscrRing (toZModTuple m t) = 0 ↔ ((m : ℤ) ∣ hessianAbsDiscr t) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  rcases t with ⟨p, q₁, r₁, s⟩
  unfold hessianDiscrRing toZModTuple hessianAbsDiscr hessianForm
  dsimp only
  push_cast
  rfl

private theorem hessianNormSyzygyRing {R : Type*} [CommRing R] (p q₁ r₁ s : R) :
    let a := q₁ ^ 2 - p * r₁
    let b := q₁ * r₁ - p * s
    p ^ 2 * hessianDiscrRing (p, q₁, r₁, s) + (2 * a * q₁ - b * p) ^ 2 = 4 * a ^ 3 := by
  dsimp only
  unfold hessianDiscrRing
  ring

private theorem isUnit_zmod_sq_iff {l : ℕ} (hl : l.Prime) {u : ZMod (l ^ 2)} :
    IsUnit u ↔ ¬ (l ∣ u.val) := by
  have : NeZero (l ^ 2) := ⟨pow_ne_zero 2 hl.ne_zero⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val u]
  rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff (by decide : 0 < 2),
    Nat.coprime_comm, hl.coprime_iff_not_dvd]

private theorem isUnit_two_zmod_sq {l : ℕ} (hl : l.Prime) (hl2 : l ≠ 2) :
    IsUnit (2 : ZMod (l ^ 2)) := by
  have : NeZero (l ^ 2) := ⟨pow_ne_zero 2 hl.ne_zero⟩
  rw [isUnit_zmod_sq_iff hl]
  have hl3 : 3 ≤ l := by have := hl.two_le; omega
  have hlt : 2 < l ^ 2 := by nlinarith
  have hval : ((2 : ZMod (l ^ 2)).val) = 2 := by
    change (((2 : ℕ) : ZMod (l ^ 2)).val) = 2
    exact ZMod.val_natCast_of_lt hlt
  rw [hval]
  intro hdvd
  have := Nat.le_of_dvd (by decide : 0 < 2) hdvd
  omega

private theorem sq_eq_zero_zmod_sq_iff {l : ℕ} (hl : l.Prime) {u : ZMod (l ^ 2)} :
    u ^ 2 = 0 ↔ l ∣ u.val := by
  have : NeZero (l ^ 2) := ⟨pow_ne_zero 2 hl.ne_zero⟩
  have hu_eq : u = (u.val : ZMod (l ^ 2)) := (ZMod.natCast_zmod_val u).symm
  have hsq_eq : u ^ 2 = ((u.val ^ 2 : ℕ) : ZMod (l ^ 2)) := by
    conv_lhs => rw [hu_eq]
    push_cast
    rfl
  rw [hsq_eq, ZMod.natCast_eq_zero_iff]
  constructor
  · rintro ⟨m, hm⟩
    have hdvd1 : l ∣ u.val * u.val :=
      ⟨l * m, by linarith [show u.val * u.val = u.val ^ 2 by ring,
        show l * (l * m) = l ^ 2 * m by ring]⟩
    exact (hl.dvd_mul.mp hdvd1).elim id id
  · rintro ⟨k, hk⟩
    exact ⟨k ^ 2, by rw [hk]; ring⟩

private theorem mul_eq_zero_of_dvd_val_zmod_sq {l : ℕ} (hl : l.Prime)
    {u v : ZMod (l ^ 2)} (hu : l ∣ u.val) (hv : l ∣ v.val) :
    u * v = 0 := by
  have : NeZero (l ^ 2) := ⟨pow_ne_zero 2 hl.ne_zero⟩
  rcases hu with ⟨a, ha⟩
  rcases hv with ⟨b, hb⟩
  have hprod : u * v = ((u.val * v.val : ℕ) : ZMod (l ^ 2)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val u, ← ZMod.natCast_zmod_val v]
    push_cast; rfl
  rw [hprod, ZMod.natCast_eq_zero_iff]
  exact ⟨a * b, by rw [ha, hb]; ring⟩

private theorem card_dvd_val_zmod_sq {l : ℕ} [NeZero (l ^ 2)] (hl : l.Prime) :
    ((Finset.univ : Finset (ZMod (l ^ 2))).filter fun u => l ∣ u.val).card = l := by
  let S := (Finset.univ : Finset (ZMod (l ^ 2))).filter fun u => l ∣ u.val
  have hev : Fin l ≃ {u // u ∈ S} :=
    { toFun := fun k =>
        ⟨((l * k.1 : ℕ) : ZMod (l ^ 2)), by
          have hlt : l * k.1 < l ^ 2 := by
            rw [sq]; exact Nat.mul_lt_mul_of_pos_left k.2 hl.pos
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [ZMod.val_natCast_of_lt hlt]
          exact ⟨k.1, rfl⟩⟩
      invFun := fun ⟨u, hu⟩ =>
        ⟨u.val / l, Nat.div_lt_of_lt_mul (by rw [← sq]; exact u.val_lt)⟩
      left_inv := fun k => by
        ext
        dsimp only
        have hlt : l * k.1 < l ^ 2 := by
          rw [sq]; exact Nat.mul_lt_mul_of_pos_left k.2 hl.pos
        rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_right _ hl.pos]
      right_inv := fun ⟨u, hu⟩ => by
        apply Subtype.ext
        dsimp only
        have hdvd : l ∣ u.val := (Finset.mem_filter.mp hu).2
        rw [Nat.mul_div_cancel' hdvd, ZMod.natCast_zmod_val] }
  rw [← Fintype.card_coe S, ← Fintype.card_congr hev, Fintype.card_fin]

private theorem card_not_dvd_val_zmod_sq {l : ℕ} [NeZero (l ^ 2)] (hl : l.Prime) :
    ((Finset.univ : Finset (ZMod (l ^ 2))).filter fun u => ¬ (l ∣ u.val)).card =
      l * (l - 1) := by
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (ZMod (l ^ 2)))) (p := fun u => l ∣ u.val)
  rw [card_dvd_val_zmod_sq hl, Finset.card_univ, ZMod.card] at hsum
  have hl1 : 1 ≤ l := hl.pos
  zify [hl1] at hsum ⊢
  linarith [show (l : ℤ) ^ 2 - (l : ℤ) = (l : ℤ) * ((l : ℤ) - 1) by ring]

private theorem card_cuspidal_cubic_zmod_sq {l : ℕ} [NeZero (l ^ 2)] (hl : l.Prime) (hl2 : l ≠ 2) :
    ((Finset.univ : Finset (ZMod (l ^ 2) × ZMod (l ^ 2))).filter
      fun p => p.2 ^ 2 = 4 * p.1 ^ 3).card = l * (2 * l - 1) := by
  let C := (Finset.univ : Finset (ZMod (l ^ 2) × ZMod (l ^ 2))).filter
    fun p => p.2 ^ 2 = 4 * p.1 ^ 3
  have hsplit := (Finset.card_filter_add_card_filter_not
    (s := C) (p := fun p => l ∣ p.1.val)).symm
  rw [hsplit]
  -- Part 1: `l ∣ a.val` has `l ^ 2` solutions
  let Dset := (Finset.univ : Finset (ZMod (l ^ 2))).filter fun u => l ∣ u.val
  have hpart1_eq : C.filter (fun p => l ∣ p.1.val) = Dset ×ˢ Dset := by
    ext ⟨a, U⟩
    simp only [C, Dset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
    constructor
    · rintro ⟨hU2, ha⟩
      have ha2 : a ^ 2 = 0 := (sq_eq_zero_zmod_sq_iff hl).mpr ha
      have h0 : 4 * a ^ 3 = 0 := by
        rw [show a ^ 3 = a ^ 2 * a by ring, ha2]; ring
      rw [h0] at hU2
      exact ⟨ha, (sq_eq_zero_zmod_sq_iff hl).mp hU2⟩
    · rintro ⟨ha, hU⟩
      have ha2 : a ^ 2 = 0 := (sq_eq_zero_zmod_sq_iff hl).mpr ha
      have hU2 : U ^ 2 = 0 := (sq_eq_zero_zmod_sq_iff hl).mpr hU
      refine ⟨?_, ha⟩
      rw [hU2, show a ^ 3 = a ^ 2 * a by ring, ha2]
      ring
  have hcard1 : (C.filter fun p => l ∣ p.1.val).card = l * l := by
    rw [hpart1_eq, Finset.card_product, card_dvd_val_zmod_sq hl]
  -- Part 2: `¬ (l ∣ a.val)` bijects with units `Uset` via `w ↦ (w ^ 2, 2 * w ^ 3)`!
  let Uset := (Finset.univ : Finset (ZMod (l ^ 2))).filter fun u => ¬ (l ∣ u.val)
  let C_unit := C.filter fun p => ¬ (l ∣ p.1.val)
  have hu2 : IsUnit (2 : ZMod (l ^ 2)) := isUnit_two_zmod_sq hl hl2
  have hev : {w // w ∈ Uset} ≃ {p // p ∈ C_unit} :=
    { toFun := fun ⟨w, hw⟩ =>
        ⟨(w ^ 2, 2 * w ^ 3), by
          have hw_u : IsUnit w := (isUnit_zmod_sq_iff hl).mpr (Finset.mem_filter.mp hw).2
          have hw2_u : IsUnit (w ^ 2) := hw_u.pow 2
          simp only [C_unit, C, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨by ring, (isUnit_zmod_sq_iff hl).mp hw2_u⟩⟩
      invFun := fun ⟨⟨a, U⟩, hp⟩ =>
        let ha_nd : ¬ (l ∣ a.val) := (Finset.mem_filter.mp hp).2
        let ha_u : IsUnit a := (isUnit_zmod_sq_iff hl).mpr ha_nd
        let h2a_u : IsUnit (2 * a) := hu2.mul ha_u
        let inv : ZMod (l ^ 2) := ↑(h2a_u.unit⁻¹)
        ⟨U * inv, by
          have hU_eq : U ^ 2 = 4 * a ^ 3 :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
          have hmul_inv : (2 * a) * inv = 1 := h2a_u.mul_val_inv
          have hw_sq : (U * inv) ^ 2 = a := by
            calc (U * inv) ^ 2 = U ^ 2 * inv ^ 2 := by ring
              _ = (4 * a ^ 3) * inv ^ 2 := by rw [hU_eq]
              _ = a * ((2 * a) * inv) ^ 2 := by ring
              _ = a * 1 ^ 2 := by rw [hmul_inv]
              _ = a := by ring
          have hw_u : IsUnit (U * inv) :=
            isUnit_of_dvd_unit ⟨U * inv, by rw [← sq, hw_sq]⟩ ha_u
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (isUnit_zmod_sq_iff hl).mp hw_u⟩⟩
      left_inv := fun ⟨w, hw⟩ => by
        apply Subtype.ext
        dsimp only
        have hw_u : IsUnit w := (isUnit_zmod_sq_iff hl).mpr (Finset.mem_filter.mp hw).2
        have h2w2_u : IsUnit (2 * w ^ 2) := hu2.mul (hw_u.pow 2)
        set inv : ZMod (l ^ 2) :=
          ↑((hu2.mul ((isUnit_zmod_sq_iff hl).mpr
            ((isUnit_zmod_sq_iff hl).mp (hw_u.pow 2)))).unit⁻¹)
        have hmul_inv : (2 * w ^ 2) * inv = 1 :=
          (hu2.mul ((isUnit_zmod_sq_iff hl).mpr
            ((isUnit_zmod_sq_iff hl).mp (hw_u.pow 2)))).mul_val_inv
        apply h2w2_u.mul_left_cancel
        calc (2 * w ^ 2) * ((2 * w ^ 3) * inv)
            = (2 * w ^ 3) * ((2 * w ^ 2) * inv) := by ring
          _ = (2 * w ^ 3) * 1 := by rw [hmul_inv]
          _ = (2 * w ^ 2) * w := by ring
      right_inv := fun ⟨⟨a, U⟩, hp⟩ => by
        apply Subtype.ext
        dsimp only
        have hU_eq : U ^ 2 = 4 * a ^ 3 :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        have ha_nd : ¬ (l ∣ a.val) := (Finset.mem_filter.mp hp).2
        set inv : ZMod (l ^ 2) := ↑((hu2.mul ((isUnit_zmod_sq_iff hl).mpr ha_nd)).unit⁻¹)
        have hmul_inv : (2 * a) * inv = 1 :=
          (hu2.mul ((isUnit_zmod_sq_iff hl).mpr ha_nd)).mul_val_inv
        have hw_sq : (U * inv) ^ 2 = a := by
          calc (U * inv) ^ 2 = U ^ 2 * inv ^ 2 := by ring
            _ = (4 * a ^ 3) * inv ^ 2 := by rw [hU_eq]
            _ = a * ((2 * a) * inv) ^ 2 := by ring
            _ = a * 1 ^ 2 := by rw [hmul_inv]
            _ = a := by ring
        have hw_cu : 2 * (U * inv) ^ 3 = U := by
          calc 2 * (U * inv) ^ 3 = 2 * (U * inv) * (U * inv) ^ 2 := by ring
            _ = 2 * (U * inv) * a := by rw [hw_sq]
            _ = U * ((2 * a) * inv) := by ring
            _ = U * 1 := by rw [hmul_inv]
            _ = U := by ring
        exact Prod.ext hw_sq hw_cu }
  have hcard2 : C_unit.card = l * (l - 1) := by
    rw [← Fintype.card_coe C_unit, ← Fintype.card_congr hev, Fintype.card_coe Uset,
      card_not_dvd_val_zmod_sq hl]
  change (C.filter fun p => l ∣ p.1.val).card + C_unit.card = l * (2 * l - 1)
  rw [hcard1, hcard2]
  have hl1 : 1 ≤ l := hl.pos
  have hl21 : 1 ≤ 2 * l := by omega
  zify [hl1, hl21]
  ring

private theorem card_fiber_case1_zmod_sq {l : ℕ} [NeZero (l ^ 2)] (hl : l.Prime) (hl2 : l ≠ 2)
    {p q₁ : ZMod (l ^ 2)} (hp : ¬ (l ∣ p.val)) :
    ((Finset.univ : Finset (ZMod (l ^ 2) × ZMod (l ^ 2))).filter
      fun rs => hessianDiscrRing (p, q₁, rs.1, rs.2) = 0).card = l * (2 * l - 1) := by
  have hp_u : IsUnit p := (isUnit_zmod_sq_iff hl).mpr hp
  let inv_p : ZMod (l ^ 2) := ↑(hp_u.unit⁻¹)
  have hp_inv : p * inv_p = 1 := hp_u.mul_val_inv
  let F := (Finset.univ : Finset (ZMod (l ^ 2) × ZMod (l ^ 2))).filter
    fun rs => hessianDiscrRing (p, q₁, rs.1, rs.2) = 0
  let C := (Finset.univ : Finset (ZMod (l ^ 2) × ZMod (l ^ 2))).filter
    fun aU => aU.2 ^ 2 = 4 * aU.1 ^ 3
  have hev : {rs // rs ∈ F} ≃ {aU // aU ∈ C} :=
    { toFun := fun ⟨⟨r₁, s⟩, hrs⟩ =>
        let a := q₁ ^ 2 - p * r₁
        let b := q₁ * r₁ - p * s
        ⟨(a, 2 * a * q₁ - b * p), by
          have h0 : hessianDiscrRing (p, q₁, r₁, s) = 0 := (Finset.mem_filter.mp hrs).2
          have hsyz := hessianNormSyzygyRing p q₁ r₁ s
          dsimp only at hsyz
          rw [h0, mul_zero, zero_add] at hsyz
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsyz⟩⟩
      invFun := fun ⟨⟨a, U⟩, haU⟩ =>
        let r₁ := (q₁ ^ 2 - a) * inv_p
        let b := (2 * a * q₁ - U) * inv_p
        let s := (q₁ * r₁ - b) * inv_p
        ⟨(r₁, s), by
          have hU2 : U ^ 2 = 4 * a ^ 3 := (Finset.mem_filter.mp haU).2
          have ha_rec : q₁ ^ 2 - p * r₁ = a := by
            dsimp [r₁]
            calc q₁ ^ 2 - p * ((q₁ ^ 2 - a) * inv_p)
                = q₁ ^ 2 - (q₁ ^ 2 - a) * (p * inv_p) := by ring
              _ = q₁ ^ 2 - (q₁ ^ 2 - a) * 1 := by rw [hp_inv]
              _ = a := by ring
          have hb_rec : q₁ * r₁ - p * s = b := by
            dsimp [s]
            calc q₁ * r₁ - p * ((q₁ * r₁ - b) * inv_p)
                = q₁ * r₁ - (q₁ * r₁ - b) * (p * inv_p) := by ring
              _ = q₁ * r₁ - (q₁ * r₁ - b) * 1 := by rw [hp_inv]
              _ = b := by ring
          have hU_rec : 2 * a * q₁ - b * p = U := by
            dsimp [b]
            calc 2 * a * q₁ - ((2 * a * q₁ - U) * inv_p) * p
                = 2 * a * q₁ - (2 * a * q₁ - U) * (p * inv_p) := by ring
              _ = 2 * a * q₁ - (2 * a * q₁ - U) * 1 := by rw [hp_inv]
              _ = U := by ring
          have hsyz := hessianNormSyzygyRing p q₁ r₁ s
          dsimp only at hsyz
          rw [ha_rec, hb_rec, hU_rec, hU2] at hsyz
          have hp2_D : p ^ 2 * hessianDiscrRing (p, q₁, r₁, s) = p ^ 2 * 0 := by
            calc p ^ 2 * hessianDiscrRing (p, q₁, r₁, s)
                = (p ^ 2 * hessianDiscrRing (p, q₁, r₁, s) + 4 * a ^ 3) - 4 * a ^ 3 := by ring
              _ = 4 * a ^ 3 - 4 * a ^ 3 := by rw [hsyz]
              _ = p ^ 2 * 0 := by ring
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (hp_u.pow 2).mul_left_cancel hp2_D⟩⟩
      left_inv := fun ⟨⟨r₁, s⟩, _⟩ => by
        apply Subtype.ext
        dsimp only
        have hr : (q₁ ^ 2 - (q₁ ^ 2 - p * r₁)) * inv_p = r₁ := by
          calc (q₁ ^ 2 - (q₁ ^ 2 - p * r₁)) * inv_p = r₁ * (p * inv_p) := by ring
            _ = r₁ * 1 := by rw [hp_inv]
            _ = r₁ := by ring
        have hb : (2 * (q₁ ^ 2 - p * r₁) * q₁ -
            (2 * (q₁ ^ 2 - p * r₁) * q₁ - (q₁ * r₁ - p * s) * p)) * inv_p =
            q₁ * r₁ - p * s := by
          calc (2 * (q₁ ^ 2 - p * r₁) * q₁ -
              (2 * (q₁ ^ 2 - p * r₁) * q₁ - (q₁ * r₁ - p * s) * p)) * inv_p
              = (q₁ * r₁ - p * s) * (p * inv_p) := by ring
            _ = (q₁ * r₁ - p * s) * 1 := by rw [hp_inv]
            _ = q₁ * r₁ - p * s := by ring
        refine Prod.ext hr ?_
        rw [hr, hb]
        calc (q₁ * r₁ - (q₁ * r₁ - p * s)) * inv_p = s * (p * inv_p) := by ring
          _ = s * 1 := by rw [hp_inv]
          _ = s := by ring
      right_inv := fun ⟨⟨a, U⟩, _⟩ => by
        apply Subtype.ext
        dsimp only
        have ha_rec : q₁ ^ 2 - p * ((q₁ ^ 2 - a) * inv_p) = a := by
          calc q₁ ^ 2 - p * ((q₁ ^ 2 - a) * inv_p)
              = q₁ ^ 2 - (q₁ ^ 2 - a) * (p * inv_p) := by ring
            _ = q₁ ^ 2 - (q₁ ^ 2 - a) * 1 := by rw [hp_inv]
            _ = a := by ring
        refine Prod.ext ha_rec ?_
        rw [ha_rec]
        set r₁ := (q₁ ^ 2 - a) * inv_p
        set b := (2 * a * q₁ - U) * inv_p
        have hb_rec : q₁ * r₁ - p * ((q₁ * r₁ - b) * inv_p) = b := by
          calc q₁ * r₁ - p * ((q₁ * r₁ - b) * inv_p)
              = q₁ * r₁ - (q₁ * r₁ - b) * (p * inv_p) := by ring
            _ = q₁ * r₁ - (q₁ * r₁ - b) * 1 := by rw [hp_inv]
            _ = b := by ring
        rw [hb_rec]
        dsimp [b]
        calc 2 * a * q₁ - ((2 * a * q₁ - U) * inv_p) * p
            = 2 * a * q₁ - (2 * a * q₁ - U) * (p * inv_p) := by ring
          _ = 2 * a * q₁ - (2 * a * q₁ - U) * 1 := by rw [hp_inv]
          _ = U := by ring }
  rw [← Fintype.card_coe F, Fintype.card_congr hev, Fintype.card_coe C,
    card_cuspidal_cubic_zmod_sq hl hl2]

private theorem card_fiber_case2_zmod_sq {l : ℕ} [NeZero (l ^ 2)] (hl : l.Prime) (hl2 : l ≠ 2)
    {p q₁ : ZMod (l ^ 2)} (hp : l ∣ p.val) (hq : ¬ (l ∣ q₁.val)) :
    ((Finset.univ : Finset (ZMod (l ^ 2) × ZMod (l ^ 2))).filter
      fun rs => hessianDiscrRing (p, q₁, rs.1, rs.2) = 0).card = l ^ 2 := by
  have hp2 : p ^ 2 = 0 := (sq_eq_zero_zmod_sq_iff hl).mpr hp
  have hu2 : IsUnit (2 : ZMod (l ^ 2)) := isUnit_two_zmod_sq hl hl2
  have hq_u : IsUnit q₁ := (isUnit_zmod_sq_iff hl).mpr hq
  -- For each `r₁ : ZMod (l ^ 2)`, `C₁ = 4 * q₁ ^ 3 - 6 * p * q₁ * r₁` is a unit, giving unique `s`!
  have hC1_u : ∀ r₁ : ZMod (l ^ 2), IsUnit (4 * q₁ ^ 3 - 6 * p * q₁ * r₁) := by
    intro r₁
    have hprod : (4 * q₁ ^ 3 - 6 * p * q₁ * r₁) * (4 * q₁ ^ 3 + 6 * p * q₁ * r₁) =
        (2 : ZMod (l ^ 2)) ^ 4 * q₁ ^ 6 := by
      calc (4 * q₁ ^ 3 - 6 * p * q₁ * r₁) * (4 * q₁ ^ 3 + 6 * p * q₁ * r₁)
          = 16 * q₁ ^ 6 - 36 * p ^ 2 * q₁ ^ 2 * r₁ ^ 2 := by ring
        _ = 16 * q₁ ^ 6 - 36 * 0 * q₁ ^ 2 * r₁ ^ 2 := by rw [hp2]
        _ = (2 : ZMod (l ^ 2)) ^ 4 * q₁ ^ 6 := by ring
    exact isUnit_of_dvd_unit ⟨4 * q₁ ^ 3 + 6 * p * q₁ * r₁, hprod.symm⟩
      ((hu2.pow 4).mul (hq_u.pow 6))
  have hlin : ∀ r₁ s : ZMod (l ^ 2),
      hessianDiscrRing (p, q₁, r₁, s) =
        (3 * q₁ ^ 2 * r₁ ^ 2 - 4 * p * r₁ ^ 3) - (4 * q₁ ^ 3 - 6 * p * q₁ * r₁) * s := by
    intro r₁ s
    unfold hessianDiscrRing
    dsimp only
    calc 4 * (q₁ ^ 2 - p * r₁) * (r₁ ^ 2 - q₁ * s) - (q₁ * r₁ - p * s) ^ 2
        = (3 * q₁ ^ 2 * r₁ ^ 2 - 4 * p * r₁ ^ 3) -
            (4 * q₁ ^ 3 - 6 * p * q₁ * r₁) * s - p ^ 2 * s ^ 2 := by ring
      _ = (3 * q₁ ^ 2 * r₁ ^ 2 - 4 * p * r₁ ^ 3) -
            (4 * q₁ ^ 3 - 6 * p * q₁ * r₁) * s - 0 * s ^ 2 := by rw [hp2]
      _ = (3 * q₁ ^ 2 * r₁ ^ 2 - 4 * p * r₁ ^ 3) -
            (4 * q₁ ^ 3 - 6 * p * q₁ * r₁) * s := by ring
  let F := (Finset.univ : Finset (ZMod (l ^ 2) × ZMod (l ^ 2))).filter
    fun rs => hessianDiscrRing (p, q₁, rs.1, rs.2) = 0
  have hev : ZMod (l ^ 2) ≃ {rs // rs ∈ F} :=
    { toFun := fun r₁ =>
        let inv1 : ZMod (l ^ 2) := ↑((hC1_u r₁).unit⁻¹)
        let s := (3 * q₁ ^ 2 * r₁ ^ 2 - 4 * p * r₁ ^ 3) * inv1
        ⟨(r₁, s), by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          dsimp only
          rw [hlin r₁ s]
          dsimp [s]
          have hmul : (4 * q₁ ^ 3 - 6 * p * q₁ * r₁) * inv1 = 1 := (hC1_u r₁).mul_val_inv
          calc (3 * q₁ ^ 2 * r₁ ^ 2 - 4 * p * r₁ ^ 3) -
                (4 * q₁ ^ 3 - 6 * p * q₁ * r₁) *
                  ((3 * q₁ ^ 2 * r₁ ^ 2 - 4 * p * r₁ ^ 3) * inv1)
              = (3 * q₁ ^ 2 * r₁ ^ 2 - 4 * p * r₁ ^ 3) *
                  (1 - (4 * q₁ ^ 3 - 6 * p * q₁ * r₁) * inv1) := by ring
            _ = (3 * q₁ ^ 2 * r₁ ^ 2 - 4 * p * r₁ ^ 3) * (1 - 1) := by rw [hmul]
            _ = 0 := by ring⟩
      invFun := fun ⟨rs, _⟩ => rs.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨r₁, s⟩, hrs⟩ => by
        apply Subtype.ext
        dsimp only
        refine Prod.ext rfl ?_
        have h0 : hessianDiscrRing (p, q₁, r₁, s) = 0 := (Finset.mem_filter.mp hrs).2
        rw [hlin r₁ s] at h0
        set inv1 : ZMod (l ^ 2) := ↑((hC1_u r₁).unit⁻¹)
        have hmul : (4 * q₁ ^ 3 - 6 * p * q₁ * r₁) * inv1 = 1 := (hC1_u r₁).mul_val_inv
        apply (hC1_u r₁).mul_left_cancel
        calc (4 * q₁ ^ 3 - 6 * p * q₁ * r₁) *
              ((3 * q₁ ^ 2 * r₁ ^ 2 - 4 * p * r₁ ^ 3) * inv1)
            = (3 * q₁ ^ 2 * r₁ ^ 2 - 4 * p * r₁ ^ 3) *
                ((4 * q₁ ^ 3 - 6 * p * q₁ * r₁) * inv1) := by ring
          _ = (3 * q₁ ^ 2 * r₁ ^ 2 - 4 * p * r₁ ^ 3) * 1 := by rw [hmul]
          _ = ((3 * q₁ ^ 2 * r₁ ^ 2 - 4 * p * r₁ ^ 3) -
                (4 * q₁ ^ 3 - 6 * p * q₁ * r₁) * s) +
                (4 * q₁ ^ 3 - 6 * p * q₁ * r₁) * s := by ring
          _ = 0 + (4 * q₁ ^ 3 - 6 * p * q₁ * r₁) * s := by rw [h0]
          _ = (4 * q₁ ^ 3 - 6 * p * q₁ * r₁) * s := by ring }
  rw [← Fintype.card_coe F, ← Fintype.card_congr hev, ZMod.card]

private theorem card_fiber_case3_zmod_sq {l : ℕ} [NeZero (l ^ 2)] (hl : l.Prime) (hl2 : l ≠ 2)
    {p q₁ : ZMod (l ^ 2)} (hp : l ∣ p.val) (hq : l ∣ q₁.val) :
    ((Finset.univ : Finset (ZMod (l ^ 2) × ZMod (l ^ 2))).filter
      fun rs => hessianDiscrRing (p, q₁, rs.1, rs.2) = 0).card =
      if p = 0 then l ^ 4 else l ^ 3 := by
  have hp2 : p ^ 2 = 0 := (sq_eq_zero_zmod_sq_iff hl).mpr hp
  have hq2 : q₁ ^ 2 = 0 := (sq_eq_zero_zmod_sq_iff hl).mpr hq
  have hpq : p * q₁ = 0 := mul_eq_zero_of_dvd_val_zmod_sq hl hp hq
  have hu4 : IsUnit (4 : ZMod (l ^ 2)) := by
    rw [show (4 : ZMod (l ^ 2)) = 2 * 2 by ring]
    exact (isUnit_two_zmod_sq hl hl2).mul (isUnit_two_zmod_sq hl hl2)
  have hsimp : ∀ r₁ s : ZMod (l ^ 2),
      hessianDiscrRing (p, q₁, r₁, s) = -(4 * (p * r₁ ^ 3)) := by
    intro r₁ s
    unfold hessianDiscrRing
    dsimp only
    calc 4 * (q₁ ^ 2 - p * r₁) * (r₁ ^ 2 - q₁ * s) - (q₁ * r₁ - p * s) ^ 2
        = 4 * q₁ ^ 2 * r₁ ^ 2 - 4 * q₁ ^ 3 * s - 4 * p * r₁ ^ 3 +
            6 * (p * q₁) * r₁ * s - q₁ ^ 2 * r₁ ^ 2 - p ^ 2 * s ^ 2 := by ring
      _ = 4 * 0 * r₁ ^ 2 - 4 * (0 * q₁) * s - 4 * p * r₁ ^ 3 +
            6 * 0 * r₁ * s - 0 * r₁ ^ 2 - 0 * s ^ 2 := by
          rw [hq2, show q₁ ^ 3 = q₁ ^ 2 * q₁ by ring, hq2, hpq, hp2]
      _ = -(4 * (p * r₁ ^ 3)) := by ring
  have hiff : ∀ r₁ s : ZMod (l ^ 2),
      hessianDiscrRing (p, q₁, r₁, s) = 0 ↔ p * r₁ ^ 3 = 0 := by
    intro r₁ s
    rw [hsimp r₁ s, neg_eq_zero]
    constructor
    · intro h
      exact hu4.mul_left_cancel (by rw [h, mul_zero])
    · intro h
      rw [h, mul_zero]
  by_cases hp0 : p = 0
  · simp only [hp0, ↓reduceIte]
    have hall : ((Finset.univ : Finset (ZMod (l ^ 2) × ZMod (l ^ 2))).filter
        fun rs => hessianDiscrRing (0, q₁, rs.1, rs.2) = 0) = Finset.univ := by
      ext ⟨r₁, s⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have h0 := hiff r₁ s
      rw [hp0] at h0
      rw [h0, zero_mul]
    rw [hall, Finset.card_univ, Fintype.card_prod, ZMod.card]
    ring
  · simp only [hp0, ↓reduceIte]
    let Dset := (Finset.univ : Finset (ZMod (l ^ 2))).filter fun u => l ∣ u.val
    have hset : ((Finset.univ : Finset (ZMod (l ^ 2) × ZMod (l ^ 2))).filter
        fun rs => hessianDiscrRing (p, q₁, rs.1, rs.2) = 0) =
        Dset ×ˢ (Finset.univ : Finset (ZMod (l ^ 2))) := by
      ext ⟨r₁, s⟩
      simp only [Dset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true]
      rw [hiff r₁ s]
      rcases hp with ⟨k, hk⟩
      have hk_ndvd : ¬ (l ∣ k) := by
        rintro ⟨m, rfl⟩
        apply hp0
        rw [← ZMod.natCast_zmod_val p, hk, show l * (l * m) = l ^ 2 * m by ring]
        exact (ZMod.natCast_eq_zero_iff _ _).mpr ⟨m, rfl⟩
      have hpr3 : p * r₁ ^ 3 = ((p.val * r₁.val ^ 3 : ℕ) : ZMod (l ^ 2)) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val p, ← ZMod.natCast_zmod_val r₁]
        push_cast; rfl
      rw [hpr3, ZMod.natCast_eq_zero_iff, hk]
      constructor
      · rintro ⟨m, hm⟩
        have hdvd_kr : l ∣ k * r₁.val ^ 3 := by
          refine ⟨m, ?_⟩
          apply Nat.eq_of_mul_eq_mul_left hl.pos
          linarith [show l * (l * m) = l ^ 2 * m by ring,
            show l * (k * r₁.val ^ 3) = l * k * r₁.val ^ 3 by ring]
        have hdvd_r3 : l ∣ r₁.val ^ 3 := (hl.dvd_mul.mp hdvd_kr).resolve_left hk_ndvd
        exact hl.dvd_of_dvd_pow hdvd_r3
      · rintro ⟨m, hm⟩
        exact ⟨k * l ^ 2 * m ^ 3, by rw [hm]; ring⟩
    rw [hset, Finset.card_product, card_dvd_val_zmod_sq hl, Finset.card_univ, ZMod.card]
    ring

/-- Exact local non-vanishing count modulo `l ^ 2` for every odd prime `l ≥ 3`:
among the `l ^ 8` tuples in `(ZMod (l ^ 2))⁴`, exactly `l ^ 4 * (l ^ 2 - 1) ^ 2` have
`hessianDiscrRing x ≠ 0`. -/
theorem card_nonzero_hessianDiscr_zmod_sq {l : ℕ} (hl : l.Prime) (hl2 : l ≠ 2) :
    letI : NeZero (l ^ 2) := ⟨pow_ne_zero 2 hl.ne_zero⟩
    ((Finset.univ : Finset (ZMod (l ^ 2) × ZMod (l ^ 2) × ZMod (l ^ 2) × ZMod (l ^ 2))).filter
      fun x => hessianDiscrRing x ≠ 0).card =
    l ^ 4 * (l ^ 2 - 1) ^ 2 := by
  have : NeZero (l ^ 2) := ⟨pow_ne_zero 2 hl.ne_zero⟩
  let R := ZMod (l ^ 2)
  let Zset := (Finset.univ : Finset (R × R × R × R)).filter fun x => hessianDiscrRing x = 0
  let NZset := (Finset.univ : Finset (R × R × R × R)).filter fun x => hessianDiscrRing x ≠ 0
  have hcomp : Zset.card + NZset.card = l ^ 8 := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (R × R × R × R))) (p := fun x => hessianDiscrRing x = 0)
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, ZMod.card] at h
    convert h using 1
    ring
  -- Count `Zset` fiberwise over `(p, q₁) ∈ R × R`!
  have hZ_fib : Zset.card =
      ∑ pq ∈ (Finset.univ : Finset (R × R)),
        ((Finset.univ : Finset (R × R)).filter
          fun rs => hessianDiscrRing (pq.1, pq.2, rs.1, rs.2) = 0).card := by
    have hmaps : ∀ x ∈ Zset, (x.1, x.2.1) ∈ (Finset.univ : Finset (R × R)) :=
      fun _ _ => Finset.mem_univ _
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun ⟨p, q₁⟩ _ => ?_
    refine Finset.card_bij (fun x _ => (x.2.2.1, x.2.2.2))
      (fun ⟨p', q', r₁, s⟩ hx => by
        obtain ⟨hxZ, hpq⟩ := Finset.mem_filter.mp hx
        have h0 := (Finset.mem_filter.mp hxZ).2
        cases hpq
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
      (fun ⟨p₁, q₁', r₁, s₁⟩ hx₁ ⟨p₂, q₂', r₂, s₂⟩ hx₂ hEq => by
        have hpq₁ := (Finset.mem_filter.mp hx₁).2
        have hpq₂ := (Finset.mem_filter.mp hx₂).2
        cases hpq₁; cases hpq₂; cases hEq
        rfl)
      (fun ⟨r₁, s⟩ hrs =>
        ⟨(p, q₁, r₁, s), Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hrs).2⟩, rfl⟩, rfl⟩)
  -- Split `pq = (p, q₁)` into `¬ (l ∣ p.val)` and `l ∣ p.val`
  let Fib (pq : R × R) : ℕ :=
    ((Finset.univ : Finset (R × R)).filter
      fun rs => hessianDiscrRing (pq.1, pq.2, rs.1, rs.2) = 0).card
  change NZset.card = l ^ 4 * (l ^ 2 - 1) ^ 2
  have hZ_eq : Zset.card = l ^ 4 * (2 * l ^ 2 - 1) := by
    rw [hZ_fib]
    change (∑ pq ∈ (Finset.univ : Finset (R × R)), Fib pq) = l ^ 4 * (2 * l ^ 2 - 1)
    rw [← Finset.univ_product_univ, Finset.sum_product]
    have hsplit_p := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset R)
      (fun p => l ∣ p.val) (fun p => ∑ q₁ ∈ (Finset.univ : Finset R), Fib (p, q₁))).symm
    rw [hsplit_p]
    let Dset := (Finset.univ : Finset R).filter fun u => l ∣ u.val
    let Uset := (Finset.univ : Finset R).filter fun u => ¬ (l ∣ u.val)
    -- Sum 1: `p ∈ Uset`
    have hsum1 : (∑ p ∈ Uset, ∑ q₁ ∈ (Finset.univ : Finset R), Fib (p, q₁)) =
        (l * (l - 1)) * (l ^ 2 * (l * (2 * l - 1))) := by
      have hinner : ∀ p ∈ Uset,
          (∑ q₁ ∈ (Finset.univ : Finset R), Fib (p, q₁)) = l ^ 2 * (l * (2 * l - 1)) := by
        intro p hp
        have hp_nd : ¬ (l ∣ p.val) := (Finset.mem_filter.mp hp).2
        have hcongr : ∀ q₁ ∈ (Finset.univ : Finset R), Fib (p, q₁) = l * (2 * l - 1) :=
          fun q₁ _ => card_fiber_case1_zmod_sq hl hl2 hp_nd
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, card_not_dvd_val_zmod_sq hl, smul_eq_mul]
    -- Sum 2: `p ∈ Dset`, split `q₁` into `Dset` and `Uset`
    have hsum2 : (∑ p ∈ Dset, ∑ q₁ ∈ (Finset.univ : Finset R), Fib (p, q₁)) =
        l * ((l * (l - 1)) * l ^ 2) + (l * l ^ 4 + (l - 1) * (l * l ^ 3)) := by
      have hq_sp : ∀ p ∈ Dset,
          (∑ q₁ ∈ (Finset.univ : Finset R), Fib (p, q₁)) =
            (l * (l - 1)) * l ^ 2 + (if p = 0 then l * l ^ 4 else l * l ^ 3) := by
        intro p hp
        have hp_d : l ∣ p.val := (Finset.mem_filter.mp hp).2
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset R) (fun q₁ => l ∣ q₁.val)]
        have hqU : (∑ q₁ ∈ Uset, Fib (p, q₁)) = (l * (l - 1)) * l ^ 2 := by
          have hc : ∀ q₁ ∈ Uset, Fib (p, q₁) = l ^ 2 := fun q₁ hq =>
            card_fiber_case2_zmod_sq hl hl2 hp_d (Finset.mem_filter.mp hq).2
          rw [Finset.sum_congr rfl hc, Finset.sum_const, card_not_dvd_val_zmod_sq hl, smul_eq_mul]
        have hqD : (∑ q₁ ∈ Dset, Fib (p, q₁)) = if p = 0 then l * l ^ 4 else l * l ^ 3 := by
          have hc : ∀ q₁ ∈ Dset, Fib (p, q₁) = if p = 0 then l ^ 4 else l ^ 3 := fun q₁ hq =>
            card_fiber_case3_zmod_sq hl hl2 hp_d (Finset.mem_filter.mp hq).2
          rw [Finset.sum_congr rfl hc, Finset.sum_const, card_dvd_val_zmod_sq hl, smul_eq_mul]
          split_ifs <;> rfl
        rw [hqD, hqU, add_comm]
      rw [Finset.sum_congr rfl hq_sp, Finset.sum_add_distrib, Finset.sum_const,
        card_dvd_val_zmod_sq hl, smul_eq_mul]
      congr 1
      have h0_mem : (0 : R) ∈ Dset := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by simp⟩
      rw [← Finset.add_sum_erase Dset _ h0_mem]
      simp only [↓reduceIte]
      have herase : ∀ p ∈ Dset.erase 0,
          (if p = 0 then l * l ^ 4 else l * l ^ 3) = l * l ^ 3 := by
        intro p hp
        have hne : p ≠ 0 := (Finset.mem_erase.mp hp).1
        simp [hne]
      rw [Finset.sum_congr rfl herase, Finset.sum_const, Finset.card_erase_of_mem h0_mem,
        card_dvd_val_zmod_sq hl, smul_eq_mul]
    change (∑ p ∈ Dset, ∑ q₁ ∈ (Finset.univ : Finset R), Fib (p, q₁)) +
        (∑ p ∈ Uset, ∑ q₁ ∈ (Finset.univ : Finset R), Fib (p, q₁)) =
      l ^ 4 * (2 * l ^ 2 - 1)
    rw [hsum2, hsum1]
    have hl1 : 1 ≤ l := hl.pos
    have hl21 : 1 ≤ 2 * l := by omega
    have hl2sq1 : 1 ≤ 2 * l ^ 2 := by nlinarith
    zify [hl1, hl21, hl2sq1]
    ring
  rw [hZ_eq] at hcomp
  have hl1 : 1 ≤ l := hl.pos
  have hl1sq : 1 ≤ l ^ 2 := by nlinarith
  have hl2sq1 : 1 ≤ 2 * l ^ 2 := by nlinarith
  zify [hl1, hl1sq, hl2sq1] at hcomp ⊢
  linarith [show (l : ℤ) ^ 8 - (l : ℤ) ^ 4 * (2 * (l : ℤ) ^ 2 - 1) =
    (l : ℤ) ^ 4 * ((l : ℤ) ^ 2 - 1) ^ 2 by ring]

/-! ### Subsection 2.3: Chinese Remainder Theorem product density and `36 / π ^ 4` limit -/

/-- Coordinatewise `ZMod.castHom` reduction `(ZMod M)⁴ → (ZMod d)⁴` for `d ∣ M`. -/
def mapZModTuple {M d : ℕ} (hdvd : d ∣ M)
    (x : ZMod M × ZMod M × ZMod M × ZMod M) :
    ZMod d × ZMod d × ZMod d × ZMod d :=
  (ZMod.castHom hdvd (ZMod d) x.1,
   ZMod.castHom hdvd (ZMod d) x.2.1,
   ZMod.castHom hdvd (ZMod d) x.2.2.1,
   ZMod.castHom hdvd (ZMod d) x.2.2.2)

theorem mapZModTuple_toZModTuple {M d : ℕ} (hdvd : d ∣ M) (t : ℤ × ℤ × ℤ × ℤ) :
    mapZModTuple hdvd (toZModTuple M t) = toZModTuple d t := by
  rcases t with ⟨p, q₁, r₁, s⟩
  unfold mapZModTuple toZModTuple
  simp only [map_intCast]

private theorem mapZModTuple_comp {M₁ M₂ d : ℕ} (hd₁ : d ∣ M₁) (hd₂ : M₁ ∣ M₂)
    (x : ZMod M₂ × ZMod M₂ × ZMod M₂ × ZMod M₂) :
    mapZModTuple hd₁ (mapZModTuple hd₂ x) = mapZModTuple (dvd_trans hd₁ hd₂) x := by
  have hhom : (ZMod.castHom hd₁ (ZMod d)).comp (ZMod.castHom hd₂ (ZMod M₁)) =
      ZMod.castHom (dvd_trans hd₁ hd₂) (ZMod d) :=
    RingHom.ext_zmod _ _
  have happ : ∀ u : ZMod M₂,
      ZMod.castHom hd₁ (ZMod d) (ZMod.castHom hd₂ (ZMod M₁) u) =
        ZMod.castHom (dvd_trans hd₁ hd₂) (ZMod d) u :=
    fun u => RingHom.congr_fun hhom u
  unfold mapZModTuple
  simp only [happ]

/-- Odd primes in `[3, Z]`. -/
def oddPrimesUpTo (Z : ℕ) : Finset ℕ :=
  (Finset.Icc 3 Z).filter Nat.Prime

/-- Sieve modulus `4 * ∏_{l ∈ S} l ^ 2` attached to a finite set `S` of odd primes. -/
def sieveModOfFinset (S : Finset ℕ) : ℕ :=
  4 * ∏ l ∈ S, l ^ 2

theorem sieveModOfFinset_pos {S : Finset ℕ} (hS : ∀ l ∈ S, l.Prime ∧ l ≠ 2) :
    0 < sieveModOfFinset S := by
  unfold sieveModOfFinset
  refine Nat.mul_pos (by decide) (Finset.prod_pos fun l hl => ?_)
  exact pow_pos (hS l hl).1.pos 2

theorem four_dvd_sieveModOfFinset (S : Finset ℕ) : 4 ∣ sieveModOfFinset S :=
  dvd_mul_right 4 _

theorem sq_dvd_sieveModOfFinset {S : Finset ℕ} {l : ℕ} (hl : l ∈ S) :
    l ^ 2 ∣ sieveModOfFinset S :=
  dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun q => q ^ 2) hl) 4

/-- Decidable admissibility predicate on `(ZMod (sieveModOfFinset S))⁴`: mod-`4` fundamental
discriminant admissibility together with `l ^ 2 ∤ D` for all `l ∈ S`. -/
def isAdmissibleOnFinset (S : Finset ℕ)
    (x : ZMod (sieveModOfFinset S) × ZMod (sieveModOfFinset S) ×
         ZMod (sieveModOfFinset S) × ZMod (sieveModOfFinset S)) : Bool :=
  isAdmissibleMod4 (mapZModTuple (four_dvd_sieveModOfFinset S) x) &&
    decide (∀ l : {q // q ∈ S},
      hessianDiscrRing (mapZModTuple (sq_dvd_sieveModOfFinset l.2) x) ≠ 0)

theorem isAdmissibleOnFinset_toZModTuple_iff (S : Finset ℕ) (t : ℤ × ℤ × ℤ × ℤ) :
    isAdmissibleOnFinset S (toZModTuple (sieveModOfFinset S) t) = true ↔
      (-hessianAbsDiscr t) % 16 ≠ 0 ∧ (-hessianAbsDiscr t) % 16 ≠ 4 ∧
        ∀ l ∈ S, ¬ ((l : ℤ) ^ 2 ∣ hessianAbsDiscr t) := by
  unfold isAdmissibleOnFinset
  rw [Bool.and_eq_true, decide_eq_true_eq, mapZModTuple_toZModTuple]
  have h4 : toZModTuple 4 t = toZMod4Tuple t := rfl
  rw [h4, isAdmissibleMod4_toZMod4Tuple_iff]
  constructor
  · rintro ⟨⟨h16_0, h16_4⟩, hall⟩
    refine ⟨h16_0, h16_4, fun l hl => ?_⟩
    have h0 := hall ⟨l, hl⟩
    rw [mapZModTuple_toZModTuple] at h0
    intro hdvd
    apply h0
    rw [hessianDiscrRing_toZModTuple_eq_zero_iff]
    exact_mod_cast hdvd
  · rintro ⟨h16_0, h16_4, hall⟩
    refine ⟨⟨h16_0, h16_4⟩, fun ⟨l, hl⟩ => ?_⟩
    rw [mapZModTuple_toZModTuple]
    intro h0
    rw [hessianDiscrRing_toZModTuple_eq_zero_iff] at h0
    exact hall l hl (by exact_mod_cast h0)

private theorem coprime_sieveModOfFinset_sq {S : Finset ℕ} {q : ℕ}
    (hS : ∀ l ∈ S, l.Prime ∧ l ≠ 2) (hq : q.Prime) (hq2 : q ≠ 2) (hqS : q ∉ S) :
    Nat.Coprime (sieveModOfFinset S) (q ^ 2) := by
  unfold sieveModOfFinset
  have hq_odd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left hq2
  have hcop4 : Nat.Coprime 4 (q ^ 2) :=
    ((Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hq_odd)).pow 2 2)
  refine hcop4.mul_left ?_
  refine Nat.Coprime.prod_left fun l hl => ?_
  have hl_p := (hS l hl).1
  have hne : l ≠ q := fun hEq => hqS (hEq ▸ hl)
  exact ((hl_p.coprime_iff_not_dvd.mpr fun hd =>
    hne ((Nat.prime_dvd_prime_iff_eq hl_p hq).mp hd)).pow 2 2)

private def crtFourTupleEquiv {M₁ M₂ : ℕ} (hcop : Nat.Coprime M₁ M₂) :
    (ZMod (M₁ * M₂) × ZMod (M₁ * M₂) × ZMod (M₁ * M₂) × ZMod (M₁ * M₂)) ≃
      (ZMod M₁ × ZMod M₁ × ZMod M₁ × ZMod M₁) ×
        (ZMod M₂ × ZMod M₂ × ZMod M₂ × ZMod M₂) :=
  let e := (ZMod.chineseRemainder hcop).toEquiv
  { toFun := fun ⟨a, b, c, d⟩ =>
      (((e a).1, (e b).1, (e c).1, (e d).1), ((e a).2, (e b).2, (e c).2, (e d).2))
    invFun := fun ⟨⟨a₁, b₁, c₁, d₁⟩, ⟨a₂, b₂, c₂, d₂⟩⟩ =>
      (e.symm (a₁, a₂), e.symm (b₁, b₂), e.symm (c₁, c₂), e.symm (d₁, d₂))
    left_inv := fun ⟨a, b, c, d⟩ => by
      dsimp only
      simp only [Prod.mk.eta, Equiv.symm_apply_apply]
    right_inv := fun ⟨⟨a₁, b₁, c₁, d₁⟩, ⟨a₂, b₂, c₂, d₂⟩⟩ => by
      dsimp only
      simp only [Equiv.apply_symm_apply] }

private theorem crtFourTupleEquiv_fst {M₁ M₂ : ℕ} (hcop : Nat.Coprime M₁ M₂)
    (x : ZMod (M₁ * M₂) × ZMod (M₁ * M₂) × ZMod (M₁ * M₂) × ZMod (M₁ * M₂)) :
    (crtFourTupleEquiv hcop x).1 = mapZModTuple (dvd_mul_right M₁ M₂) x := by
  have hhom : (RingHom.fst (ZMod M₁) (ZMod M₂)).comp
      (ZMod.chineseRemainder hcop : ZMod (M₁ * M₂) →+* ZMod M₁ × ZMod M₂) =
      ZMod.castHom (dvd_mul_right M₁ M₂) (ZMod M₁) :=
    RingHom.ext_zmod _ _
  have happ : ∀ u : ZMod (M₁ * M₂),
      (ZMod.chineseRemainder hcop u).1 = ZMod.castHom (dvd_mul_right M₁ M₂) (ZMod M₁) u :=
    fun u => RingHom.congr_fun hhom u
  rcases x with ⟨a, b, c, d⟩
  unfold crtFourTupleEquiv mapZModTuple
  dsimp only
  simp only [RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe, happ]
  rfl

private theorem crtFourTupleEquiv_snd {M₁ M₂ : ℕ} (hcop : Nat.Coprime M₁ M₂)
    (x : ZMod (M₁ * M₂) × ZMod (M₁ * M₂) × ZMod (M₁ * M₂) × ZMod (M₁ * M₂)) :
    (crtFourTupleEquiv hcop x).2 = mapZModTuple (dvd_mul_left M₂ M₁) x := by
  have hhom : (RingHom.snd (ZMod M₁) (ZMod M₂)).comp
      (ZMod.chineseRemainder hcop : ZMod (M₁ * M₂) →+* ZMod M₁ × ZMod M₂) =
      ZMod.castHom (dvd_mul_left M₂ M₁) (ZMod M₂) :=
    RingHom.ext_zmod _ _
  have happ : ∀ u : ZMod (M₁ * M₂),
      (ZMod.chineseRemainder hcop u).2 = ZMod.castHom (dvd_mul_left M₂ M₁) (ZMod M₂) u :=
    fun u => RingHom.congr_fun hhom u
  rcases x with ⟨a, b, c, d⟩
  unfold crtFourTupleEquiv mapZModTuple
  dsimp only
  simp only [RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe, happ]
  rfl

theorem card_isAdmissibleOnFinset_eq {S : Finset ℕ} (hS : ∀ l ∈ S, l.Prime ∧ l ≠ 2) :
    letI : NeZero (sieveModOfFinset S) := ⟨(sieveModOfFinset_pos hS).ne'⟩
    ((Finset.univ : Finset (ZMod (sieveModOfFinset S) × ZMod (sieveModOfFinset S) ×
      ZMod (sieveModOfFinset S) × ZMod (sieveModOfFinset S))).filter
      fun x => isAdmissibleOnFinset S x = true).card =
    144 * ∏ l ∈ S, l ^ 4 * (l ^ 2 - 1) ^ 2 := by
  induction S using Finset.induction_on with
  | empty =>
    have hM : sieveModOfFinset ∅ = 4 := by simp [sieveModOfFinset]
    have : NeZero (sieveModOfFinset ∅) := ⟨by rw [hM]; decide⟩
    simp only [Finset.prod_empty, mul_one]
    have hd1 : 4 ∣ sieveModOfFinset ∅ := four_dvd_sieveModOfFinset ∅
    have hd2 : sieveModOfFinset ∅ ∣ 4 := by rw [hM]
    let e0 :
        (ZMod (sieveModOfFinset ∅) × ZMod (sieveModOfFinset ∅) ×
          ZMod (sieveModOfFinset ∅) × ZMod (sieveModOfFinset ∅)) ≃
        (ZMod 4 × ZMod 4 × ZMod 4 × ZMod 4) :=
      { toFun := mapZModTuple hd1
        invFun := mapZModTuple hd2
        left_inv := fun x => by
          rw [mapZModTuple_comp]
          have hid : ZMod.castHom (dvd_refl (sieveModOfFinset ∅))
              (ZMod (sieveModOfFinset ∅)) = RingHom.id _ := RingHom.ext_zmod _ _
          rcases x with ⟨a, b, c, d⟩; unfold mapZModTuple; simp [hid]
        right_inv := fun x => by
          rw [mapZModTuple_comp]
          have hid : ZMod.castHom (dvd_refl 4) (ZMod 4) = RingHom.id _ := RingHom.ext_zmod _ _
          rcases x with ⟨a, b, c, d⟩; unfold mapZModTuple; simp [hid] }
    have hbij0 :
        ((Finset.univ : Finset (ZMod (sieveModOfFinset ∅) × ZMod (sieveModOfFinset ∅) ×
          ZMod (sieveModOfFinset ∅) × ZMod (sieveModOfFinset ∅))).filter
          fun x => isAdmissibleOnFinset ∅ x = true).card =
        ((Finset.univ : Finset (ZMod 4 × ZMod 4 × ZMod 4 × ZMod 4)).filter
          fun y => isAdmissibleMod4 y = true).card := by
      refine Finset.card_bij (fun x _ => e0 x)
        (fun x hx => by
          have h := (Finset.mem_filter.mp hx).2
          unfold isAdmissibleOnFinset at h
          rw [Bool.and_eq_true] at h
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩)
        (fun x₁ _ x₂ _ hEq => e0.injective hEq)
        (fun y hy => by
          refine ⟨e0.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            e0.apply_symm_apply y⟩
          unfold isAdmissibleOnFinset
          rw [Bool.and_eq_true, decide_eq_true_eq]
          have heq : mapZModTuple hd1 (e0.symm y) = y := e0.apply_symm_apply y
          rw [heq]
          exact ⟨(Finset.mem_filter.mp hy).2,
            fun ⟨_, hmem⟩ => False.elim (Finset.notMem_empty _ hmem)⟩)
    rw [hbij0, card_admissibleMod4_eq]
  | @insert q S hqS ih =>
    have hS_sub : ∀ l ∈ S, l.Prime ∧ l ≠ 2 := fun l hl => hS l (Finset.mem_insert_of_mem hl)
    obtain ⟨hq_p, hq2⟩ := hS q (Finset.mem_insert_self q S)
    have : NeZero (sieveModOfFinset (insert q S)) := ⟨(sieveModOfFinset_pos hS).ne'⟩
    have : NeZero (sieveModOfFinset S) := ⟨(sieveModOfFinset_pos hS_sub).ne'⟩
    have : NeZero (q ^ 2) := ⟨pow_ne_zero 2 hq_p.ne_zero⟩
    have hM_eq : sieveModOfFinset (insert q S) = sieveModOfFinset S * q ^ 2 := by
      unfold sieveModOfFinset
      rw [Finset.prod_insert hqS]
      ring
    have hcop : Nat.Coprime (sieveModOfFinset S) (q ^ 2) :=
      coprime_sieveModOfFinset_sq hS_sub hq_p hq2 hqS
    -- Cast `ZMod (sieveModOfFinset (insert q S))` to `ZMod (sieveModOfFinset S * q ^ 2)` via `ZMod.castHom`
    have hdvd1 : sieveModOfFinset S * q ^ 2 ∣ sieveModOfFinset (insert q S) := by rw [hM_eq]
    have hdvd2 : sieveModOfFinset (insert q S) ∣ sieveModOfFinset S * q ^ 2 := by rw [hM_eq]
    have : NeZero (sieveModOfFinset S * q ^ 2) := ⟨by rw [← hM_eq]; exact NeZero.ne _⟩
    let castEq :
        (ZMod (sieveModOfFinset (insert q S)) × ZMod (sieveModOfFinset (insert q S)) ×
          ZMod (sieveModOfFinset (insert q S)) × ZMod (sieveModOfFinset (insert q S))) ≃
        (ZMod (sieveModOfFinset S * q ^ 2) × ZMod (sieveModOfFinset S * q ^ 2) ×
          ZMod (sieveModOfFinset S * q ^ 2) × ZMod (sieveModOfFinset S * q ^ 2)) :=
      { toFun := mapZModTuple hdvd1
        invFun := mapZModTuple hdvd2
        left_inv := fun x => by
          rw [mapZModTuple_comp]
          have hid : ZMod.castHom (dvd_refl (sieveModOfFinset (insert q S)))
              (ZMod (sieveModOfFinset (insert q S))) = RingHom.id _ := RingHom.ext_zmod _ _
          rcases x with ⟨a, b, c, d⟩; unfold mapZModTuple; simp [hid]
        right_inv := fun x => by
          rw [mapZModTuple_comp]
          have hid : ZMod.castHom (dvd_refl (sieveModOfFinset S * q ^ 2))
              (ZMod (sieveModOfFinset S * q ^ 2)) = RingHom.id _ := RingHom.ext_zmod _ _
          rcases x with ⟨a, b, c, d⟩; unfold mapZModTuple; simp [hid] }
    let fullEquiv := castEq.trans (crtFourTupleEquiv hcop)
    let A_ins := (Finset.univ.filter fun x => isAdmissibleOnFinset (insert q S) x = true)
    let A_S := (Finset.univ.filter fun y => isAdmissibleOnFinset S y = true)
    let A_q := ((Finset.univ : Finset (ZMod (q ^ 2) × ZMod (q ^ 2) × ZMod (q ^ 2) × ZMod (q ^ 2))).filter
      fun z => hessianDiscrRing z ≠ 0)
    have hiff_all : ∀ x,
        isAdmissibleOnFinset (insert q S) x = true ↔
          isAdmissibleOnFinset S (fullEquiv x).1 = true ∧
            hessianDiscrRing (fullEquiv x).2 ≠ 0 := by
      intro x
      have hfst : (fullEquiv x).1 =
          mapZModTuple (by rw [hM_eq]; exact dvd_mul_right _ _) x := by
        dsimp [fullEquiv, castEq]
        rw [crtFourTupleEquiv_fst, mapZModTuple_comp]
      have hsnd : (fullEquiv x).2 =
          mapZModTuple (sq_dvd_sieveModOfFinset (Finset.mem_insert_self q S)) x := by
        dsimp [fullEquiv, castEq]
        rw [crtFourTupleEquiv_snd, mapZModTuple_comp]
      rw [hfst, hsnd]
      unfold isAdmissibleOnFinset
      simp only [Bool.and_eq_true, decide_eq_true_eq, mapZModTuple_comp]
      constructor
      · rintro ⟨h4, hall⟩
        refine ⟨⟨h4, fun ⟨l, hl⟩ => hall ⟨l, Finset.mem_insert_of_mem hl⟩⟩,
          hall ⟨q, Finset.mem_insert_self q S⟩⟩
      · rintro ⟨⟨h4, hallS⟩, hq_nz⟩
        refine ⟨h4, fun ⟨l, hl⟩ => ?_⟩
        rcases Finset.mem_insert.mp hl with rfl | hlS
        · exact hq_nz
        · exact hallS ⟨l, hlS⟩
    have hbij : A_ins.card = (A_S ×ˢ A_q).card := by
      refine Finset.card_bij (fun x _ => fullEquiv x)
        (fun x hx => by
          have h := (hiff_all x).mp (Finset.mem_filter.mp hx).2
          exact Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩⟩)
        (fun x₁ _ x₂ _ hEq => fullEquiv.injective hEq)
        (fun yz hyz => by
          obtain ⟨hy, hz⟩ := Finset.mem_product.mp hyz
          refine ⟨fullEquiv.symm yz, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            fullEquiv.apply_symm_apply yz⟩
          rw [hiff_all, fullEquiv.apply_symm_apply]
          exact ⟨(Finset.mem_filter.mp hy).2, (Finset.mem_filter.mp hz).2⟩)
    change A_ins.card = 144 * ∏ l ∈ insert q S, l ^ 4 * (l ^ 2 - 1) ^ 2
    rw [hbij, Finset.card_product, Finset.prod_insert hqS]
    have h1 : A_S.card = 144 * ∏ l ∈ S, l ^ 4 * (l ^ 2 - 1) ^ 2 := ih hS_sub
    have h2 : A_q.card = q ^ 4 * (q ^ 2 - 1) ^ 2 := card_nonzero_hessianDiscr_zmod_sq hq_p hq2
    rw [h1, h2]
    ring

/-- Sieve modulus `M_Z = 4 * ∏_{3 ≤ l ≤ Z, l prime} l ^ 2` at prime cutoff `Z`. -/
abbrev cubicSieveModulus (Z : ℕ) : ℕ :=
  sieveModOfFinset (oddPrimesUpTo Z)

theorem oddPrimesUpTo_spec (Z : ℕ) : ∀ l ∈ oddPrimesUpTo Z, l.Prime ∧ l ≠ 2 := by
  intro l hl
  obtain ⟨hlI, hlp⟩ := Finset.mem_filter.mp hl
  have hl3 := (Finset.mem_Icc.mp hlI).1
  exact ⟨hlp, by omega⟩

theorem cubicSieveModulus_pos (Z : ℕ) : 0 < cubicSieveModulus Z :=
  sieveModOfFinset_pos (oddPrimesUpTo_spec Z)

instance neZero_cubicSieveModulus (Z : ℕ) : NeZero (cubicSieveModulus Z) :=
  ⟨(cubicSieveModulus_pos Z).ne'⟩

/-- Finite set of admissible residue classes in `(ZMod (cubicSieveModulus Z))⁴` at cutoff `Z`. -/
def admissibleSieveFinset (Z : ℕ) :
    Finset (ZMod (cubicSieveModulus Z) × ZMod (cubicSieveModulus Z) ×
            ZMod (cubicSieveModulus Z) × ZMod (cubicSieveModulus Z)) :=
  Finset.univ.filter fun x => isAdmissibleOnFinset (oddPrimesUpTo Z) x = true

theorem mem_admissibleSieveFinset_toZModTuple_iff (Z : ℕ) (t : ℤ × ℤ × ℤ × ℤ) :
    toZModTuple (cubicSieveModulus Z) t ∈ admissibleSieveFinset Z ↔
      (-hessianAbsDiscr t) % 16 ≠ 0 ∧ (-hessianAbsDiscr t) % 16 ≠ 4 ∧
        ∀ l ∈ oddPrimesUpTo Z, ¬ ((l : ℤ) ^ 2 ∣ hessianAbsDiscr t) := by
  unfold admissibleSieveFinset cubicSieveModulus
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  exact isAdmissibleOnFinset_toZModTuple_iff (oddPrimesUpTo Z) t

/-- Local sieve density `A(Z) / M_Z ^ 4 = (9 / 16) * ∏_{3 ≤ l ≤ Z, l prime} (1 - 1 / l^2) ^ 2`. -/
noncomputable def cubicSieveDensity (Z : ℕ) : ℝ :=
  ((admissibleSieveFinset Z).card : ℝ) / ((cubicSieveModulus Z : ℝ) ^ 4)

theorem cubicSieveDensity_eq (Z : ℕ) :
    cubicSieveDensity Z =
      (9 / 16 : ℝ) * ∏ l ∈ oddPrimesUpTo Z, (1 - 1 / (l : ℝ) ^ 2) ^ 2 := by
  unfold cubicSieveDensity admissibleSieveFinset
  have hcard :
      ((Finset.univ : Finset (ZMod (cubicSieveModulus Z) × ZMod (cubicSieveModulus Z) ×
        ZMod (cubicSieveModulus Z) × ZMod (cubicSieveModulus Z))).filter
        fun x => isAdmissibleOnFinset (oddPrimesUpTo Z) x = true).card =
      144 * ∏ l ∈ oddPrimesUpTo Z, l ^ 4 * (l ^ 2 - 1) ^ 2 :=
    card_isAdmissibleOnFinset_eq (oddPrimesUpTo_spec Z)
  rw [hcard]
  have hnum : (((144 * ∏ l ∈ oddPrimesUpTo Z, l ^ 4 * (l ^ 2 - 1) ^ 2 : ℕ) : ℝ)) =
      144 * ∏ l ∈ oddPrimesUpTo Z, ((l : ℝ) ^ 4 * ((l : ℝ) ^ 2 - 1) ^ 2) := by
    push_cast
    congr 1
    refine Finset.prod_congr rfl fun l hl => ?_
    have hl1 : 1 ≤ l ^ 2 := by
      have := (oddPrimesUpTo_spec Z l hl).1.pos
      nlinarith
    rw [Nat.cast_sub hl1]
    push_cast
    rfl
  have hden : ((cubicSieveModulus Z : ℝ) ^ 4) =
      256 * ∏ l ∈ oddPrimesUpTo Z, (l : ℝ) ^ 8 := by
    unfold cubicSieveModulus sieveModOfFinset
    push_cast
    rw [mul_pow, ← Finset.prod_pow]
    congr 1
    · norm_num
    · refine Finset.prod_congr rfl fun l _ => by ring
  rw [hnum, hden]
  have hsplit : (144 * ∏ l ∈ oddPrimesUpTo Z, ((l : ℝ) ^ 4 * ((l : ℝ) ^ 2 - 1) ^ 2)) /
      (256 * ∏ l ∈ oddPrimesUpTo Z, (l : ℝ) ^ 8) =
      (144 / 256 : ℝ) * ((∏ l ∈ oddPrimesUpTo Z, ((l : ℝ) ^ 4 * ((l : ℝ) ^ 2 - 1) ^ 2)) /
        (∏ l ∈ oddPrimesUpTo Z, (l : ℝ) ^ 8)) := by
    ring
  rw [hsplit, show (144 / 256 : ℝ) = 9 / 16 by norm_num, ← Finset.prod_div_distrib]
  congr 1
  refine Finset.prod_congr rfl fun l hl => ?_
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (oddPrimesUpTo_spec Z l hl).1.pos
  field_simp [hl_pos.ne']

private theorem prod_one_sub_inv_sq_eq_powerset (S : Finset ℕ) :
    (∏ l ∈ S, (1 - (1 : ℝ) / (l : ℝ) ^ 2)) =
      ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card / ((∏ l ∈ T, l : ℕ) : ℝ) ^ 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q S hqS ih =>
    rw [Finset.prod_insert hqS, ih, Finset.powerset_insert]
    have hdisj : Disjoint S.powerset (S.powerset.image (insert q)) := by
      rw [Finset.disjoint_left]
      intro T hT1 hT2
      obtain ⟨T₀, _, rfl⟩ := Finset.mem_image.mp hT2
      exact hqS ((Finset.mem_powerset.mp hT1) (Finset.mem_insert_self q T₀))
    rw [Finset.sum_union hdisj]
    have himg : (∑ T ∈ S.powerset.image (insert q),
        (-1 : ℝ) ^ T.card / ((∏ l ∈ T, l : ℕ) : ℝ) ^ 2) =
        (-(1 : ℝ) / (q : ℝ) ^ 2) *
          (∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card / ((∏ l ∈ T, l : ℕ) : ℝ) ^ 2) := by
      have hinj : Set.InjOn (insert q) (S.powerset : Set (Finset ℕ)) := by
        intro T₁ hT₁ T₂ hT₂ hEq
        have h1 : q ∉ T₁ := fun h => hqS ((Finset.mem_powerset.mp hT₁) h)
        have h2 : q ∉ T₂ := fun h => hqS ((Finset.mem_powerset.mp hT₂) h)
        have he := congrArg (fun A : Finset ℕ => A.erase q) hEq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using he
      rw [Finset.sum_image hinj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T hT => ?_
      have hqT : q ∉ T := fun h => hqS ((Finset.mem_powerset.mp hT) h)
      rw [Finset.card_insert_of_notMem hqT, Finset.prod_insert hqT]
      push_cast
      ring
    rw [himg]
    ring

private theorem primeFactors_prod_of_primes {T : Finset ℕ} (hT : ∀ l ∈ T, l.Prime) :
    (∏ l ∈ T, l).primeFactors = T := by
  have hpos : 0 < ∏ l ∈ T, l := Finset.prod_pos fun l hl => (hT l hl).pos
  ext p
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hdvd, _⟩
    obtain ⟨l, hlT, hpl⟩ := (hp.prime.dvd_finsetProd_iff id).mp hdvd
    have hpeq : p = l := (Nat.prime_dvd_prime_iff_eq hp (hT l hlT)).mp hpl
    rwa [hpeq]
  · intro hpT
    exact ⟨hT p hpT, Finset.dvd_prod_of_mem _ hpT, hpos.ne'⟩

private theorem moebius_prod_of_primes {T : Finset ℕ} (hT : ∀ l ∈ T, l.Prime) :
    (μ (∏ l ∈ T, l) : ℤ) = (-1 : ℤ) ^ T.card := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert q T hqT ih =>
    have hq : q.Prime := hT q (Finset.mem_insert_self q T)
    have hT_sub : ∀ l ∈ T, l.Prime := fun l hl => hT l (Finset.mem_insert_of_mem hl)
    have hndvd : ¬ (q ∣ ∏ l ∈ T, l) := by
      intro hdvd
      have hpos : 0 < ∏ l ∈ T, l := Finset.prod_pos fun l hl => (hT_sub l hl).pos
      have hmem : q ∈ (∏ l ∈ T, l).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hq, hdvd, hpos.ne'⟩
      rw [primeFactors_prod_of_primes hT_sub] at hmem
      exact hqT hmem
    have hcop : Nat.Coprime q (∏ l ∈ T, l) := hq.coprime_iff_not_dvd.mpr hndvd
    rw [Finset.prod_insert hqT,
      ArithmeticFunction.IsMultiplicative.map_mul_of_coprime
        ArithmeticFunction.isMultiplicative_moebius hcop,
      ArithmeticFunction.moebius_apply_prime hq, ih hT_sub,
      Finset.card_insert_of_notMem hqT]
    ring

private theorem prod_odd_of_odd {T : Finset ℕ} (hT : ∀ l ∈ T, l % 2 = 1) :
    (∏ l ∈ T, l) % 2 = 1 := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert q T hqT ih =>
    rw [Finset.prod_insert hqT, Nat.mul_mod,
      hT q (Finset.mem_insert_self q T),
      ih (fun l hl => hT l (Finset.mem_insert_of_mem hl))]

/-- Effective truncation bound for the finite odd-prime Euler product at `s = 2`:
for every `Z ≥ 1`, `|∏_{3 ≤ l ≤ Z, l prime} (1 - 1 / l^2) - 8 / π^2| ≤ 2 / Z`. -/
theorem abs_oddEulerProduct_sub_le {Z : ℕ} (hZ : 1 ≤ Z) :
    |(∏ l ∈ oddPrimesUpTo Z, (1 - 1 / (l : ℝ) ^ 2)) - 8 / Real.pi ^ 2| ≤
      2 / (Z : ℝ) := by
  let S := oddPrimesUpTo Z
  have hS := oddPrimesUpTo_spec Z
  -- Rewrite the product as a sum of `μ(a) / a^2` over `ImZ = S.powerset.image (∏ ·)`
  let ImZ : Finset ℕ := S.powerset.image (fun T => ∏ l ∈ T, l)
  have hinj_prod : Set.InjOn (fun T : Finset ℕ => ∏ l ∈ T, l) (S.powerset : Set (Finset ℕ)) := by
    intro T₁ hT₁ T₂ hT₂ hEq
    dsimp only at hEq
    have h1 : ∀ l ∈ T₁, l.Prime := fun l hl => (hS l ((Finset.mem_powerset.mp hT₁) hl)).1
    have h2 : ∀ l ∈ T₂, l.Prime := fun l hl => (hS l ((Finset.mem_powerset.mp hT₂) hl)).1
    rw [← primeFactors_prod_of_primes h1, hEq, primeFactors_prod_of_primes h2]
  have hprod_sum : (∏ l ∈ S, (1 - 1 / (l : ℝ) ^ 2)) =
      ∑ a ∈ ImZ, ((μ a : ℤ) : ℝ) / (a : ℝ) ^ 2 := by
    rw [prod_one_sub_inv_sq_eq_powerset S, Finset.sum_image hinj_prod]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hTp : ∀ l ∈ T, l.Prime := fun l hl => (hS l ((Finset.mem_powerset.mp hT) hl)).1
    have hmu := moebius_prod_of_primes hTp
    rw [hmu]
    push_cast
    rfl
  -- Compare `∑ a ∈ ImZ` with `oddMoebiusPartial Z`
  have hpart_Im := (Finset.sum_filter_add_sum_filter_not ImZ (fun a => a ≤ Z)
    (fun a => ((μ a : ℤ) : ℝ) / (a : ℝ) ^ 2)).symm
  have hlow_eq : (∑ a ∈ ImZ.filter (fun a => a ≤ Z), ((μ a : ℤ) : ℝ) / (a : ℝ) ^ 2) =
      oddMoebiusPartial Z := by
    unfold oddMoebiusPartial
    let OddZ := (Finset.Icc 1 Z).filter (fun a => a % 2 = 1)
    have hsub : ImZ.filter (fun a => a ≤ Z) ⊆ OddZ := by
      intro a ha
      obtain ⟨haIm, haZ⟩ := Finset.mem_filter.mp ha
      obtain ⟨T, hTS, rfl⟩ := Finset.mem_image.mp haIm
      have hpos : 1 ≤ ∏ l ∈ T, l :=
        Finset.prod_pos fun l hl => (hS l ((Finset.mem_powerset.mp hTS) hl)).1.pos
      have hodd : (∏ l ∈ T, l) % 2 = 1 := prod_odd_of_odd fun l hl => by
        obtain ⟨hlp, hl2⟩ := hS l ((Finset.mem_powerset.mp hTS) hl)
        exact hlp.eq_two_or_odd.resolve_left hl2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, haZ⟩, hodd⟩
    symm
    rw [← Finset.sum_sdiff hsub]
    have hzero : (∑ a ∈ OddZ \ (ImZ.filter (fun a => a ≤ Z)),
        ((μ a : ℤ) : ℝ) / (a : ℝ) ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      rw [Finset.mem_sdiff] at ha
      obtain ⟨haOdd, hnotIm⟩ := ha
      obtain ⟨haI, hao⟩ := Finset.mem_filter.mp haOdd
      obtain ⟨ha1, haZ⟩ := Finset.mem_Icc.mp haI
      have hnsf : ¬ Squarefree a := by
        intro hsf
        apply hnotIm
        refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨a.primeFactors, ?_, ?_⟩, haZ⟩
        · rw [Finset.mem_powerset]
          intro p hp
          obtain ⟨hpp, hpdvd, _⟩ := Nat.mem_primeFactors.mp hp
          have hp_le : p ≤ Z := (Nat.le_of_dvd ha1 hpdvd).trans haZ
          have hp_ne2 : p ≠ 2 := by
            rintro rfl
            rcases hpdvd with ⟨k, rfl⟩
            omega
          have hp3 : 3 ≤ p := by have := hpp.two_le; omega
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp3, hp_le⟩, hpp⟩
        · exact Nat.prod_primeFactors_of_squarefree hsf
      rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsf]
      simp
    rw [hzero, zero_add]
  have hdiff_tail :
      |(∏ l ∈ S, (1 - 1 / (l : ℝ) ^ 2)) - oddMoebiusPartial Z| ≤ 1 / (Z : ℝ) := by
    rw [hprod_sum, hpart_Im, hlow_eq, add_sub_cancel_left]
    let M_hi : ℕ := max Z (∏ l ∈ S, l)
    have hZM : Z ≤ M_hi := le_max_left _ _
    have hsub_hi : ImZ.filter (fun a => ¬ (a ≤ Z)) ⊆ Finset.Icc (Z + 1) M_hi := by
      intro a ha
      obtain ⟨haIm, hgt⟩ := Finset.mem_filter.mp ha
      obtain ⟨T, hTS, rfl⟩ := Finset.mem_image.mp haIm
      have hle_prod : (∏ l ∈ T, l) ≤ ∏ l ∈ S, l :=
        Finset.prod_le_prod_of_subset_of_one_le (Finset.mem_powerset.mp hTS)
          fun l hl _ => (hS l hl).1.pos
      exact Finset.mem_Icc.mpr ⟨by omega, hle_prod.trans (le_max_right _ _)⟩
    calc |∑ a ∈ ImZ.filter (fun a => ¬ (a ≤ Z)), ((μ a : ℤ) : ℝ) / (a : ℝ) ^ 2|
        ≤ ∑ a ∈ ImZ.filter (fun a => ¬ (a ≤ Z)), |((μ a : ℤ) : ℝ) / (a : ℝ) ^ 2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ ImZ.filter (fun a => ¬ (a ≤ Z)), (1 : ℝ) / (a : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [abs_div, abs_of_nonneg (sq_nonneg (a : ℝ))]
          have hmu : |((μ a : ℤ) : ℝ)| ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := a)
          exact div_le_div_of_nonneg_right hmu (sq_nonneg _)
      _ ≤ ∑ a ∈ Finset.Icc (Z + 1) M_hi, (1 : ℝ) / (a : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_hi fun _ _ _ => by positivity
      _ ≤ 1 / (Z : ℝ) := sum_inv_sq_Icc_sub_le hZ hZM
  have hmoeb := abs_oddMoebiusPartial_sub_le hZ
  calc |(∏ l ∈ S, (1 - 1 / (l : ℝ) ^ 2)) - 8 / Real.pi ^ 2|
      ≤ |(∏ l ∈ S, (1 - 1 / (l : ℝ) ^ 2)) - oddMoebiusPartial Z| +
          |oddMoebiusPartial Z - 8 / Real.pi ^ 2| := abs_sub_le _ _ _
    _ ≤ 1 / (Z : ℝ) + 1 / (Z : ℝ) := add_le_add hdiff_tail hmoeb
    _ = 2 / (Z : ℝ) := by ring

/-- As `Z → ∞`, the local sieve product density `cubicSieveDensity Z` converges to
`(9 / 16) * (8 / π ^ 2) ^ 2 = 36 / π ^ 4`. -/
theorem tendsto_cubicSieveDensity :
    Tendsto cubicSieveDensity atTop (𝓝 (36 / Real.pi ^ 4)) := by
  have heuler : Tendsto (fun Z : ℕ => ∏ l ∈ oddPrimesUpTo Z, (1 - 1 / (l : ℝ) ^ 2))
      atTop (𝓝 (8 / Real.pi ^ 2)) := by
    have herr : Tendsto (fun Z : ℕ => (2 : ℝ) / (Z : ℝ)) atTop (𝓝 0) := by
      have h0 := tendsto_one_div_atTop_nhds_zero_nat.const_mul (2 : ℝ)
      rw [mul_zero] at h0
      exact h0.congr fun Z => by ring
    have hsub : Tendsto
        (fun Z : ℕ => (∏ l ∈ oddPrimesUpTo Z, (1 - 1 / (l : ℝ) ^ 2)) - 8 / Real.pi ^ 2)
        atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ herr
      filter_upwards [Filter.eventually_ge_atTop 1] with Z hZ
      rw [Real.norm_eq_abs]
      exact abs_oddEulerProduct_sub_le hZ
    have hadd := hsub.add_const (8 / Real.pi ^ 2)
    rw [zero_add] at hadd
    exact hadd.congr fun Z => sub_add_cancel _ _
  have hsq : Tendsto (fun Z : ℕ => (9 / 16 : ℝ) * (∏ l ∈ oddPrimesUpTo Z, (1 - 1 / (l : ℝ) ^ 2)) ^ 2)
      atTop (𝓝 ((9 / 16 : ℝ) * (8 / Real.pi ^ 2) ^ 2)) :=
    (heuler.pow 2).const_mul (9 / 16 : ℝ)
  have htarget : (9 / 16 : ℝ) * (8 / Real.pi ^ 2) ^ 2 = 36 / Real.pi ^ 4 := by ring
  rw [htarget] at hsq
  refine hsq.congr fun Z => ?_
  rw [cubicSieveDensity_eq, Finset.prod_pow]

end TruthMines.Core.NumberTheory.ClassGroups
