import TruthMines.Core.Verification.SignedKernelSoundness
import TruthMines.Core.Verification.TrigHornerSoundness
import TruthMines.UlrichBundleRankBounds.WhitneyChernIdentity
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.NormNum

/-!
# Positive-Characteristic Integral Chow Divisibility and Kronecker Polynomial Chern Engine

This module builds two layers atop `WhitneyChernIdentity.lean`:

1. **Integral Chow Divisibility on Numerical Chern Data (`IntegralUlrichHypersurfaceChernData`)**:
   On a smooth projective hypersurface `X ⊂ ℙ^{m+1}_k` of dimension `m ≥ 1` and degree `D ≥ 2`
   over a field `k` of arbitrary characteristic `char(k) ≥ 0` (including `char(k) ∣ D`), Fulton's
   integral Chow Chern classes `c_j(E) ∈ A^j(X)` motivate the scalar integrality axiom
   `deg_mul_gamma_int : ∀ j ≤ m, ∃ z : ℤ, (D : ℚ) * γ_j = z` (representing `deg_X(c_j(E) · h^{m-j}) ∈ ℤ`).
   The geometric construction of `IntegralUlrichHypersurfaceChernData` from an actual Ulrich
   bundle lies outside the formal proof; taking `deg_mul_gamma_int` and `whitney_four_term` as
   numerical input, `gamma_eq_ulrichChern` (`γ_j = C_j(r, D)` for `j < m`) forces
   `D · C_j(r, D) ∈ ℤ` for all `j < m`, yielding the numerical divisibility theorems:
   * `rank_divisible_by_2_of_even_not_8_dvd`: `m ≥ 3, 2 ∣ D, ¬(8 ∣ D) ⟹ 2 ∣ r`.
   * `rank_divisible_by_4_of_even_not_8_dvd`: `m ≥ 5, 2 ∣ D, ¬(8 ∣ D) ⟹ 4 ∣ r`.
   * `rank_divisible_by_3_of_3_dvd_not_9_dvd`: `m ≥ 5, 3 ∣ D, ¬(9 ∣ D) ⟹ 3 ∣ r`.
   * `rank_divisible_by_12_of_6_dvd`: `m ≥ 5, 6 ∣ D, ¬(8 ∣ D), ¬(9 ∣ D) ⟹ 12 ∣ r`.

2. **Verified Signed Kronecker Polynomial and Scalar Certificate Engines**:
   * Represents shifted degree-`D = b + t` polynomials in `ℤ[t]` as pairs `KPoly := ℕ × ℕ`
     packed at Kronecker radix `kBase = 2^768` with explicit limb bounds `kPBound = 2^256` and
     `kCBound = 2^464` guaranteeing zero cross-limb carry, and proves end-to-end soundness
     (`checkKCertFast_sound`, `checkBatch_sound`) connecting pure-kernel `decide` certificates to
     `ulrichChern (r : ℚ) (D : ℚ) j` for **every** `D ≥ b`.
   * Represents fixed-degree scalar recurrences over `TruthMines.KernelFixedPoint.SInt` and proves end-to-end
     soundness (`checkScalarCert_sound`, `checkScalarBatch_sound`) combining Chern positivity
     (`C_j(r, D) ≥ 0`), rank vanishing (`C_j(r, D) = 0` for `r < j`), and integral Chow degree
     integrality (`D · C_j(r, D) ∈ ℤ`).
-/

set_option autoImplicit false

namespace TruthMines.UlrichBundleRankBounds

/-! ## Integral Chow Chern Data on Projective Hypersurfaces in Arbitrary Characteristic -/

/-- Numerical Chern-data axioms `UlrichHypersurfaceChernData m D r` augmented with the scalar
integrality hypothesis `D · γ_j ∈ ℤ` for `0 ≤ j ≤ m` (modeling Fulton's integral Chow `0`-cycle
degrees `deg_X(c_j(E) · h^{m-j}) ∈ ℤ`). Constructing an instance from an arbitrary Ulrich bundle
lies outside the formal proof. -/
structure IntegralUlrichHypersurfaceChernData (m D r : ℕ)
    extends UlrichHypersurfaceChernData m D r where
  /-- Integrality of `deg(c_j(E) · h^{m-j}) = D · γ_j` for all `0 ≤ j ≤ m`. -/
  deg_mul_gamma_int : ∀ j ≤ m, ∃ z : ℤ, (D : ℚ) * gamma j = (z : ℚ)

/-- For every `j < m` and `D ≥ 1`, `D · C_j(r, D)` is an integer in arbitrary characteristic. -/
theorem IntegralUlrichHypersurfaceChernData.deg_mul_ulrichChern_int
    {m D r : ℕ} (d : IntegralUlrichHypersurfaceChernData m D r) (hD : 1 ≤ D)
    {j : ℕ} (hjm : j < m) :
    ∃ z : ℤ, (D : ℚ) * ulrichChern (r : ℚ) (D : ℚ) j = (z : ℚ) := by
  rw [← d.toUlrichHypersurfaceChernData.gamma_eq_ulrichChern hD j hjm]
  exact d.deg_mul_gamma_int j (Nat.le_of_lt hjm)

/-! ## Explicit Closed Forms for `p̃₄` and `C₂, C₃, C₄` and Symbolic All-`D` Divisibility -/

theorem ulrichPowerSum_4 (D : ℚ) :
    ulrichPowerSum D 4 = -(D - 1) * (D - 2) * (D ^ 2 + 3 * D - 3) / 30 := by
  have h := ulrichPowerSum_mul_succ D (j := 4) (by omega)
  have hr4 : Finset.range 4 = {0, 1, 2, 3} := by decide
  rw [hr4] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat,
    OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton] at h
  have hc52 : Nat.choose 5 2 = 10 := rfl
  have hc53 : Nat.choose 5 3 = 10 := rfl
  rw [hc52, hc53] at h
  norm_num at h
  rw [ulrichPowerSum_one, ulrichPowerSum_2, ulrichPowerSum_3] at h
  linear_combination h / 5

theorem ulrichChern_2 (r D : ℚ) :
    ulrichChern r D 2 =
      r * (D - 1) * (3 * D * r - 2 * D - 3 * r + 4) / 24 := by
  have h := ulrichChern_mul_index r D (j := 2) (by omega)
  have hi2 : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hi2] at h
  simp only [Finset.sum_insert, Finset.mem_singleton, OfNat.one_ne_ofNat, not_false_eq_true,
    Finset.sum_singleton] at h
  norm_num at h
  rw [ulrichPowerSum_one, ulrichPowerSum_2, ulrichChern_one] at h
  linear_combination h / 2

theorem ulrichChern_3 (r D : ℚ) :
    ulrichChern r D 3 =
      r * (D - 1) ^ 2 * (r - 2) * (D * r - r + 2) / 48 := by
  have h := ulrichChern_mul_index r D (j := 3) (by omega)
  have hi3 : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [hi3] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton] at h
  norm_num at h
  rw [ulrichPowerSum_one, ulrichPowerSum_2, ulrichPowerSum_3,
    ulrichChern_2, ulrichChern_one] at h
  linear_combination h / 3

theorem ulrichChern_4 (r D : ℚ) :
    ulrichChern r D 4 =
      r * (D - 1) *
        (15 * D ^ 3 * r ^ 3 - 60 * D ^ 3 * r ^ 2 + 20 * D ^ 3 * r + 48 * D ^ 3 -
          45 * D ^ 2 * r ^ 3 + 240 * D ^ 2 * r ^ 2 - 340 * D ^ 2 * r + 48 * D ^ 2 +
          45 * D * r ^ 3 - 300 * D * r ^ 2 + 640 * D * r - 432 * D -
          15 * r ^ 3 + 120 * r ^ 2 - 320 * r + 288) / 5760 := by
  have h := ulrichChern_mul_index r D (j := 4) (by omega)
  have hi4 : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  rw [hi4] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton] at h
  norm_num at h
  rw [ulrichPowerSum_one, ulrichPowerSum_2, ulrichPowerSum_3, ulrichPowerSum_4,
    ulrichChern_3, ulrichChern_2, ulrichChern_one] at h
  linear_combination h / 4

/-- Numerator `24 · D · C₂(r, D)` over `ℤ`. -/
def chern2NumZ (r D : ℤ) : ℤ :=
  D * r * (D - 1) * (3 * D * r - 2 * D - 3 * r + 4)

/-- Numerator `5760 · D · C₄(r, D)` over `ℤ`. -/
def chern4NumZ (r D : ℤ) : ℤ :=
  D * r * (D - 1) *
    (15 * D ^ 3 * r ^ 3 - 60 * D ^ 3 * r ^ 2 + 20 * D ^ 3 * r + 48 * D ^ 3 -
      45 * D ^ 2 * r ^ 3 + 240 * D ^ 2 * r ^ 2 - 340 * D ^ 2 * r + 48 * D ^ 2 +
      45 * D * r ^ 3 - 300 * D * r ^ 2 + 640 * D * r - 432 * D -
      15 * r ^ 3 + 120 * r ^ 2 - 320 * r + 288)

/-- Reduced numerator `(1/32) · 5760 · (2d) · C₄(2u, 2d)` when `D = 2d` and `r = 2u`. -/
def chern4EvenHalfZ (u d : ℤ) : ℤ :=
  d * u * (2 * d - 1) *
    (120 * d ^ 3 * u ^ 3 - 240 * d ^ 3 * u ^ 2 + 40 * d ^ 3 * u + 48 * d ^ 3 -
      180 * d ^ 2 * u ^ 3 + 480 * d ^ 2 * u ^ 2 - 340 * d ^ 2 * u + 24 * d ^ 2 +
      90 * d * u ^ 3 - 300 * d * u ^ 2 + 320 * d * u - 108 * d -
      15 * u ^ 3 + 60 * u ^ 2 - 80 * u + 36)

theorem chern4NumZ_double (u d : ℤ) :
    chern4NumZ (2 * u) (2 * d) = 32 * chern4EvenHalfZ u d := by
  unfold chern4NumZ chern4EvenHalfZ
  ring

theorem chern2NumZ_modEq {r₁ r₂ D₁ D₂ m : ℤ}
    (hr : r₁ ≡ r₂ [ZMOD m]) (hD : D₁ ≡ D₂ [ZMOD m]) :
    chern2NumZ r₁ D₁ ≡ chern2NumZ r₂ D₂ [ZMOD m] := by
  unfold chern2NumZ
  exact ((hD.mul hr).mul (hD.sub rfl)).mul
    ((((Int.ModEq.refl 3).mul hD |>.mul hr).sub ((Int.ModEq.refl 2).mul hD)).sub
      ((Int.ModEq.refl 3).mul hr) |>.add rfl)

theorem chern4NumZ_modEq {r₁ r₂ D₁ D₂ m : ℤ}
    (hr : r₁ ≡ r₂ [ZMOD m]) (hD : D₁ ≡ D₂ [ZMOD m]) :
    chern4NumZ r₁ D₁ ≡ chern4NumZ r₂ D₂ [ZMOD m] := by
  unfold chern4NumZ
  have hD2 := hD.pow 2
  have hD3 := hD.pow 3
  have hr2 := hr.pow 2
  have hr3 := hr.pow 3
  have t1 := (Int.ModEq.refl 15).mul hD3 |>.mul hr3
  have t2 := (Int.ModEq.refl 60).mul hD3 |>.mul hr2
  have t3 := (Int.ModEq.refl 20).mul hD3 |>.mul hr
  have t4 := (Int.ModEq.refl 48).mul hD3
  have t5 := (Int.ModEq.refl 45).mul hD2 |>.mul hr3
  have t6 := (Int.ModEq.refl 240).mul hD2 |>.mul hr2
  have t7 := (Int.ModEq.refl 340).mul hD2 |>.mul hr
  have t8 := (Int.ModEq.refl 48).mul hD2
  have t9 := (Int.ModEq.refl 45).mul hD |>.mul hr3
  have t10 := (Int.ModEq.refl 300).mul hD |>.mul hr2
  have t11 := (Int.ModEq.refl 640).mul hD |>.mul hr
  have t12 := (Int.ModEq.refl 432).mul hD
  have t13 := (Int.ModEq.refl 15).mul hr3
  have t14 := (Int.ModEq.refl 120).mul hr2
  have t15 := (Int.ModEq.refl 320).mul hr
  have poly := (((((((((((((((t1.sub t2).add t3).add t4).sub t5).add t6).sub t7).add t8).add t9).sub
    t10).add t11).sub t12).sub t13).add t14).sub t15).add (Int.ModEq.refl 288))
  exact ((hD.mul hr).mul (hD.sub rfl)).mul poly

theorem chern4EvenHalfZ_modEq {u₁ u₂ d₁ d₂ m : ℤ}
    (hu : u₁ ≡ u₂ [ZMOD m]) (hd : d₁ ≡ d₂ [ZMOD m]) :
    chern4EvenHalfZ u₁ d₁ ≡ chern4EvenHalfZ u₂ d₂ [ZMOD m] := by
  unfold chern4EvenHalfZ
  have hd2 := hd.pow 2
  have hd3 := hd.pow 3
  have hu2 := hu.pow 2
  have hu3 := hu.pow 3
  have t1 := (Int.ModEq.refl 120).mul hd3 |>.mul hu3
  have t2 := (Int.ModEq.refl 240).mul hd3 |>.mul hu2
  have t3 := (Int.ModEq.refl 40).mul hd3 |>.mul hu
  have t4 := (Int.ModEq.refl 48).mul hd3
  have t5 := (Int.ModEq.refl 180).mul hd2 |>.mul hu3
  have t6 := (Int.ModEq.refl 480).mul hd2 |>.mul hu2
  have t7 := (Int.ModEq.refl 340).mul hd2 |>.mul hu
  have t8 := (Int.ModEq.refl 24).mul hd2
  have t9 := (Int.ModEq.refl 90).mul hd |>.mul hu3
  have t10 := (Int.ModEq.refl 300).mul hd |>.mul hu2
  have t11 := (Int.ModEq.refl 320).mul hd |>.mul hu
  have t12 := (Int.ModEq.refl 108).mul hd
  have t13 := (Int.ModEq.refl 15).mul hu3
  have t14 := (Int.ModEq.refl 60).mul hu2
  have t15 := (Int.ModEq.refl 80).mul hu
  have poly := (((((((((((((((t1.sub t2).add t3).add t4).sub t5).add t6).sub t7).add t8).add t9).sub
    t10).add t11).sub t12).sub t13).add t14).sub t15).add (Int.ModEq.refl 36))
  exact ((hd.mul hu).mul (((Int.ModEq.refl 2).mul hd).sub rfl)).mul poly

private theorem mod8_2_dvd_fin :
    ∀ d r : Fin 8, d.1 % 2 = 0 → d.1 ≠ 0 →
      chern2NumZ (r.1 : ℤ) (d.1 : ℤ) % 8 = 0 → r.1 % 2 = 0 := by
  decide

private theorem mod4_even_half_fin :
    ∀ d u : Fin 4, d.1 ≠ 0 →
      chern4EvenHalfZ (u.1 : ℤ) (d.1 : ℤ) % 4 = 0 → u.1 % 2 = 0 := by
  decide

private theorem mod9_3_dvd_fin :
    ∀ d r : Fin 9, d.1 % 3 = 0 → d.1 ≠ 0 →
      chern4NumZ (r.1 : ℤ) (d.1 : ℤ) % 9 = 0 → r.1 % 3 = 0 := by
  decide

/-- **Positive-Characteristic Even-Degree Parity Obstruction (`m ≥ 3`)**:
on any projective hypersurface of dimension `m ≥ 3` and even degree `D` with `¬(8 ∣ D)` over a
field of arbitrary characteristic `char(k) ≥ 0`, every Ulrich bundle rank `r` is even (`2 ∣ r`). -/
theorem IntegralUlrichHypersurfaceChernData.rank_divisible_by_2_of_even_not_8_dvd
    {m D r : ℕ} (d : IntegralUlrichHypersurfaceChernData m D r)
    (hm : 3 ≤ m) (hD2 : 2 ∣ D) (hD8 : ¬ 8 ∣ D) : 2 ∣ r := by
  have hDpos : 1 ≤ D := by
    rcases hD2 with ⟨k, rfl⟩
    rcases k with _ | k
    · exfalso; exact hD8 ⟨0, by ring⟩
    · omega
  rcases d.deg_mul_ulrichChern_int hDpos (j := 2) (by omega) with ⟨z, hz⟩
  rw [ulrichChern_2] at hz
  have hzZ : chern2NumZ (r : ℤ) (D : ℤ) = 24 * z := by
    have hq : ((chern2NumZ (r : ℤ) (D : ℤ) : ℤ) : ℚ) = ((24 * z : ℤ) : ℚ) := by
      unfold chern2NumZ; push_cast; linarith
    exact_mod_cast hq
  have hmeq : chern2NumZ (r : ℤ) (D : ℤ) ≡
      chern2NumZ ((r % 8 : ℕ) : ℤ) ((D % 8 : ℕ) : ℤ) [ZMOD 8] := by
    refine chern2NumZ_modEq ?_ ?_
    · change (r : ℤ) % 8 = ((r % 8 : ℕ) : ℤ) % 8; omega
    · change (D : ℤ) % 8 = ((D % 8 : ℕ) : ℤ) % 8; omega
  have hmod8 : chern2NumZ ((r % 8 : ℕ) : ℤ) ((D % 8 : ℕ) : ℤ) % 8 = 0 := by
    rw [← hmeq, hzZ]; omega
  have hd_even : (D % 8) % 2 = 0 := by omega
  have hd_nz : D % 8 ≠ 0 := by omega
  have hfin := mod8_2_dvd_fin ⟨D % 8, Nat.mod_lt D (by omega)⟩
    ⟨r % 8, Nat.mod_lt r (by omega)⟩ hd_even hd_nz hmod8
  dsimp at hfin
  omega

/-- **Positive-Characteristic Even-Degree Divisibility by `4` (`m ≥ 5`)**:
on any projective hypersurface of dimension `m ≥ 5` and even degree `D` with `¬(8 ∣ D)` over a
field of arbitrary characteristic `char(k) ≥ 0`, every Ulrich bundle rank satisfies `4 ∣ r`. -/
theorem IntegralUlrichHypersurfaceChernData.rank_divisible_by_4_of_even_not_8_dvd
    {m D r : ℕ} (d : IntegralUlrichHypersurfaceChernData m D r)
    (hm : 5 ≤ m) (hD2 : 2 ∣ D) (hD8 : ¬ 8 ∣ D) : 4 ∣ r := by
  have hr2 : 2 ∣ r := d.rank_divisible_by_2_of_even_not_8_dvd (by omega) hD2 hD8
  rcases hD2 with ⟨dHalf, rfl⟩
  rcases hr2 with ⟨u, rfl⟩
  have hDpos : 1 ≤ 2 * dHalf := by
    rcases dHalf with _ | k
    · exfalso; exact hD8 ⟨0, by ring⟩
    · omega
  rcases d.deg_mul_ulrichChern_int hDpos (j := 4) (by omega) with ⟨z, hz⟩
  rw [ulrichChern_4] at hz
  have hzZ : chern4NumZ (2 * (u : ℤ)) (2 * (dHalf : ℤ)) = 5760 * z := by
    have hq : ((chern4NumZ (2 * (u : ℤ)) (2 * (dHalf : ℤ)) : ℤ) : ℚ) =
        ((5760 * z : ℤ) : ℚ) := by
      push_cast at hz; unfold chern4NumZ; push_cast; linear_combination 5760 * hz
    exact_mod_cast hq
  rw [chern4NumZ_double] at hzZ
  have hhalf : chern4EvenHalfZ (u : ℤ) (dHalf : ℤ) = 180 * z := by omega
  have hmeq : chern4EvenHalfZ (u : ℤ) (dHalf : ℤ) ≡
      chern4EvenHalfZ ((u % 4 : ℕ) : ℤ) ((dHalf % 4 : ℕ) : ℤ) [ZMOD 4] := by
    refine chern4EvenHalfZ_modEq ?_ ?_
    · change (u : ℤ) % 4 = ((u % 4 : ℕ) : ℤ) % 4; omega
    · change (dHalf : ℤ) % 4 = ((dHalf % 4 : ℕ) : ℤ) % 4; omega
  have hmod4 : chern4EvenHalfZ ((u % 4 : ℕ) : ℤ) ((dHalf % 4 : ℕ) : ℤ) % 4 = 0 := by
    rw [← hmeq, hhalf]; omega
  have hd_nz : dHalf % 4 ≠ 0 := by omega
  have hfin := mod4_even_half_fin ⟨dHalf % 4, Nat.mod_lt dHalf (by omega)⟩
    ⟨u % 4, Nat.mod_lt u (by omega)⟩ hd_nz hmod4
  dsimp at hfin
  omega

/-- **Positive-Characteristic `3 ∣ D` Divisibility by `3` (`m ≥ 5`)**:
on any projective hypersurface of dimension `m ≥ 5` and degree `D` with `3 ∣ D` and `¬(9 ∣ D)`
over a field of arbitrary characteristic `char(k) ≥ 0` (including `char(k) = 3`), every Ulrich
bundle rank satisfies `3 ∣ r`. -/
theorem IntegralUlrichHypersurfaceChernData.rank_divisible_by_3_of_3_dvd_not_9_dvd
    {m D r : ℕ} (d : IntegralUlrichHypersurfaceChernData m D r)
    (hm : 5 ≤ m) (hD3 : 3 ∣ D) (hD9 : ¬ 9 ∣ D) : 3 ∣ r := by
  have hDpos : 1 ≤ D := by
    rcases hD3 with ⟨k, rfl⟩
    rcases k with _ | k
    · exfalso; exact hD9 ⟨0, by ring⟩
    · omega
  rcases d.deg_mul_ulrichChern_int hDpos (j := 4) (by omega) with ⟨z, hz⟩
  rw [ulrichChern_4] at hz
  have hzZ : chern4NumZ (r : ℤ) (D : ℤ) = 5760 * z := by
    have hq : ((chern4NumZ (r : ℤ) (D : ℤ) : ℤ) : ℚ) = ((5760 * z : ℤ) : ℚ) := by
      unfold chern4NumZ; push_cast; linear_combination 5760 * hz
    exact_mod_cast hq
  have hmeq : chern4NumZ (r : ℤ) (D : ℤ) ≡
      chern4NumZ ((r % 9 : ℕ) : ℤ) ((D % 9 : ℕ) : ℤ) [ZMOD 9] := by
    refine chern4NumZ_modEq ?_ ?_
    · change (r : ℤ) % 9 = ((r % 9 : ℕ) : ℤ) % 9; omega
    · change (D : ℤ) % 9 = ((D % 9 : ℕ) : ℤ) % 9; omega
  have hmod9 : chern4NumZ ((r % 9 : ℕ) : ℤ) ((D % 9 : ℕ) : ℤ) % 9 = 0 := by
    rw [← hmeq, hzZ]; omega
  have hd3 : (D % 9) % 3 = 0 := by omega
  have hdnz : D % 9 ≠ 0 := by omega
  have hfin := mod9_3_dvd_fin ⟨D % 9, Nat.mod_lt D (by omega)⟩
    ⟨r % 9, Nat.mod_lt r (by omega)⟩ hd3 hdnz hmod9
  dsimp at hfin
  omega

/-- **Positive-Characteristic `6 ∣ D` Divisibility by `12` (`m ≥ 5`)**:
on any projective hypersurface of dimension `m ≥ 5` and degree `D` with `6 ∣ D`, `¬(8 ∣ D)`, and
`¬(9 ∣ D)` (in particular `D = 6` or `D = 12`) in arbitrary characteristic `char(k) ≥ 0`,
every Ulrich bundle rank satisfies `12 ∣ r`. -/
theorem IntegralUlrichHypersurfaceChernData.rank_divisible_by_12_of_6_dvd
    {m D r : ℕ} (d : IntegralUlrichHypersurfaceChernData m D r)
    (hm : 5 ≤ m) (hD6 : 6 ∣ D) (hD8 : ¬ 8 ∣ D) (hD9 : ¬ 9 ∣ D) : 12 ∣ r := by
  have h4 : 4 ∣ r := d.rank_divisible_by_4_of_even_not_8_dvd hm (dvd_trans (by decide : 2 ∣ 6) hD6) hD8
  have h3 : 3 ∣ r := d.rank_divisible_by_3_of_3_dvd_not_9_dvd hm (dvd_trans (by decide : 3 ∣ 6) hD6) hD9
  exact (by decide : Nat.Coprime 4 3).mul_dvd_of_dvd_of_dvd h4 h3

/-! ## Signed Kronecker Polynomial Engine (`KPoly := ℕ × ℕ` at Radix `2^768`) -/

abbrev KPoly := ℕ × ℕ

def kBase : ℕ :=
  0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def kPBound : ℕ :=
  0x10000000000000000000000000000000000000000000000000000000000000000

def kCBound : ℕ :=
  0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def kChooseBound : ℕ :=
  0x1000000000000

theorem kBase_pos : 0 < kBase := by decide
theorem kPBound_pos : 0 < kPBound := by decide
theorem kCBound_pos : 0 < kCBound := by decide
theorem kPBound_le_kBase : kPBound ≤ kBase := by decide
theorem kCBound_le_kBase : kCBound ≤ kBase := by decide
theorem kPBound_lt_kBase : kPBound < kBase := by decide
theorem kCBound_lt_kBase : kCBound < kBase := by decide

def kConvStepBudget : ℕ :=
  256 * (48 * (kPBound * kCBound) + 48 * (kPBound * kCBound))

theorem conv_budget_lt_kBase : 48 * kConvStepBudget < kBase := by decide

def kPVerifyStepBudget : ℕ :=
  kChooseBound * (96 * (kPBound * kPBound) + 96 * (kPBound * kPBound))

theorem pverify_budget_lt_kBase :
    kPBound + 48 * kPVerifyStepBudget < kBase := by decide

def kAdd (a b : KPoly) : KPoly :=
  (a.1 + b.1, a.2 + b.2)

def kMul (a b : KPoly) : KPoly :=
  (a.1 * b.1 + a.2 * b.2, a.1 * b.2 + a.2 * b.1)

def kScale (m : ℕ) (flip : Bool) (a : KPoly) : KPoly :=
  match flip with
  | false => (m * a.1, m * a.2)
  | true => (m * a.2, m * a.1)

/-- Normalize and exact-divide a `KPoly` of length `≤ cnt` by `denom`, verifying every quotient
limb is strictly less than `bound`. -/
def kNormExactDivWith (bound denom : ℕ) : ℕ → KPoly → Option KPoly
  | 0, (p, n) =>
      if (p == 0) && (n == 0) then some (0, 0) else none
  | cnt + 1, (p, n) =>
      let pl := p % kBase
      let nl := n % kBase
      let pr := p / kBase
      let nr := n / kBase
      match kNormExactDivWith bound denom cnt (pr, nr) with
      | none => none
      | some (qp, qn) =>
          if nl ≤ pl then
            let diff := pl - nl
            if diff % denom == 0 then
              let q := diff / denom
              if q < bound then
                some (q + kBase * qp, kBase * qn)
              else none
            else none
          else
            let diff := nl - pl
            if diff % denom == 0 then
              let q := diff / denom
              if q < bound then
                some (kBase * qp, q + kBase * qn)
              else none
            else none

/-- Check whether `a : KPoly` is already in canonical normalized form with limbs `< bound`. -/
def kIsNormalized (bound : ℕ) : ℕ → KPoly → Bool
  | 0, (p, n) => (p == 0) && (n == 0)
  | cnt + 1, (p, n) =>
      let pl := p % kBase
      let nl := n % kBase
      (((nl == 0) && decide (pl < bound)) || ((pl == 0) && decide (nl < bound))) &&
      kIsNormalized bound cnt (p / kBase, n / kBase)

def kStrictSign (wantNeg : Bool) (a : KPoly) : Bool :=
  match wantNeg with
  | true => (a.1 == 0) && (a.2 % kBase != 0)
  | false => (a.2 == 0) && (a.1 % kBase != 0)

/-! ### Reference Nonnegative Polynomial Lists for Kronecker Soundness -/

def npolyEval : List ℕ → ℕ → ℕ
  | [], _ => 0
  | c :: cs, x => c + x * npolyEval cs x

def npolyEvalZ : List ℕ → ℤ → ℤ
  | [], _ => 0
  | c :: cs, t => (c : ℤ) + t * npolyEvalZ cs t

def npolyAdd : List ℕ → List ℕ → List ℕ
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: npolyAdd as bs

def npolyScale (m : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: as => (m * a) :: npolyScale m as

def npolyMul : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | a :: as, q => npolyAdd (npolyScale a q) (0 :: npolyMul as q)

theorem npolyEval_add (p q : List ℕ) (x : ℕ) :
    npolyEval (npolyAdd p q) x = npolyEval p x + npolyEval q x := by
  induction p generalizing q with
  | nil => simp [npolyAdd, npolyEval]
  | cons a as ih =>
    cases q with
    | nil => simp [npolyAdd, npolyEval]
    | cons b bs => simp only [npolyAdd, npolyEval, ih]; ring

theorem npolyEvalZ_add (p q : List ℕ) (t : ℤ) :
    npolyEvalZ (npolyAdd p q) t = npolyEvalZ p t + npolyEvalZ q t := by
  induction p generalizing q with
  | nil => simp [npolyAdd, npolyEvalZ]
  | cons a as ih =>
    cases q with
    | nil => simp [npolyAdd, npolyEvalZ]
    | cons b bs => simp only [npolyAdd, npolyEvalZ, ih]; push_cast; ring

theorem npolyEval_scale (m : ℕ) (p : List ℕ) (x : ℕ) :
    npolyEval (npolyScale m p) x = m * npolyEval p x := by
  induction p with
  | nil => simp [npolyScale, npolyEval]
  | cons a as ih => simp only [npolyScale, npolyEval, ih]; ring

theorem npolyEvalZ_scale (m : ℕ) (p : List ℕ) (t : ℤ) :
    npolyEvalZ (npolyScale m p) t = (m : ℤ) * npolyEvalZ p t := by
  induction p with
  | nil => simp [npolyScale, npolyEvalZ]
  | cons a as ih => simp only [npolyScale, npolyEvalZ, ih]; push_cast; ring

theorem npolyEval_mul (p q : List ℕ) (x : ℕ) :
    npolyEval (npolyMul p q) x = npolyEval p x * npolyEval q x := by
  induction p with
  | nil => simp [npolyMul, npolyEval]
  | cons a as ih => simp only [npolyMul, npolyEval_add, npolyEval_scale, npolyEval, ih]; ring

theorem npolyEvalZ_mul (p q : List ℕ) (t : ℤ) :
    npolyEvalZ (npolyMul p q) t = npolyEvalZ p t * npolyEvalZ q t := by
  induction p with
  | nil => simp [npolyMul, npolyEvalZ]
  | cons a as ih =>
    simp only [npolyMul, npolyEvalZ_add, npolyEvalZ_scale, npolyEvalZ, ih]; push_cast; ring

theorem npolyAdd_length (p q : List ℕ) :
    (npolyAdd p q).length = max p.length q.length := by
  induction p generalizing q with
  | nil => simp [npolyAdd]
  | cons a as ih =>
    cases q with
    | nil => simp [npolyAdd]
    | cons b bs => simp [npolyAdd, ih, Nat.succ_max_succ]

theorem npolyScale_length (m : ℕ) (p : List ℕ) :
    (npolyScale m p).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [npolyScale, ih]

theorem npolyMul_length_le (p q : List ℕ) :
    (npolyMul p q).length ≤ p.length + q.length := by
  induction p with
  | nil => simp [npolyMul]
  | cons a as ih =>
    simp only [npolyMul, npolyAdd_length, npolyScale_length, List.length_cons]
    omega

theorem npolyAdd_bound {p q : List ℕ} {B₁ B₂ : ℕ}
    (hp : ∀ c ∈ p, c ≤ B₁) (hq : ∀ c ∈ q, c ≤ B₂) :
    ∀ c ∈ npolyAdd p q, c ≤ B₁ + B₂ := by
  induction p generalizing q with
  | nil => intro c hc; have := hq c hc; omega
  | cons a as ih =>
    cases q with
    | nil => intro c hc; have := hp c hc; omega
    | cons b bs =>
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hrest
      · have ha := hp a (by simp); have hb := hq b (by simp); omega
      · exact ih (fun x hx => hp x (by simp [hx])) (fun x hx => hq x (by simp [hx])) c hrest

theorem npolyScale_bound (m : ℕ) {p : List ℕ} {B : ℕ}
    (hp : ∀ c ∈ p, c ≤ B) : ∀ c ∈ npolyScale m p, c ≤ m * B := by
  induction p with
  | nil => intro c hc; simp [npolyScale] at hc
  | cons a as ih =>
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hrest
    · exact Nat.mul_le_mul_left m (hp a (by simp))
    · exact ih (fun x hx => hp x (by simp [hx])) c hrest

theorem npolyMul_bound {p q : List ℕ} {L B₁ B₂ : ℕ}
    (hL : p.length ≤ L) (hp : ∀ c ∈ p, c ≤ B₁) (hq : ∀ c ∈ q, c ≤ B₂) :
    ∀ c ∈ npolyMul p q, c ≤ L * (B₁ * B₂) := by
  induction p generalizing L with
  | nil => intro c hc; simp [npolyMul] at hc
  | cons a as ih =>
    cases L with
    | zero => simp at hL
    | succ L' =>
      have hL' : as.length ≤ L' := by simpa using hL
      have h1 : ∀ c ∈ npolyScale a q, c ≤ B₁ * B₂ := by
        intro c hc
        exact le_trans (npolyScale_bound a hq c hc) (Nat.mul_le_mul_right B₂ (hp a (by simp)))
      have h2 : ∀ c ∈ (0 :: npolyMul as q), c ≤ L' * (B₁ * B₂) := by
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hrest
        · exact Nat.zero_le _
        · exact ih hL' (fun x hx => hp x (by simp [hx])) c hrest
      intro c hc
      have hsum := npolyAdd_bound h1 h2 c hc
      have heq : B₁ * B₂ + L' * (B₁ * B₂) = (L' + 1) * (B₁ * B₂) := by ring
      omega

theorem npolyEvalZ_nonneg {cs : List ℕ} {t : ℤ} (ht : 0 ≤ t) :
    0 ≤ npolyEvalZ cs t := by
  induction cs with
  | nil => simp [npolyEvalZ]
  | cons c rest ih =>
    simp only [npolyEvalZ]
    have hc : (0 : ℤ) ≤ (c : ℤ) := Nat.cast_nonneg c
    nlinarith

theorem npolyEval_eq_zero_implies_evalZ_zero {cs : List ℕ}
    (hz : npolyEval cs kBase = 0) (t : ℤ) : npolyEvalZ cs t = 0 := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp only [npolyEval] at hz
    have hk : 0 < kBase := kBase_pos
    have hc0 : c = 0 := by by_contra hne; omega
    have hrest0 : npolyEval rest kBase = 0 := by
      subst hc0
      have hmul : kBase * npolyEval rest kBase = 0 := by omega
      rcases Nat.mul_eq_zero.mp hmul with hkb | hr
      · omega
      · exact hr
    simp [npolyEvalZ, hc0, ih hrest0]

/-- Invariant asserting that `a : KPoly` packs signed integer polynomial `f : ℤ → ℤ` with degree
`< len` and nonnegative limb lists bounded by `bound`. -/
def KValid (len bound : ℕ) (a : KPoly) (f : ℤ → ℤ) : Prop :=
  ∃ posCs negCs : List ℕ,
    posCs.length ≤ len ∧ negCs.length ≤ len ∧
      (∀ c ∈ posCs, c ≤ bound) ∧ (∀ c ∈ negCs, c ≤ bound) ∧
      a.1 = npolyEval posCs kBase ∧ a.2 = npolyEval negCs kBase ∧
      ∀ t : ℤ, f t = npolyEvalZ posCs t - npolyEvalZ negCs t

theorem kValid_zero (len bound : ℕ) : KValid len bound (0, 0) (fun _ => 0) :=
  ⟨[], [], Nat.zero_le _, Nat.zero_le _, by simp, by simp, rfl, rfl, fun _ => by simp [npolyEvalZ]⟩

theorem kValid_const (len bound c : ℕ) (hlen : 1 ≤ len) (hc : c ≤ bound) :
    KValid len bound (c, 0) (fun _ => (c : ℤ)) :=
  ⟨[c], [], hlen, Nat.zero_le _,
    fun x hx => by rw [List.mem_singleton.mp hx]; exact hc,
    by simp, by simp [npolyEval], rfl, fun _ => by simp [npolyEvalZ]⟩

theorem kValid_signed_const (len bound c : ℕ) (neg : Bool) (hlen : 1 ≤ len) (hc : c ≤ bound) :
    KValid len bound (if neg then (0, c) else (c, 0))
      (fun _ => if neg then -(c : ℤ) else (c : ℤ)) := by
  cases neg
  · simpa using kValid_const len bound c hlen hc
  · refine ⟨[], [c], Nat.zero_le _, hlen, by simp,
      fun x hx => by rw [List.mem_singleton.mp hx]; exact hc,
      rfl, by simp [npolyEval], fun _ => by simp [npolyEvalZ]⟩

theorem kValid_neg_linear (b : ℕ) (hb : b ≤ kPBound) :
    KValid 2 kPBound (0, b + kBase) (fun t => -((b : ℤ) + t)) := by
  have h1 : 1 ≤ kPBound := by decide
  refine ⟨[], [b, 1], Nat.zero_le _, le_rfl, by simp,
    fun c hc => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> assumption,
    rfl,
    by simp [npolyEval],
    fun t => by simp [npolyEvalZ]⟩

theorem kValid_mono {len₁ len₂ b₁ b₂ : ℕ} {a : KPoly} {f : ℤ → ℤ}
    (h : KValid len₁ b₁ a f) (hlen : len₁ ≤ len₂) (hb : b₁ ≤ b₂) :
    KValid len₂ b₂ a f := by
  rcases h with ⟨p, n, hpL, hnL, hpB, hnB, hpE, hnE, hf⟩
  exact ⟨p, n, le_trans hpL hlen, le_trans hnL hlen,
    fun c hc => le_trans (hpB c hc) hb,
    fun c hc => le_trans (hnB c hc) hb,
    hpE, hnE, hf⟩

theorem kValid_congr {len bound : ℕ} {a : KPoly} {f₁ f₂ : ℤ → ℤ}
    (h : KValid len bound a f₁) (heq : ∀ t : ℤ, f₁ t = f₂ t) :
    KValid len bound a f₂ := by
  rcases h with ⟨p, n, hpL, hnL, hpB, hnB, hpE, hnE, hf⟩
  exact ⟨p, n, hpL, hnL, hpB, hnB, hpE, hnE, fun t => (heq t).symm.trans (hf t)⟩

theorem kValid_add {len B₁ B₂ : ℕ} {a b : KPoly} {f g : ℤ → ℤ}
    (ha : KValid len B₁ a f) (hb : KValid len B₂ b g) :
    KValid len (B₁ + B₂) (kAdd a b) (fun t => f t + g t) := by
  rcases ha with ⟨pa, na, hpaL, hnaL, hpaB, hnaB, hpaE, hnaE, hfa⟩
  rcases hb with ⟨pb, nb, hpbL, hnbL, hpbB, hnbB, hpbE, hnbE, hfb⟩
  refine ⟨npolyAdd pa pb, npolyAdd na nb, ?_, ?_,
    npolyAdd_bound hpaB hpbB, npolyAdd_bound hnaB hnbB, ?_, ?_, ?_⟩
  · rw [npolyAdd_length]; omega
  · rw [npolyAdd_length]; omega
  · simp [kAdd, npolyEval_add, hpaE, hpbE]
  · simp [kAdd, npolyEval_add, hnaE, hnbE]
  · intro t; dsimp; rw [hfa t, hfb t, npolyEvalZ_add, npolyEvalZ_add]; ring

theorem kValid_scale (m : ℕ) (flip : Bool) {len B : ℕ} {a : KPoly} {f : ℤ → ℤ}
    (ha : KValid len B a f) :
    KValid len (m * B) (kScale m flip a)
      (fun t => (if flip then -(m : ℤ) else (m : ℤ)) * f t) := by
  rcases ha with ⟨pa, na, hpaL, hnaL, hpaB, hnaB, hpaE, hnaE, hfa⟩
  cases flip
  · refine ⟨npolyScale m pa, npolyScale m na,
      by rw [npolyScale_length]; exact hpaL,
      by rw [npolyScale_length]; exact hnaL,
      npolyScale_bound m hpaB, npolyScale_bound m hnaB,
      by simp [kScale, npolyEval_scale, hpaE],
      by simp [kScale, npolyEval_scale, hnaE],
      fun t => by dsimp; rw [hfa t, npolyEvalZ_scale, npolyEvalZ_scale]; ring⟩
  · refine ⟨npolyScale m na, npolyScale m pa,
      by rw [npolyScale_length]; exact hnaL,
      by rw [npolyScale_length]; exact hpaL,
      npolyScale_bound m hnaB, npolyScale_bound m hpaB,
      by simp [kScale, npolyEval_scale, hnaE],
      by simp [kScale, npolyEval_scale, hpaE],
      fun t => by dsimp; rw [hfa t, npolyEvalZ_scale, npolyEvalZ_scale]; ring⟩

theorem kValid_mul {L₁ L₂ B₁ B₂ : ℕ} {a b : KPoly} {f g : ℤ → ℤ}
    (ha : KValid L₁ B₁ a f) (hb : KValid L₂ B₂ b g) :
    KValid (L₁ + L₂) (L₁ * (B₁ * B₂) + L₁ * (B₁ * B₂)) (kMul a b)
      (fun t => f t * g t) := by
  rcases ha with ⟨pa, na, hpaL, hnaL, hpaB, hnaB, hpaE, hnaE, hfa⟩
  rcases hb with ⟨pb, nb, hpbL, hnbL, hpbB, hnbB, hpbE, hnbE, hfb⟩
  refine ⟨npolyAdd (npolyMul pa pb) (npolyMul na nb),
    npolyAdd (npolyMul pa nb) (npolyMul na pb), ?_, ?_,
    npolyAdd_bound (npolyMul_bound hpaL hpaB hpbB) (npolyMul_bound hnaL hnaB hnbB),
    npolyAdd_bound (npolyMul_bound hpaL hpaB hnbB) (npolyMul_bound hnaL hnaB hpbB),
    ?_, ?_, ?_⟩
  · rw [npolyAdd_length]
    have h1 := npolyMul_length_le pa pb; have h2 := npolyMul_length_le na nb; omega
  · rw [npolyAdd_length]
    have h1 := npolyMul_length_le pa nb; have h2 := npolyMul_length_le na pb; omega
  · simp [kMul, npolyEval_add, npolyEval_mul, hpaE, hnaE, hpbE, hnbE]
  · simp [kMul, npolyEval_add, npolyEval_mul, hpaE, hnaE, hpbE, hnbE]
  · intro t
    dsimp
    rw [hfa t, hfb t, npolyEvalZ_add, npolyEvalZ_add, npolyEvalZ_mul, npolyEvalZ_mul,
      npolyEvalZ_mul, npolyEvalZ_mul]
    ring

private theorem npoly_split_head (cs : List ℕ) {B : ℕ} (hB : B < kBase)
    (hcs : ∀ c ∈ cs, c ≤ B) :
    ∃ c₀ rest, c₀ ≤ B ∧ (∀ c ∈ rest, c ≤ B) ∧ rest.length = cs.length - 1 ∧
      npolyEval cs kBase % kBase = c₀ ∧
      npolyEval cs kBase / kBase = npolyEval rest kBase ∧
      ∀ t : ℤ, npolyEvalZ cs t = (c₀ : ℤ) + t * npolyEvalZ rest t := by
  cases cs with
  | nil =>
    refine ⟨0, [], Nat.zero_le _, by simp, rfl, ?_, ?_, fun _ => by simp [npolyEvalZ]⟩
    · simp [npolyEval]
    · simp [npolyEval]
  | cons c rest =>
    have hcB : c ≤ B := hcs c (by simp)
    have hck : c < kBase := Nat.lt_of_le_of_lt hcB hB
    have hk : 0 < kBase := kBase_pos
    refine ⟨c, rest, hcB, fun x hx => hcs x (by simp [hx]), by simp, ?_, ?_,
      fun t => by simp [npolyEvalZ]⟩
    · simp only [npolyEval]
      rw [mul_comm kBase, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hck]
    · simp only [npolyEval]
      rw [mul_comm kBase, Nat.add_mul_div_right _ _ hk,
        Nat.div_eq_zero_iff.mpr (Or.inr hck), zero_add]

theorem kNormExactDivWith_sound {bound denom cnt B : ℕ} {raw out : KPoly} {f : ℤ → ℤ}
    (hB : B < kBase)
    (hv : KValid cnt B raw f)
    (heq : kNormExactDivWith bound denom cnt raw = some out) :
    ∃ g : ℤ → ℤ, KValid cnt bound out g ∧ ∀ t : ℤ, (denom : ℤ) * g t = f t := by
  induction cnt generalizing raw out f with
  | zero =>
    rcases raw with ⟨p, n⟩
    simp only [kNormExactDivWith] at heq
    split_ifs at heq with hpn
    injection heq with hout
    subst hout
    rcases hv with ⟨pa, na, hpaL, hnaL, _, _, _, _, hfa⟩
    have hpa : pa = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hna : na = [] := List.eq_nil_of_length_eq_zero (by omega)
    refine ⟨fun _ => 0, kValid_zero 0 bound, fun t => ?_⟩
    simp [hfa, hpa, hna, npolyEvalZ]
  | succ cnt' ih =>
    rcases raw with ⟨p, n⟩
    rcases hv with ⟨pa, na, hpaL, hnaL, hpaB, hnaB, hpE, hnE, hfa⟩
    dsimp at hpE hnE
    rcases npoly_split_head pa hB hpaB with
      ⟨p₀, pRest, _, hpRB, hpRL, hpMod, hpDiv, hpZ⟩
    rcases npoly_split_head na hB hnaB with
      ⟨n₀, nRest, _, hnRB, hnRL, hnMod, hnDiv, hnZ⟩
    rw [← hpE] at hpMod hpDiv
    rw [← hnE] at hnMod hnDiv
    have hvRest : KValid cnt' B (p / kBase, n / kBase)
        (fun t => npolyEvalZ pRest t - npolyEvalZ nRest t) :=
      ⟨pRest, nRest, by omega, by omega, hpRB, hnRB, hpDiv, hnDiv, fun _ => rfl⟩
    dsimp only [kNormExactDivWith] at heq
    cases hrec : kNormExactDivWith bound denom cnt' (p / kBase, n / kBase) with
    | none => simp [hrec] at heq
    | some qRest =>
      rcases qRest with ⟨qp, qn⟩
      simp only [hrec, hpMod, hnMod] at heq
      rcases ih hvRest hrec with
        ⟨gRest, ⟨qpa, qna, hqpaL, hqnaL, hqpaB, hqnaB, hqpE, hqnE, hgR⟩, hmulR⟩
      dsimp at hqpE hqnE
      by_cases hle : n₀ ≤ p₀
      · simp only [hle, ↓reduceIte] at heq
        by_cases hmod : ((p₀ - n₀) % denom == 0) = true
        · simp only [hmod, ↓reduceIte] at heq
          by_cases hlt : (p₀ - n₀) / denom < bound
          · simp only [hlt, ↓reduceIte, Option.some.injEq] at heq
            subst heq
            set q₀ := (p₀ - n₀) / denom
            have hq₀_le : q₀ ≤ bound := le_of_lt hlt
            have hdvd : denom * q₀ = p₀ - n₀ :=
              Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hmod))
            refine ⟨fun t => (q₀ : ℤ) + t * gRest t,
              ⟨q₀ :: qpa, 0 :: qna, by simp; omega, by simp; omega,
                fun c hc => by
                  rcases List.mem_cons.mp hc with rfl | hr
                  · exact hq₀_le
                  · exact hqpaB c hr,
                fun c hc => by
                  rcases List.mem_cons.mp hc with rfl | hr
                  · exact Nat.zero_le _
                  · exact hqnaB c hr,
                by simp [npolyEval, hqpE],
                by simp [npolyEval, hqnE],
                fun t => by simp [npolyEvalZ, hgR]; ring⟩,
              fun t => ?_⟩
            have hdZ : (denom : ℤ) * (q₀ : ℤ) = (p₀ : ℤ) - (n₀ : ℤ) := by
              have hcast : ((denom * q₀ : ℕ) : ℤ) = ((p₀ - n₀ : ℕ) : ℤ) := by rw [hdvd]
              omega
            calc (denom : ℤ) * ((q₀ : ℤ) + t * gRest t)
                = (denom : ℤ) * (q₀ : ℤ) + t * ((denom : ℤ) * gRest t) := by ring
              _ = ((p₀ : ℤ) - (n₀ : ℤ)) + t * (npolyEvalZ pRest t - npolyEvalZ nRest t) := by
                    rw [hdZ, hmulR]
              _ = f t := by rw [hfa, hpZ, hnZ]; ring
          · simp [hlt] at heq
        · simp [hmod] at heq
      · simp only [hle, ↓reduceIte] at heq
        by_cases hmod : ((n₀ - p₀) % denom == 0) = true
        · simp only [hmod, ↓reduceIte] at heq
          by_cases hlt : (n₀ - p₀) / denom < bound
          · simp only [hlt, ↓reduceIte, Option.some.injEq] at heq
            subst heq
            set q₀ := (n₀ - p₀) / denom
            have hq₀_le : q₀ ≤ bound := le_of_lt hlt
            have hdvd : denom * q₀ = n₀ - p₀ :=
              Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hmod))
            refine ⟨fun t => -(q₀ : ℤ) + t * gRest t,
              ⟨0 :: qpa, q₀ :: qna, by simp; omega, by simp; omega,
                fun c hc => by
                  rcases List.mem_cons.mp hc with rfl | hr
                  · exact Nat.zero_le _
                  · exact hqpaB c hr,
                fun c hc => by
                  rcases List.mem_cons.mp hc with rfl | hr
                  · exact hq₀_le
                  · exact hqnaB c hr,
                by simp [npolyEval, hqpE],
                by simp [npolyEval, hqnE],
                fun t => by simp [npolyEvalZ, hgR]; ring⟩,
              fun t => ?_⟩
            have hdZ : (denom : ℤ) * (q₀ : ℤ) = (n₀ : ℤ) - (p₀ : ℤ) := by
              have hcast : ((denom * q₀ : ℕ) : ℤ) = ((n₀ - p₀ : ℕ) : ℤ) := by rw [hdvd]
              omega
            calc (denom : ℤ) * (-(q₀ : ℤ) + t * gRest t)
                = -((denom : ℤ) * (q₀ : ℤ)) + t * ((denom : ℤ) * gRest t) := by ring
              _ = ((p₀ : ℤ) - (n₀ : ℤ)) + t * (npolyEvalZ pRest t - npolyEvalZ nRest t) := by
                    rw [hdZ, hmulR]; ring
              _ = f t := by rw [hfa, hpZ, hnZ]; ring
          · simp [hlt] at heq
        · simp [hmod] at heq

theorem kIsNormalized_valid {bound cnt : ℕ} {a : KPoly}
    (hnorm : kIsNormalized bound cnt a = true) :
    ∃ f : ℤ → ℤ, KValid cnt bound a f := by
  induction cnt generalizing a with
  | zero =>
    rcases a with ⟨p, n⟩
    simp only [kIsNormalized, Bool.and_eq_true, beq_iff_eq] at hnorm
    rcases hnorm with ⟨rfl, rfl⟩
    exact ⟨fun _ => 0, kValid_zero 0 bound⟩
  | succ cnt' ih =>
    rcases a with ⟨p, n⟩
    simp only [kIsNormalized, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hnorm
    rcases hnorm with ⟨hhead, htail⟩
    rcases ih htail with ⟨gRest, qpa, qna, hqpaL, hqnaL, hqpaB, hqnaB, hqpE, hqnE, hgR⟩
    dsimp at hqpE hqnE
    have hp_decomp : p % kBase + kBase * (p / kBase) = p := Nat.mod_add_div p kBase
    have hn_decomp : n % kBase + kBase * (n / kBase) = n := Nat.mod_add_div n kBase
    rcases hhead with ⟨hnl0, hpl_lt⟩ | ⟨hpl0, hnl_lt⟩
    · refine ⟨fun t => ((p % kBase : ℕ) : ℤ) + t * gRest t,
        (p % kBase) :: qpa, 0 :: qna, by simp; omega, by simp; omega,
        fun c hc => by
          rcases List.mem_cons.mp hc with rfl | hr
          · exact le_of_lt hpl_lt
          · exact hqpaB c hr,
        fun c hc => by
          rcases List.mem_cons.mp hc with rfl | hr
          · exact Nat.zero_le _
          · exact hqnaB c hr,
        by dsimp; rw [npolyEval, ← hqpE, hp_decomp],
        by dsimp; rw [npolyEval, ← hqnE, ← hnl0, hn_decomp],
        fun t => by simp [npolyEvalZ, hgR]; ring⟩
    · refine ⟨fun t => -((n % kBase : ℕ) : ℤ) + t * gRest t,
        0 :: qpa, (n % kBase) :: qna, by simp; omega, by simp; omega,
        fun c hc => by
          rcases List.mem_cons.mp hc with rfl | hr
          · exact Nat.zero_le _
          · exact hqpaB c hr,
        fun c hc => by
          rcases List.mem_cons.mp hc with rfl | hr
          · exact le_of_lt hnl_lt
          · exact hqnaB c hr,
        by dsimp; rw [npolyEval, ← hqpE, ← hpl0, hp_decomp],
        by dsimp; rw [npolyEval, ← hqnE, hn_decomp],
        fun t => by simp [npolyEvalZ, hgR]; ring⟩

private theorem kValid_unique_same {L B₁ B₂ : ℕ} (hB₁ : B₁ < kBase) (hB₂ : B₂ < kBase) :
    ∀ {a : KPoly} {f₁ f₂ : ℤ → ℤ},
      KValid L B₁ a f₁ → KValid L B₂ a f₂ → ∀ t : ℤ, f₁ t = f₂ t := by
  induction L with
  | zero =>
    intro a f₁ f₂ ⟨pa1, na1, h1, h2, _, _, _, _, hf1⟩ ⟨pa2, na2, h3, h4, _, _, _, _, hf2⟩ t
    rw [List.eq_nil_of_length_eq_zero (by omega : pa1.length = 0),
        List.eq_nil_of_length_eq_zero (by omega : na1.length = 0)] at hf1
    rw [List.eq_nil_of_length_eq_zero (by omega : pa2.length = 0),
        List.eq_nil_of_length_eq_zero (by omega : na2.length = 0)] at hf2
    simp [hf1, hf2, npolyEvalZ]
  | succ L' ih =>
    intro a f₁ f₂ ⟨pa1, na1, hp1L, hn1L, hp1B, hn1B, hp1E, hn1E, hf1⟩
              ⟨pa2, na2, hp2L, hn2L, hp2B, hn2B, hp2E, hn2E, hf2⟩ t
    rcases npoly_split_head pa1 hB₁ hp1B with ⟨p1₀, p1R, _, hp1RB, hp1RL, hp1M, hp1D, hp1Z⟩
    rcases npoly_split_head na1 hB₁ hn1B with ⟨n1₀, n1R, _, hn1RB, hn1RL, hn1M, hn1D, hn1Z⟩
    rcases npoly_split_head pa2 hB₂ hp2B with ⟨p2₀, p2R, _, hp2RB, hp2RL, hp2M, hp2D, hp2Z⟩
    rcases npoly_split_head na2 hB₂ hn2B with ⟨n2₀, n2R, _, hn2RB, hn2RL, hn2M, hn2D, hn2Z⟩
    rw [← hp1E] at hp1M hp1D
    rw [← hn1E] at hn1M hn1D
    rw [← hp2E] at hp2M hp2D
    rw [← hn2E] at hn2M hn2D
    have hp0 : p1₀ = p2₀ := hp1M.symm.trans hp2M
    have hn0 : n1₀ = n2₀ := hn1M.symm.trans hn2M
    have hv1R : KValid L' B₁ (a.1 / kBase, a.2 / kBase)
        (fun t => npolyEvalZ p1R t - npolyEvalZ n1R t) :=
      ⟨p1R, n1R, by omega, by omega, hp1RB, hn1RB, hp1D, hn1D, fun _ => rfl⟩
    have hv2R : KValid L' B₂ (a.1 / kBase, a.2 / kBase)
        (fun t => npolyEvalZ p2R t - npolyEvalZ n2R t) :=
      ⟨p2R, n2R, by omega, by omega, hp2RB, hn2RB, hp2D, hn2D, fun _ => rfl⟩
    have hrest := ih hv1R hv2R t
    rw [hf1, hf2, hp1Z, hn1Z, hp2Z, hn2Z, hp0, hn0]
    linear_combination t * hrest

theorem kValid_unique {L₁ L₂ B₁ B₂ : ℕ} {a : KPoly} {f₁ f₂ : ℤ → ℤ}
    (hB₁ : B₁ < kBase) (hB₂ : B₂ < kBase)
    (h₁ : KValid L₁ B₁ a f₁) (h₂ : KValid L₂ B₂ a f₂) :
    ∀ t : ℤ, f₁ t = f₂ t :=
  kValid_unique_same hB₁ hB₂
    (kValid_mono h₁ (le_max_left L₁ L₂) le_rfl)
    (kValid_mono h₂ (le_max_right L₁ L₂) le_rfl)

theorem kStrictSign_sound {len B : ℕ} {a : KPoly} {f : ℤ → ℤ} {wantNeg : Bool}
    (hB : B < kBase) (hv : KValid len B a f)
    (hs : kStrictSign wantNeg a = true) {t : ℤ} (ht : 0 ≤ t) :
    if wantNeg then f t < 0 else 0 < f t := by
  rcases hv with ⟨pa, na, _, _, hpaB, hnaB, hpE, hnE, hfa⟩
  cases wantNeg
  · simp only [kStrictSign, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hs
    have hna0 : npolyEvalZ na t = 0 :=
      npolyEval_eq_zero_implies_evalZ_zero (hnE.symm.trans hs.1) t
    rcases npoly_split_head pa hB hpaB with ⟨p₀, pRest, _, _, _, hpMod, _, hpZ⟩
    rw [← hpE] at hpMod
    have hp₀_ne : p₀ ≠ 0 := hpMod ▸ hs.2
    have hp₀_pos : 0 < p₀ := Nat.pos_of_ne_zero hp₀_ne
    have hrest_nn : 0 ≤ npolyEvalZ pRest t := npolyEvalZ_nonneg ht
    simp only [Bool.false_eq_true, ↓reduceIte, hfa, hna0, sub_zero, hpZ]
    have hp₀Z : (0 : ℤ) < (p₀ : ℤ) := Nat.cast_pos.mpr hp₀_pos
    nlinarith
  · simp only [kStrictSign, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hs
    have hpa0 : npolyEvalZ pa t = 0 :=
      npolyEval_eq_zero_implies_evalZ_zero (hpE.symm.trans hs.1) t
    rcases npoly_split_head na hB hnaB with ⟨n₀, nRest, _, _, _, hnMod, _, hnZ⟩
    rw [← hnE] at hnMod
    have hn₀_ne : n₀ ≠ 0 := hnMod ▸ hs.2
    have hn₀_pos : 0 < n₀ := Nat.pos_of_ne_zero hn₀_ne
    have hrest_nn : 0 ≤ npolyEvalZ nRest t := npolyEvalZ_nonneg ht
    simp only [↓reduceIte, hfa, hpa0, zero_sub, hnZ]
    have hn₀Z : (0 : ℤ) < (n₀ : ℤ) := Nat.cast_pos.mpr hn₀_pos
    nlinarith

/-! ### Fast Pascal Rows, `verifyKPowerSums`, and `checkKCertFast` -/

def nextPascalRow (row : List ℕ) : List ℕ :=
  List.zipWith Nat.add (row ++ [0]) (0 :: row)

def pascalRow : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => nextPascalRow (pascalRow n)

theorem pascalRow_eq_map_choose (n : ℕ) :
    pascalRow n = (List.range (n + 1)).map (Nat.choose n) := by
  induction n with
  | zero => simp [pascalRow]
  | succ m ih =>
    simp only [pascalRow, ih, nextPascalRow]
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.length_map, List.length_range] at h2
      simp only [List.getElem_zipWith, List.getElem_map, List.getElem_range]
      cases i with
      | zero => simp
      | succ k =>
        by_cases hlt : k + 1 < m + 1
        · rw [List.getElem_append_left (by simp; omega)]
          simp [Nat.choose_succ_succ, add_comm]
        · have hkm : k = m := by omega
          subst hkm
          rw [List.getElem_append_right (by simp)]
          simp

/-- Build normalized powers `[(-b - t)^0, (-b - t)^1, ..., (-b - t)^maxJ]` with length
`2 * e + 1` and limb bound `≤ kPBound`. -/
def buildNegDPowsGo (negD : KPoly) : ℕ → KPoly → List KPoly → Option (List KPoly)
  | 0, _, acc => some acc.reverse
  | rem + 1, cur, acc =>
      let prod := kMul negD cur
      match kNormExactDivWith kPBound 1 (2 * acc.length + 1) prod with
      | some nxt => buildNegDPowsGo negD rem nxt (nxt :: acc)
      | none => none

def buildNegDPows (baseD maxJ : ℕ) : Option (List KPoly) :=
  if baseD ≤ kPBound then
    buildNegDPowsGo (0, baseD + kBase) maxJ (1, 0) [(1, 0)]
  else none

theorem buildNegDPows_sound {baseD maxJ : ℕ} {res : List KPoly}
    (heq : buildNegDPows baseD maxJ = some res) :
    ∀ e ≤ maxJ, ∃ p, res[e]? = some p ∧
      KValid (2 * e + 1) kPBound p (fun t => (-((baseD : ℤ) + t)) ^ e) := by
  unfold buildNegDPows at heq
  split_ifs at heq with hb
  have hnd : KValid 2 kPBound (0, baseD + kBase) (fun t => -((baseD : ℤ) + t)) :=
    kValid_neg_linear baseD hb
  have hprodB : 2 * (kPBound * kPBound) + 2 * (kPBound * kPBound) < kBase := by decide
  have hgo : ∀ (rem : ℕ) (cur : KPoly) (acc : List KPoly),
      1 ≤ acc.length →
      KValid (2 * (acc.length - 1) + 1) kPBound cur
        (fun t => (-((baseD : ℤ) + t)) ^ (acc.length - 1)) →
      (∀ e < acc.length, ∃ p, acc.reverse[e]? = some p ∧
        KValid (2 * e + 1) kPBound p (fun t => (-((baseD : ℤ) + t)) ^ e)) →
      buildNegDPowsGo (0, baseD + kBase) rem cur acc = some res →
      ∀ e < acc.length + rem, ∃ p, res[e]? = some p ∧
        KValid (2 * e + 1) kPBound p (fun t => (-((baseD : ℤ) + t)) ^ e) := by
    intro rem
    induction rem with
    | zero =>
      intro cur acc _ _ hacc hgo'
      simp only [buildNegDPowsGo, Option.some.injEq] at hgo'
      subst hgo'
      simpa using hacc
    | succ rem' ih =>
      intro cur acc hlen1 hcur hacc hgo'
      simp only [buildNegDPowsGo] at hgo'
      have hmul := kValid_mul hnd hcur
      have hlen_eq : 2 + (2 * (acc.length - 1) + 1) = 2 * acc.length + 1 := by omega
      have hpow_eq : ∀ t : ℤ,
          (-((baseD : ℤ) + t)) * (-((baseD : ℤ) + t)) ^ (acc.length - 1) =
          (-((baseD : ℤ) + t)) ^ acc.length := by
        intro t
        rw [← pow_succ', show acc.length - 1 + 1 = acc.length by omega]
      have hmul' : KValid (2 * acc.length + 1)
          (2 * (kPBound * kPBound) + 2 * (kPBound * kPBound))
          (kMul (0, baseD + kBase) cur)
          (fun t => (-((baseD : ℤ) + t)) ^ acc.length) :=
        kValid_congr (kValid_mono hmul (by omega) le_rfl) hpow_eq
      cases hnorm : kNormExactDivWith kPBound 1 (2 * acc.length + 1)
          (kMul (0, baseD + kBase) cur) with
      | none => simp only [hnorm] at hgo'; nomatch hgo'
      | some nxt =>
        simp only [hnorm] at hgo'
        rcases kNormExactDivWith_sound hprodB hmul' hnorm with ⟨g, hgv, hg_eq⟩
        have hgv' : KValid (2 * acc.length + 1) kPBound nxt
            (fun t => (-((baseD : ℤ) + t)) ^ acc.length) :=
          kValid_congr hgv (fun t => by simpa using hg_eq t)
        have hstep := ih nxt (nxt :: acc) (by simp) (by simpa using hgv') (fun e he => ?_) hgo'
        · intro e he
          exact hstep e (by simp; omega)
        · simp only [List.reverse_cons, List.length_cons] at he ⊢
          by_cases hlt : e < acc.length
          · rcases hacc e hlt with ⟨p, hp, hpv⟩
            refine ⟨p, ?_, hpv⟩
            rw [List.getElem?_append_left (by simp [hlt])]
            exact hp
          · have heq_e : e = acc.length := by omega
            subst heq_e
            refine ⟨nxt, ?_, hgv'⟩
            rw [List.getElem?_append_right (by simp)]
            simp
  have hbase : KValid 1 kPBound (1, 0) (fun _ => 1) :=
    kValid_const 1 kPBound 1 le_rfl (by decide)
  intro e he
  exact hgo maxJ (1, 0) [(1, 0)] (by simp) (by simpa using hbase)
    (fun e0 he0 => by
      have h0 : e0 = 0 := by simpa using he0
      subst h0
      exact ⟨(1, 0), by simp, by simpa using hbase⟩)
    heq e (by simp; omega)

def pVerifySumLoop (ndPows : List KPoly) (j : ℕ) :
    ℕ → List ℕ → List KPoly → KPoly → Option KPoly
  | _, _, [], acc => some acc
  | i, c :: cs, p :: ps, acc =>
      if decide (i ≤ j) && decide (c < kChooseBound) then
        match ndPows[j - i]? with
        | none => none
        | some nd =>
            let prod := kMul nd p
            pVerifySumLoop ndPows j (i + 1) cs ps (kAdd acc (kScale c false prod))
      else none
  | _, [], _ :: _, _ => none

def verifyKPowerSumsAux (ndPows Ps : List KPoly) (scaleP : ℕ) : ℕ → List KPoly → Bool
  | _, [] => true
  | j, pj :: rest =>
      kIsNormalized kPBound (j + 1) pj &&
      let row := pascalRow (j + 1)
      let init : KPoly := if j % 2 == 1 then (scaleP, 0) else (0, scaleP)
      match pVerifySumLoop ndPows j 0 row (Ps.take (j + 1)) init with
      | none => false
      | some diff =>
          (kNormExactDivWith 1 1 144 diff == some (0, 0)) &&
          verifyKPowerSumsAux ndPows Ps scaleP (j + 1) rest

def verifyKPowerSums (baseD scaleP : ℕ) (Ps : List KPoly) : Bool :=
  !Ps.isEmpty &&
  decide (Ps.length ≤ 48) &&
  decide (0 < scaleP) &&
  decide (scaleP < kPBound) &&
  match buildNegDPows baseD (Ps.length - 1) with
  | none => false
  | some ndPows => verifyKPowerSumsAux ndPows Ps scaleP 0 Ps

private theorem pVerifySumLoop_sound
    {baseD : ℕ} {ndPows : List KPoly} {j : ℕ}
    (hj47 : j ≤ 47)
    (hnd : ∀ e ≤ j, ∃ p, ndPows[e]? = some p ∧
      KValid (2 * e + 1) kPBound p (fun t => (-((baseD : ℤ) + t)) ^ e)) :
    ∀ (i : ℕ) (cs : List ℕ) (ps : List KPoly) (acc : KPoly) (fAcc : ℤ → ℤ) (BAcc : ℕ)
      (fPs : ℕ → ℤ → ℤ),
      KValid 144 BAcc acc fAcc →
      (∀ idx < ps.length, ∃ q, ps[idx]? = some q ∧
        KValid 48 kPBound q (fPs idx)) →
      (∀ idx < ps.length, cs[idx]? = some (Nat.choose (j + 1) (i + idx))) →
      ∀ diff, pVerifySumLoop ndPows j i cs ps acc = some diff →
        KValid 144 (BAcc + ps.length * kPVerifyStepBudget) diff
          (fun t => fAcc t +
            ∑ idx ∈ Finset.range ps.length,
              (Nat.choose (j + 1) (i + idx) : ℤ) *
                (-((baseD : ℤ) + t)) ^ (j - (i + idx)) * fPs idx t) := by
  intro i cs ps
  induction ps generalizing i cs with
  | nil =>
    intro acc fAcc BAcc fPs hAcc _ _ diff hloop
    simp only [pVerifySumLoop, Option.some.injEq] at hloop
    subst hloop
    simpa using hAcc
  | cons p psRest ih =>
    intro acc fAcc BAcc fPs hAcc hPs hCs diff hloop
    cases cs with
    | nil => simp [pVerifySumLoop] at hloop
    | cons c csRest =>
      simp only [pVerifySumLoop] at hloop
      split_ifs at hloop with hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨hij, hcB⟩
      rcases hnd (j - i) (Nat.sub_le j i) with ⟨nd, hnd_get, hnd_v⟩
      simp only [hnd_get] at hloop
      rcases hPs 0 (by simp) with ⟨p0, hp0_get, hp0_v⟩
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hp0_get
      subst hp0_get
      have hc_eq : c = Nat.choose (j + 1) i := by
        have := hCs 0 (by simp); simpa using this
      have hnd_96 : KValid 96 kPBound nd (fun t => (-((baseD : ℤ) + t)) ^ (j - i)) :=
        kValid_mono hnd_v (by omega) le_rfl
      have hmul := kValid_mul hnd_96 hp0_v
      have hsc := kValid_scale c false hmul
      have hterm : KValid 144 kPVerifyStepBudget (kScale c false (kMul nd p))
          (fun t => (Nat.choose (j + 1) i : ℤ) *
            (-((baseD : ℤ) + t)) ^ (j - i) * fPs 0 t) := by
        refine kValid_congr (kValid_mono hsc le_rfl ?_) (fun t => ?_)
        · unfold kPVerifyStepBudget
          exact Nat.mul_le_mul_right _ (le_of_lt hcB)
        · simp [hc_eq]; ring
      have hAcc' := kValid_add hAcc hterm
      have hrec := ih (i + 1) csRest (kAdd acc (kScale c false (kMul nd p)))
        (fun t => fAcc t + (Nat.choose (j + 1) i : ℤ) *
          (-((baseD : ℤ) + t)) ^ (j - i) * fPs 0 t)
        (BAcc + kPVerifyStepBudget)
        (fun idx => fPs (idx + 1))
        hAcc'
        (fun idx hidx => by
          rcases hPs (idx + 1) (by simp; omega) with ⟨q, hq, hqv⟩
          exact ⟨q, by simpa using hq, hqv⟩)
        (fun idx hidx => by
          have := hCs (idx + 1) (by simp; omega)
          simpa [Nat.add_assoc, Nat.add_comm 1 idx] using this)
        diff hloop
      have hB_eq : BAcc + kPVerifyStepBudget + psRest.length * kPVerifyStepBudget =
          BAcc + (p :: psRest).length * kPVerifyStepBudget := by
        simp [Nat.succ_mul]; ring
      rw [hB_eq] at hrec
      refine kValid_congr hrec (fun t => ?_)
      simp only [List.length_cons]
      rw [Finset.sum_range_succ']
      simp only [Nat.add_zero]
      have hsum_eq :
          (∑ k ∈ Finset.range psRest.length,
            (Nat.choose (j + 1) (i + 1 + k) : ℤ) *
              (-((baseD : ℤ) + t)) ^ (j - (i + 1 + k)) * fPs (k + 1) t) =
          ∑ x ∈ Finset.range psRest.length,
            (Nat.choose (j + 1) (i + (x + 1)) : ℤ) *
              (-((baseD : ℤ) + t)) ^ (j - (i + (x + 1))) * fPs (x + 1) t := by
        refine Finset.sum_congr rfl fun x _ => ?_
        have : i + 1 + x = i + (x + 1) := by omega
        rw [this]
      rw [hsum_eq]
      ring

/-- **Soundness of `verifyKPowerSums`**:
if `verifyKPowerSums baseD scaleP Ps = true`, then for every `j < Ps.length`, `Ps[j]` packs a
valid polynomial of length `≤ j + 1` and limb bound `≤ kPBound` whose value at every `t : ℤ`
equals `scaleP · ulrichPowerSum (baseD + t) j` in `ℚ`. -/
theorem verifyKPowerSums_sound {baseD scaleP : ℕ} {Ps : List KPoly}
    (hok : verifyKPowerSums baseD scaleP Ps = true) :
    0 < scaleP ∧ Ps.length ≤ 48 ∧
      ∀ j < Ps.length, ∃ pj f,
        Ps[j]? = some pj ∧
        KValid (j + 1) kPBound pj f ∧
        ∀ t : ℤ, (f t : ℚ) = (scaleP : ℚ) * ulrichPowerSum ((baseD : ℚ) + (t : ℚ)) j := by
  unfold verifyKPowerSums at hok
  cases hne : Ps.isEmpty with
  | true => simp [hne] at hok
  | false =>
    simp only [hne, Bool.not_false, Bool.true_and] at hok
    cases hnd_opt : buildNegDPows baseD (Ps.length - 1) with
    | none => simp only [hnd_opt, Bool.and_false] at hok; nomatch hok
    | some ndPows =>
      simp only [hnd_opt, Bool.and_eq_true, decide_eq_true_eq] at hok
      rcases hok with ⟨⟨⟨hlen48, hsc_pos⟩, hsc_lt⟩, haux⟩
      have hnd_all := buildNegDPows_sound hnd_opt
      refine ⟨hsc_pos, hlen48, ?_⟩
      have hstep : ∀ (j : ℕ) (rem : List KPoly),
          Ps = Ps.take j ++ rem →
          verifyKPowerSumsAux ndPows Ps scaleP j rem = true →
          ∀ k, j ≤ k → k < Ps.length →
            ∃ pk fk, Ps[k]? = some pk ∧ KValid (k + 1) kPBound pk fk := by
        intro j rem
        induction rem generalizing j with
        | nil =>
          intro hsplit _ k hjk hklt
          have htake : Ps.take j = Ps := by conv_rhs => rw [hsplit, List.append_nil]
          have := congr_arg List.length htake
          simp [List.length_take] at this
          omega
        | cons pj rest ih =>
          intro hsplit hrem k hjk hklt
          have hj_lt : j < Ps.length := by
            by_contra hge
            have htake : Ps.take j = Ps := List.take_of_length_le (by omega)
            rw [htake] at hsplit
            have := congr_arg List.length hsplit
            simp at this
          have hpj_get : Ps[j]? = some pj := by
            conv_lhs => rw [hsplit]
            rw [List.getElem?_append_right (by simp [List.length_take, Nat.le_of_lt hj_lt])]
            simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hj_lt)]
          dsimp only [verifyKPowerSumsAux] at hrem
          cases hloop_opt : pVerifySumLoop ndPows j 0 (pascalRow (j + 1))
              (Ps.take (j + 1)) (if j % 2 == 1 then (scaleP, 0) else (0, scaleP)) with
          | none => rw [hloop_opt] at hrem; simp at hrem
          | some diff =>
            rw [hloop_opt] at hrem
            simp only [Bool.and_eq_true, beq_iff_eq] at hrem
            rcases hrem with ⟨hnorm_pj, _, hrest_ok⟩
            by_cases hkj : k = j
            · subst hkj
              rcases kIsNormalized_valid hnorm_pj with ⟨fj, hfj⟩
              exact ⟨pj, fj, hpj_get, hfj⟩
            · have hsplit' : Ps = Ps.take (j + 1) ++ rest := by
                rw [List.take_succ_eq_append_getElem hj_lt]
                have hget : Ps[j]'hj_lt = pj := Option.some.inj (List.getElem?_eq_getElem hj_lt ▸ hpj_get)
                rw [hget, List.append_assoc]
                simpa using hsplit
              exact ih (j + 1) hsplit' hrest_ok k (by omega) hklt
      have hall_valid : ∀ j < Ps.length, ∃ pj fj,
          Ps[j]? = some pj ∧ KValid (j + 1) kPBound pj fj :=
        fun j hj => hstep 0 Ps (by simp) haux j (Nat.zero_le _) hj
      have hall_rec : ∀ (j : ℕ) (rem : List KPoly),
          Ps = Ps.take j ++ rem →
          verifyKPowerSumsAux ndPows Ps scaleP j rem = true →
          ∀ m, j ≤ m → m < Ps.length →
            ∀ (fMap : ℕ → ℤ → ℤ),
              (∀ i ≤ m, ∃ pi, Ps[i]? = some pi ∧ KValid (i + 1) kPBound pi (fMap i)) →
              ∀ t : ℤ,
                ∑ i ∈ Finset.range (m + 1),
                  (Nat.choose (m + 1) i : ℤ) * (-((baseD : ℤ) + t)) ^ (m - i) * fMap i t =
                  (-1 : ℤ) ^ m * (scaleP : ℤ) := by
        intro j rem
        induction rem generalizing j with
        | nil =>
          intro hsplit _ m hjm hmlt
          have htake : Ps.take j = Ps := by conv_rhs => rw [hsplit, List.append_nil]
          have := congr_arg List.length htake
          simp [List.length_take] at this
          omega
        | cons pj rest ih =>
          intro hsplit hrem m hjm hmlt fMap hfMap t
          have hj_lt : j < Ps.length := by
            by_contra hge
            have htake : Ps.take j = Ps := List.take_of_length_le (by omega)
            rw [htake] at hsplit
            have := congr_arg List.length hsplit
            simp at this
          have hpj_get : Ps[j]? = some pj := by
            conv_lhs => rw [hsplit]
            rw [List.getElem?_append_right (by simp [List.length_take, Nat.le_of_lt hj_lt])]
            simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hj_lt)]
          dsimp only [verifyKPowerSumsAux] at hrem
          cases hloop_opt : pVerifySumLoop ndPows j 0 (pascalRow (j + 1))
              (Ps.take (j + 1)) (if j % 2 == 1 then (scaleP, 0) else (0, scaleP)) with
          | none => rw [hloop_opt] at hrem; simp at hrem
          | some diff =>
            rw [hloop_opt] at hrem
            simp only [Bool.and_eq_true, beq_iff_eq] at hrem
            rcases hrem with ⟨_, hdiff0, hrest_ok⟩
            by_cases hmj : m = j
            · subst hmj
              have hinit_v : KValid 144 kPBound
                  (if m % 2 == 1 then (scaleP, 0) else (0, scaleP))
                  (fun _ => -((-1 : ℤ) ^ m * (scaleP : ℤ))) := by
                rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
                · obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hm0
                  have hbeq : (m % 2 == 1) = false := by simp [hm0]
                  rw [hbeq]
                  have hpow : (-1 : ℤ) ^ m = 1 := by rw [hq, pow_mul]; norm_num
                  exact kValid_congr
                    (kValid_signed_const 144 kPBound scaleP true (by omega) (le_of_lt hsc_lt))
                    (fun _ => by simp [hpow])
                · have hbeq : (m % 2 == 1) = true := by simp [hm1]
                  rw [hbeq]
                  have hodd : m = 2 * (m / 2) + 1 := by omega
                  have hpow : (-1 : ℤ) ^ m = -1 := by rw [hodd, pow_add, pow_mul]; norm_num
                  exact kValid_congr
                    (kValid_signed_const 144 kPBound scaleP false (by omega) (le_of_lt hsc_lt))
                    (fun _ => by simp [hpow])
              have htake_len : (Ps.take (m + 1)).length = m + 1 := by
                simp [List.length_take, Nat.min_eq_left (by omega : m + 1 ≤ Ps.length)]
              have hsum := pVerifySumLoop_sound (by omega : m ≤ 47)
                (fun e he => hnd_all e (by omega))
                0 (pascalRow (m + 1)) (Ps.take (m + 1))
                (if m % 2 == 1 then (scaleP, 0) else (0, scaleP))
                (fun _ => -((-1 : ℤ) ^ m * (scaleP : ℤ)))
                kPBound fMap hinit_v
                (fun idx hidx => by
                  rw [htake_len] at hidx
                  rcases hfMap idx (by omega) with ⟨pi, hpi, hpiv⟩
                  refine ⟨pi, ?_, kValid_mono hpiv (by omega) le_rfl⟩
                  rw [List.getElem?_take_of_lt hidx]
                  exact hpi)
                (fun idx hidx => by
                  rw [htake_len] at hidx
                  have hidx' : idx < m + 1 + 1 := Nat.lt_succ_of_lt hidx
                  rw [pascalRow_eq_map_choose (m + 1), List.getElem?_map,
                    List.getElem?_range hidx']
                  simp)
                diff hloop_opt
              have hB_lt : kPBound + (Ps.take (m + 1)).length * kPVerifyStepBudget < kBase := by
                rw [htake_len]
                exact Nat.lt_of_le_of_lt
                  (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega : m + 1 ≤ 48)) _)
                  pverify_budget_lt_kBase
              rcases kNormExactDivWith_sound hB_lt hsum hdiff0 with ⟨g0, hg0v, hg0_eq⟩
              have hg0_zero : g0 t = 0 :=
                kValid_unique (by decide : 1 < kBase) kBase_pos hg0v (kValid_zero 144 0) t
              have hzero := hg0_eq t
              rw [hg0_zero, mul_zero, htake_len] at hzero
              simp only [Nat.zero_add] at hzero
              linarith
            · have hsplit' : Ps = Ps.take (j + 1) ++ rest := by
                rw [List.take_succ_eq_append_getElem hj_lt]
                have hget : Ps[j]'hj_lt = pj := Option.some.inj (List.getElem?_eq_getElem hj_lt ▸ hpj_get)
                rw [hget, List.append_assoc]
                simpa using hsplit
              exact ih (j + 1) hsplit' hrest_ok m (by omega) hmlt fMap hfMap t
      classical
      let fMap : ℕ → ℤ → ℤ := fun i =>
        if hi : i < Ps.length then Classical.choose (Classical.choose_spec (hall_valid i hi))
        else fun _ => 0
      have hfMap_spec : ∀ i (hi : i < Ps.length),
          ∃ pi, Ps[i]? = some pi ∧ KValid (i + 1) kPBound pi (fMap i) := by
        intro i hi
        dsimp [fMap]
        simp only [hi, ↓reduceDIte]
        exact ⟨Classical.choose (hall_valid i hi),
          (Classical.choose_spec (Classical.choose_spec (hall_valid i hi))).1,
          (Classical.choose_spec (Classical.choose_spec (hall_valid i hi))).2⟩
      have hfMap_eval : ∀ j < Ps.length, ∀ t : ℤ,
          (fMap j t : ℚ) = (scaleP : ℚ) * ulrichPowerSum ((baseD : ℚ) + (t : ℚ)) j := by
        intro j
        induction j using Nat.strong_induction_on with
        | h j ihj =>
          intro hj t
          have hrecZ := hall_rec 0 Ps (by simp) haux j (Nat.zero_le _) hj fMap
            (fun i hi => hfMap_spec i (by omega)) t
          have hrecQ : ((∑ i ∈ Finset.range (j + 1),
              (Nat.choose (j + 1) i : ℤ) * (-((baseD : ℤ) + t)) ^ (j - i) * fMap i t : ℤ) : ℚ) =
              (((-1 : ℤ) ^ j * (scaleP : ℤ) : ℤ) : ℚ) := by
            exact_mod_cast hrecZ
          push_cast at hrecQ
          have hfull := congr_arg ((scaleP : ℚ) * ·)
            (ulrichPowerSum_full_sum ((baseD : ℚ) + (t : ℚ)) j)
          rw [Finset.mul_sum] at hfull
          rw [Finset.sum_range_succ] at hrecQ hfull
          have hprev_eq :
              (∑ x ∈ Finset.range j,
                (Nat.choose (j + 1) x : ℚ) * (-((baseD : ℚ) + (t : ℚ))) ^ (j - x) * (fMap x t : ℚ)) =
              ∑ x ∈ Finset.range j,
                (scaleP : ℚ) * ((Nat.choose (j + 1) x : ℚ) *
                  (-((baseD : ℚ) + (t : ℚ))) ^ (j - x) *
                  ulrichPowerSum ((baseD : ℚ) + (t : ℚ)) x) := by
            refine Finset.sum_congr rfl fun x hx => ?_
            have hxl : x < j := Finset.mem_range.mp hx
            rw [ihj x hxl (by omega) t]
            ring
          rw [hprev_eq] at hrecQ
          simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_succ_self_right,
            Nat.cast_add, Nat.cast_one] at hrecQ hfull
          have hdiff : ((j : ℚ) + 1) * (fMap j t : ℚ) =
              ((j : ℚ) + 1) * ((scaleP : ℚ) * ulrichPowerSum ((baseD : ℚ) + (t : ℚ)) j) := by
            linarith
          have hj1_ne : ((j : ℚ) + 1) ≠ 0 := by positivity
          exact mul_left_cancel₀ hj1_ne hdiff
      intro j hj
      rcases hfMap_spec j hj with ⟨pj, hpj, hpjv⟩
      exact ⟨pj, fMap j, hpj, hpjv, hfMap_eval j hj⟩

/-! ### Kronecker Chern Recurrence Certificate Checker and Soundness -/

def kConvLoop (r : ℕ) : ℕ → List KPoly → List KPoly → KPoly → KPoly
  | _, [], _, acc => acc
  | _, _, [], acc => acc
  | i, p :: ps, c :: cs, acc =>
      let prod := kMul p c
      let flip := (i % 2 == 0)
      kConvLoop r (i + 1) ps cs (kAdd acc (kScale r flip prod))

def checkKStepC (PsTail : List KPoly) (scaleP r : ℕ) : ℕ → ℕ → List KPoly → Option KPoly
  | 0, _, revCs => revCs.head?
  | rem + 1, k, revCs =>
      let raw := kConvLoop r 1 PsTail revCs (0, 0)
      match kNormExactDivWith kCBound (k * scaleP) (2 * k + 1) raw with
      | some ck => checkKStepC PsTail scaleP r rem (k + 1) (ck :: revCs)
      | none => none

def checkKCertFast (Ps : List KPoly) (scaleP r jWit : ℕ) (wantNeg : Bool) (scaleC : ℕ) : Bool :=
  decide (0 < r) &&
  decide (r ≤ 256) &&
  decide (0 < jWit) &&
  decide (jWit < Ps.length) &&
  decide (0 < scaleC) &&
  decide (scaleC < kCBound) &&
  match checkKStepC Ps.tail scaleP r jWit 1 [(scaleC, 0)] with
  | some cFinal =>
      (wantNeg || decide (r < jWit)) && kStrictSign wantNeg cFinal
  | none => false

def checkBatch (Ps : List KPoly) (scaleP : ℕ) : List (ℕ × ℕ × Bool × ℕ) → Bool
  | [] => true
  | x :: xs =>
      if checkKCertFast Ps scaleP x.1 x.2.1 x.2.2.1 x.2.2.2 then
        checkBatch Ps scaleP xs
      else false

private theorem kConvLoop_sound {r k : ℕ} (hr : r ≤ 256) (hk47 : k ≤ 47) :
    ∀ (i : ℕ) (ps cs : List KPoly) (acc : KPoly) (fAcc : ℤ → ℤ) (BAcc : ℕ)
      (fP fC : ℕ → ℤ → ℤ),
      1 ≤ i →
      i + cs.length = k + 1 →
      cs.length ≤ ps.length →
      KValid (2 * k + 1) BAcc acc fAcc →
      (∀ idx < cs.length, ∃ p, ps[idx]? = some p ∧
        KValid (i + idx + 1) kPBound p (fP idx)) →
      (∀ idx < cs.length, ∃ c, cs[idx]? = some c ∧
        KValid (2 * (k - (i + idx)) + 1) kCBound c (fC idx)) →
      KValid (2 * k + 1) (BAcc + cs.length * kConvStepBudget)
        (kConvLoop r i ps cs acc)
        (fun t => fAcc t +
          ∑ idx ∈ Finset.range cs.length,
            (-1 : ℤ) ^ (i + idx - 1) * (r : ℤ) * fP idx t * fC idx t) := by
  intro i ps cs
  induction cs generalizing i ps with
  | nil =>
    intro acc fAcc BAcc fP fC _ _ _ hAcc _ _
    cases ps <;>
      simp only [kConvLoop, List.length_nil, Nat.zero_mul, Nat.add_zero, Finset.range_zero,
        Finset.sum_empty] <;>
      exact kValid_congr hAcc (fun t => by ring)
  | cons c csRest ih =>
    cases ps with
    | nil =>
      intro acc fAcc BAcc fP fC _ _ hlen
      simp at hlen
    | cons p psRest =>
      intro acc fAcc BAcc fP fC hi1 hik hlen hAcc hPs hCs
      simp only [kConvLoop]
      rcases hPs 0 (by simp) with ⟨p0, hp0, hp0v⟩
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hp0
      subst hp0
      rcases hCs 0 (by simp) with ⟨c0, hc0, hc0v⟩
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hc0
      subst hc0
      simp only [Nat.add_zero] at hp0v hc0v
      have hi_le_k : i ≤ k := by simp at hik; omega
      have hmul := kValid_mul hp0v hc0v
      have hmul_both : KValid (2 * k + 1)
          (48 * (kPBound * kCBound) + 48 * (kPBound * kCBound))
          (kMul p c) (fun t => fP 0 t * fC 0 t) := by
        refine kValid_mono hmul (by omega) ?_
        have hi48 : i + 1 ≤ 48 := by omega
        have h1 : (i + 1) * (kPBound * kCBound) ≤ 48 * (kPBound * kCBound) :=
          Nat.mul_le_mul_right _ hi48
        omega
      have hsc := kValid_scale r (i % 2 == 0) hmul_both
      have hflip_sign : (if (i % 2 == 0) = true then -(r : ℤ) else (r : ℤ)) =
          (-1 : ℤ) ^ (i - 1) * (r : ℤ) := by
        rcases Nat.mod_two_eq_zero_or_one i with hi0 | hi1_mod
        · have hbeq : (i % 2 == 0) = true := by simp [hi0]
          have hodd : i - 1 = 2 * ((i - 1) / 2) + 1 := by omega
          have hpow : (-1 : ℤ) ^ (i - 1) = -1 := by rw [hodd, pow_add, pow_mul]; norm_num
          simp [hbeq, hpow]
        · have hbeq : (i % 2 == 0) = false := by simp [hi1_mod]
          have heven : i - 1 = 2 * ((i - 1) / 2) := by omega
          have hpow : (-1 : ℤ) ^ (i - 1) = 1 := by rw [heven, pow_mul]; norm_num
          simp [hbeq, hpow]
      have hterm : KValid (2 * k + 1) kConvStepBudget
          (kScale r (i % 2 == 0) (kMul p c))
          (fun t => (-1 : ℤ) ^ (i - 1) * (r : ℤ) * fP 0 t * fC 0 t) := by
        refine kValid_congr (kValid_mono hsc le_rfl ?_) (fun t => ?_)
        · unfold kConvStepBudget
          exact Nat.mul_le_mul_right _ hr
        · rw [hflip_sign]; ring
      have hAcc' := kValid_add hAcc hterm
      have hrec := ih (i + 1) psRest (kAdd acc (kScale r (i % 2 == 0) (kMul p c)))
        (fun t => fAcc t + (-1 : ℤ) ^ (i - 1) * (r : ℤ) * fP 0 t * fC 0 t)
        (BAcc + kConvStepBudget)
        (fun idx => fP (idx + 1))
        (fun idx => fC (idx + 1))
        (by omega)
        (by simp at hik ⊢; omega)
        (by simp at hlen; omega)
        hAcc'
        (fun idx hidx => by
          rcases hPs (idx + 1) (by simp; omega) with ⟨q, hq, hqv⟩
          refine ⟨q, by simpa using hq, ?_⟩
          have : i + (idx + 1) + 1 = i + 1 + idx + 1 := by omega
          rw [← this]; exact hqv)
        (fun idx hidx => by
          rcases hCs (idx + 1) (by simp; omega) with ⟨q, hq, hqv⟩
          refine ⟨q, by simpa using hq, ?_⟩
          have : 2 * (k - (i + (idx + 1))) + 1 = 2 * (k - (i + 1 + idx)) + 1 := by omega
          rw [← this]; exact hqv)
      have hB_eq : BAcc + kConvStepBudget + csRest.length * kConvStepBudget =
          BAcc + (c :: csRest).length * kConvStepBudget := by
        simp [Nat.succ_mul]; ring
      rw [hB_eq] at hrec
      refine kValid_congr hrec (fun t => ?_)
      simp only [List.length_cons]
      rw [Finset.sum_range_succ']
      simp only [Nat.add_zero]
      have hsum_eq :
          (∑ k_1 ∈ Finset.range csRest.length,
            (-1 : ℤ) ^ (i + 1 + k_1 - 1) * (r : ℤ) * fP (k_1 + 1) t * fC (k_1 + 1) t) =
          ∑ x ∈ Finset.range csRest.length,
            (-1 : ℤ) ^ (i + (x + 1) - 1) * (r : ℤ) * fP (x + 1) t * fC (x + 1) t := by
        refine Finset.sum_congr rfl fun x _ => ?_
        have : i + 1 + x = i + (x + 1) := by omega
        rw [this]
      rw [hsum_eq]
      ring

/-- **Soundness of `checkKCertFast`**:
if `verifyKPowerSums baseD scaleP Ps = true` (with `1 ≤ baseD`) and
`checkKCertFast Ps scaleP r jWit wantNeg scaleC = true`, then for **every** dimension `m > jWit`
and **every** degree `D ≥ baseD`, there is **no** `UlrichHypersurfaceChernData m D r`. -/
theorem checkKCertFast_sound {baseD scaleP r jWit scaleC : ℕ} {wantNeg : Bool} {Ps : List KPoly}
    (hbase : 1 ≤ baseD)
    (hPs : verifyKPowerSums baseD scaleP Ps = true)
    (hcert : checkKCertFast Ps scaleP r jWit wantNeg scaleC = true) :
    ∀ {m D : ℕ}, jWit < m → baseD ≤ D → IsEmpty (UlrichHypersurfaceChernData m D r) := by
  rcases verifyKPowerSums_sound hPs with ⟨hscP_pos, hPs_len, hPs_spec⟩
  unfold checkKCertFast at hcert
  cases hstep_opt : checkKStepC Ps.tail scaleP r jWit 1 [(scaleC, 0)] with
  | none => simp only [hstep_opt, Bool.and_false] at hcert; nomatch hcert
  | some cFinal =>
    simp only [hstep_opt, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcert
    rcases hcert with ⟨⟨⟨⟨⟨⟨hr_pos, hr256⟩, hj_pos⟩, hj_lt_Ps⟩, hscC_pos⟩, hscC_lt⟩, hmode, hsign⟩
    have hstep_sound :
        ∀ (rem k : ℕ) (revCs : List KPoly),
          k = revCs.length →
          1 ≤ k →
          k + rem = jWit + 1 →
          (∀ idx < revCs.length, ∃ c fc,
            revCs[idx]? = some c ∧
            KValid (2 * (k - 1 - idx) + 1) kCBound c fc ∧
            ∀ t : ℤ, (fc t : ℚ) =
              (scaleC : ℚ) * ulrichChern (r : ℚ) ((baseD : ℚ) + (t : ℚ)) (k - 1 - idx)) →
          checkKStepC Ps.tail scaleP r rem k revCs = some cFinal →
          ∃ fFinal, KValid (2 * jWit + 1) kCBound cFinal fFinal ∧
            ∀ t : ℤ, (fFinal t : ℚ) =
              (scaleC : ℚ) * ulrichChern (r : ℚ) ((baseD : ℚ) + (t : ℚ)) jWit := by
      intro rem
      induction rem with
      | zero =>
        intro k revCs hk_len _ hk_sum hrev hgo
        simp only [checkKStepC] at hgo
        rcases hrev 0 (by omega) with ⟨c0, fc0, hc0, hcv0, hfev0⟩
        rw [List.head?_eq_getElem?] at hgo
        have hcf : c0 = cFinal := Option.some.inj (hc0.symm.trans hgo)
        subst hcf
        have hidx : k - 1 - 0 = jWit := by omega
        rw [hidx] at hcv0 hfev0
        exact ⟨fc0, hcv0, hfev0⟩
      | succ rem' ih =>
        intro k revCs hk_len hk1 hk_sum hrev hgo
        simp only [checkKStepC] at hgo
        have hk47 : k ≤ 47 := by omega
        classical
        let fP : ℕ → ℤ → ℤ := fun idx =>
          if h : idx + 1 < Ps.length then
            Classical.choose (Classical.choose_spec (hPs_spec (idx + 1) h))
          else fun _ => 0
        let fC : ℕ → ℤ → ℤ := fun idx =>
          if h : idx < revCs.length then
            Classical.choose (Classical.choose_spec (hrev idx h))
          else fun _ => 0
        have hconv := kConvLoop_sound hr256 hk47 1 Ps.tail revCs (0, 0) (fun _ => 0) 0 fP fC
          le_rfl (by omega)
          (by simp [List.length_tail]; omega)
          (kValid_zero (2 * k + 1) 0)
          (fun idx hidx => by
            have h1 : idx + 1 < Ps.length := by omega
            dsimp [fP]
            simp only [h1, ↓reduceDIte]
            have hspec := Classical.choose_spec (Classical.choose_spec (hPs_spec (idx + 1) h1))
            refine ⟨Classical.choose (hPs_spec (idx + 1) h1), ?_, ?_⟩
            · rw [List.getElem?_tail]; exact hspec.1
            · have : idx + 1 + 1 = 1 + idx + 1 := by omega
              rw [← this]; exact hspec.2.1)
          (fun idx hidx => by
            dsimp [fC]
            simp only [hidx, ↓reduceDIte]
            have hspec := Classical.choose_spec (Classical.choose_spec (hrev idx hidx))
            refine ⟨Classical.choose (hrev idx hidx), hspec.1, ?_⟩
            have : 2 * (k - 1 - idx) + 1 = 2 * (k - (1 + idx)) + 1 := by omega
            rw [← this]; exact hspec.2.1)
        cases hnorm : kNormExactDivWith kCBound (k * scaleP)
            (2 * k + 1) (kConvLoop r 1 Ps.tail revCs (0, 0)) with
        | none => simp only [hnorm] at hgo; nomatch hgo
        | some ck =>
          simp only [hnorm] at hgo
          have hB_lt : 0 + revCs.length * kConvStepBudget < kBase := by
            rw [zero_add]
            exact Nat.lt_of_le_of_lt
              (Nat.mul_le_mul_right _ (by omega : revCs.length ≤ 48))
              conv_budget_lt_kBase
          rcases kNormExactDivWith_sound hB_lt hconv hnorm with ⟨fk, hfkv, hfk_eq⟩
          have hfk_eval : ∀ t : ℤ, (fk t : ℚ) =
              (scaleC : ℚ) * ulrichChern (r : ℚ) ((baseD : ℚ) + (t : ℚ)) k := by
            intro t
            have hQ : (((k * scaleP : ℕ) : ℤ) * fk t : ℚ) =
                ((0 + ∑ idx ∈ Finset.range revCs.length,
                  (-1 : ℤ) ^ (1 + idx - 1) * (r : ℤ) * fP idx t * fC idx t : ℤ) : ℚ) := by
              exact_mod_cast hfk_eq t
            push_cast at hQ
            rw [zero_add, ← hk_len] at hQ
            have hmul_c := congr_arg ((scaleP : ℚ) * (scaleC : ℚ) * ·)
              (ulrichChern_mul_index (r : ℚ) ((baseD : ℚ) + (t : ℚ)) (by omega : k ≠ 0))
            have hsum_eq :
                (∑ x ∈ Finset.range k,
                  (-1 : ℚ) ^ (1 + x - 1) * (r : ℚ) * (fP x t : ℚ) * (fC x t : ℚ)) =
                (scaleP : ℚ) * (scaleC : ℚ) *
                  ((r : ℚ) * ∑ i ∈ Finset.Icc 1 k,
                    (-1 : ℚ) ^ (i - 1) *
                      ulrichPowerSum ((baseD : ℚ) + (t : ℚ)) i *
                      ulrichChern (r : ℚ) ((baseD : ℚ) + (t : ℚ)) (k - i)) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_bij (fun x _ => x + 1) ?_ ?_ ?_ ?_
              · intro x hx
                have hxl : x < k := Finset.mem_range.mp hx
                exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
              · intro x₁ _ x₂ _ h; omega
              · intro i hi
                rcases Finset.mem_Icc.mp hi with ⟨_, _⟩
                exact ⟨i - 1, Finset.mem_range.mpr (by omega), by omega⟩
              · intro x hx
                have hxl : x < k := Finset.mem_range.mp hx
                have h1 : x + 1 < Ps.length := by omega
                have h2 : x < revCs.length := by omega
                have hfP_x : (fP x t : ℚ) =
                    (scaleP : ℚ) * ulrichPowerSum ((baseD : ℚ) + (t : ℚ)) (x + 1) := by
                  dsimp [fP]; simp only [h1, ↓reduceDIte]
                  exact (Classical.choose_spec (Classical.choose_spec (hPs_spec (x + 1) h1))).2.2 t
                have hfC_x : (fC x t : ℚ) =
                    (scaleC : ℚ) * ulrichChern (r : ℚ) ((baseD : ℚ) + (t : ℚ)) (k - 1 - x) := by
                  dsimp [fC]; simp only [h2, ↓reduceDIte]
                  exact (Classical.choose_spec (Classical.choose_spec (hrev x h2))).2.2 t
                rw [hfP_x, hfC_x]
                have hsub1 : 1 + x - 1 = x + 1 - 1 := by omega
                have hsub2 : k - 1 - x = k - (x + 1) := by omega
                rw [hsub1, hsub2]
                ring
            rw [hsum_eq, ← hmul_c] at hQ
            have hks_ne : (k : ℚ) * (scaleP : ℚ) ≠ 0 := by positivity
            exact mul_left_cancel₀ hks_ne (by linarith)
          refine ih (k + 1) (ck :: revCs) (by simp [hk_len]) (by omega) (by omega)
            (fun idx hidx => ?_) hgo
          cases idx with
          | zero =>
            exact ⟨ck, fk, by simp, by simpa using hfkv, by simpa using hfk_eval⟩
          | succ idx' =>
            simp only [List.length_cons, Nat.add_lt_add_iff_right] at hidx
            rcases hrev idx' hidx with ⟨c', fc', hc', hcv', hfev'⟩
            have hsub_eq : k + 1 - 1 - (idx' + 1) = k - 1 - idx' := by omega
            refine ⟨c', fc', by simpa using hc', ?_, ?_⟩
            · rw [hsub_eq]; exact hcv'
            · rw [hsub_eq]; exact hfev'
    rcases hstep_sound jWit 1 [(scaleC, 0)] rfl le_rfl (by omega)
      (fun idx hidx => by
        have h0 : idx = 0 := by simpa using hidx
        subst h0
        refine ⟨(scaleC, 0), fun _ => (scaleC : ℤ), by simp,
          kValid_const 1 kCBound scaleC le_rfl (le_of_lt hscC_lt), fun t => ?_⟩
        simp [ulrichChern_zero])
      hstep_opt with ⟨fFinal, hfFinal_v, hfFinal_eval⟩
    intro m D hjm hD
    refine ⟨fun d => ?_⟩
    set tNat : ℕ := D - baseD
    have hD_eq : ((baseD : ℚ) + ((tNat : ℤ) : ℚ)) = (D : ℚ) := by
      push_cast
      have : baseD + tNat = D := by omega
      exact_mod_cast this
    have ht_nn : (0 : ℤ) ≤ (tNat : ℤ) := Nat.cast_nonneg tNat
    have hstrict := kStrictSign_sound kCBound_lt_kBase hfFinal_v hsign ht_nn
    have hev := hfFinal_eval (tNat : ℤ)
    rw [hD_eq] at hev
    have hD1 : 1 ≤ D := le_trans hbase hD
    have hscC_q : (0 : ℚ) < (scaleC : ℚ) := Nat.cast_pos.mpr hscC_pos
    cases wantNeg
    · simp only [false_or, Bool.false_eq_true, ↓reduceIte] at hmode hstrict
      have hposQ : (0 : ℚ) < (fFinal (tNat : ℤ) : ℚ) := by exact_mod_cast hstrict
      rw [hev] at hposQ
      have hgamma_eq := d.gamma_eq_ulrichChern hD1 jWit hjm
      have hgamma0 := d.gamma_eq_zero_of_gt_rank jWit hmode (Nat.le_of_lt hjm)
      rw [hgamma0] at hgamma_eq
      rw [← hgamma_eq, mul_zero] at hposQ
      exact lt_irrefl _ hposQ
    · simp only [↓reduceIte] at hstrict
      have hnegQ : (fFinal (tNat : ℤ) : ℚ) < 0 := by exact_mod_cast hstrict
      rw [hev] at hnegQ
      have hnn := d.ulrichChern_nonneg_of_lt hD1 hjm
      have hprod_nn : (0 : ℚ) ≤ (scaleC : ℚ) * ulrichChern (r : ℚ) (D : ℚ) jWit :=
        mul_nonneg (le_of_lt hscC_q) hnn
      linarith

theorem checkBatch_sound {baseD scaleP : ℕ} {Ps : List KPoly} {batch : List (ℕ × ℕ × Bool × ℕ)}
    (hbase : 1 ≤ baseD)
    (hPs : verifyKPowerSums baseD scaleP Ps = true)
    (hbatch : checkBatch Ps scaleP batch = true) :
    ∀ x ∈ batch, ∀ {m D : ℕ}, x.2.1 < m → baseD ≤ D →
      IsEmpty (UlrichHypersurfaceChernData m D x.1) := by
  induction batch with
  | nil => intro x hx; simp at hx
  | cons x xs ih =>
    simp only [checkBatch] at hbatch
    split_ifs at hbatch with hx_ok
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hrest
    · exact checkKCertFast_sound hbase hPs hx_ok
    · exact ih hbatch y hrest

/-! ## Scalar Fixed-Degree Engine (`SInt`) with Integral Chow Divisibility -/

open TruthMines.KernelFixedPoint TruthMines.Core.Verification.SignedKernel

@[inline] def sIsZero (a : SInt) : Bool :=
  Nat.beq a.mag 0

@[inline] def sIsNeg (a : SInt) : Bool :=
  a.neg && !(Nat.beq a.mag 0)

def sExactDivNat? (a : SInt) (d : Nat) : Option SInt :=
  if Nat.beq (Nat.mod a.mag d) 0 then
    withStrictSInt ⟨a.neg, Nat.div a.mag d⟩ some
  else
    none

@[simp] private theorem sZero_toInt : sZero.toInt = 0 := by
  have h : ((sZero.toInt : ℤ) : ℝ) = ((0 : ℤ) : ℝ) := by simp [cast_sInt_toInt]
  exact_mod_cast h

@[simp] private theorem sOfNat_toInt (n : Nat) : (sOfNat n).toInt = (n : ℤ) := by
  have h : (((sOfNat n).toInt : ℤ) : ℝ) = ((n : ℤ) : ℝ) := by simp [cast_sInt_toInt]
  exact_mod_cast h

@[simp] private theorem sAdd_toInt (a b : SInt) : (sAdd a b).toInt = a.toInt + b.toInt := by
  have h : (((sAdd a b).toInt : ℤ) : ℝ) = ((a.toInt + b.toInt : ℤ) : ℝ) := by
    push_cast; simp [cast_sInt_toInt, sAdd_toReal]
  exact_mod_cast h

@[simp] private theorem sMul_toInt (a b : SInt) : (sMul a b).toInt = a.toInt * b.toInt := by
  have h : (((sMul a b).toInt : ℤ) : ℝ) = ((a.toInt * b.toInt : ℤ) : ℝ) := by
    push_cast; simp [cast_sInt_toInt, sMul_toReal]
  exact_mod_cast h

@[simp] private theorem sMulNat_toInt (a : SInt) (n : Nat) :
    (sMulNat a n).toInt = a.toInt * (n : ℤ) := by
  have h : (((sMulNat a n).toInt : ℤ) : ℝ) = ((a.toInt * (n : ℤ) : ℤ) : ℝ) := by
    push_cast; simp [cast_sInt_toInt, sMulNat_toReal]
  exact_mod_cast h

@[simp] private theorem sInt_toInt_natAbs (a : SInt) : a.toInt.natAbs = a.mag := by
  rcases a with ⟨sa, na⟩
  cases sa <;> simp [SInt.toInt]

private theorem sIsZero_iff (a : SInt) : sIsZero a = true ↔ a.toInt = 0 := by
  rcases a with ⟨sa, na⟩
  cases sa <;> simp [sIsZero, SInt.toInt]

private theorem sIsNeg_iff (a : SInt) : sIsNeg a = true ↔ a.toInt < 0 := by
  rcases a with ⟨sa, na⟩
  cases sa
  · simp [sIsNeg, SInt.toInt]
  · simp only [sIsNeg, SInt.toInt, Bool.true_and, Bool.not_eq_true', nat_beq_def,
      beq_eq_false_iff_ne, ↓reduceIte]
    omega

private theorem sExactDivNat?_some {a q : SInt} {d : Nat} (h : sExactDivNat? a d = some q) :
    a.toInt = (d : ℤ) * q.toInt := by
  have hmod : a.mag % d = 0 := by
    by_contra hne
    simp [sExactDivNat?, nat_beq_def, nat_mod_def, hne] at h
  have hq : ⟨a.neg, a.mag / d⟩ = q := by
    simpa [sExactDivNat?, nat_beq_def, nat_mod_def, nat_div_def, hmod, withStrictSInt_eq] using h
  subst hq
  have hdiv : d * (a.mag / d) = a.mag := by
    have hdm := Nat.div_add_mod a.mag d
    omega
  rcases a with ⟨sa, na⟩
  dsimp at hdiv ⊢
  cases sa
  · simp only [SInt.toInt, Bool.false_eq_true, ↓reduceIte]
    exact_mod_cast hdiv.symm
  · simp only [SInt.toInt, ↓reduceIte]
    have hz : (d : ℤ) * ((na / d : Nat) : ℤ) = (na : ℤ) := by exact_mod_cast hdiv
    linarith

def scalarVerifySumLoop (D j : ℕ) : ℕ → List ℕ → List SInt → SInt → SInt
  | _, _, [], acc => acc
  | i, c :: cs, p :: ps, acc =>
      let e := j - i
      let nd : SInt := ⟨e % 2 == 1, D ^ e⟩
      let term : SInt := sMulNat (sMul nd p) c
      scalarVerifySumLoop D j (i + 1) cs ps (sAdd acc term)
  | _, [], _ :: _, acc => acc

def verifyScalarPowerSumsAux (D scaleP : ℕ) (Ps : List SInt) : ℕ → List SInt → Bool
  | _, [] => true
  | j, _ :: rest =>
      let row := pascalRow (j + 1)
      let init : SInt := ⟨j % 2 == 0, scaleP⟩
      let diff := scalarVerifySumLoop D j 0 row (Ps.take (j + 1)) init
      sIsZero diff && verifyScalarPowerSumsAux D scaleP Ps (j + 1) rest

def verifyScalarPowerSums (D scaleP : ℕ) (Ps : List SInt) : Bool :=
  !Ps.isEmpty && decide (0 < scaleP) && verifyScalarPowerSumsAux D scaleP Ps 0 Ps

private theorem scalarVerifySumLoop_eval (D j : ℕ) :
    ∀ (i : ℕ) (cs : List ℕ) (ps : List SInt) (acc : SInt),
      (∀ idx < ps.length, cs[idx]? = some (Nat.choose (j + 1) (i + idx))) →
      SInt.toInt (scalarVerifySumLoop D j i cs ps acc) =
        SInt.toInt acc +
          ∑ idx ∈ Finset.range ps.length,
            (Nat.choose (j + 1) (i + idx) : ℤ) * (-(D : ℤ)) ^ (j - (i + idx)) *
              SInt.toInt (ps[idx]?.getD sZero) := by
  intro i cs ps
  induction ps generalizing i cs with
  | nil => intro acc _; simp [scalarVerifySumLoop]
  | cons p psRest ih =>
    intro acc hCs
    cases cs with
    | nil =>
      exfalso; have := hCs 0 (by simp); simp at this
    | cons c csRest =>
      simp only [scalarVerifySumLoop]
      rw [ih (i + 1) csRest _ (fun idx hidx => by
        have := hCs (idx + 1) (by simp; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 idx] using this)]
      rw [sAdd_toInt]
      have hc_eq : c = Nat.choose (j + 1) i := by
        have := hCs 0 (by simp); simpa using this
      have hnd_val : SInt.toInt ⟨(j - i) % 2 == 1, D ^ (j - i)⟩ = (-(D : ℤ)) ^ (j - i) := by
        set e := j - i
        rcases Nat.mod_two_eq_zero_or_one e with he0 | he1
        · obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero he0
          have hbeq : (e % 2 == 1) = false := by simp [he0]
          have hpow : (-(D : ℤ)) ^ e = ((D ^ e : ℕ) : ℤ) := by
            rw [hq, pow_mul, neg_sq]; push_cast; ring
          simp [SInt.toInt, hbeq, hpow]
        · have hbeq : (e % 2 == 1) = true := by simp [he1]
          have hodd : e = 2 * (e / 2) + 1 := by omega
          have hpow : (-(D : ℤ)) ^ e = -((D ^ e : ℕ) : ℤ) := by
            conv_lhs => rw [hodd, pow_add, pow_mul, neg_sq, pow_one]
            conv_rhs => rw [hodd]
            push_cast; ring
          simp [SInt.toInt, hbeq, hpow]
      have hterm_val :
          SInt.toInt (sMulNat (sMul ⟨(j - i) % 2 == 1, D ^ (j - i)⟩ p) c) =
          (Nat.choose (j + 1) i : ℤ) * (-(D : ℤ)) ^ (j - i) * SInt.toInt p := by
        rw [sMulNat_toInt, sMul_toInt, hc_eq, hnd_val]
        ring
      simp only [List.length_cons]
      rw [hterm_val, Finset.sum_range_succ']
      simp only [Nat.add_zero, List.getElem?_cons_zero, Option.getD_some]
      have hsum_eq :
          (∑ k ∈ Finset.range psRest.length,
            (Nat.choose (j + 1) (i + 1 + k) : ℤ) * (-(D : ℤ)) ^ (j - (i + 1 + k)) *
              SInt.toInt (psRest[k]?.getD sZero)) =
          ∑ x ∈ Finset.range psRest.length,
            (Nat.choose (j + 1) (i + (x + 1)) : ℤ) * (-(D : ℤ)) ^ (j - (i + (x + 1))) *
              SInt.toInt ((p :: psRest)[x + 1]?.getD sZero) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        have : i + 1 + x = i + (x + 1) := by omega
        rw [this, List.getElem?_cons_succ]
      rw [hsum_eq]
      ring

theorem verifyScalarPowerSums_sound {D scaleP : ℕ} {Ps : List SInt}
    (hok : verifyScalarPowerSums D scaleP Ps = true) :
    0 < scaleP ∧
      ∀ j < Ps.length, ∃ pj, Ps[j]? = some pj ∧
        (SInt.toInt pj : ℚ) = (scaleP : ℚ) * ulrichPowerSum (D : ℚ) j := by
  unfold verifyScalarPowerSums at hok
  cases hne : Ps.isEmpty with
  | true => simp [hne] at hok
  | false =>
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨hsc_pos, haux⟩
    refine ⟨hsc_pos, ?_⟩
    have hall_rec : ∀ (j : ℕ) (rem : List SInt),
        Ps = Ps.take j ++ rem →
        verifyScalarPowerSumsAux D scaleP Ps j rem = true →
        ∀ m, j ≤ m → m < Ps.length →
          ∑ i ∈ Finset.range (m + 1),
            (Nat.choose (m + 1) i : ℤ) * (-(D : ℤ)) ^ (m - i) *
              SInt.toInt (Ps[i]?.getD sZero) = (-1 : ℤ) ^ m * (scaleP : ℤ) := by
      intro j rem
      induction rem generalizing j with
      | nil =>
        intro hsplit _ m hjm hmlt
        have htake : Ps.take j = Ps := by conv_rhs => rw [hsplit, List.append_nil]
        have := congr_arg List.length htake
        simp [List.length_take] at this
        omega
      | cons pj rest ih =>
        intro hsplit hrem m hjm hmlt
        have hj_lt : j < Ps.length := by
          by_contra hge
          have htake : Ps.take j = Ps := List.take_of_length_le (by omega)
          rw [htake] at hsplit
          have := congr_arg List.length hsplit
          simp at this
        simp only [verifyScalarPowerSumsAux, Bool.and_eq_true] at hrem
        rcases hrem with ⟨hdiff0, hrest_ok⟩
        by_cases hmj : m = j
        · subst hmj
          have htake_len : (Ps.take (m + 1)).length = m + 1 := by
            simp [List.length_take, Nat.min_eq_left (by omega : m + 1 ≤ Ps.length)]
          have heval := scalarVerifySumLoop_eval D m 0 (pascalRow (m + 1)) (Ps.take (m + 1))
            ⟨m % 2 == 0, scaleP⟩
            (fun idx hidx => by
              rw [htake_len] at hidx
              have hidx' : idx < m + 1 + 1 := Nat.lt_succ_of_lt hidx
              rw [pascalRow_eq_map_choose (m + 1), List.getElem?_map,
                List.getElem?_range hidx']
              simp)
          have hzero : SInt.toInt (scalarVerifySumLoop D m 0 (pascalRow (m + 1))
              (Ps.take (m + 1)) ⟨m % 2 == 0, scaleP⟩) = 0 :=
            (sIsZero_iff _).mp hdiff0
          rw [hzero, htake_len] at heval
          have hinit_val : SInt.toInt ⟨m % 2 == 0, scaleP⟩ = -((-1 : ℤ) ^ m * (scaleP : ℤ)) := by
            rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
            · obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hm0
              have hbeq : (m % 2 == 0) = true := by simp [hm0]
              have hpow : (-1 : ℤ) ^ m = 1 := by rw [hq, pow_mul]; norm_num
              simp [SInt.toInt, hbeq, hpow]
            · have hbeq : (m % 2 == 0) = false := by simp [hm1]
              have hodd : m = 2 * (m / 2) + 1 := by omega
              have hpow : (-1 : ℤ) ^ m = -1 := by rw [hodd, pow_add, pow_mul]; norm_num
              simp [SInt.toInt, hbeq, hpow]
          rw [hinit_val] at heval
          have hsum_take :
              (∑ idx ∈ Finset.range (m + 1),
                (Nat.choose (m + 1) (0 + idx) : ℤ) * (-(D : ℤ)) ^ (m - (0 + idx)) *
                  SInt.toInt ((Ps.take (m + 1))[idx]?.getD sZero)) =
              ∑ idx ∈ Finset.range (m + 1),
                (Nat.choose (m + 1) idx : ℤ) * (-(D : ℤ)) ^ (m - idx) *
                  SInt.toInt (Ps[idx]?.getD sZero) := by
            refine Finset.sum_congr rfl fun idx hidx => ?_
            have hlt : idx < m + 1 := Finset.mem_range.mp hidx
            simp [List.getElem?_take_of_lt hlt]
          rw [hsum_take] at heval
          linarith
        · have hpj_get : Ps[j]? = some pj := by
            conv_lhs => rw [hsplit]
            rw [List.getElem?_append_right (by simp [List.length_take, Nat.le_of_lt hj_lt])]
            simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hj_lt)]
          have hsplit' : Ps = Ps.take (j + 1) ++ rest := by
            rw [List.take_succ_eq_append_getElem hj_lt]
            have hget : Ps[j]'hj_lt = pj := Option.some.inj (List.getElem?_eq_getElem hj_lt ▸ hpj_get)
            rw [hget, List.append_assoc]
            simpa using hsplit
          exact ih (j + 1) hsplit' hrest_ok m (by omega) hmlt
    have heval_all : ∀ j < Ps.length,
        (SInt.toInt (Ps[j]?.getD sZero) : ℚ) = (scaleP : ℚ) * ulrichPowerSum (D : ℚ) j := by
      intro j
      induction j using Nat.strong_induction_on with
      | h j ihj =>
        intro hj
        have hrecZ := hall_rec 0 Ps (by simp) haux j (Nat.zero_le _) hj
        have hrecQ : ((∑ i ∈ Finset.range (j + 1),
            (Nat.choose (j + 1) i : ℤ) * (-(D : ℤ)) ^ (j - i) *
              SInt.toInt (Ps[i]?.getD sZero) : ℤ) : ℚ) =
            (((-1 : ℤ) ^ j * (scaleP : ℤ) : ℤ) : ℚ) := by
          exact_mod_cast hrecZ
        push_cast at hrecQ
        have hfull := congr_arg ((scaleP : ℚ) * ·) (ulrichPowerSum_full_sum (D : ℚ) j)
        rw [Finset.mul_sum] at hfull
        rw [Finset.sum_range_succ] at hrecQ hfull
        have hprev_eq :
            (∑ x ∈ Finset.range j,
              (Nat.choose (j + 1) x : ℚ) * (-(D : ℚ)) ^ (j - x) *
                (SInt.toInt (Ps[x]?.getD sZero) : ℚ)) =
            ∑ x ∈ Finset.range j,
              (scaleP : ℚ) * ((Nat.choose (j + 1) x : ℚ) * (-(D : ℚ)) ^ (j - x) *
                ulrichPowerSum (D : ℚ) x) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hxl : x < j := Finset.mem_range.mp hx
          rw [ihj x hxl (by omega)]
          ring
        rw [hprev_eq] at hrecQ
        simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_succ_self_right,
          Nat.cast_add, Nat.cast_one] at hrecQ hfull
        have hdiff : ((j : ℚ) + 1) * (SInt.toInt (Ps[j]?.getD sZero) : ℚ) =
            ((j : ℚ) + 1) * ((scaleP : ℚ) * ulrichPowerSum (D : ℚ) j) := by linarith
        have hj1_ne : ((j : ℚ) + 1) ≠ 0 := by positivity
        exact mul_left_cancel₀ hj1_ne hdiff
    intro j hj
    refine ⟨Ps[j]'hj, List.getElem?_eq_getElem hj, ?_⟩
    have := heval_all j hj
    simpa [List.getElem?_eq_getElem hj] using this

def scalarConvLoop (r : ℕ) : ℕ → List SInt → List SInt → SInt → SInt
  | _, [], _, acc => acc
  | _, _, [], acc => acc
  | i, p :: ps, c :: cs, acc =>
      let prod := sMul p c
      let flip := (i % 2 == 0)
      let term : SInt := ⟨xor prod.neg flip, r * prod.mag⟩
      scalarConvLoop r (i + 1) ps cs (sAdd acc term)

def checkScalarStepC (PsTail : List SInt) (scaleP r : ℕ) : ℕ → ℕ → List SInt → Option SInt
  | 0, _, revCs => revCs.head?
  | rem + 1, k, revCs =>
      let raw := scalarConvLoop r 1 PsTail revCs sZero
      match sExactDivNat? raw (k * scaleP) with
      | some q => checkScalarStepC PsTail scaleP r rem (k + 1) (q :: revCs)
      | none => none

def checkScalarCert (D : ℕ) (Ps : List SInt) (scaleP r jWit scaleC : ℕ) : Bool :=
  decide (0 < jWit) &&
  decide (jWit < Ps.length) &&
  decide (0 < scaleC) &&
  match checkScalarStepC Ps.tail scaleP r jWit 1 [sOfNat scaleC] with
  | some cFinal =>
      sIsNeg cFinal ||
      (decide (r < jWit) && !sIsZero cFinal) ||
      ((D * cFinal.mag) % scaleC != 0)
  | none => false

def checkScalarBatch (D : ℕ) (Ps : List SInt) (scaleP : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | x :: xs =>
      if checkScalarCert D Ps scaleP x.1 x.2.1 x.2.2 then
        checkScalarBatch D Ps scaleP xs
      else false

private theorem scalarConvLoop_eval (r : ℕ) :
    ∀ (i : ℕ) (ps cs : List SInt) (acc : SInt),
      1 ≤ i →
      cs.length ≤ ps.length →
      SInt.toInt (scalarConvLoop r i ps cs acc) =
        SInt.toInt acc +
          ∑ idx ∈ Finset.range cs.length,
            (-1 : ℤ) ^ (i + idx - 1) * (r : ℤ) *
              SInt.toInt (ps[idx]?.getD sZero) * SInt.toInt (cs[idx]?.getD sZero) := by
  intro i ps cs
  induction cs generalizing i ps with
  | nil => intro acc _ _; cases ps <;> simp [scalarConvLoop]
  | cons c csRest ih =>
    cases ps with
    | nil => intro acc _ hlen; simp at hlen
    | cons p psRest =>
      intro acc hi1 hlen
      simp only [scalarConvLoop]
      rw [ih (i + 1) psRest _ (by omega) (by simp at hlen; omega), sAdd_toInt]
      set pr := sMul p c
      have hterm : SInt.toInt ⟨xor pr.neg (i % 2 == 0), r * pr.mag⟩ =
          (-1 : ℤ) ^ (i - 1) * (r : ℤ) * SInt.toInt p * SInt.toInt c := by
        have hflip : SInt.toInt ⟨xor pr.neg (i % 2 == 0), r * pr.mag⟩ =
            (if (i % 2 == 0) = true then -(r : ℤ) else (r : ℤ)) * SInt.toInt pr := by
          rcases pr with ⟨sp, np⟩
          cases sp <;> cases (i % 2 == 0) <;> simp [SInt.toInt]
        have hsign : (if (i % 2 == 0) = true then -(r : ℤ) else (r : ℤ)) =
            (-1 : ℤ) ^ (i - 1) * (r : ℤ) := by
          rcases Nat.mod_two_eq_zero_or_one i with hi0 | hi1_m
          · have hbeq : (i % 2 == 0) = true := by simp [hi0]
            have hodd : i - 1 = 2 * ((i - 1) / 2) + 1 := by omega
            have hpow : (-1 : ℤ) ^ (i - 1) = -1 := by rw [hodd, pow_add, pow_mul]; norm_num
            simp [hbeq, hpow]
          · have hbeq : (i % 2 == 0) = false := by simp [hi1_m]
            have heven : i - 1 = 2 * ((i - 1) / 2) := by omega
            have hpow : (-1 : ℤ) ^ (i - 1) = 1 := by rw [heven, pow_mul]; norm_num
            simp [hbeq, hpow]
        rw [hflip, hsign, sMul_toInt]
        ring
      simp only [List.length_cons]
      rw [hterm, Finset.sum_range_succ']
      simp only [Nat.add_zero, List.getElem?_cons_zero, Option.getD_some]
      have hsum_eq :
          (∑ k ∈ Finset.range csRest.length,
            (-1 : ℤ) ^ (i + 1 + k - 1) * (r : ℤ) *
              SInt.toInt (psRest[k]?.getD sZero) * SInt.toInt (csRest[k]?.getD sZero)) =
          ∑ x ∈ Finset.range csRest.length,
            (-1 : ℤ) ^ (i + (x + 1) - 1) * (r : ℤ) *
              SInt.toInt ((p :: psRest)[x + 1]?.getD sZero) *
              SInt.toInt ((c :: csRest)[x + 1]?.getD sZero) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        have : i + 1 + x = i + (x + 1) := by omega
        rw [this, List.getElem?_cons_succ, List.getElem?_cons_succ]
      rw [hsum_eq]
      ring

/-- **Soundness of `checkScalarCert`**:
if `verifyScalarPowerSums D scaleP Ps = true` (with `1 ≤ D`) and
`checkScalarCert D Ps scaleP r jWit scaleC = true`, then for every dimension `m > jWit`,
there is **no** `IntegralUlrichHypersurfaceChernData m D r`. -/
theorem checkScalarCert_sound {D scaleP r jWit scaleC : ℕ} {Ps : List SInt}
    (hD : 1 ≤ D)
    (hPs : verifyScalarPowerSums D scaleP Ps = true)
    (hcert : checkScalarCert D Ps scaleP r jWit scaleC = true) :
    ∀ {m : ℕ}, jWit < m → IsEmpty (IntegralUlrichHypersurfaceChernData m D r) := by
  rcases verifyScalarPowerSums_sound hPs with ⟨hscP_pos, hPs_spec⟩
  unfold checkScalarCert at hcert
  cases hstep_opt : checkScalarStepC Ps.tail scaleP r jWit 1 [sOfNat scaleC] with
  | none => simp only [hstep_opt, Bool.and_false] at hcert; nomatch hcert
  | some cFinal =>
    simp only [hstep_opt, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      bne_iff_ne] at hcert
    rcases hcert with ⟨⟨⟨hj_pos, hj_lt_Ps⟩, hscC_pos⟩, hobs⟩
    have hstep_sound :
        ∀ (rem k : ℕ) (revCs : List SInt),
          k = revCs.length →
          1 ≤ k →
          k + rem = jWit + 1 →
          (∀ idx < revCs.length,
            (SInt.toInt (revCs[idx]?.getD sZero) : ℚ) =
              (scaleC : ℚ) * ulrichChern (r : ℚ) (D : ℚ) (k - 1 - idx)) →
          checkScalarStepC Ps.tail scaleP r rem k revCs = some cFinal →
          (SInt.toInt cFinal : ℚ) = (scaleC : ℚ) * ulrichChern (r : ℚ) (D : ℚ) jWit := by
      intro rem
      induction rem with
      | zero =>
        intro k revCs hk_len _ hk_sum hrev hgo
        simp only [checkScalarStepC] at hgo
        rw [List.head?_eq_getElem?] at hgo
        have hget : revCs[0]?.getD sZero = cFinal := by simp [hgo]
        have h0 := hrev 0 (by omega)
        rw [hget, show k - 1 - 0 = jWit by omega] at h0
        exact h0
      | succ rem' ih =>
        intro k revCs hk_len hk1 hk_sum hrev hgo
        simp only [checkScalarStepC] at hgo
        set raw := scalarConvLoop r 1 Ps.tail revCs sZero
        set denom := k * scaleP
        cases hdiv : sExactDivNat? raw denom with
        | none => simp [hdiv] at hgo
        | some q =>
          simp only [hdiv] at hgo
          have hdivZ : (denom : ℤ) * SInt.toInt q = SInt.toInt raw :=
            (sExactDivNat?_some hdiv).symm
          have hconv := scalarConvLoop_eval r 1 Ps.tail revCs sZero le_rfl
            (by simp [List.length_tail]; omega)
          change SInt.toInt raw = _ at hconv
          rw [sZero_toInt, zero_add] at hconv
          have hQ : ((denom : ℚ) * (SInt.toInt q : ℚ)) =
              ((∑ idx ∈ Finset.range revCs.length,
                (-1 : ℤ) ^ (1 + idx - 1) * (r : ℤ) *
                  SInt.toInt (Ps.tail[idx]?.getD sZero) *
                  SInt.toInt (revCs[idx]?.getD sZero) : ℤ) : ℚ) := by
            have hz : (denom : ℤ) * SInt.toInt q = _ := hdivZ.trans hconv
            exact_mod_cast hz
          push_cast at hQ
          rw [← hk_len] at hQ
          have hmul_c := congr_arg ((scaleP : ℚ) * (scaleC : ℚ) * ·)
            (ulrichChern_mul_index (r : ℚ) (D : ℚ) (by omega : k ≠ 0))
          have hsum_eq :
              (∑ x ∈ Finset.range k,
                (-1 : ℚ) ^ (1 + x - 1) * (r : ℚ) *
                  (SInt.toInt (Ps.tail[x]?.getD sZero) : ℚ) *
                  (SInt.toInt (revCs[x]?.getD sZero) : ℚ)) =
              (scaleP : ℚ) * (scaleC : ℚ) *
                ((r : ℚ) * ∑ i ∈ Finset.Icc 1 k,
                  (-1 : ℚ) ^ (i - 1) * ulrichPowerSum (D : ℚ) i *
                    ulrichChern (r : ℚ) (D : ℚ) (k - i)) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_bij (fun x _ => x + 1) ?_ ?_ ?_ ?_
            · intro x hx
              have hxl : x < k := Finset.mem_range.mp hx
              exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            · intro x₁ _ x₂ _ h; omega
            · intro i hi
              rcases Finset.mem_Icc.mp hi with ⟨_, _⟩
              exact ⟨i - 1, Finset.mem_range.mpr (by omega), by omega⟩
            · intro x hx
              have hxl : x < k := Finset.mem_range.mp hx
              have h1 : x + 1 < Ps.length := by omega
              rcases hPs_spec (x + 1) h1 with ⟨px, hpx, hpx_ev⟩
              have htail_get : Ps.tail[x]?.getD sZero = px := by
                rw [List.getElem?_tail, hpx]; rfl
              rw [htail_get, hpx_ev, hrev x (by omega)]
              have hsub1 : 1 + x - 1 = x + 1 - 1 := by omega
              have hsub2 : k - 1 - x = k - (x + 1) := by omega
              rw [hsub1, hsub2]
              ring
          rw [hsum_eq, ← hmul_c] at hQ
          have hdenom_eq : (denom : ℚ) = (k : ℚ) * (scaleP : ℚ) := by push_cast [denom]; ring
          rw [hdenom_eq] at hQ
          have hks_ne : (k : ℚ) * (scaleP : ℚ) ≠ 0 := by positivity
          have hck_ev : (SInt.toInt q : ℚ) =
              (scaleC : ℚ) * ulrichChern (r : ℚ) (D : ℚ) k :=
            mul_left_cancel₀ hks_ne (by linarith)
          refine ih (k + 1) (q :: revCs) (by simp [hk_len])
            (by omega) (by omega) (fun idx hidx => ?_) hgo
          cases idx with
          | zero => simpa using hck_ev
          | succ idx' =>
            simp only [List.length_cons, Nat.add_lt_add_iff_right] at hidx
            dsimp only [List.getElem?_cons_succ]
            have hsub : k - 1 - idx' = k + 1 - 1 - (idx' + 1) := by omega
            rw [← hsub]
            exact hrev idx' hidx
    have hcFinal_ev := hstep_sound jWit 1 [sOfNat scaleC] rfl le_rfl (by omega)
      (fun idx hidx => by
        have h0 : idx = 0 := by simpa using hidx
        subst h0
        simp [sOfNat_toInt, ulrichChern_zero])
      hstep_opt
    intro m hjm
    refine ⟨fun d => ?_⟩
    have hscC_q : (0 : ℚ) < (scaleC : ℚ) := Nat.cast_pos.mpr hscC_pos
    rcases hobs with (hneg_sign | ⟨hr_lt, hnz⟩) | hnot_dvd
    · have hnegZ : SInt.toInt cFinal < 0 := (sIsNeg_iff _).mp hneg_sign
      have hnegQ : (SInt.toInt cFinal : ℚ) < 0 := by exact_mod_cast hnegZ
      rw [hcFinal_ev] at hnegQ
      have hnn := d.toUlrichHypersurfaceChernData.ulrichChern_nonneg_of_lt hD hjm
      have hprod_nn : (0 : ℚ) ≤ (scaleC : ℚ) * ulrichChern (r : ℚ) (D : ℚ) jWit :=
        mul_nonneg (le_of_lt hscC_q) hnn
      linarith
    · have hneZ : SInt.toInt cFinal ≠ 0 := fun h0 => by
        rw [(sIsZero_iff _).mpr h0] at hnz
        simp at hnz
      have hneQ : (SInt.toInt cFinal : ℚ) ≠ 0 := by exact_mod_cast hneZ
      rw [hcFinal_ev] at hneQ
      have hgamma_eq := d.toUlrichHypersurfaceChernData.gamma_eq_ulrichChern hD jWit hjm
      have hgamma0 := d.toUlrichHypersurfaceChernData.gamma_eq_zero_of_gt_rank jWit hr_lt
        (Nat.le_of_lt hjm)
      rw [hgamma0] at hgamma_eq
      rw [← hgamma_eq, mul_zero] at hneQ
      exact hneQ rfl
    · rcases d.deg_mul_ulrichChern_int hD hjm with ⟨z, hz⟩
      have hmulQ : ((D : ℤ) * SInt.toInt cFinal : ℚ) = ((scaleC : ℤ) * z : ℚ) := by
        push_cast
        calc (D : ℚ) * (SInt.toInt cFinal : ℚ)
            = (scaleC : ℚ) * ((D : ℚ) * ulrichChern (r : ℚ) (D : ℚ) jWit) := by
                rw [hcFinal_ev]; ring
          _ = (scaleC : ℚ) * (z : ℚ) := by rw [hz]
      have hmulZ : (D : ℤ) * SInt.toInt cFinal = (scaleC : ℤ) * z := by exact_mod_cast hmulQ
      have habs := congr_arg Int.natAbs hmulZ
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast,
        sInt_toInt_natAbs] at habs
      have hdvd : scaleC ∣ D * cFinal.mag := ⟨z.natAbs, habs⟩
      exact hnot_dvd (Nat.mod_eq_zero_of_dvd hdvd)

theorem checkScalarBatch_sound {D scaleP : ℕ} {Ps : List SInt} {batch : List (ℕ × ℕ × ℕ)}
    (hD : 1 ≤ D)
    (hPs : verifyScalarPowerSums D scaleP Ps = true)
    (hbatch : checkScalarBatch D Ps scaleP batch = true) :
    ∀ x ∈ batch, ∀ {m : ℕ}, x.2.1 < m →
      IsEmpty (IntegralUlrichHypersurfaceChernData m D x.1) := by
  induction batch with
  | nil => intro x hx; simp at hx
  | cons x xs ih =>
    simp only [checkScalarBatch] at hbatch
    split_ifs at hbatch with hx_ok
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hrest
    · exact checkScalarCert_sound hD hPs hx_ok
    · exact ih hbatch y hrest

end TruthMines.UlrichBundleRankBounds
