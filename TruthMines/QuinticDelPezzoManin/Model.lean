import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Canonical Non-Split `(1, 1, 2)` Quintic Del Pezzo Surfaces and Peyre's Constant

For any non-square integer `d : ℤ` (`¬ IsSquare d`), let `S_d ⊂ ℙ²_ℚ × ℙ¹_ℚ` be the smooth
quintic del Pezzo surface of bidegree `(2, 1)` and blow-up type `(1, 1, 2)` (`ρ(S_d) = 4`) defined
by

`y₀ Q₀(x₀, x₁, x₂) + y₁ Q₁(x₀, x₁, x₂) = 0`,

where `Q₀(x) = x₀ x₁ - d x₂²` and `Q₁(x) = x₂ (x₀ - x₁)`. While Heath-Brown and Loughran
(`arXiv:2506.02829`, §2.1, Lemma 2.1) embed any smooth quintic del Pezzo surface admitting a conic
bundle structure as a general bidegree-`(2, 1)` divisor `y₀ Q₀(x) + y₁ Q₁(x) = 0` in `ℙ²_ℚ × ℙ¹_ℚ`,
`S_d` is the explicit `(1, 1, 2)` projective specialization obtained by moving the two `ℚ`-rational
blown-up points to `[1 : 0 : 0]` and `[0 : 1 : 0]` and the `ℚ(√d)`-conjugate pair to
`[±√d : ±√d : 1]`. The projection `π₂ : S_d → ℙ²_ℚ` blows up the degree-4 finite étale
subscheme `M = {Q₀ = Q₁ = 0}` consisting of `[1 : 0 : 0]`, `[0 : 1 : 0]`, and `[±√d : ±√d : 1]`,
while `π₁ : S_d → ℙ¹_ℚ` is a conic bundle with separable determinant cubic
`C(y₀, y₁) = 2 y₀ (d y₀² - y₁²)` (up to the fixed scalar factor from the `3 × 3` symmetric Gram
matrix).

By Heath-Brown and Loughran (`arXiv:2506.02829`, Lemma 2.3(2)), the open complement `U_d ⊂ S_d` of
all ten geometric `(-1)`-curves is cut out by `(Q₀(x), Q₁(x)) ≠ (0, 0)` and `C(y) ≠ 0`. On
canonical primitive integral projective representatives `([x₀ : x₁ : x₂], [y₀ : y₁])`, the
anticanonical height attached to `-K_{S_d} = O(1, 1)|_{S_d}` is the biprojective height
`H(x) H(y) = max(|x₀|, |x₁|, |x₂|) · max(|y₀|, |y₁|)`.

This module defines:
* `openPoints d B`: the finite set of canonical rational points in `U_d(ℚ)` of anticanonical
  biprojective height at most `B`, together with the arithmetic simplification
  `offLines_iff_pos_coords` showing that for `¬ IsSquare d` the open-complement condition on
  `S_d(ℚ)` is equivalent to `0 < x₂ ∧ 0 < y₀ ∧ x₀ ≠ x₁`.
* `alphaPeyre`, `tauInfty d`, `tauAdic d p`, `eulerProductAdic d`, and `peyreConstant d`: Peyre's
  effective-cone constant `α(S_d) = 1 / 24` (Heath-Brown–Loughran Lemma 2.6), the real Tamagawa
  density `τ_∞(S_d)` (Lemma 2.9), the `p`-adic Tamagawa factors
  `τ_p(S_d) = (1 - p⁻¹)⁴ lim_{k → ∞} f_S(p^k) p^{-2k}` (§2.4), and the full Peyre constant
  `c(S_d) = (1 / 24) τ_∞(S_d) lim_{N → ∞} ∏_{p ≤ N} τ_p(S_d)`.
-/

open Finset Filter MeasureTheory
open scoped Topology Classical

noncomputable section

namespace QuinticDelPezzoManin

/-- First quadratic form `Q₀(x₀, x₁, x₂) = x₀ x₁ - d x₂²` defining the pencil on `ℙ²`. -/
def Q0 (d : ℤ) (x : ℤ × ℤ × ℤ) : ℤ :=
  x.1 * x.2.1 - d * x.2.2 ^ 2

/-- Second quadratic form `Q₁(x₀, x₁, x₂) = x₂ (x₀ - x₁)` defining the pencil on `ℙ²`. -/
def Q1 (x : ℤ × ℤ × ℤ) : ℤ :=
  x.2.2 * (x.1 - x.2.1)

/-- Determinant binary cubic `C(y₀, y₁) = 2 y₀ (d y₀² - y₁²)` of the conic-bundle pencil
(its zero locus in `ℙ¹` is the singular-fiber locus). -/
def detCubic (d : ℤ) (y : ℤ × ℤ) : ℤ :=
  2 * y.1 * (d * y.1 ^ 2 - y.2 ^ 2)

/-- Primitivity of an integer triple `(x₀, x₁, x₂) ∈ ℤ³`. -/
def IsPrim3 (x : ℤ × ℤ × ℤ) : Prop :=
  Nat.gcd x.1.natAbs (Nat.gcd x.2.1.natAbs x.2.2.natAbs) = 1

/-- Canonical sign normalization for projective points `[x₀ : x₁ : x₂] ∈ ℙ²(ℚ)`:
primitive in `ℤ³`, with the last nonzero coordinate strictly positive. -/
def IsCanon3 (x : ℤ × ℤ × ℤ) : Prop :=
  IsPrim3 x ∧ (0 < x.2.2 ∨ (x.2.2 = 0 ∧ (0 < x.2.1 ∨ (x.2.1 = 0 ∧ 0 < x.1))))

/-- Primitivity of an integer pair `(y₀, y₁) ∈ ℤ²`. -/
def IsPrim2 (y : ℤ × ℤ) : Prop :=
  Nat.gcd y.1.natAbs y.2.natAbs = 1

/-- Canonical sign normalization for projective points `[y₀ : y₁] ∈ ℙ¹(ℚ)`:
primitive in `ℤ²`, with the first nonzero coordinate strictly positive. -/
def IsCanon2 (y : ℤ × ℤ) : Prop :=
  IsPrim2 y ∧ (0 < y.1 ∨ (y.1 = 0 ∧ 0 < y.2))

/-- Projective `ℓ_∞` Weil height `H(x) = max(|x₀|, |x₁|, |x₂|)` on primitive triples. -/
def height3 (x : ℤ × ℤ × ℤ) : ℕ :=
  max x.1.natAbs (max x.2.1.natAbs x.2.2.natAbs)

/-- Projective `ℓ_∞` Weil height `H(y) = max(|y₀|, |y₁|)` on primitive pairs. -/
def height2 (y : ℤ × ℤ) : ℕ :=
  max y.1.natAbs y.2.natAbs

/-- Biprojective anticanonical height `H(x, y) = H(x) H(y)` on `S_d ⊂ ℙ² × ℙ¹`. -/
def biprojHeight (p : (ℤ × ℤ × ℤ) × (ℤ × ℤ)) : ℕ :=
  height3 p.1 * height2 p.2

/-- Defining bidegree-`(2, 1)` equation `y₀ Q₀(x) + y₁ Q₁(x) = 0` of `S_d`. -/
def OnSurface (d : ℤ) (x : ℤ × ℤ × ℤ) (y : ℤ × ℤ) : Prop :=
  y.1 * Q0 d x + y.2 * Q1 x = 0

/-- Open complement `U_d` of all ten geometric `(-1)`-curves on `S_d`
(Heath-Brown and Loughran, `arXiv:2506.02829`, Lemma 2.3(2)):
`(Q₀(x), Q₁(x)) ≠ (0, 0)` (off the 4 exceptional divisors above `M`) and `detCubic d y ≠ 0`
(off the 6 components of the 3 singular conic fibers). -/
def OffExceptional (d : ℤ) (x : ℤ × ℤ × ℤ) (y : ℤ × ℤ) : Prop :=
  ¬ (Q0 d x = 0 ∧ Q1 x = 0) ∧ detCubic d y ≠ 0

/-- Enclosing integer box `[-N, N]³ × [-N, N]²` for `N = ⌊max 0 B⌋₊`. -/
def searchBox (B : ℝ) : Finset ((ℤ × ℤ × ℤ) × (ℤ × ℤ)) :=
  let N : ℤ := Nat.floor (max 0 B)
  let I : Finset ℤ := Finset.Icc (-N) N
  (I ×ˢ (I ×ˢ I)) ×ˢ (I ×ˢ I)

/-- Rational points `([x], [y]) ∈ U_d(ℚ)` of anticanonical biprojective height `H(x) H(y) ≤ B`,
represented uniquely by canonical primitive pairs `(x, y)`. -/
def openPoints (d : ℤ) (B : ℝ) : Finset ((ℤ × ℤ × ℤ) × (ℤ × ℤ)) :=
  (searchBox B).filter fun p =>
    IsCanon3 p.1 ∧ IsCanon2 p.2 ∧ OnSurface d p.1 p.2 ∧
      OffExceptional d p.1 p.2 ∧ (biprojHeight p : ℝ) ≤ B

private lemma height3_pos_of_isCanon3 {x : ℤ × ℤ × ℤ} (hx : IsCanon3 x) : 0 < height3 x := by
  unfold height3
  rcases hx.2 with h3 | ⟨_, h2 | ⟨_, h1⟩⟩
  · have : 0 < x.2.2.natAbs := Int.natAbs_pos.mpr (by omega)
    omega
  · have : 0 < x.2.1.natAbs := Int.natAbs_pos.mpr (by omega)
    omega
  · have : 0 < x.1.natAbs := Int.natAbs_pos.mpr (by omega)
    omega

private lemma height2_pos_of_isCanon2 {y : ℤ × ℤ} (hy : IsCanon2 y) : 0 < height2 y := by
  unfold height2
  rcases hy.2 with h1 | ⟨_, h2⟩
  · have : 0 < y.1.natAbs := Int.natAbs_pos.mpr (by omega)
    omega
  · have : 0 < y.2.natAbs := Int.natAbs_pos.mpr (by omega)
    omega

private lemma mem_searchBox_of_height_le {p : (ℤ × ℤ × ℤ) × (ℤ × ℤ)} {B : ℝ}
    (hx : IsCanon3 p.1) (hy : IsCanon2 p.2) (hB : (biprojHeight p : ℝ) ≤ B) :
    p ∈ searchBox B := by
  have hx_pos : 1 ≤ height3 p.1 := height3_pos_of_isCanon3 hx
  have hy_pos : 1 ≤ height2 p.2 := height2_pos_of_isCanon2 hy
  have hB_nonneg : 0 ≤ B := le_trans (Nat.cast_nonneg _) hB
  have hN_B : max 0 B = B := max_eq_right hB_nonneg
  have hprod_le : biprojHeight p ≤ Nat.floor (max 0 B) := by
    rw [hN_B]
    exact Nat.le_floor hB
  have hx_le : height3 p.1 ≤ Nat.floor (max 0 B) := by
    calc height3 p.1 ≤ height3 p.1 * height2 p.2 := Nat.le_mul_of_pos_right _ hy_pos
      _ ≤ Nat.floor (max 0 B) := hprod_le
  have hy_le : height2 p.2 ≤ Nat.floor (max 0 B) := by
    calc height2 p.2 ≤ height3 p.1 * height2 p.2 := Nat.le_mul_of_pos_left _ hx_pos
      _ ≤ Nat.floor (max 0 B) := hprod_le
  unfold searchBox height3 height2 at *
  simp only [mem_product, mem_Icc]
  have h1 : p.1.1.natAbs ≤ Nat.floor (max 0 B) := le_trans (le_max_left _ _) hx_le
  have h23 : max p.1.2.1.natAbs p.1.2.2.natAbs ≤ Nat.floor (max 0 B) :=
    le_trans (le_max_right _ _) hx_le
  have h2 : p.1.2.1.natAbs ≤ Nat.floor (max 0 B) := le_trans (le_max_left _ _) h23
  have h3 : p.1.2.2.natAbs ≤ Nat.floor (max 0 B) := le_trans (le_max_right _ _) h23
  have h4 : p.2.1.natAbs ≤ Nat.floor (max 0 B) := le_trans (le_max_left _ _) hy_le
  have h5 : p.2.2.natAbs ≤ Nat.floor (max 0 B) := le_trans (le_max_right _ _) hy_le
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> omega

/-- Exact membership characterization of `openPoints d B`, independent of `searchBox`. -/
theorem mem_openPoints {d : ℤ} {B : ℝ} {p : (ℤ × ℤ × ℤ) × (ℤ × ℤ)} :
    p ∈ openPoints d B ↔
      IsCanon3 p.1 ∧ IsCanon2 p.2 ∧ OnSurface d p.1 p.2 ∧
        OffExceptional d p.1 p.2 ∧ (biprojHeight p : ℝ) ≤ B := by
  unfold openPoints
  rw [mem_filter]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨mem_searchBox_of_height_le h.1 h.2.1 h.2.2.2.2, h⟩

/-- If `a² = d * b²` in `ℤ` with `b ≠ 0`, then `IsSquare d`. -/
lemma isSquare_of_mul_sq_eq_sq {d a b : ℤ} (hb : b ≠ 0) (heq : a ^ 2 = d * b ^ 2) :
    IsSquare d := by
  let g : ℕ := Nat.gcd a.natAbs b.natAbs
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr hb)
  have hga : (g : ℤ) ∣ a := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _) |>.trans
    (Int.natAbs_dvd_self)
  have hgb : (g : ℤ) ∣ b := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _) |>.trans
    (Int.natAbs_dvd_self)
  obtain ⟨a', ha'⟩ := hga
  obtain ⟨b', hb'⟩ := hgb
  have hg_ne : (g : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
  have hcop_nat : Nat.Coprime a'.natAbs b'.natAbs := by
    have ha_abs : a.natAbs = g * a'.natAbs := by
      rw [ha', Int.natAbs_mul, Int.natAbs_natCast]
    have hb_abs : b.natAbs = g * b'.natAbs := by
      rw [hb', Int.natAbs_mul, Int.natAbs_natCast]
    have h1 : Nat.gcd (g * a'.natAbs) (g * b'.natAbs) = g := by
      change Nat.gcd (g * a'.natAbs) (g * b'.natAbs) = Nat.gcd a.natAbs b.natAbs
      rw [ha_abs, hb_abs]
    rw [Nat.gcd_mul_left] at h1
    have hmul1 : g * (Nat.gcd a'.natAbs b'.natAbs) = g * 1 := by simpa using h1
    exact Nat.eq_of_mul_eq_mul_left hg_pos hmul1
  have heq' : a' ^ 2 = d * b' ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hg_ne)
    calc (g : ℤ) ^ 2 * a' ^ 2 = ((g : ℤ) * a') ^ 2 := by ring
      _ = d * ((g : ℤ) * b') ^ 2 := by rw [← ha', ← hb']; exact heq
      _ = (g : ℤ) ^ 2 * (d * b' ^ 2) := by ring
  have hdvd_nat : b'.natAbs ^ 2 ∣ a'.natAbs ^ 2 := by
    have hdvd_int : b' ^ 2 ∣ a' ^ 2 := ⟨d, by linarith⟩
    have := Int.natAbs_dvd_natAbs.mpr hdvd_int
    simpa [Int.natAbs_pow] using this
  have hb'_one : b'.natAbs = 1 := by
    have hcop_sq : Nat.Coprime (b'.natAbs ^ 2) (a'.natAbs ^ 2) := hcop_nat.symm.pow 2 2
    have hsq_dvd_one : b'.natAbs ^ 2 ∣ 1 := by
      have := Nat.dvd_gcd (dvd_refl (b'.natAbs ^ 2)) hdvd_nat
      simpa [hcop_sq.gcd_eq_one] using this
    have hsq_one : b'.natAbs ^ 2 = 1 := Nat.eq_one_of_dvd_one hsq_dvd_one
    have hmul_one : b'.natAbs * b'.natAbs = 1 := by simpa [sq] using hsq_one
    exact Nat.eq_one_of_mul_eq_one_left hmul_one
  have hb'_sq : b' ^ 2 = 1 := by
    have : (b'.natAbs : ℤ) ^ 2 = 1 := by rw [hb'_one]; norm_num
    simpa [Int.natAbs_sq] using this
  rw [hb'_sq, mul_one] at heq'
  exact ⟨a', by linarith⟩

/-- When `¬ IsSquare d`, a canonical point `(x, y)` on `S_d(ℚ)` lies off all ten geometric
`(-1)`-curves if and only if `0 < x₂ ∧ 0 < y₀ ∧ x₀ ≠ x₁`. -/
theorem offLines_iff_pos_coords {d : ℤ} (hd : ¬ IsSquare d)
    {x : ℤ × ℤ × ℤ} {y : ℤ × ℤ}
    (hx : IsCanon3 x) (hy : IsCanon2 y) (hsurf : OnSurface d x y) :
    OffExceptional d x y ↔ 0 < x.2.2 ∧ 0 < y.1 ∧ x.1 ≠ x.2.1 := by
  unfold OffExceptional OnSurface detCubic Q0 Q1 at *
  constructor
  · rintro ⟨hQ, hC⟩
    have hy1_ne : y.1 ≠ 0 := by
      intro hy0
      apply hC
      simp [hy0]
    have hy1_pos : 0 < y.1 := by
      rcases hy.2 with hpos | ⟨hy0, _⟩
      · exact hpos
      · exact (hy1_ne hy0).elim
    have hx2_ne : x.2.2 ≠ 0 := by
      intro hx20
      have hQ10 : x.2.2 * (x.1 - x.2.1) = 0 := by simp [hx20]
      have hQ00 : x.1 * x.2.1 - d * x.2.2 ^ 2 = 0 := by
        have : y.1 * (x.1 * x.2.1 - d * x.2.2 ^ 2) = 0 := by
          rw [hQ10, mul_zero, add_zero] at hsurf
          exact hsurf
        exact (mul_eq_zero.mp this).resolve_left hy1_ne
      exact hQ ⟨hQ00, hQ10⟩
    have hx2_pos : 0 < x.2.2 := by
      rcases hx.2 with hpos | ⟨hx20, _⟩
      · exact hpos
      · exact (hx2_ne hx20).elim
    have hneq : x.1 ≠ x.2.1 := by
      intro heq
      have hQ00 : x.1 * x.2.1 - d * x.2.2 ^ 2 = 0 := by
        have : y.1 * (x.1 * x.2.1 - d * x.2.2 ^ 2) = 0 := by
          have hsub : x.1 - x.2.1 = 0 := sub_eq_zero.mpr heq
          rw [hsub, mul_zero, mul_zero, add_zero] at hsurf
          exact hsurf
        exact (mul_eq_zero.mp this).resolve_left hy1_ne
      rw [heq] at hQ00
      exact hd (@isSquare_of_mul_sq_eq_sq d x.2.1 x.2.2 hx2_ne (by linarith))
    exact ⟨hx2_pos, hy1_pos, hneq⟩
  · rintro ⟨hx2_pos, hy1_pos, hneq⟩
    refine ⟨?_, ?_⟩
    · intro hboth
      have : x.2.2 * (x.1 - x.2.1) = 0 := hboth.2
      rcases mul_eq_zero.mp this with hx20 | hsub0
      · omega
      · exact hneq (sub_eq_zero.mp hsub0)
    · intro hC0
      have hdy : d * y.1 ^ 2 - y.2 ^ 2 = 0 := by
        have h2y : 2 * y.1 ≠ 0 := by omega
        have : (2 * y.1) * (d * y.1 ^ 2 - y.2 ^ 2) = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left h2y
      exact hd (isSquare_of_mul_sq_eq_sq (by omega : y.1 ≠ 0) (by linarith))

/-! ### Peyre's Tamagawa Constant for Non-Split `(1, 1, 2)` Quintic Del Pezzo Surfaces -/

/-- Peyre's effective-cone constant `α(S_d) = 1 / 24` for blow-up type `(1, 1, 2)`
(Derenthal–Joyce–Teitler Table 8; Heath-Brown and Loughran, `arXiv:2506.02829`, Lemma 2.6). -/
def alphaPeyre : ℝ :=
  1 / 24

/-- Real Tamagawa density `τ_∞(S_d)` on `S_d(ℝ)` with respect to the biprojective anticanonical
height `H(x) H(y)` (Heath-Brown and Loughran, `arXiv:2506.02829`, Lemma 2.9, equation (2.6),
in the affine chart `[u₀ : u₁ : 1] ∈ ℙ²(ℝ)` where `Q₀(u₀, u₁, 1) = u₀ u₁ - d` and
`Q₁(u₀, u₁, 1) = u₀ - u₁`). -/
def tauInfty (d : ℤ) : ℝ :=
  ∫ u : ℝ × ℝ,
    (max (1 : ℝ) (max |u.1| |u.2|) * max |u.1 * u.2 - (d : ℝ)| |u.1 - u.2|)⁻¹

/-- Joint unimodularity (primitivity) in `(ℤ / mℤ)³`: `(x₀, x₁, x₂)` generates the unit ideal of
`ℤ / mℤ` (equivalently `gcd(x₀, x₁, x₂, m) = 1`, Heath-Brown and Loughran, `arXiv:2506.02829`,
§2.4, equation (2.8)). -/
def UnimodularMod3 (m : ℕ) (x : ZMod m × ZMod m × ZMod m) : Prop :=
  ∃ a : ZMod m × ZMod m × ZMod m, a.1 * x.1 + a.2.1 * x.2.1 + a.2.2 * x.2.2 = 1

/-- Joint unimodularity (primitivity) in `(ℤ / mℤ)²`: `(y₀, y₁)` generates the unit ideal of
`ℤ / mℤ` (equivalently `gcd(y₀, y₁, m) = 1`, Heath-Brown and Loughran, `arXiv:2506.02829`,
§2.4, equation (2.8)). -/
def UnimodularMod2 (m : ℕ) (y : ZMod m × ZMod m) : Prop :=
  ∃ a : ZMod m × ZMod m, a.1 * y.1 + a.2 * y.2 = 1

/-- Coordinate-unit predicate in `(ℤ / mℤ)³` (equivalent to `UnimodularMod3 m x` whenever
`m = p^k` is a prime power with `k ≥ 1`). -/
def PrimMod3 (m : ℕ) (x : ZMod m × ZMod m × ZMod m) : Prop :=
  IsUnit x.1 ∨ IsUnit x.2.1 ∨ IsUnit x.2.2

/-- Coordinate-unit predicate in `(ℤ / mℤ)²` (equivalent to `UnimodularMod2 m y` whenever
`m = p^k` is a prime power with `k ≥ 1`). -/
def PrimMod2 (m : ℕ) (y : ZMod m × ZMod m) : Prop :=
  IsUnit y.1 ∨ IsUnit y.2

/-- Homogeneous jointly unimodular `(ℤ / mℤ)`-solutions on the integral model `𝒮_d ⊂ ℙ²_ℤ × ℙ¹_ℤ`
(Heath-Brown and Loughran, `arXiv:2506.02829`, §2.4, equation (2.8)). -/
def localSurfacePts (d : ℤ) (m : ℕ) :
    Finset ((ZMod m × ZMod m × ZMod m) × (ZMod m × ZMod m)) :=
  if hm : m = 0 then ∅
  else
    letI : NeZero m := ⟨hm⟩
    Finset.univ.filter fun p =>
      UnimodularMod3 m p.1 ∧ UnimodularMod2 m p.2 ∧
        p.2.1 * (p.1.1 * p.1.2.1 - (d : ZMod m) * p.1.2.2 ^ 2) +
          p.2.2 * (p.1.2.2 * (p.1.1 - p.1.2.1)) = 0

/-- Projective point count `#𝒮_d(ℤ / mℤ) = φ(m)⁻² · #(localSurfacePts d m)` modulo `m`
(for `m ≥ 1`, `(ℤ / mℤ)ˣ × (ℤ / mℤ)ˣ` acts freely on jointly unimodular pairs; Heath-Brown and
Loughran, `arXiv:2506.02829`, §2.4, equation (2.8)). -/
def fS (d : ℤ) (m : ℕ) : ℝ :=
  ((Nat.totient m : ℝ) ^ 2)⁻¹ * (#(localSurfacePts d m) : ℝ)

/-- `p`-adic Tamagawa factor `τ_p(S_d) = (1 - p⁻¹)⁴ lim_{k → ∞} f_S(p^k) p^{-2k}` with Artin
`L`-function convergence factor `(1 - p⁻¹)^{ρ(S_d)}` (`ρ(S_d) = 4`, Heath-Brown and Loughran,
`arXiv:2506.02829`, §2.4). -/
def tauAdic (d : ℤ) (p : ℕ) : ℝ :=
  limUnder atTop fun k : ℕ =>
    (1 - (p : ℝ)⁻¹) ^ 4 * (fS d (p ^ k) / ((p : ℝ) ^ (2 * k)))

/-- Ordered `p`-adic Tamagawa Euler product
`𝔖_{S_d} = lim_{N → ∞} ∏_{p ≤ N, p prime} τ_p(S_d)`
(Heath-Brown and Loughran, `arXiv:2506.02829`, Lemma 2.19). Let `χ_{K_d}` denote the primitive
quadratic Artin character of `K_d = ℚ(√d)` (`Pic(S_{d,ℚ̄}) ≅ ℤ³ ⊕ ℤ[Gal(K_d/ℚ)]`, so
`L(s, Pic S_{d,ℚ̄}) = ζ(s)⁴ L(s, χ_{K_d})` and `#H¹(ℚ, Pic S_{d,ℚ̄}) = 1`). The product is ordered by
increasing prime cutoff `N` because `τ_p(S_d) = 1 + χ_{K_d}(p) p⁻¹ + O(p⁻²)` for `p ∤ 4 |d|`
converges conditionally at `s = 1` via `L(1, χ_{K_d})`. With convergence factors `(1 - p⁻¹)⁴` inside
`τ_p(S_d)`, this ordered product absorbs `L(1, χ_{K_d})` across all primes (including `p ∣ 4 |d|`)
and equals Peyre's normalized Tamagawa product
`lim_{s → 1} (s - 1)⁴ L(s, Pic S_{d,ℚ̄}) · ∏_p L_p(1, Pic S_{d,ℚ̄})⁻¹ ω_p(S_d(ℚ_p))`.
(In `PadicDensity.lean`, conditional convergence is proved using the auxiliary modulus-`4 |d|`
Dirichlet character `χ_d`; since `tendsto_eulerProductAdic` multiplies and divides each prime factor
`τ_p(S_d)` by `(1 - χ_d(p) p⁻¹)`, the auxiliary factors cancel identically at every prime `p`, so
`eulerProductAdic d` is completely independent of the auxiliary modulus `4 |d|`.) -/
def eulerProductAdic (d : ℤ) : ℝ :=
  limUnder atTop fun N : ℕ =>
    ∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime, tauAdic d p

/-- Peyre's conjectural leading constant
`c(S_d) = α(S_d) · τ_∞(S_d) · lim_{N → ∞} ∏_{p ≤ N} τ_p(S_d)` (`Br(S_d) / Br(ℚ) = 0` by
`ℚ`-rationality of `S_d`). -/
def peyreConstant (d : ℤ) : ℝ :=
  alphaPeyre * tauInfty d * eulerProductAdic d

end QuinticDelPezzoManin
