module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Canonical Non-Split `(1, 3)` Smooth Quintic Del Pezzo Surfaces and Peyre's Constant

Every smooth quintic del Pezzo surface over `ℚ` of geometric blow-up type `(1, 3)` (Picard rank
`ρ(S) = 3`, blowing up `ℙ²_ℚ` at one `ℚ`-rational point `P₀` and one closed degree-3 point
`M₃ = {P₁, P₂, P₃}` in general linear position) admits a `ℚ`-rational conic bundle structure and is
isomorphic over `ℚ` via `PGL₃(ℚ) × PGL₂(ℚ)` to the explicit bidegree-`(2, 1)` normal form

`S_c : y₀ Q₀(x₀, x₁, x₂) + y₁ Q₁(c; x₀, x₁, x₂) = 0  ⊂  ℙ²_ℚ × ℙ¹_ℚ`,

where `Q₀(x) = x₁ x₂ - x₀²`, `Q₁(c; x) = x₀ x₂ + a₁ x₀² + a₂ x₀ x₁ + a₃ x₁²`, and
`f_c(u, v) = u³ + a₁ u² v + a₂ u v² + a₃ v³ ∈ ℤ[u, v]` (`c = (a₁, a₂, a₃)`) is an irreducible
monic binary cubic form over `ℚ` (`NoRatRoot c`), covering **both** cyclic cubic (`Gal = C₃`) and
non-abelian (`Gal = S₃`) splitting fields.

The projection `π₂ : S_c → ℙ²_ℚ` blows up the degree-4 finite étale subscheme `M = {Q₀ = Q₁ = 0}`
consisting of `P₀ = [0 : 0 : 1]` and `{[θ_i : 1 : θ_i²] : f_c(θ_i, 1) = 0}`, while `π₁ : S_c → ℙ¹_ℚ`
is a conic bundle with separable determinant binary cubic
`detCubic c (y₀, y₁) = 2 f_c(y₀, -y₁)`.

By Heath-Brown and Loughran (`arXiv:2506.02829`, Lemma 2.3(2)), the open complement `U_c ⊂ S_c` of
all ten geometric `(-1)`-curves is cut out by `(Q₀(x), Q₁(c; x)) ≠ (0, 0)` and `detCubic c y ≠ 0`.
Under `NoRatRoot c`, none of the nine geometric `(-1)`-curves other than `E₀ : x₀ = x₁ = 0` carries
any `ℚ`-rational point, and `offLines_iff_ne_zero` proves that `OffExceptional c x y` on `S_c(ℚ)`
is equivalent simply to `x₀ ≠ 0 ∨ x₁ ≠ 0`.
-/

open Finset Filter MeasureTheory
open scoped Topology Classical

@[expose] public section

noncomputable section

namespace QuinticDelPezzoOneThreeManin

/-- Integer coefficients `(a₁, a₂, a₃)` of the monic binary cubic form
`f_c(u, v) = u³ + a₁ u² v + a₂ u v² + a₃ v³`. -/
structure CubicCoeffs where
  a1 : ℤ
  a2 : ℤ
  a3 : ℤ
  deriving DecidableEq

/-- Monic binary cubic form `f_c(u, v) = u³ + a₁ u² v + a₂ u v² + a₃ v³`. -/
def evalCubic (c : CubicCoeffs) (u v : ℤ) : ℤ :=
  u ^ 3 + c.a1 * u ^ 2 * v + c.a2 * u * v ^ 2 + c.a3 * v ^ 3

/-- Polynomial discriminant `Δ(f_c) = a₁² a₂² - 4 a₂³ - 4 a₁³ a₃ - 27 a₃² + 18 a₁ a₂ a₃`
of `f_c(t, 1) = t³ + a₁ t² + a₂ t + a₃`. -/
def discCubic (c : CubicCoeffs) : ℤ :=
  c.a1 ^ 2 * c.a2 ^ 2 - 4 * c.a2 ^ 3 - 4 * c.a1 ^ 3 * c.a3 -
    27 * c.a3 ^ 2 + 18 * c.a1 * c.a2 * c.a3

/-- Irreducibility over `ℚ` of the degree-3 binary form `f_c(u, v)`:
`f_c(u, v) ≠ 0` for every non-zero integer pair `(u, v) ∈ ℤ² \ {(0, 0)}`. -/
def NoRatRoot (c : CubicCoeffs) : Prop :=
  ∀ u v : ℤ, (u ≠ 0 ∨ v ≠ 0) → evalCubic c u v ≠ 0

/-- Every binary cubic form over `ℤ` with `NoRatRoot c` is separable (`discCubic c ≠ 0`), so `S_c`
is smooth over `ℚ` (Heath-Brown and Loughran, `arXiv:2506.02829`, Lemma 2.2). -/
theorem discCubic_ne_zero {c : CubicCoeffs} (hc : NoRatRoot c) : discCubic c ≠ 0 := by
  intro hdisc
  set A : ℤ := 6 * c.a2 - 2 * c.a1 ^ 2
  set B : ℤ := 9 * c.a3 - c.a1 * c.a2
  by_cases hA : A ≠ 0
  · apply hc (-B) A (Or.inr hA)
    have hid : evalCubic c (-B) A =
        (2 * c.a1 ^ 3 - 9 * c.a1 * c.a2 + 27 * c.a3) * discCubic c := by
      unfold evalCubic discCubic A B
      ring
    rw [hid, hdisc, mul_zero]
  · have hA0 : A = 0 := not_ne_iff.mp hA
    have ha2 : 3 * c.a2 = c.a1 ^ 2 := by unfold A at hA0; omega
    have hdisc27 : 27 * discCubic c = -(27 * c.a3 - c.a1 ^ 3) ^ 2 := by
      calc 27 * discCubic c
          = 3 * c.a1 ^ 2 * (3 * c.a2) ^ 2 - 4 * (3 * c.a2) ^ 3 - 108 * c.a1 ^ 3 * c.a3 -
              729 * c.a3 ^ 2 + 162 * c.a1 * (3 * c.a2) * c.a3 := by
            unfold discCubic; ring
        _ = 3 * c.a1 ^ 2 * (c.a1 ^ 2) ^ 2 - 4 * (c.a1 ^ 2) ^ 3 - 108 * c.a1 ^ 3 * c.a3 -
              729 * c.a3 ^ 2 + 162 * c.a1 * (c.a1 ^ 2) * c.a3 := by rw [ha2]
        _ = -(27 * c.a3 - c.a1 ^ 3) ^ 2 := by ring
    rw [hdisc, mul_zero] at hdisc27
    have ha3 : 27 * c.a3 = c.a1 ^ 3 := by
      have hsq0 : (27 * c.a3 - c.a1 ^ 3) ^ 2 = 0 := by linarith
      have hsub0 : 27 * c.a3 - c.a1 ^ 3 = 0 := sq_eq_zero_iff.mp hsq0
      linarith
    apply hc (-c.a1) 3 (Or.inr (by norm_num))
    calc evalCubic c (-c.a1) 3
        = 2 * c.a1 ^ 3 - 3 * (3 * c.a2) * c.a1 + 27 * c.a3 := by unfold evalCubic; ring
      _ = 2 * c.a1 ^ 3 - 3 * c.a1 ^ 2 * c.a1 + c.a1 ^ 3 := by rw [ha2, ha3]
      _ = 0 := by ring

/-- First quadratic form `Q₀(x₀, x₁, x₂) = x₁ x₂ - x₀²` defining the conic-bundle pencil on `ℙ²`. -/
def Q0 (x : ℤ × ℤ × ℤ) : ℤ :=
  x.2.1 * x.2.2 - x.1 ^ 2

/-- Second quadratic form `Q₁(c; x₀, x₁, x₂) = x₀ x₂ + a₁ x₀² + a₂ x₀ x₁ + a₃ x₁²` defining the
conic-bundle pencil on `ℙ²`. -/
def Q1 (c : CubicCoeffs) (x : ℤ × ℤ × ℤ) : ℤ :=
  x.1 * x.2.2 + c.a1 * x.1 ^ 2 + c.a2 * x.1 * x.2.1 + c.a3 * x.2.1 ^ 2

/-- Determinant binary cubic `C_c(y₀, y₁) = det(y₀ M₀ + y₁ M₁) = 2 f_c(y₀, -y₁)` of the `3 × 3`
symmetric Gram matrix of `2 (y₀ Q₀ + y₁ Q₁)`. -/
def detCubic (c : CubicCoeffs) (y : ℤ × ℤ) : ℤ :=
  2 * evalCubic c y.1 (-y.2)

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

/-- Biprojective anticanonical height `H(x, y) = H(x) H(y)` on `S_c ⊂ ℙ² × ℙ¹`. -/
def biprojHeight (p : (ℤ × ℤ × ℤ) × (ℤ × ℤ)) : ℕ :=
  height3 p.1 * height2 p.2

/-- Defining bidegree-`(2, 1)` equation `y₀ Q₀(x) + y₁ Q₁(c; x) = 0` of `S_c`. -/
def OnSurface (c : CubicCoeffs) (x : ℤ × ℤ × ℤ) (y : ℤ × ℤ) : Prop :=
  y.1 * Q0 x + y.2 * Q1 c x = 0

/-- Open complement `U_c` of all ten geometric `(-1)`-curves on `S_c`
(Heath-Brown and Loughran, `arXiv:2506.02829`, Lemma 2.3(2)):
`(Q₀(x), Q₁(c; x)) ≠ (0, 0)` (off the 4 exceptional divisors above `M`) and `detCubic c y ≠ 0`
(off the 6 line components of the 3 singular conic fibers). -/
def OffExceptional (c : CubicCoeffs) (x : ℤ × ℤ × ℤ) (y : ℤ × ℤ) : Prop :=
  ¬ (Q0 x = 0 ∧ Q1 c x = 0) ∧ detCubic c y ≠ 0

/-- Enclosing integer box `[-N, N]³ × [-N, N]²` for `N = ⌊max 0 B⌋₊`. -/
def searchBox (B : ℝ) : Finset ((ℤ × ℤ × ℤ) × (ℤ × ℤ)) :=
  let N : ℤ := Nat.floor (max 0 B)
  let I : Finset ℤ := Finset.Icc (-N) N
  (I ×ˢ (I ×ˢ I)) ×ˢ (I ×ˢ I)

/-- Rational points `([x], [y]) ∈ U_c(ℚ)` of anticanonical biprojective height `H(x) H(y) ≤ B`,
represented uniquely by canonical primitive pairs `(x, y)`. -/
def openPoints (c : CubicCoeffs) (B : ℝ) : Finset ((ℤ × ℤ × ℤ) × (ℤ × ℤ)) :=
  (searchBox B).filter fun p =>
    IsCanon3 p.1 ∧ IsCanon2 p.2 ∧ OnSurface c p.1 p.2 ∧
      OffExceptional c p.1 p.2 ∧ (biprojHeight p : ℝ) ≤ B

lemma height3_pos_of_isCanon3 {x : ℤ × ℤ × ℤ} (hx : IsCanon3 x) : 0 < height3 x := by
  unfold height3
  rcases hx.2 with h3 | ⟨_, h2 | ⟨_, h1⟩⟩
  · have : 0 < x.2.2.natAbs := Int.natAbs_pos.mpr (by omega)
    omega
  · have : 0 < x.2.1.natAbs := Int.natAbs_pos.mpr (by omega)
    omega
  · have : 0 < x.1.natAbs := Int.natAbs_pos.mpr (by omega)
    omega

lemma height2_pos_of_isCanon2 {y : ℤ × ℤ} (hy : IsCanon2 y) : 0 < height2 y := by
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
    rw [hN_B]; exact Nat.le_floor hB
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

/-- Exact membership characterization of `openPoints c B`, independent of `searchBox`. -/
theorem mem_openPoints {c : CubicCoeffs} {B : ℝ} {p : (ℤ × ℤ × ℤ) × (ℤ × ℤ)} :
    p ∈ openPoints c B ↔
      IsCanon3 p.1 ∧ IsCanon2 p.2 ∧ OnSurface c p.1 p.2 ∧
        OffExceptional c p.1 p.2 ∧ (biprojHeight p : ℝ) ≤ B := by
  unfold openPoints
  rw [mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_searchBox_of_height_le h.1 h.2.1 h.2.2.2.2, h⟩⟩

/-- Under `NoRatRoot c`, the base locus `Q₀(x) = Q₁(c; x) = 0` in `ℤ³ \ {0}` consists exclusively
of multiples of `(0, 0, 1)` (the single `ℚ`-rational blown-up point `P₀ = [0 : 0 : 1]`). -/
lemma baseLocus_iff_x0_x1_zero {c : CubicCoeffs} (hc : NoRatRoot c) (x : ℤ × ℤ × ℤ) :
    (Q0 x = 0 ∧ Q1 c x = 0) ↔ (x.1 = 0 ∧ x.2.1 = 0) := by
  unfold Q0 Q1
  constructor
  · rintro ⟨hq0, hq1⟩
    by_cases hx1 : x.2.1 = 0
    · have hx0sq : x.1 ^ 2 = 0 := by rw [hx1, zero_mul] at hq0; linarith
      exact ⟨sq_eq_zero_iff.mp hx0sq, hx1⟩
    · exfalso
      apply hc x.1 x.2.1 (Or.inr hx1)
      have hsub : x.2.1 * x.2.2 = x.1 ^ 2 := by linarith
      calc evalCubic c x.1 x.2.1
          = x.1 * (x.2.1 * x.2.2) + c.a1 * x.1 ^ 2 * x.2.1 +
              c.a2 * x.1 * x.2.1 ^ 2 + c.a3 * x.2.1 ^ 3 := by
            rw [hsub]; unfold evalCubic; ring
        _ = x.2.1 * (x.1 * x.2.2 + c.a1 * x.1 ^ 2 + c.a2 * x.1 * x.2.1 + c.a3 * x.2.1 ^ 2) := by
            ring
        _ = 0 := by rw [hq1, mul_zero]
  · rintro ⟨hx0, hx1⟩
    simp [hx0, hx1]

/-- Under `NoRatRoot c`, a canonical rational point `(x, y)` on `S_c(ℚ)` lies off all ten
geometric `(-1)`-curves if and only if `(x₀, x₁) ≠ (0, 0)` (off `E₀ = π₂⁻¹([0 : 0 : 1])`). -/
theorem offLines_iff_ne_zero {c : CubicCoeffs} (hc : NoRatRoot c)
    {x : ℤ × ℤ × ℤ} {y : ℤ × ℤ} (hy : IsCanon2 y) :
    OffExceptional c x y ↔ (x.1 ≠ 0 ∨ x.2.1 ≠ 0) := by
  unfold OffExceptional detCubic
  rw [baseLocus_iff_x0_x1_zero hc]
  have hy_nz : y.1 ≠ 0 ∨ -y.2 ≠ 0 := by
    rcases hy.2 with h1 | ⟨_, h2⟩
    · exact Or.inl h1.ne'
    · exact Or.inr (by omega)
  have hdet_nz : 2 * evalCubic c y.1 (-y.2) ≠ 0 :=
    mul_ne_zero two_ne_zero (hc y.1 (-y.2) hy_nz)
  tauto

/-! ### Peyre's Tamagawa Constant for Non-Split `(1, 3)` Quintic Del Pezzo Surfaces -/

/-- Peyre's effective-cone constant `α(S_c) = 5 / 24` for geometric blow-up type `(1, 3)`
(Heath-Brown and Loughran, `arXiv:2506.02829`, Lemma 2.6, noting their row-ordering correction to
Derenthal–Joyce–Teitler Table 8). -/
def alphaPeyre : ℝ :=
  5 / 24

/-- Real Tamagawa density `τ_∞(S_c)` on `S_c(ℝ)` with respect to the biprojective anticanonical
height `H(x) H(y)` (Heath-Brown and Loughran, `arXiv:2506.02829`, Lemma 2.9, equation (2.6)),
expressed on the affine chart `[u₀ : 1 : u₂] ∈ ℙ²(ℝ)` (`x₁ = 1`), where `Q₀(u₀, 1, u₂) = u₂ - u₀²`
and `Q₁(c; u₀, 1, u₂) = u₀ u₂ + a₁ u₀² + a₂ u₀ + a₃`. Both this `x₁ = 1` chart integral and
Heath-Brown and Loughran's `[1 : u₁ : u₂]` (`x₀ = 1`) chart integral `(2.6)` reduce by radial
integration to their chart-free surface integral `(1 / 2) ∫_{‖v‖_∞ ≤ 1} dv / h_Q(v)` (since
`{x₀ = 0}` and `{x₁ = 0}` have measure zero on `S_c(ℝ)`). -/
def tauInfty (c : CubicCoeffs) : ℝ :=
  ∫ u : ℝ × ℝ,
    (max (1 : ℝ) (max |u.1| |u.2|) *
      max |u.2 - u.1 ^ 2|
        |u.1 * u.2 + (c.a1 : ℝ) * u.1 ^ 2 + (c.a2 : ℝ) * u.1 + (c.a3 : ℝ)|)⁻¹

/-- Joint unimodularity (primitivity) in `(ℤ / mℤ)³`: `(x₀, x₁, x₂)` generates the unit ideal of
`ℤ / mℤ` (Heath-Brown and Loughran, `arXiv:2506.02829`, §2.4, equation (2.8)). -/
def UnimodularMod3 (m : ℕ) (x : ZMod m × ZMod m × ZMod m) : Prop :=
  ∃ a : ZMod m × ZMod m × ZMod m, a.1 * x.1 + a.2.1 * x.2.1 + a.2.2 * x.2.2 = 1

/-- Joint unimodularity (primitivity) in `(ℤ / mℤ)²`: `(y₀, y₁)` generates the unit ideal of
`ℤ / mℤ` (Heath-Brown and Loughran, `arXiv:2506.02829`, §2.4, equation (2.8)). -/
def UnimodularMod2 (m : ℕ) (y : ZMod m × ZMod m) : Prop :=
  ∃ a : ZMod m × ZMod m, a.1 * y.1 + a.2 * y.2 = 1

/-- Homogeneous jointly unimodular `(ℤ / mℤ)`-solutions on the integral model `𝒮_c ⊂ ℙ²_ℤ × ℙ¹_ℤ`
(Heath-Brown and Loughran, `arXiv:2506.02829`, §2.4, equation (2.8)). -/
def localSurfacePts (c : CubicCoeffs) (m : ℕ) :
    Finset ((ZMod m × ZMod m × ZMod m) × (ZMod m × ZMod m)) :=
  if hm : m = 0 then ∅
  else
    letI : NeZero m := ⟨hm⟩
    Finset.univ.filter fun p =>
      UnimodularMod3 m p.1 ∧ UnimodularMod2 m p.2 ∧
        p.2.1 * (p.1.2.1 * p.1.2.2 - p.1.1 ^ 2) +
          p.2.2 * (p.1.1 * p.1.2.2 + (c.a1 : ZMod m) * p.1.1 ^ 2 +
            (c.a2 : ZMod m) * p.1.1 * p.1.2.1 + (c.a3 : ZMod m) * p.1.2.1 ^ 2) = 0

/-- Projective point count `#𝒮_c(ℤ / mℤ) = φ(m)⁻² · #(localSurfacePts c m)` modulo `m`
(Heath-Brown and Loughran, `arXiv:2506.02829`, §2.4, equation (2.8)). -/
def fS (c : CubicCoeffs) (m : ℕ) : ℝ :=
  ((Nat.totient m : ℝ) ^ 2)⁻¹ * (#(localSurfacePts c m) : ℝ)

/-- `p`-adic Tamagawa factor `τ_p(S_c) = (1 - p⁻¹)³ lim_{k → ∞} f_S(p^k) p^{-2k}` with Artin
`L`-function convergence factor `(1 - p⁻¹)^{ρ(S_c)}` (`ρ(S_c) = 3`, Heath-Brown and Loughran,
`arXiv:2506.02829`, §2.4). -/
def tauAdic (c : CubicCoeffs) (p : ℕ) : ℝ :=
  limUnder atTop fun k : ℕ =>
    (1 - (p : ℝ)⁻¹) ^ 3 * (fS c (p ^ k) / ((p : ℝ) ^ (2 * k)))

/-- Ordered `p`-adic Tamagawa Euler product
`𝔖_{S_c} = lim_{N → ∞} ∏_{p ≤ N, p prime} τ_p(S_c)`.
(As classical geometric background not required by the Lean proof—see Heath-Brown and Loughran,
`arXiv:2506.02829`, §2.4—`S_c` is `ℚ`-rational, so `#H¹(ℚ, Pic S_{c,ℚ̄}) = 1` and
`Br(S_c)/Br(ℚ) = 0`, while `Pic(S_{c,ℚ̄}) ≅ ℤ² ⊕ ℤ[Hom_ℚ(K_c, ℚ̄)]` gives Artin `L`-function
`L(s, Pic S_{c,ℚ̄}) = ζ(s)² ζ_{K_c}(s)` for both `Gal(f_c) = C₃` and `Gal(f_c) = S₃`.) -/
def eulerProductAdic (c : CubicCoeffs) : ℝ :=
  limUnder atTop fun N : ℕ =>
    ∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime, tauAdic c p

/-- Peyre's Tamagawa leading constant
`c(S_c) = α(S_c) · τ_∞(S_c) · lim_{N → ∞} ∏_{p ≤ N} τ_p(S_c)`. -/
def peyreConstant (c : CubicCoeffs) : ℝ :=
  alphaPeyre * tauInfty c * eulerProductAdic c

end QuinticDelPezzoOneThreeManin
