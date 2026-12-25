module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Prime.Basic
public import TruthMines.Results.DegreeTwoIndexTwoManin.Statement

/-!
# Exact Integral Chart Bijection and Finiteness of Bounded-Height Rational Points on `U_d(ℚ)`

For any non-square integer `d : ℤ` (`¬ IsSquare d`), a rational point
`P = [x₀ : x₁ : x₂ : x₃] ∈ S_d(ℚ) ⊂ ℙ_ℚ(1, 1, 1, 2)` lies in the open complement
`U_d(ℚ) = (S_d \ ⋃_{i=1}^5 L_i)(ℚ)` of all five geometric `(-1)`-curves if and only if `x₀ ≠ 0`
(which on `S_d` for non-square `d` automatically forces `x₀² - d x₂² ≠ 0`, `x₁ ≠ 0`, and `x₃ ≠ 0`).

Because `(-1 : ℚˣ)` acts with weights `(1, 1, 1, 2)` as `(-x₀, -x₁, -x₂, x₃)`, clearing
denominators and fixing the sign of `x₀` yields an exact `1`-to-`1` bijection between
`rationalPointsBoundedHeight d B ⊂ P1112` and the finite set `chartPoints d B` of primitive
integer triples `(X₀, X₁, X₂) ∈ ℤ_{>0} × ℤ_{≠0} × ℤ` (`gcd(X₀, |X₁|, |X₂|) = 1`) satisfying

`max(X₀ |X₁| max(X₀, |X₁|, |X₂|)², (X₀² - d X₂²)²) / gcd(X₀ |X₁|, (X₀² - d X₂²)²) ≤ B²`.

This module proves `rationalPointsBoundedHeight_eq_image` (identifying `rationalPointsBoundedHeight d B`
as the `Finset.image` of `chartPoints d B`, hence finite) and
`(rationalPointsBoundedHeight d B).ncard = #(chartPoints d B)` unconditionally for all `B : ℝ`.
-/

@[expose] public section

set_option autoImplicit false

open Finset
open scoped Classical

noncomputable section

namespace TruthMines.Results.DegreeTwoIndexTwoManin

/-- On an integral `7`-tuple `z : Fin 7 → ℤ`, `projHeight7` reduces directly to
`max_i |z_i| / gcd_i |z_i|`. -/
theorem projHeight7_intCast (z : Fin 7 → ℤ) :
    projHeight7 (fun i => (z i : ℚ)) =
      (Finset.univ.sup fun i => (z i).natAbs) / (Finset.univ.gcd fun i => (z i).natAbs) := by
  have hden : projClearDen (fun i => (z i : ℚ)) = 1 := by
    unfold projClearDen
    apply Nat.eq_one_of_dvd_one
    refine Finset.lcm_dvd fun i _ => ?_
    simp
  have hcoord : projClearedCoord (fun i => (z i : ℚ)) = fun i => (z i).natAbs := by
    funext i
    simp [projClearedCoord, hden]
  simp [projHeight7, hcoord]

/-- A non-square integer is nonzero. -/
lemma ne_zero_of_not_isSquare {d : ℤ} (hd : ¬ IsSquare d) : d ≠ 0 := by
  intro h0
  exact hd ⟨0, by rw [h0]; ring⟩

/-- If `¬ IsSquare d`, the binary quadratic norm `a² - d b²` over `ℚ` vanishes only at `(0, 0)`. -/
lemma rat_sq_sub_mul_sq_eq_zero {d : ℤ} (hd : ¬ IsSquare d) {a b : ℚ}
    (h : a ^ 2 - (d : ℚ) * b ^ 2 = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst hb
    have ha2 : a ^ 2 = 0 := by simpa using h
    exact ⟨sq_eq_zero_iff.mp ha2, rfl⟩
  · exfalso
    set r : ℚ := a / b
    have hr2 : r ^ 2 = (d : ℚ) := by
      dsimp [r]
      rw [div_pow, div_eq_iff (pow_ne_zero 2 hb)]
      linarith
    have hden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    have hq : ((r.num : ℚ) ^ 2) = (d : ℚ) * ((r.den : ℚ) ^ 2) := by
      rw [← Rat.num_div_den r, div_pow, div_eq_iff (pow_ne_zero 2 hden_ne)] at hr2
      exact hr2
    have hint : r.num ^ 2 = d * (r.den : ℤ) ^ 2 := by exact_mod_cast hq
    have hdvd_int : ((r.den : ℤ) ^ 2) ∣ r.num ^ 2 := ⟨d, by linarith⟩
    have hdvd_nat : r.den ^ 2 ∣ r.num.natAbs ^ 2 := by
      have := Int.natAbs_dvd_natAbs.mpr hdvd_int
      simpa [Int.natAbs_pow, Int.natAbs_natCast] using this
    have hcop_sq : Nat.Coprime (r.den ^ 2) (r.num.natAbs ^ 2) :=
      r.reduced.symm.pow 2 2
    have hden_sq_one : r.den ^ 2 = 1 :=
      Nat.eq_one_of_dvd_one (hcop_sq.dvd_of_dvd_mul_right (by simpa using hdvd_nat))
    have hden_int_sq : (r.den : ℤ) ^ 2 = 1 := by exact_mod_cast hden_sq_one
    rw [hden_int_sq, mul_one] at hint
    exact hd ⟨r.num, by linarith⟩

/-- On `S_d(ℚ)` for non-square `d`, lying off all five geometric `(-1)`-curves forces
`x₀ ≠ 0`, `x₁ ≠ 0`, `x₃ ≠ 0`, and `x₀² - d x₂² ≠ 0`. -/
lemma coords_ne_zero_of_onSurface_offExceptional {d : ℤ} (hd : ¬ IsSquare d)
    {x : P1112Coord} (hsurf : OnSurfaceCoord d x) (hoff : OffExceptionalCoord d x) :
    x.1.1 ≠ 0 ∧ x.1.2.1 ≠ 0 ∧ x.1.2.2.2 ≠ 0 ∧ x.1.1 ^ 2 - (d : ℚ) * x.1.2.2.1 ^ 2 ≠ 0 := by
  unfold OnSurfaceCoord at hsurf
  unfold OffExceptionalCoord at hoff
  have hd_q : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (ne_zero_of_not_isSquare hd)
  set x₀ : ℚ := x.1.1
  set x₁ : ℚ := x.1.2.1
  set x₂ : ℚ := x.1.2.2.1
  set x₃ : ℚ := x.1.2.2.2
  change x₀ * x₁ * x₃ = (x₀ ^ 2 - (d : ℚ) * x₂ ^ 2) ^ 2 at hsurf
  have hx0 : x₀ ≠ 0 := by
    intro h0
    have hsq : ((0 : ℚ) ^ 2 - (d : ℚ) * x₂ ^ 2) ^ 2 = 0 := by
      calc ((0 : ℚ) ^ 2 - (d : ℚ) * x₂ ^ 2) ^ 2
          = (x₀ ^ 2 - (d : ℚ) * x₂ ^ 2) ^ 2 := by rw [h0]
        _ = x₀ * x₁ * x₃ := hsurf.symm
        _ = 0 := by rw [h0, zero_mul, zero_mul]
    have hsub : (d : ℚ) * x₂ ^ 2 = 0 := by
      have := sq_eq_zero_iff.mp hsq
      linarith
    have hx2 : x₂ = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp hsub).resolve_left hd_q)
    exact hoff.1 ⟨h0, hx2⟩
  have hnorm : x₀ ^ 2 - (d : ℚ) * x₂ ^ 2 ≠ 0 := by
    intro h0
    exact hx0 (rat_sq_sub_mul_sq_eq_zero hd h0).1
  have hprod : x₀ * x₁ * x₃ ≠ 0 := by
    rw [hsurf]
    exact pow_ne_zero 2 hnorm
  have hx13 : x₀ * x₁ ≠ 0 := left_ne_zero_of_mul hprod
  exact ⟨hx0, right_ne_zero_of_mul hx13, right_ne_zero_of_mul hprod, hnorm⟩

/-! ### Canonical Primitive Integer Chart Triples -/

/-- Primitivity of an integer triple `(X₀, X₁, X₂) ∈ ℤ³`. -/
def IsPrimTriple (X : ℤ × ℤ × ℤ) : Prop :=
  Nat.gcd X.1.natAbs (Nat.gcd X.2.1.natAbs X.2.2.natAbs) = 1

/-- Canonical sign-fixed primitive chart triples `(X₀, X₁, X₂) ∈ ℤ_{>0} × ℤ_{≠0} × ℤ`. -/
def IsChartTriple (X : ℤ × ℤ × ℤ) : Prop :=
  0 < X.1 ∧ X.2.1 ≠ 0 ∧ IsPrimTriple X

/-- Projective `ℓ_∞` maximum `max(|X₀|, |X₁|, |X₂|)` of an integer triple. -/
def chartMax3 (X : ℤ × ℤ × ℤ) : ℕ :=
  max X.1.natAbs (max X.2.1.natAbs X.2.2.natAbs)

/-- Numerator `max(X₀ |X₁| max(|X₀|, |X₁|, |X₂|)², (X₀² - d X₂²)²)` of `H_{-2K_{S_d}}` on
canonical primitive chart triples. -/
def chartNum (d : ℤ) (X : ℤ × ℤ × ℤ) : ℕ :=
  max (X.1.natAbs * X.2.1.natAbs * (chartMax3 X) ^ 2)
    ((X.1 ^ 2 - d * X.2.2 ^ 2).natAbs ^ 2)

/-- Denominator `gcd(X₀ |X₁|, (X₀² - d X₂²)²)` of `H_{-2K_{S_d}}` on canonical primitive chart
triples. -/
def chartGcd (d : ℤ) (X : ℤ × ℤ × ℤ) : ℕ :=
  Nat.gcd (X.1.natAbs * X.2.1.natAbs) ((X.1 ^ 2 - d * X.2.2 ^ 2).natAbs ^ 2)

/-- Squared anticanonical height `H_{-2K_{S_d}} = chartNum / chartGcd ∈ ℕ` on canonical primitive
chart triples. -/
def chartHeightTwoK (d : ℤ) (X : ℤ × ℤ × ℤ) : ℕ :=
  chartNum d X / chartGcd d X

/-- Coordinate representative `[X₀ : X₁ : X₂ : (X₀² - d X₂²)² / (X₀ X₁)] ∈ ℚ⁴ \ {0}` attached to
an integer triple with `X₀ > 0`. -/
def tripleToCoord (d : ℤ) (X : ℤ × ℤ × ℤ) (hX0 : 0 < X.1) : P1112Coord :=
  ⟨((X.1 : ℚ), (X.2.1 : ℚ), (X.2.2 : ℚ),
      ((X.1 : ℚ) ^ 2 - (d : ℚ) * (X.2.2 : ℚ) ^ 2) ^ 2 / ((X.1 : ℚ) * (X.2.1 : ℚ))),
    by
      intro hzero
      have h1 : (X.1 : ℚ) = 0 := congrArg Prod.fst hzero
      have : X.1 = 0 := Int.cast_eq_zero.mp h1
      omega⟩

/-- Weighted projective point `P ∈ P1112` attached to `(X₀, X₁, X₂)` with `X₀ > 0`. -/
def tripleToPoint (d : ℤ) (X : ℤ × ℤ × ℤ) (hX0 : 0 < X.1) : P1112 :=
  Quotient.mk p1112Setoid (tripleToCoord d X hX0)

lemma tripleToPoint_onSurface_offExceptional {d : ℤ} (hd : ¬ IsSquare d)
    {X : ℤ × ℤ × ℤ} (hX : IsChartTriple X) :
    OnSurface d (tripleToPoint d X hX.1) ∧ OffExceptionalLines d (tripleToPoint d X hX.1) := by
  have hx0 : (X.1 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hX.1.ne'
  have hx1 : (X.2.1 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hX.2.1
  have hx01 : (X.1 : ℚ) * (X.2.1 : ℚ) ≠ 0 := mul_ne_zero hx0 hx1
  have hnorm : (X.1 : ℚ) ^ 2 - (d : ℚ) * (X.2.2 : ℚ) ^ 2 ≠ 0 := by
    intro h0
    exact hx0 (rat_sq_sub_mul_sq_eq_zero hd h0).1
  constructor
  · change OnSurfaceCoord d (tripleToCoord d X hX.1)
    unfold OnSurfaceCoord tripleToCoord
    dsimp
    exact mul_div_cancel₀ _ hx01
  · change OffExceptionalCoord d (tripleToCoord d X hX.1)
    unfold OffExceptionalCoord tripleToCoord
    dsimp
    exact ⟨fun h => hx0 h.1, fun h => hnorm h.2, fun h => hnorm h.2⟩

lemma tripleToPoint_injective (d : ℤ) {X Y : ℤ × ℤ × ℤ}
    (hX : IsChartTriple X) (hY : IsChartTriple Y)
    (heq : tripleToPoint d X hX.1 = tripleToPoint d Y hY.1) : X = Y := by
  have hrel : P1112Rel (tripleToCoord d X hX.1) (tripleToCoord d Y hY.1) :=
    Quotient.exact heq
  rcases hrel with ⟨c, h0, h1, h2, _⟩
  dsimp [tripleToCoord] at h0 h1 h2
  have hX0_pos_q : (0 : ℚ) < (X.1 : ℚ) := Int.cast_pos.mpr hX.1
  have hY0_pos_q : (0 : ℚ) < (Y.1 : ℚ) := Int.cast_pos.mpr hY.1
  have hc_pos : (0 : ℚ) < (c : ℚ) := by
    have : (c : ℚ) = (Y.1 : ℚ) / (X.1 : ℚ) := by
      rw [h0, mul_div_cancel_right₀ _ hX0_pos_q.ne']
    rw [this]
    exact div_pos hY0_pos_q hX0_pos_q
  set q : ℚ := (c : ℚ)
  have hqnum_pos : 0 < q.num := Rat.num_pos.mpr hc_pos
  set a : ℕ := q.num.natAbs
  set b : ℕ := q.den
  have ha_cast : (a : ℤ) = q.num := Int.natAbs_of_nonneg hqnum_pos.le
  have hb_ne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hscale_int : ∀ (u v : ℤ), (v : ℚ) = q * (u : ℚ) → (b : ℤ) * v = (a : ℤ) * u := by
    intro u v huv
    rw [← Rat.num_div_den q] at huv
    have hq' : (b : ℚ) * (v : ℚ) = (q.num : ℚ) * (u : ℚ) := by
      dsimp [b]
      field_simp [hb_ne] at huv
      linarith
    rw [ha_cast]
    exact_mod_cast hq'
  have hi0 := hscale_int X.1 Y.1 h0
  have hi1 := hscale_int X.2.1 Y.2.1 h1
  have hi2 := hscale_int X.2.2 Y.2.2 h2
  have hn0 : b * Y.1.natAbs = a * X.1.natAbs := by
    have := congrArg Int.natAbs hi0
    simpa [Int.natAbs_mul, Int.natAbs_natCast] using this
  have hn1 : b * Y.2.1.natAbs = a * X.2.1.natAbs := by
    have := congrArg Int.natAbs hi1
    simpa [Int.natAbs_mul, Int.natAbs_natCast] using this
  have hn2 : b * Y.2.2.natAbs = a * X.2.2.natAbs := by
    have := congrArg Int.natAbs hi2
    simpa [Int.natAbs_mul, Int.natAbs_natCast] using this
  have hgcd_eq : b = a := by
    calc b = b * 1 := (Nat.mul_one b).symm
      _ = b * Nat.gcd Y.1.natAbs (Nat.gcd Y.2.1.natAbs Y.2.2.natAbs) := by rw [hY.2.2]
      _ = Nat.gcd (b * Y.1.natAbs) (Nat.gcd (b * Y.2.1.natAbs) (b * Y.2.2.natAbs)) := by
          rw [Nat.gcd_mul_left, Nat.gcd_mul_left]
      _ = Nat.gcd (a * X.1.natAbs) (Nat.gcd (a * X.2.1.natAbs) (a * X.2.2.natAbs)) := by
          rw [hn0, hn1, hn2]
      _ = a * Nat.gcd X.1.natAbs (Nat.gcd X.2.1.natAbs X.2.2.natAbs) := by
          rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_left]
      _ = a * 1 := by rw [hX.2.2]
      _ = a := Nat.mul_one a
  have hcop : Nat.Coprime a b := q.reduced
  rw [hgcd_eq] at hcop
  have ha1 : a = 1 := by simpa using hcop
  have hb1 : b = 1 := by rw [hgcd_eq, ha1]
  rw [ha1, hb1] at hi0 hi1 hi2
  rcases X with ⟨X₀, X₁, X₂⟩
  rcases Y with ⟨Y₀, Y₁, Y₂⟩
  dsimp at hi0 hi1 hi2
  have h0' : X₀ = Y₀ := by linarith
  have h1' : X₁ = Y₁ := by linarith
  have h2' : X₂ = Y₂ := by linarith
  subst h0' h1' h2'
  rfl

lemma exists_chartTriple_of_onSurface_offExceptional {d : ℤ} (hd : ¬ IsSquare d)
    {P : P1112} (hsurf : OnSurface d P) (hoff : OffExceptionalLines d P) :
    ∃ (X : ℤ × ℤ × ℤ) (hX : IsChartTriple X), tripleToPoint d X hX.1 = P := by
  refine Quotient.inductionOn P (fun x hsurfx hoffx => ?_) hsurf hoff
  change OnSurfaceCoord d x at hsurfx
  change OffExceptionalCoord d x at hoffx
  have hne := coords_ne_zero_of_onSurface_offExceptional hd hsurfx hoffx
  rcases hne with ⟨hx0, hx1, _, _⟩
  set x₀ : ℚ := x.1.1
  set x₁ : ℚ := x.1.2.1
  set x₂ : ℚ := x.1.2.2.1
  set x₃ : ℚ := x.1.2.2.2
  have hx3_eq : x₃ = (x₀ ^ 2 - (d : ℚ) * x₂ ^ 2) ^ 2 / (x₀ * x₁) := by
    have hmul : (x₀ * x₁) * x₃ = (x₀ ^ 2 - (d : ℚ) * x₂ ^ 2) ^ 2 := by
      simpa [OnSurfaceCoord, x₀, x₁, x₂, x₃] using hsurfx
    exact eq_div_of_mul_eq (mul_ne_zero hx0 hx1) (by rw [mul_comm]; exact hmul)
  set D : ℕ := Nat.lcm x₀.den (Nat.lcm x₁.den x₂.den)
  have hD_pos : 0 < D :=
    Nat.lcm_pos x₀.den_pos (Nat.lcm_pos x₁.den_pos x₂.den_pos)
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  set m₀ : ℤ := x₀.num * ((D / x₀.den : ℕ) : ℤ)
  set m₁ : ℤ := x₁.num * ((D / x₁.den : ℕ) : ℤ)
  set m₂ : ℤ := x₂.num * ((D / x₂.den : ℕ) : ℤ)
  have hclear : ∀ (q : ℚ), q.den ∣ D →
      (((q.num * ((D / q.den : ℕ) : ℤ) : ℤ) : ℚ)) = (D : ℚ) * q := by
    intro q hdvd
    set k : ℕ := D / q.den
    have hD_eq : (D : ℚ) = (q.den : ℚ) * (k : ℚ) := by
      exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
    have hqden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    calc (((q.num * (k : ℤ) : ℤ) : ℚ))
        = (q.num : ℚ) * (k : ℚ) := by push_cast; rfl
      _ = ((q.den : ℚ) * (k : ℚ)) * ((q.num : ℚ) / (q.den : ℚ)) := by field_simp [hqden_ne]
      _ = (D : ℚ) * q := by rw [← hD_eq, Rat.num_div_den q]
  have hm0_q : (m₀ : ℚ) = (D : ℚ) * x₀ := hclear x₀ (Nat.dvd_lcm_left _ _)
  have hm1_q : (m₁ : ℚ) = (D : ℚ) * x₁ :=
    hclear x₁ ((Nat.dvd_lcm_left _ _).trans (Nat.dvd_lcm_right _ _))
  have hm2_q : (m₂ : ℚ) = (D : ℚ) * x₂ :=
    hclear x₂ ((Nat.dvd_lcm_right _ _).trans (Nat.dvd_lcm_right _ _))
  have hm0_ne : m₀ ≠ 0 := by
    intro h0
    apply mul_ne_zero hD_ne hx0
    rw [← hm0_q, h0, Int.cast_zero]
  have hm1_ne : m₁ ≠ 0 := by
    intro h0
    apply mul_ne_zero hD_ne hx1
    rw [← hm1_q, h0, Int.cast_zero]
  set g : ℕ := Nat.gcd m₀.natAbs (Nat.gcd m₁.natAbs m₂.natAbs)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hm0_ne)
  have hg_ne_q : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
  set ε : ℤ := if 0 < m₀ then 1 else -1
  have hε_ne : (ε : ℚ) ≠ 0 := by
    dsimp [ε]
    split_ifs <;> norm_num
  have hε_m0_pos : 0 < ε * m₀ := by
    dsimp [ε]
    split_ifs with hpos
    · simpa using hpos
    · have hm0_neg : m₀ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hm0_ne
      linarith
  have hε_abs : ∀ z : ℤ, (ε * z).natAbs = z.natAbs := by
    intro z
    dsimp [ε]
    split_ifs <;> simp
  have hg_dvd0 : (g : ℤ) ∣ ε * m₀ :=
    (Int.natCast_dvd.mpr (by rw [hε_abs]; exact Nat.gcd_dvd_left _ _))
  have hg_dvd1 : (g : ℤ) ∣ ε * m₁ :=
    (Int.natCast_dvd.mpr (by rw [hε_abs]; exact (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)))
  have hg_dvd2 : (g : ℤ) ∣ ε * m₂ :=
    (Int.natCast_dvd.mpr (by rw [hε_abs]; exact (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)))
  set X₀ : ℤ := (ε * m₀) / (g : ℤ)
  set X₁ : ℤ := (ε * m₁) / (g : ℤ)
  set X₂ : ℤ := (ε * m₂) / (g : ℤ)
  have hmul0 : (g : ℤ) * X₀ = ε * m₀ := Int.mul_ediv_cancel' hg_dvd0
  have hmul1 : (g : ℤ) * X₁ = ε * m₁ := Int.mul_ediv_cancel' hg_dvd1
  have hmul2 : (g : ℤ) * X₂ = ε * m₂ := Int.mul_ediv_cancel' hg_dvd2
  have hX0_pos : 0 < X₀ := by
    have hg_int_pos : (0 : ℤ) < (g : ℤ) := Int.natCast_pos.mpr hg_pos
    by_contra hnp
    have : (g : ℤ) * X₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hg_int_pos.le (not_lt.mp hnp)
    linarith
  have hX1_ne : X₁ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul1
    have : m₁.natAbs = 0 := by
      have := congrArg Int.natAbs hmul1.symm
      simpa [hε_abs] using this
    exact hm1_ne (Int.natAbs_eq_zero.mp this)
  have hprim : IsPrimTriple (X₀, X₁, X₂) := by
    unfold IsPrimTriple
    dsimp
    apply Nat.eq_of_mul_eq_mul_left hg_pos
    have ha0 : g * X₀.natAbs = m₀.natAbs := by
      have := congrArg Int.natAbs hmul0
      simpa [Int.natAbs_mul, Int.natAbs_natCast, hε_abs] using this
    have ha1 : g * X₁.natAbs = m₁.natAbs := by
      have := congrArg Int.natAbs hmul1
      simpa [Int.natAbs_mul, Int.natAbs_natCast, hε_abs] using this
    have ha2 : g * X₂.natAbs = m₂.natAbs := by
      have := congrArg Int.natAbs hmul2
      simpa [Int.natAbs_mul, Int.natAbs_natCast, hε_abs] using this
    calc g * Nat.gcd X₀.natAbs (Nat.gcd X₁.natAbs X₂.natAbs)
        = Nat.gcd (g * X₀.natAbs) (Nat.gcd (g * X₁.natAbs) (g * X₂.natAbs)) := by
            rw [Nat.gcd_mul_left, Nat.gcd_mul_left]
      _ = Nat.gcd m₀.natAbs (Nat.gcd m₁.natAbs m₂.natAbs) := by rw [ha0, ha1, ha2]
      _ = g * 1 := (Nat.mul_one g).symm
  have hX_chart : IsChartTriple (X₀, X₁, X₂) := ⟨hX0_pos, hX1_ne, hprim⟩
  refine ⟨(X₀, X₁, X₂), hX_chart, ?_⟩
  apply Quotient.sound
  set cval : ℚ := (g : ℚ) / ((ε : ℚ) * (D : ℚ))
  have hcval_ne : cval ≠ 0 := div_ne_zero hg_ne_q (mul_ne_zero hε_ne hD_ne)
  refine ⟨Units.mk0 cval hcval_ne, ?_, ?_, ?_, ?_⟩
  · dsimp [tripleToCoord, cval]
    have hq0 : (g : ℚ) * (X₀ : ℚ) = (ε : ℚ) * (m₀ : ℚ) := by exact_mod_cast hmul0
    rw [hm0_q] at hq0
    change x₀ = ((g : ℚ) / ((ε : ℚ) * (D : ℚ))) * (X₀ : ℚ)
    field_simp [hε_ne, hD_ne]
    linarith
  · dsimp [tripleToCoord, cval]
    have hq1 : (g : ℚ) * (X₁ : ℚ) = (ε : ℚ) * (m₁ : ℚ) := by exact_mod_cast hmul1
    rw [hm1_q] at hq1
    change x₁ = ((g : ℚ) / ((ε : ℚ) * (D : ℚ))) * (X₁ : ℚ)
    field_simp [hε_ne, hD_ne]
    linarith
  · dsimp [tripleToCoord, cval]
    have hq2 : (g : ℚ) * (X₂ : ℚ) = (ε : ℚ) * (m₂ : ℚ) := by exact_mod_cast hmul2
    rw [hm2_q] at hq2
    change x₂ = ((g : ℚ) / ((ε : ℚ) * (D : ℚ))) * (X₂ : ℚ)
    field_simp [hε_ne, hD_ne]
    linarith
  · dsimp [tripleToCoord, cval]
    have hq0 : x₀ = cval * (X₀ : ℚ) := by
      have h0' : (g : ℚ) * (X₀ : ℚ) = (ε : ℚ) * ((D : ℚ) * x₀) := by
        rw [← hm0_q]; exact_mod_cast hmul0
      dsimp [cval]; field_simp [hε_ne, hD_ne]; linarith
    have hq1 : x₁ = cval * (X₁ : ℚ) := by
      have h1' : (g : ℚ) * (X₁ : ℚ) = (ε : ℚ) * ((D : ℚ) * x₁) := by
        rw [← hm1_q]; exact_mod_cast hmul1
      dsimp [cval]; field_simp [hε_ne, hD_ne]; linarith
    have hq2 : x₂ = cval * (X₂ : ℚ) := by
      have h2' : (g : ℚ) * (X₂ : ℚ) = (ε : ℚ) * ((D : ℚ) * x₂) := by
        rw [← hm2_q]; exact_mod_cast hmul2
      dsimp [cval]; field_simp [hε_ne, hD_ne]; linarith
    change x₃ = cval ^ 2 *
      (((X₀ : ℚ) ^ 2 - (d : ℚ) * (X₂ : ℚ) ^ 2) ^ 2 / ((X₀ : ℚ) * (X₁ : ℚ)))
    have hX0q_ne : (X₀ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hX0_pos.ne'
    have hX1q_ne : (X₁ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hX1_ne
    rw [hx3_eq, hq0, hq1, hq2]
    field_simp [hcval_ne, hX0q_ne, hX1q_ne]

/-! ### Anticanonical Height on Primitive Chart Triples and Exact Counting Bijection -/

private lemma gcd_sq_eq_one_of_gcd_eq_one {a₀ a₁ a₂ : ℕ}
    (h : Nat.gcd a₀ (Nat.gcd a₁ a₂) = 1) :
    Nat.gcd (a₀ ^ 2) (Nat.gcd (a₁ ^ 2) (a₂ ^ 2)) = 1 := by
  by_contra hne
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
  have hp0 : p ∣ a₀ := hp.dvd_of_dvd_pow (hdvd.trans (Nat.gcd_dvd_left _ _))
  have hp12 : p ∣ Nat.gcd (a₁ ^ 2) (a₂ ^ 2) := hdvd.trans (Nat.gcd_dvd_right _ _)
  have hp1 : p ∣ a₁ := hp.dvd_of_dvd_pow (hp12.trans (Nat.gcd_dvd_left _ _))
  have hp2 : p ∣ a₂ := hp.dvd_of_dvd_pow (hp12.trans (Nat.gcd_dvd_right _ _))
  have hp_one : p ∣ 1 := by
    rw [← h]
    exact Nat.dvd_gcd hp0 (Nat.dvd_gcd hp1 hp2)
  exact hp.ne_one (Nat.eq_one_of_dvd_one hp_one)

/-- On any canonical primitive chart triple `X`, `heightTwoK` of its projective image equals
`chartHeightTwoK d X`. -/
theorem heightTwoK_tripleToPoint (d : ℤ) {X : ℤ × ℤ × ℤ} (hX : IsChartTriple X) :
    heightTwoK (tripleToPoint d X hX.1) = chartHeightTwoK d X := by
  change projHeight7 (veronese2K (tripleToCoord d X hX.1)) = chartHeightTwoK d X
  have hx0 : (X.1 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hX.1.ne'
  have hx1 : (X.2.1 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hX.2.1
  set cval : ℚ := (X.1 : ℚ) * (X.2.1 : ℚ)
  have hcval_ne : cval ≠ 0 := mul_ne_zero hx0 hx1
  set Z : Fin 7 → ℤ := fun
    | 0 => X.1 ^ 3 * X.2.1
    | 1 => X.1 * X.2.1 ^ 3
    | 2 => X.1 * X.2.1 * X.2.2 ^ 2
    | 3 => X.1 ^ 2 * X.2.1 ^ 2
    | 4 => X.1 ^ 2 * X.2.1 * X.2.2
    | 5 => X.1 * X.2.1 ^ 2 * X.2.2
    | 6 => (X.1 ^ 2 - d * X.2.2 ^ 2) ^ 2
  have hscale : (fun i : Fin 7 => ((Units.mk0 cval hcval_ne : ℚˣ) : ℚ) *
      veronese2K (tripleToCoord d X hX.1) i) = fun i : Fin 7 => (Z i : ℚ) := by
    funext i
    fin_cases i
    · dsimp [Z, cval, veronese2K, tripleToCoord]; push_cast; ring
    · dsimp [Z, cval, veronese2K, tripleToCoord]; push_cast; ring
    · dsimp [Z, cval, veronese2K, tripleToCoord]; push_cast; ring
    · dsimp [Z, cval, veronese2K, tripleToCoord]; push_cast; ring
    · dsimp [Z, cval, veronese2K, tripleToCoord]; push_cast; ring
    · dsimp [Z, cval, veronese2K, tripleToCoord]; push_cast; ring
    · dsimp [Z, cval, veronese2K, tripleToCoord]
      rw [mul_div_cancel₀ _ hcval_ne]
      push_cast; ring
  rw [← projHeight7_smul (Units.mk0 cval hcval_ne), hscale, projHeight7_intCast]
  set a₀ : ℕ := X.1.natAbs
  set a₁ : ℕ := X.2.1.natAbs
  set a₂ : ℕ := X.2.2.natAbs
  set a : ℕ := a₀ * a₁
  set b : ℕ := (X.1 ^ 2 - d * X.2.2 ^ 2).natAbs ^ 2
  have hZ0 : (Z 0).natAbs = a * a₀ ^ 2 := by
    dsimp [Z, a, a₀, a₁]; simp [Int.natAbs_mul, Int.natAbs_pow]; ring
  have hZ1 : (Z 1).natAbs = a * a₁ ^ 2 := by
    dsimp [Z, a, a₀, a₁]; simp [Int.natAbs_mul, Int.natAbs_pow]; ring
  have hZ2 : (Z 2).natAbs = a * a₂ ^ 2 := by
    dsimp [Z, a, a₀, a₁, a₂]; simp [Int.natAbs_mul, Int.natAbs_pow]
  have hZ3 : (Z 3).natAbs = a * (a₀ * a₁) := by
    dsimp [Z, a, a₀, a₁]; simp [Int.natAbs_mul, Int.natAbs_pow]; ring
  have hZ4 : (Z 4).natAbs = a * (a₀ * a₂) := by
    dsimp [Z, a, a₀, a₁, a₂]; simp [Int.natAbs_mul, Int.natAbs_pow]; ring
  have hZ5 : (Z 5).natAbs = a * (a₁ * a₂) := by
    dsimp [Z, a, a₀, a₁, a₂]; simp [Int.natAbs_mul, Int.natAbs_pow]; ring
  have hZ6 : (Z 6).natAbs = b := by
    dsimp [Z, b]; simp [Int.natAbs_pow]
  have hsup : (Finset.univ.sup fun i : Fin 7 => (Z i).natAbs) = chartNum d X := by
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      have hm0 : a₀ ≤ chartMax3 X := le_max_left _ _
      have hm12 : max a₁ a₂ ≤ chartMax3 X := le_max_right _ _
      have hm1 : a₁ ≤ chartMax3 X := le_trans (le_max_left _ _) hm12
      have hm2 : a₂ ≤ chartMax3 X := le_trans (le_max_right _ _) hm12
      fin_cases i
      · rw [hZ0]; exact le_trans (Nat.mul_le_mul_left a (Nat.pow_le_pow_left hm0 2)) (le_max_left _ _)
      · rw [hZ1]; exact le_trans (Nat.mul_le_mul_left a (Nat.pow_le_pow_left hm1 2)) (le_max_left _ _)
      · rw [hZ2]; exact le_trans (Nat.mul_le_mul_left a (Nat.pow_le_pow_left hm2 2)) (le_max_left _ _)
      · rw [hZ3]
        have : a₀ * a₁ ≤ (chartMax3 X) ^ 2 := by rw [sq]; exact Nat.mul_le_mul hm0 hm1
        exact le_trans (Nat.mul_le_mul_left a this) (le_max_left _ _)
      · rw [hZ4]
        have : a₀ * a₂ ≤ (chartMax3 X) ^ 2 := by rw [sq]; exact Nat.mul_le_mul hm0 hm2
        exact le_trans (Nat.mul_le_mul_left a this) (le_max_left _ _)
      · rw [hZ5]
        have : a₁ * a₂ ≤ (chartMax3 X) ^ 2 := by rw [sq]; exact Nat.mul_le_mul hm1 hm2
        exact le_trans (Nat.mul_le_mul_left a this) (le_max_left _ _)
      · rw [hZ6]; exact le_max_right _ _
    · unfold chartNum
      refine max_le ?_ ?_
      · unfold chartMax3
        rcases max_choice a₀ (max a₁ a₂) with h0 | h12
        · change a * (max a₀ (max a₁ a₂)) ^ 2 ≤ _
          rw [h0, ← hZ0]
          exact Finset.le_sup (f := fun i : Fin 7 => (Z i).natAbs) (Finset.mem_univ (0 : Fin 7))
        · rcases max_choice a₁ a₂ with h1 | h2
          · change a * (max a₀ (max a₁ a₂)) ^ 2 ≤ _
            rw [h12, h1, ← hZ1]
            exact Finset.le_sup (f := fun i : Fin 7 => (Z i).natAbs) (Finset.mem_univ (1 : Fin 7))
          · change a * (max a₀ (max a₁ a₂)) ^ 2 ≤ _
            rw [h12, h2, ← hZ2]
            exact Finset.le_sup (f := fun i : Fin 7 => (Z i).natAbs) (Finset.mem_univ (2 : Fin 7))
      · change b ≤ _
        rw [← hZ6]
        exact Finset.le_sup (f := fun i : Fin 7 => (Z i).natAbs) (Finset.mem_univ (6 : Fin 7))
  have hgcd : (Finset.univ.gcd fun i : Fin 7 => (Z i).natAbs) = chartGcd d X := by
    apply Nat.dvd_antisymm
    · have hd0 : (Finset.univ.gcd fun i : Fin 7 => (Z i).natAbs) ∣ (Z 0).natAbs :=
        Finset.gcd_dvd (Finset.mem_univ (0 : Fin 7))
      have hd1 : (Finset.univ.gcd fun i : Fin 7 => (Z i).natAbs) ∣ (Z 1).natAbs :=
        Finset.gcd_dvd (Finset.mem_univ (1 : Fin 7))
      have hd2 : (Finset.univ.gcd fun i : Fin 7 => (Z i).natAbs) ∣ (Z 2).natAbs :=
        Finset.gcd_dvd (Finset.mem_univ (2 : Fin 7))
      have hd6 : (Finset.univ.gcd fun i : Fin 7 => (Z i).natAbs) ∣ (Z 6).natAbs :=
        Finset.gcd_dvd (Finset.mem_univ (6 : Fin 7))
      rw [hZ0] at hd0; rw [hZ1] at hd1; rw [hZ2] at hd2; rw [hZ6] at hd6
      have hda : (Finset.univ.gcd fun i : Fin 7 => (Z i).natAbs) ∣ a := by
        have hd012 := Nat.dvd_gcd hd0 (Nat.dvd_gcd hd1 hd2)
        rw [Nat.gcd_mul_left, Nat.gcd_mul_left,
          gcd_sq_eq_one_of_gcd_eq_one hX.2.2, Nat.mul_one] at hd012
        exact hd012
      exact Nat.dvd_gcd hda hd6
    · refine Finset.dvd_gcd fun i _ => ?_
      have hga : chartGcd d X ∣ a := Nat.gcd_dvd_left _ _
      have hgb : chartGcd d X ∣ b := Nat.gcd_dvd_right _ _
      fin_cases i
      · rw [hZ0]; exact dvd_mul_of_dvd_left hga _
      · rw [hZ1]; exact dvd_mul_of_dvd_left hga _
      · rw [hZ2]; exact dvd_mul_of_dvd_left hga _
      · rw [hZ3]; exact dvd_mul_of_dvd_left hga _
      · rw [hZ4]; exact dvd_mul_of_dvd_left hga _
      · rw [hZ5]; exact dvd_mul_of_dvd_left hga _
      · rw [hZ6]; exact hgb
  rw [hsup, hgcd, chartHeightTwoK]

/-- For every chart triple `X`, `max(|X₀|, |X₁|, |X₂|)² ≤ chartHeightTwoK d X`. -/
lemma chartMax3_sq_le_chartHeightTwoK (d : ℤ) {X : ℤ × ℤ × ℤ} (hX : IsChartTriple X) :
    (chartMax3 X) ^ 2 ≤ chartHeightTwoK d X := by
  have ha_pos : 0 < X.1.natAbs * X.2.1.natAbs :=
    Nat.mul_pos (Int.natAbs_pos.mpr hX.1.ne') (Int.natAbs_pos.mpr hX.2.1)
  have hgcd_pos : 0 < chartGcd d X := Nat.gcd_pos_of_pos_left _ ha_pos
  have hgcd_le : chartGcd d X ≤ X.1.natAbs * X.2.1.natAbs :=
    Nat.le_of_dvd ha_pos (Nat.gcd_dvd_left _ _)
  have hdvd : chartGcd d X ∣ chartNum d X := by
    unfold chartNum
    rcases max_choice (X.1.natAbs * X.2.1.natAbs * (chartMax3 X) ^ 2)
        ((X.1 ^ 2 - d * X.2.2 ^ 2).natAbs ^ 2) with h1 | h2
    · rw [h1]; exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
    · rw [h2]; exact Nat.gcd_dvd_right _ _
  have hmul_le : (X.1.natAbs * X.2.1.natAbs) * (chartMax3 X) ^ 2 ≤
      (X.1.natAbs * X.2.1.natAbs) * chartHeightTwoK d X := by
    calc (X.1.natAbs * X.2.1.natAbs) * (chartMax3 X) ^ 2
        ≤ chartNum d X := le_max_left _ _
      _ = chartGcd d X * chartHeightTwoK d X := (Nat.mul_div_cancel' hdvd).symm
      _ ≤ (X.1.natAbs * X.2.1.natAbs) * chartHeightTwoK d X :=
          Nat.mul_le_mul_right _ hgcd_le
  exact Nat.le_of_mul_le_mul_left hmul_le ha_pos

/-- Enclosing integer box `[1, ⌊max 0 B⌋₊] × [-⌊max 0 B⌋₊, ⌊max 0 B⌋₊]²` for `chartPoints d B`. -/
def chartBox (B : ℝ) : Finset (ℤ × ℤ × ℤ) :=
  let N : ℤ := Nat.floor (max 0 B)
  (Finset.Icc 1 N) ×ˢ ((Finset.Icc (-N) N) ×ˢ (Finset.Icc (-N) N))

/-- Finite set of canonical primitive integer chart triples `(X₀, X₁, X₂)` representing
`U_d(ℚ)_{H ≤ B}`. -/
def chartPoints (d : ℤ) (B : ℝ) : Finset (ℤ × ℤ × ℤ) :=
  if B < 0 then ∅
  else
    (chartBox B).filter fun X =>
      IsChartTriple X ∧ (chartHeightTwoK d X : ℝ) ≤ B ^ 2

/-- Exact membership characterization of `chartPoints d B`, independent of `chartBox`. -/
theorem mem_chartPoints {d : ℤ} {B : ℝ} {X : ℤ × ℤ × ℤ} :
    X ∈ chartPoints d B ↔
      0 ≤ B ∧ IsChartTriple X ∧ (chartHeightTwoK d X : ℝ) ≤ B ^ 2 := by
  unfold chartPoints
  split_ifs with hB_neg
  · constructor
    · intro hmem; simp at hmem
    · rintro ⟨hB_nonneg, _⟩; linarith
  · have hB_nonneg : 0 ≤ B := not_lt.mp hB_neg
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨_, hX, hH⟩
      exact ⟨hB_nonneg, hX, hH⟩
    · rintro ⟨_, hX, hH⟩
      refine ⟨?_, hX, hH⟩
      have hmax_sq : ((chartMax3 X : ℝ)) ^ 2 ≤ B ^ 2 := by
        calc ((chartMax3 X : ℝ)) ^ 2
            = (((chartMax3 X) ^ 2 : ℕ) : ℝ) := by push_cast; ring
          _ ≤ (chartHeightTwoK d X : ℝ) := by
              exact_mod_cast chartMax3_sq_le_chartHeightTwoK d hX
          _ ≤ B ^ 2 := hH
      have hmax_le_B : (chartMax3 X : ℝ) ≤ B := by
        nlinarith [Nat.cast_nonneg (α := ℝ) (chartMax3 X)]
      have hmax_floor : chartMax3 X ≤ Nat.floor (max 0 B) := by
        rw [max_eq_right hB_nonneg]
        exact Nat.le_floor hmax_le_B
      have h0_le : X.1.natAbs ≤ Nat.floor (max 0 B) := le_trans (le_max_left _ _) hmax_floor
      have h12_le : max X.2.1.natAbs X.2.2.natAbs ≤ Nat.floor (max 0 B) :=
        le_trans (le_max_right _ _) hmax_floor
      have h1_le : X.2.1.natAbs ≤ Nat.floor (max 0 B) := le_trans (le_max_left _ _) h12_le
      have h2_le : X.2.2.natAbs ≤ Nat.floor (max 0 B) := le_trans (le_max_right _ _) h12_le
      have hX0_pos := hX.1
      unfold chartBox
      simp only [Finset.mem_product, Finset.mem_Icc]
      refine ⟨⟨?_, ?_⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩ <;> omega

/-- Total function embedding `ℤ³` into `P1112` on `X₀ > 0` (sending non-positive `X₀` to a dummy
point; injective and exact on `chartPoints d B`). -/
def chartPointMap (d : ℤ) (X : ℤ × ℤ × ℤ) : P1112 :=
  if h : 0 < X.1 then tripleToPoint d X h
  else Quotient.mk p1112Setoid ⟨(1, 0, 0, 0), by decide⟩

private lemma chartPointMap_of_pos (d : ℤ) {X : ℤ × ℤ × ℤ} (h : 0 < X.1) :
    chartPointMap d X = tripleToPoint d X h := by
  unfold chartPointMap
  exact dite_eq_left_of_eq_true (eq_true h)

lemma rationalPointsBoundedHeight_eq_image {d : ℤ} (hd : ¬ IsSquare d) (B : ℝ) :
    rationalPointsBoundedHeight d B =
      (((chartPoints d B).image (chartPointMap d) : Finset P1112) : Set P1112) := by
  ext P
  rw [Finset.coe_image]
  simp only [rationalPointsBoundedHeight, Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe,
    mem_chartPoints]
  constructor
  · rintro ⟨hsurf, hoff, hH⟩
    have hB_nonneg : 0 ≤ B := le_trans (Real.sqrt_nonneg _) hH
    obtain ⟨X, hX, rfl⟩ := exists_chartTriple_of_onSurface_offExceptional hd hsurf hoff
    refine ⟨X, ⟨hB_nonneg, hX, ?_⟩, chartPointMap_of_pos d hX.1⟩
    have hsq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (heightTwoK (tripleToPoint d X hX.1)))
    have hle_sq : (heightTwoK (tripleToPoint d X hX.1) : ℝ) ≤ B ^ 2 := by
      rw [← hsq]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hH 2
    rwa [heightTwoK_tripleToPoint d hX] at hle_sq
  · rintro ⟨X, ⟨hB_nonneg, hX, hH⟩, rfl⟩
    rw [chartPointMap_of_pos d hX.1]
    have hso := tripleToPoint_onSurface_offExceptional hd hX
    refine ⟨hso.1, hso.2, ?_⟩
    unfold anticanonicalHeight
    rw [heightTwoK_tripleToPoint d hX, ← Real.sqrt_sq hB_nonneg]
    exact Real.sqrt_le_sqrt hH

/-- Exact equality between `(rationalPointsBoundedHeight d B).ncard` and `#(chartPoints d B)`. -/
theorem ncard_rationalPointsBoundedHeight_eq {d : ℤ} (hd : ¬ IsSquare d) (B : ℝ) :
    (rationalPointsBoundedHeight d B).ncard = #(chartPoints d B) := by
  rw [rationalPointsBoundedHeight_eq_image hd B, Set.ncard_coe_finset]
  apply Finset.card_image_of_injOn
  intro X hX Y hY heq
  rw [Finset.mem_coe, mem_chartPoints] at hX hY
  rw [chartPointMap_of_pos d hX.2.1.1, chartPointMap_of_pos d hY.2.1.1] at heq
  exact tripleToPoint_injective d hX.2.1 hY.2.1 heq

end TruthMines.Results.DegreeTwoIndexTwoManin
