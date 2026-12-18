import TruthMines.Pi3CongruentSelmerAsymptotics.WeierstrassTwoDescent
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Local Kummer Images at `ℝ` and `ℚ_[ℓ]` for Complete Two-Descent on `E_{m, π/3}`

For `m : ℤ` (`m ≠ 0`), this module establishes:
1. Functoriality of `pi3KummerHom` along any field homomorphism `f : K →+* L`.
2. Exact characterization of `FieldSquareClass ℝ` and `im(pi3KummerHom)` over `ℝ` for `m > 0`
   and `m < 0`.
3. `p`-adic square-class criteria in `ℚ_[p]` via `hensels_lemma` (both for odd primes `p ≠ 2`
   and for `p = 2` modulo `8`).
4. Complete local Kummer image theorems over `ℚ_[ℓ]`:
   - unramified primes `ℓ ∤ 6 m` (via `pi3KummerHom_surjective_of_finite (F := ZMod ℓ)` + Hensel);
   - `ℓ = 2` for `m ≡ 5 (mod 8)` and `m ≡ 3 (mod 8)` (exact 8-element subgroups);
   - `ℓ = 3` for `3 ∤ m` (exact 4-element subgroup);
   - ramified odd primes `p > 3` with `padicValInt p m = 1` (exact 4-element `2`-torsion image).
-/

set_option autoImplicit false

namespace TruthMines.Pi3CongruentSelmerAsymptotics

open WeierstrassCurve WeierstrassCurve.Affine Polynomial

/-! ## Section 1: Functoriality of `pi3KummerHom` Along Field Homomorphisms -/

theorem six_mul_cast_ne_zero {K : Type*} [Field K] [CharZero K] {m : ℤ} (hm : m ≠ 0) :
    (6 : K) * (m : K) ≠ 0 :=
  mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hm)

/-- Product-group homomorphism on `Additive (FieldSquareClass K × FieldSquareClass K)` induced by
a field homomorphism `f : K →+* L`. -/
def pi3LocalMap {K L : Type*} [Field K] [Field L] (f : K →+* L) :
    Additive (FieldSquareClass K × FieldSquareClass K) →+
      Additive (FieldSquareClass L × FieldSquareClass L) where
  toFun c := Additive.ofMul
    (fieldSquareClassMap f (Additive.toMul c).1, fieldSquareClassMap f (Additive.toMul c).2)
  map_zero' := by
    change Additive.ofMul (fieldSquareClassMap f 1, fieldSquareClassMap f 1) = 0
    rw [map_one]
    rfl
  map_add' c₁ c₂ := by
    change Additive.ofMul
      (fieldSquareClassMap f ((Additive.toMul c₁).1 * (Additive.toMul c₂).1),
       fieldSquareClassMap f ((Additive.toMul c₁).2 * (Additive.toMul c₂).2)) = _
    rw [map_mul, map_mul]
    rfl

/-- Base-change map on affine points `E_{m, π/3}(K) → E_{m, π/3}(L)` along `f : K →+* L`. -/
def pi3PointMap {K L : Type*} [Field K] [Field L] (f : K →+* L) {m : ℤ}
    (hmK : (6 : K) * (m : K) ≠ 0) (hmL : (6 : L) * (m : L) ≠ 0) :
    (pi3CongruentCurve K m).toAffine.Point → (pi3CongruentCurve L m).toAffine.Point
  | 0 => 0
  | .some x y hns =>
      mkPi3Point hmL (f x) (f y) (by
        have heq := (pi3CongruentCurve_nonsingular_iff hmK x y).mp hns
        have hf := congrArg f heq
        simpa [map_pow, map_mul, map_add, map_sub, map_ofNat] using hf)

/-- `pi3KummerHom` commutes with base change along any field homomorphism `f : K →+* L`. -/
theorem pi3LocalMap_pi3KummerHom {K L : Type*} [Field K] [Field L] (f : K →+* L) {m : ℤ}
    (hmK : (6 : K) * (m : K) ≠ 0) (hmL : (6 : L) * (m : L) ≠ 0)
    (P : (pi3CongruentCurve K m).toAffine.Point) :
    pi3LocalMap f (pi3KummerHom hmK P) = pi3KummerHom hmL (pi3PointMap f hmK hmL P) := by
  rcases P with _ | ⟨x, y, hns⟩
  · change pi3LocalMap f 0 = pi3KummerHom hmL 0
    rw [map_zero, map_zero]
  · apply Additive.toMul.injective
    ext
    · change fieldSquareClassMap f (pi3KummerFirst hmK (.some x y hns)) =
        pi3KummerFirst hmL (pi3PointMap f hmK hmL (.some x y hns))
      dsimp only [pi3KummerFirst, pi3PointMap, mkPi3Point]
      by_cases hx : x + 3 * (m : K) = 0
      · have hfx : f x + 3 * (m : L) = 0 := by
          have := congrArg f hx
          simpa [map_add, map_mul, map_ofNat] using this
        rw [dite_eq_left_of_eq_true (eq_true hx), dite_eq_left_of_eq_true (eq_true hfx),
          fieldSquareClassMap_of]
        unfold fieldSquareClassOf
        congr 1; ext; simp [map_ofNat]
      · have hfx : f x + 3 * (m : L) ≠ 0 := by
          intro h0
          apply hx
          apply f.injective
          simpa [map_add, map_mul, map_ofNat] using h0
        rw [dite_eq_right_of_eq_false (eq_false hx), dite_eq_right_of_eq_false (eq_false hfx),
          fieldSquareClassMap_of]
        unfold fieldSquareClassOf
        congr 1; ext; simp [map_ofNat]
    · change fieldSquareClassMap f (pi3KummerSecond (.some x y hns)) =
        pi3KummerSecond (pi3PointMap f hmK hmL (.some x y hns))
      dsimp only [pi3KummerSecond, pi3PointMap, mkPi3Point]
      by_cases hx : x - (m : K) = 0
      · have hfx : f x - (m : L) = 0 := by
          have := congrArg f hx
          simpa [map_sub] using this
        rw [dite_eq_left_of_eq_true (eq_true hx), dite_eq_left_of_eq_true (eq_true hfx), map_one]
      · have hfx : f x - (m : L) ≠ 0 := by
          intro h0
          apply hx
          apply f.injective
          simpa [map_sub] using h0
        rw [dite_eq_right_of_eq_false (eq_false hx), dite_eq_right_of_eq_false (eq_false hfx),
          fieldSquareClassMap_of]
        unfold fieldSquareClassOf
        congr 1; ext; simp

/-! ## Section 2: Real Local Kummer Image `im(δ_{ℝ, m})` -/

theorem fieldSquareClassOf_real_eq_one_of_pos {a : ℝ} (ha : 0 < a) :
    fieldSquareClassOf a ha.ne' = 1 := by
  rw [fieldSquareClassOf_eq_one_iff]
  exact ⟨Real.sqrt a, (Real.sqrt_pos.mpr ha).ne', Real.sq_sqrt ha.le⟩

theorem fieldSquareClassOf_real_pos_of_eq_one {a : ℝ} (ha : a ≠ 0)
    (h1 : fieldSquareClassOf a ha = 1) : 0 < a := by
  rcases (fieldSquareClassOf_eq_one_iff ha).mp h1 with ⟨r, hr, rfl⟩
  exact sq_pos_of_ne_zero hr

theorem fieldSquareClassOf_real_eq_neg_one_of_neg {a : ℝ} (ha : a < 0) :
    fieldSquareClassOf a ha.ne = fieldSquareClassOf (-1 : ℝ) (by norm_num) := by
  have hpos : 0 < -a := neg_pos.mpr ha
  have hmul : a = (-1 : ℝ) * (-a) := by ring
  have hcongr : fieldSquareClassOf a ha.ne =
      fieldSquareClassOf ((-1 : ℝ) * (-a)) (mul_ne_zero (by norm_num) hpos.ne') := by
    unfold fieldSquareClassOf; congr 1; ext; exact hmul
  rw [hcongr, fieldSquareClassOf_mul (by norm_num) hpos.ne',
    fieldSquareClassOf_real_eq_one_of_pos hpos, mul_one]

/-- Complete characterization of `FieldSquareClass ℝ`: every class is either `1` or `[-1]`. -/
theorem fieldSquareClass_real_dichotomy (c : FieldSquareClass ℝ) :
    c = 1 ∨ c = fieldSquareClassOf (-1 : ℝ) (by norm_num) := by
  refine Quotient.inductionOn c fun u ↦ ?_
  have hne : (u : ℝ) ≠ 0 := Units.ne_zero u
  have heq : (QuotientGroup.mk u : FieldSquareClass ℝ) = fieldSquareClassOf (u : ℝ) hne := by
    unfold fieldSquareClassOf; congr 1; ext; rfl
  change (QuotientGroup.mk u : FieldSquareClass ℝ) = 1 ∨
    (QuotientGroup.mk u : FieldSquareClass ℝ) = fieldSquareClassOf (-1 : ℝ) (by norm_num)
  rw [heq]
  rcases lt_trichotomy (u : ℝ) 0 with hlt | h0 | hgt
  · exact Or.inr (fieldSquareClassOf_real_eq_neg_one_of_neg hlt)
  · exact (hne h0).elim
  · exact Or.inl (fieldSquareClassOf_real_eq_one_of_pos hgt)

theorem fieldSquareClass_real_neg_one_ne_one :
    fieldSquareClassOf (-1 : ℝ) (by norm_num) ≠ 1 := by
  intro h
  have := fieldSquareClassOf_real_pos_of_eq_one (by norm_num) h
  linarith

/-- For `m > 0`, `im(δ_{ℝ, m}) = {(1, 1), (1, [-1])}`, i.e. `c ∈ im(δ_{ℝ, m}) ↔ c.1 = 1`. -/
theorem mem_range_pi3KummerHom_real_pos {m : ℤ} (hm : 0 < m)
    (c : Additive (FieldSquareClass ℝ × FieldSquareClass ℝ)) :
    c ∈ (pi3KummerHom (six_mul_cast_ne_zero (K := ℝ) hm.ne')).range ↔
      (Additive.toMul c).1 = 1 := by
  classical
  have hm6 := six_mul_cast_ne_zero (K := ℝ) hm.ne'
  have hmR : (0 : ℝ) < (m : ℝ) := Int.cast_pos.mpr hm
  constructor
  · rintro ⟨P, rfl⟩
    change pi3KummerFirst hm6 P = 1
    rcases P with _ | ⟨x, y, hns⟩
    · rfl
    · dsimp only [pi3KummerFirst]
      split_ifs with hx
      · exact fieldSquareClassOf_real_eq_one_of_pos (by norm_num)
      · have heq := (pi3CongruentCurve_nonsingular_iff hm6 x y).mp hns
        have hpos : 0 < x + 3 * (m : ℝ) := by
          by_contra hle
          push Not at hle
          have hlt1 : x + 3 * (m : ℝ) < 0 := lt_of_le_of_ne hle hx
          have hlt0 : x < 0 := by linarith
          have hlt2 : x - (m : ℝ) < 0 := by linarith
          have hprod_neg : x * (x + 3 * (m : ℝ)) * (x - (m : ℝ)) < 0 :=
            mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hlt0 hlt1) hlt2
          linarith [sq_nonneg y]
        exact fieldSquareClassOf_real_eq_one_of_pos hpos
  · intro hc1
    rcases fieldSquareClass_real_dichotomy (Additive.toMul c).2 with hc2 | hc2
    · refine ⟨0, ?_⟩
      apply Additive.toMul.injective
      ext
      · exact hc1.symm
      · exact hc2.symm
    · refine ⟨pi3NegThreeTorsion hm6, ?_⟩
      apply Additive.toMul.injective
      ext
      · change pi3KummerFirst hm6 (pi3NegThreeTorsion hm6) = (Additive.toMul c).1
        rw [hc1]
        dsimp only [pi3KummerFirst, pi3NegThreeTorsion, mkPi3Point]
        have h0 : (-3 * (m : ℝ)) + 3 * (m : ℝ) = 0 := by ring
        rw [dite_eq_left_of_eq_true (eq_true h0)]
        exact fieldSquareClassOf_real_eq_one_of_pos (by norm_num)
      · change pi3KummerSecond (pi3NegThreeTorsion hm6) = (Additive.toMul c).2
        rw [hc2]
        dsimp only [pi3KummerSecond, pi3NegThreeTorsion, mkPi3Point]
        have hne : -3 * (m : ℝ) - (m : ℝ) ≠ 0 := by linarith
        rw [dite_eq_right_of_eq_false (eq_false hne)]
        exact fieldSquareClassOf_real_eq_neg_one_of_neg (by linarith)

/-- For `m < 0` (`m = -n`), `im(δ_{ℝ, m}) = {(1, 1), ([-1], 1)}`, i.e. `c ∈ im(δ_{ℝ, m}) ↔ c.2 = 1`. -/
theorem mem_range_pi3KummerHom_real_neg {m : ℤ} (hm : m < 0)
    (c : Additive (FieldSquareClass ℝ × FieldSquareClass ℝ)) :
    c ∈ (pi3KummerHom (six_mul_cast_ne_zero (K := ℝ) hm.ne)).range ↔
      (Additive.toMul c).2 = 1 := by
  classical
  have hm6 := six_mul_cast_ne_zero (K := ℝ) hm.ne
  have hmR : (m : ℝ) < 0 := Int.cast_lt_zero.mpr hm
  constructor
  · rintro ⟨P, rfl⟩
    change pi3KummerSecond P = 1
    rcases P with _ | ⟨x, y, hns⟩
    · rfl
    · dsimp only [pi3KummerSecond]
      split_ifs with hx
      · rfl
      · have heq := (pi3CongruentCurve_nonsingular_iff hm6 x y).mp hns
        have hpos : 0 < x - (m : ℝ) := by
          by_contra hle
          push Not at hle
          have hlt2 : x - (m : ℝ) < 0 := lt_of_le_of_ne hle hx
          have hlt0 : x < 0 := by linarith
          have hlt1 : x + 3 * (m : ℝ) < 0 := by linarith
          have hprod_neg : x * (x + 3 * (m : ℝ)) * (x - (m : ℝ)) < 0 :=
            mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hlt0 hlt1) hlt2
          linarith [sq_nonneg y]
        exact fieldSquareClassOf_real_eq_one_of_pos hpos
  · intro hc2
    rcases fieldSquareClass_real_dichotomy (Additive.toMul c).1 with hc1 | hc1
    · refine ⟨0, ?_⟩
      apply Additive.toMul.injective
      ext
      · exact hc1.symm
      · exact hc2.symm
    · refine ⟨pi3PosOneTorsion hm6, ?_⟩
      apply Additive.toMul.injective
      ext
      · change pi3KummerFirst hm6 (pi3PosOneTorsion hm6) = (Additive.toMul c).1
        rw [hc1]
        dsimp only [pi3KummerFirst, pi3PosOneTorsion, mkPi3Point]
        have hne : (m : ℝ) + 3 * (m : ℝ) ≠ 0 := by linarith
        rw [dite_eq_right_of_eq_false (eq_false hne)]
        exact fieldSquareClassOf_real_eq_neg_one_of_neg (by linarith)
      · change pi3KummerSecond (pi3PosOneTorsion hm6) = (Additive.toMul c).2
        rw [hc2]
        dsimp only [pi3KummerSecond, pi3PosOneTorsion, mkPi3Point]
        rw [dite_eq_left_of_eq_true (eq_true (sub_self _))]

/-! ## Section 3: `p`-adic Unit Extraction and Square-Class Isomorphisms via Hensel's Lemma -/

/-- Canonical `p`-adic unit `u ∈ ℤ_[p]ˣ` such that `x = u * p ^ (x.valuation)` in `ℚ_[p]`. -/
noncomputable def padicUnit {p : ℕ} [Fact p.Prime] (x : ℚ_[p]) (hx : x ≠ 0) : ℤ_[p]ˣ :=
  PadicInt.mkUnits (u := x * (p : ℚ_[p]) ^ (-x.valuation)) (by
    have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    rw [norm_mul, Padic.norm_eq_zpow_neg_valuation hx, norm_zpow, Padic.norm_p,
      inv_zpow, ← zpow_neg, neg_neg, ← zpow_add₀ hpR, neg_add_cancel, zpow_zero])

theorem padicUnit_coe_eq {p : ℕ} [Fact p.Prime] (x : ℚ_[p]) (hx : x ≠ 0) :
    ((padicUnit x hx : ℤ_[p]) : ℚ_[p]) = x * (p : ℚ_[p]) ^ (-x.valuation) := rfl

theorem padicUnit_mul_zpow {p : ℕ} [Fact p.Prime] (x : ℚ_[p]) (hx : x ≠ 0) :
    ((padicUnit x hx : ℤ_[p]) : ℚ_[p]) * (p : ℚ_[p]) ^ x.valuation = x := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [padicUnit_coe_eq, mul_assoc, ← zpow_add₀ hp0, neg_add_cancel, zpow_zero, mul_one]

theorem padicUnit_mul {p : ℕ} [Fact p.Prime] {x y : ℚ_[p]} (hx : x ≠ 0) (hy : y ≠ 0) :
    padicUnit (x * y) (mul_ne_zero hx hy) = padicUnit x hx * padicUnit y hy := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  apply Units.ext
  apply Subtype.ext
  change x * y * (p : ℚ_[p]) ^ (-(x * y).valuation) =
    (x * (p : ℚ_[p]) ^ (-x.valuation)) * (y * (p : ℚ_[p]) ^ (-y.valuation))
  rw [Padic.valuation_mul hx hy, neg_add, zpow_add₀ hp0]
  ring

theorem padicUnit_of_norm_eq_one {p : ℕ} [Fact p.Prime] {u : ℤ_[p]} (hu : ‖u‖ = 1) :
    (padicUnit (u : ℚ_[p]) (by
      intro h0
      rw [PadicInt.norm_def, h0, norm_zero] at hu
      norm_num at hu) : ℤ_[p]) = u := by
  have hne : (u : ℚ_[p]) ≠ 0 := by
    intro h0
    rw [PadicInt.norm_def, h0, norm_zero] at hu
    norm_num at hu
  have hval : (u : ℚ_[p]).valuation = 0 := by
    have hnorm : ‖(u : ℚ_[p])‖ = 1 := hu
    rw [Padic.norm_eq_zpow_neg_valuation hne] at hnorm
    have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
    have : -(u : ℚ_[p]).valuation = 0 := by
      have h0 : (p : ℝ) ^ (0 : ℤ) = 1 := zpow_zero _
      rw [← h0] at hnorm
      exact (zpow_right_strictMono₀ hp1).injective hnorm
    omega
  apply Subtype.ext
  change (u : ℚ_[p]) * (p : ℚ_[p]) ^ (-(u : ℚ_[p]).valuation) = (u : ℚ_[p])
  rw [hval, neg_zero, zpow_zero, mul_one]

private theorem padicInt_norm_lt_one_iff_toZMod_eq_zero {p : ℕ} [Fact p.Prime] (z : ℤ_[p]) :
    ‖z‖ < 1 ↔ PadicInt.toZMod z = 0 := by
  rw [← PadicInt.mem_nonunits, ← IsLocalRing.mem_maximalIdeal,
    ← PadicInt.ker_toZMod, RingHom.mem_ker]

/-- Hensel square criterion in `ℤ_[p]` for an odd prime `p ≠ 2`: a unit `u ∈ ℤ_[p]` (`‖u‖ = 1`)
is a square in `ℤ_[p]` iff `PadicInt.toZMod u` is a square in `ZMod p`. -/
theorem exists_sq_eq_padicInt_of_odd {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {u : ℤ_[p]} (hu : ‖u‖ = 1) :
    (∃ z : ℤ_[p], z ^ 2 = u) ↔ ∃ b : ZMod p, b ≠ 0 ∧ b ^ 2 = PadicInt.toZMod u := by
  have hu_mod : PadicInt.toZMod u ≠ 0 := by
    intro h0
    have hlt := (padicInt_norm_lt_one_iff_toZMod_eq_zero u).mpr h0
    linarith
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨PadicInt.toZMod z, ?_, by rw [map_pow]⟩
    intro hz0
    apply hu_mod
    rw [map_pow, hz0, zero_pow (by norm_num)]
  · rintro ⟨b, hb0, hb_sq⟩
    let a : ℤ_[p] := (b.val : ℤ_[p])
    have ha_mod : PadicInt.toZMod a = b := by
      dsimp [a]
      rw [map_natCast, ZMod.natCast_zmod_val]
    let F : Polynomial ℤ_[p] := X ^ 2 - C u
    have haeval : F.aeval a = a ^ 2 - u := by simp [F]
    have hderiv : F.derivative.aeval a = 2 * a := by
      have hd : F.derivative = C 2 * X := by
        simp only [F, derivative_sub, derivative_C, sub_zero, derivative_X_pow]
        norm_num
      rw [hd]
      simp
    have hF_lt : ‖F.aeval a‖ < 1 := by
      rw [haeval, padicInt_norm_lt_one_iff_toZMod_eq_zero,
        map_sub, map_pow, ha_mod, hb_sq, sub_self]
    have h2a_unit : ‖F.derivative.aeval a‖ = 1 := by
      rw [hderiv]
      by_contra hne1
      have hlt : ‖(2 * a : ℤ_[p])‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one _) hne1
      rw [padicInt_norm_lt_one_iff_toZMod_eq_zero, map_mul, map_ofNat, ha_mod] at hlt
      have h2_ne : (2 : ZMod p) ≠ 0 := by
        intro h20
        have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
        rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
        · exact (Fact.out : p.Prime).ne_one h1
        · exact hp2 h2
      exact mul_ne_zero h2_ne hb0 hlt
    have hhensel : ‖F.aeval a‖ < ‖F.derivative.aeval a‖ ^ 2 := by
      rw [h2a_unit, one_pow]; exact hF_lt
    obtain ⟨z, hz, -⟩ := hensels_lemma hhensel
    refine ⟨z, ?_⟩
    have hz' : z ^ 2 - u = 0 := by simpa [F] using hz
    exact sub_eq_zero.mp hz'

private theorem zmod8_odd_sq_eq_one (w : ZMod 8) (hw : ZMod.cast w ≠ (0 : ZMod 2)) :
    w ^ 2 = 1 := by
  fin_cases w
  · exact (hw rfl).elim
  · decide
  · exact (hw rfl).elim
  · decide
  · exact (hw rfl).elim
  · decide
  · exact (hw rfl).elim
  · decide

/-- Hensel square criterion in `ℤ_[2]`: a `2`-adic unit `u ∈ ℤ_[2]` (`‖u‖ = 1`) is a square in
`ℤ_[2]` iff `PadicInt.toZModPow 3 u = 1` in `ZMod 8`. -/
theorem exists_sq_eq_padicInt_two {u : ℤ_[2]} (hu : ‖u‖ = 1) :
    (∃ z : ℤ_[2], z ^ 2 = u) ↔ PadicInt.toZModPow 3 u = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  constructor
  · rintro ⟨z, rfl⟩
    have hz_norm : ‖z‖ = 1 := by
      have hsq : ‖z‖ ^ 2 = 1 := by rw [← norm_pow, hu]
      nlinarith [norm_nonneg z]
    have hz_mod2 : PadicInt.toZMod z ≠ 0 := by
      intro h0
      have hlt := (padicInt_norm_lt_one_iff_toZMod_eq_zero z).mpr h0
      linarith
    let w : ZMod (2 ^ 3) := PadicInt.toZModPow 3 z
    have hw_odd : ZMod.cast (w : ZMod 8) ≠ (0 : ZMod 2) := by
      have hcast := PadicInt.cast_toZModPow 1 3 (by norm_num) z
      intro h0
      apply hz_mod2
      have hmem : z ∈ RingHom.ker (PadicInt.toZModPow 1) := by
        rw [RingHom.mem_ker, ← hcast]
        exact h0
      rw [PadicInt.ker_toZModPow 1, pow_one, ← PadicInt.maximalIdeal_eq_span_p,
        ← PadicInt.ker_toZMod, RingHom.mem_ker] at hmem
      exact hmem
    change PadicInt.toZModPow 3 (z ^ 2) = 1
    rw [map_pow]
    exact zmod8_odd_sq_eq_one w hw_odd
  · intro hu8
    let F : Polynomial ℤ_[2] := X ^ 2 - C u
    let a : ℤ_[2] := 1
    have haeval : F.aeval a = 1 - u := by simp [F, a]
    have hderiv : F.derivative.aeval a = ((2 : ℕ) : ℤ_[2]) := by
      have hd : F.derivative = C 2 * X := by
        simp only [F, derivative_sub, derivative_C, sub_zero, derivative_X_pow]
        norm_num
      rw [hd]
      simp [a]
    have hmem : (1 - u : ℤ_[2]) ∈ Ideal.span {((2 : ℕ) : ℤ_[2]) ^ 3} := by
      have hker := PadicInt.ker_toZModPow (p := 2) 3
      have hm : (1 - u : ℤ_[2]) ∈ RingHom.ker (PadicInt.toZModPow 3) := by
        rw [RingHom.mem_ker, map_sub, map_one, hu8, sub_self]
      rwa [hker] at hm
    have hle : ‖F.aeval a‖ ≤ ((2 : ℕ) : ℝ) ^ (-3 : ℤ) := by
      rw [haeval]
      exact (PadicInt.norm_le_pow_iff_mem_span_pow (p := 2) (1 - u) 3).mpr hmem
    have hderiv_norm : ‖F.derivative.aeval a‖ = (2 : ℝ) ^ (-1 : ℤ) := by
      rw [hderiv, PadicInt.norm_p]
      norm_num
    have hhensel : ‖F.aeval a‖ < ‖F.derivative.aeval a‖ ^ 2 := by
      rw [hderiv_norm]
      calc
        ‖F.aeval a‖ ≤ ((2 : ℕ) : ℝ) ^ (-3 : ℤ) := hle
        _ < ((2 : ℝ) ^ (-1 : ℤ)) ^ 2 := by norm_num
    obtain ⟨z, hz, -⟩ := hensels_lemma hhensel
    refine ⟨z, ?_⟩
    have hz' : z ^ 2 - u = 0 := by simpa [F] using hz
    exact sub_eq_zero.mp hz'

/-- Valuation parity homomorphism `FieldSquareClass ℚ_[p] →* Multiplicative (ZMod 2)`. -/
noncomputable def padicValParity {p : ℕ} [Fact p.Prime] :
    FieldSquareClass ℚ_[p] →* Multiplicative (ZMod 2) :=
  QuotientGroup.lift (fieldSquareSubgroup ℚ_[p])
    { toFun := fun u : (ℚ_[p])ˣ ↦ Multiplicative.ofAdd (((u : ℚ_[p]).valuation : ZMod 2))
      map_one' := by simp
      map_mul' := fun u v ↦ by
        change Multiplicative.ofAdd ((((u * v : (ℚ_[p])ˣ) : ℚ_[p]).valuation : ZMod 2)) =
          Multiplicative.ofAdd (((u : ℚ_[p]).valuation : ZMod 2) + ((v : ℚ_[p]).valuation : ZMod 2))
        rw [Units.val_mul, Padic.valuation_mul (Units.ne_zero u) (Units.ne_zero v), Int.cast_add] }
    (by
      rintro _ ⟨v, rfl⟩
      change Multiplicative.ofAdd ((((v ^ 2 : (ℚ_[p])ˣ) : ℚ_[p]).valuation : ZMod 2)) = 1
      rw [Units.val_pow_eq_pow_val, Padic.valuation_pow, Nat.cast_ofNat, Int.cast_mul]
      have h20 : ((2 : ℤ) : ZMod 2) = 0 := rfl
      rw [h20, zero_mul]
      rfl)

@[simp] theorem padicValParity_of {p : ℕ} [Fact p.Prime] {x : ℚ_[p]} (hx : x ≠ 0) :
    padicValParity (fieldSquareClassOf x hx) = Multiplicative.ofAdd ((x.valuation : ZMod 2)) :=
  rfl

theorem padicInt_toZMod_padicUnit_ne_zero {p : ℕ} [Fact p.Prime] {x : ℚ_[p]} (hx : x ≠ 0) :
    PadicInt.toZMod (padicUnit x hx : ℤ_[p]) ≠ 0 := by
  intro h0
  have hnorm : ‖(padicUnit x hx : ℤ_[p])‖ = 1 := PadicInt.norm_units _
  have hlt := (padicInt_norm_lt_one_iff_toZMod_eq_zero (padicUnit x hx : ℤ_[p])).mpr h0
  linarith

/-- Residue-unit square-class homomorphism `FieldSquareClass ℚ_[p] →* FieldSquareClass (ZMod p)`. -/
noncomputable def padicUnitClassHom {p : ℕ} [Fact p.Prime] :
    FieldSquareClass ℚ_[p] →* FieldSquareClass (ZMod p) :=
  QuotientGroup.lift (fieldSquareSubgroup ℚ_[p])
    { toFun := fun u : (ℚ_[p])ˣ ↦
        fieldSquareClassOf (PadicInt.toZMod (padicUnit (u : ℚ_[p]) (Units.ne_zero u) : ℤ_[p]))
          (padicInt_toZMod_padicUnit_ne_zero (Units.ne_zero u))
      map_one' := by
        have h1 : (padicUnit (1 : ℚ_[p]) one_ne_zero : ℤ_[p]) = 1 := by
          simpa using padicUnit_of_norm_eq_one (p := p) (u := 1) norm_one
        have h1_mod : PadicInt.toZMod (padicUnit (1 : ℚ_[p]) one_ne_zero : ℤ_[p]) = 1 := by
          rw [h1, map_one]
        change fieldSquareClassOf (PadicInt.toZMod (padicUnit (1 : ℚ_[p]) one_ne_zero : ℤ_[p]))
          (padicInt_toZMod_padicUnit_ne_zero one_ne_zero) = 1
        have hcongr : fieldSquareClassOf
            (PadicInt.toZMod (padicUnit (1 : ℚ_[p]) one_ne_zero : ℤ_[p]))
            (padicInt_toZMod_padicUnit_ne_zero one_ne_zero) =
            fieldSquareClassOf ((1 : ZMod p) ^ 2) (pow_ne_zero 2 one_ne_zero) := by
          unfold fieldSquareClassOf; congr 1; ext; exact h1_mod.trans (one_pow 2).symm
        rw [hcongr, fieldSquareClassOf_sq one_ne_zero]
      map_mul' := fun u v ↦ by
        change fieldSquareClassOf (PadicInt.toZMod (padicUnit ((u : ℚ_[p]) * (v : ℚ_[p]))
            (mul_ne_zero (Units.ne_zero u) (Units.ne_zero v)) : ℤ_[p])) _ =
          fieldSquareClassOf (PadicInt.toZMod (padicUnit (u : ℚ_[p]) (Units.ne_zero u) : ℤ_[p])) _ *
            fieldSquareClassOf (PadicInt.toZMod (padicUnit (v : ℚ_[p]) (Units.ne_zero v) : ℤ_[p])) _
        rw [← fieldSquareClassOf_mul]
        unfold fieldSquareClassOf
        congr 1; ext
        have hmul := padicUnit_mul (Units.ne_zero u) (Units.ne_zero v)
        have hval : (padicUnit ((u : ℚ_[p]) * (v : ℚ_[p]))
            (mul_ne_zero (Units.ne_zero u) (Units.ne_zero v)) : ℤ_[p]) =
            (padicUnit (u : ℚ_[p]) (Units.ne_zero u) : ℤ_[p]) *
              (padicUnit (v : ℚ_[p]) (Units.ne_zero v) : ℤ_[p]) :=
          congrArg Units.val hmul
        simp [hval, map_mul] }
    (by
      rintro _ ⟨v, rfl⟩
      change fieldSquareClassOf
        (PadicInt.toZMod (padicUnit (((v ^ 2 : (ℚ_[p])ˣ) : ℚ_[p]))
          (Units.ne_zero (v ^ 2)) : ℤ_[p]))
        (padicInt_toZMod_padicUnit_ne_zero (Units.ne_zero (v ^ 2))) = 1
      have hmul := padicUnit_mul (Units.ne_zero v) (Units.ne_zero v)
      have hval : (padicUnit (((v ^ 2 : (ℚ_[p])ˣ) : ℚ_[p])) (Units.ne_zero (v ^ 2)) : ℤ_[p]) =
          (padicUnit (v : ℚ_[p]) (Units.ne_zero v) : ℤ_[p]) ^ 2 := by
        simpa [sq] using congrArg Units.val hmul
      have hmod : PadicInt.toZMod (padicUnit (((v ^ 2 : (ℚ_[p])ˣ) : ℚ_[p]))
            (Units.ne_zero (v ^ 2)) : ℤ_[p]) =
          (PadicInt.toZMod (padicUnit (v : ℚ_[p]) (Units.ne_zero v) : ℤ_[p])) ^ 2 := by
        rw [hval, map_pow]
      have hcongr : fieldSquareClassOf
          (PadicInt.toZMod (padicUnit (((v ^ 2 : (ℚ_[p])ˣ) : ℚ_[p]))
            (Units.ne_zero (v ^ 2)) : ℤ_[p]))
          (padicInt_toZMod_padicUnit_ne_zero (Units.ne_zero (v ^ 2))) =
          fieldSquareClassOf
            ((PadicInt.toZMod (padicUnit (v : ℚ_[p]) (Units.ne_zero v) : ℤ_[p])) ^ 2)
            (pow_ne_zero 2 (padicInt_toZMod_padicUnit_ne_zero (Units.ne_zero v))) := by
        unfold fieldSquareClassOf; congr 1; ext; exact hmod
      rw [hcongr, fieldSquareClassOf_sq (padicInt_toZMod_padicUnit_ne_zero (Units.ne_zero v))])

@[simp] theorem padicUnitClassHom_of {p : ℕ} [Fact p.Prime] {x : ℚ_[p]} (hx : x ≠ 0) :
    padicUnitClassHom (fieldSquareClassOf x hx) =
      fieldSquareClassOf (PadicInt.toZMod (padicUnit x hx : ℤ_[p]))
        (padicInt_toZMod_padicUnit_ne_zero hx) := rfl

private theorem int_cast_zmod2_eq_zero_iff_even (n : ℤ) :
    (n : ZMod 2) = 0 ↔ Even n := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_ofNat, even_iff_two_dvd]

/-- Complete equality criterion in `FieldSquareClass ℚ_[p]` for any odd prime `p ≠ 2`. -/
theorem fieldSquareClass_padic_odd_eq_one_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (c : FieldSquareClass ℚ_[p]) :
    c = 1 ↔ padicValParity c = 1 ∧ padicUnitClassHom c = 1 := by
  constructor
  · rintro rfl
    exact ⟨map_one _, map_one _⟩
  · refine QuotientGroup.induction_on c fun u ⟨hv, hu⟩ ↦ ?_
    have hne : (u : ℚ_[p]) ≠ 0 := Units.ne_zero u
    have hc : (QuotientGroup.mk u : FieldSquareClass ℚ_[p]) = fieldSquareClassOf (u : ℚ_[p]) hne :=
      by unfold fieldSquareClassOf; congr 1; ext; rfl
    rw [hc] at hv hu ⊢
    rw [padicValParity_of] at hv
    have hv0 : ((u : ℚ_[p]).valuation : ZMod 2) = 0 := Additive.ofMul.injective hv
    obtain ⟨k, hk⟩ := (int_cast_zmod2_eq_zero_iff_even _).mp hv0
    rw [padicUnitClassHom_of, fieldSquareClassOf_eq_one_iff] at hu
    have hnorm : ‖(padicUnit (u : ℚ_[p]) hne : ℤ_[p])‖ = 1 := PadicInt.norm_units _
    obtain ⟨z, hz⟩ := (exists_sq_eq_padicInt_of_odd hp2 hnorm).mpr hu
    rw [fieldSquareClassOf_eq_one_iff]
    let r : ℚ_[p] := (z : ℚ_[p]) * (p : ℚ_[p]) ^ k
    have hsq : r ^ 2 = (u : ℚ_[p]) := by
      have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
      dsimp [r]
      rw [mul_pow, sq ((p : ℚ_[p]) ^ k), ← zpow_add₀ hp0, ← hk]
      have hzQ : (z : ℚ_[p]) ^ 2 = ((padicUnit (u : ℚ_[p]) hne : ℤ_[p]) : ℚ_[p]) := by
        simpa only [PadicInt.coe_pow] using congrArg (fun w : ℤ_[p] ↦ (w : ℚ_[p])) hz
      rw [hzQ, padicUnit_mul_zpow]
    refine ⟨r, ?_, hsq⟩
    intro hr0
    rw [hr0, zero_pow (by norm_num)] at hsq
    exact hne hsq.symm

theorem fieldSquareClass_padic_odd_ext {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {c₁ c₂ : FieldSquareClass ℚ_[p]}
    (hv : padicValParity c₁ = padicValParity c₂)
    (hu : padicUnitClassHom c₁ = padicUnitClassHom c₂) :
    c₁ = c₂ := by
  have h1 : c₁ * c₂ = 1 := by
    rw [fieldSquareClass_padic_odd_eq_one_iff hp2, map_mul, map_mul, hv, hu]
    refine ⟨?_, fieldSquareClass_mul_self _⟩
    change Multiplicative.ofAdd (Additive.toMul (padicValParity c₂) +
      Additive.toMul (padicValParity c₂)) = 1
    have h2 : ∀ a : ZMod 2, a + a = 0 := by intro a; fin_cases a <;> rfl
    rw [h2]; rfl
  calc
    c₁ = c₁ * (c₂ * c₂) := by rw [fieldSquareClass_mul_self, mul_one]
    _ = (c₁ * c₂) * c₂ := (mul_assoc c₁ c₂ c₂).symm
    _ = c₂ := by rw [h1, one_mul]

/-- Mod-`8` `2`-adic unit invariant `FieldSquareClass ℚ_[2] → ZMod 8`. -/
noncomputable def padicTwoUnitMod8 : FieldSquareClass ℚ_[2] → ZMod 8 :=
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  Quotient.lift
    (fun u : (ℚ_[2])ˣ ↦
      (PadicInt.toZModPow 3 (padicUnit (u : ℚ_[2]) (Units.ne_zero u) : ℤ_[2]) : ZMod 8))
    (fun u v huv ↦ by
      have hrel : u⁻¹ * v ∈ fieldSquareSubgroup ℚ_[2] := QuotientGroup.leftRel_apply.mp huv
      rcases hrel with ⟨w, hw⟩
      have hv_eq : v = u * w ^ 2 := by rw [hw, mul_inv_cancel_left]
      subst hv_eq
      have hmul1 := padicUnit_mul (Units.ne_zero u) (Units.ne_zero (w ^ 2))
      have hmul2 := padicUnit_mul (Units.ne_zero w) (Units.ne_zero w)
      have hval : (padicUnit (((u * w ^ 2 : (ℚ_[2])ˣ) : ℚ_[2]))
          (Units.ne_zero (u * w ^ 2)) : ℤ_[2]) =
          (padicUnit (u : ℚ_[2]) (Units.ne_zero u) : ℤ_[2]) *
            (padicUnit (w : ℚ_[2]) (Units.ne_zero w) : ℤ_[2]) ^ 2 := by
        have h1 : (padicUnit (((u * w ^ 2 : (ℚ_[2])ˣ) : ℚ_[2]))
            (Units.ne_zero (u * w ^ 2)) : ℤ_[2]) =
            (padicUnit (u : ℚ_[2]) (Units.ne_zero u) : ℤ_[2]) *
              (padicUnit (((w ^ 2 : (ℚ_[2])ˣ) : ℚ_[2])) (Units.ne_zero (w ^ 2)) : ℤ_[2]) :=
          congrArg Units.val hmul1
        have h2 : (padicUnit (((w ^ 2 : (ℚ_[2])ˣ) : ℚ_[2])) (Units.ne_zero (w ^ 2)) : ℤ_[2]) =
            (padicUnit (w : ℚ_[2]) (Units.ne_zero w) : ℤ_[2]) ^ 2 := by
          simpa [sq] using congrArg Units.val hmul2
        rw [h1, h2]
      have hw_sq : PadicInt.toZModPow 3
          ((padicUnit (w : ℚ_[2]) (Units.ne_zero w) : ℤ_[2]) ^ 2) = 1 :=
        (exists_sq_eq_padicInt_two (by
          rw [norm_pow, PadicInt.norm_units, one_pow])).mp ⟨_, rfl⟩
      change (PadicInt.toZModPow 3 (padicUnit (u : ℚ_[2]) (Units.ne_zero u) : ℤ_[2]) : ZMod 8) =
        (PadicInt.toZModPow 3 (padicUnit (((u * w ^ 2 : (ℚ_[2])ˣ) : ℚ_[2]))
          (Units.ne_zero (u * w ^ 2)) : ℤ_[2]) : ZMod 8)
      rw [hval, map_mul, hw_sq, mul_one])

@[simp] theorem padicTwoUnitMod8_of [Fact (Nat.Prime 2)] {x : ℚ_[2]} (hx : x ≠ 0) :
    padicTwoUnitMod8 (fieldSquareClassOf x hx) =
      (PadicInt.toZModPow (p := 2) 3 (padicUnit (p := 2) x hx : ℤ_[2]) : ZMod 8) := rfl

theorem padicTwoUnitMod8_one : padicTwoUnitMod8 1 = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 : (padicUnit (1 : ℚ_[2]) one_ne_zero : ℤ_[2]) = 1 :=
    padicUnit_of_norm_eq_one (u := 1) norm_one
  change (PadicInt.toZModPow 3 (padicUnit (1 : ℚ_[2]) one_ne_zero : ℤ_[2]) : ZMod 8) = 1
  rw [h1, map_one]

theorem padicTwoUnitMod8_mul (c₁ c₂ : FieldSquareClass ℚ_[2]) :
    padicTwoUnitMod8 (c₁ * c₂) = padicTwoUnitMod8 c₁ * padicTwoUnitMod8 c₂ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine Quotient.inductionOn₂ c₁ c₂ fun u v ↦ ?_
  have hmul := padicUnit_mul (Units.ne_zero u) (Units.ne_zero v)
  have hval : (padicUnit (((u * v : (ℚ_[2])ˣ) : ℚ_[2])) (Units.ne_zero (u * v)) : ℤ_[2]) =
      (padicUnit (u : ℚ_[2]) (Units.ne_zero u) : ℤ_[2]) *
        (padicUnit (v : ℚ_[2]) (Units.ne_zero v) : ℤ_[2]) :=
    congrArg Units.val hmul
  change (PadicInt.toZModPow 3
      (padicUnit (((u * v : (ℚ_[2])ˣ) : ℚ_[2])) (Units.ne_zero (u * v)) : ℤ_[2]) : ZMod 8) = _
  rw [hval, map_mul]
  rfl

/-- Complete equality criterion in `FieldSquareClass ℚ_[2]`. -/
theorem fieldSquareClass_padic_two_eq_one_iff [Fact (Nat.Prime 2)] (c : FieldSquareClass ℚ_[2]) :
    c = 1 ↔ padicValParity c = 1 ∧ padicTwoUnitMod8 c = 1 := by
  constructor
  · rintro rfl
    exact ⟨map_one _, padicTwoUnitMod8_one⟩
  · refine QuotientGroup.induction_on c fun u ⟨hv, hu⟩ ↦ ?_
    have hne : (u : ℚ_[2]) ≠ 0 := Units.ne_zero u
    have hc : (QuotientGroup.mk u : FieldSquareClass ℚ_[2]) = fieldSquareClassOf (u : ℚ_[2]) hne :=
      by unfold fieldSquareClassOf; congr 1; ext; rfl
    rw [hc] at hv hu ⊢
    rw [padicValParity_of] at hv
    have hv0 : ((u : ℚ_[2]).valuation : ZMod 2) = 0 := Additive.ofMul.injective hv
    obtain ⟨k, hk⟩ := (int_cast_zmod2_eq_zero_iff_even _).mp hv0
    have hnorm : ‖(padicUnit (u : ℚ_[2]) hne : ℤ_[2])‖ = 1 := PadicInt.norm_units _
    obtain ⟨z, hz⟩ := (exists_sq_eq_padicInt_two hnorm).mpr hu
    rw [fieldSquareClassOf_eq_one_iff]
    let r : ℚ_[2] := (z : ℚ_[2]) * (2 : ℚ_[2]) ^ k
    have hsq : r ^ 2 = (u : ℚ_[2]) := by
      have h20 : (2 : ℚ_[2]) ≠ 0 := by norm_num
      dsimp [r]
      rw [mul_pow, sq ((2 : ℚ_[2]) ^ k), ← zpow_add₀ h20, ← hk]
      have hzQ : (z : ℚ_[2]) ^ 2 = ((padicUnit (u : ℚ_[2]) hne : ℤ_[2]) : ℚ_[2]) := by
        simpa only [PadicInt.coe_pow] using congrArg (fun w : ℤ_[2] ↦ (w : ℚ_[2])) hz
      rw [hzQ]
      exact padicUnit_mul_zpow (p := 2) (u : ℚ_[2]) hne
    refine ⟨r, ?_, hsq⟩
    intro hr0
    rw [hr0, zero_pow (by norm_num)] at hsq
    exact hne hsq.symm

theorem fieldSquareClass_padic_two_ext [Fact (Nat.Prime 2)]
    {c₁ c₂ : FieldSquareClass ℚ_[2]}
    (hv : padicValParity c₁ = padicValParity c₂)
    (hu : padicTwoUnitMod8 c₁ = padicTwoUnitMod8 c₂) :
    c₁ = c₂ := by
  have h1 : c₁ * c₂ = 1 := by
    rw [fieldSquareClass_padic_two_eq_one_iff, map_mul, padicTwoUnitMod8_mul, hv, hu]
    refine ⟨?_, ?_⟩
    · change Multiplicative.ofAdd (Additive.toMul (padicValParity c₂) +
        Additive.toMul (padicValParity c₂)) = 1
      have h2 : ∀ a : ZMod 2, a + a = 0 := by intro a; fin_cases a <;> rfl
      rw [h2]; rfl
    · rw [← padicTwoUnitMod8_mul, fieldSquareClass_mul_self, padicTwoUnitMod8_one]
  calc
    c₁ = c₁ * (c₂ * c₂) := by rw [fieldSquareClass_mul_self, mul_one]
    _ = (c₁ * c₂) * c₂ := (mul_assoc c₁ c₂ c₂).symm
    _ = c₂ := by rw [h1, one_mul]

/-! ## Section 4: Ultrametric Square-Class Perturbation and `ℚ_[ℓ]` Local Kummer Images -/

theorem padic_norm_lt_of_valuation_lt {p : ℕ} [Fact p.Prime] {a b : ℚ_[p]}
    (ha : a ≠ 0) (hb : b = 0 ∨ a.valuation < b.valuation) :
    ‖b‖ < ‖a‖ := by
  have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  rcases hb with rfl | hlt
  · rw [norm_zero, Padic.norm_eq_zpow_neg_valuation ha]
    exact zpow_pos hp0 _
  · by_cases hb0 : b = 0
    · rw [hb0, norm_zero, Padic.norm_eq_zpow_neg_valuation ha]
      exact zpow_pos hp0 _
    · rw [Padic.norm_eq_zpow_neg_valuation hb0, Padic.norm_eq_zpow_neg_valuation ha]
      exact (zpow_right_strictMono₀ hp1) (neg_lt_neg hlt)

theorem padic_add_ne_zero_of_valuation_lt {p : ℕ} [Fact p.Prime] {a b : ℚ_[p]}
    (ha : a ≠ 0) (hb : b = 0 ∨ a.valuation < b.valuation) :
    a + b ≠ 0 := by
  intro h0
  have hlt := padic_norm_lt_of_valuation_lt ha hb
  have heq : b = -a := eq_neg_of_add_eq_zero_right h0
  rw [heq, norm_neg] at hlt
  exact lt_irrefl _ hlt

theorem padic_valuation_add_eq_left_of_lt {p : ℕ} [Fact p.Prime] {a b : ℚ_[p]}
    (ha : a ≠ 0) (hb : b = 0 ∨ a.valuation < b.valuation) :
    (a + b).valuation = a.valuation := by
  have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  have hne := padic_add_ne_zero_of_valuation_lt ha hb
  have hlt := padic_norm_lt_of_valuation_lt ha hb
  have hnorm : ‖a + b‖ = ‖a‖ := by
    have hle1 : ‖a + b‖ ≤ max ‖a‖ ‖b‖ := Padic.nonarchimedean a b
    rw [max_eq_left hlt.le] at hle1
    have hle2 : ‖a‖ ≤ max ‖a + b‖ ‖-b‖ := by
      simpa using Padic.nonarchimedean (a + b) (-b)
    rw [norm_neg] at hle2
    rcases max_choice ‖a + b‖ ‖b‖ with hmax | hmax
    · rw [hmax] at hle2
      exact le_antisymm hle1 hle2
    · rw [hmax] at hle2
      linarith
  rw [Padic.norm_eq_zpow_neg_valuation hne, Padic.norm_eq_zpow_neg_valuation ha] at hnorm
  have := (zpow_right_strictMono₀ hp1).injective hnorm
  omega

/-- Ultrametric square-class perturbation for odd primes `p ≠ 2`: adding a strictly higher-valuation
term preserves the square class in `FieldSquareClass ℚ_[p]`. -/
theorem fieldSquareClassOf_padic_odd_add_of_lt {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {a b : ℚ_[p]} (ha : a ≠ 0) (hb : b = 0 ∨ a.valuation < b.valuation) :
    fieldSquareClassOf (a + b) (padic_add_ne_zero_of_valuation_lt ha hb) =
      fieldSquareClassOf a ha := by
  have hne := padic_add_ne_zero_of_valuation_lt ha hb
  have hlt_ratio : ‖b * a⁻¹‖ < 1 := by
    have hlt := padic_norm_lt_of_valuation_lt ha hb
    have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    rw [norm_mul, norm_inv]
    exact (div_lt_one ha_pos).mpr hlt
  let d : ℤ_[p] := ⟨b * a⁻¹, hlt_ratio.le⟩
  have hd_norm : ‖d‖ < 1 := hlt_ratio
  have hd_mod : PadicInt.toZMod d = 0 :=
    (padicInt_norm_lt_one_iff_toZMod_eq_zero d).mp hd_norm
  let w : ℤ_[p] := 1 + d
  have hw_mod : PadicInt.toZMod w = 1 := by
    dsimp [w]; rw [map_add, map_one, hd_mod, add_zero]
  have hw_norm : ‖w‖ = 1 := by
    by_contra hne1
    have hlt1 : ‖w‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one w) hne1
    have h0 := (padicInt_norm_lt_one_iff_toZMod_eq_zero w).mp hlt1
    rw [hw_mod] at h0
    exact one_ne_zero h0
  obtain ⟨z, hz⟩ := (exists_sq_eq_padicInt_of_odd hp2 hw_norm).mpr
    ⟨1, one_ne_zero, by rw [one_pow, hw_mod]⟩
  have hwQ : (w : ℚ_[p]) ≠ 0 := by
    intro h0
    rw [PadicInt.norm_def, h0, norm_zero] at hw_norm
    norm_num at hw_norm
  have hmul_eq : a + b = a * (w : ℚ_[p]) := by
    have : (w : ℚ_[p]) = 1 + b * a⁻¹ := rfl
    rw [this, mul_add, mul_one, mul_comm b a⁻¹, mul_inv_cancel_left₀ ha]
  have hcongr : fieldSquareClassOf (a + b) hne =
      fieldSquareClassOf (a * (w : ℚ_[p])) (mul_ne_zero ha hwQ) := by
    unfold fieldSquareClassOf; congr 1; ext; exact hmul_eq
  have hw_sq : fieldSquareClassOf (w : ℚ_[p]) hwQ = 1 := by
    rw [fieldSquareClassOf_eq_one_iff]
    have hzQ : (z : ℚ_[p]) ^ 2 = (w : ℚ_[p]) := by
      simpa only [PadicInt.coe_pow] using congrArg (fun t : ℤ_[p] ↦ (t : ℚ_[p])) hz
    refine ⟨(z : ℚ_[p]), ?_, hzQ⟩
    intro hz0
    rw [hz0, zero_pow (by norm_num)] at hzQ
    exact hwQ hzQ.symm
  rw [hcongr, fieldSquareClassOf_mul ha hwQ, hw_sq, mul_one]

/-- Helper computing `padicUnitClassHom` of an integer prime to `p`. -/
theorem padicUnitClassHom_intCast_of_not_dvd {p : ℕ} [Fact p.Prime] {k : ℤ}
    (hk : ¬((p : ℤ) ∣ k)) :
    padicUnitClassHom (fieldSquareClassOf (k : ℚ_[p]) (by
      intro h0
      have : k = 0 := Int.cast_eq_zero.mp h0
      subst this
      exact hk (dvd_zero _))) =
      fieldSquareClassOf (k : ZMod p) (by
        intro h0
        exact hk ((ZMod.intCast_zmod_eq_zero_iff_dvd k p).mp h0)) := by
  have hkne : (k : ℚ_[p]) ≠ 0 := by
    intro h0; exact hk (by rw [Int.cast_eq_zero.mp h0]; exact dvd_zero _)
  have hnorm1 : ‖(k : ℤ_[p])‖ = 1 := by
    by_contra hne1
    have hlt : ‖(k : ℤ_[p])‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one _) hne1
    rw [PadicInt.norm_intCast_lt_one_iff] at hlt
    exact hk hlt
  have hunit : (padicUnit (k : ℚ_[p]) hkne : ℤ_[p]) = (k : ℤ_[p]) := by
    simpa using padicUnit_of_norm_eq_one hnorm1
  rw [padicUnitClassHom_of]
  unfold fieldSquareClassOf
  congr 1; ext
  simp [hunit]

theorem padicValParity_intCast_of_not_dvd {p : ℕ} [Fact p.Prime] {k : ℤ}
    (hk : ¬((p : ℤ) ∣ k)) :
    padicValParity (fieldSquareClassOf (k : ℚ_[p]) (by
      intro h0; exact hk (by rw [Int.cast_eq_zero.mp h0]; exact dvd_zero _))) = 1 := by
  rw [padicValParity_of, Padic.valuation_intCast]
  have hv0 : padicValInt p k = 0 := padicValInt.eq_zero_of_not_dvd hk
  rw [hv0, Nat.cast_zero, Int.cast_zero]
  rfl

/-! ### Universal `2`-Torsion Kummer Evaluation and Cubic Square-Class Relation -/

open scoped Classical in
@[simp] theorem pi3KummerHom_fst {K : Type*} [Field K] {m : ℤ}
    (hm6 : (6 : K) * (m : K) ≠ 0) (P : (pi3CongruentCurve K m).toAffine.Point) :
    (Additive.toMul (pi3KummerHom hm6 P)).1 = pi3KummerFirst hm6 P := rfl

open scoped Classical in
@[simp] theorem pi3KummerHom_snd {K : Type*} [Field K] {m : ℤ}
    (hm6 : (6 : K) * (m : K) ≠ 0) (P : (pi3CongruentCurve K m).toAffine.Point) :
    (Additive.toMul (pi3KummerHom hm6 P)).2 = pi3KummerSecond P := rfl

theorem pi3KummerFirst_originTorsion {K : Type*} [Field K] {m : ℤ}
    (hm6 : (6 : K) * (m : K) ≠ 0) :
    pi3KummerFirst hm6 (pi3OriginTorsion hm6) =
      fieldSquareClassOf (3 * (m : K))
        (mul_ne_zero (three_ne_zero_of_six_mul_ne_zero hm6) (cast_ne_zero_of_six_mul_ne_zero hm6)) := by
  dsimp only [pi3KummerFirst, pi3OriginTorsion, mkPi3Point]
  have hne : (0 : K) + 3 * (m : K) ≠ 0 := by
    rw [zero_add]
    exact mul_ne_zero (three_ne_zero_of_six_mul_ne_zero hm6) (cast_ne_zero_of_six_mul_ne_zero hm6)
  rw [dite_eq_right_of_eq_false (eq_false hne)]
  unfold fieldSquareClassOf; congr 1; ext; simp

theorem pi3KummerSecond_originTorsion {K : Type*} [Field K] {m : ℤ}
    (hm6 : (6 : K) * (m : K) ≠ 0) :
    pi3KummerSecond (pi3OriginTorsion hm6) =
      fieldSquareClassOf (-(m : K)) (neg_ne_zero.mpr (cast_ne_zero_of_six_mul_ne_zero hm6)) := by
  dsimp only [pi3KummerSecond, pi3OriginTorsion, mkPi3Point]
  have hne : (0 : K) - (m : K) ≠ 0 := by
    rw [zero_sub]; exact neg_ne_zero.mpr (cast_ne_zero_of_six_mul_ne_zero hm6)
  rw [dite_eq_right_of_eq_false (eq_false hne)]
  unfold fieldSquareClassOf; congr 1; ext; simp

theorem pi3KummerFirst_negThreeTorsion {K : Type*} [Field K] {m : ℤ}
    (hm6 : (6 : K) * (m : K) ≠ 0) :
    pi3KummerFirst hm6 (pi3NegThreeTorsion hm6) =
      fieldSquareClassOf 3 (three_ne_zero_of_six_mul_ne_zero hm6) := by
  dsimp only [pi3KummerFirst, pi3NegThreeTorsion, mkPi3Point]
  have h0 : -3 * (m : K) + 3 * (m : K) = 0 := by ring
  rw [dite_eq_left_of_eq_true (eq_true h0)]

theorem pi3KummerSecond_negThreeTorsion {K : Type*} [Field K] {m : ℤ}
    (hm6 : (6 : K) * (m : K) ≠ 0) :
    pi3KummerSecond (pi3NegThreeTorsion hm6) =
      fieldSquareClassOf (-(m : K)) (neg_ne_zero.mpr (cast_ne_zero_of_six_mul_ne_zero hm6)) := by
  dsimp only [pi3KummerSecond, pi3NegThreeTorsion, mkPi3Point]
  have h2 := two_ne_zero_of_six_mul_ne_zero hm6
  have h4 := four_ne_zero_of_six_mul_ne_zero hm6
  have hm := cast_ne_zero_of_six_mul_ne_zero hm6
  have hne : -3 * (m : K) - (m : K) ≠ 0 := by
    have : -3 * (m : K) - (m : K) = -(4 * (m : K)) := by ring
    rw [this]; exact neg_ne_zero.mpr (mul_ne_zero h4 hm)
  rw [dite_eq_right_of_eq_false (eq_false hne)]
  have hcongr : fieldSquareClassOf (-3 * (m : K) - (m : K)) hne =
      fieldSquareClassOf ((2 : K) ^ 2 * -(m : K))
        (mul_ne_zero (pow_ne_zero 2 h2) (neg_ne_zero.mpr hm)) := by
    unfold fieldSquareClassOf; congr 1; ext; dsimp; ring
  rw [hcongr, fieldSquareClassOf_mul (pow_ne_zero 2 h2) (neg_ne_zero.mpr hm),
    fieldSquareClassOf_sq h2, one_mul]

theorem pi3KummerFirst_posOneTorsion {K : Type*} [Field K] {m : ℤ}
    (hm6 : (6 : K) * (m : K) ≠ 0) :
    pi3KummerFirst hm6 (pi3PosOneTorsion hm6) =
      fieldSquareClassOf (m : K) (cast_ne_zero_of_six_mul_ne_zero hm6) := by
  dsimp only [pi3KummerFirst, pi3PosOneTorsion, mkPi3Point]
  have h2 := two_ne_zero_of_six_mul_ne_zero hm6
  have h4 := four_ne_zero_of_six_mul_ne_zero hm6
  have hm := cast_ne_zero_of_six_mul_ne_zero hm6
  have hne : (m : K) + 3 * (m : K) ≠ 0 := by
    have : (m : K) + 3 * (m : K) = 4 * (m : K) := by ring
    rw [this]; exact mul_ne_zero h4 hm
  rw [dite_eq_right_of_eq_false (eq_false hne)]
  have hcongr : fieldSquareClassOf ((m : K) + 3 * (m : K)) hne =
      fieldSquareClassOf ((2 : K) ^ 2 * (m : K)) (mul_ne_zero (pow_ne_zero 2 h2) hm) := by
    unfold fieldSquareClassOf; congr 1; ext; dsimp; ring
  rw [hcongr, fieldSquareClassOf_mul (pow_ne_zero 2 h2) hm, fieldSquareClassOf_sq h2, one_mul]

theorem pi3KummerSecond_posOneTorsion {K : Type*} [Field K] {m : ℤ}
    (hm6 : (6 : K) * (m : K) ≠ 0) :
    pi3KummerSecond (pi3PosOneTorsion hm6) = 1 := by
  dsimp only [pi3KummerSecond, pi3PosOneTorsion, mkPi3Point]
  rw [dite_eq_left_of_eq_true (eq_true (sub_self _))]

theorem pi3Cubic_fieldSquareClass_mul {K : Type*} [Field K] {m : ℤ} {x y : K}
    (heq : y ^ 2 = x * (x + 3 * (m : K)) * (x - (m : K)))
    (hx0 : x ≠ 0) (hx3 : x + 3 * (m : K) ≠ 0) (hx1 : x - (m : K) ≠ 0) :
    fieldSquareClassOf x hx0 * fieldSquareClassOf (x + 3 * (m : K)) hx3 *
      fieldSquareClassOf (x - (m : K)) hx1 = 1 := by
  have hy : y ≠ 0 := by
    intro h0; rw [h0, zero_pow (by norm_num)] at heq
    exact mul_ne_zero (mul_ne_zero hx0 hx3) hx1 heq.symm
  rw [← fieldSquareClassOf_mul hx0 hx3, ← fieldSquareClassOf_mul (mul_ne_zero hx0 hx3) hx1]
  have hcongr : fieldSquareClassOf (x * (x + 3 * (m : K)) * (x - (m : K)))
      (mul_ne_zero (mul_ne_zero hx0 hx3) hx1) =
      fieldSquareClassOf (y ^ 2) (pow_ne_zero 2 hy) := by
    unfold fieldSquareClassOf; congr 1; ext; exact heq.symm
  rw [hcongr, fieldSquareClassOf_sq hy]

open scoped Classical in
/-- **Unramified `ℚ_[ℓ]` Local Kummer Image (`ℓ ∤ 6 m`)**:
`c ∈ im(δ_{ℚ_[ℓ], m})` if and only if both components of `c` have even `ℓ`-adic valuation. -/
theorem mem_range_pi3KummerHom_padic_unramified {ℓ : ℕ} [Fact ℓ.Prime] {m : ℤ}
    (hm : m ≠ 0) (hℓ_unram : ¬((ℓ : ℤ) ∣ 6 * m))
    (c : Additive (FieldSquareClass ℚ_[ℓ] × FieldSquareClass ℚ_[ℓ])) :
    c ∈ (pi3KummerHom (six_mul_cast_ne_zero (K := ℚ_[ℓ]) hm)).range ↔
      padicValParity (Additive.toMul c).1 = 1 ∧ padicValParity (Additive.toMul c).2 = 1 := by
  classical
  have hm6 := six_mul_cast_ne_zero (K := ℚ_[ℓ]) hm
  have hℓ_prime : ℓ.Prime := Fact.out
  have hℓ2 : ℓ ≠ 2 := by
    rintro rfl; exact hℓ_unram ⟨3 * m, by ring⟩
  have hℓ3 : ¬((ℓ : ℤ) ∣ 3) := fun h ↦ hℓ_unram (dvd_trans h ⟨2 * m, by ring⟩)
  have hℓm : ¬((ℓ : ℤ) ∣ m) := fun h ↦ hℓ_unram (dvd_trans h ⟨6, by ring⟩)
  have hℓ3m : ¬((ℓ : ℤ) ∣ 3 * m) := fun h ↦
    (Int.Prime.dvd_mul' hℓ_prime h).elim hℓ3 hℓm
  have hℓ4m : ¬((ℓ : ℤ) ∣ 4 * m) := by
    intro h
    have h4 : (4 : ℤ) = 2 * 2 := by norm_num
    rw [h4, mul_assoc] at h
    rcases Int.Prime.dvd_mul' hℓ_prime h with h2 | h2m
    · rcases (Nat.dvd_prime Nat.prime_two).mp (Int.natCast_dvd_natCast.mp h2) with h1 | h2'
      · exact hℓ_prime.ne_one h1
      · exact hℓ2 h2'
    · rcases Int.Prime.dvd_mul' hℓ_prime h2m with h2 | hm'
      · rcases (Nat.dvd_prime Nat.prime_two).mp (Int.natCast_dvd_natCast.mp h2) with h1 | h2'
        · exact hℓ_prime.ne_one h1
        · exact hℓ2 h2'
      · exact hℓm hm'
  have hv_3 : padicValParity (p := ℓ)
      (fieldSquareClassOf 3 (three_ne_zero_of_six_mul_ne_zero hm6)) = 1 :=
    padicValParity_intCast_of_not_dvd (k := 3) hℓ3
  have hv_m : padicValParity (p := ℓ)
      (fieldSquareClassOf (m : ℚ_[ℓ]) (cast_ne_zero_of_six_mul_ne_zero hm6)) = 1 :=
    padicValParity_intCast_of_not_dvd hℓm
  have hv_negm : padicValParity (p := ℓ)
      (fieldSquareClassOf (-(m : ℚ_[ℓ]))
        (neg_ne_zero.mpr (cast_ne_zero_of_six_mul_ne_zero hm6))) = 1 := by
    have hc : fieldSquareClassOf (-(m : ℚ_[ℓ]))
        (neg_ne_zero.mpr (cast_ne_zero_of_six_mul_ne_zero hm6)) =
        fieldSquareClassOf ((-m : ℤ) : ℚ_[ℓ])
          (Int.cast_ne_zero.mpr (neg_ne_zero.mpr hm)) := by
      unfold fieldSquareClassOf; congr 1
    rw [hc]
    exact padicValParity_intCast_of_not_dvd (fun h ↦ hℓm (dvd_neg.mp h))
  have hv_3m : padicValParity (p := ℓ)
      (fieldSquareClassOf (3 * (m : ℚ_[ℓ]))
        (mul_ne_zero (three_ne_zero_of_six_mul_ne_zero hm6) (cast_ne_zero_of_six_mul_ne_zero hm6))) = 1 := by
    have hc : fieldSquareClassOf (3 * (m : ℚ_[ℓ]))
        (mul_ne_zero (three_ne_zero_of_six_mul_ne_zero hm6) (cast_ne_zero_of_six_mul_ne_zero hm6)) =
        fieldSquareClassOf ((3 * m : ℤ) : ℚ_[ℓ])
          (Int.cast_ne_zero.mpr (mul_ne_zero (by norm_num) hm)) := by
      unfold fieldSquareClassOf; congr 1; ext; push_cast; rfl
    rw [hc]
    exact padicValParity_intCast_of_not_dvd hℓ3m
  constructor
  · rintro ⟨P, rfl⟩
    rw [pi3KummerHom_fst, pi3KummerHom_snd]
    rcases P with _ | ⟨x, y, hns⟩
    · exact ⟨map_one _, map_one _⟩
    · have heq := (pi3CongruentCurve_nonsingular_iff hm6 x y).mp hns
      by_cases hx3 : x + 3 * (m : ℚ_[ℓ]) = 0
      · have hy0 : y = 0 := by rw [hx3, mul_zero, zero_mul] at heq; exact sq_eq_zero_iff.mp heq
        have hx_eq : x = -3 * (m : ℚ_[ℓ]) := by linear_combination hx3
        have hP : (Point.some x y hns : (pi3CongruentCurve ℚ_[ℓ] m).toAffine.Point) =
            pi3NegThreeTorsion hm6 := by subst hx_eq; subst hy0; rfl
        rw [hP, pi3KummerFirst_negThreeTorsion, pi3KummerSecond_negThreeTorsion]
        exact ⟨hv_3, hv_negm⟩
      · by_cases hx1 : x - (m : ℚ_[ℓ]) = 0
        · have hy0 : y = 0 := by rw [hx1, mul_zero] at heq; exact sq_eq_zero_iff.mp heq
          have hx_eq : x = (m : ℚ_[ℓ]) := sub_eq_zero.mp hx1
          have hP : (Point.some x y hns : (pi3CongruentCurve ℚ_[ℓ] m).toAffine.Point) =
              pi3PosOneTorsion hm6 := by subst hx_eq; subst hy0; rfl
          rw [hP, pi3KummerFirst_posOneTorsion, pi3KummerSecond_posOneTorsion hm6, map_one]
          exact ⟨hv_m, rfl⟩
        · by_cases hx0 : x = 0
          · have hy0 : y = 0 := by rw [hx0, zero_mul, zero_mul] at heq; exact sq_eq_zero_iff.mp heq
            have hP : (Point.some x y hns : (pi3CongruentCurve ℚ_[ℓ] m).toAffine.Point) =
                pi3OriginTorsion hm6 := by subst hx0; subst hy0; rfl
            rw [hP, pi3KummerFirst_originTorsion, pi3KummerSecond_originTorsion hm6]
            exact ⟨hv_3m, hv_negm⟩
          · rw [pi3KummerFirst_some_of_ne hm6 hns hx3, pi3KummerSecond_some_of_ne hns hx1]
            have hv3m_val : (3 * (m : ℚ_[ℓ])).valuation = 0 := by
              have : 3 * (m : ℚ_[ℓ]) = ((3 * m : ℤ) : ℚ_[ℓ]) := by push_cast; ring
              rw [this, Padic.valuation_intCast, padicValInt.eq_zero_of_not_dvd hℓ3m, Nat.cast_zero]
            have hvm_val : (-(m : ℚ_[ℓ])).valuation = 0 := by
              have : -(m : ℚ_[ℓ]) = ((-m : ℤ) : ℚ_[ℓ]) := by push_cast; ring
              rw [this, Padic.valuation_intCast,
                padicValInt.eq_zero_of_not_dvd (fun h ↦ hℓm (dvd_neg.mp h)), Nat.cast_zero]
            have hv4m_val : (4 * (m : ℚ_[ℓ])).valuation = 0 := by
              have : 4 * (m : ℚ_[ℓ]) = ((4 * m : ℤ) : ℚ_[ℓ]) := by push_cast; ring
              rw [this, Padic.valuation_intCast, padicValInt.eq_zero_of_not_dvd hℓ4m, Nat.cast_zero]
            rcases lt_or_ge x.valuation 0 with hlt | hge
            · have hcu := fieldSquareClassOf_padic_odd_add_of_lt hℓ2 hx0
                (b := 3 * (m : ℚ_[ℓ])) (Or.inr (by rw [hv3m_val]; exact hlt))
              have hcv : fieldSquareClassOf (x - (m : ℚ_[ℓ])) hx1 = fieldSquareClassOf x hx0 := by
                have hc := fieldSquareClassOf_padic_odd_add_of_lt hℓ2 hx0
                  (b := -(m : ℚ_[ℓ])) (Or.inr (by rw [hvm_val]; exact hlt))
                convert hc using 1
                unfold fieldSquareClassOf; congr 1; ext; dsimp; ring
              have hcub := pi3Cubic_fieldSquareClass_mul heq hx0 hx3 hx1
              rw [hcu, hcv, fieldSquareClass_mul_self, one_mul] at hcub
              rw [hcu, hcv, hcub, map_one]
              exact ⟨rfl, rfl⟩
            · have hsum_val : (x.valuation + (x + 3 * (m : ℚ_[ℓ])).valuation) +
                  (x - (m : ℚ_[ℓ])).valuation = 2 * y.valuation := by
                have hy0 : y ≠ 0 := by
                  intro hy; rw [hy, zero_pow (by norm_num)] at heq
                  exact mul_ne_zero (mul_ne_zero hx0 hx3) hx1 heq.symm
                have hv_lhs : (y ^ 2).valuation = 2 * y.valuation := by
                  rw [Padic.valuation_pow]; norm_num
                rw [heq, Padic.valuation_mul (mul_ne_zero hx0 hx3) hx1,
                  Padic.valuation_mul hx0 hx3] at hv_lhs
                exact hv_lhs
              have hu_ge : 0 ≤ (x + 3 * (m : ℚ_[ℓ])).valuation := by
                have := Padic.le_valuation_add hx3
                rw [hv3m_val] at this; omega
              have hv_ge : 0 ≤ (x - (m : ℚ_[ℓ])).valuation := by
                have hx1' : x + -(m : ℚ_[ℓ]) ≠ 0 := by simpa [sub_eq_add_neg] using hx1
                have := Padic.le_valuation_add hx1'
                rw [hvm_val] at this
                simpa [sub_eq_add_neg] using (show 0 ≤ (x + -(m : ℚ_[ℓ])).valuation by omega)
              have hu_even : Even (x + 3 * (m : ℚ_[ℓ])).valuation := by
                rcases eq_or_lt_of_le hu_ge with hu0 | hu_pos
                · rw [← hu0]; exact ⟨0, rfl⟩
                · have hne3 : -(3 * (m : ℚ_[ℓ])) ≠ 0 :=
                    neg_ne_zero.mpr (mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hm))
                  have hv3neg : (-(3 * (m : ℚ_[ℓ]))).valuation = 0 := by
                    have : -(3 * (m : ℚ_[ℓ])) = ((-3 * m : ℤ) : ℚ_[ℓ]) := by push_cast; ring
                    rw [this, Padic.valuation_intCast, padicValInt.eq_zero_of_not_dvd
                      (fun h ↦ hℓ3m (by
                        have : (3 * m : ℤ) = -(-3 * m) := by ring
                        rw [this]; exact dvd_neg.mpr h)), Nat.cast_zero]
                  have hx_zero : x.valuation = 0 := by
                    have hval := padic_valuation_add_eq_left_of_lt (a := -(3 * (m : ℚ_[ℓ])))
                      (b := x + 3 * (m : ℚ_[ℓ])) hne3 (Or.inr (by rw [hv3neg]; exact hu_pos))
                    have h1 : -(3 * (m : ℚ_[ℓ])) + (x + 3 * (m : ℚ_[ℓ])) = x := by ring
                    rw [h1, hv3neg] at hval; exact hval
                  have hne4 : -(4 * (m : ℚ_[ℓ])) ≠ 0 :=
                    neg_ne_zero.mpr (mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hm))
                  have hv4neg : (-(4 * (m : ℚ_[ℓ]))).valuation = 0 := by
                    have : -(4 * (m : ℚ_[ℓ])) = ((-4 * m : ℤ) : ℚ_[ℓ]) := by push_cast; ring
                    rw [this, Padic.valuation_intCast, padicValInt.eq_zero_of_not_dvd
                      (fun h ↦ hℓ4m (by
                        have : (4 * m : ℤ) = -(-4 * m) := by ring
                        rw [this]; exact dvd_neg.mpr h)), Nat.cast_zero]
                  have hv_zero : (x - (m : ℚ_[ℓ])).valuation = 0 := by
                    have hval := padic_valuation_add_eq_left_of_lt (a := -(4 * (m : ℚ_[ℓ])))
                      (b := x + 3 * (m : ℚ_[ℓ])) hne4 (Or.inr (by rw [hv4neg]; exact hu_pos))
                    have h1 : -(4 * (m : ℚ_[ℓ])) + (x + 3 * (m : ℚ_[ℓ])) = x - (m : ℚ_[ℓ]) := by ring
                    rw [h1, hv4neg] at hval; exact hval
                  exact ⟨y.valuation, by omega⟩
              have hv_even : Even (x - (m : ℚ_[ℓ])).valuation := by
                rcases eq_or_lt_of_le hv_ge with hv0 | hv_pos
                · rw [← hv0]; exact ⟨0, rfl⟩
                · have hnem : (m : ℚ_[ℓ]) ≠ 0 := Int.cast_ne_zero.mpr hm
                  have hvm_pos : (m : ℚ_[ℓ]).valuation = 0 := by
                    rw [Padic.valuation_intCast, padicValInt.eq_zero_of_not_dvd hℓm, Nat.cast_zero]
                  have hx_zero : x.valuation = 0 := by
                    have hval := padic_valuation_add_eq_left_of_lt (a := (m : ℚ_[ℓ]))
                      (b := x - (m : ℚ_[ℓ])) hnem (Or.inr (by rw [hvm_pos]; exact hv_pos))
                    have h1 : (m : ℚ_[ℓ]) + (x - (m : ℚ_[ℓ])) = x := by ring
                    rw [h1, hvm_pos] at hval; exact hval
                  have hne4 : 4 * (m : ℚ_[ℓ]) ≠ 0 :=
                    mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hm)
                  have hu_zero : (x + 3 * (m : ℚ_[ℓ])).valuation = 0 := by
                    have hval := padic_valuation_add_eq_left_of_lt (a := 4 * (m : ℚ_[ℓ]))
                      (b := x - (m : ℚ_[ℓ])) hne4 (Or.inr (by rw [hv4m_val]; exact hv_pos))
                    have h1 : 4 * (m : ℚ_[ℓ]) + (x - (m : ℚ_[ℓ])) = x + 3 * (m : ℚ_[ℓ]) := by ring
                    rw [h1, hv4m_val] at hval; exact hval
                  exact ⟨y.valuation, by omega⟩
              rw [padicValParity_of, padicValParity_of,
                (int_cast_zmod2_eq_zero_iff_even _).mpr hu_even,
                (int_cast_zmod2_eq_zero_iff_even _).mpr hv_even]
              exact ⟨rfl, rfl⟩
  · rintro ⟨hv1, hv2⟩
    have hm6_mod : (6 : ZMod ℓ) * (m : ZMod ℓ) ≠ 0 := by
      intro h0
      have hcast : ((6 * m : ℤ) : ZMod ℓ) = 0 := by push_cast; exact h0
      exact hℓ_unram ((ZMod.intCast_zmod_eq_zero_iff_dvd (6 * m) ℓ).mp hcast)
    let target : Additive (FieldSquareClass (ZMod ℓ) × FieldSquareClass (ZMod ℓ)) :=
      Additive.ofMul (padicUnitClassHom (Additive.toMul c).1,
        padicUnitClassHom (Additive.toMul c).2)
    obtain ⟨P₀, hP₀⟩ := pi3KummerHom_surjective_of_finite hm6_mod target
    have hP₀_fst : pi3KummerFirst hm6_mod P₀ = padicUnitClassHom (Additive.toMul c).1 :=
      congrArg Prod.fst (congrArg Additive.toMul hP₀)
    have hP₀_snd : pi3KummerSecond P₀ = padicUnitClassHom (Additive.toMul c).2 :=
      congrArg Prod.snd (congrArg Additive.toMul hP₀)
    rcases P₀ with _ | ⟨xbar, ybar, hns₀⟩
    · refine ⟨0, ?_⟩
      apply Additive.toMul.injective
      ext
      · rw [pi3KummerHom_fst, pi3KummerFirst_zero]
        exact fieldSquareClass_padic_odd_ext hℓ2 (by rw [map_one, hv1])
          (by rw [map_one, ← hP₀_fst]; rfl)
      · rw [pi3KummerHom_snd, pi3KummerSecond_zero]
        exact fieldSquareClass_padic_odd_ext hℓ2 (by rw [map_one, hv2])
          (by rw [map_one, ← hP₀_snd]; rfl)
    · by_cases hybar : ybar = 0
      · have heq₀ := (pi3CongruentCurve_nonsingular_iff hm6_mod xbar ybar).mp hns₀
        rw [hybar, zero_pow (by norm_num)] at heq₀
        rcases mul_eq_zero.mp heq₀.symm with h12 | h3
        · rcases mul_eq_zero.mp h12 with hx0 | hx3
          · have hP₀_eq : (Point.some xbar ybar hns₀ : (pi3CongruentCurve (ZMod ℓ) m).toAffine.Point) =
                pi3OriginTorsion hm6_mod := by subst hx0; subst hybar; rfl
            rw [hP₀_eq, pi3KummerFirst_originTorsion hm6_mod] at hP₀_fst
            rw [hP₀_eq, pi3KummerSecond_originTorsion hm6_mod] at hP₀_snd
            refine ⟨pi3OriginTorsion hm6, ?_⟩
            apply Additive.toMul.injective
            ext
            · rw [pi3KummerHom_fst, pi3KummerFirst_originTorsion hm6]
              refine fieldSquareClass_padic_odd_ext hℓ2 (hv_3m.trans hv1.symm) ?_
              rw [← hP₀_fst]
              have hc : fieldSquareClassOf (3 * (m : ℚ_[ℓ]))
                  (mul_ne_zero (three_ne_zero_of_six_mul_ne_zero hm6)
                    (cast_ne_zero_of_six_mul_ne_zero hm6)) =
                  fieldSquareClassOf ((3 * m : ℤ) : ℚ_[ℓ])
                    (Int.cast_ne_zero.mpr (mul_ne_zero (by norm_num) hm)) := by
                unfold fieldSquareClassOf; congr 1; ext; push_cast; rfl
              rw [hc, padicUnitClassHom_intCast_of_not_dvd hℓ3m]
              unfold fieldSquareClassOf; congr 1; ext; push_cast; rfl
            · rw [pi3KummerHom_snd, pi3KummerSecond_originTorsion hm6]
              refine fieldSquareClass_padic_odd_ext hℓ2 (hv_negm.trans hv2.symm) ?_
              rw [← hP₀_snd]
              have hc : fieldSquareClassOf (-(m : ℚ_[ℓ]))
                  (neg_ne_zero.mpr (cast_ne_zero_of_six_mul_ne_zero hm6)) =
                  fieldSquareClassOf ((-m : ℤ) : ℚ_[ℓ])
                    (Int.cast_ne_zero.mpr (neg_ne_zero.mpr hm)) := by
                unfold fieldSquareClassOf; congr 1
              rw [hc, padicUnitClassHom_intCast_of_not_dvd (fun h ↦ hℓm (dvd_neg.mp h))]
              unfold fieldSquareClassOf; congr 1; exact Units.ext (Int.cast_neg m)
          · have hxbar_eq : xbar = -3 * (m : ZMod ℓ) := by linear_combination hx3
            have hP₀_eq : (Point.some xbar ybar hns₀ : (pi3CongruentCurve (ZMod ℓ) m).toAffine.Point) =
                pi3NegThreeTorsion hm6_mod := by subst hxbar_eq; subst hybar; rfl
            rw [hP₀_eq, pi3KummerFirst_negThreeTorsion hm6_mod] at hP₀_fst
            rw [hP₀_eq, pi3KummerSecond_negThreeTorsion hm6_mod] at hP₀_snd
            refine ⟨pi3NegThreeTorsion hm6, ?_⟩
            apply Additive.toMul.injective
            ext
            · rw [pi3KummerHom_fst, pi3KummerFirst_negThreeTorsion hm6]
              refine fieldSquareClass_padic_odd_ext hℓ2 (hv_3.trans hv1.symm) ?_
              rw [← hP₀_fst]
              simpa using padicUnitClassHom_intCast_of_not_dvd (p := ℓ) (k := 3) hℓ3
            · rw [pi3KummerHom_snd, pi3KummerSecond_negThreeTorsion hm6]
              refine fieldSquareClass_padic_odd_ext hℓ2 (hv_negm.trans hv2.symm) ?_
              rw [← hP₀_snd]
              have hc : fieldSquareClassOf (-(m : ℚ_[ℓ]))
                  (neg_ne_zero.mpr (cast_ne_zero_of_six_mul_ne_zero hm6)) =
                  fieldSquareClassOf ((-m : ℤ) : ℚ_[ℓ])
                    (Int.cast_ne_zero.mpr (neg_ne_zero.mpr hm)) := by
                unfold fieldSquareClassOf; congr 1
              rw [hc, padicUnitClassHom_intCast_of_not_dvd (fun h ↦ hℓm (dvd_neg.mp h))]
              unfold fieldSquareClassOf; congr 1; exact Units.ext (Int.cast_neg m)
        · have hxbar_eq : xbar = (m : ZMod ℓ) := sub_eq_zero.mp h3
          have hP₀_eq : (Point.some xbar ybar hns₀ : (pi3CongruentCurve (ZMod ℓ) m).toAffine.Point) =
              pi3PosOneTorsion hm6_mod := by subst hxbar_eq; subst hybar; rfl
          rw [hP₀_eq, pi3KummerFirst_posOneTorsion hm6_mod] at hP₀_fst
          rw [hP₀_eq, pi3KummerSecond_posOneTorsion hm6_mod] at hP₀_snd
          refine ⟨pi3PosOneTorsion hm6, ?_⟩
          apply Additive.toMul.injective
          ext
          · rw [pi3KummerHom_fst, pi3KummerFirst_posOneTorsion hm6]
            refine fieldSquareClass_padic_odd_ext hℓ2 (hv_m.trans hv1.symm) ?_
            rw [← hP₀_fst]
            exact padicUnitClassHom_intCast_of_not_dvd hℓm
          · rw [pi3KummerHom_snd, pi3KummerSecond_posOneTorsion hm6]
            exact fieldSquareClass_padic_odd_ext hℓ2 (by rw [map_one, hv2])
              (by rw [map_one, ← hP₀_snd])
      · have heq₀ := (pi3CongruentCurve_nonsingular_iff hm6_mod xbar ybar).mp hns₀
        have hxbar3 : xbar + 3 * (m : ZMod ℓ) ≠ 0 := by
          intro h0; rw [h0, mul_zero, zero_mul] at heq₀; exact hybar (sq_eq_zero_iff.mp heq₀)
        have hxbar1 : xbar - (m : ZMod ℓ) ≠ 0 := by
          intro h0; rw [h0, mul_zero] at heq₀; exact hybar (sq_eq_zero_iff.mp heq₀)
        let x₀ : ℤ_[ℓ] := (xbar.val : ℤ_[ℓ])
        have hx₀_mod : PadicInt.toZMod x₀ = xbar := by
          dsimp [x₀]; rw [map_natCast, ZMod.natCast_zmod_val]
        let rhs : ℤ_[ℓ] := x₀ * (x₀ + 3 * (m : ℤ_[ℓ])) * (x₀ - (m : ℤ_[ℓ]))
        have hrhs_mod : PadicInt.toZMod rhs = ybar ^ 2 := by
          dsimp [rhs]
          rw [map_mul, map_mul, map_add, map_sub, map_mul, map_ofNat, map_intCast, hx₀_mod, heq₀]
        have hrhs_norm : ‖rhs‖ = 1 := by
          by_contra hne1
          have hlt : ‖rhs‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one _) hne1
          have h0 := (padicInt_norm_lt_one_iff_toZMod_eq_zero rhs).mp hlt
          rw [hrhs_mod] at h0
          exact hybar (sq_eq_zero_iff.mp h0)
        obtain ⟨y₀, hy₀⟩ := (exists_sq_eq_padicInt_of_odd hℓ2 hrhs_norm).mpr
          ⟨ybar, hybar, hrhs_mod.symm⟩
        have hyQ : (y₀ : ℚ_[ℓ]) ^ 2 =
            (x₀ : ℚ_[ℓ]) * ((x₀ : ℚ_[ℓ]) + 3 * (m : ℚ_[ℓ])) * ((x₀ : ℚ_[ℓ]) - (m : ℚ_[ℓ])) := by
          have h1 : (y₀ : ℚ_[ℓ]) ^ 2 = (rhs : ℚ_[ℓ]) := by
            simpa only [PadicInt.coe_pow] using congrArg (fun t : ℤ_[ℓ] ↦ (t : ℚ_[ℓ])) hy₀
          rw [h1]; dsimp [rhs]; norm_cast
        have hnsP : (pi3CongruentCurve ℚ_[ℓ] m).toAffine.Nonsingular (x₀ : ℚ_[ℓ]) (y₀ : ℚ_[ℓ]) :=
          (pi3CongruentCurve_nonsingular_iff hm6 _ _).mpr hyQ
        refine ⟨Point.some (x₀ : ℚ_[ℓ]) (y₀ : ℚ_[ℓ]) hnsP, ?_⟩
        have hu_int_mod : PadicInt.toZMod (x₀ + 3 * (m : ℤ_[ℓ])) = xbar + 3 * (m : ZMod ℓ) := by
          rw [map_add, map_mul, map_ofNat, map_intCast, hx₀_mod]
        have hv_int_mod : PadicInt.toZMod (x₀ - (m : ℤ_[ℓ])) = xbar - (m : ZMod ℓ) := by
          rw [map_sub, map_intCast, hx₀_mod]
        have hu_norm : ‖x₀ + 3 * (m : ℤ_[ℓ])‖ = 1 := by
          by_contra hne1
          have hlt : ‖x₀ + 3 * (m : ℤ_[ℓ])‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one _) hne1
          have h0 := (padicInt_norm_lt_one_iff_toZMod_eq_zero _).mp hlt
          rw [hu_int_mod] at h0; exact hxbar3 h0
        have hv_norm : ‖x₀ - (m : ℤ_[ℓ])‖ = 1 := by
          by_contra hne1
          have hlt : ‖x₀ - (m : ℤ_[ℓ])‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one _) hne1
          have h0 := (padicInt_norm_lt_one_iff_toZMod_eq_zero _).mp hlt
          rw [hv_int_mod] at h0; exact hxbar1 h0
        have huQ_ne : (x₀ : ℚ_[ℓ]) + 3 * (m : ℚ_[ℓ]) ≠ 0 := by
          intro h0
          have : ((x₀ + 3 * (m : ℤ_[ℓ]) : ℤ_[ℓ]) : ℚ_[ℓ]) = 0 := by push_cast; exact h0
          rw [PadicInt.norm_def, this, norm_zero] at hu_norm; norm_num at hu_norm
        have hvQ_ne : (x₀ : ℚ_[ℓ]) - (m : ℚ_[ℓ]) ≠ 0 := by
          intro h0
          have : ((x₀ - (m : ℤ_[ℓ]) : ℤ_[ℓ]) : ℚ_[ℓ]) = 0 := by push_cast; exact h0
          rw [PadicInt.norm_def, this, norm_zero] at hv_norm; norm_num at hv_norm
        apply Additive.toMul.injective
        ext
        · rw [pi3KummerHom_fst, pi3KummerFirst_some_of_ne hm6 hnsP huQ_ne]
          apply fieldSquareClass_padic_odd_ext hℓ2
          · rw [padicValParity_of, hv1]
            have hcoe : (x₀ : ℚ_[ℓ]) + 3 * (m : ℚ_[ℓ]) =
                ((x₀ + 3 * (m : ℤ_[ℓ]) : ℤ_[ℓ]) : ℚ_[ℓ]) := by push_cast; rfl
            have hval0 : ((x₀ : ℚ_[ℓ]) + 3 * (m : ℚ_[ℓ])).valuation = 0 := by
              have hn : ‖(x₀ : ℚ_[ℓ]) + 3 * (m : ℚ_[ℓ])‖ = 1 := by rw [hcoe]; exact hu_norm
              rw [Padic.norm_eq_zpow_neg_valuation huQ_ne] at hn
              have hp1 : (1 : ℝ) < (ℓ : ℝ) := Nat.one_lt_cast.mpr hℓ_prime.one_lt
              have : -((x₀ : ℚ_[ℓ]) + 3 * (m : ℚ_[ℓ])).valuation = 0 :=
                (zpow_right_strictMono₀ hp1).injective (hn.trans (zpow_zero _).symm)
              omega
            rw [hval0, Int.cast_zero]; rfl
          · rw [← hP₀_fst, pi3KummerFirst_some_of_ne hm6_mod hns₀ hxbar3, padicUnitClassHom_of]
            have hunit : (padicUnit ((x₀ : ℚ_[ℓ]) + 3 * (m : ℚ_[ℓ])) huQ_ne : ℤ_[ℓ]) =
                x₀ + 3 * (m : ℤ_[ℓ]) := by
              have := padicUnit_of_norm_eq_one hu_norm
              convert this using 1
              push_cast; rfl
            unfold fieldSquareClassOf; congr 1; ext; simp [hunit, hu_int_mod]
        · rw [pi3KummerHom_snd, pi3KummerSecond_some_of_ne hnsP hvQ_ne]
          apply fieldSquareClass_padic_odd_ext hℓ2
          · rw [padicValParity_of, hv2]
            have hcoe : (x₀ : ℚ_[ℓ]) - (m : ℚ_[ℓ]) =
                ((x₀ - (m : ℤ_[ℓ]) : ℤ_[ℓ]) : ℚ_[ℓ]) := by push_cast; rfl
            have hval0 : ((x₀ : ℚ_[ℓ]) - (m : ℚ_[ℓ])).valuation = 0 := by
              have hn : ‖(x₀ : ℚ_[ℓ]) - (m : ℚ_[ℓ])‖ = 1 := by rw [hcoe]; exact hv_norm
              rw [Padic.norm_eq_zpow_neg_valuation hvQ_ne] at hn
              have hp1 : (1 : ℝ) < (ℓ : ℝ) := Nat.one_lt_cast.mpr hℓ_prime.one_lt
              have : -((x₀ : ℚ_[ℓ]) - (m : ℚ_[ℓ])).valuation = 0 :=
                (zpow_right_strictMono₀ hp1).injective (hn.trans (zpow_zero _).symm)
              omega
            rw [hval0, Int.cast_zero]; rfl
          · rw [← hP₀_snd, pi3KummerSecond_some_of_ne hns₀ hxbar1, padicUnitClassHom_of]
            have hunit : (padicUnit ((x₀ : ℚ_[ℓ]) - (m : ℚ_[ℓ])) hvQ_ne : ℤ_[ℓ]) =
                x₀ - (m : ℤ_[ℓ]) := by
              have := padicUnit_of_norm_eq_one hv_norm
              convert this using 1
              push_cast; rfl
            unfold fieldSquareClassOf; congr 1; ext; simp [hunit, hv_int_mod]

open scoped Classical in
/-- **Ramified Odd-Prime `ℚ_[p]` Local Kummer Image (`p > 3`, `padicValInt p m = 1`)**:
`im(δ_{ℚ_[p], m})` is the exact `4`-element image of `E_{m, π/3}[2]`. -/
theorem mem_range_pi3KummerHom_padic_ramified {p : ℕ} [Fact p.Prime] {m : ℤ}
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hm : m ≠ 0) (hvm : padicValInt p m = 1)
    (c : Additive (FieldSquareClass ℚ_[p] × FieldSquareClass ℚ_[p])) :
    c ∈ (pi3KummerHom (six_mul_cast_ne_zero (K := ℚ_[p]) hm)).range ↔
      c = 0 ∨
      c = pi3KummerHom (six_mul_cast_ne_zero (K := ℚ_[p]) hm)
            (pi3OriginTorsion (six_mul_cast_ne_zero (K := ℚ_[p]) hm)) ∨
      c = pi3KummerHom (six_mul_cast_ne_zero (K := ℚ_[p]) hm)
            (pi3NegThreeTorsion (six_mul_cast_ne_zero (K := ℚ_[p]) hm)) ∨
      c = pi3KummerHom (six_mul_cast_ne_zero (K := ℚ_[p]) hm)
            (pi3PosOneTorsion (six_mul_cast_ne_zero (K := ℚ_[p]) hm)) := by
  classical
  have hm6 := six_mul_cast_ne_zero (K := ℚ_[p]) hm
  have hp_prime : p.Prime := Fact.out
  have hp_not_dvd_3 : ¬((p : ℤ) ∣ 3) := by
    intro h
    have hn : p ∣ 3 := Int.natCast_dvd_natCast.mp h
    rcases (Nat.dvd_prime Nat.prime_three).mp hn with h1 | h3
    · exact hp_prime.ne_one h1
    · exact hp3 h3
  have hp_not_dvd_2 : ¬((p : ℤ) ∣ 2) := by
    intro h
    have hn : p ∣ 2 := Int.natCast_dvd_natCast.mp h
    rcases (Nat.dvd_prime Nat.prime_two).mp hn with h1 | h2
    · exact hp_prime.ne_one h1
    · exact hp2 h2
  have hval_m : (m : ℚ_[p]).valuation = 1 := by
    rw [Padic.valuation_intCast, hvm, Nat.cast_one]
  have hval_negm : (-(m : ℚ_[p])).valuation = 1 := by
    have : -(m : ℚ_[p]) = (-1 : ℚ_[p]) * (m : ℚ_[p]) := by ring
    have hv1 : (-1 : ℚ_[p]).valuation = 0 := by
      have : (-1 : ℚ_[p]) = ((-1 : ℤ) : ℚ_[p]) := by push_cast; rfl
      rw [this, Padic.valuation_intCast, padicValInt.eq_zero_of_not_dvd (by
        intro h
        have : p ∣ 1 := Int.natCast_dvd_natCast.mp (dvd_neg.mp h)
        exact hp_prime.not_dvd_one this), Nat.cast_zero]
    rw [this, Padic.valuation_mul (by norm_num) (Int.cast_ne_zero.mpr hm), hv1, hval_m, zero_add]
  have hval_3 : (3 : ℚ_[p]).valuation = 0 := by
    have : (3 : ℚ_[p]) = ((3 : ℤ) : ℚ_[p]) := by norm_num
    rw [this, Padic.valuation_intCast, padicValInt.eq_zero_of_not_dvd hp_not_dvd_3, Nat.cast_zero]
  have hval_4 : (4 : ℚ_[p]).valuation = 0 := by
    have : (4 : ℚ_[p]) = (2 : ℚ_[p]) * 2 := by norm_num
    have hv2 : (2 : ℚ_[p]).valuation = 0 := by
      have : (2 : ℚ_[p]) = ((2 : ℤ) : ℚ_[p]) := by norm_num
      rw [this, Padic.valuation_intCast, padicValInt.eq_zero_of_not_dvd hp_not_dvd_2, Nat.cast_zero]
    rw [this, Padic.valuation_mul (by norm_num) (by norm_num), hv2, add_zero]
  have hval_3m : (3 * (m : ℚ_[p])).valuation = 1 := by
    rw [Padic.valuation_mul (by norm_num) (Int.cast_ne_zero.mpr hm), hval_3, hval_m, zero_add]
  have hval_4m : (4 * (m : ℚ_[p])).valuation = 1 := by
    rw [Padic.valuation_mul (by norm_num) (Int.cast_ne_zero.mpr hm), hval_4, hval_m, zero_add]
  constructor
  · rintro ⟨P, rfl⟩
    rcases P with _ | ⟨x, y, hns⟩
    · exact Or.inl rfl
    · have heq := (pi3CongruentCurve_nonsingular_iff hm6 x y).mp hns
      by_cases hx0 : x = 0
      · have hy0 : y = 0 := by rw [hx0, zero_mul, zero_mul] at heq; exact sq_eq_zero_iff.mp heq
        have hP : (Point.some x y hns : (pi3CongruentCurve ℚ_[p] m).toAffine.Point) =
            pi3OriginTorsion hm6 := by subst hx0; subst hy0; rfl
        rw [hP]; exact Or.inr (Or.inl rfl)
      · by_cases hx3 : x + 3 * (m : ℚ_[p]) = 0
        · have hy0 : y = 0 := by rw [hx3, mul_zero, zero_mul] at heq; exact sq_eq_zero_iff.mp heq
          have hx_eq : x = -3 * (m : ℚ_[p]) := by linear_combination hx3
          have hP : (Point.some x y hns : (pi3CongruentCurve ℚ_[p] m).toAffine.Point) =
              pi3NegThreeTorsion hm6 := by subst hx_eq; subst hy0; rfl
          rw [hP]; exact Or.inr (Or.inr (Or.inl rfl))
        · by_cases hx1 : x - (m : ℚ_[p]) = 0
          · have hy0 : y = 0 := by rw [hx1, mul_zero] at heq; exact sq_eq_zero_iff.mp heq
            have hx_eq : x = (m : ℚ_[p]) := sub_eq_zero.mp hx1
            have hP : (Point.some x y hns : (pi3CongruentCurve ℚ_[p] m).toAffine.Point) =
                pi3PosOneTorsion hm6 := by subst hx_eq; subst hy0; rfl
            rw [hP]; exact Or.inr (Or.inr (Or.inr rfl))
          · -- Generic `x ∉ {0, -3 m, m}`: split into `v_p(x) ≤ 0`, `v_p(x) ≥ 2`, `v_p(x) = 1`.
            rcases lt_trichotomy x.valuation 1 with hlt1 | heq1 | hgt1
            · -- `x.valuation ≤ 0 < 1`: maps to `0`.
              left
              apply Additive.toMul.injective
              ext
              · rw [pi3KummerHom_fst, pi3KummerFirst_some_of_ne hm6 hns hx3]
                have hcu := fieldSquareClassOf_padic_odd_add_of_lt hp2 hx0
                  (b := 3 * (m : ℚ_[p])) (Or.inr (by rw [hval_3m]; exact hlt1))
                have hcv : fieldSquareClassOf (x - (m : ℚ_[p])) hx1 = fieldSquareClassOf x hx0 := by
                  have hc := fieldSquareClassOf_padic_odd_add_of_lt hp2 hx0
                    (b := -(m : ℚ_[p])) (Or.inr (by rw [hval_negm]; exact hlt1))
                  convert hc using 1
                  unfold fieldSquareClassOf; congr 1; ext; dsimp; ring
                have hcub := pi3Cubic_fieldSquareClass_mul heq hx0 hx3 hx1
                rw [hcu, hcv, fieldSquareClass_mul_self, one_mul] at hcub
                exact hcu.trans hcub
              · rw [pi3KummerHom_snd, pi3KummerSecond_some_of_ne hns hx1]
                have hcu := fieldSquareClassOf_padic_odd_add_of_lt hp2 hx0
                  (b := 3 * (m : ℚ_[p])) (Or.inr (by rw [hval_3m]; exact hlt1))
                have hcv : fieldSquareClassOf (x - (m : ℚ_[p])) hx1 = fieldSquareClassOf x hx0 := by
                  have hc := fieldSquareClassOf_padic_odd_add_of_lt hp2 hx0
                    (b := -(m : ℚ_[p])) (Or.inr (by rw [hval_negm]; exact hlt1))
                  convert hc using 1
                  unfold fieldSquareClassOf; congr 1; ext; dsimp; ring
                have hcub := pi3Cubic_fieldSquareClass_mul heq hx0 hx3 hx1
                rw [hcu, hcv, fieldSquareClass_mul_self, one_mul] at hcub
                exact hcv.trans hcub
            · -- `x.valuation = 1`: maps to `δ((-3 m, 0))` or `δ((m, 0))`.
              have hy0 : y ≠ 0 := by
                intro hy; rw [hy, zero_pow (by norm_num)] at heq
                exact mul_ne_zero (mul_ne_zero hx0 hx3) hx1 heq.symm
              have hsum_val : (x.valuation + (x + 3 * (m : ℚ_[p])).valuation) +
                  (x - (m : ℚ_[p])).valuation = 2 * y.valuation := by
                have hv_lhs : (y ^ 2).valuation = 2 * y.valuation := by
                  rw [Padic.valuation_pow]; norm_num
                rw [heq, Padic.valuation_mul (mul_ne_zero hx0 hx3) hx1,
                  Padic.valuation_mul hx0 hx3] at hv_lhs
                exact hv_lhs
              have hu_ge1 : 1 ≤ (x + 3 * (m : ℚ_[p])).valuation := by
                have := Padic.le_valuation_add hx3
                rw [heq1, hval_3m] at this; omega
              have hv_ge1 : 1 ≤ (x - (m : ℚ_[p])).valuation := by
                have hx1' : x + -(m : ℚ_[p]) ≠ 0 := by simpa [sub_eq_add_neg] using hx1
                have := Padic.le_valuation_add hx1'
                rw [heq1, hval_negm] at this
                simpa [sub_eq_add_neg] using (show 1 ≤ (x + -(m : ℚ_[p])).valuation by omega)
              have hor_gt : 1 < (x + 3 * (m : ℚ_[p])).valuation ∨
                  1 < (x - (m : ℚ_[p])).valuation := by
                by_contra hboth
                push Not at hboth
                omega
              rcases hor_gt with hu_gt | hv_gt
              · -- `(x + 3 m).valuation > 1`: maps to `δ((-3 m, 0))`!
                right; right; left
                have hne_neg3m : -(3 * (m : ℚ_[p])) ≠ 0 :=
                  neg_ne_zero.mpr (mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hm))
                have hv_neg3m : (-(3 * (m : ℚ_[p]))).valuation = 1 := by
                  have : -(3 * (m : ℚ_[p])) = (3 : ℚ_[p]) * -(m : ℚ_[p]) := by ring
                  rw [this, Padic.valuation_mul (by norm_num)
                    (neg_ne_zero.mpr (Int.cast_ne_zero.mpr hm)), hval_3, hval_negm, zero_add]
                have hne_neg4m : -(4 * (m : ℚ_[p])) ≠ 0 :=
                  neg_ne_zero.mpr (mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hm))
                have hv_neg4m : (-(4 * (m : ℚ_[p]))).valuation = 1 := by
                  have : -(4 * (m : ℚ_[p])) = (4 : ℚ_[p]) * -(m : ℚ_[p]) := by ring
                  rw [this, Padic.valuation_mul (by norm_num)
                    (neg_ne_zero.mpr (Int.cast_ne_zero.mpr hm)), hval_4, hval_negm, zero_add]
                have hcx : fieldSquareClassOf x hx0 =
                    fieldSquareClassOf 3 (three_ne_zero_of_six_mul_ne_zero hm6) *
                      fieldSquareClassOf (-(m : ℚ_[p]))
                        (neg_ne_zero.mpr (cast_ne_zero_of_six_mul_ne_zero hm6)) := by
                  have hc := fieldSquareClassOf_padic_odd_add_of_lt hp2 hne_neg3m
                    (b := x + 3 * (m : ℚ_[p])) (Or.inr (by rw [hv_neg3m]; exact hu_gt))
                  have h1 : fieldSquareClassOf x hx0 = fieldSquareClassOf (-(3 * (m : ℚ_[p]))) hne_neg3m := by
                    rw [← hc]; unfold fieldSquareClassOf; congr 1; ext; dsimp; ring
                  rw [h1, ← fieldSquareClassOf_mul]
                  unfold fieldSquareClassOf; congr 1; ext; dsimp; ring
                have hcv : fieldSquareClassOf (x - (m : ℚ_[p])) hx1 =
                    fieldSquareClassOf (-(m : ℚ_[p]))
                      (neg_ne_zero.mpr (cast_ne_zero_of_six_mul_ne_zero hm6)) := by
                  have hc := fieldSquareClassOf_padic_odd_add_of_lt hp2 hne_neg4m
                    (b := x + 3 * (m : ℚ_[p])) (Or.inr (by rw [hv_neg4m]; exact hu_gt))
                  have h1 : fieldSquareClassOf (x - (m : ℚ_[p])) hx1 =
                      fieldSquareClassOf (-(4 * (m : ℚ_[p]))) hne_neg4m := by
                    rw [← hc]; unfold fieldSquareClassOf; congr 1; ext; dsimp; ring
                  have h2 : fieldSquareClassOf (-(4 * (m : ℚ_[p]))) hne_neg4m =
                      fieldSquareClassOf ((2 : ℚ_[p]) ^ 2 * -(m : ℚ_[p]))
                        (mul_ne_zero (by norm_num)
                          (neg_ne_zero.mpr (cast_ne_zero_of_six_mul_ne_zero hm6))) := by
                    unfold fieldSquareClassOf; congr 1; ext; dsimp; ring
                  rw [h1, h2, fieldSquareClassOf_mul (by norm_num)
                    (neg_ne_zero.mpr (cast_ne_zero_of_six_mul_ne_zero hm6)),
                    fieldSquareClassOf_sq (by norm_num), one_mul]
                have hcub := pi3Cubic_fieldSquareClass_mul heq hx0 hx3 hx1
                rw [hcx, hcv] at hcub
                have hcu : fieldSquareClassOf (x + 3 * (m : ℚ_[p])) hx3 =
                    fieldSquareClassOf 3 (three_ne_zero_of_six_mul_ne_zero hm6) := by
                  let c3 := fieldSquareClassOf (3 : ℚ_[p]) (three_ne_zero_of_six_mul_ne_zero hm6)
                  let cm := fieldSquareClassOf (-(m : ℚ_[p]))
                    (neg_ne_zero.mpr (cast_ne_zero_of_six_mul_ne_zero hm6))
                  let cu := fieldSquareClassOf (x + 3 * (m : ℚ_[p])) hx3
                  change c3 * cm * cu * cm = 1 at hcub
                  have hsimp : c3 * cm * cu * cm = c3 * cu := by
                    rw [mul_assoc c3 cm cu, fieldSquareClass_mul_comm cm cu,
                      ← mul_assoc c3 cu cm, mul_assoc (c3 * cu) cm cm,
                      fieldSquareClass_mul_self, mul_one]
                  rw [hsimp] at hcub
                  calc
                    cu = c3 * (c3 * cu) := by rw [← mul_assoc, fieldSquareClass_mul_self, one_mul]
                    _ = c3 := by rw [hcub, mul_one]
                apply Additive.toMul.injective
                ext
                · rw [pi3KummerHom_fst, pi3KummerHom_fst,
                    pi3KummerFirst_some_of_ne hm6 hns hx3, pi3KummerFirst_negThreeTorsion, hcu]
                · rw [pi3KummerHom_snd, pi3KummerHom_snd,
                    pi3KummerSecond_some_of_ne hns hx1, pi3KummerSecond_negThreeTorsion hm6, hcv]
              · -- `(x - m).valuation > 1`: maps to `δ((m, 0))`!
                right; right; right
                have hnem := cast_ne_zero_of_six_mul_ne_zero hm6
                have hne4m : 4 * (m : ℚ_[p]) ≠ 0 := mul_ne_zero (by norm_num) hnem
                have hcx : fieldSquareClassOf x hx0 = fieldSquareClassOf (m : ℚ_[p]) hnem := by
                  have hc := fieldSquareClassOf_padic_odd_add_of_lt hp2 hnem
                    (b := x - (m : ℚ_[p])) (Or.inr (by rw [hval_m]; exact hv_gt))
                  rw [← hc]; unfold fieldSquareClassOf; congr 1; ext; dsimp; ring
                have hcu : fieldSquareClassOf (x + 3 * (m : ℚ_[p])) hx3 =
                    fieldSquareClassOf (m : ℚ_[p]) hnem := by
                  have hc := fieldSquareClassOf_padic_odd_add_of_lt hp2 hne4m
                    (b := x - (m : ℚ_[p])) (Or.inr (by rw [hval_4m]; exact hv_gt))
                  have h1 : fieldSquareClassOf (x + 3 * (m : ℚ_[p])) hx3 =
                      fieldSquareClassOf (4 * (m : ℚ_[p])) hne4m := by
                    rw [← hc]; unfold fieldSquareClassOf; congr 1; ext; dsimp; ring
                  have h2 : fieldSquareClassOf (4 * (m : ℚ_[p])) hne4m =
                      fieldSquareClassOf ((2 : ℚ_[p]) ^ 2 * (m : ℚ_[p]))
                        (mul_ne_zero (by norm_num) hnem) := by
                    unfold fieldSquareClassOf; congr 1
                  rw [h1, h2, fieldSquareClassOf_mul (by norm_num) hnem,
                    fieldSquareClassOf_sq (by norm_num), one_mul]
                have hcub := pi3Cubic_fieldSquareClass_mul heq hx0 hx3 hx1
                rw [hcx, hcu, fieldSquareClass_mul_self, one_mul] at hcub
                apply Additive.toMul.injective
                ext
                · rw [pi3KummerHom_fst, pi3KummerHom_fst,
                    pi3KummerFirst_some_of_ne hm6 hns hx3, pi3KummerFirst_posOneTorsion, hcu]
                · rw [pi3KummerHom_snd, pi3KummerHom_snd,
                    pi3KummerSecond_some_of_ne hns hx1, pi3KummerSecond_posOneTorsion hm6]
                  exact hcub
            · -- `x.valuation ≥ 2 > 1`: maps to `δ((0, 0))`!
              right; left
              have hne3m : 3 * (m : ℚ_[p]) ≠ 0 :=
                mul_ne_zero (by norm_num) (cast_ne_zero_of_six_mul_ne_zero hm6)
              have hnenegm : -(m : ℚ_[p]) ≠ 0 :=
                neg_ne_zero.mpr (cast_ne_zero_of_six_mul_ne_zero hm6)
              have hcu : fieldSquareClassOf (x + 3 * (m : ℚ_[p])) hx3 =
                  fieldSquareClassOf (3 * (m : ℚ_[p])) hne3m := by
                have hc := fieldSquareClassOf_padic_odd_add_of_lt hp2 hne3m
                  (b := x) (Or.inr (by rw [hval_3m]; exact hgt1))
                rw [← hc]; unfold fieldSquareClassOf; congr 1; ext; dsimp; ring
              have hcv : fieldSquareClassOf (x - (m : ℚ_[p])) hx1 =
                  fieldSquareClassOf (-(m : ℚ_[p])) hnenegm := by
                have hc := fieldSquareClassOf_padic_odd_add_of_lt hp2 hnenegm
                  (b := x) (Or.inr (by rw [hval_negm]; exact hgt1))
                rw [← hc]; unfold fieldSquareClassOf; congr 1; ext; dsimp; ring
              apply Additive.toMul.injective
              ext
              · rw [pi3KummerHom_fst, pi3KummerHom_fst,
                  pi3KummerFirst_some_of_ne hm6 hns hx3, pi3KummerFirst_originTorsion, hcu]
              · rw [pi3KummerHom_snd, pi3KummerHom_snd,
                  pi3KummerSecond_some_of_ne hns hx1, pi3KummerSecond_originTorsion hm6, hcv]
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨pi3OriginTorsion hm6, rfl⟩
    · exact ⟨pi3NegThreeTorsion hm6, rfl⟩
    · exact ⟨pi3PosOneTorsion hm6, rfl⟩

private theorem two_zmod3_ne_zero : (2 : ZMod 3) ≠ 0 := by decide

private theorem fieldSquareClass_zmod3_dichotomy (d : FieldSquareClass (ZMod 3)) :
    d = 1 ∨ d = fieldSquareClassOf (2 : ZMod 3) two_zmod3_ne_zero := by
  refine QuotientGroup.induction_on d fun u ↦ ?_
  have hne : (u : ZMod 3) ≠ 0 := Units.ne_zero u
  have hc : (QuotientGroup.mk u : FieldSquareClass (ZMod 3)) =
      fieldSquareClassOf (u : ZMod 3) hne := by
    unfold fieldSquareClassOf; congr 1; exact (Units.ext rfl)
  rw [hc]
  rcases (by decide : ∀ a : ZMod 3, a ≠ 0 → a = 1 ∨ a = 2) (u : ZMod 3) hne with hu1 | hu2
  · left
    have h1 : fieldSquareClassOf (u : ZMod 3) hne =
        fieldSquareClassOf ((1 : ZMod 3) ^ 2) one_ne_zero := by
      unfold fieldSquareClassOf; congr 1; exact Units.ext hu1
    rw [h1, fieldSquareClassOf_sq one_ne_zero]
  · right
    unfold fieldSquareClassOf; congr 1; exact Units.ext hu2

private theorem zmod3_intCast_eq_one_or_two {m : ℤ} (hm3 : ¬((3 : ℤ) ∣ m)) :
    (m : ZMod 3) = 1 ∨ (m : ZMod 3) = 2 := by
  have hne : (m : ZMod 3) ≠ 0 := fun h0 ↦
    hm3 ((ZMod.intCast_zmod_eq_zero_iff_dvd m 3).mp h0)
  revert hne
  generalize (m : ZMod 3) = a
  fin_cases a
  · intro h; exact (h rfl).elim
  · intro _; exact Or.inl rfl
  · intro _; exact Or.inr rfl

private theorem zmod2_ofAdd_dichotomy (a : Multiplicative (ZMod 2)) :
    a = 1 ∨ a = Multiplicative.ofAdd (1 : ZMod 2) := by
  have : Additive.toMul a = 0 ∨ Additive.toMul a = 1 := by
    generalize Additive.toMul a = x
    fin_cases x
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases this with h0 | h1
  · left; exact Additive.toMul.injective h0
  · right; exact Additive.toMul.injective h1

open scoped Classical in
/-- **`ℚ_[3]` Local Kummer Image (`3 ∤ m`)**:
`c ∈ im(δ_{ℚ_[3], m})` iff `c.2` has even `3`-adic valuation and `padicUnitClassHom c.2` equals
`1` when `c.1` has even `3`-adic valuation, and `[-m : ZMod 3]` when `c.1` has odd `3`-adic
valuation. -/
theorem mem_range_pi3KummerHom_padic_three [Fact (Nat.Prime 3)] {m : ℤ}
    (hm : m ≠ 0) (hm3 : ¬((3 : ℤ) ∣ m))
    (c : Additive (FieldSquareClass ℚ_[3] × FieldSquareClass ℚ_[3])) :
    c ∈ (pi3KummerHom (six_mul_cast_ne_zero (K := ℚ_[3]) hm)).range ↔
      padicValParity (Additive.toMul c).2 = 1 ∧
      padicUnitClassHom (Additive.toMul c).2 =
        (if padicValParity (Additive.toMul c).1 = 1 then 1
         else fieldSquareClassOf ((-m : ℤ) : ZMod 3) (by
           intro h0
           exact hm3 (dvd_neg.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd (-m) 3).mp h0)))) := by
  classical
  have hm6 := six_mul_cast_ne_zero (K := ℚ_[3]) hm
  have h32 : (3 : ℕ) ≠ 2 := by decide
  have hnegm_not_dvd : ¬((3 : ℤ) ∣ -m) := fun h ↦ hm3 (dvd_neg.mp h)
  have hnegm_zmod_ne : ((-m : ℤ) : ZMod 3) ≠ 0 := fun h0 ↦
    hnegm_not_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd (-m) 3).mp h0)
  have hval_m : (m : ℚ_[3]).valuation = 0 := by
    rw [Padic.valuation_intCast, padicValInt.eq_zero_of_not_dvd hm3, Nat.cast_zero]
  have hval_negm : (-(m : ℚ_[3])).valuation = 0 := by
    have : -(m : ℚ_[3]) = ((-m : ℤ) : ℚ_[3]) := by simp
    rw [this, Padic.valuation_intCast, padicValInt.eq_zero_of_not_dvd hnegm_not_dvd, Nat.cast_zero]
  have hval_3 : (3 : ℚ_[3]).valuation = 1 := Padic.valuation_p
  have hval_3m : (3 * (m : ℚ_[3])).valuation = 1 := by
    rw [Padic.valuation_mul (by norm_num) (Int.cast_ne_zero.mpr hm), hval_3, hval_m, add_zero]
  have hv_3_par : padicValParity (p := 3)
      (fieldSquareClassOf (3 : ℚ_[3]) (three_ne_zero_of_six_mul_ne_zero hm6)) =
      Multiplicative.ofAdd (1 : ZMod 2) := by
    rw [padicValParity_of, hval_3]; rfl
  have hv_3_ne : padicValParity (p := 3)
      (fieldSquareClassOf (3 : ℚ_[3]) (three_ne_zero_of_six_mul_ne_zero hm6)) ≠ 1 := by
    rw [hv_3_par]; intro h
    have : (1 : ZMod 2) = 0 := Additive.ofMul.injective h
    exact one_ne_zero this
  have hv_m_par : padicValParity (p := 3)
      (fieldSquareClassOf (m : ℚ_[3]) (cast_ne_zero_of_six_mul_ne_zero hm6)) = 1 :=
    padicValParity_intCast_of_not_dvd hm3
  have hv_negm_par : padicValParity (p := 3)
      (fieldSquareClassOf (-(m : ℚ_[3]))
        (neg_ne_zero.mpr (cast_ne_zero_of_six_mul_ne_zero hm6))) = 1 := by
    have hc : fieldSquareClassOf (-(m : ℚ_[3]))
        (neg_ne_zero.mpr (cast_ne_zero_of_six_mul_ne_zero hm6)) =
        fieldSquareClassOf ((-m : ℤ) : ℚ_[3])
          (Int.cast_ne_zero.mpr (neg_ne_zero.mpr hm)) := by
      unfold fieldSquareClassOf; congr 1
    rw [hc]; exact padicValParity_intCast_of_not_dvd hnegm_not_dvd
  have hu_negm_cls : padicUnitClassHom (p := 3)
      (fieldSquareClassOf (-(m : ℚ_[3]))
        (neg_ne_zero.mpr (cast_ne_zero_of_six_mul_ne_zero hm6))) =
      fieldSquareClassOf ((-m : ℤ) : ZMod 3) hnegm_zmod_ne := by
    have hc : fieldSquareClassOf (-(m : ℚ_[3]))
        (neg_ne_zero.mpr (cast_ne_zero_of_six_mul_ne_zero hm6)) =
        fieldSquareClassOf ((-m : ℤ) : ℚ_[3])
          (Int.cast_ne_zero.mpr (neg_ne_zero.mpr hm)) := by
      unfold fieldSquareClassOf; congr 1
    rw [hc, padicUnitClassHom_intCast_of_not_dvd hnegm_not_dvd]
  have hv_3m_ne : padicValParity (p := 3)
      (fieldSquareClassOf (3 * (m : ℚ_[3]))
        (mul_ne_zero (three_ne_zero_of_six_mul_ne_zero hm6) (cast_ne_zero_of_six_mul_ne_zero hm6))) ≠ 1 := by
    rw [fieldSquareClassOf_mul (three_ne_zero_of_six_mul_ne_zero hm6)
      (cast_ne_zero_of_six_mul_ne_zero hm6), map_mul, hv_3_par, hv_m_par, mul_one]
    intro h; exact one_ne_zero (Additive.ofMul.injective h)
  constructor
  · rintro ⟨P, rfl⟩
    rw [pi3KummerHom_fst, pi3KummerHom_snd]
    rcases P with _ | ⟨x, y, hns⟩
    · change padicValParity (1 : FieldSquareClass ℚ_[3]) = 1 ∧
        padicUnitClassHom (1 : FieldSquareClass ℚ_[3]) =
          if padicValParity (1 : FieldSquareClass ℚ_[3]) = 1 then 1 else _
      simp
    · have heq := (pi3CongruentCurve_nonsingular_iff hm6 x y).mp hns
      by_cases hx3 : x + 3 * (m : ℚ_[3]) = 0
      · have hy0 : y = 0 := by rw [hx3, mul_zero, zero_mul] at heq; exact sq_eq_zero_iff.mp heq
        have hx_eq : x = -3 * (m : ℚ_[3]) := by linear_combination hx3
        have hP : (Point.some x y hns : (pi3CongruentCurve ℚ_[3] m).toAffine.Point) =
            pi3NegThreeTorsion hm6 := by subst hx_eq; subst hy0; rfl
        rw [hP, pi3KummerFirst_negThreeTorsion, pi3KummerSecond_negThreeTorsion hm6]
        simp only [hv_3_ne, ↓reduceIte]
        exact ⟨hv_negm_par, hu_negm_cls⟩
      · by_cases hx1 : x - (m : ℚ_[3]) = 0
        · have hy0 : y = 0 := by rw [hx1, mul_zero] at heq; exact sq_eq_zero_iff.mp heq
          have hx_eq : x = (m : ℚ_[3]) := sub_eq_zero.mp hx1
          have hP : (Point.some x y hns : (pi3CongruentCurve ℚ_[3] m).toAffine.Point) =
              pi3PosOneTorsion hm6 := by subst hx_eq; subst hy0; rfl
          rw [hP, pi3KummerFirst_posOneTorsion, pi3KummerSecond_posOneTorsion hm6]
          simp [hv_m_par]
        · by_cases hx0 : x = 0
          · have hy0 : y = 0 := by rw [hx0, zero_mul, zero_mul] at heq; exact sq_eq_zero_iff.mp heq
            have hP : (Point.some x y hns : (pi3CongruentCurve ℚ_[3] m).toAffine.Point) =
                pi3OriginTorsion hm6 := by subst hx0; subst hy0; rfl
            rw [hP, pi3KummerFirst_originTorsion, pi3KummerSecond_originTorsion hm6]
            simp only [hv_3m_ne, ↓reduceIte]
            exact ⟨hv_negm_par, hu_negm_cls⟩
          · rw [pi3KummerFirst_some_of_ne hm6 hns hx3, pi3KummerSecond_some_of_ne hns hx1]
            rcases lt_trichotomy x.valuation 0 with hlt | heq0 | hgt
            · -- `x.valuation < 0`: `([1], [1])`.
              have hcu := fieldSquareClassOf_padic_odd_add_of_lt h32 hx0
                (b := 3 * (m : ℚ_[3])) (Or.inr (by rw [hval_3m]; omega))
              have hcv : fieldSquareClassOf (x - (m : ℚ_[3])) hx1 = fieldSquareClassOf x hx0 := by
                have hc := fieldSquareClassOf_padic_odd_add_of_lt h32 hx0
                  (b := -(m : ℚ_[3])) (Or.inr (by rw [hval_negm]; exact hlt))
                convert hc using 1
                unfold fieldSquareClassOf; congr 1; apply Units.ext; dsimp; ring
              have hcub := pi3Cubic_fieldSquareClass_mul heq hx0 hx3 hx1
              rw [hcu, hcv, fieldSquareClass_mul_self, one_mul] at hcub
              rw [hcu, hcv, hcub]
              simp
            · -- `x.valuation = 0`: `[x + 3 m] = [x]`, `[x - m] = 1`, `padicValParity [x] = 1`.
              have hcu := fieldSquareClassOf_padic_odd_add_of_lt h32 hx0
                (b := 3 * (m : ℚ_[3])) (Or.inr (by rw [heq0, hval_3m]; norm_num))
              have hcub := pi3Cubic_fieldSquareClass_mul heq hx0 hx3 hx1
              rw [hcu, fieldSquareClass_mul_self, one_mul] at hcub
              have hvx : padicValParity (fieldSquareClassOf x hx0) = 1 := by
                rw [padicValParity_of, heq0, Int.cast_zero]; rfl
              rw [hcu, hcub, hvx]
              simp
            · -- `x.valuation > 0`: `[x - m] = [-m]` and `(x + 3 m).valuation` is odd.
              have hnenegm : -(m : ℚ_[3]) ≠ 0 :=
                neg_ne_zero.mpr (cast_ne_zero_of_six_mul_ne_zero hm6)
              have hcv : fieldSquareClassOf (x - (m : ℚ_[3])) hx1 =
                  fieldSquareClassOf (-(m : ℚ_[3])) hnenegm := by
                have hc := fieldSquareClassOf_padic_odd_add_of_lt h32 hnenegm
                  (b := x) (Or.inr (by rw [hval_negm]; exact hgt))
                rw [← hc]; unfold fieldSquareClassOf; congr 1; apply Units.ext; dsimp; ring
              have hv_v_zero : (x - (m : ℚ_[3])).valuation = 0 := by
                have hv := padic_valuation_add_eq_left_of_lt (a := -(m : ℚ_[3])) (b := x)
                  hnenegm (Or.inr (by rw [hval_negm]; exact hgt))
                have h1 : -(m : ℚ_[3]) + x = x - (m : ℚ_[3]) := by ring
                rw [h1, hval_negm] at hv; exact hv
              have hy0 : y ≠ 0 := by
                intro hy; rw [hy, zero_pow (by norm_num)] at heq
                exact mul_ne_zero (mul_ne_zero hx0 hx3) hx1 heq.symm
              have hsum_val : (x.valuation + (x + 3 * (m : ℚ_[3])).valuation) +
                  (x - (m : ℚ_[3])).valuation = 2 * y.valuation := by
                have hv_lhs : (y ^ 2).valuation = 2 * y.valuation := by
                  rw [Padic.valuation_pow]; norm_num
                rw [heq, Padic.valuation_mul (mul_ne_zero hx0 hx3) hx1,
                  Padic.valuation_mul hx0 hx3] at hv_lhs
                exact hv_lhs
              have hu_not_even : ¬Even (x + 3 * (m : ℚ_[3])).valuation := by
                rcases eq_or_lt_of_le (show 1 ≤ x.valuation by omega) with hx_eq1 | hx_gt1
                · rintro ⟨k, hk⟩; omega
                · have hne3m : 3 * (m : ℚ_[3]) ≠ 0 :=
                    mul_ne_zero (by norm_num) (cast_ne_zero_of_six_mul_ne_zero hm6)
                  have hvu1 : (x + 3 * (m : ℚ_[3])).valuation = 1 := by
                    have hv := padic_valuation_add_eq_left_of_lt (a := 3 * (m : ℚ_[3])) (b := x)
                      hne3m (Or.inr (by rw [hval_3m]; exact hx_gt1))
                    rw [add_comm] at hv; exact hv.trans hval_3m
                  rw [hvu1]; rintro ⟨k, hk⟩; omega
              have hpar_ne : padicValParity (fieldSquareClassOf (x + 3 * (m : ℚ_[3])) hx3) ≠ 1 := by
                rw [padicValParity_of]
                intro h1
                exact hu_not_even ((int_cast_zmod2_eq_zero_iff_even _).mp
                  (Additive.ofMul.injective h1))
              rw [hcv]
              simp only [hpar_ne, ↓reduceIte]
              exact ⟨hv_negm_par, hu_negm_cls⟩
  · -- Sufficiency: first construct `P_two` realizing `([2], 1)`.
    rintro ⟨hv2, hu2⟩
    have h2_cls : padicUnitClassHom (p := 3) (fieldSquareClassOf (2 : ℚ_[3]) (by norm_num)) =
        fieldSquareClassOf (2 : ZMod 3) two_zmod3_ne_zero := by
      simpa using padicUnitClassHom_intCast_of_not_dvd (p := 3) (k := 2) (by norm_num)
    have h2_par : padicValParity (p := 3) (fieldSquareClassOf (2 : ℚ_[3]) (by norm_num)) = 1 := by
      simpa using padicValParity_intCast_of_not_dvd (p := 3) (k := 2) (by norm_num)
    have hex_Ptwo : ∃ P₂ : (pi3CongruentCurve ℚ_[3] m).toAffine.Point,
        pi3KummerHom hm6 P₂ =
          Additive.ofMul (fieldSquareClassOf (2 : ℚ_[3]) (by norm_num), 1) := by
      rcases zmod3_intCast_eq_one_or_two hm3 with hm_mod1 | hm_mod2
      · -- `(m : ZMod 3) = 1`: take `x₀ = -m ∈ ℤ_[3]`, where `rhs = 4 m³ ≡ 1 (mod 3)`.
        let x₀ : ℤ_[3] := -(m : ℤ_[3])
        let rhs : ℤ_[3] := x₀ * (x₀ + 3 * (m : ℤ_[3])) * (x₀ - (m : ℤ_[3]))
        have hrhs_eq : rhs = 4 * (m : ℤ_[3]) ^ 3 := by dsimp [rhs, x₀]; ring
        have hrhs_mod : PadicInt.toZMod rhs = 1 := by
          rw [hrhs_eq, map_mul, map_ofNat, map_pow, map_intCast, hm_mod1]
          rfl
        have hrhs_norm : ‖rhs‖ = 1 := by
          by_contra hne1
          have hlt : ‖rhs‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one _) hne1
          have h0 := (padicInt_norm_lt_one_iff_toZMod_eq_zero rhs).mp hlt
          rw [hrhs_mod] at h0; exact one_ne_zero h0
        obtain ⟨y₀, hy₀⟩ := (exists_sq_eq_padicInt_of_odd h32 hrhs_norm).mpr
          ⟨1, one_ne_zero, by rw [one_pow, hrhs_mod]⟩
        have hyQ : (y₀ : ℚ_[3]) ^ 2 =
            (-(m : ℚ_[3])) * (-(m : ℚ_[3]) + 3 * (m : ℚ_[3])) * (-(m : ℚ_[3]) - (m : ℚ_[3])) := by
          have h1 : (y₀ : ℚ_[3]) ^ 2 = (rhs : ℚ_[3]) := by
            simpa only [PadicInt.coe_pow] using congrArg (fun t : ℤ_[3] ↦ (t : ℚ_[3])) hy₀
          rw [h1]; dsimp [rhs, x₀]; norm_cast
        have hnsP : (pi3CongruentCurve ℚ_[3] m).toAffine.Nonsingular (-(m : ℚ_[3])) (y₀ : ℚ_[3]) :=
          (pi3CongruentCurve_nonsingular_iff hm6 _ _).mpr hyQ
        refine ⟨Point.some (-(m : ℚ_[3])) (y₀ : ℚ_[3]) hnsP, ?_⟩
        have hu_ne : -(m : ℚ_[3]) + 3 * (m : ℚ_[3]) ≠ 0 := by
          have : -(m : ℚ_[3]) + 3 * (m : ℚ_[3]) = ((2 * m : ℤ) : ℚ_[3]) := by push_cast; ring
          rw [this]; exact Int.cast_ne_zero.mpr (mul_ne_zero (by norm_num) hm)
        have hv_ne : -(m : ℚ_[3]) - (m : ℚ_[3]) ≠ 0 := by
          have : -(m : ℚ_[3]) - (m : ℚ_[3]) = ((-2 * m : ℤ) : ℚ_[3]) := by push_cast; ring
          rw [this]; exact Int.cast_ne_zero.mpr (mul_ne_zero (by norm_num) hm)
        have h3_not_dvd_2m : ¬((3 : ℤ) ∣ 2 * m) := by
          intro h
          rcases Int.Prime.dvd_mul' Nat.prime_three h with h2 | hm'
          · norm_num at h2
          · exact hm3 hm'
        have h3_not_dvd_neg2m : ¬((3 : ℤ) ∣ -2 * m) := by
          intro h; apply h3_not_dvd_2m
          have : (2 * m : ℤ) = -(-2 * m) := by ring
          rw [this]; exact dvd_neg.mpr h
        apply Additive.toMul.injective
        ext
        · change pi3KummerFirst hm6 (Point.some (-(m : ℚ_[3])) (y₀ : ℚ_[3]) hnsP) =
            fieldSquareClassOf (2 : ℚ_[3]) (by norm_num)
          rw [pi3KummerFirst_some_of_ne hm6 hnsP hu_ne]
          have hc : fieldSquareClassOf (-(m : ℚ_[3]) + 3 * (m : ℚ_[3])) hu_ne =
              fieldSquareClassOf ((2 * m : ℤ) : ℚ_[3])
                (Int.cast_ne_zero.mpr (mul_ne_zero (by norm_num) hm)) := by
            unfold fieldSquareClassOf; congr 1; apply Units.ext; dsimp; push_cast; ring
          rw [hc]
          apply fieldSquareClass_padic_odd_ext h32
          · rw [padicValParity_intCast_of_not_dvd h3_not_dvd_2m, h2_par]
          · rw [padicUnitClassHom_intCast_of_not_dvd h3_not_dvd_2m, h2_cls]
            unfold fieldSquareClassOf; congr 1; apply Units.ext
            change ((2 * m : ℤ) : ZMod 3) = 2
            rw [Int.cast_mul, hm_mod1]; rfl
        · change pi3KummerSecond (Point.some (-(m : ℚ_[3])) (y₀ : ℚ_[3]) hnsP) = 1
          rw [pi3KummerSecond_some_of_ne hnsP hv_ne]
          have hc : fieldSquareClassOf (-(m : ℚ_[3]) - (m : ℚ_[3])) hv_ne =
              fieldSquareClassOf ((-2 * m : ℤ) : ℚ_[3])
                (Int.cast_ne_zero.mpr (mul_ne_zero (by norm_num) hm)) := by
            unfold fieldSquareClassOf; congr 1; apply Units.ext; dsimp; push_cast; ring
          rw [hc]
          apply fieldSquareClass_padic_odd_ext h32
          · rw [padicValParity_intCast_of_not_dvd h3_not_dvd_neg2m, map_one]
          · rw [padicUnitClassHom_intCast_of_not_dvd h3_not_dvd_neg2m, map_one]
            have h1 : fieldSquareClassOf ((-2 * m : ℤ) : ZMod 3) (by
                intro h0
                exact h3_not_dvd_neg2m ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h0)) =
                fieldSquareClassOf ((1 : ZMod 3) ^ 2) one_ne_zero := by
              unfold fieldSquareClassOf; congr 1; apply Units.ext
              change ((-2 * m : ℤ) : ZMod 3) = 1 ^ 2
              rw [Int.cast_mul, hm_mod1]; rfl
            rw [h1, fieldSquareClassOf_sq one_ne_zero]
      · -- `(m : ZMod 3) = 2`: `pi3PosOneTorsion hm6` directly gives `([m], 1) = ([2], 1)`!
        refine ⟨pi3PosOneTorsion hm6, ?_⟩
        apply Additive.toMul.injective
        ext
        · change pi3KummerFirst hm6 (pi3PosOneTorsion hm6) =
            fieldSquareClassOf (2 : ℚ_[3]) (by norm_num)
          rw [pi3KummerFirst_posOneTorsion hm6]
          apply fieldSquareClass_padic_odd_ext h32
          · rw [hv_m_par, h2_par]
          · rw [padicUnitClassHom_intCast_of_not_dvd hm3, h2_cls]
            unfold fieldSquareClassOf; congr 1; apply Units.ext; exact hm_mod2
        · change pi3KummerSecond (pi3PosOneTorsion hm6) = 1
          exact pi3KummerSecond_posOneTorsion hm6
    obtain ⟨P₂, hP₂⟩ := hex_Ptwo
    by_cases hv1 : padicValParity (Additive.toMul c).1 = 1
    · simp only [hv1, ↓reduceIte] at hu2
      have hc2_eq : (Additive.toMul c).2 = 1 :=
        fieldSquareClass_padic_odd_ext h32 (hv2.trans (map_one _).symm)
          (hu2.trans (map_one _).symm)
      rcases fieldSquareClass_zmod3_dichotomy (padicUnitClassHom (Additive.toMul c).1) with
        hu1_1 | hu1_2
      · refine ⟨0, ?_⟩
        apply Additive.toMul.injective
        ext
        · rw [pi3KummerHom_fst, pi3KummerFirst_zero]
          exact (fieldSquareClass_padic_odd_ext h32 (hv1.trans (map_one _).symm)
            (hu1_1.trans (map_one _).symm)).symm
        · rw [pi3KummerHom_snd, pi3KummerSecond_zero, hc2_eq]
      · refine ⟨P₂, ?_⟩
        apply Additive.toMul.injective
        ext
        · rw [hP₂]; change fieldSquareClassOf (2 : ℚ_[3]) (by norm_num) = (Additive.toMul c).1
          exact fieldSquareClass_padic_odd_ext h32 (h2_par.trans hv1.symm)
            (h2_cls.trans hu1_2.symm)
        · rw [hP₂, hc2_eq]; rfl
    · simp only [hv1, ↓reduceIte] at hu2
      have hv1_odd : padicValParity (Additive.toMul c).1 = Multiplicative.ofAdd (1 : ZMod 2) :=
        (zmod2_ofAdd_dichotomy _).resolve_left hv1
      have hc2_eq : (Additive.toMul c).2 =
          fieldSquareClassOf (-(m : ℚ_[3]))
            (neg_ne_zero.mpr (cast_ne_zero_of_six_mul_ne_zero hm6)) :=
        fieldSquareClass_padic_odd_ext h32 (hv2.trans hv_negm_par.symm)
          (hu2.trans hu_negm_cls.symm)
      let c₁' := (Additive.toMul c).1 *
        fieldSquareClassOf (3 : ℚ_[3]) (three_ne_zero_of_six_mul_ne_zero hm6)
      have hv1' : padicValParity c₁' = 1 := by
        dsimp [c₁']; rw [map_mul, hv1_odd, hv_3_par]; rfl
      rcases fieldSquareClass_zmod3_dichotomy (padicUnitClassHom c₁') with hu1'_1 | hu1'_2
      · refine ⟨pi3NegThreeTorsion hm6, ?_⟩
        have hc1'_eq : c₁' = 1 :=
          fieldSquareClass_padic_odd_ext h32 (hv1'.trans (map_one _).symm)
            (hu1'_1.trans (map_one _).symm)
        have hc1_eq : (Additive.toMul c).1 =
            fieldSquareClassOf (3 : ℚ_[3]) (three_ne_zero_of_six_mul_ne_zero hm6) := by
          calc
            (Additive.toMul c).1 = c₁' *
                fieldSquareClassOf (3 : ℚ_[3]) (three_ne_zero_of_six_mul_ne_zero hm6) := by
              dsimp [c₁']; rw [mul_assoc, fieldSquareClass_mul_self, mul_one]
            _ = _ := by rw [hc1'_eq, one_mul]
        apply Additive.toMul.injective
        ext
        · rw [pi3KummerHom_fst, pi3KummerFirst_negThreeTorsion hm6, hc1_eq]
        · rw [pi3KummerHom_snd, pi3KummerSecond_negThreeTorsion hm6, hc2_eq]
      · refine ⟨P₂ + pi3NegThreeTorsion hm6, ?_⟩
        have hc1'_eq : c₁' = fieldSquareClassOf (2 : ℚ_[3]) (by norm_num) :=
          fieldSquareClass_padic_odd_ext h32 (hv1'.trans h2_par.symm) (hu1'_2.trans h2_cls.symm)
        have hc1_eq : (Additive.toMul c).1 =
            fieldSquareClassOf (2 : ℚ_[3]) (by norm_num) *
              fieldSquareClassOf (3 : ℚ_[3]) (three_ne_zero_of_six_mul_ne_zero hm6) := by
          calc
            (Additive.toMul c).1 = c₁' *
                fieldSquareClassOf (3 : ℚ_[3]) (three_ne_zero_of_six_mul_ne_zero hm6) := by
              dsimp [c₁']; rw [mul_assoc, fieldSquareClass_mul_self, mul_one]
            _ = _ := by rw [hc1'_eq]
        rw [map_add, hP₂]
        apply Additive.toMul.injective
        ext
        · change fieldSquareClassOf (2 : ℚ_[3]) (by norm_num) *
            pi3KummerFirst hm6 (pi3NegThreeTorsion hm6) = (Additive.toMul c).1
          rw [pi3KummerFirst_negThreeTorsion hm6, hc1_eq]
        · change 1 * pi3KummerSecond (pi3NegThreeTorsion hm6) = (Additive.toMul c).2
          rw [one_mul, pi3KummerSecond_negThreeTorsion hm6, hc2_eq]

/-! ## Section 5: `ℚ_[2]` Local Kummer Images for `m ≡ 5 (mod 8)` and `m ≡ 3 (mod 8)` -/

/-- Mod-`4` `2`-adic unit invariant `FieldSquareClass ℚ_[2] → ZMod 4`. -/
noncomputable def padicTwoUnitMod4 (c : FieldSquareClass ℚ_[2]) : ZMod 4 :=
  ZMod.castHom (by norm_num : 4 ∣ 8) (ZMod 4) (padicTwoUnitMod8 c)

theorem padicTwoUnitMod4_eq_cast (c : FieldSquareClass ℚ_[2]) :
    padicTwoUnitMod4 c = ZMod.cast (padicTwoUnitMod8 c) := by
  unfold padicTwoUnitMod4
  exact ZMod.castHom_apply _

theorem padicTwoUnitMod4_one : padicTwoUnitMod4 1 = 1 := by
  unfold padicTwoUnitMod4
  rw [padicTwoUnitMod8_one, map_one]

theorem padicTwoUnitMod4_mul (c₁ c₂ : FieldSquareClass ℚ_[2]) :
    padicTwoUnitMod4 (c₁ * c₂) = padicTwoUnitMod4 c₁ * padicTwoUnitMod4 c₂ := by
  unfold padicTwoUnitMod4
  rw [padicTwoUnitMod8_mul, map_mul]

theorem padicTwoUnitMod8_intCast_of_odd [Fact (Nat.Prime 2)] {k : ℤ}
    (hk : ¬((2 : ℤ) ∣ k)) :
    padicTwoUnitMod8 (fieldSquareClassOf (k : ℚ_[2]) (by
      intro h0; exact hk (by rw [Int.cast_eq_zero.mp h0]; exact dvd_zero _))) =
      (k : ZMod 8) := by
  have hkne : (k : ℚ_[2]) ≠ 0 := by
    intro h0; exact hk (by rw [Int.cast_eq_zero.mp h0]; exact dvd_zero _)
  have hnorm1 : ‖(k : ℤ_[2])‖ = 1 := by
    by_contra hne1
    have hlt : ‖(k : ℤ_[2])‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one _) hne1
    rw [PadicInt.norm_intCast_lt_one_iff] at hlt
    exact hk hlt
  have hunit : (padicUnit (k : ℚ_[2]) hkne : ℤ_[2]) = (k : ℤ_[2]) := by
    simpa using padicUnit_of_norm_eq_one hnorm1
  rw [padicTwoUnitMod8_of, hunit, map_intCast]

theorem padicTwoUnitMod4_intCast_of_odd [Fact (Nat.Prime 2)] {k : ℤ}
    (hk : ¬((2 : ℤ) ∣ k)) :
    padicTwoUnitMod4 (fieldSquareClassOf (k : ℚ_[2]) (by
      intro h0; exact hk (by rw [Int.cast_eq_zero.mp h0]; exact dvd_zero _))) =
      (k : ZMod 4) := by
  unfold padicTwoUnitMod4
  rw [padicTwoUnitMod8_intCast_of_odd hk, map_intCast]

theorem padicTwoUnitMod8_is_odd [Fact (Nat.Prime 2)] (c : FieldSquareClass ℚ_[2]) :
    ZMod.cast (padicTwoUnitMod8 c) ≠ (0 : ZMod 2) := by
  refine QuotientGroup.induction_on c fun u ↦ ?_
  have hne : (u : ℚ_[2]) ≠ 0 := Units.ne_zero u
  have hc : (QuotientGroup.mk u : FieldSquareClass ℚ_[2]) = fieldSquareClassOf (u : ℚ_[2]) hne := by
    unfold fieldSquareClassOf; congr 1; exact Units.ext rfl
  rw [hc, padicTwoUnitMod8_of]
  let z : ℤ_[2] := (padicUnit (u : ℚ_[2]) hne : ℤ_[2])
  have hz_mod2 : PadicInt.toZMod z ≠ 0 := padicInt_toZMod_padicUnit_ne_zero hne
  have hcast := PadicInt.cast_toZModPow 1 3 (by norm_num) z
  intro h0
  apply hz_mod2
  have hmem : z ∈ RingHom.ker (PadicInt.toZModPow 1) := by
    rw [RingHom.mem_ker, ← hcast]; exact h0
  rw [PadicInt.ker_toZModPow 1, pow_one, ← PadicInt.maximalIdeal_eq_span_p,
    ← PadicInt.ker_toZMod, RingHom.mem_ker] at hmem
  exact hmem

/-- Mod-`4` `2`-adic ultrametric perturbation: adding a term of `2`-adic valuation `≥ a.valuation + 2`
preserves `padicTwoUnitMod4`. -/
theorem padicTwoUnitMod4_add_of_add_two_le [Fact (Nat.Prime 2)] {a b : ℚ_[2]}
    (ha : a ≠ 0) (hb : b = 0 ∨ a.valuation + 2 ≤ b.valuation) :
    padicTwoUnitMod4 (fieldSquareClassOf (a + b) (padic_add_ne_zero_of_valuation_lt ha
      (hb.imp id (fun h ↦ by omega)))) =
      padicTwoUnitMod4 (fieldSquareClassOf a ha) := by
  have hb_lt : b = 0 ∨ a.valuation < b.valuation := hb.imp id (fun h ↦ by omega)
  have hne := padic_add_ne_zero_of_valuation_lt ha hb_lt
  have hle_ratio : ‖b * a⁻¹‖ ≤ ((2 : ℕ) : ℝ) ^ (-2 : ℤ) := by
    rcases hb with rfl | hle
    · rw [zero_mul, norm_zero]; norm_num
    · by_cases hb0 : b = 0
      · rw [hb0, zero_mul, norm_zero]; norm_num
      · rw [norm_mul, norm_inv, Padic.norm_eq_zpow_neg_valuation hb0,
          Padic.norm_eq_zpow_neg_valuation ha, ← zpow_neg, neg_neg, ← zpow_add₀ (by norm_num)]
        exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hle1 : ‖b * a⁻¹‖ ≤ 1 := hle_ratio.trans (by norm_num)
  let d : ℤ_[2] := ⟨b * a⁻¹, hle1⟩
  have hd_le : ‖d‖ ≤ ((2 : ℕ) : ℝ) ^ (-2 : ℤ) := hle_ratio
  have hd_mem : d ∈ Ideal.span {((2 : ℕ) : ℤ_[2]) ^ 2} :=
    (PadicInt.norm_le_pow_iff_mem_span_pow (p := 2) d 2).mp hd_le
  have hd_mod4 : PadicInt.toZModPow 2 d = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow 2]; exact hd_mem
  let w : ℤ_[2] := 1 + d
  have hw_mod4 : PadicInt.toZModPow 2 w = 1 := by
    dsimp [w]; rw [map_add, map_one, hd_mod4, add_zero]
  have hw_norm : ‖w‖ = 1 := by
    have hd_lt : ‖d‖ < 1 := hd_le.trans_lt (by norm_num)
    have hd_mod2 := (padicInt_norm_lt_one_iff_toZMod_eq_zero d).mp hd_lt
    by_contra hne1
    have hlt1 : ‖w‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one w) hne1
    have h0 := (padicInt_norm_lt_one_iff_toZMod_eq_zero w).mp hlt1
    dsimp [w] at h0
    rw [map_add, map_one, hd_mod2, add_zero] at h0
    exact one_ne_zero h0
  have hwQ : (w : ℚ_[2]) ≠ 0 := by
    intro h0; rw [PadicInt.norm_def, h0, norm_zero] at hw_norm; norm_num at hw_norm
  have hmul_eq : a + b = a * (w : ℚ_[2]) := by
    have : (w : ℚ_[2]) = 1 + b * a⁻¹ := rfl
    rw [this, mul_add, mul_one, mul_comm b a⁻¹, mul_inv_cancel_left₀ ha]
  have hcongr : fieldSquareClassOf (a + b) hne =
      fieldSquareClassOf (a * (w : ℚ_[2])) (mul_ne_zero ha hwQ) := by
    unfold fieldSquareClassOf; congr 1; apply Units.ext; exact hmul_eq
  have hw_unit : (padicUnit (w : ℚ_[2]) hwQ : ℤ_[2]) = w := padicUnit_of_norm_eq_one hw_norm
  have hw_mod4_cls : padicTwoUnitMod4 (fieldSquareClassOf (w : ℚ_[2]) hwQ) = 1 := by
    rw [padicTwoUnitMod4_eq_cast, padicTwoUnitMod8_of, hw_unit]
    have hcast := PadicInt.cast_toZModPow (p := 2) 2 3 (by norm_num) w
    change (ZMod.cast (PadicInt.toZModPow 3 w) : ZMod (2 ^ 2)) = 1
    rw [hcast, hw_mod4]
  rw [hcongr, fieldSquareClassOf_mul ha hwQ, padicTwoUnitMod4_mul, hw_mod4_cls, mul_one]

private theorem zmod8_no_val_one_solution (m8 w : ZMod 8)
    (hm8 : m8 = 5 ∨ m8 = 3) :
    (m8 + 2 * w) * (2 * m8 + w) * w ≠ 1 := by
  rcases hm8 with rfl | rfl <;> fin_cases w <;> decide

private theorem zmod4_cube_eq_one (a : ZMod 4) (ha : a * a * a = 1) : a = 1 :=
  (by decide : ∀ x : ZMod 4, x * x * x = 1 → x = 1) a ha

private theorem zmod4_sq_of_odd (a : ZMod 4) (ha : a = 1 ∨ a = 3) : a * a = 1 := by
  rcases ha with rfl | rfl <;> decide

private theorem zmod2_eq_one_of_ne_zero (a : ZMod 2) (ha : a ≠ 0) : a = 1 :=
  (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) a ha

private theorem zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := rfl

open scoped Classical in
/-- Unified necessity lemma at `ℚ_[2]` for any `m : ℤ` (`m ≠ 0`) with `(m : ZMod 8) ∈ {5, 3}`:
every `P ∈ E_{m, π/3}(ℚ_[2])` has even `2`-adic valuations on both Kummer components, and its
mod-`4` unit pair lies in `{(1, 1), ((m : ZMod 4), 1), (3, -(m : ZMod 4))}`. -/
private theorem pi3KummerHom_padic_two_necessity [Fact (Nat.Prime 2)] {m : ℤ}
    (hm : m ≠ 0) (hm8 : (m : ZMod 8) = 5 ∨ (m : ZMod 8) = 3)
    (P : (pi3CongruentCurve ℚ_[2] m).toAffine.Point) :
    let hm6 := six_mul_cast_ne_zero (K := ℚ_[2]) hm
    padicValParity (pi3KummerFirst hm6 P) = 1 ∧
    padicValParity (pi3KummerSecond P) = 1 ∧
    ((padicTwoUnitMod4 (pi3KummerFirst hm6 P) = 1 ∧ padicTwoUnitMod4 (pi3KummerSecond P) = 1) ∨
     (padicTwoUnitMod4 (pi3KummerFirst hm6 P) = (m : ZMod 4) ∧
      padicTwoUnitMod4 (pi3KummerSecond P) = 1) ∨
     (padicTwoUnitMod4 (pi3KummerFirst hm6 P) = 3 ∧
      padicTwoUnitMod4 (pi3KummerSecond P) = -(m : ZMod 4))) := by
  intro hm6
  classical
  have hm_odd : ¬((2 : ℤ) ∣ m) := by
    rintro ⟨k, rfl⟩
    have hcast : (((2 * k : ℤ) : ZMod 8)) = 2 * (k : ZMod 8) := by push_cast; rfl
    rcases hm8 with h5 | h3
    · rw [hcast] at h5
      revert h5; generalize (k : ZMod 8) = c; fin_cases c <;> decide
    · rw [hcast] at h3
      revert h3; generalize (k : ZMod 8) = c; fin_cases c <;> decide
  have hm4_cases : (m : ZMod 4) = 1 ∨ (m : ZMod 4) = 3 := by
    have hhom : (m : ZMod 4) = ZMod.castHom (by norm_num : 4 ∣ 8) (ZMod 4) (m : ZMod 8) := by
      rw [map_intCast]
    rw [hhom]
    rcases hm8 with h5 | h3
    · rw [h5]; left; rfl
    · rw [h3]; right; rfl
  have hnegm_odd : ¬((2 : ℤ) ∣ -m) := fun h ↦ hm_odd (dvd_neg.mp h)
  have h3_odd : ¬((2 : ℤ) ∣ 3) := by norm_num
  have h3m_odd : ¬((2 : ℤ) ∣ 3 * m) := fun h ↦
    (Int.Prime.dvd_mul' Nat.prime_two h).elim h3_odd hm_odd
  have hv_3 : padicValParity (p := 2)
      (fieldSquareClassOf (3 : ℚ_[2]) (three_ne_zero_of_six_mul_ne_zero hm6)) = 1 :=
    padicValParity_intCast_of_not_dvd (k := 3) h3_odd
  have hv_m : padicValParity (p := 2)
      (fieldSquareClassOf (m : ℚ_[2]) (cast_ne_zero_of_six_mul_ne_zero hm6)) = 1 :=
    padicValParity_intCast_of_not_dvd hm_odd
  have hv_negm : padicValParity (p := 2)
      (fieldSquareClassOf (-(m : ℚ_[2]))
        (neg_ne_zero.mpr (cast_ne_zero_of_six_mul_ne_zero hm6))) = 1 := by
    have hc : fieldSquareClassOf (-(m : ℚ_[2]))
        (neg_ne_zero.mpr (cast_ne_zero_of_six_mul_ne_zero hm6)) =
        fieldSquareClassOf ((-m : ℤ) : ℚ_[2])
          (Int.cast_ne_zero.mpr (neg_ne_zero.mpr hm)) := by
      unfold fieldSquareClassOf; congr 1
    rw [hc]; exact padicValParity_intCast_of_not_dvd hnegm_odd
  have hu4_3 : padicTwoUnitMod4
      (fieldSquareClassOf (3 : ℚ_[2]) (three_ne_zero_of_six_mul_ne_zero hm6)) = 3 := by
    simpa using padicTwoUnitMod4_intCast_of_odd (k := 3) h3_odd
  have hu4_m : padicTwoUnitMod4
      (fieldSquareClassOf (m : ℚ_[2]) (cast_ne_zero_of_six_mul_ne_zero hm6)) = (m : ZMod 4) :=
    padicTwoUnitMod4_intCast_of_odd hm_odd
  have hu4_negm : padicTwoUnitMod4
      (fieldSquareClassOf (-(m : ℚ_[2]))
        (neg_ne_zero.mpr (cast_ne_zero_of_six_mul_ne_zero hm6))) = -(m : ZMod 4) := by
    have hc : fieldSquareClassOf (-(m : ℚ_[2]))
        (neg_ne_zero.mpr (cast_ne_zero_of_six_mul_ne_zero hm6)) =
        fieldSquareClassOf ((-m : ℤ) : ℚ_[2])
          (Int.cast_ne_zero.mpr (neg_ne_zero.mpr hm)) := by
      unfold fieldSquareClassOf; congr 1
    rw [hc, padicTwoUnitMod4_intCast_of_odd hnegm_odd, Int.cast_neg]
  have h3m_pair_mem :
      ((3 : ZMod 4) * (m : ZMod 4) = 1 ∧ -(m : ZMod 4) = 1) ∨
      ((3 : ZMod 4) * (m : ZMod 4) = (m : ZMod 4) ∧ -(m : ZMod 4) = 1) ∨
      ((3 : ZMod 4) * (m : ZMod 4) = 3 ∧ -(m : ZMod 4) = -(m : ZMod 4)) := by
    rcases hm4_cases with h1 | h3
    · rw [h1]; right; right; exact ⟨rfl, rfl⟩
    · rw [h3]; left; exact ⟨rfl, rfl⟩
  rcases P with _ | ⟨x, y, hns⟩
  · refine ⟨map_one _, map_one _, Or.inl ?_⟩
    exact ⟨padicTwoUnitMod4_one, padicTwoUnitMod4_one⟩
  · have heq := (pi3CongruentCurve_nonsingular_iff hm6 x y).mp hns
    by_cases hx3 : x + 3 * (m : ℚ_[2]) = 0
    · have hy0 : y = 0 := by rw [hx3, mul_zero, zero_mul] at heq; exact sq_eq_zero_iff.mp heq
      have hx_eq : x = -3 * (m : ℚ_[2]) := by linear_combination hx3
      have hP : (Point.some x y hns : (pi3CongruentCurve ℚ_[2] m).toAffine.Point) =
          pi3NegThreeTorsion hm6 := by subst hx_eq; subst hy0; rfl
      rw [hP, pi3KummerFirst_negThreeTorsion, pi3KummerSecond_negThreeTorsion hm6, hu4_3, hu4_negm]
      exact ⟨hv_3, hv_negm, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
    · by_cases hx1 : x - (m : ℚ_[2]) = 0
      · have hy0 : y = 0 := by rw [hx1, mul_zero] at heq; exact sq_eq_zero_iff.mp heq
        have hx_eq : x = (m : ℚ_[2]) := sub_eq_zero.mp hx1
        have hP : (Point.some x y hns : (pi3CongruentCurve ℚ_[2] m).toAffine.Point) =
            pi3PosOneTorsion hm6 := by subst hx_eq; subst hy0; rfl
        rw [hP, pi3KummerFirst_posOneTorsion, pi3KummerSecond_posOneTorsion hm6,
          hu4_m, padicTwoUnitMod4_one, map_one]
        exact ⟨hv_m, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      · by_cases hx0 : x = 0
        · have hy0 : y = 0 := by rw [hx0, zero_mul, zero_mul] at heq; exact sq_eq_zero_iff.mp heq
          have hP : (Point.some x y hns : (pi3CongruentCurve ℚ_[2] m).toAffine.Point) =
              pi3OriginTorsion hm6 := by subst hx0; subst hy0; rfl
          rw [hP, pi3KummerFirst_originTorsion, pi3KummerSecond_originTorsion hm6,
            fieldSquareClassOf_mul (three_ne_zero_of_six_mul_ne_zero hm6)
              (cast_ne_zero_of_six_mul_ne_zero hm6),
            map_mul, hv_3, hv_m, mul_one, padicTwoUnitMod4_mul, hu4_3, hu4_m, hu4_negm]
          exact ⟨rfl, hv_negm, h3m_pair_mem⟩
        · rw [pi3KummerFirst_some_of_ne hm6 hns hx3, pi3KummerSecond_some_of_ne hns hx1]
          have hval_m : (m : ℚ_[2]).valuation = 0 := by
            rw [Padic.valuation_intCast, padicValInt.eq_zero_of_not_dvd hm_odd, Nat.cast_zero]
          have hval_negm : (-(m : ℚ_[2])).valuation = 0 := by
            have : -(m : ℚ_[2]) = ((-m : ℤ) : ℚ_[2]) := by simp
            rw [this, Padic.valuation_intCast, padicValInt.eq_zero_of_not_dvd hnegm_odd,
              Nat.cast_zero]
          have hval_3 : (3 : ℚ_[2]).valuation = 0 := by
            have : (3 : ℚ_[2]) = ((3 : ℤ) : ℚ_[2]) := by norm_num
            rw [this, Padic.valuation_intCast, padicValInt.eq_zero_of_not_dvd h3_odd, Nat.cast_zero]
          have hval_3m : (3 * (m : ℚ_[2])).valuation = 0 := by
            rw [Padic.valuation_mul (by norm_num) (Int.cast_ne_zero.mpr hm), hval_3, hval_m,
              add_zero]
          have hval_2 : (2 : ℚ_[2]).valuation = 1 := Padic.valuation_p (p := 2)
          have hval_4 : (4 : ℚ_[2]).valuation = 2 := by
            have : (4 : ℚ_[2]) = (2 : ℚ_[2]) ^ 2 := by norm_num
            rw [this, Padic.valuation_pow, hval_2]; norm_num
          have hval_4m : (4 * (m : ℚ_[2])).valuation = 2 := by
            rw [Padic.valuation_mul (by norm_num) (Int.cast_ne_zero.mpr hm), hval_4, hval_m,
              add_zero]
          have hy0 : y ≠ 0 := by
            intro hy; rw [hy, zero_pow (by norm_num)] at heq
            exact mul_ne_zero (mul_ne_zero hx0 hx3) hx1 heq.symm
          have hsum_val : (x.valuation + (x + 3 * (m : ℚ_[2])).valuation) +
              (x - (m : ℚ_[2])).valuation = 2 * y.valuation := by
            have hv_lhs : (y ^ 2).valuation = 2 * y.valuation := by
              rw [Padic.valuation_pow]; norm_num
            rw [heq, Padic.valuation_mul (mul_ne_zero hx0 hx3) hx1,
              Padic.valuation_mul hx0 hx3] at hv_lhs
            exact hv_lhs
          have hcub := pi3Cubic_fieldSquareClass_mul heq hx0 hx3 hx1
          have hcub4 : padicTwoUnitMod4 (fieldSquareClassOf x hx0) *
              padicTwoUnitMod4 (fieldSquareClassOf (x + 3 * (m : ℚ_[2])) hx3) *
              padicTwoUnitMod4 (fieldSquareClassOf (x - (m : ℚ_[2])) hx1) = 1 := by
            rw [← padicTwoUnitMod4_mul, ← padicTwoUnitMod4_mul, hcub, padicTwoUnitMod4_one]
          rcases lt_trichotomy x.valuation 0 with hlt | heq0 | hgt
          · -- Case 1: `x.valuation < 0` (`Even x.valuation`, `x.valuation ≤ -2`).
            have hvu : (x + 3 * (m : ℚ_[2])).valuation = x.valuation :=
              padic_valuation_add_eq_left_of_lt hx0 (Or.inr (by rw [hval_3m]; exact hlt))
            have hvv : (x - (m : ℚ_[2])).valuation = x.valuation := by
              have hv := padic_valuation_add_eq_left_of_lt hx0
                (b := -(m : ℚ_[2])) (Or.inr (by rw [hval_negm]; exact hlt))
              simpa [sub_eq_add_neg] using hv
            have hev : Even x.valuation := ⟨y.valuation - x.valuation, by omega⟩
            have hle_neg2 : x.valuation + 2 ≤ 0 := by
              rcases hev with ⟨k, hk⟩; omega
            have hu4 : padicTwoUnitMod4 (fieldSquareClassOf (x + 3 * (m : ℚ_[2])) hx3) =
                padicTwoUnitMod4 (fieldSquareClassOf x hx0) :=
              padicTwoUnitMod4_add_of_add_two_le hx0 (b := 3 * (m : ℚ_[2]))
                (Or.inr (by rw [hval_3m]; exact hle_neg2))
            have hv4 : padicTwoUnitMod4 (fieldSquareClassOf (x - (m : ℚ_[2])) hx1) =
                padicTwoUnitMod4 (fieldSquareClassOf x hx0) := by
              have hc := padicTwoUnitMod4_add_of_add_two_le hx0 (b := -(m : ℚ_[2]))
                (Or.inr (by rw [hval_negm]; exact hle_neg2))
              convert hc using 2
              unfold fieldSquareClassOf; congr 1; apply Units.ext; dsimp; ring
            rw [hu4, hv4] at hcub4
            have hx4_eq1 : padicTwoUnitMod4 (fieldSquareClassOf x hx0) = 1 :=
              zmod4_cube_eq_one _ hcub4
            rw [padicValParity_of, padicValParity_of, hvu, hvv,
              (int_cast_zmod2_eq_zero_iff_even _).mpr hev, hu4, hv4, hx4_eq1]
            exact ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
          · -- Case 2: `x.valuation = 0`.
            have hx_norm1 : ‖x‖ = 1 := by
              rw [Padic.norm_eq_zpow_neg_valuation hx0, heq0, neg_zero, zpow_zero]
            let x_int : ℤ_[2] := ⟨x, hx_norm1.le⟩
            have hx_int_norm1 : ‖x_int‖ = 1 := hx_norm1
            have hx_mod2 : PadicInt.toZMod x_int = 1 := by
              have hne0 : PadicInt.toZMod x_int ≠ 0 := by
                intro h0
                have hlt := (padicInt_norm_lt_one_iff_toZMod_eq_zero x_int).mpr h0
                linarith
              exact zmod2_eq_one_of_ne_zero _ hne0
            have hm_mod2 : PadicInt.toZMod (m : ℤ_[2]) = 1 := by
              rw [map_intCast]
              have hne0 : (m : ZMod 2) ≠ 0 := fun h0 ↦
                hm_odd ((ZMod.intCast_zmod_eq_zero_iff_dvd m 2).mp h0)
              exact zmod2_eq_one_of_ne_zero _ hne0
            -- Show `(x - m).valuation ≥ 1` since `x_int - m ≡ 1 - 1 = 0 (mod 2)`.
            have hv_ge1 : 1 ≤ (x - (m : ℚ_[2])).valuation := by
              have hsub_lt : ‖x_int - (m : ℤ_[2])‖ < 1 := by
                rw [padicInt_norm_lt_one_iff_toZMod_eq_zero, map_sub, hx_mod2, hm_mod2, sub_self]
              have hQ_lt : ‖x - (m : ℚ_[2])‖ < 1 := by
                have : ((x_int - (m : ℤ_[2]) : ℤ_[2]) : ℚ_[2]) = x - (m : ℚ_[2]) := by
                  push_cast; rfl
                rw [← this]; exact hsub_lt
              rw [Padic.norm_eq_zpow_neg_valuation hx1] at hQ_lt
              have h0 : (1 : ℝ) = (2 : ℝ) ^ (0 : ℤ) := (zpow_zero _).symm
              rw [h0] at hQ_lt
              have hlt0 : -(x - (m : ℚ_[2])).valuation < 0 :=
                (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).lt_iff_lt.mp hQ_lt
              omega
            -- Rule out `(x - m).valuation = 1` via `zmod8_no_val_one_solution`.
            have hv_ne1 : (x - (m : ℚ_[2])).valuation ≠ 1 := by
              intro hv1
              let uv : ℤ_[2] := (padicUnit (x - (m : ℚ_[2])) hx1 : ℤ_[2])
              have huv_eq : x - (m : ℚ_[2]) = 2 * (uv : ℚ_[2]) := by
                have hspec := padicUnit_mul_zpow (p := 2) (x - (m : ℚ_[2])) hx1
                rw [hv1, zpow_one] at hspec
                rw [← hspec]; ring
              have hx_eq_int : x_int = (m : ℤ_[2]) + 2 * uv := by
                apply Subtype.ext
                push_cast
                change x = (m : ℚ_[2]) + 2 * (uv : ℚ_[2])
                linear_combination huv_eq
              let uu : ℤ_[2] := 2 * (m : ℤ_[2]) + uv
              have huu_mod2 : PadicInt.toZMod uu ≠ 0 := by
                dsimp [uu]
                rw [map_add, map_mul, map_ofNat, show (2 : ZMod 2) = 0 from rfl,
                  zero_mul, zero_add]
                exact padicInt_toZMod_padicUnit_ne_zero hx1
              have huu_norm1 : ‖uu‖ = 1 := by
                by_contra hne1
                have hlt := lt_of_le_of_ne (PadicInt.norm_le_one uu) hne1
                exact huu_mod2 ((padicInt_norm_lt_one_iff_toZMod_eq_zero uu).mp hlt)
              have hu_eq : x + 3 * (m : ℚ_[2]) = 2 * (uu : ℚ_[2]) := by
                have : (uu : ℚ_[2]) = 2 * (m : ℚ_[2]) + (uv : ℚ_[2]) := by
                  dsimp [uu]; norm_cast
                rw [this]; linear_combination huv_eq
              have hu_val1 : (x + 3 * (m : ℚ_[2])).valuation = 1 := by
                have huuQ_ne : (uu : ℚ_[2]) ≠ 0 := by
                  intro h0; rw [PadicInt.norm_def, h0, norm_zero] at huu_norm1
                  norm_num at huu_norm1
                have hv_uu0 : (uu : ℚ_[2]).valuation = 0 := by
                  have hn : ‖(uu : ℚ_[2])‖ = 1 := huu_norm1
                  rw [Padic.norm_eq_zpow_neg_valuation huuQ_ne] at hn
                  have := (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective
                    (hn.trans (zpow_zero _).symm)
                  omega
                rw [hu_eq, Padic.valuation_mul (by norm_num) huuQ_ne, hval_2,
                  hv_uu0, add_zero]
              have hunit_x : (padicUnit x hx0 : ℤ_[2]) = x_int :=
                padicUnit_of_norm_eq_one hx_int_norm1
              have hunit_u : (padicUnit (x + 3 * (m : ℚ_[2])) hx3 : ℤ_[2]) = uu := by
                apply Subtype.ext
                rw [padicUnit_coe_eq, hu_val1, hu_eq, zpow_neg_one]
                have h2c : ((2 : ℕ) : ℚ_[2]) = 2 := by norm_num
                rw [h2c]
                have h20 : (2 : ℚ_[2]) ≠ 0 := by norm_num
                rw [mul_comm (2 : ℚ_[2]) (uu : ℚ_[2]), mul_assoc, mul_inv_cancel₀ h20, mul_one]
              have hcub8 : padicTwoUnitMod8 (fieldSquareClassOf x hx0) *
                  padicTwoUnitMod8 (fieldSquareClassOf (x + 3 * (m : ℚ_[2])) hx3) *
                  padicTwoUnitMod8 (fieldSquareClassOf (x - (m : ℚ_[2])) hx1) = 1 := by
                rw [← padicTwoUnitMod8_mul, ← padicTwoUnitMod8_mul, hcub, padicTwoUnitMod8_one]
              rw [padicTwoUnitMod8_of, padicTwoUnitMod8_of, padicTwoUnitMod8_of,
                hunit_x, hunit_u] at hcub8
              let w : ZMod 8 := (PadicInt.toZModPow 3 uv : ZMod 8)
              have hmod_x : (PadicInt.toZModPow 3 x_int : ZMod 8) = (m : ZMod 8) + 2 * w := by
                rw [hx_eq_int, map_add, map_mul, map_intCast, map_ofNat]
              have hmod_u : (PadicInt.toZModPow 3 uu : ZMod 8) = 2 * (m : ZMod 8) + w := by
                dsimp [uu]; rw [map_add, map_mul, map_ofNat, map_intCast]
              rw [hmod_x, hmod_u] at hcub8
              exact zmod8_no_val_one_solution (m : ZMod 8) w hm8 hcub8
            have hv_ge2 : 2 ≤ (x - (m : ℚ_[2])).valuation := by omega
            have hu_ge2 : 2 ≤ (x + 3 * (m : ℚ_[2])).valuation := by
              have heq_add : x + 3 * (m : ℚ_[2]) = (x - (m : ℚ_[2])) + 4 * (m : ℚ_[2]) := by ring
              have hne_add : (x - (m : ℚ_[2])) + 4 * (m : ℚ_[2]) ≠ 0 := by
                rw [← heq_add]; exact hx3
              have hle := Padic.le_valuation_add hne_add
              rw [← heq_add, hval_4m] at hle
              omega
            -- Notice `(x + 3 m) - (x - m) = 4 m` has valuation `2`, so they cannot both be `≥ 3`,
            -- and if `(x - m).valuation = 2` then `(x + 3 m) / 4` has `toZMod = 1 + 1 = 0`, so `≥ 3`.
            have hnot_both_eq2 : ¬((x - (m : ℚ_[2])).valuation = 2 ∧
                (x + 3 * (m : ℚ_[2])).valuation = 2) := by
              rintro ⟨hv2, hu2⟩
              let uv : ℤ_[2] := (padicUnit (x - (m : ℚ_[2])) hx1 : ℤ_[2])
              have huv_spec : x - (m : ℚ_[2]) = (uv : ℚ_[2]) * 4 := by
                have hs := padicUnit_mul_zpow (p := 2) (x - (m : ℚ_[2])) hx1
                rw [hv2] at hs
                convert hs.symm using 2; norm_num
              have huv_mod2 : PadicInt.toZMod uv = 1 :=
                zmod2_eq_one_of_ne_zero _ (padicInt_toZMod_padicUnit_ne_zero hx1)
              let s : ℤ_[2] := uv + (m : ℤ_[2])
              have hs_lt : ‖s‖ < 1 := by
                rw [padicInt_norm_lt_one_iff_toZMod_eq_zero]
                dsimp [s]; rw [map_add, huv_mod2, hm_mod2, zmod2_one_add_one]
              have hu_eq_4s : x + 3 * (m : ℚ_[2]) = 4 * (s : ℚ_[2]) := by
                have : (s : ℚ_[2]) = (uv : ℚ_[2]) + (m : ℚ_[2]) := rfl
                rw [this]; linear_combination huv_spec
              have hsQ_ne : (s : ℚ_[2]) ≠ 0 := by
                intro h0; rw [hu_eq_4s, h0, mul_zero] at hx3; exact hx3 rfl
              have hs_val_ge1 : 1 ≤ (s : ℚ_[2]).valuation := by
                have hQ_lt : ‖(s : ℚ_[2])‖ < 1 := hs_lt
                rw [Padic.norm_eq_zpow_neg_valuation hsQ_ne,
                  show (1 : ℝ) = (2 : ℝ) ^ (0 : ℤ) from (zpow_zero _).symm] at hQ_lt
                have := (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).lt_iff_lt.mp hQ_lt
                omega
              have : (x + 3 * (m : ℚ_[2])).valuation = 2 + (s : ℚ_[2]).valuation := by
                rw [hu_eq_4s, Padic.valuation_mul (by norm_num) hsQ_ne, hval_4]
              omega
            have hnot_both_ge3 : ¬(3 ≤ (x - (m : ℚ_[2])).valuation ∧
                3 ≤ (x + 3 * (m : ℚ_[2])).valuation) := by
              rintro ⟨hv3, hu3⟩
              have hdiff : 4 * (m : ℚ_[2]) = (x + 3 * (m : ℚ_[2])) + -(x - (m : ℚ_[2])) := by ring
              have hne_diff : (x + 3 * (m : ℚ_[2])) + -(x - (m : ℚ_[2])) ≠ 0 := by
                rw [← hdiff]; exact mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hm)
              have hval_neg_v : (-(x - (m : ℚ_[2]))).valuation = (x - (m : ℚ_[2])).valuation := by
                have : -(x - (m : ℚ_[2])) = (-1 : ℚ_[2]) * (x - (m : ℚ_[2])) := by ring
                have hv_neg1 : (-1 : ℚ_[2]).valuation = 0 := by
                  have : (-1 : ℚ_[2]) = ((-1 : ℤ) : ℚ_[2]) := by norm_num
                  rw [this, Padic.valuation_intCast, padicValInt.eq_zero_of_not_dvd (by norm_num),
                    Nat.cast_zero]
                rw [this, Padic.valuation_mul (by norm_num) hx1, hv_neg1, zero_add]
              have hle := Padic.le_valuation_add hne_diff
              rw [← hdiff, hval_4m, hval_neg_v] at hle
              omega
            rcases eq_or_lt_of_le hv_ge2 with hv_eq2 | hv_gt2
            · -- Subcase 2a: `(x - m).valuation = 2` and `3 ≤ (x + 3 m).valuation` (`≥ 4`, even).
              have hu_ge3 : 3 ≤ (x + 3 * (m : ℚ_[2])).valuation := by
                rcases eq_or_lt_of_le hu_ge2 with hu_eq2 | hu_gt2
                · exact (hnot_both_eq2 ⟨hv_eq2.symm, hu_eq2.symm⟩).elim
                · omega
              have hu_even : Even (x + 3 * (m : ℚ_[2])).valuation :=
                ⟨y.valuation - 1, by omega⟩
              have hv_even : Even (x - (m : ℚ_[2])).valuation := by
                rw [← hv_eq2]; exact ⟨1, rfl⟩
              have hu_ge4 : 4 ≤ (x + 3 * (m : ℚ_[2])).valuation := by
                rcases hu_even with ⟨k, hk⟩; omega
              have hne_neg3m : -(3 * (m : ℚ_[2])) ≠ 0 :=
                neg_ne_zero.mpr (mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hm))
              have hv_neg3m : (-(3 * (m : ℚ_[2]))).valuation = 0 := by
                have : -(3 * (m : ℚ_[2])) = ((-3 * m : ℤ) : ℚ_[2]) := by push_cast; ring
                rw [this, Padic.valuation_intCast, padicValInt.eq_zero_of_not_dvd (fun h ↦ h3m_odd (by
                  have : (3 * m : ℤ) = -(-3 * m) := by ring
                  rw [this]; exact dvd_neg.mpr h)), Nat.cast_zero]
              have hne_neg4m : -(4 * (m : ℚ_[2])) ≠ 0 :=
                neg_ne_zero.mpr (mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hm))
              have hv_neg4m : (-(4 * (m : ℚ_[2]))).valuation = 2 := by
                have : -(4 * (m : ℚ_[2])) = (4 : ℚ_[2]) * -(m : ℚ_[2]) := by ring
                rw [this, Padic.valuation_mul (by norm_num)
                  (neg_ne_zero.mpr (Int.cast_ne_zero.mpr hm)), hval_4, hval_negm, add_zero]
              have hx4 : padicTwoUnitMod4 (fieldSquareClassOf x hx0) =
                  3 * -(m : ZMod 4) := by
                have hc := padicTwoUnitMod4_add_of_add_two_le hne_neg3m
                  (b := x + 3 * (m : ℚ_[2])) (Or.inr (by rw [hv_neg3m]; omega))
                have h1 : padicTwoUnitMod4 (fieldSquareClassOf x hx0) =
                    padicTwoUnitMod4 (fieldSquareClassOf (-(3 * (m : ℚ_[2]))) hne_neg3m) := by
                  rw [← hc]; congr 1
                  unfold fieldSquareClassOf; congr 1; apply Units.ext; dsimp; ring
                have h2 : fieldSquareClassOf (-(3 * (m : ℚ_[2]))) hne_neg3m =
                    fieldSquareClassOf (3 : ℚ_[2]) (three_ne_zero_of_six_mul_ne_zero hm6) *
                      fieldSquareClassOf (-(m : ℚ_[2]))
                        (neg_ne_zero.mpr (cast_ne_zero_of_six_mul_ne_zero hm6)) := by
                  rw [← fieldSquareClassOf_mul]; unfold fieldSquareClassOf; congr 1
                  apply Units.ext; dsimp; ring
                rw [h1, h2, padicTwoUnitMod4_mul, hu4_3, hu4_negm]
              have hv4 : padicTwoUnitMod4 (fieldSquareClassOf (x - (m : ℚ_[2])) hx1) =
                  -(m : ZMod 4) := by
                have hc := padicTwoUnitMod4_add_of_add_two_le hne_neg4m
                  (b := x + 3 * (m : ℚ_[2])) (Or.inr (by rw [hv_neg4m]; omega))
                have h1 : padicTwoUnitMod4 (fieldSquareClassOf (x - (m : ℚ_[2])) hx1) =
                    padicTwoUnitMod4 (fieldSquareClassOf (-(4 * (m : ℚ_[2]))) hne_neg4m) := by
                  rw [← hc]; congr 1
                  unfold fieldSquareClassOf; congr 1; apply Units.ext; dsimp; ring
                have h2 : fieldSquareClassOf (-(4 * (m : ℚ_[2]))) hne_neg4m =
                    fieldSquareClassOf ((2 : ℚ_[2]) ^ 2 * -(m : ℚ_[2]))
                      (mul_ne_zero (by norm_num)
                        (neg_ne_zero.mpr (cast_ne_zero_of_six_mul_ne_zero hm6))) := by
                  unfold fieldSquareClassOf; congr 1; apply Units.ext; dsimp; ring
                rw [h1, h2, fieldSquareClassOf_mul (by norm_num)
                  (neg_ne_zero.mpr (cast_ne_zero_of_six_mul_ne_zero hm6)),
                  fieldSquareClassOf_sq (by norm_num), one_mul, hu4_negm]
              rw [hx4, hv4] at hcub4
              have hm_sq : (-(m : ZMod 4)) * (-(m : ZMod 4)) = 1 := by
                rw [neg_mul_neg]; exact zmod4_sq_of_odd _ hm4_cases
              have hu4 : padicTwoUnitMod4 (fieldSquareClassOf (x + 3 * (m : ℚ_[2])) hx3) = 3 := by
                have hsimp : 3 * -(m : ZMod 4) *
                    padicTwoUnitMod4 (fieldSquareClassOf (x + 3 * (m : ℚ_[2])) hx3) *
                    -(m : ZMod 4) =
                    3 * padicTwoUnitMod4 (fieldSquareClassOf (x + 3 * (m : ℚ_[2])) hx3) *
                    ((-(m : ZMod 4)) * (-(m : ZMod 4))) := by ring
                rw [hsimp, hm_sq, mul_one] at hcub4
                have h33 : (3 : ZMod 4) * 3 = 1 := rfl
                calc
                  padicTwoUnitMod4 (fieldSquareClassOf (x + 3 * (m : ℚ_[2])) hx3)
                    = (3 * 3) * padicTwoUnitMod4 (fieldSquareClassOf (x + 3 * (m : ℚ_[2])) hx3) :=
                      by rw [h33, one_mul]
                  _ = 3 * (3 * padicTwoUnitMod4 (fieldSquareClassOf (x + 3 * (m : ℚ_[2])) hx3)) :=
                      mul_assoc _ _ _
                  _ = 3 := by rw [hcub4, mul_one]
              rw [padicValParity_of, padicValParity_of,
                (int_cast_zmod2_eq_zero_iff_even _).mpr hu_even,
                (int_cast_zmod2_eq_zero_iff_even _).mpr hv_even, hu4, hv4]
              exact ⟨rfl, rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
            · -- Subcase 2b: `3 ≤ (x - m).valuation` (`≥ 4`, even) and `(x + 3 m).valuation = 2`.
              have hv_ge3 : 3 ≤ (x - (m : ℚ_[2])).valuation := by omega
              have hu_eq2 : (x + 3 * (m : ℚ_[2])).valuation = 2 := by
                by_contra hne2
                exact hnot_both_ge3 ⟨hv_ge3, by omega⟩
              have hv_even : Even (x - (m : ℚ_[2])).valuation :=
                ⟨y.valuation - 1, by omega⟩
              have hu_even : Even (x + 3 * (m : ℚ_[2])).valuation := by
                rw [hu_eq2]; exact ⟨1, rfl⟩
              have hv_ge4 : 4 ≤ (x - (m : ℚ_[2])).valuation := by
                rcases hv_even with ⟨k, hk⟩; omega
              have hnem := cast_ne_zero_of_six_mul_ne_zero hm6
              have hne4m : 4 * (m : ℚ_[2]) ≠ 0 := mul_ne_zero (by norm_num) hnem
              have hx4 : padicTwoUnitMod4 (fieldSquareClassOf x hx0) = (m : ZMod 4) := by
                have hc := padicTwoUnitMod4_add_of_add_two_le hnem
                  (b := x - (m : ℚ_[2])) (Or.inr (by rw [hval_m]; omega))
                rw [← hu4_m, ← hc]; congr 1
                unfold fieldSquareClassOf; congr 1; apply Units.ext; dsimp; ring
              have hu4 : padicTwoUnitMod4 (fieldSquareClassOf (x + 3 * (m : ℚ_[2])) hx3) =
                  (m : ZMod 4) := by
                have hc := padicTwoUnitMod4_add_of_add_two_le hne4m
                  (b := x - (m : ℚ_[2])) (Or.inr (by rw [hval_4m]; omega))
                have h1 : padicTwoUnitMod4 (fieldSquareClassOf (x + 3 * (m : ℚ_[2])) hx3) =
                    padicTwoUnitMod4 (fieldSquareClassOf (4 * (m : ℚ_[2])) hne4m) := by
                  rw [← hc]; congr 1
                  unfold fieldSquareClassOf; congr 1; apply Units.ext; dsimp; ring
                have h2 : fieldSquareClassOf (4 * (m : ℚ_[2])) hne4m =
                    fieldSquareClassOf ((2 : ℚ_[2]) ^ 2 * (m : ℚ_[2]))
                      (mul_ne_zero (by norm_num) hnem) := by
                  unfold fieldSquareClassOf; congr 1
                rw [h1, h2, fieldSquareClassOf_mul (by norm_num) hnem,
                  fieldSquareClassOf_sq (by norm_num), one_mul, hu4_m]
              rw [hx4, hu4, zmod4_sq_of_odd _ hm4_cases, one_mul] at hcub4
              rw [padicValParity_of, padicValParity_of,
                (int_cast_zmod2_eq_zero_iff_even _).mpr hu_even,
                (int_cast_zmod2_eq_zero_iff_even _).mpr hv_even, hu4, hcub4]
              exact ⟨rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
          · -- Case 3: `x.valuation > 0` (`Even x.valuation`, `x.valuation ≥ 2`).
            have hne3m : 3 * (m : ℚ_[2]) ≠ 0 :=
              mul_ne_zero (by norm_num) (cast_ne_zero_of_six_mul_ne_zero hm6)
            have hnenegm : -(m : ℚ_[2]) ≠ 0 :=
              neg_ne_zero.mpr (cast_ne_zero_of_six_mul_ne_zero hm6)
            have hvu0 : (x + 3 * (m : ℚ_[2])).valuation = 0 := by
              have hv := padic_valuation_add_eq_left_of_lt (a := 3 * (m : ℚ_[2])) (b := x)
                hne3m (Or.inr (by rw [hval_3m]; exact hgt))
              rw [add_comm] at hv; exact hv.trans hval_3m
            have hvv0 : (x - (m : ℚ_[2])).valuation = 0 := by
              have hv := padic_valuation_add_eq_left_of_lt (a := -(m : ℚ_[2])) (b := x)
                hnenegm (Or.inr (by rw [hval_negm]; exact hgt))
              have h1 : -(m : ℚ_[2]) + x = x - (m : ℚ_[2]) := by ring
              rw [h1, hval_negm] at hv; exact hv
            have hx_even : Even x.valuation := ⟨y.valuation, by omega⟩
            have hx_ge2 : 2 ≤ x.valuation := by rcases hx_even with ⟨k, hk⟩; omega
            have hu4 : padicTwoUnitMod4 (fieldSquareClassOf (x + 3 * (m : ℚ_[2])) hx3) =
                3 * (m : ZMod 4) := by
              have hc := padicTwoUnitMod4_add_of_add_two_le hne3m (b := x)
                (Or.inr (by rw [hval_3m]; omega))
              have h1 : padicTwoUnitMod4 (fieldSquareClassOf (x + 3 * (m : ℚ_[2])) hx3) =
                  padicTwoUnitMod4 (fieldSquareClassOf (3 * (m : ℚ_[2])) hne3m) := by
                rw [← hc]; congr 1
                unfold fieldSquareClassOf; congr 1; apply Units.ext; dsimp; ring
              rw [h1, fieldSquareClassOf_mul (three_ne_zero_of_six_mul_ne_zero hm6)
                (cast_ne_zero_of_six_mul_ne_zero hm6), padicTwoUnitMod4_mul, hu4_3, hu4_m]
            have hv4 : padicTwoUnitMod4 (fieldSquareClassOf (x - (m : ℚ_[2])) hx1) =
                -(m : ZMod 4) := by
              have hc := padicTwoUnitMod4_add_of_add_two_le hnenegm (b := x)
                (Or.inr (by rw [hval_negm]; omega))
              rw [← hu4_negm, ← hc]; congr 1
              unfold fieldSquareClassOf; congr 1; apply Units.ext; dsimp; ring
            rw [padicValParity_of, padicValParity_of, hvu0, hvv0, Int.cast_zero, hu4, hv4]
            exact ⟨rfl, rfl, h3m_pair_mem⟩

private theorem zmod8_span_pos (w₁ w₂ : ZMod 8)
    (ho₁ : ZMod.cast w₁ ≠ (0 : ZMod 2)) (ho₂ : ZMod.cast w₂ ≠ (0 : ZMod 2))
    (h4 : (ZMod.cast w₁ : ZMod 4) = ZMod.cast w₂) :
    (w₁ = 1 ∧ w₂ = 1) ∨ (w₁ = 5 ∧ w₂ = 1) ∨ (w₁ = 5 ∧ w₂ = 5) ∨
    (w₁ = 5 * 5 ∧ w₂ = 1 * 5) ∨ (w₁ = 3 ∧ w₂ = 3) ∨ (w₁ = 3 * 5 ∧ w₂ = 3 * 1) ∨
    (w₁ = 3 * 5 ∧ w₂ = 3 * 5) ∨ (w₁ = 3 * 5 * 5 ∧ w₂ = 3 * 1 * 5) :=
  (by decide : ∀ a b : ZMod 8,
    (a = 1 ∨ a = 3 ∨ a = 5 ∨ a = 7) →
    (b = 1 ∨ b = 3 ∨ b = 5 ∨ b = 7) →
    ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4) a =
      ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4) b →
    (a = 1 ∧ b = 1) ∨ (a = 5 ∧ b = 1) ∨ (a = 5 ∧ b = 5) ∨
    (a = 5 * 5 ∧ b = 1 * 5) ∨ (a = 3 ∧ b = 3) ∨ (a = 3 * 5 ∧ b = 3 * 1) ∨
    (a = 3 * 5 ∧ b = 3 * 5) ∨ (a = 3 * 5 * 5 ∧ b = 3 * 1 * 5))
    w₁ w₂
    (by fin_cases w₁ <;> first | exact absurd rfl ho₁ | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl)))
    (by fin_cases w₂ <;> first | exact absurd rfl ho₂ | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl)))
    (by simpa [ZMod.castHom_apply] using h4)

private theorem zmod8_span_neg (w₁ w₂ : ZMod 8)
    (ho₁ : ZMod.cast w₁ ≠ (0 : ZMod 2)) (ho₂ : ZMod.cast w₂ ≠ (0 : ZMod 2))
    (h4 : (ZMod.cast w₂ : ZMod 4) = 1) :
    (w₁ = 1 ∧ w₂ = 1) ∨ (w₁ = 3 * 3 ∧ w₂ = 1 * 5) ∨ (w₁ = 5 ∧ w₂ = 5) ∨
    (w₁ = 3 * 3 * 5 ∧ w₂ = 1 * 5 * 5) ∨ (w₁ = 3 ∧ w₂ = 1) ∨ (w₁ = 3 ∧ w₂ = 5) ∨
    (w₁ = 3 * 5 ∧ w₂ = 1 * 5) ∨ (w₁ = 3 * 5 ∧ w₂ = 5 * 5) :=
  (by decide : ∀ a b : ZMod 8,
    (a = 1 ∨ a = 3 ∨ a = 5 ∨ a = 7) →
    (b = 1 ∨ b = 3 ∨ b = 5 ∨ b = 7) →
    ZMod.castHom (by decide : 4 ∣ 8) (ZMod 4) b = 1 →
    (a = 1 ∧ b = 1) ∨ (a = 3 * 3 ∧ b = 1 * 5) ∨ (a = 5 ∧ b = 5) ∨
    (a = 3 * 3 * 5 ∧ b = 1 * 5 * 5) ∨ (a = 3 ∧ b = 1) ∨ (a = 3 ∧ b = 5) ∨
    (a = 3 * 5 ∧ b = 1 * 5) ∨ (a = 3 * 5 ∧ b = 5 * 5))
    w₁ w₂
    (by fin_cases w₁ <;> first | exact absurd rfl ho₁ | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl)))
    (by fin_cases w₂ <;> first | exact absurd rfl ho₂ | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl)))
    (by simpa [ZMod.castHom_apply] using h4)

private theorem fieldSquareClassOf_div_four_eq [Fact (Nat.Prime 2)] {a : ℚ_[2]} (ha : a ≠ 0) :
    fieldSquareClassOf (a / 4) (div_ne_zero ha (by norm_num)) = fieldSquareClassOf a ha := by
  have hcongr : fieldSquareClassOf (a / 4) (div_ne_zero ha (by norm_num)) =
      fieldSquareClassOf (a * ((2 : ℚ_[2])⁻¹) ^ 2)
        (mul_ne_zero ha (pow_ne_zero 2 (inv_ne_zero (by norm_num)))) := by
    unfold fieldSquareClassOf; congr 1; apply Units.ext; dsimp; ring
  rw [hcongr, fieldSquareClassOf_mul ha (pow_ne_zero 2 (inv_ne_zero (by norm_num))),
    fieldSquareClassOf_sq (inv_ne_zero (by norm_num)), mul_one]

open scoped Classical in
/-- Helper constructing the generator `P_5 ∈ E_{m, π/3}(ℚ_[2])` with Kummer image `([5], [5])`
for `(m : ZMod 8) = 5` (at `x = 5 m / 4`) and `(m : ZMod 8) = 3` (at `x = 3 m / 4`). -/
private theorem exists_padic_two_five_five_point [Fact (Nat.Prime 2)] {m : ℤ}
    (hm : m ≠ 0) (hm8 : (m : ZMod 8) = 5 ∨ (m : ZMod 8) = 3) :
    ∃ P₅ : (pi3CongruentCurve ℚ_[2] m).toAffine.Point,
      pi3KummerHom (six_mul_cast_ne_zero (K := ℚ_[2]) hm) P₅ =
        Additive.ofMul
          (fieldSquareClassOf (5 : ℚ_[2]) (by norm_num),
           fieldSquareClassOf (5 : ℚ_[2]) (by norm_num)) := by
  classical
  have hm6 := six_mul_cast_ne_zero (K := ℚ_[2]) hm
  have h5_par : padicValParity (p := 2) (fieldSquareClassOf (5 : ℚ_[2]) (by norm_num)) = 1 := by
    simpa using padicValParity_intCast_of_not_dvd (p := 2) (k := 5) (by norm_num)
  have h5_mod8 : padicTwoUnitMod8 (fieldSquareClassOf (5 : ℚ_[2]) (by norm_num)) = 5 := by
    simpa using padicTwoUnitMod8_intCast_of_odd (k := 5) (by norm_num)
  rcases hm8 with hm5 | hm3
  · -- `(m : ZMod 8) = 5`: take `x = 5 m / 4`, `y = y₀ / 8` where `y₀² = 85 m³` in `ℤ_[2]`.
    let rhs : ℤ_[2] := 85 * (m : ℤ_[2]) ^ 3
    have hrhs_mod8 : (PadicInt.toZModPow 3 rhs : ZMod 8) = 1 := by
      dsimp [rhs]
      rw [map_mul, map_ofNat, map_pow, map_intCast, hm5]
      rfl
    have hrhs_norm1 : ‖rhs‖ = 1 := by
      by_contra hne1
      have hlt : ‖rhs‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one _) hne1
      have h0 := (padicInt_norm_lt_one_iff_toZMod_eq_zero rhs).mp hlt
      have hcast := PadicInt.cast_toZModPow (p := 2) 1 3 (by norm_num) rhs
      have h10 : (ZMod.cast (1 : ZMod 8) : ZMod (2 ^ 1)) = 0 := by
        rw [← hrhs_mod8, hcast]
        rw [← RingHom.mem_ker, PadicInt.ker_toZModPow 1, pow_one,
          ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker]
        exact h0
      exact one_ne_zero h10
    obtain ⟨y₀, hy₀⟩ := (exists_sq_eq_padicInt_two hrhs_norm1).mpr hrhs_mod8
    let x : ℚ_[2] := (5 * (m : ℚ_[2])) / 4
    let y : ℚ_[2] := (y₀ : ℚ_[2]) / 8
    have hy_sq : y ^ 2 = x * (x + 3 * (m : ℚ_[2])) * (x - (m : ℚ_[2])) := by
      have hy₀Q : (y₀ : ℚ_[2]) ^ 2 = 85 * (m : ℚ_[2]) ^ 3 := by
        have h1 : (y₀ : ℚ_[2]) ^ 2 = (rhs : ℚ_[2]) := by
          simpa only [PadicInt.coe_pow] using congrArg (fun t : ℤ_[2] ↦ (t : ℚ_[2])) hy₀
        rw [h1]; dsimp [rhs]; norm_cast
      dsimp [x, y]
      have h64 : ((y₀ : ℚ_[2]) / 8) ^ 2 = (y₀ : ℚ_[2]) ^ 2 / 64 := by ring
      rw [h64, hy₀Q]; ring
    have hns : (pi3CongruentCurve ℚ_[2] m).toAffine.Nonsingular x y :=
      (pi3CongruentCurve_nonsingular_iff hm6 x y).mpr hy_sq
    refine ⟨Point.some x y hns, ?_⟩
    have hu_eq : x + 3 * (m : ℚ_[2]) = ((17 * m : ℤ) : ℚ_[2]) / 4 := by
      dsimp [x]; push_cast; ring
    have hv_eq : x - (m : ℚ_[2]) = (m : ℚ_[2]) / 4 := by dsimp [x]; ring
    have h17m_ne : ((17 * m : ℤ) : ℚ_[2]) ≠ 0 :=
      Int.cast_ne_zero.mpr (mul_ne_zero (by norm_num) hm)
    have hm_ne : (m : ℚ_[2]) ≠ 0 := Int.cast_ne_zero.mpr hm
    have hu_ne : x + 3 * (m : ℚ_[2]) ≠ 0 := by rw [hu_eq]; exact div_ne_zero h17m_ne (by norm_num)
    have hv_ne : x - (m : ℚ_[2]) ≠ 0 := by rw [hv_eq]; exact div_ne_zero hm_ne (by norm_num)
    have hm_odd : ¬((2 : ℤ) ∣ m) := by
      rintro ⟨k, rfl⟩
      have : (2 * (k : ZMod 8)) = 5 := by simpa using hm5
      revert this; generalize (k : ZMod 8) = c; fin_cases c <;> decide
    have h17m_odd : ¬((2 : ℤ) ∣ 17 * m) := fun h ↦
      (Int.Prime.dvd_mul' Nat.prime_two h).elim (by norm_num) hm_odd
    apply Additive.toMul.injective
    ext
    · change pi3KummerFirst hm6 (Point.some x y hns) = fieldSquareClassOf (5 : ℚ_[2]) (by norm_num)
      rw [pi3KummerFirst_some_of_ne hm6 hns hu_ne]
      have hc : fieldSquareClassOf (x + 3 * (m : ℚ_[2])) hu_ne =
          fieldSquareClassOf (((17 * m : ℤ) : ℚ_[2]) / 4) (div_ne_zero h17m_ne (by norm_num)) := by
        unfold fieldSquareClassOf; congr 1; apply Units.ext; exact hu_eq
      rw [hc, fieldSquareClassOf_div_four_eq h17m_ne]
      apply fieldSquareClass_padic_two_ext
      · rw [padicValParity_intCast_of_not_dvd h17m_odd, h5_par]
      · rw [padicTwoUnitMod8_intCast_of_odd h17m_odd, h5_mod8, Int.cast_mul, hm5]; rfl
    · change pi3KummerSecond (Point.some x y hns) = fieldSquareClassOf (5 : ℚ_[2]) (by norm_num)
      rw [pi3KummerSecond_some_of_ne hns hv_ne]
      have hc : fieldSquareClassOf (x - (m : ℚ_[2])) hv_ne =
          fieldSquareClassOf ((m : ℚ_[2]) / 4) (div_ne_zero hm_ne (by norm_num)) := by
        unfold fieldSquareClassOf; congr 1; apply Units.ext; exact hv_eq
      rw [hc, fieldSquareClassOf_div_four_eq hm_ne]
      apply fieldSquareClass_padic_two_ext
      · rw [padicValParity_intCast_of_not_dvd hm_odd, h5_par]
      · rw [padicTwoUnitMod8_intCast_of_odd hm_odd, h5_mod8, hm5]
  · -- `(m : ZMod 8) = 3`: take `x = 3 m / 4`, `y = y₀ / 8` where `y₀² = -45 m³` in `ℤ_[2]`.
    let rhs : ℤ_[2] := -45 * (m : ℤ_[2]) ^ 3
    have hrhs_mod8 : (PadicInt.toZModPow 3 rhs : ZMod 8) = 1 := by
      dsimp [rhs]
      rw [map_mul, map_neg, map_ofNat, map_pow, map_intCast, hm3]
      rfl
    have hrhs_norm1 : ‖rhs‖ = 1 := by
      by_contra hne1
      have hlt : ‖rhs‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one _) hne1
      have h0 := (padicInt_norm_lt_one_iff_toZMod_eq_zero rhs).mp hlt
      have hcast := PadicInt.cast_toZModPow (p := 2) 1 3 (by norm_num) rhs
      have h10 : (ZMod.cast (1 : ZMod 8) : ZMod (2 ^ 1)) = 0 := by
        rw [← hrhs_mod8, hcast]
        rw [← RingHom.mem_ker, PadicInt.ker_toZModPow 1, pow_one,
          ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker]
        exact h0
      exact one_ne_zero h10
    obtain ⟨y₀, hy₀⟩ := (exists_sq_eq_padicInt_two hrhs_norm1).mpr hrhs_mod8
    let x : ℚ_[2] := (3 * (m : ℚ_[2])) / 4
    let y : ℚ_[2] := (y₀ : ℚ_[2]) / 8
    have hy_sq : y ^ 2 = x * (x + 3 * (m : ℚ_[2])) * (x - (m : ℚ_[2])) := by
      have hy₀Q : (y₀ : ℚ_[2]) ^ 2 = -45 * (m : ℚ_[2]) ^ 3 := by
        have h1 : (y₀ : ℚ_[2]) ^ 2 = (rhs : ℚ_[2]) := by
          simpa only [PadicInt.coe_pow] using congrArg (fun t : ℤ_[2] ↦ (t : ℚ_[2])) hy₀
        rw [h1]; dsimp [rhs]; norm_cast
      dsimp [x, y]
      have h64 : ((y₀ : ℚ_[2]) / 8) ^ 2 = (y₀ : ℚ_[2]) ^ 2 / 64 := by ring
      rw [h64, hy₀Q]; ring
    have hns : (pi3CongruentCurve ℚ_[2] m).toAffine.Nonsingular x y :=
      (pi3CongruentCurve_nonsingular_iff hm6 x y).mpr hy_sq
    refine ⟨Point.some x y hns, ?_⟩
    have hu_eq : x + 3 * (m : ℚ_[2]) = ((15 * m : ℤ) : ℚ_[2]) / 4 := by
      dsimp [x]; push_cast; ring
    have hv_eq : x - (m : ℚ_[2]) = ((-m : ℤ) : ℚ_[2]) / 4 := by dsimp [x]; push_cast; ring
    have h15m_ne : ((15 * m : ℤ) : ℚ_[2]) ≠ 0 :=
      Int.cast_ne_zero.mpr (mul_ne_zero (by norm_num) hm)
    have hnegm_ne : ((-m : ℤ) : ℚ_[2]) ≠ 0 := Int.cast_ne_zero.mpr (neg_ne_zero.mpr hm)
    have hu_ne : x + 3 * (m : ℚ_[2]) ≠ 0 := by rw [hu_eq]; exact div_ne_zero h15m_ne (by norm_num)
    have hv_ne : x - (m : ℚ_[2]) ≠ 0 := by rw [hv_eq]; exact div_ne_zero hnegm_ne (by norm_num)
    have hm_odd : ¬((2 : ℤ) ∣ m) := by
      rintro ⟨k, rfl⟩
      have : (2 * (k : ZMod 8)) = 3 := by simpa using hm3
      revert this; generalize (k : ZMod 8) = c; fin_cases c <;> decide
    have h15m_odd : ¬((2 : ℤ) ∣ 15 * m) := fun h ↦
      (Int.Prime.dvd_mul' Nat.prime_two h).elim (by norm_num) hm_odd
    have hnegm_odd : ¬((2 : ℤ) ∣ -m) := fun h ↦ hm_odd (dvd_neg.mp h)
    apply Additive.toMul.injective
    ext
    · change pi3KummerFirst hm6 (Point.some x y hns) = fieldSquareClassOf (5 : ℚ_[2]) (by norm_num)
      rw [pi3KummerFirst_some_of_ne hm6 hns hu_ne]
      have hc : fieldSquareClassOf (x + 3 * (m : ℚ_[2])) hu_ne =
          fieldSquareClassOf (((15 * m : ℤ) : ℚ_[2]) / 4) (div_ne_zero h15m_ne (by norm_num)) := by
        unfold fieldSquareClassOf; congr 1; apply Units.ext; exact hu_eq
      rw [hc, fieldSquareClassOf_div_four_eq h15m_ne]
      apply fieldSquareClass_padic_two_ext
      · rw [padicValParity_intCast_of_not_dvd h15m_odd, h5_par]
      · rw [padicTwoUnitMod8_intCast_of_odd h15m_odd, h5_mod8, Int.cast_mul, hm3]; rfl
    · change pi3KummerSecond (Point.some x y hns) = fieldSquareClassOf (5 : ℚ_[2]) (by norm_num)
      rw [pi3KummerSecond_some_of_ne hns hv_ne]
      have hc : fieldSquareClassOf (x - (m : ℚ_[2])) hv_ne =
          fieldSquareClassOf (((-m : ℤ) : ℚ_[2]) / 4) (div_ne_zero hnegm_ne (by norm_num)) := by
        unfold fieldSquareClassOf; congr 1; apply Units.ext; exact hv_eq
      rw [hc, fieldSquareClassOf_div_four_eq hnegm_ne]
      apply fieldSquareClass_padic_two_ext
      · rw [padicValParity_intCast_of_not_dvd hnegm_odd, h5_par]
      · rw [padicTwoUnitMod8_intCast_of_odd hnegm_odd, h5_mod8, Int.cast_neg, hm3]; rfl

open scoped Classical in
/-- **`ℚ_[2]` Local Kummer Image for `m ≡ 5 (mod 8)` (`E_{n, π/3}` with `n ≡ 5 (mod 8)`)**:
`c ∈ im(δ_{ℚ_[2], m})` iff both components have even `2`-adic valuation and equal mod-`4` units. -/
theorem mem_range_pi3KummerHom_padic_two_pos [Fact (Nat.Prime 2)] {m : ℤ}
    (hm : m ≠ 0) (hm8 : (m : ZMod 8) = 5)
    (c : Additive (FieldSquareClass ℚ_[2] × FieldSquareClass ℚ_[2])) :
    c ∈ (pi3KummerHom (six_mul_cast_ne_zero (K := ℚ_[2]) hm)).range ↔
      padicValParity (Additive.toMul c).1 = 1 ∧
      padicValParity (Additive.toMul c).2 = 1 ∧
      padicTwoUnitMod4 (Additive.toMul c).1 = padicTwoUnitMod4 (Additive.toMul c).2 := by
  classical
  have hm6 := six_mul_cast_ne_zero (K := ℚ_[2]) hm
  have hm4 : (m : ZMod 4) = 1 := by
    have : (m : ZMod 4) = ZMod.castHom (by norm_num : 4 ∣ 8) (ZMod 4) (m : ZMod 8) := by
      rw [map_intCast]
    rw [this, hm8]; rfl
  constructor
  · rintro ⟨P, rfl⟩
    rw [pi3KummerHom_fst, pi3KummerHom_snd]
    obtain ⟨hv1, hv2, hcases⟩ := pi3KummerHom_padic_two_necessity hm (Or.inl hm8) P
    refine ⟨hv1, hv2, ?_⟩
    rcases hcases with h11 | hm1 | h3m
    · rw [h11.1, h11.2]
    · rw [hm1.1, hm1.2, hm4]
    · rw [h3m.1, h3m.2, hm4]; rfl
  · rintro ⟨hv1, hv2, hmod4⟩
    obtain ⟨P₅, hP₅⟩ := exists_padic_two_five_five_point hm (Or.inl hm8)
    let P₁ := pi3PosOneTorsion hm6
    let P₂ := pi3NegThreeTorsion hm6
    have hm_odd : ¬((2 : ℤ) ∣ m) := by
      rintro ⟨k, rfl⟩
      have : (2 * (k : ZMod 8)) = 5 := by simpa using hm8
      revert this; generalize (k : ZMod 8) = d; fin_cases d <;> decide
    have hnegm_odd : ¬((2 : ℤ) ∣ -m) := fun h ↦ hm_odd (dvd_neg.mp h)
    -- Helper proving `pi3KummerHom hm6 Q = c` once valuations and mod-8 invariants match!
    have hmatch : ∀ Q : (pi3CongruentCurve ℚ_[2] m).toAffine.Point,
        padicTwoUnitMod8 (pi3KummerFirst hm6 Q) = padicTwoUnitMod8 (Additive.toMul c).1 →
        padicTwoUnitMod8 (pi3KummerSecond Q) = padicTwoUnitMod8 (Additive.toMul c).2 →
        pi3KummerHom hm6 Q = c := by
      intro Q hq1 hq2
      obtain ⟨hqv1, hqv2, -⟩ := pi3KummerHom_padic_two_necessity hm (Or.inl hm8) Q
      apply Additive.toMul.injective
      ext
      · rw [pi3KummerHom_fst]
        exact fieldSquareClass_padic_two_ext (hqv1.trans hv1.symm) hq1
      · rw [pi3KummerHom_snd]
        exact fieldSquareClass_padic_two_ext (hqv2.trans hv2.symm) hq2
    have h1_u : padicTwoUnitMod8 (pi3KummerFirst hm6 P₁) = 5 := by
      dsimp [P₁]; rw [pi3KummerFirst_posOneTorsion, padicTwoUnitMod8_intCast_of_odd hm_odd, hm8]
    have h1_v : padicTwoUnitMod8 (pi3KummerSecond P₁) = 1 := by
      dsimp [P₁]; rw [pi3KummerSecond_posOneTorsion hm6, padicTwoUnitMod8_one]
    have h2_u : padicTwoUnitMod8 (pi3KummerFirst hm6 P₂) = 3 := by
      dsimp [P₂]; rw [pi3KummerFirst_negThreeTorsion]
      simpa using padicTwoUnitMod8_intCast_of_odd (k := 3) (by norm_num)
    have h2_v : padicTwoUnitMod8 (pi3KummerSecond P₂) = 3 := by
      dsimp [P₂]; rw [pi3KummerSecond_negThreeTorsion hm6]
      have hc : fieldSquareClassOf (-(m : ℚ_[2]))
          (neg_ne_zero.mpr (cast_ne_zero_of_six_mul_ne_zero hm6)) =
          fieldSquareClassOf ((-m : ℤ) : ℚ_[2])
            (Int.cast_ne_zero.mpr (neg_ne_zero.mpr hm)) := by
        unfold fieldSquareClassOf; congr 1
      rw [hc, padicTwoUnitMod8_intCast_of_odd hnegm_odd, Int.cast_neg, hm8]; rfl
    have h5_u : padicTwoUnitMod8 (pi3KummerFirst hm6 P₅) = 5 := by
      have := congrArg (fun z ↦ (Additive.toMul z).1) hP₅
      dsimp at this; rw [this]
      simpa using padicTwoUnitMod8_intCast_of_odd (k := 5) (by norm_num)
    have h5_v : padicTwoUnitMod8 (pi3KummerSecond P₅) = 5 := by
      have := congrArg (fun z ↦ (Additive.toMul z).2) hP₅
      dsimp at this; rw [this]
      simpa using padicTwoUnitMod8_intCast_of_odd (k := 5) (by norm_num)
    have hcast4 : (ZMod.cast (padicTwoUnitMod8 (Additive.toMul c).1) : ZMod 4) =
        ZMod.cast (padicTwoUnitMod8 (Additive.toMul c).2) := by
      rwa [← padicTwoUnitMod4_eq_cast, ← padicTwoUnitMod4_eq_cast]
    rcases zmod8_span_pos _ _ (padicTwoUnitMod8_is_odd _) (padicTwoUnitMod8_is_odd _) hcast4 with
      h | h | h | h | h | h | h | h
    · exact ⟨0, hmatch 0 (by rw [pi3KummerFirst_zero, padicTwoUnitMod8_one, h.1])
        (by rw [pi3KummerSecond_zero, padicTwoUnitMod8_one, h.2])⟩
    · exact ⟨P₁, hmatch P₁ (by rw [h1_u, h.1]) (by rw [h1_v, h.2])⟩
    · exact ⟨P₅, hmatch P₅ (by rw [h5_u, h.1]) (by rw [h5_v, h.2])⟩
    · exact ⟨P₁ + P₅, hmatch (P₁ + P₅)
        (by rw [pi3KummerFirst_add hm6, padicTwoUnitMod8_mul, h1_u, h5_u, h.1])
        (by rw [pi3KummerSecond_add hm6, padicTwoUnitMod8_mul, h1_v, h5_v, h.2])⟩
    · exact ⟨P₂, hmatch P₂ (by rw [h2_u, h.1]) (by rw [h2_v, h.2])⟩
    · exact ⟨P₂ + P₁, hmatch (P₂ + P₁)
        (by rw [pi3KummerFirst_add hm6, padicTwoUnitMod8_mul, h2_u, h1_u, h.1])
        (by rw [pi3KummerSecond_add hm6, padicTwoUnitMod8_mul, h2_v, h1_v, h.2])⟩
    · exact ⟨P₂ + P₅, hmatch (P₂ + P₅)
        (by rw [pi3KummerFirst_add hm6, padicTwoUnitMod8_mul, h2_u, h5_u, h.1])
        (by rw [pi3KummerSecond_add hm6, padicTwoUnitMod8_mul, h2_v, h5_v, h.2])⟩
    · exact ⟨P₂ + P₁ + P₅, hmatch (P₂ + P₁ + P₅)
        (by rw [pi3KummerFirst_add hm6, pi3KummerFirst_add hm6, padicTwoUnitMod8_mul,
          padicTwoUnitMod8_mul, h2_u, h1_u, h5_u, h.1])
        (by rw [pi3KummerSecond_add hm6, pi3KummerSecond_add hm6, padicTwoUnitMod8_mul,
          padicTwoUnitMod8_mul, h2_v, h1_v, h5_v, h.2])⟩

open scoped Classical in
/-- **`ℚ_[2]` Local Kummer Image for `m ≡ 3 (mod 8)` (`E_{n, 2π/3}` with `n ≡ 5 (mod 8)`, `m = -n`)**:
`c ∈ im(δ_{ℚ_[2], m})` iff both components have even `2`-adic valuation and `c.2` has mod-`4`
unit `1`. -/
theorem mem_range_pi3KummerHom_padic_two_neg [Fact (Nat.Prime 2)] {m : ℤ}
    (hm : m ≠ 0) (hm8 : (m : ZMod 8) = 3)
    (c : Additive (FieldSquareClass ℚ_[2] × FieldSquareClass ℚ_[2])) :
    c ∈ (pi3KummerHom (six_mul_cast_ne_zero (K := ℚ_[2]) hm)).range ↔
      padicValParity (Additive.toMul c).1 = 1 ∧
      padicValParity (Additive.toMul c).2 = 1 ∧
      padicTwoUnitMod4 (Additive.toMul c).2 = 1 := by
  classical
  have hm6 := six_mul_cast_ne_zero (K := ℚ_[2]) hm
  have hm4 : (m : ZMod 4) = 3 := by
    have : (m : ZMod 4) = ZMod.castHom (by norm_num : 4 ∣ 8) (ZMod 4) (m : ZMod 8) := by
      rw [map_intCast]
    rw [this, hm8]; rfl
  constructor
  · rintro ⟨P, rfl⟩
    rw [pi3KummerHom_fst, pi3KummerHom_snd]
    obtain ⟨hv1, hv2, hcases⟩ := pi3KummerHom_padic_two_necessity hm (Or.inr hm8) P
    refine ⟨hv1, hv2, ?_⟩
    rcases hcases with h11 | hm1 | h3m
    · exact h11.2
    · exact hm1.2
    · rw [h3m.2, hm4]; rfl
  · rintro ⟨hv1, hv2, hmod4⟩
    obtain ⟨P₅, hP₅⟩ := exists_padic_two_five_five_point hm (Or.inr hm8)
    let P₁ := pi3PosOneTorsion hm6
    let P₂ := pi3NegThreeTorsion hm6
    have hm_odd : ¬((2 : ℤ) ∣ m) := by
      rintro ⟨k, rfl⟩
      have : (2 * (k : ZMod 8)) = 3 := by simpa using hm8
      revert this; generalize (k : ZMod 8) = d; fin_cases d <;> decide
    have hnegm_odd : ¬((2 : ℤ) ∣ -m) := fun h ↦ hm_odd (dvd_neg.mp h)
    have hmatch : ∀ Q : (pi3CongruentCurve ℚ_[2] m).toAffine.Point,
        padicTwoUnitMod8 (pi3KummerFirst hm6 Q) = padicTwoUnitMod8 (Additive.toMul c).1 →
        padicTwoUnitMod8 (pi3KummerSecond Q) = padicTwoUnitMod8 (Additive.toMul c).2 →
        pi3KummerHom hm6 Q = c := by
      intro Q hq1 hq2
      obtain ⟨hqv1, hqv2, -⟩ := pi3KummerHom_padic_two_necessity hm (Or.inr hm8) Q
      apply Additive.toMul.injective
      ext
      · rw [pi3KummerHom_fst]
        exact fieldSquareClass_padic_two_ext (hqv1.trans hv1.symm) hq1
      · rw [pi3KummerHom_snd]
        exact fieldSquareClass_padic_two_ext (hqv2.trans hv2.symm) hq2
    have h1_u : padicTwoUnitMod8 (pi3KummerFirst hm6 P₁) = 3 := by
      dsimp [P₁]; rw [pi3KummerFirst_posOneTorsion, padicTwoUnitMod8_intCast_of_odd hm_odd, hm8]
    have h1_v : padicTwoUnitMod8 (pi3KummerSecond P₁) = 1 := by
      dsimp [P₁]; rw [pi3KummerSecond_posOneTorsion hm6, padicTwoUnitMod8_one]
    have h2_u : padicTwoUnitMod8 (pi3KummerFirst hm6 P₂) = 3 := by
      dsimp [P₂]; rw [pi3KummerFirst_negThreeTorsion]
      simpa using padicTwoUnitMod8_intCast_of_odd (k := 3) (by norm_num)
    have h2_v : padicTwoUnitMod8 (pi3KummerSecond P₂) = 5 := by
      dsimp [P₂]; rw [pi3KummerSecond_negThreeTorsion hm6]
      have hc : fieldSquareClassOf (-(m : ℚ_[2]))
          (neg_ne_zero.mpr (cast_ne_zero_of_six_mul_ne_zero hm6)) =
          fieldSquareClassOf ((-m : ℤ) : ℚ_[2])
            (Int.cast_ne_zero.mpr (neg_ne_zero.mpr hm)) := by
        unfold fieldSquareClassOf; congr 1
      rw [hc, padicTwoUnitMod8_intCast_of_odd hnegm_odd, Int.cast_neg, hm8]; rfl
    have h5_u : padicTwoUnitMod8 (pi3KummerFirst hm6 P₅) = 5 := by
      have := congrArg (fun z ↦ (Additive.toMul z).1) hP₅
      dsimp at this; rw [this]
      simpa using padicTwoUnitMod8_intCast_of_odd (k := 5) (by norm_num)
    have h5_v : padicTwoUnitMod8 (pi3KummerSecond P₅) = 5 := by
      have := congrArg (fun z ↦ (Additive.toMul z).2) hP₅
      dsimp at this; rw [this]
      simpa using padicTwoUnitMod8_intCast_of_odd (k := 5) (by norm_num)
    have hcast4 : (ZMod.cast (padicTwoUnitMod8 (Additive.toMul c).2) : ZMod 4) = 1 := by
      rwa [← padicTwoUnitMod4_eq_cast]
    rcases zmod8_span_neg _ _ (padicTwoUnitMod8_is_odd _) (padicTwoUnitMod8_is_odd _) hcast4 with
      h | h | h | h | h | h | h | h
    · exact ⟨0, hmatch 0 (by rw [pi3KummerFirst_zero, padicTwoUnitMod8_one, h.1])
        (by rw [pi3KummerSecond_zero, padicTwoUnitMod8_one, h.2])⟩
    · exact ⟨P₁ + P₂, hmatch (P₁ + P₂)
        (by rw [pi3KummerFirst_add hm6, padicTwoUnitMod8_mul, h1_u, h2_u, h.1])
        (by rw [pi3KummerSecond_add hm6, padicTwoUnitMod8_mul, h1_v, h2_v, h.2])⟩
    · exact ⟨P₅, hmatch P₅ (by rw [h5_u, h.1]) (by rw [h5_v, h.2])⟩
    · exact ⟨P₁ + P₂ + P₅, hmatch (P₁ + P₂ + P₅)
        (by rw [pi3KummerFirst_add hm6, pi3KummerFirst_add hm6, padicTwoUnitMod8_mul,
          padicTwoUnitMod8_mul, h1_u, h2_u, h5_u, h.1])
        (by rw [pi3KummerSecond_add hm6, pi3KummerSecond_add hm6, padicTwoUnitMod8_mul,
          padicTwoUnitMod8_mul, h1_v, h2_v, h5_v, h.2])⟩
    · exact ⟨P₁, hmatch P₁ (by rw [h1_u, h.1]) (by rw [h1_v, h.2])⟩
    · exact ⟨P₂, hmatch P₂ (by rw [h2_u, h.1]) (by rw [h2_v, h.2])⟩
    · exact ⟨P₁ + P₅, hmatch (P₁ + P₅)
        (by rw [pi3KummerFirst_add hm6, padicTwoUnitMod8_mul, h1_u, h5_u, h.1])
        (by rw [pi3KummerSecond_add hm6, padicTwoUnitMod8_mul, h1_v, h5_v, h.2])⟩
    · exact ⟨P₂ + P₅, hmatch (P₂ + P₅)
        (by rw [pi3KummerFirst_add hm6, padicTwoUnitMod8_mul, h2_u, h5_u, h.1])
        (by rw [pi3KummerSecond_add hm6, padicTwoUnitMod8_mul, h2_v, h5_v, h.2])⟩

end TruthMines.Pi3CongruentSelmerAsymptotics
