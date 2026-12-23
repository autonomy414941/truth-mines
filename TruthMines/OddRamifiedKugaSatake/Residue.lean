module

public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
# The local obstruction at an odd prime inert in the RM field

At an inert odd prime the binary norm `x² - 2y²` has even valuation
whenever it is nonzero. If `u` has a simple pole then the parameter
`2(1+u)` has odd valuation, whereas the signed discriminant of the
six-dimensional form is locally a square.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

namespace Local

open Polynomial

variable {p : ℕ} [Fact p.Prime]

/-- A nonzero residue is a unit. -/
lemma norm_one_of_residue {x : ℤ_[p]} (h : PadicInt.toZMod x ≠ 0) :
    ‖(x : ℚ_[p])‖ = 1 := by
  rw [← PadicInt.norm_def, ← PadicInt.isUnit_iff]
  by_contra hu
  apply h
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod]
  exact hu

lemma coe_two (p : ℕ) [Fact p.Prime] : ((2 : ℤ_[p]) : ℚ_[p]) = 2 := by
  simpa only [Nat.cast_ofNat] using PadicInt.coe_natCast (p := p) 2

lemma norm_two (hp : ¬IsSquare (2 : ZMod p)) : ‖(2 : ℚ_[p])‖ = 1 := by
  have h : PadicInt.toZMod (2 : ℤ_[p]) ≠ 0 := by
    rw [map_ofNat]
    exact fun h₂ => hp ⟨0, by rw [zero_mul, h₂]⟩
  simpa only [PadicInt.coe_sub, PadicInt.coe_one, PadicInt.coe_mul, PadicInt.coe_pow,
    coe_two] using norm_one_of_residue h

private lemma norm_diff_one (hp : ¬IsSquare (2 : ZMod p)) (r : ℤ_[p]) :
    ‖(r : ℚ_[p]) ^ 2 - 2‖ = 1 := by
  have h : PadicInt.toZMod (r ^ 2 - 2) ≠ 0 := by
    rw [map_sub, map_pow, map_ofNat]
    intro h
    exact hp ⟨PadicInt.toZMod r, by rw [← sq]; exact (sub_eq_zero.mp h).symm⟩
  simpa only [PadicInt.coe_sub, PadicInt.coe_one, PadicInt.coe_mul, PadicInt.coe_pow,
    coe_two] using norm_one_of_residue h

private lemma norm_rev_one (hp : ¬IsSquare (2 : ZMod p)) (r : ℤ_[p]) :
    ‖1 - 2 * (r : ℚ_[p]) ^ 2‖ = 1 := by
  have h : PadicInt.toZMod (1 - 2 * r ^ 2) ≠ 0 := by
    rw [map_sub, map_mul, map_pow, map_ofNat, map_one]
    intro h
    exact hp ⟨2 * PadicInt.toZMod r, by linear_combination 2 * h⟩
  simpa only [PadicInt.coe_sub, PadicInt.coe_one, PadicInt.coe_mul, PadicInt.coe_pow,
    coe_two] using norm_one_of_residue h

lemma binary_norm (hp : ¬IsSquare (2 : ZMod p)) {x y : ℚ_[p]}
    (h : x ≠ 0 ∨ y ≠ 0) :
    ∃ z : ℚ_[p], z ≠ 0 ∧ ‖x ^ 2 - 2 * y ^ 2‖ = ‖z‖ ^ 2 := by
  rcases le_total ‖x‖ ‖y‖ with hxy | hxy
  · have hy : y ≠ 0 := by
      intro e
      have hx := h.resolve_right (not_not.mpr e)
      rw [e, norm_zero] at hxy
      exact (norm_pos_iff.mpr hx).not_ge hxy
    have hr : ‖x / y‖ ≤ 1 := by rw [norm_div]; exact div_le_one_of_le₀ hxy (norm_nonneg _)
    have he : x ^ 2 - 2 * y ^ 2 = ((x / y) ^ 2 - 2) * y ^ 2 := by field_simp
    refine ⟨y, hy, ?_⟩
    rw [he, norm_mul, norm_pow y, norm_diff_one hp ⟨x / y, hr⟩, one_mul]
  · have hx : x ≠ 0 := by
      intro e
      have hy := h.resolve_left (not_not.mpr e)
      rw [e, norm_zero] at hxy
      exact (norm_pos_iff.mpr hy).not_ge hxy
    have hr : ‖y / x‖ ≤ 1 := by rw [norm_div]; exact div_le_one_of_le₀ hxy (norm_nonneg _)
    have he : x ^ 2 - 2 * y ^ 2 = (1 - 2 * (y / x) ^ 2) * x ^ 2 := by field_simp
    refine ⟨x, hx, ?_⟩
    rw [he, norm_mul, norm_pow x, norm_rev_one hp ⟨y / x, hr⟩, one_mul]

lemma p_gt_one (p : ℕ) [Fact p.Prime] : (1 : ℝ) < p := by
  exact_mod_cast (Fact.out : p.Prime).one_lt

lemma norm_of_pole {u : ℚ_[p]} (hu : u.valuation = -1) : ‖u‖ = (p : ℝ) := by
  have h : u ≠ 0 := by
    intro h
    rw [h, Padic.valuation_zero] at hu
    omega
  rw [Padic.norm_eq_zpow_neg_valuation h, hu, neg_neg, zpow_one]

lemma norm_parameter (hp : ¬IsSquare (2 : ZMod p)) {u : ℚ_[p]}
    (hu : ‖u‖ = (p : ℝ)) : ‖2 * (1 + u)‖ = (p : ℝ) := by
  have h : ‖(1 : ℚ_[p])‖ < ‖u‖ := by rw [norm_one, hu]; exact p_gt_one _
  rw [norm_mul, norm_two hp, one_mul, Padic.add_eq_max_of_ne h.ne, max_eq_right h.le, hu]

private theorem opposite_parity {x y : ℚ_[p]} (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖x‖ ^ 2 ≠ (p : ℝ) * ‖y‖ ^ 2 := by
  intro h
  have h' : (p : ℝ) ^ (-(x ^ 2).valuation) = (p : ℝ) ^ (1 + -(y ^ 2).valuation) := by
    rw [zpow_add₀ (ne_of_gt (zero_lt_one.trans (p_gt_one p))), zpow_one,
      ← Padic.norm_eq_zpow_neg_valuation (pow_ne_zero _ hx),
      ← Padic.norm_eq_zpow_neg_valuation (pow_ne_zero _ hy), norm_pow, norm_pow]
    exact h
  have he := (zpow_right_strictMono₀ (p_gt_one p)).injective h'
  rw [Padic.valuation_pow, Padic.valuation_pow] at he
  omega

/-- Anisotropy of the norm of the quaternion (2,b) when b has a simple pole. -/
theorem anisotropic (hp : ¬IsSquare (2 : ZMod p)) {b : ℚ_[p]} (hb : ‖b‖ = (p : ℝ))
    (x y z w : ℚ_[p]) (h : x ^ 2 - 2 * y ^ 2 = b * (z ^ 2 - 2 * w ^ 2)) :
    x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0 := by
  have he := congrArg (fun r : ℚ_[p] => ‖r‖) h
  rw [norm_mul, hb] at he
  by_cases h₁ : x ≠ 0 ∨ y ≠ 0
  · obtain ⟨r, hr, er⟩ := binary_norm hp h₁
    rw [er] at he
    by_cases h₂ : z ≠ 0 ∨ w ≠ 0
    · obtain ⟨v, hv, ev⟩ := binary_norm hp h₂
      rw [ev] at he
      exact False.elim (opposite_parity hr hv he)
    · push Not at h₂
      simp [h₂.1, h₂.2, hr] at he
  · push Not at h₁
    obtain ⟨rfl, rfl⟩ := h₁
    by_cases h₂ : z ≠ 0 ∨ w ≠ 0
    · obtain ⟨v, hv, ev⟩ := binary_norm hp h₂
      rw [ev] at he
      have hp₀ : (p : ℝ) ≠ 0 := ne_of_gt (zero_lt_one.trans (p_gt_one p))
      simp [hp₀, hv] at he
    · push Not at h₂
      exact ⟨rfl, rfl, h₂⟩

/-- Every element sufficiently close to one has a square root. We use
Hensel's lemma at one, whose derivative is a unit. -/
theorem square_of_near_one (hp : ¬IsSquare (2 : ZMod p)) {a : ℚ_[p]}
    (ha : ‖1 - a‖ < 1) : ∃ y : ℚ_[p], y ^ 2 = a := by
  have ha' : ‖a‖ ≤ 1 := by
    calc
      ‖a‖ = ‖1 + -(1 - a)‖ := by ring_nf
      _ ≤ max ‖(1 : ℚ_[p])‖ ‖-(1 - a)‖ := Padic.nonarchimedean _ _
      _ ≤ 1 := max_le (by simp) (by rw [norm_neg]; exact ha.le)
  let u : ℤ_[p] := ⟨a, ha'⟩
  let F : Polynomial ℤ_[p] := X ^ 2 - C u
  have eval (z : ℤ_[p]) : aeval z F = z ^ 2 - u := by simp [F]
  have slope : aeval (1 : ℤ_[p]) (derivative F) = 2 := by
    simp [F, one_add_one_eq_two]
  have h : ‖aeval (1 : ℤ_[p]) F‖ < ‖aeval (1 : ℤ_[p]) (derivative F)‖ ^ 2 := by
    rw [eval, one_pow, slope, PadicInt.norm_def, PadicInt.norm_def]
    rw [PadicInt.coe_sub, PadicInt.coe_one, coe_two, norm_two hp, one_pow]
    exact ha
  obtain ⟨y, hy, _⟩ := hensels_lemma h
  rw [eval, sub_eq_zero] at hy
  exact ⟨y, by rw [← PadicInt.coe_pow, hy]⟩

theorem square_discriminant (hp : ¬IsSquare (2 : ZMod p)) {u : ℚ_[p]}
    (hu : 1 < ‖u‖) : ∃ y : ℚ_[p], y ^ 2 = -2 * (1 - 2 * u ^ 2) := by
  have h₀ : u ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hu)
  have h : ‖1 - (1 - (2 * u ^ 2)⁻¹)‖ < 1 := by
    rw [sub_sub_cancel, norm_inv, norm_mul, norm_two hp, one_mul, norm_pow]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hu (by decide))
  obtain ⟨y, hy⟩ := square_of_near_one hp h
  refine ⟨2 * u * y, ?_⟩
  rw [mul_pow, hy]
  field_simp
  ring

end Local

end TruthMines.OddRamifiedKugaSatake
