module

public import TruthMines.OddRamifiedKugaSatake.Trace

/-!
# Generic fibres of the two projections

A differential with nonzero value on the horizontal coordinate rules out
all vertical components and all double roots. For the pencil the
differential is the universal differential wedged with `dt`. Only the
two exceptional constants `4k = ±a²` and the line `a = 0` must be
excluded to study the plane equation.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

variable {B K M : Type*} [Field B] [Field K] [Algebra B K]
  [AddCommGroup M] [Module K M] [Module B M]

/-- The two-by-two minors of a pair of quadratics sharing a root satisfy
the resultant equation. -/
private theorem quad_resultant {a b c d e f x : K}
    (h : a * x ^ 2 + b * x + c = 0) (h' : d * x ^ 2 + e * x + f = 0) :
    (a * f - d * c) ^ 2 = (a * e - d * b) * (b * f - e * c) := by
  have h₁ : a * f - d * c = -(a * e - d * b) * x := by
    linear_combination a * h' - d * h
  have h₂ : b * f - e * c = (a * e - d * b) * x ^ 2 := by
    linear_combination b * h' - e * h
  rw [h₁, h₂]
  ring

private theorem leading_or_middle (s a k x : K) (hs : s ^ 2 = 2) (ha : a ≠ 0)
    (hm : a ^ 2 - 4 * k ≠ 0) (hp : a ^ 2 + 4 * k ≠ 0) (h₂ : (8 : K) ≠ 0)
    (hl : leading s a k x = 0) (hb : middle s a k x = 0) : False := by
  have h := quad_resultant (x := x) (a := 2) (b := -2 * (s - 1) * a)
    (c := -s * a ^ 2 + 2 * k) (d := -2 * (s - 1) * a) (e := 2 * a ^ 2)
    (f := 2 * (s + 1) * a * k) (by unfold leading at hl; linear_combination hl)
    (by unfold middle at hb; linear_combination hb)
  have h' : 8 * a ^ 2 * (a ^ 2 - 4 * k) * (a ^ 2 + 4 * k) = 0 := by
    grind only
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h₂ (pow_ne_zero _ ha)) hm) hp h'

variable (d : Derivation B K M)

@[simp] theorem deriv_two : d 2 = 0 := d.map_natCast 2

@[simp] theorem deriv_three : d 3 = 0 := d.map_natCast 3

@[simp] theorem deriv_four : d 4 = 0 := d.map_natCast 4

@[simp] theorem deriv_twelve : d 12 = 0 := d.map_natCast 12

variable [CharZero K]

/-- A variable whose derivative does not vanish satisfies no nontrivial
quadratic relation with coefficients killed by that derivation. -/
theorem quad_free {a b c x : K} (hx : d x ≠ 0) (ha : d a = 0)
    (hb : d b = 0) (hc : d c = 0) (h : a * x ^ 2 + b * x + c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have h₁ : 2 * a * x + b = 0 := by
    apply (smul_eq_zero.mp (show (2 * a * x + b) • d x = 0 from ?_)).resolve_right hx
    have hd : d (a * x ^ 2 + b * x + c) = 0 := by rw [h, map_zero]
    simp only [map_add, d.leibniz, d.leibniz_pow, ha, hb, hc, Nat.reduceSub, pow_one,
      smul_zero, add_zero, two_smul] at hd
    rw [add_smul, mul_smul, mul_smul, two_smul]
    simpa only [smul_add] using hd
  have h₂ : (2 * a) • d x = 0 := by
    have hd : d (2 * a * x + b) = 0 := by rw [h₁, map_zero]
    simpa only [d.leibniz, map_add, ha, hb, deriv_two, smul_zero, add_zero] using hd
  have h₃ := (mul_eq_zero.mp ((smul_eq_zero.mp h₂).resolve_right hx)).resolve_left two_ne_zero
  rw [h₃, mul_zero, zero_mul, zero_add] at h₁
  exact ⟨h₃, h₁, by simpa only [h₃, h₁, zero_mul, zero_add] using h⟩

/-- Exclusion of the possible singular vertical fibre by the explicit
discriminant factorization. -/
theorem slope_square (s a k x z : K) (hs : s ^ 2 = 2) (hp : roof s a k x z = 0) :
    slope s a k x z ^ 2 = 4 * (x ^ 2 - a * x + k) *
      ((3 * a ^ 2 + 4 * k) * x ^ 2 + (a ^ 3 + 12 * a * k) * x + 3 * a ^ 2 * k +
        4 * k ^ 2) := by
  unfold slope leading middle
  unfold roof at hp
  grind only

variable {s a k x z : K}

theorem variable_right (hx : d x ≠ 0) (hs : s ^ 2 = 2) (ha : a ≠ 0)
    (hm : a ^ 2 - 4 * k ≠ 0) (hp : a ^ 2 + 4 * k ≠ 0)
    (ds : d s = 0) (da : d a = 0) (dk : d k = 0)
    (h : roof s a k x z = 0) : d z ≠ 0 := by
  intro dz
  rw [← roof_swap, roof_expand] at h
  have hl := quad_free d hx (a := leading s a (-k) z) (b := middle s a (-k) z)
    (c := trailing s a (-k) z) (by simp [leading, d.leibniz, d.leibniz_pow, ds, da, dk, dz])
    (by simp [middle, d.leibniz, d.leibniz_pow, ds, da, dk, dz])
    (by simp [trailing, d.leibniz, d.leibniz_pow, ds, da, dk, dz]) h
  exact leading_or_middle s a (-k) z hs ha (by simpa using hp)
    (by simpa [sub_eq_add_neg] using hm) (by norm_num) hl.1 hl.2.1

theorem conic_ne (hx : d x ≠ 0) (da : d a = 0) (dk : d k = 0) :
    x ^ 2 - a * x + k ≠ 0 := by
  intro h
  have e := quad_free d hx (a := 1) (b := -a) (c := k) d.map_one_eq_zero
    (by rw [map_neg, da, neg_zero]) dk (by linear_combination h)
  exact one_ne_zero e.1

theorem slope_ne (hx : d x ≠ 0) (hs : s ^ 2 = 2) (ha : a ≠ 0)
    (da : d a = 0) (dk : d k = 0) (h : roof s a k x z = 0) : slope s a k x z ≠ 0 := by
  intro hz
  have e := slope_square _ _ _ _ _ hs h
  rw [hz, zero_pow (by decide : 2 ≠ 0)] at e
  have hq := (mul_eq_zero.mp e.symm).resolve_left
    (mul_ne_zero (by norm_num) (conic_ne d hx da dk))
  rw [add_assoc _ (3 * a ^ 2 * k)] at hq
  obtain ⟨h₁, h₂, _⟩ := quad_free d hx (a := 3 * a ^ 2 + 4 * k)
    (b := a ^ 3 + 12 * a * k) (c := 3 * a ^ 2 * k + 4 * k ^ 2)
    (by simp [d.leibniz, d.leibniz_pow, da, dk])
    (by simp [d.leibniz, d.leibniz_pow, da, dk])
    (by simp [d.leibniz, d.leibniz_pow, da, dk]) hq
  apply mul_ne_zero (by norm_num : (8 : K) ≠ 0) (pow_ne_zero 3 ha)
  linear_combination 3 * a * h₁ - h₂

theorem good_of_variable (hx : d x ≠ 0) (hs : s ^ 2 = 2) (ha : a ≠ 0)
    (hm : a ^ 2 - 4 * k ≠ 0) (hp : a ^ 2 + 4 * k ≠ 0)
    (ds : d s = 0) (da : d a = 0) (dk : d k = 0) : Good s a k x := by
  constructor
  · intro h
    have e := quad_free d hx (a := 2) (b := -2 * (s - 1) * a) (c := -s * a ^ 2 + 2 * k)
      (deriv_two d) (by simp [d.leibniz, ds, da])
      (by simp [d.leibniz, d.leibniz_pow, ds, da, dk])
      (by unfold leading at h; linear_combination h)
    exact two_ne_zero e.1
  · intro z h
    have hz := variable_right d hx hs ha hm hp ds da dk h
    exact ⟨h, slope_ne d hz hs ha da (by rw [map_neg, dk, neg_zero] : d (-k) = 0)
      ((roof_swap _ _ _ _ _).trans h), slope_ne d hx hs ha da dk h⟩

/-- The sextic never vanishes at the generic point of the base plane. -/
theorem sextic_ne {u : K} (hx : d x ≠ 0) (da : d a = 0) (du : d u = 0) (dk : d k = 0) :
    sextic a u k x ≠ 0 := by
  unfold sextic
  apply mul_ne_zero (conic_ne d hx da dk)
  have h₂ : 2 * x + a ≠ 0 := by
    intro h
    have e := quad_free d hx (a := 0) (b := 2) (c := a) (map_zero _) (deriv_two d) da
      (by simpa using h)
    exact two_ne_zero e.2.1
  let r := (x ^ 2 - k) / (2 * x + a)
  have he : r * (2 * x + a) = x ^ 2 - k := div_mul_cancel₀ _ h₂
  have dr : d r ≠ 0 := by
    intro h
    have e := quad_free d hx (a := 1) (b := -2 * r) (c := -k - a * r)
      d.map_one_eq_zero (by simp [d.leibniz, h]) (by simp [d.leibniz, dk, da, h])
      (by linear_combination -he)
    exact one_ne_zero e.1
  intro h
  have e := quad_free d dr (a := 4) (b := -2 * u) (c := 4 * k + a * u)
    (deriv_four d) (by simp [d.leibniz, du]) (by simp [d.leibniz, dk, da, du]) (by
      apply mul_right_cancel₀ (pow_ne_zero 2 h₂)
      rw [zero_mul]
      rw [← he] at h
      linear_combination h)
  exact (by norm_num : (4 : K) ≠ 0) e.1

/-- A horizontal generic point is preserved in both directions. -/
theorem variable_iff (hs : s ^ 2 = 2) (ha : a ≠ 0)
    (hm : a ^ 2 - 4 * k ≠ 0) (hp : a ^ 2 + 4 * k ≠ 0)
    (ds : d s = 0) (da : d a = 0) (dk : d k = 0)
    (h : roof s a k x z = 0) : d x ≠ 0 ↔ d z ≠ 0 := by
  refine ⟨fun dx => variable_right _ dx hs ha hm hp ds da dk h, fun dz => ?_⟩
  exact variable_right _ dz hs ha (k := -k) (by simpa using hp)
    (by simpa [sub_eq_add_neg] using hm) ds da (by simp [dk]) ((roof_swap _ _ _ _ _).trans h)

end TruthMines.OddRamifiedKugaSatake
