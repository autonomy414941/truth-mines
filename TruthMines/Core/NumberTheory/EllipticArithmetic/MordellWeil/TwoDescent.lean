module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The classical `x - e` two-descent map

For a Weierstrass curve `y² = (x - e₁)(x - e₂)(x - e₃)` with distinct roots
in a field `F`, the map sending an affine point `(x, y)` with `x ≠ e₁` to the
square class of `x - e₁`, the two-torsion point `(e₁, 0)` to the class of
`(e₁ - e₂)(e₁ - e₃)`, and the identity to `1`, is a group homomorphism into
`Fˣ / (Fˣ)²` (Silverman, *The Arithmetic of Elliptic Curves*, X.1.4).
The two maps attached to `e₁` and `e₂` have common kernel exactly `2 E(F)`
when `2 ≠ 0` in `F`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open WeierstrassCurve WeierstrassCurve.Affine

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

/-! ## Square classes -/

section SquareClass

variable (F : Type*) [Field F]

/-- The square-class group `Fˣ / (Fˣ)²`. -/
def SquareClass : Type _ := Fˣ ⧸ (powMonoidHom 2 : Fˣ →* Fˣ).range

instance : CommGroup (SquareClass F) := QuotientGroup.Quotient.commGroup _

variable {F}

/-- The quotient map `Fˣ → Fˣ / (Fˣ)²`. -/
def SquareClass.mk : Fˣ →* SquareClass F := QuotientGroup.mk' _

lemma SquareClass.mk_eq_one_iff (u : Fˣ) :
    SquareClass.mk u = 1 ↔ u ∈ (powMonoidHom 2 : Fˣ →* Fˣ).range :=
  QuotientGroup.eq_one_iff u

lemma SquareClass.mk_surjective : Function.Surjective (SquareClass.mk (F := F)) :=
  QuotientGroup.mk'_surjective _

lemma SquareClass.mk_sq (u : Fˣ) : SquareClass.mk (u ^ 2) = 1 :=
  (SquareClass.mk_eq_one_iff _).mpr ⟨u, rfl⟩

/-- The square class of a nonzero element of `F`. -/
def squareClass {a : F} (ha : a ≠ 0) : SquareClass F :=
  SquareClass.mk (Units.mk0 a ha)

lemma squareClass_mul {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    squareClass (mul_ne_zero ha hb) = squareClass ha * squareClass hb := by
  rw [squareClass, squareClass, squareClass, ← map_mul]
  congr 1
  ext
  simp

lemma squareClass_eq_one_iff {a : F} (ha : a ≠ 0) :
    squareClass ha = 1 ↔ IsSquare a := by
  rw [squareClass, SquareClass.mk_eq_one_iff, MonoidHom.mem_range]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u, ?_⟩
    have := congrArg Units.val hu
    simp only [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mk0] at this
    rw [← this, sq]
  · rintro ⟨r, rfl⟩
    have hr : r ≠ 0 := fun h => ha (by simp [h])
    refine ⟨Units.mk0 r hr, ?_⟩
    ext
    simp [sq]

lemma squareClass_mul_self (g : SquareClass F) : g * g = 1 := by
  obtain ⟨u, rfl⟩ := SquareClass.mk_surjective g
  rw [← map_mul, ← sq, SquareClass.mk_sq]

lemma squareClass_inv (g : SquareClass F) : g⁻¹ = g :=
  inv_eq_of_mul_eq_one_right (squareClass_mul_self g)

lemma squareClass_sq {a : F} (ha : a ≠ 0) : squareClass (pow_ne_zero 2 ha) = 1 :=
  (squareClass_eq_one_iff _).mpr ⟨a, sq a⟩

lemma squareClass_congr {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (h : a = b) :
    squareClass ha = squareClass hb := by
  subst h; rfl

/-- If `a * b = c * s²` with all factors nonzero then the classes satisfy `[a][b] = [c]`. -/
lemma squareClass_mul_eq_of_eq_mul_sq {a b c s : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hs : s ≠ 0) (h : a * b = c * s ^ 2) :
    squareClass ha * squareClass hb = squareClass hc := by
  calc squareClass ha * squareClass hb = squareClass (mul_ne_zero ha hb) :=
        (squareClass_mul ha hb).symm
    _ = squareClass (mul_ne_zero hc (pow_ne_zero 2 hs)) := squareClass_congr _ _ h
    _ = squareClass hc * squareClass (pow_ne_zero 2 hs) := squareClass_mul _ _
    _ = squareClass hc := by rw [squareClass_sq hs, mul_one]

end SquareClass

/-! ## Curves with all two-torsion rational -/

section SplitModel

variable {F : Type*} [Field F] [DecidableEq F]

/-- `W` is the curve `y² = (x - e₁)(x - e₂)(x - e₃)` with pairwise distinct roots. -/
structure IsSplitModel (W : WeierstrassCurve F) (e₁ e₂ e₃ : F) : Prop where
  a₁ : W.a₁ = 0
  a₃ : W.a₃ = 0
  a₂ : W.a₂ = -(e₁ + e₂ + e₃)
  a₄ : W.a₄ = e₁ * e₂ + e₁ * e₃ + e₂ * e₃
  a₆ : W.a₆ = -(e₁ * e₂ * e₃)
  ne₁₂ : e₁ ≠ e₂
  ne₁₃ : e₁ ≠ e₃
  ne₂₃ : e₂ ≠ e₃

variable {W : WeierstrassCurve F} {e₁ e₂ e₃ : F}

namespace IsSplitModel

lemma swap₁₂ (h : IsSplitModel W e₁ e₂ e₃) : IsSplitModel W e₂ e₁ e₃ where
  a₁ := h.a₁
  a₃ := h.a₃
  a₂ := by rw [h.a₂]; ring
  a₄ := by rw [h.a₄]; ring
  a₆ := by rw [h.a₆]; ring
  ne₁₂ := h.ne₁₂.symm
  ne₁₃ := h.ne₂₃
  ne₂₃ := h.ne₁₃

lemma swap₂₃ (h : IsSplitModel W e₁ e₂ e₃) : IsSplitModel W e₁ e₃ e₂ where
  a₁ := h.a₁
  a₃ := h.a₃
  a₂ := by rw [h.a₂]; ring
  a₄ := by rw [h.a₄]; ring
  a₆ := by rw [h.a₆]; ring
  ne₁₂ := h.ne₁₃
  ne₁₃ := h.ne₁₂
  ne₂₃ := h.ne₂₃.symm

lemma equation_iff (h : IsSplitModel W e₁ e₂ e₃) (x y : F) :
    W.toAffine.Equation x y ↔ y ^ 2 = (x - e₁) * (x - e₂) * (x - e₃) := by
  rw [Affine.equation_iff, h.a₁, h.a₂, h.a₃, h.a₄, h.a₆]
  constructor <;> intro hh <;> linear_combination hh

lemma negY_eq (h : IsSplitModel W e₁ e₂ e₃) (x y : F) : W.toAffine.negY x y = -y := by
  simp [Affine.negY, h.a₁, h.a₃]

lemma nonsingular_root (h : IsSplitModel W e₁ e₂ e₃) : W.toAffine.Nonsingular e₁ 0 := by
  rw [Affine.nonsingular_iff, h.equation_iff]
  refine ⟨by ring, Or.inl ?_⟩
  rw [h.a₁, h.a₂, h.a₄, zero_mul]
  intro h0
  have : (e₁ - e₂) * (e₁ - e₃) = 0 := by linear_combination -h0
  rcases mul_eq_zero.mp this with h' | h'
  · exact h.ne₁₂ (sub_eq_zero.mp h')
  · exact h.ne₁₃ (sub_eq_zero.mp h')

/-- The two-torsion point `(e₁, 0)`. -/
def torsionPoint (h : IsSplitModel W e₁ e₂ e₃) : W.toAffine.Point :=
  .some e₁ 0 h.nonsingular_root

lemma y_eq_zero_of_x_eq (h : IsSplitModel W e₁ e₂ e₃) {x y : F} (hxy : W.toAffine.Equation x y)
    (hx : x = e₁) : y = 0 := by
  rw [h.equation_iff, hx, sub_self, zero_mul, zero_mul] at hxy
  exact pow_eq_zero_iff (n := 2) two_ne_zero |>.mp hxy

lemma some_eq_torsionPoint (h : IsSplitModel W e₁ e₂ e₃) {x y : F}
    (hxy : W.toAffine.Nonsingular x y) (hx : x = e₁) :
    (Point.some x y hxy : W.toAffine.Point) = h.torsionPoint := by
  obtain rfl := h.y_eq_zero_of_x_eq hxy.1 hx
  subst hx
  rfl

lemma torsionPoint_add_self (h : IsSplitModel W e₁ e₂ e₃) :
    h.torsionPoint + h.torsionPoint = 0 :=
  Point.add_of_Y_eq rfl (by rw [h.negY_eq, neg_zero])

lemma neg_torsionPoint (h : IsSplitModel W e₁ e₂ e₃) : -h.torsionPoint = h.torsionPoint :=
  neg_eq_of_add_eq_zero_right h.torsionPoint_add_self

/-- The special value `(e₁ - e₂)(e₁ - e₃)` at the two-torsion point. -/
def special (_h : IsSplitModel W e₁ e₂ e₃) : F := (e₁ - e₂) * (e₁ - e₃)

lemma special_ne_zero (h : IsSplitModel W e₁ e₂ e₃) : h.special ≠ 0 :=
  mul_ne_zero (sub_ne_zero.mpr h.ne₁₂) (sub_ne_zero.mpr h.ne₁₃)

/-- The value of the `x - e₁` descent map. -/
def descentValue (h : IsSplitModel W e₁ e₂ e₃) : W.toAffine.Point → F
  | .zero => 1
  | .some x _ _ => if x = e₁ then h.special else x - e₁

lemma descentValue_ne_zero (h : IsSplitModel W e₁ e₂ e₃) (P : W.toAffine.Point) :
    h.descentValue P ≠ 0 := by
  cases P with
  | zero => exact one_ne_zero
  | some x y _ =>
    simp only [descentValue]
    split_ifs with hx
    · exact h.special_ne_zero
    · exact sub_ne_zero.mpr hx

/-- The `x - e₁` descent map to square classes, as a function. -/
def descentFun (h : IsSplitModel W e₁ e₂ e₃) (P : W.toAffine.Point) : SquareClass F :=
  squareClass (h.descentValue_ne_zero P)

lemma descentFun_zero (h : IsSplitModel W e₁ e₂ e₃) : h.descentFun 0 = 1 :=
  (squareClass_eq_one_iff _).mpr ⟨1, (mul_one 1).symm⟩

lemma descentFun_some_of_ne (h : IsSplitModel W e₁ e₂ e₃) {x y : F}
    (hxy : W.toAffine.Nonsingular x y) (hx : x ≠ e₁) :
    h.descentFun (.some x y hxy) = squareClass (sub_ne_zero.mpr hx) :=
  squareClass_congr _ _ (by simp [descentValue, hx])

lemma descentFun_torsionPoint (h : IsSplitModel W e₁ e₂ e₃) :
    h.descentFun h.torsionPoint = squareClass h.special_ne_zero :=
  squareClass_congr _ _ (by simp [descentValue, torsionPoint])

lemma descentFun_neg (h : IsSplitModel W e₁ e₂ e₃) (P : W.toAffine.Point) :
    h.descentFun (-P) = h.descentFun P := by
  cases P <;> rfl

lemma descentFun_add_torsionPoint (h : IsSplitModel W e₁ e₂ e₃) (P : W.toAffine.Point) :
    h.descentFun (P + h.torsionPoint) = h.descentFun P * h.descentFun h.torsionPoint := by
  rcases P with _ | ⟨x, y, hxy⟩
  · change h.descentFun (0 + h.torsionPoint) = h.descentFun 0 * _
    rw [zero_add, descentFun_zero, one_mul]
  by_cases hx : x = e₁
  · rw [h.some_eq_torsionPoint hxy hx, h.torsionPoint_add_self, descentFun_zero,
      squareClass_mul_self]
  have hx' : x - e₁ ≠ 0 := sub_ne_zero.mpr hx
  have heq := (h.equation_iff x y).mp hxy.1
  have hadd : (Point.some x y hxy : W.toAffine.Point) + h.torsionPoint =
      .some _ _ (Affine.nonsingular_add hxy h.nonsingular_root fun hh => hx hh.1) :=
    Point.add_of_X_ne hx
  rw [hadd]
  have hℓ : W.toAffine.slope x e₁ y 0 = y / (x - e₁) := by
    rw [Affine.slope_of_X_ne hx, sub_zero]
  have hx3 : (W.toAffine.addX x e₁ (W.toAffine.slope x e₁ y 0) - e₁) * (x - e₁) =
      h.special := by
    rw [Affine.addX, hℓ, h.a₁, h.a₂, special]
    field_simp
    linear_combination heq
  have hx3ne : W.toAffine.addX x e₁ (W.toAffine.slope x e₁ y 0) ≠ e₁ := by
    intro h3
    rw [h3, sub_self, zero_mul] at hx3
    exact h.special_ne_zero hx3.symm
  rw [h.descentFun_some_of_ne _ hx3ne, h.descentFun_some_of_ne _ hx, descentFun_torsionPoint]
  exact (squareClass_mul_eq_of_eq_mul_sq hx' h.special_ne_zero (sub_ne_zero.mpr hx3ne) hx'
    (by rw [← hx3]; ring)).symm

/-- The chord identity: if the line through two affine points meets the curve a third time,
the product of the three values `xᵢ - e₁` is a square. -/
lemma chord_product_eq_sq (h : IsSplitModel W e₁ e₂ e₃) {x₁ y₁ x₂ y₂ : F}
    (h₁ : W.toAffine.Equation x₁ y₁) (h₂ : W.toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂)) :
    (x₁ - e₁) * (x₂ - e₁) * (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂) - e₁) =
      (W.toAffine.slope x₁ x₂ y₁ y₂ * (e₁ - x₁) + y₁) ^ 2 := by
  have key := congrArg (Polynomial.eval e₁) (Affine.addPolynomial_slope h₁ h₂ hxy)
  rw [Affine.addPolynomial_eq] at key
  simp only [Cubic.toPoly, Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub] at key
  rw [h.a₁, h.a₂, h.a₃, h.a₄, h.a₆] at key
  linear_combination -key

lemma descentFun_add_some (h : IsSplitModel W e₁ e₂ e₃) {x₁ y₁ x₂ y₂ : F}
    (h₁ : W.toAffine.Nonsingular x₁ y₁) (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂)) (hx₁ : x₁ ≠ e₁) (hx₂ : x₂ ≠ e₁)
    (hx₃ : W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂) ≠ e₁) :
    h.descentFun (.some x₁ y₁ h₁ + .some x₂ y₂ h₂) =
      h.descentFun (.some x₁ y₁ h₁) * h.descentFun (.some x₂ y₂ h₂) := by
  rw [Point.add_some hxy, h.descentFun_some_of_ne _ hx₃, h.descentFun_some_of_ne _ hx₁,
    h.descentFun_some_of_ne _ hx₂]
  have hsq := h.chord_product_eq_sq h₁.1 h₂.1 hxy
  set t := W.toAffine.slope x₁ x₂ y₁ y₂ * (e₁ - x₁) + y₁
  set x₃ := W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂)
  have h3 : x₃ - e₁ ≠ 0 := sub_ne_zero.mpr hx₃
  have ht : t ≠ 0 := by
    intro ht
    rw [ht, zero_pow two_ne_zero] at hsq
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hx₁) (sub_ne_zero.mpr hx₂)) h3 hsq
  refine (squareClass_mul_eq_of_eq_mul_sq (sub_ne_zero.mpr hx₁) (sub_ne_zero.mpr hx₂) h3
    (div_ne_zero ht h3) ?_).symm
  field_simp
  linear_combination hsq

lemma descentFun_add (h : IsSplitModel W e₁ e₂ e₃) (P Q : W.toAffine.Point) :
    h.descentFun (P + Q) = h.descentFun P * h.descentFun Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · change h.descentFun (0 + Q) = h.descentFun 0 * _
    rw [zero_add, descentFun_zero, one_mul]
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · change h.descentFun (_ + 0) = _ * h.descentFun 0
    rw [add_zero, descentFun_zero, mul_one]
  by_cases hx₁ : x₁ = e₁
  · rw [h.some_eq_torsionPoint h₁ hx₁, add_comm, h.descentFun_add_torsionPoint, mul_comm]
  by_cases hx₂ : x₂ = e₁
  · rw [h.some_eq_torsionPoint h₂ hx₂, h.descentFun_add_torsionPoint]
  by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
  · rw [Point.add_of_Y_eq hxy.1 hxy.2, descentFun_zero, h.descentFun_some_of_ne _ hx₁,
      h.descentFun_some_of_ne _ hx₂]
    obtain ⟨rfl, -⟩ := hxy
    exact (squareClass_mul_self _).symm
  by_cases hx₃ : W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂) = e₁
  · have hPQ : (Point.some x₁ y₁ h₁ : W.toAffine.Point) + .some x₂ y₂ h₂ = h.torsionPoint := by
      rw [Point.add_some hxy]
      exact h.some_eq_torsionPoint _ hx₃
    have hQ : (Point.some x₂ y₂ h₂ : W.toAffine.Point) =
        -(Point.some x₁ y₁ h₁) + h.torsionPoint := by
      rw [← hPQ]; abel
    rw [hPQ, hQ, h.descentFun_add_torsionPoint, descentFun_neg, ← mul_assoc,
      squareClass_mul_self, one_mul]
  exact h.descentFun_add_some h₁ h₂ hxy hx₁ hx₂ hx₃

/-- The `x - e₁` descent homomorphism `E(F) → Fˣ / (Fˣ)²`. -/
def descent (h : IsSplitModel W e₁ e₂ e₃) : W.toAffine.Point →+ Additive (SquareClass F) where
  toFun P := Additive.ofMul (h.descentFun P)
  map_zero' := by rw [descentFun_zero]; rfl
  map_add' P Q := by rw [descentFun_add]; rfl

lemma descent_apply (h : IsSplitModel W e₁ e₂ e₃) (P : W.toAffine.Point) :
    h.descent P = Additive.ofMul (h.descentFun P) := rfl

/-- Explicit halving: if `x - eᵢ = rᵢ²` and `y = r₁ r₂ r₃`, then
`(x + r₁r₂ + r₁r₃ + r₂r₃, (r₁ + r₂)(r₁ + r₃)(r₂ + r₃))` doubles to `(x, y)`. -/
lemma exists_two_nsmul_eq_of_roots (h : IsSplitModel W e₁ e₂ e₃) (h2 : (2 : F) ≠ 0) {x y : F}
    (hxy : W.toAffine.Nonsingular x y) {r₁ r₂ r₃ : F} (hr₁ : x - e₁ = r₁ ^ 2)
    (hr₂ : x - e₂ = r₂ ^ 2) (hr₃ : x - e₃ = r₃ ^ 2) (hy : y = r₁ * r₂ * r₃) :
    ∃ Q : W.toAffine.Point, 2 • Q = .some x y hxy := by
  have hsum : ∀ {a b ea eb : F}, ea ≠ eb → x - ea = a ^ 2 → x - eb = b ^ 2 → a + b ≠ 0 := by
    intro a b ea eb hne ha hb hab
    apply hne
    have : (a + b) * (a - b) = eb - ea := by linear_combination hb - ha
    rw [hab, zero_mul] at this
    exact (sub_eq_zero.mp this.symm).symm
  have h12 := hsum h.ne₁₂ hr₁ hr₂
  have h13 := hsum h.ne₁₃ hr₁ hr₃
  have h23 := hsum h.ne₂₃ hr₂ hr₃
  set x₀ := x + r₁ * r₂ + r₁ * r₃ + r₂ * r₃ with hx₀
  set y₀ := (r₁ + r₂) * (r₁ + r₃) * (r₂ + r₃) with hy₀
  have hy₀0 : y₀ ≠ 0 := mul_ne_zero (mul_ne_zero h12 h13) h23
  have he₁ : e₁ = x - r₁ ^ 2 := by linear_combination -hr₁
  have he₂ : e₂ = x - r₂ ^ 2 := by linear_combination -hr₂
  have he₃ : e₃ = x - r₃ ^ 2 := by linear_combination -hr₃
  have heq₀ : W.toAffine.Equation x₀ y₀ := by
    rw [h.equation_iff, he₁, he₂, he₃]
    ring
  have hneg : y₀ ≠ W.toAffine.negY x₀ y₀ := by
    rw [h.negY_eq]
    intro hh
    exact hy₀0 (by
      have : (2 : F) * y₀ = 0 := by linear_combination hh
      exact (mul_eq_zero.mp this).resolve_left h2)
  have hns₀ : W.toAffine.Nonsingular x₀ y₀ :=
    (Affine.nonsingular_iff _ _).mpr ⟨heq₀, Or.inr hneg⟩
  refine ⟨.some x₀ y₀ hns₀, ?_⟩
  rw [two_nsmul, Point.add_self_of_Y_ne hneg]
  have hℓ : W.toAffine.slope x₀ x₀ y₀ y₀ = r₁ + r₂ + r₃ := by
    rw [Affine.slope_of_Y_ne rfl hneg, h.negY_eq, h.a₁, h.a₂, h.a₄, div_eq_iff (by
      intro hh; exact hy₀0 (by
        have : (2 : F) * y₀ = 0 := by linear_combination hh
        exact (mul_eq_zero.mp this).resolve_left h2)), he₁, he₂, he₃]
    ring
  have hX : W.toAffine.addX x₀ x₀ (W.toAffine.slope x₀ x₀ y₀ y₀) = x := by
    rw [Affine.addX, hℓ, h.a₁, h.a₂, he₁, he₂, he₃]
    ring
  have hY : W.toAffine.addY x₀ x₀ y₀ (W.toAffine.slope x₀ x₀ y₀ y₀) = y := by
    rw [Affine.addY, h.negY_eq, Affine.negAddY, hX, hℓ, hy]
    ring
  simp only [Point.some.injEq]
  exact ⟨hX, hY⟩

lemma isSquare_of_isSquare_mul {a b : F} (ha : IsSquare a) (ha0 : a ≠ 0)
    (hab : IsSquare (a * b)) : IsSquare b := by
  obtain ⟨r, rfl⟩ := ha
  obtain ⟨s, hs⟩ := hab
  have hr : r ≠ 0 := fun h => ha0 (by simp [h])
  refine ⟨s / r, ?_⟩
  field_simp
  linear_combination hs

/-- A point all of whose values `x - eᵢ` are squares lies in `2 E(F)`. -/
lemma exists_two_nsmul_eq (h : IsSplitModel W e₁ e₂ e₃) (h2 : (2 : F) ≠ 0) {x y : F}
    (hxy : W.toAffine.Nonsingular x y) (h₁ : IsSquare (x - e₁)) (h₂ : IsSquare (x - e₂))
    (h₃ : IsSquare (x - e₃)) : ∃ Q : W.toAffine.Point, 2 • Q = .some x y hxy := by
  obtain ⟨r₁, hr₁⟩ := h₁
  obtain ⟨r₂, hr₂⟩ := h₂
  obtain ⟨r₃, hr₃⟩ := h₃
  rw [← sq] at hr₁ hr₂ hr₃
  have hy2 : y ^ 2 = (r₁ * r₂ * r₃) ^ 2 := by
    rw [(h.equation_iff x y).mp hxy.1, hr₁, hr₂, hr₃]; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy2 with hy | hy
  · exact h.exists_two_nsmul_eq_of_roots h2 hxy hr₁ hr₂ hr₃ hy
  · exact h.exists_two_nsmul_eq_of_roots h2 hxy (r₁ := -r₁) (by rw [hr₁]; ring) hr₂ hr₃
      (by rw [hy]; ring)

lemma descentFun_eq_one_iff (h : IsSplitModel W e₁ e₂ e₃) {x y : F}
    (hxy : W.toAffine.Nonsingular x y) :
    h.descentFun (.some x y hxy) = 1 ↔ IsSquare (h.descentValue (.some x y hxy)) :=
  squareClass_eq_one_iff _

/-- The common kernel of the `x - e₁` and `x - e₂` descent maps is `2 E(F)`. -/
theorem exists_two_nsmul_eq_of_descent (h : IsSplitModel W e₁ e₂ e₃) (h2 : (2 : F) ≠ 0)
    (P : W.toAffine.Point) (hP₁ : h.descentFun P = 1) (hP₂ : h.swap₁₂.descentFun P = 1) :
    ∃ Q : W.toAffine.Point, 2 • Q = P := by
  rcases P with _ | ⟨x, y, hxy⟩
  · exact ⟨0, smul_zero _⟩
  rw [descentFun_eq_one_iff] at hP₁ hP₂
  have heq := (h.equation_iff x y).mp hxy.1
  have hsq0 : IsSquare (0 : F) := ⟨0, by ring⟩
  by_cases hx₁ : x = e₁
  · have hA : IsSquare (h.special) := by simpa [descentValue, hx₁] using hP₁
    have hB : IsSquare (x - e₂) := by
      simpa [descentValue, hx₁, h.ne₁₂] using hP₂
    rw [hx₁] at hB
    refine h.exists_two_nsmul_eq h2 hxy (by rw [hx₁, sub_self]; exact hsq0) (by rwa [hx₁]) ?_
    rw [hx₁]
    exact isSquare_of_isSquare_mul hB (sub_ne_zero.mpr h.ne₁₂) hA
  by_cases hx₂ : x = e₂
  · have hA : IsSquare (x - e₁) := by simpa [descentValue, hx₁] using hP₁
    have hB : IsSquare (h.swap₁₂.special) := by simpa [descentValue, hx₂] using hP₂
    rw [hx₂] at hA
    refine h.exists_two_nsmul_eq h2 hxy (by rwa [hx₂]) (by rw [hx₂, sub_self]; exact hsq0) ?_
    rw [hx₂]
    exact isSquare_of_isSquare_mul hA (sub_ne_zero.mpr h.ne₁₂.symm) hB
  have hA : IsSquare (x - e₁) := by simpa [descentValue, hx₁] using hP₁
  have hB : IsSquare (x - e₂) := by simpa [descentValue, hx₂] using hP₂
  refine h.exists_two_nsmul_eq h2 hxy hA hB ?_
  by_cases hx₃ : x = e₃
  · rw [hx₃, sub_self]; exact hsq0
  refine isSquare_of_isSquare_mul (hA.mul hB)
    (mul_ne_zero (sub_ne_zero.mpr hx₁) (sub_ne_zero.mpr hx₂)) ?_
  exact ⟨y, by rw [← heq, sq]⟩

end IsSplitModel

end SplitModel

end TruthMines.Core.NumberTheory.EllipticArithmetic
