module

public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# A hidden involution on the pencil of cubics `λ x(x-1)(x-s) = y(y-1)(y-t)`

For parameters `s`, `t` put `q t = t (t - 1)`, `g t = t² - t + 1`, `h t = (t + 1)(2t - 1)(t - 2)`
(so that `4 g³ = h² + 27 q²`), and `F s x = x (x - 1) (x - s)`.  The members of the pencil are the
plane cubics

  `q t · μ · F s x = q s · F t y`.

This file gives explicit rational functions `Xc`, `Pc` of `(x, y)` on the member `μ` such that

  `27 · q s · q t · (P² - μ² - 1) = μ · (4 X³ - 12 · g s · g t · X + 2 · h s · h t)`  (`OnModel`),

together with an explicit rational inverse.  The right-hand side is `μ` times a cubic that does not
depend on `μ`, so the model is visibly preserved by `(μ, X, P) ↦ (μ⁻¹, X, P / μ)`: the pencil
carries a birational involution covering `μ ↦ μ⁻¹`, which is not induced by a projective
transformation of the plane unless `s` and `t` have the same `j`-invariant.

## Main statements

* `OnPencil.model`: a point of the member `μ` maps to a point of the model.
* `OnModel.pencil`: a regular point of the model comes from a point of the member `μ`, and the
  two maps are inverse to each other there.
* `hidden_involution`: the resulting correspondence between the members `μ` and `μ⁻¹`.
* `isRegular_example`: the regularity conditions are satisfiable.

The construction: projecting the member from its point `(0, 0)` gives the binary quartic
`quartic` in the slope `m = y / x`; the quartic has a square constant term, hence a Weierstrass
form (`quartic_of_weierstrass`), and `X`, `P` are its coordinates up to an affine substitution.
-/

@[expose] public section

namespace TruthMines.PentagonalK3

variable {K : Type*} [Field K]

/-- `q t = t (t - 1)`. -/
def q (t : K) : K := t * (t - 1)

/-- `g t = t² - t + 1`. -/
def g (t : K) : K := t ^ 2 - t + 1

/-- `h t = (t + 1) (2 t - 1) (t - 2)`. -/
def h (t : K) : K := (t + 1) * (2 * t - 1) * (t - 2)

/-- The cubic polynomial `F s x = x (x - 1) (x - s)`. -/
def F (s x : K) : K := x * (x - 1) * (x - s)

/-- The cubic `4 X³ - 12 · g s · g t · X + 2 · h s · h t` of the model. -/
def cubic (s t X : K) : K := 4 * X ^ 3 - 12 * g s * g t * X + 2 * h s * h t

/-- The member with parameter `μ` of the pencil of plane cubics. -/
def OnPencil (s t μ x y : K) : Prop := q t * μ * F s x = q s * F t y

/-- The palindromic model of the pencil. -/
def OnModel (s t μ X P : K) : Prop :=
  27 * q s * q t * (P ^ 2 - μ ^ 2 - 1) = μ * cubic s t X

/-- The parameter `λ = q t / q s · μ`, for which the member is `λ · F s x = F t y`. -/
def lam (s t μ : K) : K := q t / q s * μ

/-- The binary quartic of the member `λ` in the slope `m = y / x`. -/
def quartic (s t l m : K) : K :=
  (1 - t) ^ 2 * m ^ 4 + 4 * l * s * m ^ 3 - 2 * l * (1 + s) * (1 + t) * m ^ 2 + 4 * l * t * m
    + l ^ 2 * (1 - s) ^ 2

/-- The square root of the quartic at the point `(x, m x)` of the member `λ`. -/
def wOf (s t l m x : K) : K := 2 * (l - m ^ 3) * x + m ^ 2 * (1 + t) - l * (1 + s)

/-- The coordinate `X` of the model on the quartic `w² = quartic s t l m`. -/
def XOf (s t l m w : K) : K :=
  (3 * (1 - s) * (w + l * (1 - s)) + 6 * t * m - (s + 1) * (t + 1) * m ^ 2) / (2 * m ^ 2)

/-- The coordinate `P` of the model on the quartic `w² = quartic s t l m`. -/
def POf (s t l m w : K) : K :=
  ((l * (1 - s) ^ 2 + t * m) * w
      + l * (1 - s) * (l * (1 - s) ^ 2 + s * m ^ 3 - (s + 1) * (t + 1) * m ^ 2 + 3 * t * m))
    / (q t * m ^ 3)

/-- The coordinate `X` of the model at the point `(x, y)` of the member `μ`. -/
def Xc (s t μ x y : K) : K := XOf s t (lam s t μ) (y / x) (wOf s t (lam s t μ) (y / x) x)

/-- The coordinate `P` of the model at the point `(x, y)` of the member `μ`. -/
def Pc (s t μ x y : K) : K := POf s t (lam s t μ) (y / x) (wOf s t (lam s t μ) (y / x) x)

/-! ### From the pencil to the model -/

/-- The discriminant identity behind the projection from `(0, 0)`. -/
theorem wOf_sq_sub_quartic (s t l m x : K) :
    x * (wOf s t l m x ^ 2 - quartic s t l m)
      = 4 * (l - m ^ 3) * (l * F s x - F t (m * x)) := by
  simp only [wOf, quartic, F]
  ring

/-- On the quartic `w² = quartic s t l m` the functions `XOf`, `POf` satisfy the model. -/
theorem model_of_quartic {s t l m w : K} (h2 : (2 : K) ≠ 0) (ht : q t ≠ 0) (hm : m ≠ 0)
    (hw : w ^ 2 = quartic s t l m) :
    27 * q s * q t * (POf s t l m w ^ 2 - (q s * l / q t) ^ 2 - 1)
      = q s * l / q t * cubic s t (XOf s t l m w) := by
  have ht0 : t ≠ 0 := fun h0 => ht (by simp [q, h0])
  have ht1 : t - 1 ≠ 0 := fun h1 => ht (by simp [q, h1])
  have key : 27 * q s * q t * (POf s t l m w ^ 2 - (q s * l / q t) ^ 2 - 1)
        - q s * l / q t * cubic s t (XOf s t l m w)
      = -27 * q s * (l * (s - 1) ^ 2
            * (l * (s - 1) ^ 2 - (s + 1) * (t + 1) * m ^ 2 + 2 * t * m - (s - 1) * w)
            - 2 * t ^ 2 * m ^ 2) / (2 * m ^ 6 * q t) * (w ^ 2 - quartic s t l m) := by
    simp only [POf, XOf, cubic, quartic, q, g, h]
    field_simp
    ring
  rw [hw, sub_self, mul_zero] at key
  exact sub_eq_zero.mp key

/-- **Normal form of the pencil.** A point `(x, y)` of the member `μ` with `x y ≠ 0` gives the
point `(μ, Xc, Pc)` of the palindromic model. -/
theorem OnPencil.model {s t μ x y : K} (h2 : (2 : K) ≠ 0) (hs : q s ≠ 0) (ht : q t ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (hP : OnPencil s t μ x y) :
    OnModel s t μ (Xc s t μ x y) (Pc s t μ x y) := by
  have hm : y / x ≠ 0 := div_ne_zero hy hx
  have hl : lam s t μ * F s x = F t (y / x * x) := by
    rw [div_mul_cancel₀ y hx, lam]
    unfold OnPencil at hP
    field_simp
    linear_combination hP
  have hw : wOf s t (lam s t μ) (y / x) x ^ 2 = quartic s t (lam s t μ) (y / x) := by
    have key := wOf_sq_sub_quartic s t (lam s t μ) (y / x) x
    rw [hl, sub_self, mul_zero] at key
    exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left hx)
  have hμ : q s * lam s t μ / q t = μ := by
    rw [lam]
    field_simp
  have hmod := model_of_quartic (s := s) h2 ht hm hw
  rw [hμ] at hmod
  exact hmod

/-- The model is preserved by `(μ, X, P) ↦ (μ⁻¹, X, P / μ)`. -/
theorem OnModel.inv {s t μ X P : K} (hμ : μ ≠ 0) (hM : OnModel s t μ X P) :
    OnModel s t μ⁻¹ X (P / μ) := by
  unfold OnModel at hM ⊢
  have key : 27 * q s * q t * ((P / μ) ^ 2 - μ⁻¹ ^ 2 - 1) - μ⁻¹ * cubic s t X
      = μ⁻¹ ^ 2 * (27 * q s * q t * (P ^ 2 - μ ^ 2 - 1) - μ * cubic s t X) := by
    field_simp
    ring
  rw [hM, sub_self, mul_zero] at key
  exact sub_eq_zero.mp key

/-! ### From the model back to the pencil -/

/-- Numerator of the slope of the inverse map. -/
def invNum (s t l X : K) : K := l * (1 - s) ^ 2 * ((s + 1) * (t + 1) - X) + 3 * t ^ 2

/-- Denominator of the slope of the inverse map. -/
def invDen (s t l X P : K) : K :=
  3 * P * q t * (s - 1) + 2 * X * t + 3 * l * s * (s - 1) ^ 2 + t * (s + 1) * (t + 1)

/-- The slope `m = y / x` of the point of the member `λ` with model coordinates `(X, P)`. -/
def mInv (s t l X P : K) : K := 2 * invNum s t l X / invDen s t l X P

/-- The square root of the quartic, recovered from the slope and `X`. -/
def wInv (s t l m X : K) : K :=
  (2 * m ^ 2 * X - 6 * t * m + (s + 1) * (t + 1) * m ^ 2) / (3 * (1 - s)) - l * (1 - s)

/-- The abscissa of the point of the member `λ` over the point `(m, w)` of the quartic. -/
def xInv (s t l m w : K) : K := (w - (m ^ 2 * (1 + t) - l * (1 + s))) / (2 * (l - m ^ 3))

theorem XOf_wInv {s t l m X : K} (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (hs : 1 - s ≠ 0)
    (hm : m ≠ 0) : XOf s t l m (wInv s t l m X) = X := by
  simp only [XOf, wInv]
  field_simp
  ring

theorem POf_wInv_mul {s t l m X : K} (h3 : (3 : K) ≠ 0) (hs : 1 - s ≠ 0) (ht : q t ≠ 0)
    (hm : m ≠ 0) :
    POf s t l m (wInv s t l m X) * (3 * (1 - s) * q t * m)
      = (2 * X * t + 3 * l * s * (s - 1) ^ 2 + t * (s + 1) * (t + 1)) * m - 2 * invNum s t l X := by
  simp only [POf, wInv, invNum]
  field_simp
  ring

theorem POf_mInv {s t l X P : K} (h3 : (3 : K) ≠ 0) (hs : 1 - s ≠ 0) (ht : q t ≠ 0)
    (hD : invDen s t l X P ≠ 0) (hm : mInv s t l X P ≠ 0) :
    POf s t l (mInv s t l X P) (wInv s t l (mInv s t l X P) X) = P := by
  have h1 := POf_wInv_mul (s := s) (t := t) (l := l) (X := X) h3 hs ht hm
  have hmD : mInv s t l X P * invDen s t l X P = 2 * invNum s t l X := by
    rw [mInv, div_mul_cancel₀ _ hD]
  have hc : 3 * (1 - s) * q t * mInv s t l X P ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero h3 hs) ht) hm
  apply mul_right_cancel₀ hc
  rw [h1]
  simp only [invDen] at hmD
  linear_combination hmD

/-- A quartic `w² = a m⁴ + b m³ + c m² + d m + e²` with square constant term is parametrised by
its Weierstrass form. -/
theorem quartic_of_weierstrass {a b c d e X₀ Y₀ m w : K} (h2 : (2 : K) ≠ 0) (he : e ≠ 0)
    (hY : Y₀ ≠ 0) (hm : m * Y₀ = 2 * e * (X₀ + c) - d ^ 2 / (2 * e))
    (hw : 2 * e * (w + e) = m * (m * X₀ - d))
    (hW : Y₀ ^ 2 + d / e * X₀ * Y₀ + 2 * e * b * Y₀
      = X₀ ^ 3 + (c - d ^ 2 / (4 * e ^ 2)) * X₀ ^ 2 - 4 * e ^ 2 * a * X₀
        - 4 * e ^ 2 * a * (c - d ^ 2 / (4 * e ^ 2))) :
    w ^ 2 = a * m ^ 4 + b * m ^ 3 + c * m ^ 2 + d * m + e ^ 2 := by
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero h2 h2
  have h16 : (16 : K) ≠ 0 := by
    have : (16 : K) = 4 * 4 := by norm_num
    rw [this]
    exact mul_ne_zero h4 h4
  have hm' : m = (2 * e * (X₀ + c) - d ^ 2 / (2 * e)) / Y₀ := by
    rw [eq_div_iff hY, hm]
  have hw' : w = m * (m * X₀ - d) / (2 * e) - e := by
    rw [eq_sub_iff_add_eq, eq_div_iff (mul_ne_zero h2 he)]
    linear_combination hw
  have key : w ^ 2 - (a * m ^ 4 + b * m ^ 3 + c * m ^ 2 + d * m + e ^ 2)
      = -(4 * X₀ * e ^ 2 + 4 * c * e ^ 2 - d ^ 2) ^ 3 / (16 * Y₀ ^ 4 * e ^ 4)
        * (Y₀ ^ 2 + d / e * X₀ * Y₀ + 2 * e * b * Y₀
          - (X₀ ^ 3 + (c - d ^ 2 / (4 * e ^ 2)) * X₀ ^ 2 - 4 * e ^ 2 * a * X₀
            - 4 * e ^ 2 * a * (c - d ^ 2 / (4 * e ^ 2)))) := by
    rw [hw', hm']
    field_simp
    ring
  rw [hW, sub_self, mul_zero] at key
  exact sub_eq_zero.mp key

/-- On the model, the inverse slope and square root lie on the quartic of the member `λ`. -/
theorem quartic_of_model {s t l X P : K} (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (hs : q s ≠ 0)
    (ht : q t ≠ 0) (hl : l ≠ 0) (hD : invDen s t l X P ≠ 0)
    (hM : 27 * q s * q t * (P ^ 2 - (q s * l / q t) ^ 2 - 1) = q s * l / q t * cubic s t X) :
    wInv s t l (mInv s t l X P) X ^ 2 = quartic s t l (mInv s t l X P) := by
  have hs0 : s ≠ 0 := fun h0 => hs (by simp [q, h0])
  have hs1 : s - 1 ≠ 0 := fun h1 => hs (by simp [q, h1])
  have ht0 : t ≠ 0 := fun h0 => ht (by simp [q, h0])
  have ht1 : t - 1 ≠ 0 := fun h1 => ht (by simp [q, h1])
  have h1s : 1 - s ≠ 0 := fun h1 => hs1 (by linear_combination -h1)
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero h2 h2
  have h27 : (27 : K) ≠ 0 := by
    have : (27 : K) = 3 * 3 * 3 := by norm_num
    rw [this]
    exact mul_ne_zero (mul_ne_zero h3 h3) h3
  have hY : 4 * l * invDen s t l X P / (3 * (s - 1)) ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero h4 hl) hD) (mul_ne_zero h3 hs1)
  have hquart := quartic_of_weierstrass (a := (1 - t) ^ 2) (b := 4 * l * s)
    (c := -2 * l * (1 + s) * (1 + t)) (d := 4 * l * t) (e := l * (1 - s))
    (X₀ := 4 / 3 * l * X + 2 / 3 * l * (s + 1) * (t + 1))
    (Y₀ := 4 * l * invDen s t l X P / (3 * (s - 1))) (m := mInv s t l X P)
    (w := wInv s t l (mInv s t l X P) X) h2 (mul_ne_zero hl h1s) hY ?_ ?_ ?_
  · rw [hquart]
    simp only [quartic]
    ring
  · rw [mInv]
    simp only [invNum]
    field_simp
    ring
  · simp only [wInv]
    field_simp
    ring
  · have key : (4 * l * invDen s t l X P / (3 * (s - 1))) ^ 2
          + 4 * l * t / (l * (1 - s)) * (4 / 3 * l * X + 2 / 3 * l * (s + 1) * (t + 1))
            * (4 * l * invDen s t l X P / (3 * (s - 1)))
          + 2 * (l * (1 - s)) * (4 * l * s) * (4 * l * invDen s t l X P / (3 * (s - 1)))
          - ((4 / 3 * l * X + 2 / 3 * l * (s + 1) * (t + 1)) ^ 3
            + (-2 * l * (1 + s) * (1 + t) - (4 * l * t) ^ 2 / (4 * (l * (1 - s)) ^ 2))
              * (4 / 3 * l * X + 2 / 3 * l * (s + 1) * (t + 1)) ^ 2
            - 4 * (l * (1 - s)) ^ 2 * (1 - t) ^ 2
              * (4 / 3 * l * X + 2 / 3 * l * (s + 1) * (t + 1))
            - 4 * (l * (1 - s)) ^ 2 * (1 - t) ^ 2
              * (-2 * l * (1 + s) * (1 + t) - (4 * l * t) ^ 2 / (4 * (l * (1 - s)) ^ 2)))
        = 16 * l ^ 2 * q t / (27 * q s)
          * (27 * q s * q t * (P ^ 2 - (q s * l / q t) ^ 2 - 1)
            - q s * l / q t * cubic s t X) := by
      simp only [invDen, cubic, q, g, h]
      field_simp
      ring
    rw [hM, sub_self, mul_zero] at key
    exact sub_eq_zero.mp key

/-- A point of the quartic of the member `λ` comes from a point of the member. -/
theorem pencil_of_quartic {s t l m w : K} (h2 : (2 : K) ≠ 0) (hA : l - m ^ 3 ≠ 0)
    (hw : w ^ 2 = quartic s t l m) :
    wOf s t l m (xInv s t l m w) = w ∧ l * F s (xInv s t l m w) = F t (m * xInv s t l m w) := by
  have hw' : wOf s t l m (xInv s t l m w) = w := by
    simp only [wOf, xInv]
    field_simp
    ring
  refine ⟨hw', ?_⟩
  have key := wOf_sq_sub_quartic s t l m (xInv s t l m w)
  rw [hw', hw, sub_self, mul_zero] at key
  have h4 : (4 : K) * (l - m ^ 3) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero (mul_ne_zero h2 h2) hA
  exact sub_eq_zero.mp ((mul_eq_zero.mp key.symm).resolve_left h4)

/-- The abscissa of the point of the member `μ` with model coordinates `(X, P)`. -/
def xPt (s t μ X P : K) : K :=
  xInv s t (lam s t μ) (mInv s t (lam s t μ) X P)
    (wInv s t (lam s t μ) (mInv s t (lam s t μ) X P) X)

/-- The ordinate of the point of the member `μ` with model coordinates `(X, P)`. -/
def yPt (s t μ X P : K) : K := mInv s t (lam s t μ) X P * xPt s t μ X P

/-- The open subset of the model on which the inverse map is defined and lands off the base
locus `F s x = 0`. -/
structure IsRegular (s t μ X P : K) : Prop where
  den_ne : invDen s t (lam s t μ) X P ≠ 0
  slope_ne : mInv s t (lam s t μ) X P ≠ 0
  cube_ne : lam s t μ - mInv s t (lam s t μ) X P ^ 3 ≠ 0
  F_ne : F s (xPt s t μ X P) ≠ 0

/-- **Inverse of the normal form.** A regular point `(μ, X, P)` of the model is the image of
the point `(xPt, yPt)` of the member `μ` of the pencil. -/
theorem OnModel.pencil {s t μ X P : K} (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (hs : q s ≠ 0)
    (ht : q t ≠ 0) (hμ : μ ≠ 0) (hM : OnModel s t μ X P) (hreg : IsRegular s t μ X P) :
    OnPencil s t μ (xPt s t μ X P) (yPt s t μ X P)
      ∧ Xc s t μ (xPt s t μ X P) (yPt s t μ X P) = X
      ∧ Pc s t μ (xPt s t μ X P) (yPt s t μ X P) = P := by
  have hs1 : s - 1 ≠ 0 := fun h1 => hs (by simp [q, h1])
  have h1s : 1 - s ≠ 0 := fun h1 => hs1 (by linear_combination -h1)
  have hl : lam s t μ ≠ 0 := mul_ne_zero (div_ne_zero ht hs) hμ
  have hμ' : q s * lam s t μ / q t = μ := by
    rw [lam]
    field_simp
  have hM' : 27 * q s * q t * (P ^ 2 - (q s * lam s t μ / q t) ^ 2 - 1)
      = q s * lam s t μ / q t * cubic s t X := by
    rw [hμ']
    exact hM
  have hw := quartic_of_model h2 h3 hs ht hl hreg.den_ne hM'
  obtain ⟨hwx, hpen⟩ := pencil_of_quartic h2 hreg.cube_ne hw
  have hx : xPt s t μ X P ≠ 0 := fun h0 => hreg.F_ne (by simp [F, h0])
  have hslope : yPt s t μ X P / xPt s t μ X P = mInv s t (lam s t μ) X P := by
    rw [yPt, mul_div_cancel_right₀ _ hx]
  refine ⟨?_, ?_, ?_⟩
  · have hq : q t * μ = q s * lam s t μ := by
      rw [lam]
      field_simp
    unfold OnPencil
    rw [hq, mul_assoc, yPt]
    exact congrArg (q s * ·) hpen
  · rw [Xc, hslope]
    exact (congrArg (XOf s t (lam s t μ) (mInv s t (lam s t μ) X P)) hwx).trans
      (XOf_wInv h2 h3 h1s hreg.slope_ne)
  · rw [Pc, hslope]
    exact (congrArg (POf s t (lam s t μ) (mInv s t (lam s t μ) X P)) hwx).trans
      (POf_mInv h3 h1s ht hreg.den_ne hreg.slope_ne)

/-- **Hidden involution of the pencil.** A point `(x, y)` of the member `μ` corresponds to a
point `(x', y')` of the member `μ⁻¹` with the same `X` and with `P` divided by `μ`. -/
theorem hidden_involution {s t μ x y : K} (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (hs : q s ≠ 0)
    (ht : q t ≠ 0) (hμ : μ ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (hP : OnPencil s t μ x y)
    (hreg : IsRegular s t μ⁻¹ (Xc s t μ x y) (Pc s t μ x y / μ)) :
    ∃ x' y' : K, OnPencil s t μ⁻¹ x' y' ∧ Xc s t μ⁻¹ x' y' = Xc s t μ x y
      ∧ Pc s t μ⁻¹ x' y' = Pc s t μ x y / μ :=
  ⟨_, _, ((hP.model h2 hs ht hx hy).inv hμ).pencil h2 h3 hs ht (inv_ne_zero hμ) hreg⟩

/-- The regularity conditions are satisfiable: the point `(x, y) = (2, 3)` of the member `μ = 1`
for `s = t = 7/2` has model coordinates `(X, P) = (15/2, -18/35)`, and it is regular. -/
theorem isRegular_example [CharZero K] :
    OnModel (7 / 2 : K) (7 / 2) 1 (15 / 2) (-18 / 35)
      ∧ IsRegular (7 / 2 : K) (7 / 2) 1 (15 / 2) (-18 / 35) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [OnModel, cubic, q, g, h, F, lam, xPt, xInv, wInv, mInv, invNum, invDen]

end TruthMines.PentagonalK3
