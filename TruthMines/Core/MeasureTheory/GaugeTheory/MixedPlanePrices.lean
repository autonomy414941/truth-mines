module

public import TruthMines.Core.MeasureTheory.GaugeTheory.MixedPlaneFourth
import Mathlib.Tactic

/-!
# The signed residual through ten strands

The geometry of a strand list is external. Its three center classes
give scalar upper bounds on the cubes of the two remaining norms.
The fields of Prices contain the numerical ceilings used in each row.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.MixedPlane

open _root_.MeasureTheory

def squarePrice (p w : ℝ) : ℝ :=
  ((p^2+3*w^2)/2)^3 + 3*(p*w)^3 + 3*(w^2)^3

def mixedPrice (a b p w : ℝ) : ℝ :=
  (p*a+3*w*b)^3 + 3*(w*a+p*b)^3 + 3*(2*w*b)^3

theorem squarePrice_mono {p w u v : ℝ} (hp : 0 ≤ p) (hw : 0 ≤ w)
    (hu : p ≤ u) (hv : w ≤ v) : squarePrice p w ≤ squarePrice u v := by
  have h₁ := hp.trans hu
  unfold squarePrice
  gcongr

theorem mixedPrice_mono {a b p w u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 0 ≤ p) (hw : 0 ≤ w)
    (hu : p ≤ u) (hv : w ≤ v) : mixedPrice a b p w ≤ mixedPrice a b u v := by
  unfold mixedPrice
  gcongr

theorem of_power {x y : ℝ} {k : ℕ} (hy : 0 ≤ y) (hk : k ≠ 0)
    (h : x^k ≤ y^k) : x ≤ y := by
  by_contra! hn
  exact h.not_gt (pow_lt_pow_left₀ hn hy hk)

structure Prices where
  m₄ : ℝ
  m₃ : ℝ
  m₂ : ℝ
  p : ℝ
  w : ℝ
  a : ℝ
  b : ℝ
  q : ℝ
  e : ℝ
  t : ℝ
  other : ℝ
  residual : ℝ

def prices109 : Prices :=
  ⟨23160.085, 5536.605, 12628.681, 23.528, 5.65, 303.656, 87.635,
    0.259939, 345.9, 9312, 0.021721, 0.044723⟩

def prices110 : Prices :=
  ⟨23669.311, 6048.367, 13284.064, 23.839, 5.676, 311.021, 88.991,
    0.262106, 353.8, 9624, 0.024615, 0.050203⟩

def Prices.Valid (u : Prices) : Prop :=
  0 ≤ u.p ∧ 0 ≤ u.w ∧ 0 ≤ u.a ∧ 0 ≤ u.b ∧ 0 ≤ u.q ∧ 0 ≤ u.e ∧ 0 ≤ u.t ∧
  3*u.m₄+12*u.m₃+27/2*u.m₂ ≤ u.p^4 ∧
  squarePrice u.p u.w ≤ u.e^3 ∧ mixedPrice u.a u.b u.p u.w ≤ u.t^3 ∧
  1.08*u.q^8*u.e + 1.09*u.q^10*u.t ≤ 0.96*(u.residual-u.other)

theorem valid109 : prices109.Valid := by
  norm_num [Prices.Valid, prices109, squarePrice, mixedPrice]

theorem valid110 : prices110.Valid := by
  norm_num [Prices.Valid, prices110, squarePrice, mixedPrice]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Use p and w for the fourth roots on the reference probability
before any change of measure. The center estimates for e and t
are only imposed on the reference law. -/
structure Lists (u : Prices) (μ : Measure Ω) (X Y Z : Ω → ℝ)
    (p w e t r : ℝ) : Prop where
  xy : Row μ X Y Z u.m₄ u.m₃ u.m₂
  yz : Row μ Y Z X u.m₄ u.m₃ u.m₂
  zx : Row μ Z X Y u.m₄ u.m₃ u.m₂
  faces : 0 ≤ p ∧ p^4 ≤ fourth μ X Y Z
  winding : 0 ≤ w ∧ w ≤ u.w
  square : e^3 ≤ squarePrice p w
  mixed : t^3 ≤ mixedPrice u.a u.b p w
  split : 0.96*(r-u.other) ≤ 1.08*u.q^8*e + 1.09*u.q^10*t

theorem Lists.bound {u : Prices} {μ : Measure Ω} {X Y Z : Ω → ℝ}
    {p w e t r : ℝ} (h : Lists u μ X Y Z p w e t r) (hu : u.Valid) :
    r ≤ u.residual := by
  obtain ⟨hp, _, ha, hb, hq, he, ht, hf, hs, hm, hr⟩ := hu
  have hp' : p ≤ u.p := of_power hp (by decide : 4 ≠ 0)
    (h.faces.2.trans ((three_rows h.xy h.yz h.zx).trans hf))
  have he' : e ≤ u.e := of_power he (by decide : 3 ≠ 0)
    (h.square.trans ((squarePrice_mono h.faces.1 h.winding.1 hp' h.winding.2).trans hs))
  have ht' : t ≤ u.t := of_power ht (by decide : 3 ≠ 0)
    (h.mixed.trans ((mixedPrice_mono ha hb h.faces.1 h.winding.1 hp' h.winding.2).trans hm))
  have h₁ := mul_le_mul_of_nonneg_left he' (show 0 ≤ 1.08*u.q^8 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left ht' (show 0 ≤ 1.09*u.q^10 by positivity)
  linarith only [hr, h₁, h₂, h.split]

end TruthMines.Core.MeasureTheory.GaugeTheory.MixedPlane
