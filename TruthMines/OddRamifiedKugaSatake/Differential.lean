module

public import TruthMines.OddRamifiedKugaSatake.Equations
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.FieldSimp

/-!
# Pullbacks of rational two-forms

Multiplying the universal differential by the differential of the
pencil coordinate gives a derivation with values in the exterior
algebra of Kähler differentials. Its product rule differentiates the
bidegree-(2,2) relation on a branch without choosing complex points.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

open KaehlerDifferential

variable {B K : Type*} [Field B] [Field K] [Algebra B K]

/-- The derivation `dx ∧ dt` at the generic point, over the ground field B. -/
def wedgeBase (B : Type*) [Field B] [Algebra B K] (t : K) :
    Derivation B K (ExteriorAlgebra K Ω[K⁄B]) :=
  ((LinearMap.mulRight K (ExteriorAlgebra.ι K (D B K t))).comp
    (ExteriorAlgebra.ι K)).compDer (D B K)

theorem wedgeBase_apply (t x : K) :
    wedgeBase B t x = ExteriorAlgebra.ι K (D B K x) * ExteriorAlgebra.ι K (D B K t) := rfl

@[simp] theorem wedgeBase_self (t : K) : wedgeBase B t t = 0 :=
  ExteriorAlgebra.ι_sq_zero _

section
variable {M : Type*} [AddCommGroup M] [Module K M] [Module B M]

theorem deriv_roof (d : Derivation B K M) (s a k x z : K)
    (hs : d s = 0) (ha : d a = 0) (hk : d k = 0) :
    d (roof s a k x z) =
      slope s a (-k) z x • d x + slope s a k x z • d z := by
  have ht : d 2 = 0 := by rw [show (2 : K) = 1 + 1 by ring, map_add, Derivation.map_one_eq_zero, add_zero]
  unfold roof slope leading middle
  simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow,
    ht, Derivation.map_one_eq_zero, hs, ha, hk, smul_zero,
    add_zero, sub_zero, Nat.reduceSub, pow_one, two_smul]
  module

end

/-- Weighted two-form on the sextic, with the local base differential already wedged. -/
def planeForm (B : Type*) [Field B] [Algebra B K] (t x y : K) :
    ExteriorAlgebra K Ω[K⁄B] :=
  y⁻¹ • wedgeBase B t x

/-- Adjoint two-form on the octic. Its extra linear factor vanishes along the
line containing the two quadruple points of the branch locus. -/
def adjointForm (B : Type*) [Field B] [Algebra B K] (t a z v : K) :
    ExteriorAlgebra K Ω[K⁄B] :=
  (a / v) • wedgeBase B t z

private theorem solve_pullback {M : Type*} [AddCommGroup M] [Module K M]
    (d e g c q : K) (v w : M) (he : e ≠ 0)
    (hder : d • v + e • w = 0) (h : -c * d = g * q) :
    c • w = (g / e) • q • v := by
  have hmul : e • w = -(d • v) := (eq_neg_of_add_eq_zero_right hder)
  apply (smul_right_injective M he)
  change e • c • w = e • (g / e) • q • v
  rw [smul_comm e c, hmul, smul_neg, smul_smul, ← neg_smul, ← neg_mul, h,
    smul_smul e, mul_div_cancel₀ _ he, smul_smul]

theorem roof_wedge (s t a k x z : K)
    (hs : wedgeBase B t s = 0) (ha : wedgeBase B t a = 0)
    (hk : wedgeBase B t k = 0) (hp : roof s a k x z = 0) :
    slope s a (-k) z x • wedgeBase B t x + slope s a k x z • wedgeBase B t z = 0 := by
  rw [← deriv_roof _ _ _ _ _ _ hs ha hk, hp, map_zero]

theorem pullback_octic (s t a k x z y v : K)
    (hs : wedgeBase B t s = 0) (ha : wedgeBase B t a = 0)
    (hk : wedgeBase B t k = 0) (hp : roof s a k x z = 0)
    (hy : y ≠ 0) (hv : v ≠ 0) (hz : slope s a k x z ≠ 0)
    (hl : v * numerator s a k x z = -a * y * slope s a (-k) z x) :
    adjointForm B t a z v =
      (numerator s a k x z / slope s a k x z) • planeForm B t x y := by
  apply solve_pullback _ _ _ _ _ _ _ hz (roof_wedge _ _ _ _ _ _ hs ha hk hp)
  field_simp
  linear_combination -hl

theorem pullback_sextic (s t a k x z y v : K)
    (hs : wedgeBase B t s = 0) (ha : wedgeBase B t a = 0)
    (hk : wedgeBase B t k = 0) (hp : roof s a k x z = 0)
    (hy : y ≠ 0) (hv : v ≠ 0) (hx : slope s a (-k) z x ≠ 0)
    (hl : v * slope s a k x z = -(2 - s) * a * y * numerator s a (-k) z x) :
    planeForm B t x y =
      (2 - s) • (numerator s a (-k) z x / slope s a (-k) z x) •
        adjointForm B t a z v := by
  rw [smul_smul, ← mul_div_assoc]
  apply solve_pullback _ _ _ _ _ _ _ hx
    ((add_comm _ _).trans (roof_wedge _ _ _ _ _ _ hs ha hk hp))
  field_simp
  linear_combination -hl

end TruthMines.OddRamifiedKugaSatake
