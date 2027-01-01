/- SPDX-License-Identifier: MIT -/
module
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Algebra.Group.Hom.End

/-! # Integral Newton operations of a normalized total class

The signed logarithmic derivative extracts the integral Newton powers without
division by any integer. For a line factor its order n coefficient is x^n,
and the construction takes products to sums. -/
@[expose] public noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowNewton
universe u
variable {R : Type u} [CommRing R]

/-- Signed Newton numerators use this logarithmic derivative for series with
constant coefficient one. Without normalization this is only the expression
using the recursively defined candidate inverse at the unit one. -/
def logarithmic (f : PowerSeries R) : PowerSeries R :=
  PowerSeries.derivative f * f.invOfUnit 1

theorem logarithmic_mul (f g : PowerSeries R) (hf : PowerSeries.constantCoeff f = 1)
    (hg : PowerSeries.constantCoeff g = 1) :
    logarithmic (f*g) = logarithmic f + logarithmic g := by
  let x := f.invOfUnit 1
  let y := g.invOfUnit 1
  have hx : f*x=1 := f.mul_invOfUnit 1 hf
  have hy : g*y=1 := g.mul_invOfUnit 1 hg
  have h : PowerSeries.constantCoeff (f*g) = 1 := by rw [map_mul,hf,hg,one_mul]
  have hi : (f*g).invOfUnit 1 = x*y := by
    calc
      (f*g).invOfUnit 1 = (f*g).invOfUnit 1 * ((f*x)*(g*y)) := by rw [hx,hy,one_mul,mul_one]
      _ = ((f*g).invOfUnit 1 * (f*g))*(x*y) := by ring
      _ = _ := by rw [(f*g).invOfUnit_mul 1 h,one_mul]
  rw [logarithmic,hi,PowerSeries.derivative.leibniz]
  simp only [smul_eq_mul,logarithmic]
  change (f * PowerSeries.derivative g + g * PowerSeries.derivative f) * (x*y) =
    PowerSeries.derivative f * x + PowerSeries.derivative g * y
  calc
    _ = (PowerSeries.derivative f*x)*(g*y)+(PowerSeries.derivative g*y)*(f*x) := by ring
    _ = _ := by rw [hx,hy,mul_one,mul_one]

/-- For constant term one, index n gives the Newton sum of order n+1. -/
def positive (f : PowerSeries R) (n : ℕ) : R :=
  (-1)^n * PowerSeries.coeff n (logarithmic f)

theorem positive_mul (f g : PowerSeries R) (hf : PowerSeries.constantCoeff f = 1)
    (hg : PowerSeries.constantCoeff g = 1) (n : ℕ) :
    positive (f*g) n = positive f n + positive g n := by
  simp only [positive,logarithmic_mul f g hf hg,map_add,mul_add]

private theorem geom_mul_linear (x : R) :
    (1 + PowerSeries.X * PowerSeries.C x) * (PowerSeries.mk (fun n ↦ (-x)^n)) = 1 := by
  rw [add_mul,one_mul,mul_assoc]
  apply PowerSeries.ext
  intro n
  rw [map_add,PowerSeries.coeff_mk]
  cases n with
  | zero => simp
  | succ j => rw [PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_C_mul,PowerSeries.coeff_mk,
      PowerSeries.coeff_one]; simp [pow_succ]; ring

theorem positive_linear (x : R) (n : ℕ) :
    positive (1 + PowerSeries.X * PowerSeries.C x) n = x^(n+1) := by
  let f : PowerSeries R := 1 + PowerSeries.X * PowerSeries.C x
  let g : PowerSeries R := PowerSeries.mk (fun n : ℕ ↦ (-x)^n)
  have hf : PowerSeries.constantCoeff f = 1 := by simp [f]
  have hi : f.invOfUnit 1 = g := by
    calc
      f.invOfUnit 1 = f.invOfUnit 1 * (f*g) := by rw [show f*g=1 from geom_mul_linear x,mul_one]
      _ = g := by rw [← mul_assoc,f.invOfUnit_mul 1 hf,one_mul]
  have hd : PowerSeries.derivative f = PowerSeries.C x := by
    simp [f,PowerSeries.derivative.leibniz]
  change (-1)^n * PowerSeries.coeff n (PowerSeries.derivative f*f.invOfUnit 1) = _
  rw [hi,hd,PowerSeries.coeff_C_mul,PowerSeries.coeff_mk]
  rw [show -x = (-1)*x by ring,mul_pow,pow_succ]
  calc
    _ = ((-1 : R)*(-1))^n * x^n*x := by rw [mul_pow]; ring
    _ = _ := by simp

theorem positive_map {T : Type*} [CommRing T] (g : R →+* T) (f : PowerSeries R)
    (hf : PowerSeries.constantCoeff f = 1) (n : ℕ) :
    g (positive f n) = positive (PowerSeries.map g f) n := by
  have hd : PowerSeries.map g (PowerSeries.derivative f) =
      PowerSeries.derivative (PowerSeries.map g f) := by
    apply PowerSeries.ext
    intro j
    simp only [PowerSeries.coeff_map,PowerSeries.coeff_derivative,map_mul,map_natCast,map_add,map_one]
  let F := PowerSeries.map g f
  have hF : PowerSeries.constantCoeff F = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    dsimp only [F]
    rw [PowerSeries.coeff_map,PowerSeries.coeff_zero_eq_constantCoeff_apply,hf,map_one]
  let v := PowerSeries.map g (f.invOfUnit 1)
  have hv : v*F=1 := by
    change PowerSeries.map g _ * PowerSeries.map g _ = _
    rw [← map_mul,f.invOfUnit_mul 1 hf,map_one]
  have he : v = F.invOfUnit 1 := by
    calc
      v = v*(F*F.invOfUnit 1) := by rw [F.mul_invOfUnit 1 hF,mul_one]
      _ = F.invOfUnit 1 := by rw [←mul_assoc,hv,one_mul]
  simp only [positive,map_mul,map_pow,map_neg,map_one]
  rw [← PowerSeries.coeff_map]
  apply congrArg (_ * ·)
  apply congrArg (PowerSeries.coeff n)
  simp only [logarithmic,map_mul,hd,show PowerSeries.map g (f.invOfUnit 1) = F.invOfUnit 1 from he]
  rfl


section Intertwining
variable {A B G H : Type*} [CommRing A] [CommRing B] [AddCommGroup G] [AddCommGroup H]
  (a : A →+* AddMonoid.End G) (b : B →+* AddMonoid.End H) (u : G →+ H)

/-- Pairs of coefficient operators intertwined by the given homomorphism.
Evaluated on actual classes, not a functorial map on all endomorphisms. -/
def compatible : Subring (A × B) where
  carrier := {v | ∀ x, u (a v.1 x) = b v.2 (u x)}
  one_mem' x := by simp
  zero_mem' x := by simp
  add_mem' := by
    intro w z hw hz x
    change u (a (w.1+z.1) x) = b (w.2+z.2) (u x)
    rw [map_add,map_add]; change u (a w.1 x+a z.1 x) = b w.2 (u x) + b z.2 (u x)
    rw [map_add,hw x,hz x]
  neg_mem' := by
    intro w hw x
    change u (a (-w.1) x) = b (-w.2) (u x)
    rw [map_neg,map_neg]; change u (-(a w.1 x)) = -(b w.2 (u x))
    rw [map_neg,hw x]
  mul_mem' := by
    intro w z hw hz x
    change u (a (w.1*z.1) x) = b (w.2*z.2) (u x)
    rw [map_mul,map_mul]; change u (a w.1 (a z.1 x)) = b w.2 (b z.2 (u x))
    rw [hw,hz]

theorem intertwine_positive (f : PowerSeries A) (g : PowerSeries B)
    (hf : PowerSeries.constantCoeff f = 1) (hg : PowerSeries.constantCoeff g = 1)
    (h : ∀ n x, u (a (PowerSeries.coeff n f) x) = b (PowerSeries.coeff n g) (u x))
    (n : ℕ) (x : G) :
    u (a (positive f n) x) = b (positive g n) (u x) := by
  let T := compatible a b u
  let p : PowerSeries T := PowerSeries.mk fun j ↦
    ⟨(PowerSeries.coeff j f,PowerSeries.coeff j g),h j⟩
  let F : T →+* A := (RingHom.fst A B).comp T.subtype
  let S : T →+* B := (RingHom.snd A B).comp T.subtype
  have h₁ : PowerSeries.map F p = f := by
    apply PowerSeries.ext
    intro k
    rw [PowerSeries.coeff_map,show PowerSeries.coeff k p = _ from PowerSeries.coeff_mk _ _]
    rfl
  have h₂ : PowerSeries.map S p = g := by
    apply PowerSeries.ext
    intro k
    rw [PowerSeries.coeff_map,show PowerSeries.coeff k p = _ from PowerSeries.coeff_mk _ _]
    rfl
  have hp : PowerSeries.constantCoeff p = 1 := by
    apply Subtype.ext
    apply Prod.ext
    · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,show PowerSeries.coeff 0 p = _ from PowerSeries.coeff_mk _ _]
      exact (PowerSeries.coeff_zero_eq_constantCoeff_apply f).trans hf
    · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,show PowerSeries.coeff 0 p = _ from PowerSeries.coeff_mk _ _]
      exact (PowerSeries.coeff_zero_eq_constantCoeff_apply g).trans hg
  have z := (positive p n).property x
  change u (a (F (positive p n)) x) = b (S (positive p n)) (u x) at z
  simpa only [positive_map F p hp,positive_map S p hp,h₁,h₂] using z
end Intertwining

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowNewton
