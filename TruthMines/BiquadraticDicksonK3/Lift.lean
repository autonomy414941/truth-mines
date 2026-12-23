module

public import TruthMines.BiquadraticDicksonK3.Generators
public import TruthMines.BiquadraticDicksonK3.Independent
import Mathlib.Tactic.FieldSimp

/-!
# Lifting coordinate substitutions to the covering fields

The first and second coordinates need independent differentials.
The cyclic coordinates impose exactly the two defining equations.
This gives genuine endomorphisms of the product field for all of the
rotations used below.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BiquadraticDicksonK3

open Polynomial

variable {K L : Type*} [Field K] [Field L]

theorem closed_kernel (D : Tangent L) : FieldClosed (fun x => D x = 0) := by
  refine ⟨D.map_one_eq_zero, ?_, ?_, ?_⟩ <;>
    intro a b ha hb <;> simp [D.leibniz, D.leibniz_div, ha, hb]

variable [CharZero K]

structure CurveMap (a : Mark K) (i : K →+* L) (x v : L) where
  hom : a.Model →+* L
  constants : ∀ c, hom (a.coef c) = i c
  first : hom a.x = x
  second : hom a.v = v

namespace CurveMap

variable {a : Mark K} {i : K →+* L} {x v : L}

def lift (j : VariableMap i x) (hx : x ≠ 0) (hv : v ^ 10 = branch (i a.t) x) :
    CurveMap a i x v := by
  have e : (coverPolynomial a.t).eval₂ j.hom (x * v) = 0 := by
    rw [cover_eq, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, map_mul, map_pow, map_branch,
      j.constants, j.variable_eq, mul_pow, hv, sub_self]
  refine ⟨AdjoinRoot.lift j.hom (x * v) e, fun c => ?_, ?_, ?_⟩
  · rw [Mark.coef, RingHom.comp_apply, Mark.i, AdjoinRoot.lift_of, j.constants]
  · rw [Mark.x, Mark.i, AdjoinRoot.lift_of, j.variable_eq]
  · rw [Mark.v, map_div₀, AdjoinRoot.lift_root, Mark.x, Mark.i, AdjoinRoot.lift_of,
      j.variable_eq, mul_div_cancel_left₀ _ hx]

theorem kills (j : CurveMap a i x v) {D : Tangent L}
    (h : Kills i D) (hx : D x = 0) (hv : D v = 0) : Kills j.hom D := by
  apply a.generators ((closed_kernel D).pull j.hom)
  · intro k
    rw [j.constants]
    exact h k
  · rw [j.first, hx]
  · rw [j.second, hv]

end CurveMap

structure ProductMap (p : Parameters K) (i : K →+* L) (P : Source (p.map i)) where
  hom : p.Product →+* L
  constants : ∀ c, hom (p.const c) = i c
  x : hom p.generic.x = P.x
  y : hom p.generic.y = P.y
  v₁ : hom p.generic.v₁ = P.v₁
  v₂ : hom p.generic.v₂ = P.v₂

namespace ProductMap

variable [CharZero L] {p : Parameters K} {i : K →+* L} {P : Source (p.map i)}

theorem exists_of_independent (h : Independent i P.x P.y) :
    Nonempty (ProductMap p i P) := by
  obtain ⟨j⟩ := h.first
  obtain ⟨D, hd, dy⟩ := h.over_first j
  have d : Kills i D := fun k => by rw [← j.constants]; exact hd _
  have dx : D P.x = 0 := by rw [← j.variable_eq]; exact hd _
  have dv : D P.v₁ = 0 := by
    have e := log_cover D P.x_ne P.v₁_ne P.first (d p.t)
    simpa [logD, dx, P.v₁_ne] using e
  let m : CurveMap p.left i P.x P.v₁ := CurveMap.lift j P.x_ne P.first
  let k := VariableMap.ofDerivation (m.kills d dx dv) dy
  have e : P.v₂ ^ 10 = branch (m.hom p.right.t) P.y := by
    change P.v₂ ^ 10 = branch (m.hom (p.left.coef p.u)) P.y
    rw [m.constants]; exact P.second
  let n : CurveMap p.right m.hom P.y P.v₂ := CurveMap.lift k P.y_ne e
  exact ⟨n.hom, fun c => (n.constants _).trans (m.constants c),
    (n.constants _).trans m.first, n.first, (n.constants _).trans m.second, n.second⟩

end ProductMap


end TruthMines.BiquadraticDicksonK3
