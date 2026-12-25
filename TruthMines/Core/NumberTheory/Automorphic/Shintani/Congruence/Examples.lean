module

public import TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence.PolynomialNorm
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-! A depth-two principal unit with degree two in residue characteristic two. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Polynomial
open TruthMines.Core.NumberTheory.Automorphic.Shintani

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence

private def p₄ : (ZMod 4)[X] := X ^ 2 + X + 1

private abbrev A₄ := AdjoinRoot p₄

private abbrev t₄ : A₄ := AdjoinRoot.root p₄

private theorem four_zero : (4 : A₄) = 0 := by
  have h : (4 : ZMod 4) = 0 := by decide
  rw [← map_ofNat (AdjoinRoot.of p₄), h, map_zero]

private theorem eval_p₄ (z : A₄) :
    p₄.eval₂ (AdjoinRoot.of p₄) z = z ^ 2 + z + 1 := by
  let ev : (ZMod 4)[X] →+* A₄ := Polynomial.eval₂RingHom (AdjoinRoot.of p₄) z
  change ev (X ^ 2 + X + 1) = _
  have hx : ev X = z := Polynomial.eval₂_X _ _
  rw [map_add, map_add, map_one, map_pow, hx]

private theorem t₄_poly : t₄ ^ 2 + t₄ + 1 = 0 := by
  rw [← eval_p₄]
  exact AdjoinRoot.eval₂_root p₄

private def reflect₄ : A₄ →+* A₄ :=
  AdjoinRoot.lift (AdjoinRoot.of p₄) (-1 - t₄) (by
    rw [eval_p₄]
    calc
      (-1 - t₄) ^ 2 + (-1 - t₄) + 1 = t₄ ^ 2 + t₄ + 1 := by ring
      _ = 0 := t₄_poly)

private theorem reflect₄_t : reflect₄ t₄ = -1 - t₄ := AdjoinRoot.lift_root _

private theorem reflect₄_involutive : Function.Involutive reflect₄ := by
  have h : reflect₄.comp reflect₄ = RingHom.id A₄ := by
    apply AdjoinRoot.ringHom_ext
    · ext a
      simp [reflect₄]
    · change reflect₄ (reflect₄ t₄) = t₄
      rw [reflect₄_t, map_sub, map_neg, map_one, reflect₄_t]
      ring
  exact fun a => DFunLike.congr_fun h a

private def frob₄ : A₄ ≃+* A₄ := RingEquiv.ofBijective reflect₄ reflect₄_involutive.bijective

private def u₄ : A₄ˣ :=
  ⟨1 + 2 * t₄, 1 + 2 * t₄, by
    calc
      (1 + 2 * t₄) * (1 + 2 * t₄) = 1 + 4 * (t₄ + t₄ ^ 2) := by ring
      _ = 1 := by rw [four_zero, zero_mul, add_zero], by
    calc
      (1 + 2 * t₄) * (1 + 2 * t₄) = 1 + 4 * (t₄ + t₄ ^ 2) := by ring
      _ = 1 := by rw [four_zero, zero_mul, add_zero]⟩

example : (twistedNorm (coeffUnitsAut frob₄) 2 u₄).val = (-1 : A₄) := by
  have hval : ((coeffUnitsAut frob₄) u₄).val = 1 + 2 * (-1 - t₄) := by
    change reflect₄ (1 + 2 * t₄) = _
    rw [map_add, map_mul, map_one, map_ofNat, reflect₄_t]
  rw [show twistedNorm (coeffUnitsAut frob₄) 2 u₄ = u₄ * (coeffUnitsAut frob₄) u₄ by
    simp [twistedNorm], Units.val_mul, hval]
  change (1 + 2 * t₄) * (1 + 2 * (-1 - t₄)) = -1
  calc
    (1 + 2 * t₄) * (1 + 2 * (-1 - t₄)) = -1 - 4 * (t₄ + t₄ ^ 2) := by ring
    _ = _ := by rw [four_zero, zero_mul, sub_zero]

end TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence
