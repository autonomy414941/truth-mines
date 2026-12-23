module

public import TruthMines.BiquadraticDicksonK3.Eisenstein
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The source function field

Work over an arbitrary field of characteristic zero. The first simple
extension is the function field of the first curve. Applying the same
construction for the second curve after base change gives the generic
point of their product.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BiquadraticDicksonK3

open Polynomial

variable {K : Type*} [Field K]

theorem map_branch {L : Type*} [Field L] (i : K →+* L) (t x : K) :
    i (branch t x) = branch (i t) (i x) := by
  simp [branch]

structure Mark (K : Type*) [Field K] where
  t : K
  t_ne : t ≠ 0
  one_t : 1 - t ≠ 0

namespace Mark

variable [CharZero K] (a : Mark K)

abbrev Model := AdjoinRoot (coverPolynomial a.t)

instance irreducible : Fact (Irreducible (coverPolynomial a.t)) :=
  ⟨cover_irreducible a.t a.one_t⟩

instance monic : Fact (coverPolynomial a.t).Monic :=
  ⟨monic_X_pow_sub_C _ (by decide)⟩

def i : RatFunc K →+* a.Model := AdjoinRoot.of (coverPolynomial a.t)

def coef : K →+* a.Model := a.i.comp RatFunc.C

instance : CharZero a.Model := by
  constructor
  intro n m h
  apply Nat.cast_injective (R := K)
  apply a.coef.injective
  rwa [map_natCast, map_natCast]

def x : a.Model := a.i RatFunc.X

def v : a.Model := AdjoinRoot.root (coverPolynomial a.t) / a.x

theorem x_ne : a.x ≠ 0 := by
  simpa [x] using a.i.injective.ne RatFunc.X_ne_zero

theorem x_pow_ne (c : K) {n : ℕ} (hn : 0 < n) : a.x ^ n ≠ a.coef c := by
  unfold x coef
  rw [RingHom.comp_apply, ← map_pow]
  intro h
  apply (RatFunc.transcendental_X (K := K)).pow hn
  rw [a.i.injective h, ← RatFunc.algebraMap_eq_C]
  exact (isIntegral_algebraMap (A := RatFunc K) (R := K) (x := c)).isAlgebraic

theorem v_pow : a.v ^ 10 = branch (a.coef a.t) a.x := by
  have h := AdjoinRoot.eval₂_root (coverPolynomial a.t)
  change (coverPolynomial a.t).eval₂ a.i (AdjoinRoot.root (coverPolynomial a.t)) = 0 at h
  conv_lhs at h => arg 3; rw [cover_eq]
  rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero, map_mul, map_pow,
    map_branch] at h
  rw [v, div_pow, h]
  change a.x ^ 10 * branch (a.coef a.t) a.x / a.x ^ 10 = _
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ a.x_ne)

theorem v_ne : a.v ≠ 0 := by
  have h₁ : a.x ^ 8 ≠ 1 := by simpa using a.x_pow_ne 1 (show 0 < 8 by decide)
  have h₂ := a.x_pow_ne a.t (show 0 < 8 by decide)
  have h : a.v ^ 10 * a.x ^ 8 = (a.x ^ 8 - 1) * (a.x ^ 8 - a.coef a.t) := by
    rw [a.v_pow, branch]
    field_simp [a.x_ne]
    ring
  intro hz
  apply mul_ne_zero (sub_ne_zero.mpr h₁) (sub_ne_zero.mpr h₂)
  rw [← h, hz]
  norm_num

end Mark

namespace Parameters

variable [CharZero K] (p : Parameters K)

def left : Mark K := ⟨p.t, p.t_ne, p.one_t⟩

def right : Mark p.left.Model :=
  ⟨p.left.coef p.u, by simpa using p.left.coef.injective.ne p.u_ne,
    by simpa using p.left.coef.injective.ne p.one_u⟩

abbrev Product := p.right.Model

def const : K →+* p.Product := p.right.coef.comp p.left.coef

/-- Coordinates at the generic point of the product of the two covers. -/
def generic : Source (p.map p.const) where
  x := p.right.coef p.left.x
  y := p.right.x
  v₁ := p.right.coef p.left.v
  v₂ := p.right.v
  x_ne := by simpa using p.right.coef.injective.ne p.left.x_ne
  y_ne := p.right.x_ne
  v₁_ne := by simpa using p.right.coef.injective.ne p.left.v_ne
  v₂_ne := p.right.v_ne
  first := by
    rw [← map_pow, p.left.v_pow, map_branch]
    rfl
  second := p.right.v_pow

end Parameters


end TruthMines.BiquadraticDicksonK3
