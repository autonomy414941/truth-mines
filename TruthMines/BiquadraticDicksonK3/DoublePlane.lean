module

public import TruthMines.BiquadraticDicksonK3.Independent
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The field of the double plane

The inner rational variable is `X`, the outer one is `r`.
At `r = 0` the branch polynomial has a simple zero over `K(X)`,
for every choice of the two coefficients.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BiquadraticDicksonK3

open Polynomial

variable {K L : Type*} [Field K] [Field L]

theorem map_d4 (i : K →+* L) (x : K) : i (d4 x) = d4 (i x) := by
  simp [d4, map_ofNat]

theorem map_d5 (i : K →+* L) (x : K) : i (d5 x) = d5 (i x) := by
  simp [d5, map_ofNat]

theorem map_rhs (i : K →+* L) (b c x r : K) :
    i (rhs b c x r) = rhs (i b) (i c) (i x) (i r) := by
  simp [rhs, map_d4, map_d5, map_ofNat]

theorem d5_not_constant (c : K) :
    d5 (RatFunc.X : RatFunc K) ≠ RatFunc.C c := by
  intro h
  let f : K[X] := X ^ 5 - 5 * X ^ 3 + 5 * X - C c
  have e : f = 0 := by
    apply RatFunc.algebraMap_injective K
    simpa [f, RatFunc.algebraMap_X, d5, map_ofNat] using sub_eq_zero.mpr h
  have h₁ := congrArg (eval 1) e
  have h₀ := congrArg (eval 0) e
  simp [f] at h₀
  norm_num [f, h₀] at h₁

/-- The base of the double plane. -/
abbrev Base (K : Type*) [Field K] := RatFunc (RatFunc K)

namespace Base

def ground : K →+* Base K := RatFunc.C.comp RatFunc.C

def first : Base K := RatFunc.C RatFunc.X

def second : Base K := RatFunc.X

end Base

def doublePolynomial (b c : K) : (Base K)[X] :=
  X ^ 2 - C (rhs (Base.ground b) (Base.ground c) Base.first Base.second)

theorem double_irreducible (b c : K) : Irreducible (doublePolynomial b c) := by
  let f : (RatFunc K)[X] :=
    X * (C (d5 RatFunc.X) + C (RatFunc.C b) * ((X - 2) ^ 4 - 4 * (X - 2) ^ 2 + 2) +
      C (RatFunc.C c))
  have hf : (derivative f).eval 0 ≠ 0 := by
    simp only [f, derivative_mul, derivative_X, eval_add, eval_mul, eval_X, zero_mul,
      one_mul, add_zero, eval_C, eval_sub, eval_pow, eval_ofNat]
    intro he
    apply d5_not_constant (-(b * d4 (0 - 2) + c))
    simp only [map_neg, map_add, map_mul, map_d4, map_sub, map_zero, map_ofNat]
    rw [eq_neg_iff_add_eq_zero, ← add_assoc]
    exact he
  have h := simple_branch_irreducible (show 0 < 2 by decide) f 0 (by simp [f]) hf
  simpa [doublePolynomial, Base.ground, Base.first, Base.second, rhs, f,
    RatFunc.algebraMap_X, d4, map_d5, map_ofNat] using h

abbrev Plane (b c : K) := AdjoinRoot (doublePolynomial b c)

namespace Plane

variable (b c : K)

instance : Fact (Irreducible (doublePolynomial b c)) := ⟨double_irreducible b c⟩

def includeBase : Base K →+* Plane b c := AdjoinRoot.of (doublePolynomial b c)

def ground : K →+* Plane b c := (includeBase b c).comp Base.ground

def X : Plane b c := includeBase b c Base.first

def r : Plane b c := includeBase b c Base.second

def w : Plane b c := AdjoinRoot.root (doublePolynomial b c)

theorem equation :
    w b c ^ 2 = rhs (ground b c b) (ground b c c) (X b c) (r b c) := by
  have h := AdjoinRoot.eval₂_root (doublePolynomial b c)
  change (doublePolynomial b c).eval₂ (includeBase b c) (w b c) = 0 at h
  conv_lhs at h => arg 3; unfold doublePolynomial
  rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero, map_rhs] at h
  exact h

end Plane

/-- A rational map to the double plane, specified contravariantly. -/
structure PlaneMap (b c : K) (i : K →+* L) (x r w : L) where
  hom : Plane b c →+* L
  constants : ∀ k, hom (Plane.ground b c k) = i k
  first : hom (Plane.X b c) = x
  second : hom (Plane.r b c) = r
  root : hom (Plane.w b c) = w

theorem PlaneMap.exists_of_independent [CharZero K] {i : K →+* L} {x r w : L} {b c : K}
    (h : Independent i x r) (he : w ^ 2 = rhs (i b) (i c) x r) :
    Nonempty (PlaneMap b c i x r w) := by
  obtain ⟨j, k⟩ := h.embeddings
  obtain ⟨g⟩ := k
  have e : (doublePolynomial b c).eval₂ g.hom w = 0 := by
    rw [doublePolynomial, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, map_rhs, sub_eq_zero]
    simp only [Base.ground, RingHom.comp_apply, Base.first, Base.second, g.constants, j.constants,
      j.variable_eq, g.variable_eq, he]
  refine ⟨AdjoinRoot.lift g.hom w e, fun a => ?_, ?_, ?_, AdjoinRoot.lift_root e⟩
  · rw [Plane.ground, RingHom.comp_apply, Plane.includeBase, AdjoinRoot.lift_of, Base.ground,
      RingHom.comp_apply, g.constants, j.constants]
  · rw [Plane.X, Plane.includeBase, AdjoinRoot.lift_of, Base.first, g.constants, j.variable_eq]
  · rw [Plane.r, Plane.includeBase, AdjoinRoot.lift_of]
    exact g.variable_eq

namespace Parameters

variable [CharZero K] (p : Parameters K)

/-- The dominant rational map from the product. -/
def projection : PlaneMap p.b p.c p.const p.generic.X p.generic.r p.generic.w :=
  (PlaneMap.exists_of_independent p.independent (by
    simpa only [map_b, map_c] using p.generic.equation)).some

end Parameters


end TruthMines.BiquadraticDicksonK3
