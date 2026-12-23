module

public import TruthMines.BiquadraticDicksonK3.Pullback
import Mathlib.Tactic.Ring

/-!
# Dominance from a nonzero Jacobian

A nonzero Jacobian in characteristic zero gives successive rational
function field embeddings. We use ring maps for all the coefficient
maps so that the two copies of the rational function field stay
distinct.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BiquadraticDicksonK3

open Polynomial

variable {K L : Type*} [Field K] [Field L]

theorem Kills.eval {i : K →+* L} {D : Tangent L} (h : Kills i D)
    (x : L) (f : K[X]) :
    D (f.eval₂ i x) = (derivative f).eval₂ i x * D x := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [eval₂_add, map_add, hf, hg, map_add, eval₂_add, add_mul]
  | monomial n k =>
    rw [← C_mul_X_pow_eq_monomial, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, D.leibniz, h,
      D.leibniz_pow, derivative_mul, derivative_C, zero_mul, zero_add, derivative_X_pow,
      eval₂_mul, eval₂_C, eval₂_mul, eval₂_pow, eval₂_X]
    simp [nsmul_eq_mul, mul_assoc]

theorem Kills.transcendental [CharZero K] [Algebra K L] {D : Tangent L}
    (h : Kills (algebraMap K L) D) {x : L} (hx : D x ≠ 0) :
    Transcendental K x := by
  intro ha
  have hmin := minpoly.aeval K x
  have hd := (minpoly.irreducible ha.isIntegral).separable.aeval_derivative_ne_zero hmin
  apply mul_ne_zero hd hx
  rw [aeval_def, ← h.eval, ← aeval_def, hmin, map_zero]

/-- An embedding of a rational function field over a specified coefficient map. -/
structure VariableMap (i : K →+* L) (x : L) where
  hom : RatFunc K →+* L
  constants : ∀ k, hom (RatFunc.C k) = i k
  variable_eq : hom RatFunc.X = x

namespace VariableMap

variable {i : K →+* L} {x : L}

theorem polynomial (j : VariableMap i x) (f : K[X]) :
    j.hom (algebraMap K[X] (RatFunc K) f) = f.eval₂ i x := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, hf, hg, eval₂_add]
  | monomial n k =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
      map_mul, map_pow, j.constants, j.variable_eq, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X]

theorem kills (j : VariableMap i x) {D : Tangent L} (h : Kills i D) (hx : D x = 0) :
    Kills j.hom D := by
  intro u
  induction u using RatFunc.induction_on with
  | f p q _ =>
    rw [map_div₀, j.polynomial, j.polynomial, D.leibniz_div, h.eval, h.eval, hx]
    simp

def ofTranscendental [Algebra K L] (ht : Transcendental K x) :
    VariableMap (algebraMap K L) x := by
  let g := (aeval x : K[X] →ₐ[K] L).toRingHom
  have hg : nonZeroDivisors K[X] ≤ Submonoid.comap g (nonZeroDivisors L) := by
    intro f hf
    exact mem_nonZeroDivisors_iff_ne_zero.mpr (fun e =>
      nonZeroDivisors.ne_zero hf (transcendental_iff.mp ht f e))
  refine ⟨RatFunc.liftRingHom g hg, fun k => ?_, ?_⟩
  · rw [RatFunc.liftRingHom_C]
    exact aeval_C _ _
  · rw [RatFunc.liftRingHom_X]
    exact aeval_X _

def ofDerivation [CharZero K] {D : Tangent L} (h : Kills i D) (hx : D x ≠ 0) :
    VariableMap i x := by
  let _ := i.toAlgebra
  exact ofTranscendental (K := K) (Kills.transcendental (K := K) h hx)

end VariableMap

/-- A pair detected by independent derivations relative to `i`. -/
def Independent (i : K →+* L) (x y : L) : Prop :=
  ∃ D E : Tangent L, Kills i D ∧ Kills i E ∧ wedge x y D E ≠ 0

namespace Independent

variable {i : K →+* L} {x y : L}

theorem swap (h : Independent i x y) : Independent i y x := by
  obtain ⟨D, E, hd, he, ne⟩ := h
  exact ⟨E, D, he, hd, by simpa only [wedge, mul_comm] using ne⟩

theorem first [CharZero K] (h : Independent i x y) :
    Nonempty (VariableMap i x) := by
  obtain ⟨D, E, hd, he, ne⟩ := h
  by_cases hx : D x = 0
  · have ex : E x ≠ 0 := by
      intro hz
      exact ne (by simp [wedge, hx, hz])
    exact ⟨.ofDerivation he ex⟩
  · exact ⟨.ofDerivation hd hx⟩

theorem over_first (h : Independent i x y) (j : VariableMap i x) :
    ∃ F : Tangent L, Kills j.hom F ∧ F y ≠ 0 := by
  obtain ⟨D, E, hd, he, ne⟩ := h
  let F := D x • E - E x • D
  have hf : Kills i F := by
    intro k
    simp [F, hd k, he k]
  have fx : F x = 0 := by simp [F, mul_comm]
  exact ⟨F, j.kills hf fx, by simpa [F, wedge] using ne⟩

theorem embeddings [CharZero K] (h : Independent i x y) :
    ∃ j : VariableMap i x, Nonempty (VariableMap j.hom y) := by
  obtain ⟨j⟩ := h.first
  obtain ⟨_, d, ne⟩ := h.over_first j
  exact ⟨j, .intro (.ofDerivation d ne)⟩

end Independent

theorem Parameters.independent [CharZero K] (p : Parameters K) :
    Independent p.const p.generic.X p.generic.r := by
  obtain ⟨D, E, d, e, _, ne⟩ := p.nonzero_form
  apply Independent.swap
  exact ⟨D, E, d, e, fun hz => ne (by rw [Source.form, hz, zero_div])⟩


end TruthMines.BiquadraticDicksonK3
