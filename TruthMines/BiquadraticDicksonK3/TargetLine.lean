module

public import TruthMines.BiquadraticDicksonK3.TopLine
public import TruthMines.BiquadraticDicksonK3.Pair
public import TruthMines.BiquadraticDicksonK3.Degree

/-!
# The differential on the target

The form on the plane is also nonzero and spans the relative top
exterior power. This identifies the forms on which the trace of the
finite map is computed.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BiquadraticDicksonK3

open Polynomial

variable {K L : Type*} [Field K] [Field L] [CharZero K]

private theorem extend_simple (f : K[X]) [Fact (Irreducible f)] [Fact f.Monic]
    (D : Tangent K) :
    ∃ E : Tangent (AdjoinRoot f), ∀ u, E (AdjoinRoot.of f u) = AdjoinRoot.of f (D u) := by
  let _ : Differential K := ⟨D⟩
  exact ⟨Differential.deriv, fun u => DifferentialAlgebra.deriv_algebraMap (B := AdjoinRoot f) u⟩

omit [CharZero K] in
theorem Independent.adjoinRoot {i : K →+* L} {x y : L} (h : Independent i x y)
    [CharZero L] (f : L[X]) [Fact (Irreducible f)] [Fact f.Monic] :
    Independent ((AdjoinRoot.of f).comp i) (AdjoinRoot.of f x) (AdjoinRoot.of f y) := by
  obtain ⟨D, E, d, e, ne⟩ := h
  obtain ⟨P, hp⟩ := extend_simple f D
  obtain ⟨Q, hq⟩ := extend_simple f E
  refine ⟨P, Q, fun c => ?_, fun c => ?_, ?_⟩
  · rw [RingHom.comp_apply, hp, d c, map_zero]
  · rw [RingHom.comp_apply, hq, e c, map_zero]
  · rw [wedge, hp, hp, hq, hq, ← map_mul, ← map_mul, ← map_sub]
    simpa only [wedge, map_zero] using (AdjoinRoot.of f).injective.ne ne

theorem Kills.of_finite {i : K →+* L} {D : Tangent L} (h : Kills i D)
    (hd : 0 < fieldDegree i) (x : L) : D x = 0 := by
  let _ := i.toAlgebra
  let _ : Module.Finite K L := Module.finite_of_finrank_pos hd
  by_contra hx
  exact h.transcendental hx (Algebra.IsAlgebraic.isAlgebraic x)

namespace Plane

variable (b c : K)

instance : CharZero (Plane b c) := by
  constructor
  intro n m h
  apply Nat.cast_injective (R := K)
  apply (ground b c).injective
  rwa [map_natCast, map_natCast]

def omega : TwoForm (ground b c) := volume (ground b c) (X b c) (r b c) (w b c)

theorem independent : Independent (ground b c) (X b c) (r b c) := by
  have _ : Fact (doublePolynomial b c).Monic :=
    ⟨monic_X_pow_sub_C _ (by decide)⟩
  exact Base.independent.adjoinRoot (doublePolynomial b c)

theorem omega_ne (hw : w b c ≠ 0) : omega b c ≠ 0 := by
  obtain ⟨D, E, d, e, ne⟩ := (independent b c).swap
  exact volume_ne d e (div_ne_zero ne hw)

theorem determined (D : Tangent (Plane b c)) (h : Kills (ground b c) D)
    (dx : D (X b c) = 0) (dr : D (r b c) = 0) : ∀ u, D u = 0 := by
  have he : Kills (includeBase b c) D :=
    Base.generators ((closed_kernel D).pull (includeBase b c)) h dx dr
  apply he.of_finite
  rw [includeBase, fieldDegree_root, doublePolynomial, natDegree_X_pow_sub_C]
  decide

theorem omega_basis (hw : w b c ≠ 0) (v : TwoForm (ground b c)) :
    ∃! t : Plane b c, t • omega b c = v :=
  volume_line _ _ (determined b c) (omega_ne b c hw) v

end Plane


end TruthMines.BiquadraticDicksonK3
