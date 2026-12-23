module

public import TruthMines.Core.Geometry.Hodge.Semiregularity.Pair
public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Tactic.Abel

/-!
# Scalar extension of the curved algebra

The deformation coefficients are even. The differential, parity,
curvature and closed scalar traces are extended on the actual algebra
B ⊗[K] R. Commutativity is required only on the coefficient side.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.Geometry.Hodge.Semiregularity

open TensorProduct

variable {K R : Type*} [Field K] [Ring R] [Algebra K R]
  (B : Type*) [CommRing B] [Algebra K B]

/-- Extend a K-valued functional to a B-valued functional. -/
def extendedTrace (τ : R →ₗ[K] K) : B ⊗[K] R →ₗ[K] B :=
  (TensorProduct.rid K B).toLinearMap.comp (τ.lTensor B)

@[simp] theorem extendedTrace_tmul (τ : R →ₗ[K] K) (b : B) (x : R) :
    extendedTrace B τ (b ⊗ₜ[K] x) = τ x • b := by
  simp [extendedTrace]

/-- Extract a coefficient along a K-linear functional on B. -/
def extract (l : B →ₗ[K] K) : B ⊗[K] R →ₗ[K] R :=
  (TensorProduct.lid K R).toLinearMap.comp (l.rTensor R)

@[simp] theorem extract_tmul (l : B →ₗ[K] K) (b : B) (x : R) :
    extract B l (b ⊗ₜ[K] x) = l b • x := by
  simp [extract]

theorem extract_trace (τ : R →ₗ[K] K) (l : B →ₗ[K] K) (w : B ⊗[K] R) :
    τ (extract B l w) = l (extendedTrace B τ w) := by
  induction w using TensorProduct.inductionOn with

  | tmul a b => simp [mul_comm]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

namespace Pair

variable (P : Pair K R)

/-- Parity on the coefficient extension. -/
def signB : B ⊗[K] R →ₐ[K] B ⊗[K] R :=
  Algebra.TensorProduct.map (AlgHom.id K B) P.s

/-- Curvature of the extended differential. -/
def curvatureB : B ⊗[K] R := 1 ⊗ₜ[K] P.F

@[simp] theorem signB_tmul (b : B) (x : R) :
    P.signB B (b ⊗ₜ[K] x) = b ⊗ₜ[K] P.s x := rfl

theorem extract_diff (l : B →ₗ[K] K) (w : B ⊗[K] R) :
    P.D (extract B l w) = extract B l (P.D.lTensor B w) := by
  induction w using TensorProduct.inductionOn with

  | tmul a b => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

theorem extract_curve_mul (l : B →ₗ[K] K) (w : B ⊗[K] R) (k : ℕ) :
    P.F ^ k * extract B l w = extract B l (P.curvatureB B ^ k * w) := by
  have h : P.curvatureB B ^ k = 1 ⊗ₜ[K] (P.F ^ k) := by
    induction k with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ k ih => rw [pow_succ, ih, curvatureB, Algebra.TensorProduct.tmul_mul_tmul,
        one_mul, pow_succ]
  rw [h]
  induction w using TensorProduct.inductionOn with

  | tmul a b => rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, extract_tmul,
      extract_tmul, mul_smul_comm]
  | add x y hx hy => rw [map_add, mul_add, hx, hy, mul_add, map_add]

theorem leibnizB (x y : B ⊗[K] R) : P.D.lTensor B (x*y) =
    P.D.lTensor B x * y + P.signB B x * P.D.lTensor B y := by
  induction x using TensorProduct.inductionOn with

  | add x y hx hy => rw [add_mul, map_add, hx, hy, map_add, map_add, add_mul, add_mul,
      add_add_add_comm]
  | tmul a b =>
    induction y using TensorProduct.inductionOn with

    | add y z hy hz => rw [mul_add, map_add, hy, hz, map_add, mul_add, mul_add,
        add_add_add_comm]
    | tmul c e => simp [Algebra.TensorProduct.tmul_mul_tmul, P.diff_mul, tmul_add]

theorem curvedB :
    IsCurved (P.signB B).toRingHom (P.D.lTensor B).toAddMonoidHom (P.curvatureB B) where
  involutive x := by
    change P.signB B (P.signB B x) = x
    have h (z) : P.s (P.s z) = z := P.curved.involutive z
    induction x using TensorProduct.inductionOn <;> simp_all
  odd x := by
    change P.D.lTensor B (P.signB B x) = -P.signB B (P.D.lTensor B x)
    have h (z) : P.D (P.s z) = -P.s (P.D z) := P.curved.odd z
    induction x using TensorProduct.inductionOn with

    | tmul a b => simp [h, tmul_neg]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add, neg_add]
  leibniz := P.leibnizB B
  square x := by
    change P.D.lTensor B (P.D.lTensor B x) = _
    induction x using TensorProduct.inductionOn with

    | tmul a b => simp [curvatureB, Algebra.TensorProduct.tmul_mul_tmul, P.diff_square, tmul_sub]
    | add x y hx hy => rw [map_add, map_add, hx, hy, mul_add, add_mul, add_sub_add_comm]
  even := by
    change P.signB B (P.curvatureB B) = _
    rw [curvatureB, signB_tmul, P.sign_two P.curvature]
  bianchi := by
    change P.D.lTensor B (P.curvatureB B) = 0
    rw [curvatureB, LinearMap.lTensor_tmul, show P.D P.F = 0 from P.curved.bianchi, tmul_zero]

theorem traceB {τ : R →ₗ[K] K} (T : IsTrace P.s.toRingHom P.D.toAddMonoidHom τ.toAddMonoidHom) :
    IsTrace (P.signB B).toRingHom (P.D.lTensor B).toAddMonoidHom
      (extendedTrace B τ).toAddMonoidHom where
  cyclic x y := by
    change extendedTrace B τ (x*y) = extendedTrace B τ (y * P.signB B x)
    induction x using TensorProduct.inductionOn with

    | add x z hx hz => rw [add_mul, map_add, hx, hz, map_add, mul_add, map_add]
    | tmul a b =>
      induction y using TensorProduct.inductionOn with

      | add y z hy hz => rw [mul_add, map_add, hy, hz, add_mul, map_add]
      | tmul c e => rw [Algebra.TensorProduct.tmul_mul_tmul, signB_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, extendedTrace_tmul, extendedTrace_tmul,
          show τ (b*e) = τ (e * P.s b) from T.cyclic b e, mul_comm a c]
  closed x := by
    change extendedTrace B τ (P.D.lTensor B x) = 0
    induction x using TensorProduct.inductionOn with

    | tmul a b => rw [LinearMap.lTensor_tmul, extendedTrace_tmul,
        show τ (P.D b) = 0 from T.closed b, zero_smul]
    | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

end Pair
end TruthMines.Core.Geometry.Hodge.Semiregularity
