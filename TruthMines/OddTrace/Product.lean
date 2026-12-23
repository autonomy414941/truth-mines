module

public import TruthMines.OddTrace.Coordinate
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic

/-!
# Irreducible correspondences on the product of the affine surfaces

A generic incident pair determines a prime of the tensor product of
the two coordinate rings over the constant field. The cycle at this
prime has multiplicity one. Both projections send its generic point
to the zero ideal in the corresponding coordinate ring.
-/

@[expose] public section


namespace TruthMines.OddTrace


noncomputable section

namespace Twist

namespace Graph

open Polynomial IntermediateField Branch AlgebraicGeometry
open scoped TensorProduct Classical

variable {k F L : Type*} [Field k] [Field F] [Field L]
  [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L]

abbrev ProductRing (P : k[X]) (σ τ : k) :=
  CoordinateRing P σ ⊗[k] CoordinateRing P τ

abbrev product (P : k[X]) (σ τ : k) := Spec (CommRingCat.of (ProductRing P σ τ))

def left (P : k[X]) (σ τ : k) : CoordinateRing P σ →ₐ[k] ProductRing P σ τ :=
  Algebra.TensorProduct.includeLeft

def right (P : k[X]) (σ τ : k) : CoordinateRing P τ →ₐ[k] ProductRing P σ τ :=
  Algebra.TensorProduct.includeRight

variable {P : k[X]} {σ τ : k} {s : F}
  (a : Point P σ s L) (b : Point P τ s L)

def pair : ProductRing P σ τ →ₐ[k] L :=
  Algebra.TensorProduct.lift (value a) (value b) (fun _ _ => Commute.all _ _)

@[simp] theorem pair_tmul (x : CoordinateRing P σ) (y : CoordinateRing P τ) :
    pair a b (x ⊗ₜ[k] y) = value a x * value b y := rfl

@[simp] theorem pair_left (x : CoordinateRing P σ) :
    pair a b (left P σ τ x) = value a x := by
  rw [left,Algebra.TensorProduct.includeLeft_apply,pair_tmul,map_one,mul_one]

@[simp] theorem pair_right (y : CoordinateRing P τ) :
    pair a b (right P σ τ y) = value b y := by
  rw [right,Algebra.TensorProduct.includeRight_apply,pair_tmul,map_one,one_mul]

def prime : PrimeSpectrum (ProductRing P σ τ) :=
  ⟨RingHom.ker (pair a b),RingHom.ker_isPrime _⟩

def genericPoint : product P σ τ := prime a b

def cycle : AlgebraicCycle (product P σ τ) ℤ :=
  Function.locallyFinsuppWithin.single (genericPoint a b) 1

theorem multiplicity : cycle a b (genericPoint a b) = 1 := by simp [cycle]

theorem nonzero : cycle a b ≠ 0 := by
  intro e
  have h := multiplicity a b
  rw [e] at h
  exact zero_ne_one (α := ℤ) h

theorem first [CharZero F] (ht : Transcendental k s)
    (hs : σ^2 = 1) (hg : (aeval s P)^2 ≠ 4) (hx : Transcendental F a.x) :
    (PrimeSpectrum.comap (left P σ τ).toRingHom (prime a b)).asIdeal = ⊥ := by
  ext z
  change pair a b (left P σ τ z) = 0 ↔ z = 0
  rw [pair_left]
  exact ⟨fun e => injective ht hs hg a hx (e.trans (map_zero _).symm),by rintro rfl; exact map_zero _⟩

theorem second [CharZero F] (ht : Transcendental k s)
    (hu : τ^2 = 1) (hg : (aeval s P)^2 ≠ 4) (hy : Transcendental F b.x) :
    (PrimeSpectrum.comap (right P σ τ).toRingHom (prime a b)).asIdeal = ⊥ := by
  ext z
  change pair a b (right P σ τ z) = 0 ↔ z = 0
  rw [pair_right]
  exact ⟨fun e => injective ht hu hg b hy (e.trans (map_zero _).symm),by rintro rfl; exact map_zero _⟩

end Graph

end Twist

end

end TruthMines.OddTrace
