/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.RingTheory.Adjoin.Polynomial.Basic

/-!
# Coefficient actions on polynomial quotient algebras

These coefficient maps are shared by the existing Shintani polynomial norm
and the primary-module construction. The original automorphic module reexports these declarations under its
existing source API. The generic definitions now live in the algebra
namespace, below their automorphic applications.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Polynomial

namespace TruthMines.Core.Algebra.PolynomialCoefficient

section MonicAlgebras

variable {R S : Type*} [CommRing R] [CommRing S]

@[simp]
theorem adjoinRoot_map_mk (i : R →+* S) (f : R[X]) (g : S[X]) (h : g ∣ f.map i) (p : R[X]) :
    AdjoinRoot.map i f g h (AdjoinRoot.mk f p) = AdjoinRoot.mk g (p.map i) := by
  rw [AdjoinRoot.map, AdjoinRoot.lift_mk, ← Polynomial.eval₂_map,
    ← AdjoinRoot.algebraMap_eq, ← Polynomial.aeval_def, AdjoinRoot.aeval_eq]

/-- The canonical scalar map between monic polynomial algebras. -/
def monicScalarMap (i : R →+* S) (f : R[X]) : AdjoinRoot f →+* AdjoinRoot (f.map i) :=
  AdjoinRoot.map i f (f.map i) dvd_rfl

/-- Reduction to the monic representative commutes with scalar maps. -/
theorem monicScalarMap_repr (i : R →+* S) {f : R[X]} (hf : f.Monic) (x : AdjoinRoot f) :
    AdjoinRoot.modByMonicHom (hf.map i) (monicScalarMap i f x) =
      (AdjoinRoot.modByMonicHom hf x).map i := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [monicScalarMap, adjoinRoot_map_mk, AdjoinRoot.modByMonicHom_mk, AdjoinRoot.modByMonicHom_mk,
    Polynomial.map_modByMonic i hf]

/-- An automorphism fixing a defining polynomial acts on its coefficient algebra. -/
def monicCoefficientAut (σ : S ≃+* S) (p : S[X]) (hp : p.map σ.toRingHom = p) :
    AdjoinRoot p ≃+* AdjoinRoot p :=
  AdjoinRoot.mapRingEquiv σ p p (by
    change Associated (p.map σ.toRingHom) p
    exact hp.symm ▸ Associated.refl p)

@[simp]
theorem monicCoefficientAut_mk (σ : S ≃+* S) (p : S[X]) (hp : p.map σ.toRingHom = p) (q : S[X]) :
    monicCoefficientAut σ p hp (AdjoinRoot.mk p q) = AdjoinRoot.mk p (q.map σ.toRingHom) := by
  rw [monicCoefficientAut, AdjoinRoot.coe_mapRingEquiv, adjoinRoot_map_mk]
  rfl

@[simp]
theorem monicScalarMap_root (i : R →+* S) (f : R[X]) :
    monicScalarMap i f (AdjoinRoot.root f) = AdjoinRoot.root (f.map i) :=
  AdjoinRoot.map_root i f _ _

@[simp]
theorem monicCoefficientAut_of (σ : S ≃+* S) (p : S[X]) (hp : p.map σ.toRingHom = p)
    (a : S) : monicCoefficientAut σ p hp (AdjoinRoot.of p a) = AdjoinRoot.of p (σ a) := by
  rw [monicCoefficientAut, AdjoinRoot.coe_mapRingEquiv, AdjoinRoot.map_of]
  rfl

/-- Natural base change of the monic coefficient automorphisms. -/
theorem monicCoefficientAut_scalarMap (i : R →+* S) (σ : R ≃+* R) (τ : S ≃+* S)
    (f : R[X]) (hf : f.map σ.toRingHom = f)
    (hg : (f.map i).map τ.toRingHom = f.map i)
    (h : τ.toRingHom.comp i = i.comp σ.toRingHom) (x : AdjoinRoot f) :
    monicCoefficientAut τ (f.map i) hg (monicScalarMap i f x) =
      monicScalarMap i f (monicCoefficientAut σ f hf x) := by
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective x
  simp only [monicScalarMap, adjoinRoot_map_mk, monicCoefficientAut_mk, Polynomial.map_map, h]

theorem monicCoefficientAut_iterate_mk (σ : S ≃+* S) (p : S[X]) (hp : p.map σ.toRingHom = p)
    (r : ℕ) (q : S[X]) :
    (monicCoefficientAut σ p hp : AdjoinRoot p → AdjoinRoot p)^[r] (AdjoinRoot.mk p q) =
      AdjoinRoot.mk p (q.map (σ ^ r).toRingHom) := by
  induction r with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero]
    change _ = AdjoinRoot.mk p (q.map (RingHom.id S))
    rw [Polynomial.map_id]
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, monicCoefficientAut_mk, Polynomial.map_map, pow_succ']
    rfl

/-- If all base scalars are fixed, the defining polynomial is fixed too. -/
theorem map_monicBase_fixed (i : R →+* S) (σ : S ≃+* S)
    (h : ∀ a : R, σ (i a) = i a) (f : R[X]) : (f.map i).map σ.toRingHom = f.map i := by
  have hi : σ.toRingHom.comp i = i := RingHom.ext h
  rw [Polynomial.map_map, hi]

theorem monicCoefficientAut_apply_base (i : R →+* S) (σ : S ≃+* S)
    (h : ∀ a : R, σ (i a) = i a) (f : R[X]) (x : AdjoinRoot f) :
    monicCoefficientAut σ (f.map i) (map_monicBase_fixed i σ h f) (monicScalarMap i f x) =
      monicScalarMap i f x := by
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective x
  simp only [monicScalarMap, adjoinRoot_map_mk, monicCoefficientAut_mk]
  rw [map_monicBase_fixed i σ h]

/-- The induced automorphism on the units of the actual monic quotient. -/
def monicUnitAut (σ : S ≃+* S) (p : S[X]) (hp : p.map σ.toRingHom = p) :
    MulAut (AdjoinRoot p)ˣ :=
  Units.mapEquiv (monicCoefficientAut σ p hp).toMulEquiv

/-- The coefficient inclusion on monic quotient units. -/
def monicUnitMap (i : R →+* S) (f : R[X]) : (AdjoinRoot f)ˣ →* (AdjoinRoot (f.map i))ˣ :=
  Units.map (monicScalarMap i f).toMonoidHom

end MonicAlgebras

end TruthMines.Core.Algebra.PolynomialCoefficient
