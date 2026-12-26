/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Normal.Basic
public import TruthMines.Core.NumberTheory.Arith.Galois

/-!
# Galois extensions of the constant field of a rational function field

The coefficient extension is the actual fraction-ring extension on
Mathlib's rational function fields. Its Galois action fixes the
indeterminate and changes every coefficient, including for infinite
algebraic constant extensions.
-/

@[expose] public noncomputable section

open Polynomial IntermediateField
open scoped RatFunc
open TruthMines.Core.NumberTheory.Transcendence
open scoped nonZeroDivisors Topology
open Filter
attribute [local instance] Polynomial.algebra

namespace TruthMines.Core.FieldTheory.RationalFunction

universe u v w
variable {K : Type u} {L : Type v} {M : Type w}
variable [Field K] [Field L] [Field M]

theorem mapNonzero (f : K →+* L) :
    K[X]⁰ ≤ L[X]⁰.comap (Polynomial.mapRingHom f) := by
  intro p hp
  exact mem_nonZeroDivisors_iff_ne_zero.mpr
    ((Polynomial.map_ne_zero_iff f.injective).2 (nonZeroDivisors.ne_zero hp))

/-- Change the coefficients of the actual rational function. -/
def coefficientMap (f : K →+* L) : RatFunc K →+* RatFunc L :=
  RatFunc.mapRingHom (Polynomial.mapRingHom f) (mapNonzero f)

@[simp] theorem coefficientMap_polynomial (f : K →+* L) (p : K[X]) :
    coefficientMap f (algebraMap K[X] (RatFunc K) p) =
      algebraMap L[X] (RatFunc L) (p.map f) := by
  rw [← div_one (algebraMap K[X] (RatFunc K) p)]
  change RatFunc.map (Polynomial.mapRingHom f) (mapNonzero f) (algebraMap K[X] (RatFunc K) p / 1) = _
  rw [← map_one (algebraMap K[X] (RatFunc K)), RatFunc.map_apply_div]
  simp

@[simp] theorem coefficientMap_const (f : K →+* L) (x : K) :
    coefficientMap f (algebraMap K (RatFunc K) x) = algebraMap L (RatFunc L) (f x) := by
  rw [IsScalarTower.algebraMap_apply K K[X] (RatFunc K),
    IsScalarTower.algebraMap_apply L L[X] (RatFunc L)]
  simp only [Polynomial.algebraMap_eq, coefficientMap_polynomial, Polynomial.map_C]

@[simp] theorem coefficientMap_id :
    coefficientMap (RingHom.id K) = RingHom.id (RatFunc K) := by
  ext x
  induction x using RatFunc.induction_on with
  | f p q hq => simp

theorem coefficientMap_comp (f : K →+* L) (g : L →+* M) :
    coefficientMap (g.comp f) = (coefficientMap g).comp (coefficientMap f) := by
  ext x
  induction x using RatFunc.induction_on with
  | f p q hq => simp [Polynomial.map_map]

variable [Algebra K L]

theorem constant_algebraMap_eq :
    algebraMap (RatFunc K) (RatFunc L) = coefficientMap (algebraMap K L) := by
  apply RingHom.ext
  intro x
  induction x using RatFunc.induction_on with
  | f p q hq =>
    simp only [map_div₀, coefficientMap_polynomial, ← IsScalarTower.algebraMap_apply K[X] (RatFunc K),
      IsScalarTower.algebraMap_apply K[X] L[X] (RatFunc L)]
    rfl

private theorem constant_adjoin_top :
    IntermediateField.adjoin (RatFunc K) (Set.range (algebraMap L (RatFunc L))) = ⊤ := by
  let E := IntermediateField.adjoin (RatFunc K) (Set.range (algebraMap L (RatFunc L)))
  apply top_unique
  intro x hx
  have hpol (p : L[X]) : algebraMap L[X] (RatFunc L) p ∈ E := by
    induction p using Polynomial.induction_on with
    | C a =>
      rw [Polynomial.C_eq_algebraMap, ← IsScalarTower.algebraMap_apply L L[X] (RatFunc L)]
      exact subset_adjoin _ _ ⟨a,rfl⟩
    | add p q hp hq => simpa only [map_add] using E.add_mem hp hq
    | monomial n a ha =>
      have hX : algebraMap L[X] (RatFunc L) X ∈ E := by
        have h := E.algebraMap_mem (algebraMap K[X] (RatFunc K) X)
        rwa [constant_algebraMap_eq, coefficientMap_polynomial, Polynomial.map_X] at h
      rw [pow_succ, ← mul_assoc, map_mul]
      exact E.mul_mem ha hX
  induction x using RatFunc.induction_on with
  | f p q hq => exact E.div_mem (hpol p) (hpol q)

private theorem constant_root (x : L) :
    aeval (algebraMap L (RatFunc L) x)
      ((minpoly K x).map (algebraMap K (RatFunc K))) = 0 := by
  rw [← aeval_eq_aeval_map (IsScalarTower.algebraMap_eq K (RatFunc K) (RatFunc L)).symm]
  let f : L →ₐ[K] RatFunc L := IsScalarTower.toAlgHom K L (RatFunc L)
  change aeval (f x) (minpoly K x) = 0
  rw [aeval_algHom, AlgHom.comp_apply, minpoly.aeval, map_zero]

/-- A Galois constant extension stays Galois after adjoining a transcendental. -/
theorem constant_isGalois [IsGalois K L] : IsGalois (RatFunc K) (RatFunc L) := by
  let F := RatFunc K
  let T := RatFunc L
  have hs (x : L) : IsSeparable F (algebraMap L T x) :=
    (Polynomial.Separable.map (f := algebraMap K F) (Algebra.IsSeparable.isSeparable K x)).of_dvd
      (minpoly.dvd F _ (constant_root x))
  have hsep : Algebra.IsSeparable F T := by
    rw [← isSeparable_top, ← constant_adjoin_top (K := K) (L := L),
      isSeparable_adjoin_iff_isSeparable]
    rintro _ ⟨x,rfl⟩
    exact hs x
  let := hsep
  have hnormal : Normal F T := by
    refine { splits' := fun y => ?_ }
    apply IntermediateField.splits_of_mem_adjoin (F := F) (K := T) (L := T) (S := Set.range (algebraMap L T))
    · rintro _ ⟨x,rfl⟩
      refine ⟨(hs x).isIntegral, ?_⟩
      apply Polynomial.Splits.of_dvd
        (g := ((minpoly K x).map (algebraMap K F)).map (algebraMap F T))
      · rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq K F T,
          IsScalarTower.algebraMap_eq K L T, ← Polynomial.map_map]
        exact (Normal.splits (inferInstance : Normal K L) x).map (algebraMap L T)
      · exact map_ne_zero (map_ne_zero (minpoly.ne_zero (Algebra.IsIntegral.isIntegral x)))
      · exact Polynomial.map_dvd _ (minpoly.dvd F _ (constant_root x))
    · rw [constant_adjoin_top]
      trivial
  exact {}


/-- Coefficient transport extends to an actual automorphism over the
base rational function field, not just over the base constant field. -/
def extendConstantAut (g : Gal(L/K)) : Gal(RatFunc L/RatFunc K) where
  __ := coefficientMap g.toRingEquiv.toRingHom
  invFun := coefficientMap g.symm.toRingEquiv.toRingHom
  left_inv x := by
    have h : g.symm.toRingEquiv.toRingHom.comp g.toRingEquiv.toRingHom = RingHom.id L := by
      ext y
      exact g.symm_apply_apply y
    change coefficientMap g.symm.toRingEquiv.toRingHom (coefficientMap g.toRingEquiv.toRingHom x) = x
    rw [← RingHom.comp_apply, ← coefficientMap_comp, h, coefficientMap_id]
    rfl
  right_inv x := by
    have h : g.toRingEquiv.toRingHom.comp g.symm.toRingEquiv.toRingHom = RingHom.id L := by
      ext y
      exact g.apply_symm_apply y
    change coefficientMap g.toRingEquiv.toRingHom (coefficientMap g.symm.toRingEquiv.toRingHom x) = x
    rw [← RingHom.comp_apply, ← coefficientMap_comp, h, coefficientMap_id]
    rfl
  commutes' x := by
    change coefficientMap g.toRingEquiv.toRingHom (algebraMap (RatFunc K) (RatFunc L) x) =
      algebraMap (RatFunc K) (RatFunc L) x
    rw [constant_algebraMap_eq, ← RingHom.comp_apply, ← coefficientMap_comp]
    have h : g.toRingEquiv.toRingHom.comp (algebraMap K L) = algebraMap K L :=
      RingHom.ext fun y => g.commutes y
    rw [h]

@[simp] theorem extendConstantAut_polynomial (g : Gal(L/K)) (p : L[X]) :
    extendConstantAut g (algebraMap L[X] (RatFunc L) p) =
      algebraMap L[X] (RatFunc L) (p.map g.toRingEquiv.toRingHom) :=
  coefficientMap_polynomial _ _

@[simp] theorem extendConstantAut_const (g : Gal(L/K)) (x : L) :
    extendConstantAut g (algebraMap L (RatFunc L) x) = algebraMap L (RatFunc L) (g x) :=
  coefficientMap_const _ _

@[simp] theorem extendConstantAut_X (g : Gal(L/K)) :
    extendConstantAut g RatFunc.X = RatFunc.X := by
  rw [← RatFunc.algebraMap_X, extendConstantAut_polynomial, Polynomial.map_X]

/-- Restriction to the constant field of a Galois rational function
automorphism. -/
def restrictConstantAut [Normal K L] (g : Gal(RatFunc L/RatFunc K)) : Gal(L/K) :=
  (g.restrictScalars K).restrictNormal L

theorem restrictConstantAut_apply [Normal K L] (g : Gal(RatFunc L/RatFunc K)) (x : L) :
    algebraMap L (RatFunc L) (restrictConstantAut g x) = g (algebraMap L (RatFunc L) x) :=
  AlgEquiv.restrictNormal_commutes (g.restrictScalars K) L x

/-- The actual Galois groups agree, without any finite-degree hypothesis. -/
def constantGaloisEquiv [Normal K L] : Gal(L/K) ≃* Gal(RatFunc L/RatFunc K) where
  toFun := extendConstantAut
  invFun := restrictConstantAut
  left_inv g := by
    ext x
    apply (algebraMap L (RatFunc L)).injective
    rw [restrictConstantAut_apply, extendConstantAut_const]
  right_inv g := by
    ext x
    have hpol (p : L[X]) : extendConstantAut (restrictConstantAut g)
        (algebraMap L[X] (RatFunc L) p) = g (algebraMap L[X] (RatFunc L) p) := by
      induction p using Polynomial.induction_on with
      | C a =>
        rw [Polynomial.C_eq_algebraMap, ← IsScalarTower.algebraMap_apply L L[X] (RatFunc L),
          extendConstantAut_const, restrictConstantAut_apply]
      | add p q hp hq => simp only [map_add, hp, hq]
      | monomial n a ih =>
        have hX : extendConstantAut (restrictConstantAut g) (algebraMap L[X] (RatFunc L) X) =
            g (algebraMap L[X] (RatFunc L) X) := by
          have h := g.commutes (algebraMap K[X] (RatFunc K) X)
          rw [constant_algebraMap_eq, coefficientMap_polynomial, Polynomial.map_X] at h
          simpa only [extendConstantAut_polynomial, Polynomial.map_X] using h.symm
        simpa only [pow_succ, ← mul_assoc, map_mul] using congrArg₂ (· * ·) ih hX
    induction x using RatFunc.induction_on with
    | f p q hq => simp only [map_div₀, hpol]
  map_mul' g h := by
    ext x
    change coefficientMap (g * h).toRingEquiv.toRingHom x =
      coefficientMap g.toRingEquiv.toRingHom (coefficientMap h.toRingEquiv.toRingHom x)
    rw [← RingHom.comp_apply, ← coefficientMap_comp]
    rfl

/-- The identification of the two actual Galois groups respects their
Krull topologies. -/
def constantGaloisHomeomorph [IsGalois K L] :
    Gal(L/K) ≃ₜ* Gal(RatFunc L/RatFunc K) := by
  letI := constant_isGalois (K := K) (L := L)
  refine ⟨constantGaloisEquiv, ?_, ?_⟩
  · change Continuous (extendConstantAut (K := K) (L := L))
    apply continuous_krull_iff.mpr
    intro x _ g
    have hpol (p : L[X]) : ∀ᶠ h : Gal(L/K) in 𝓝 g,
        extendConstantAut h (algebraMap L[X] (RatFunc L) p) =
          extendConstantAut g (algebraMap L[X] (RatFunc L) p) := by
      induction p using Polynomial.induction_on with
      | C a =>
        filter_upwards [eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic (R := K) a) g]
          with h hh
        simp only [Polynomial.C_eq_algebraMap, ← IsScalarTower.algebraMap_apply L L[X] (RatFunc L),
          extendConstantAut_const, hh]
      | add p q hp hq =>
        filter_upwards [hp,hq] with h h1 h2
        simp only [map_add, h1,h2]
      | monomial n a ih =>
        filter_upwards [ih] with h hh
        have hX : extendConstantAut h (algebraMap L[X] (RatFunc L) X) =
            extendConstantAut g (algebraMap L[X] (RatFunc L) X) := by simp [RatFunc.algebraMap_X]
        simpa only [pow_succ, ← mul_assoc, map_mul] using congrArg₂ (· * ·) hh hX
    induction x using RatFunc.induction_on with
    | f p q hq =>
      filter_upwards [hpol p,hpol q] with h h1 h2
      simp only [map_div₀,h1,h2]
  · change Continuous (restrictConstantAut (K := K) (L := L))
    apply continuous_krull_iff.mpr
    intro x _ g
    filter_upwards [eventually_krull_apply_eq
      (Algebra.IsAlgebraic.isAlgebraic (R := RatFunc K) (algebraMap L (RatFunc L) x)) g] with h hh
    apply (algebraMap L (RatFunc L)).injective
    simpa only [restrictConstantAut_apply] using hh

end TruthMines.Core.FieldTheory.RationalFunction
