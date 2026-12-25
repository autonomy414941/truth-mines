/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.MvPolynomial.Expand
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.NoetherNormalization

/-! # Finite changes of polynomial coordinates for normalization over imperfect fields -/
@[expose] public noncomputable section
open Algebra Function
namespace TruthMines.Core.Algebra.FiniteNormalization
open MvPolynomial
variable {k k' σ : Type*} [Field k] [Field k'] [Algebra k k']

/-- Enlarge the coefficient field and send each old independent coordinate to
the q-th power of the corresponding independent coordinate. -/
noncomputable def polynomialRootCover (q : ℕ) : MvPolynomial σ k →+* MvPolynomial σ k' :=
  ((MvPolynomial.expand q (σ := σ) (R := k')).toRingHom).comp (MvPolynomial.map (algebraMap k k'))

@[simp] theorem polynomialRootCover_C (q : ℕ) (a : k) :
    polynomialRootCover (σ := σ) (k' := k') q (MvPolynomial.C a) = MvPolynomial.C (algebraMap k k' a) := by
  simp [polynomialRootCover]

@[simp] theorem polynomialRootCover_X (q : ℕ) (i : σ) :
    polynomialRootCover (k := k) (k' := k') q (MvPolynomial.X i) = MvPolynomial.X i ^ q := by
  simp [polynomialRootCover]

theorem polynomialRootCover_injective {q : ℕ} (hq : 0 < q) :
    Injective (polynomialRootCover (σ := σ) (k := k) (k' := k') q) :=
  (MvPolynomial.expand_injective hq).comp (MvPolynomial.map_injective _ (algebraMap k k').injective)

/-- Despite the coefficient field being arbitrary, a finite change of constants
and finitely many root coordinates give a finite ring morphism. -/
theorem polynomialRootCover_finite [FiniteDimensional k k'] [Finite σ] {q : ℕ} (hq : 0 < q) :
    (polynomialRootCover (σ := σ) (k := k) (k' := k') q).Finite := by
  let R := MvPolynomial σ k
  let B := MvPolynomial σ k'
  let f := polynomialRootCover (σ := σ) (k := k) (k' := k') q
  letI : Algebra R B := f.toAlgebra
  letI : IsScalarTower k R B := IsScalarTower.of_algebraMap_eq (fun x ↦ by
    change MvPolynomial.C (algebraMap k k' x) = f (MvPolynomial.C x)
    exact (polynomialRootCover_C q x).symm)
  haveI : Algebra.FiniteType k B := (inferInstance : Algebra.FiniteType k k').trans (inferInstance : Algebra.FiniteType k' B)
  haveI : Algebra.FiniteType R B := Algebra.FiniteType.of_restrictScalars_finiteType k R B
  have hc (b : k') : IsIntegral R (MvPolynomial.C b : B) := by
    apply IsIntegral.tower_top (R := k)
    exact (IsIntegral.of_finite k b).map (IsScalarTower.toAlgHom k k' B)
  have hx (i : σ) : IsIntegral R (MvPolynomial.X i : B) := by
    apply IsIntegral.of_pow hq
    rw [←polynomialRootCover_X (k := k) (k' := k') q i]
    exact isIntegral_algebraMap
  have hi : Algebra.IsIntegral R B := ⟨fun a ↦ by
    induction a using MvPolynomial.induction_on with
    | C b => exact hc b
    | add a b ha hb => exact ha.add hb
    | mul_X a i ha => exact ha.mul (hx i)⟩
  exact Algebra.finite_iff_isIntegral_and_finiteType.mpr ⟨hi,inferInstance⟩

/-- Taking roots of the finitely many coefficients suffices to take a root of
the whole image polynomial; each independent variable has already been dilated. -/
theorem polynomialRootCover_has_root (p e : ℕ) [ExpChar k' p] (f : MvPolynomial σ k)
    (h : ∀ d, ∃ b : k', b^(p^e) = algebraMap k k' (f.coeff d)) :
    ∃ g : MvPolynomial σ k', g^(p^e) = polynomialRootCover (k' := k') (p^e) f := by
  classical
  choose r hr using h
  let g := ∑ d ∈ f.support, MvPolynomial.monomial d (r d)
  refine ⟨g,?_⟩
  change iterateFrobenius (MvPolynomial σ k') p e g = _
  conv_rhs => rw [f.as_sum,map_sum]
  rw [show iterateFrobenius (MvPolynomial σ k') p e g =
    ∑ d ∈ f.support,iterateFrobenius (MvPolynomial σ k') p e (MvPolynomial.monomial d (r d))
    from map_sum _ _ _]
  apply Finset.sum_congr rfl
  intro i hi
  simp [iterateFrobenius_def,MvPolynomial.monomial_pow,hr,polynomialRootCover]

end TruthMines.Core.Algebra.FiniteNormalization
