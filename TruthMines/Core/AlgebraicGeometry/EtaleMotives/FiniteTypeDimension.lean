/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.HypersurfaceTranscendenceDegree
public import Mathlib.RingTheory.NoetherNormalization
public import Mathlib.RingTheory.IntegralClosure.GoingDown
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-! # Transcendence degree under specialization on an affine variety
Noether normalization and going-down over the normal polynomial base
reduce immediate specializations to genuine prime hypersurfaces.
-/

@[expose] public noncomputable section
open Function Set MvPolynomial Cardinal Algebra

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

universe u
variable (K : Type u) [Field K]

theorem trdeg_eq_of_integral_injection {R S : Type u} [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] [Algebra K R] [Algebra K S] (f : R →ₐ[K] S)
    (hi : Injective f) (hf : f.IsIntegral) : trdeg K S = trdeg K R := by
  algebraize [f.toRingHom]
  have : IsScalarTower K R S := .of_algebraMap_eq' f.comp_algebraMap.symm
  have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).2 hi
  have : Algebra.IsIntegral R S := ⟨hf⟩
  simpa [trdeg_eq_zero (R := R) (A := S)] using
    (trdeg_add_eq K R (A := S)).symm

private theorem quotientTrdeg_normalization {R S : Type u} [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] [Algebra K R] [Algebra K S] (f : R →ₐ[K] S)
    (hf : f.IsIntegral) (P : Ideal S) [P.IsPrime] :
    trdeg K (S ⧸ P) = trdeg K (R ⧸ P.comap f.toRingHom) := by
  let F := Ideal.quotientMapₐ P f (le_refl (P.comap f.toRingHom))
  exact trdeg_eq_of_integral_injection K F Ideal.quotientMap_injective
    (RingHom.IsIntegral.quotient f.toRingHom hf)

/-- A proper specialization out of the generic point of an affine integral
variety strictly lowers the transcendence degree. -/
theorem trdeg_prime_quotient_lt {A : Type u} [CommRing A] [IsDomain A] [Algebra K A]
    [Algebra.FiniteType K A] (P : Ideal A) [P.IsPrime] (hP : P ≠ ⊥) :
    trdeg K (A ⧸ P) < trdeg K A := by
  obtain ⟨n,g,hi,hg⟩ := exists_integral_inj_algHom_of_fg K A
  rw [trdeg_eq_of_integral_injection K g hi hg, quotientTrdeg_normalization K g hg P]
  have hQ : P.comap g.toRingHom ≠ ⊥ := by
    algebraize [g.toRingHom]
    have : Algebra.IsIntegral (MvPolynomial (Fin n) K) A := ⟨hg⟩
    exact fun h => hP (Ideal.eq_bot_of_under_eq_bot h)
  simpa [MvPolynomial.trdeg_of_isDomain] using polynomial_prime_quotient_trdeg_lt K _ hQ

private theorem primeHeightOnePolynomial {n : ℕ} (P : Ideal (MvPolynomial (Fin n) K))
    [P.IsPrime] (hP : P.height = 1) :
    trdeg K (MvPolynomial (Fin n) K ⧸ P) + 1 = n := by
  have hne := P.ne_bot_of_height_eq_one hP
  cases n with
  | zero =>
    simpa using polynomial_prime_quotient_trdeg_lt K P hne
  | succ n =>
    obtain ⟨f,rfl⟩ := (UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hP).principal
    have hf : f.vars.Nonempty := by
      by_contra h
      have e := MvPolynomial.vars_eq_empty_iff_eq_C.mp (Finset.not_nonempty_iff_eq_empty.mp h)
      have h₀ : f.coeff 0 ≠ 0 := by
        intro hz
        have hzero : f = 0 := e.trans (by rw [hz,map_zero])
        exact hne (by rw [hzero]; simp)
      have hu : IsUnit f := e ▸ (isUnit_iff_ne_zero.mpr h₀).map MvPolynomial.C
      exact Ideal.IsPrime.ne_top' (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_span_singleton_self f) hu)
    rw [hypersurface_trdeg K f hf]
    simp

/-- Every height-one prime in an integral affine variety cuts the residue
transcendence degree by exactly one. Neither catenarity nor a dimension formula
is assumed on the variety. -/
theorem trdeg_prime_quotient_add_one {A : Type u} [CommRing A] [IsDomain A] [Algebra K A]
    [Algebra.FiniteType K A] (P : Ideal A) [P.IsPrime] (hP : P.height = 1) :
    trdeg K (A ⧸ P) + 1 = trdeg K A := by
  obtain ⟨n,g,hi,hg⟩ := exists_integral_inj_algHom_of_fg K A
  rw [trdeg_eq_of_integral_injection K g hi hg,quotientTrdeg_normalization K g hg P]
  have hQ : (P.comap g.toRingHom).height = 1 := by
    algebraize [g.toRingHom]
    let R := MvPolynomial (Fin n) K
    have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).2 hi
    have : Algebra.IsIntegral R A := ⟨hg⟩
    let Q := P.under R
    have hne : Q ≠ ⊥ := fun h => P.ne_bot_of_height_eq_one hP (Ideal.eq_bot_of_under_eq_bot h)
    have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
    have he := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown Q P
    have hle : Q.height ≤ 1 := by rw [← hP, he]; exact le_self_add
    exact le_antisymm hle (Order.one_le_iff_ne_zero.mpr (Ideal.height_eq_zero_iff_eq_bot.not.mpr hne))
  simpa [MvPolynomial.trdeg_of_isDomain] using primeHeightOnePolynomial K _ hQ

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
