/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteTypeDimension
public import Mathlib.RingTheory.LocalRing.ResidueField.Instances
public import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-! # The affine residue-field dimension rule
The prime-ideal order runs from the generic point toward special points.
A strict inclusion lowers transcendence degree and a covering inclusion
lowers it by one, including on reducible and nonreduced affine schemes.
-/

@[expose] public noncomputable section
open Algebra Cardinal Function

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

universe u
variable (K : Type u) [Field K] {A : Type u} [CommRing A] [Algebra K A]

private theorem height_one_of_bot_covBy {B : Type u} [CommRing B] [IsDomain B]
    [IsNoetherianRing B] (q : PrimeSpectrum B) (h : (⊥ : PrimeSpectrum B) ⋖ q) :
    q.asIdeal.height = 1 := by
  rw [q.height_eq_orderHeight]
  change Order.height q = ((0:ℕ):ℕ∞) + 1
  rw [Order.height_eq_coe_add_one_iff]
  have hz : Order.height (⊥ : PrimeSpectrum B) = 0 := by simp
  refine ⟨q.height_eq_orderHeight ▸ Ideal.height_lt_top_of_isPrime,⟨⊥,h.lt,hz⟩,?_⟩
  intro y hy
  obtain he | he := h.eq_or_eq bot_le hy.le
  · simp [he,hz]
  · exact (hy.ne he).elim

private theorem prime_quotient_correspondence (p q : PrimeSpectrum A) (h : p ≤ q) :
    ∃ q' : PrimeSpectrum (A ⧸ p.asIdeal),
      q'.asIdeal = q.asIdeal.map (Ideal.Quotient.mk p.asIdeal) ∧
      PrimeSpectrum.comap (Ideal.Quotient.mk p.asIdeal) q' = q ∧
      PrimeSpectrum.comap (Ideal.Quotient.mk p.asIdeal) ⊥ = p := by
  let m := Ideal.Quotient.mk p.asIdeal
  have hp : RingHom.ker m ≤ q.asIdeal := by simpa [m] using h
  let q' : PrimeSpectrum (A ⧸ p.asIdeal) :=
    ⟨q.asIdeal.map m, Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hp⟩
  refine ⟨q',rfl,PrimeSpectrum.ext ?_,PrimeSpectrum.ext ?_⟩
  · change (q.asIdeal.map m).comap m = q.asIdeal
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
    exact sup_eq_left.mpr hp
  · change Ideal.comap m ⊥ = p.asIdeal
    exact p.asIdeal.mk_ker

private theorem spectrum_quotient_trdeg_lt [Algebra.FiniteType K A] {p q : PrimeSpectrum A}
    (hpq : p < q) : trdeg K (A ⧸ q.asIdeal) < trdeg K (A ⧸ p.asIdeal) := by
  obtain ⟨q',he,hq,hb⟩ := prime_quotient_correspondence p q hpq.le
  have hn : q'.asIdeal ≠ ⊥ := by
    intro h
    have : q' = ⊥ := PrimeSpectrum.ext h
    exact hpq.ne (hb.symm.trans (this ▸ hq))
  rw [← (DoubleQuot.quotQuotEquivQuotOfLEₐ K hpq.le).trdeg_eq]
  change trdeg K ((A ⧸ p.asIdeal) ⧸ q.asIdeal.map (Ideal.Quotient.mk p.asIdeal)) < _
  rw [← he]
  exact trdeg_prime_quotient_lt K q'.asIdeal hn

private theorem spectrum_quotient_trdeg_covBy [Algebra.FiniteType K A] {p q : PrimeSpectrum A}
    (hpq : p ⋖ q) : trdeg K (A ⧸ q.asIdeal) + 1 = trdeg K (A ⧸ p.asIdeal) := by
  obtain ⟨q',he,hq,hb⟩ := prime_quotient_correspondence p q hpq.le
  let m := Ideal.Quotient.mk p.asIdeal
  have hstrict := RingHom.strictMono_comap_of_surjective (f := m) Ideal.Quotient.mk_surjective
  have hcov : (⊥ : PrimeSpectrum (A ⧸ p.asIdeal)) ⋖ q' := by
    constructor
    · apply lt_of_le_of_ne bot_le
      intro h
      exact hpq.ne (hb.symm.trans ((congrArg (PrimeSpectrum.comap m) h).trans hq))
    · intro r h₀ h₁
      have hpr := hstrict h₀
      have hrq := hstrict h₁
      rw [hb] at hpr
      rw [hq] at hrq
      exact hpq.2 hpr hrq
  have : IsNoetherianRing (A ⧸ p.asIdeal) := Algebra.FiniteType.isNoetherianRing K _
  rw [← (DoubleQuot.quotQuotEquivQuotOfLEₐ K hpq.le).trdeg_eq]
  change trdeg K ((A ⧸ p.asIdeal) ⧸ q.asIdeal.map (Ideal.Quotient.mk p.asIdeal)) + 1 = _
  rw [← he]
  exact trdeg_prime_quotient_add_one K q'.asIdeal (height_one_of_bot_covBy q' hcov)

/-- The quotient domain and its residue field have the same transcendence degree. -/
theorem trdeg_primeResidueField (p : PrimeSpectrum A) :
    trdeg K p.asIdeal.ResidueField = trdeg K (A ⧸ p.asIdeal) := by
  have := trdeg_add_eq K (A ⧸ p.asIdeal) (A := p.asIdeal.ResidueField)
  simpa [trdeg_eq_zero (R := A ⧸ p.asIdeal) (A := p.asIdeal.ResidueField)] using this.symm

theorem trdeg_residueField_strictAnti [Algebra.FiniteType K A] :
    StrictAnti (fun p : PrimeSpectrum A => trdeg K p.asIdeal.ResidueField) := by
  intro p q h
  simp only [trdeg_primeResidueField]
  exact spectrum_quotient_trdeg_lt K h

theorem trdeg_residueField_of_covBy [Algebra.FiniteType K A] {p q : PrimeSpectrum A} (h : p ⋖ q) :
    trdeg K q.asIdeal.ResidueField + 1 = trdeg K p.asIdeal.ResidueField := by
  simp only [trdeg_primeResidueField]
  exact spectrum_quotient_trdeg_covBy K h

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
