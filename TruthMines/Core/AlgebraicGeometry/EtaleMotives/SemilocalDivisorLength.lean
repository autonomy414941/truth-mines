/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.PrimeComponentLength
public import Mathlib.RingTheory.LocalRing.Length
public import Mathlib.RingTheory.Finiteness.Quotient
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.RingTheory.QuasiFinite.Basic
public import Mathlib.RingTheory.Spectrum.Maximal.Basic

/-! # Length on a finite algebra over a local ring

A composition factor of a finite-length module over a semilocal algebra
occurs at exactly one maximal ideal. Its contribution downstairs is the
length of its residue field over the base.
-/

@[expose] public noncomputable section

open Function LinearMap Module Submodule
open scoped Classical

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush

variable {A B M : Type*} [CommRing A] [CommRing B] [Algebra A B]
variable [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]

private theorem localized_simple_factor (p q : MaximalSpectrum B) :
    localComponentLength p.toPrimeSpectrum (B ⧸ q.asIdeal) = if q = p then 1 else 0 := by
  classical
  have H := localComponentLength_primeQuot_of_le_eq p.toPrimeSpectrum q.toPrimeSpectrum
    (fun hle ↦ PrimeSpectrum.ext (q.isMaximal.eq_of_le p.isMaximal.ne_top hle))
  have heq : q.toPrimeSpectrum = p.toPrimeSpectrum ↔ q = p :=
    MaximalSpectrum.toPrimeSpectrum_injective.eq_iff
  change localComponentLength p.toPrimeSpectrum (B ⧸ q.toPrimeSpectrum.asIdeal) = _
  rw [H]
  simp only [heq]

private theorem sum_local_lengths_simple [Fintype (MaximalSpectrum B)] (q : MaximalSpectrum B) :
    ∑ p : MaximalSpectrum B, localComponentLength p.toPrimeSpectrum (B ⧸ q.asIdeal) *
      Module.length A (B ⧸ p.asIdeal) = Module.length A (B ⧸ q.asIdeal) := by
  classical
  simp_rw [localized_simple_factor]
  simp [ite_mul]

/-- The length over the base is the sum of the lengths at the actual maximal
ideals, weighted by their simple residue modules over the base. -/
theorem semilocal_length [Fintype (MaximalSpectrum B)] (hM : IsFiniteLength B M) :
    Module.length A M = ∑ p : MaximalSpectrum B, localComponentLength p.toPrimeSpectrum M *
      Module.length A (B ⧸ p.asIdeal) := by
  classical
  obtain ⟨s,hs₀,hs₁⟩ := isFiniteLength_iff_exists_compositionSeries.mp hM
  have H (k : Fin (s.length + 1)) : Module.length A (s k) =
      ∑ p : MaximalSpectrum B, localComponentLength p.toPrimeSpectrum (s k) *
        Module.length A (B ⧸ p.asIdeal) := by
    induction k using Fin.induction with
    | zero =>
      rw [← RelSeries.head,hs₀]
      simp [localComponentLength]
    | succ i hi =>
      let U := s i.castSucc
      let V := s i.succ
      have hs : U ⋖ V := s.step i
      let f : U →ₗ[B] V := Submodule.inclusion hs.le
      have hsimple : IsSimpleModule B (V ⧸ f.range) := by
        rwa [Submodule.range_inclusion,← covBy_iff_quot_is_simple hs.le]
      obtain ⟨m,hm,⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp hsimple
      let q : MaximalSpectrum B := ⟨m,hm⟩
      let g : V →ₗ[B] (B ⧸ m) := e.toLinearMap.comp f.range.mkQ
      have hf : Injective f := Submodule.inclusion_injective _
      have hg : Surjective g := e.surjective.comp f.range.mkQ_surjective
      have he : Exact f g := LinearMap.exact_iff.mpr ((e.ker_comp f.range.mkQ).trans f.range.ker_mkQ)
      have ha := Module.length_eq_add_of_exact (f.restrictScalars A) (g.restrictScalars A) hf hg he
      have hb (p : MaximalSpectrum B) := localComponentLength_exact p.toPrimeSpectrum f g hf hg he
      change Module.length A V = ∑ p : MaximalSpectrum B, localComponentLength p.toPrimeSpectrum V *
        Module.length A (B ⧸ p.asIdeal)
      rw [ha]
      change Module.length A U = _ at hi
      calc
        _ = (∑ p : MaximalSpectrum B, localComponentLength p.toPrimeSpectrum U *
             Module.length A (B ⧸ p.asIdeal)) +
            ∑ p : MaximalSpectrum B, localComponentLength p.toPrimeSpectrum (B ⧸ m) *
             Module.length A (B ⧸ p.asIdeal) := by
                rw [← hi,sum_local_lengths_simple (A := A) q]
        _ = _ := by simp only [hb,add_mul,Finset.sum_add_distrib]
  specialize H (Fin.last s.length)
  rw [← RelSeries.last,hs₁] at H
  rw [← (Submodule.topEquiv : (⊤ : Submodule B M) ≃ₗ[B] M).restrictScalars A |>.length_eq]
  simpa only [localComponentLength_equiv _ (Submodule.topEquiv : (⊤ : Submodule B M) ≃ₗ[B] M)]
    using H


section LocalBase

variable [IsLocalRing A] [Module.Finite A B]

theorem maximal_liesOver (p : MaximalSpectrum B) : p.asIdeal.LiesOver (IsLocalRing.maximalIdeal A) :=
  ⟨(IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := A) p.asIdeal)).symm⟩

include A in
/-- A finite algebra over a local ring is semilocal; its branches are the
points of the actual finite closed fiber. -/
theorem finite_maximalSpectrum : Finite (MaximalSpectrum B) := by
  let m := IsLocalRing.maximalIdeal A
  let : Finite ↥(m.primesOver B) := (Algebra.QuasiFinite.finite_primesOver (R := A) (S := B) m).to_subtype
  let f : MaximalSpectrum B → m.primesOver B := fun p ↦ ⟨p.asIdeal,p.isMaximal.isPrime,maximal_liesOver p⟩
  exact Finite.of_injective f fun p q h ↦ MaximalSpectrum.ext (congrArg (fun j : m.primesOver B ↦ j.1) h)

/-- True finite residue-field extension degree; the upper residue is the
ordinary maximal quotient and includes inseparable degree. -/
def branchDegree (p : MaximalSpectrum B) : ℕ :=
  let := maximal_liesOver (A := A) p
  Module.finrank (A ⧸ IsLocalRing.maximalIdeal A) (B ⧸ p.asIdeal)

private theorem branchDegree_eq_length (p : MaximalSpectrum B) :
    (branchDegree (A := A) p : ℕ∞) = Module.length A (B ⧸ p.asIdeal) := by
  let := maximal_liesOver (A := A) p
  let : Field (A ⧸ IsLocalRing.maximalIdeal A) := Ideal.Quotient.field _
  change (Module.finrank (A ⧸ IsLocalRing.maximalIdeal A) (B ⧸ p.asIdeal) : ℕ∞) = _
  rw [Module.length_eq_of_surjective (R := A ⧸ IsLocalRing.maximalIdeal A) (M := B ⧸ p.asIdeal)
    (Ideal.Quotient.mk_surjective),Module.length_eq_finrank]

/-- The finite-length degree formula for a finite algebra over a local ring. -/
theorem finite_algebra_length (hM : IsFiniteLength B M) :
    Module.length A M = ∑ᶠ p : MaximalSpectrum B,
      localComponentLength p.toPrimeSpectrum M * (branchDegree (A := A) p : ℕ∞) := by
  let : Finite (MaximalSpectrum B) := finite_maximalSpectrum (A := A)
  let := Fintype.ofFinite (MaximalSpectrum B)
  rw [finsum_eq_sum_of_fintype]
  simp_rw [branchDegree_eq_length]
  exact semilocal_length hM

end LocalBase

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
