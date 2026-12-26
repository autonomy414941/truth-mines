/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.PatternProduct

/-!
# Rational automorphisms of the normalized radical quotient

A continuous group automorphism preserving the actual rational lattice
preserves the chosen normalization of Haar measure and the quotient
integral, even when it does not stabilize the chosen set of representatives.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.Global

open _root_.MeasureTheory MeasureTheory.Measure NumberField Set
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith
open scoped ENNReal

variable {n : ℕ} {K : Type*} [Field K] [NumberField K]

attribute [local instance] PatternSplit.patternGrpSecondCountable PatternSplit.patternGrpLocallyCompact

/-- Transport the exact rational representative domain of an adelic
radical by an automorphism normalizing the rational lattice. -/
theorem isFundamentalDomain_radicalAutomorphism (p : Pattern n)
    (e : p.grp (Adele K) ≃ₜ* p.grp (Adele K))
    (he : ∀ x, e x ∈ PatternUnipotent.rationalSubgroup p K ↔
      x ∈ PatternUnipotent.rationalSubgroup p K) :
    IsFundamentalDomain (PatternUnipotent.rationalSubgroup p K)
      (e '' PatternUnipotent.fundamentalDomain p K) (PatternUnipotent.adelicHaar p K) := by
  let D := PatternUnipotent.fundamentalDomain p K
  let H := PatternUnipotent.rationalSubgroup p K
  have hE : MeasurableSet (e '' D) :=
    e.toHomeomorph.toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr
      (PatternUnipotent.measurableSet_fundamentalDomain p K)
  apply IsFundamentalDomain.mk' hE.nullMeasurableSet
  intro g
  obtain ⟨x, rfl⟩ := e.surjective g
  obtain ⟨z, hz, hzu⟩ := PatternUnipotent.existsUnique_rationalTranslate_domainOfSet p
    (exists_compact_exact_adele_domain K).choose_spec.2.2 x
  let ez : H := ⟨e z.val, (he z.val).mpr z.property⟩
  refine ⟨ez, ?_, ?_⟩
  · exact ⟨z.val * x, hz, e.map_mul _ _⟩
  · intro w hw
    let w' : H := ⟨e.symm w.val, (he _).mp (by simpa only [e.apply_symm_apply] using w.property)⟩
    have hew : e w'.val = w.val := e.apply_symm_apply w.val
    have hm : w'.val * x ∈ D := by
      obtain ⟨c, hc, hwc⟩ := hw
      have ee : e c = e (w'.val * x) := hwc.trans (by rw [map_mul, hew]; rfl)
      exact (e.injective ee) ▸ hc
    have hu : w' = z := hzu w' hm
    apply Subtype.ext
    change w.val = e z.val
    rw [← hew, hu]

/-- The exact covolume-one condition fixes the Haar scalar of a rational
automorphism. -/
theorem measurePreserving_radicalAutomorphism (p : Pattern n)
    (e : p.grp (Adele K) ≃ₜ* p.grp (Adele K))
    (he : ∀ x, e x ∈ PatternUnipotent.rationalSubgroup p K ↔
      x ∈ PatternUnipotent.rationalSubgroup p K) :
    MeasurePreserving e (PatternUnipotent.adelicHaar p K) (PatternUnipotent.adelicHaar p K) := by
  let μ := PatternUnipotent.adelicHaar p K
  let ν := Measure.map e μ
  let D := PatternUnipotent.fundamentalDomain p K
  let em := e.toHomeomorph.toMeasurableEquiv
  let : IsHaarMeasure ν := e.isHaarMeasure_map μ
  have hD : μ D = 1 := PatternUnipotent.adelicHaar_fundamentalDomain_eq_one p
    (PatternUnipotent.isFundamentalDomain_fundamentalDomain p K)
  have hED : μ (e '' D) = 1 := PatternUnipotent.adelicHaar_fundamentalDomain_eq_one p
    (isFundamentalDomain_radicalAutomorphism p e he)
  have hνD : ν (e '' D) = 1 := by
    change (Measure.map em μ) (em '' D) = 1
    rw [em.map_apply, em.injective.preimage_image, hD]
  let c := haarScalarFactor ν μ
  have hc : ν = c • μ := isMulLeftInvariant_eq_smul ν μ
  have h₁ : (c : ℝ≥0∞) = 1 := by
    have h := congrArg (fun m : Measure (p.grp (Adele K)) => m (e '' D)) hc
    simpa [Measure.smul_apply, hED, hνD] using h.symm
  have h₂ : c = 1 := by exact_mod_cast h₁
  exact ⟨e.continuous.measurable, by rw [show Measure.map e μ = ν from rfl, hc, h₂, one_smul]⟩

/-- The normalized period is invariant under the rational change of
variables, for a left-rational-invariant integrand. -/
theorem setIntegral_radicalAutomorphism (p : Pattern n)
    (e : p.grp (Adele K) ≃ₜ* p.grp (Adele K))
    (he : ∀ x, e x ∈ PatternUnipotent.rationalSubgroup p K ↔
      x ∈ PatternUnipotent.rationalSubgroup p K)
    (f : p.grp (Adele K) → ℂ)
    (hf : ∀ (z : PatternUnipotent.rationalSubgroup p K) (x : p.grp (Adele K)),
      f (z.val * x) = f x) :
    (∫ u in PatternUnipotent.fundamentalDomain p K, f (e u) ∂PatternUnipotent.adelicHaar p K) =
      ∫ u in PatternUnipotent.fundamentalDomain p K, f u ∂PatternUnipotent.adelicHaar p K := by
  let D := PatternUnipotent.fundamentalDomain p K
  let em := e.toHomeomorph.toMeasurableEquiv
  have hm := (measurePreserving_radicalAutomorphism p e he).restrict_image_emb em.measurableEmbedding D
  refine (hm.integral_comp em.measurableEmbedding f).trans ?_
  exact (isFundamentalDomain_radicalAutomorphism p e he).setIntegral_eq
    (PatternUnipotent.isFundamentalDomain_fundamentalDomain p K) hf

/-- Restrict ambient conjugation to a root subgroup, once preservation in
both directions has been verified in the actual matrix group. -/
def radicalConjugation (p : Pattern n) (d : AdelicGL n K)
    (hd : ∀ u : p.grp (Adele K), d * u.val * d⁻¹ ∈ p.grp (Adele K))
    (hdi : ∀ u : p.grp (Adele K), d⁻¹ * u.val * d ∈ p.grp (Adele K)) :
    p.grp (Adele K) ≃ₜ* p.grp (Adele K) where
  toFun u := ⟨d * u.val * d⁻¹, hd u⟩
  invFun u := ⟨d⁻¹ * u.val * d, hdi u⟩
  left_inv u := by
    apply Subtype.ext
    change d⁻¹ * (d * u.val * d⁻¹) * d = u.val
    group
  right_inv u := by
    apply Subtype.ext
    change d * (d⁻¹ * u.val * d) * d⁻¹ = u.val
    group
  map_mul' u v := by
    apply Subtype.ext
    change d * (u.val * v.val) * d⁻¹ = (d * u.val * d⁻¹) * (d * v.val * d⁻¹)
    group
  continuous_toFun :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  continuous_invFun :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _

theorem radicalConjugation_rational (p : Pattern n) (d : AdelicGL n K)
    (hd : ∀ u : p.grp (Adele K), d * u.val * d⁻¹ ∈ p.grp (Adele K))
    (hdi : ∀ u : p.grp (Adele K), d⁻¹ * u.val * d ∈ p.grp (Adele K))
    (h : d ∈ (rationalGL n K).range) (x : p.grp (Adele K)) :
    radicalConjugation p d hd hdi x ∈ PatternUnipotent.rationalSubgroup p K ↔
      x ∈ PatternUnipotent.rationalSubgroup p K := by
  rw [mem_patternRational_iff_ambient_rational, mem_patternRational_iff_ambient_rational]
  let H := (rationalGL n K).range
  change d * x.val * d⁻¹ ∈ H ↔ x.val ∈ H
  constructor
  · intro hx
    have hr := H.mul_mem (H.mul_mem (H.inv_mem h) hx) h
    rwa [show d⁻¹ * (d * x.val * d⁻¹) * d = x.val by group] at hr
  · intro hx
    exact H.mul_mem (H.mul_mem h hx) (H.inv_mem h)

end TruthMines.Core.NumberTheory.Automorphic.Global
