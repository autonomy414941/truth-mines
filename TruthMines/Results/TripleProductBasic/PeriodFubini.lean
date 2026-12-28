/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.PeriodLevels
public import TruthMines.Results.TripleProductBasic.PeriodDescent

/-!
# From cell integrals to the integral over the full unipotent quotient
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical
open scoped ENNReal
open Geometry

namespace Fourier

attribute [local instance] countableGL countableT free_sigma flag_sigmaFinite

variable {v} {G : Coordinates v → ℂ} {L : Level → Free v → ℂ}
  (he : ∀ m : Level, ∀ u h k z, G (m.frame u h k,z) = L m (z + free u h))

include he

private lemma period_total
    (hg : Continuous G) (hi : ∀ m, Integrable (L m) (freeMeasure v)) :
    (∫⁻ c, ‖G c‖ₑ ∂density v) =
      ∑' m : Level, ENNReal.ofReal
        ((Q v m.modulus).toReal * ∫ z, ‖L m z‖ ∂freeMeasure v) := by
  rw [density,lintegral_prod _ hg.measurable.enorm.aemeasurable]
  have h := lintegral_iUnion (μ := flagMeasure v) (fun m => Level.cell_measurable v m)
    (cell_partition v).1 (f := fun g => ∫⁻ z, ‖G (g,z)‖ₑ ∂freeMeasure v)
  rw [(cell_partition v).2,Measure.restrict_univ] at h
  refine h.trans (tsum_congr fun m => ?_)
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal
    (show Q v m.modulus ≠ ⊤ from ENNReal.ofReal_ne_top),
    ofReal_integral_norm_eq_lintegral_enorm (hi m),mul_comm,← m.cell_mass,
    ← setLIntegral_const]
  apply setLIntegral_congr_fun (m.cell_measurable v)
  intro g hg'
  obtain ⟨u,s,a,k,rfl⟩ := decompose v g
  obtain rfl := (a.mem_cell v u s k m).mp hg'
  unfold Level.frame at he
  simp only [he]
  exact (free_add v (free u s)).lintegral_comp_emb (measurableEmbedding_addRight _)
    (fun z => ‖L a z‖ₑ)

public lemma period_integrable (hg : Continuous G) (hi : ∀ m, Integrable (L m) (freeMeasure v))
    (hs : Summable (fun m : Level =>
      (Q v m.modulus).toReal * ∫ z, ‖L m z‖ ∂freeMeasure v)) :
    Integrable G (density v) := by
  refine ⟨hg.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_enorm,period_total he hg hi]
  exact hs.tsum_ofReal_lt_top

public lemma period_hasSum (hg : Integrable G (density v)) :
    HasSum (fun m : Level => q v ^ m.modulus * ∫ z, L m z ∂freeMeasure v)
      (∫ c, G c ∂density v) := by
  unfold density at *
  rw [integral_prod _ hg]
  have hi := hg.integral_prod_left
  have h := hasSum_integral_iUnion (μ := flagMeasure v) (fun m => Level.cell_measurable v m)
    (cell_partition v).1 hi.integrableOn
  rw [(cell_partition v).2,Measure.restrict_univ] at h
  refine h.congr_fun (fun m => ?_)
  rw [← Q_complex,← Complex.real_smul,← m.cell_mass,← Measure.real,← setIntegral_const]
  apply setIntegral_congr_fun (m.cell_measurable v)
  intro g hg'
  obtain ⟨u,s,a,k,rfl⟩ := decompose v g
  obtain rfl := (a.mem_cell v u s k m).mp hg'
  unfold Level.frame at he
  simp only [he]
  exact ((free_add v (free u s)).integral_comp (measurableEmbedding_addRight _) (L a)).symm

end Fourier

end TruthMines.Results.TripleProductBasic
