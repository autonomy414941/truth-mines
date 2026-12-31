module

public import TruthMines.Core.Analysis.Herglotz.Fejer
import all TruthMines.Core.Analysis.Herglotz.Fejer
import all TruthMines.Core.Analysis.Herglotz.Moments
import all TruthMines.Core.Analysis.Herglotz.BoxCount
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# The Herglotz–Bochner representation on finite-dimensional lattices

Positive-type functions on the discrete lattice ℤᵈ are exactly
the Fourier–Stieltjes transforms of unique finite positive Borel
measures on the dual unit torus. Use the actual normalized positive
Fejér densities, weak compactness, and Fourier uniqueness.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Set
open scoped Topology ComplexOrder ENNReal BigOperators
noncomputable section

namespace TruthMines.Core.Analysis.Herglotz

open UnitAddTorus
open TruthMines.Core.MeasureTheory.GaugeTheory.CompactHarmonic

variable {d : Type*} [Fintype d]

private theorem fejerMeasure_mass [DecidableEq d] {φ : (d → ℤ) → ℂ}
    (hφ : IsLatticePositiveType φ) (n : ℕ) :
    (fejerMeasure φ n).mass = Real.toNNReal (φ 0).re := by
  have h0 : 0 ≤ φ 0 := hφ.one_nonneg
  have h := fejerMeasure_moment hφ n 0
  rw [boxOverlap_zero _ (Nat.succ_pos n),Complex.ofReal_one,one_mul] at h
  unfold latticeMoment at h
  rw [mFourier_zero] at h
  have hr := congrArg Complex.re h
  simp only [ContinuousMap.one_apply,integral_const,Complex.real_smul,
    Complex.ofReal_re,mul_one,
    measureReal_def,← FiniteMeasure.ennreal_mass,ENNReal.coe_toReal] at hr
  apply NNReal.eq
  rw [Real.coe_toNNReal _ (Complex.nonneg_iff.mp h0).1]
  exact hr

private theorem exists_latticeMeasure {φ : (d → ℤ) → ℂ} (hφ : IsLatticePositiveType φ) :
    ∃ μ : FiniteMeasure (UnitAddTorus d), latticeMoment μ = φ := by
  classical
  let f := fejerMeasure φ
  let C := Real.toNNReal (φ 0).re
  have hm (n : ℕ) : (f n).mass ≤ C := le_of_eq (fejerMeasure_mass hφ n)
  have hc := isCompact_setOfPred_finiteMeasure_le_of_compactSpace (UnitAddTorus d) C
  have hf : Filter.map f atTop ≤ 𝓟 {ν : FiniteMeasure (UnitAddTorus d) | ν.mass ≤ C} :=
    Filter.le_principal_iff.mpr (Filter.mem_map.mpr (Eventually.of_forall hm))
  obtain ⟨μ,_,hcluster⟩ := hc.exists_clusterPt hf
  refine ⟨μ,funext fun k ↦ ?_⟩
  have hlim : Tendsto (fun n : ℕ ↦ latticeMoment (f n) k) atTop (𝓝 (φ k)) := by
    have hc' : Tendsto (fun n : ℕ ↦ ((boxOverlap (n+1) k : ℝ) : ℂ)) atTop (𝓝 (1:ℂ)) := by
      simpa only [Complex.ofReal_one] using (boxOverlap_tendsto_one k).ofReal
    have hh := hc'.mul_const (φ k)
    simp only [one_mul] at hh
    exact hh.congr (fun n ↦ (fejerMeasure_moment hφ n k).symm)
  have hmap : Tendsto (fun ν : FiniteMeasure (UnitAddTorus d) ↦ latticeMoment ν k)
      (Filter.map f atTop) (𝓝 (φ k)) := by
    simpa only [Filter.Tendsto,Filter.map_map,Function.comp_def] using hlim
  have hn : Tendsto (fun ν : FiniteMeasure (UnitAddTorus d) ↦ latticeMoment ν k)
      (𝓝 μ) (𝓝 (latticeMoment μ k)) := latticeMoment_tendsto tendsto_id k
  let _ : NeBot (𝓝 μ ⊓ Filter.map f atTop) := hcluster
  exact tendsto_nhds_unique (hn.mono_left inf_le_left) (hmap.mono_left inf_le_right)

/-- The discrete finite-dimensional Herglotz–Bochner theorem: the
existing group positive-type predicate on the additive integer lattice
is equivalent to existence of a unique finite positive measure on
the dual torus, with its actual native Fourier monomials. -/
theorem herglotz_bochner_lattice (φ : (d → ℤ) → ℂ) :
    IsLatticePositiveType φ ↔ ∃! μ : FiniteMeasure (UnitAddTorus d), latticeMoment μ = φ := by
  constructor
  · intro hφ
    obtain ⟨μ,hμ⟩ := exists_latticeMeasure hφ
    exact ⟨μ,hμ,fun ν hν ↦ latticeMoment_injective (hν.trans hμ.symm)⟩
  · rintro ⟨μ,hμ,_⟩
    rw [← hμ]
    exact latticeMoment_positiveType μ

end TruthMines.Core.Analysis.Herglotz
