/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.GeneratorNorm
public import TruthMines.Results.TripleProductBasic.Profile

/-!
# The exact unit contribution and the boxes used off it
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

@[expose] public def widthSum (J : Orders) : ℤ := ∑ i, (J i : ℤ)

@[expose] public def rectangle (J : Orders) : Set (Free v) :=
  box v J ×ˢ (lattice v 0 : Set (LocalField v))

public lemma rectangle_measurable (J : Orders) : MeasurableSet (rectangle v J) :=
  (box_measurable v _).prod (lattice_measurable v _)

public lemma rectangle_mem (J : Orders) (z : Free v) :
    z ∈ rectangle v J ↔ (∀ i, ‖z.1 i‖ ≤ v.step ^ J i) ∧ ‖z.2‖ ≤ 1 := by
  simp only [rectangle,Set.mem_prod,mem_box,SetLike.mem_coe,mem_lattice_iff,zpow_zero]

public lemma rectangle_mass (J : Orders) :
    freeMeasure v (rectangle v J) = Q v (widthSum J) := by
  rw [freeMeasure,rectangle,Measure.prod_prod,cutoff_mass,zpow_zero,ENNReal.ofReal_one,
    mul_one,tensorHaar,box,Measure.pi_pi,widthSum,← Q_sum]
  exact prod_congr rfl fun i _ => cutoff_mass v (J i)

@[expose] public def origin : Base := ⟨0,0,0,0⟩

variable {v} {f : Section v}

public lemma origin_mass (hu : supported v f) (ht : standard v f) :
    term v f origin = 1 := by
  have he : energyAt v f origin = (rectangle v 0).indicator 1 := by
    funext z
    by_cases h : z ∈ rectangle v 0
    · rw [Set.indicator_of_mem h,energyAt,energy]
      rw [rectangle_mem] at h
      simp only [Pi.zero_apply,pow_zero] at h
      rw [origin,ht _ _ _ h.1 h.2,norm_one,one_pow,ENNReal.ofReal_one,Pi.one_apply]
    · have hn : f origin 1 z.1 z.2 = 0 := by
        by_contra hn
        obtain ⟨_,hd,hy⟩ := hu _ _ _ _ hn
        apply h
        rw [rectangle_mem]
        exact ⟨fun i => by simpa [origin,power] using hy i,hd⟩
      rw [Set.indicator_of_notMem h,energyAt,hn,energy_zero]
  rw [term,he,lintegral_indicator_one (rectangle_measurable v 0),rectangle_mass]
  simp [cost,origin,Base.mass,widthSum,Q_zero]

public lemma support_width {x : Base} {z : Free v} (hu : supported v f)
    (hn : f x 1 z.1 z.2 ≠ 0) :
    x.integral ∧ z ∈ rectangle v (width v x z.1) ∧ ∀ i, width v x z.1 i ≤ x.b i := by
  obtain ⟨hx,hd,hy⟩ := hu _ _ _ _ hn
  have he (i) : x.b i ∈ {j : ℕ | x.b i ≤ x.a i + j ∧ ‖z.1 i‖ ≤ v.step ^ j} := by
    refine ⟨by omega,?_⟩
    have h := hy i
    rwa [norm_mul,norm_power,zpow_neg,← div_eq_mul_inv,zpow_natCast,
      div_le_iff₀ (pow_pos v.step_pos _),one_mul] at h
  rw [rectangle_mem]
  exact ⟨hx,⟨fun i => (Nat.sInf_mem ⟨_,he i⟩).2,hd⟩,fun i => Nat.sInf_le (he i)⟩

end Fourier

end TruthMines.Results.TripleProductBasic
