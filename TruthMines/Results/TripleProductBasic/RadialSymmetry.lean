/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Assembly
public import TruthMines.Results.TripleProductBasic.Ambiguity

/-!
# The representative changes preserve exactly the required balls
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

namespace Canonical

variable {v} {x : Base} {w w' : Angles v} {y y' : Triple v} {d d' ε : LocalField v}
  {u s t : Triple v}

public lemma windows_fixed (hi : x.integral) (hε : ‖ε‖ = 1)
    (hu : ∀ i, ‖u i‖ = 1) (ht : ∀ i, ‖t i‖ ≤ 1)
    (hw : ∀ i, fiber v x w' i = ε * u i * fiber v x w i)
    (hy : ∀ i, y' i = (u i)⁻¹ * y i - s i + power v ((x.a i : ℤ) - x.b i) * t i)
    (hd : d' = ε*d + ∑ i, fiber v x w' i * s i)
    (n : ℤ) (hn : lower (label x) ≤ n) :
    (y',d') ∈ window v x w' n ↔ (y,d) ∈ window v x w n := by
  have he := change_joint v hu hw hy hd
  have hb := shift_joint v w' ((dominant_order hi).mpr hn) ht
  simp only [in_window,he,translate_bound v hb,norm_mul,hε,one_mul]

public lemma stratum_fixed
    (h : ∀ n, lower (label x) ≤ n → ((y',d') ∈ window v x w' n ↔ (y,d) ∈ window v x w n))
    (n : ℤ) (hn : lower (label x) ≤ n) :
    (y',d') ∈ stratum v x w' n ↔ (y,d) ∈ stratum v x w n := by
  unfold stratum
  split
  · exact h n hn
  · exact and_congr (h n hn) (not_congr (h (n-1) (by omega)))

variable (v)

public lemma assembled_spherical (C : StratumValues) : spherical v (assemble v C) := by
  intro x w w' y y' d d' ε u s t hε h hd
  have hu := fun i => (h i).1
  have hs := fun i => (h i).2.1
  have ht := fun i => (h i).2.2.1
  have hw := fun i => (h i).2.2.2.1
  have hy := fun i => (h i).2.2.2.2
  have hb := box_change v (x := x) x.b (fun i => Nat.sub_le _ _) hu hs ht hy
  have he : (y',d') ∈ rectangle v x.b ↔ (y,d) ∈ rectangle v x.b := by
    simp only [rectangle,Set.mem_prod,hb,SetLike.mem_coe,mem_lattice_iff,zpow_zero]
    rw [hd,translate_bound v (shift_final v x w' hs),norm_mul,hε,one_mul]
  by_cases hi : x.integral
  · simp only [assemble,ite_eq_left hi,Set.indicator_apply,he]
    split
    · apply sum_congr rfl
      intro n hn
      have hj := stratum_fixed (windows_fixed hi hε hu ht hw hy hd) n (mem_Icc.mp hn).1
      simp only [hj]
    · rfl
  · simp [assemble,hi]

public lemma admissible_assemble (C : StratumValues) : Admissible (assemble v C) :=
  ⟨assembled_support v C,assembled_smooth v C,assembled_spherical v C⟩

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
