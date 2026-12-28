/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.ReadBundle
public import TruthMines.Results.TripleProductBasic.ShortRows
public import TruthMines.Core.NumberTheory.Automorphic.Intertwining.RootMatrices

/-!
# The two simple roots in the compact stabilizer of a diagonal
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

variable {v}

open TruthMines.Core.NumberTheory.Automorphic.Intertwining

private def firstRoot (s : LocalField v) : Upper v := by
  refine ⟨Matrix.GeneralLinearGroup.transvection (0 : B) 1 (by decide) s,?_⟩
  rw [← Whittaker.Exhaustion.longestInversion_eq_upperUnipotent]
  exact (Whittaker.Genericity.upperUnipotentRoot (by decide : (0 : B) < 1) s).property

public lemma compact_root {n : ℕ} {i j : Fin n} (h : i ≠ j) {a : LocalField v} (ha : ‖a‖ ≤ 1) :
    Matrix.GeneralLinearGroup.transvection i j h a ∈ finitePlaceIntegralSubgroup n v :=
  transvection_mem_integralSubgroup (Place.fin v).subring h ((Place.mem_subring_fin v _).mpr ha)

public lemma compact_pair {s t : LocalField v} (hs : ‖s‖ ≤ 1) (ht : ‖t‖ ≤ 1) :
    ∃ a : Upper v, a.val ∈ finitePlaceIntegralSubgroup 3 v ∧
      a.val.val 0 1 = s ∧ a.val.val 1 2 = t := by
  refine ⟨firstRoot s * Upper.translate t,Subgroup.mul_mem _
    (compact_root (by decide : (0 : B) ≠ 1) hs) (compact_root (by decide : (1 : B) ≠ 2) ht),
    ?_,?_⟩
  · rw [Upper.first,Upper.translate_first,add_zero]
    change Matrix.transvection (0 : B) 1 s 0 1 = s
    simp [Matrix.transvection]
  · rw [Upper.second,Upper.translate_second]
    change Matrix.transvection (0 : B) 1 s 1 2 + t = t
    simp [Matrix.transvection]

public lemma compact_shift (m : B → ℤ) {s t : LocalField v} (hs : ‖s‖ ≤ 1) (ht : ‖t‖ ≤ 1) :
    ∃ (a : Upper v) (k : ↥(finitePlaceIntegralSubgroup 3 v)),
      a.val * iwasawaDiagonal v m = iwasawaDiagonal v m * k.val ∧
      a.val.val 0 1 = power v (m 0 - m 1) * s ∧ a.val.val 1 2 = power v (m 1 - m 2) * t := by
  obtain ⟨a,ha,h₁,h₂⟩ := compact_pair hs ht
  let b : B → (LocalField v)ˣ := fun i => v.uniformizer ^ m i
  refine ⟨Upper.conjugate b a,⟨a.val,ha⟩,Upper.conjugate_mul b a,?_,?_⟩
  · rw [Upper.conjugate_val,h₁,sub_eq_add_neg,power_add,power_neg,mul_right_comm]
    rfl
  · rw [Upper.conjugate_val,h₂,sub_eq_add_neg,power_add,power_neg,mul_right_comm]
    rfl

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
