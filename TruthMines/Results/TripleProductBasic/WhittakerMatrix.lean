/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Covariance
public import TruthMines.Results.TripleProductBasic.Statement.Quotient
import Mathlib.Tactic.FinCases

/-!
# Whittaker evaluation on the full matrix representative

The three diagonal entries encode the column, the second row and
the product of the Fourier and fiber coordinates. No choice of
root lengths or unit parts is implicit.
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

open scoped Classical
open Finset

variable {v}

open Whittaker.Spherical Whittaker.StandardCharacter

private lemma two_roots {χ : Scale v} {W : FinitePlaceGL 3 v → ℂ}
    (hw : IsSphericalWhittaker v (conductorScaledCharacter v χ.val) W)
    (u : Upper v) (g : FinitePlaceGL 3 v) :
    W (u.val * g) = phase v χ (u.val.val 0 1 + u.val.val 1 2) * W g := by
  let u' : ↥(Intertwining.inversionUnipotent (LocalField v) (Fin.revPerm (n := 3))) :=
    ⟨u.val,by rw [Whittaker.Exhaustion.longestInversion_eq_upperUnipotent]; exact u.property⟩
  have he : simpleRootPairs 3 = {(0,1),(1,2)} := by decide
  have hs : simpleRootSum u' = u.val.val 0 1 + u.val.val 1 2 := by
    rw [simpleRootSum,he,sum_insert (by decide),sum_singleton]
  have hh := hw.left u' g
  change W (u.val * g) = phase v χ (simpleRootSum u') * W g at hh
  rwa [hs] at hh

private lemma twisted_diagonal (x : Base) (i : B) (p : ℤ) (z w : Angular v) :
    ∃ k : ↥(finitePlaceIntegralSubgroup 3 v),
      twist v (x.T i) (x.κ i) p z w * iwasawaDiagonal v (x.diagonal i) =
        iwasawaDiagonal v (x.orders p i) * k.val := by
  let t : B → (LocalField v)ˣ := ![1,1,(z.val * w.val)⁻¹]
  have ht : Gn.diag t ∈ finitePlaceIntegralSubgroup 3 v := by
    apply compact_diagonal
    intro j
    fin_cases j
    · exact norm_one
    · exact norm_one
    · exact (Place.mem_subgroup_fin v _).mp
        ((Place.fin v).subgroup.inv_mem ((Place.fin v).subgroup.mul_mem z.property w.property))
  refine ⟨⟨Gn.diag t,ht⟩,?_⟩
  change Gn.diag _ * Gn.diag _ = Gn.diag _ * Gn.diag t
  rw [← map_mul,← map_mul]
  congr 1
  funext j
  fin_cases j
  · change v.uniformizer ^ (x.T i : ℤ) * v.uniformizer ^ (-((x.a i : ℤ) + x.b i)) =
      v.uniformizer ^ ((x.T i : ℤ) - x.a i - x.b i) * 1
    rw [← zpow_add,mul_one]
    congr 1
    ring
  · change 1 * v.uniformizer ^ (x.a i : ℤ) = v.uniformizer ^ (x.a i : ℤ) * 1
    rw [one_mul,mul_one]
  · change (v.uniformizer ^ p * z.val * (v.uniformizer ^ (x.κ i : ℤ) * w.val))⁻¹ *
      v.uniformizer ^ (x.b i : ℤ) = v.uniformizer ^ ((x.b i : ℤ) - p - x.κ i) *
        (z.val * w.val)⁻¹
    simp only [mul_inv_rev,zpow_sub]
    ac_rfl

public lemma whittaker_matrix {χ : Scale v} {W : FinitePlaceGL 3 v → ℂ}
    (hw : IsSphericalWhittaker v (conductorScaledCharacter v χ.val) W)
    (x : Base) (i : B) (p : ℤ) (z w : Angular v) (u : Upper v)
    (k : ↥(finitePlaceIntegralSubgroup 3 v)) :
    W (twist v (x.T i) (x.κ i) p z w * (u.val * iwasawaDiagonal v (x.diagonal i) * k.val)) =
      phase v χ (power v (x.T i) * u.val.val 0 1 +
        entry v p z * entry v (x.κ i) w * u.val.val 1 2) *
      W (iwasawaDiagonal v (x.orders p i)) := by
  let t := twistUnits v (x.T i) (x.κ i) p z w
  let a := Upper.conjugate t u
  have he : twist v (x.T i) (x.κ i) p z w * u.val =
      a.val * twist v (x.T i) (x.κ i) p z w := (Upper.conjugate_mul t u).symm
  obtain ⟨k',hk⟩ := twisted_diagonal x i p z w
  rw [← mul_assoc,hw.right,← mul_assoc,he,mul_assoc,hk,two_roots hw,hw.right]
  have hu : a.val.val 0 1 = power v (x.T i) * u.val.val 0 1 := by
    rw [Upper.conjugate_val]
    change _ * _ * (1 : LocalField v)⁻¹ = _
    rw [inv_one,mul_one]
    rfl
  have hy : a.val.val 1 2 = entry v p z * entry v (x.κ i) w * u.val.val 1 2 := by
    rw [Upper.conjugate_val]
    change (1 : LocalField v) * _ *
      ((v.uniformizer ^ p * z.val * (v.uniformizer ^ (x.κ i : ℤ) * w.val))⁻¹).val⁻¹ = _
    rw [Units.val_inv_eq_inv_val,inv_inv,one_mul,mul_comm]
    rfl
  rw [hu,hy]

end TruthMines.Results.TripleProductBasic
