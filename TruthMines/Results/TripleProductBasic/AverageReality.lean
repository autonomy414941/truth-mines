/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Projection
public import TruthMines.Results.TripleProductBasic.RealProfiles
public import TruthMines.Results.TripleProductBasic.Rapid

/-!
# The normalized orbit and real structure are preserved by projection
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

variable {v} {f : Section v}

public lemma projected_real (hr : realValues v f) : realValues v (project v f) := by
  have hc (x : Base) : star (factor v x) = factor v x := by simp [factor,star_zpow₀]
  have he (x : Base) (n : ℤ) : star (piece v f x n) = piece v f x n := by
    change (starRingEnd ℂ) _ = _
    rw [piece,← integral_conj]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun c => ?_
    change star (density v f x c) = _
    rw [density,star_mul',hc,hr]
  have ha (s : Label) (n : ℤ) : star (averageOf v f s n) = averageOf v f s n := by
    simp [averageOf,star_div₀,star_sum,he]
  intro x w y d
  simp only [project,assemble,Set.indicator_apply,apply_ite star,star_zero,star_sum,
    star_mul',star_inv₀,hc,ha]

public lemma unit_members : members (label origin) = {origin} := by
  have hh : origin.integral := fun i => by simp [origin]
  ext x
  rw [mem_members,mem_singleton]
  constructor
  · rintro ⟨hi,he⟩
    have hm := mass_le hi hh he
    rw [show origin.mass = 0 by simp [origin,Base.mass],mul_zero] at hm
    exact HC.zero_mass (Nat.eq_zero_of_le_zero hm) hi
  · rintro rfl
    exact ⟨hh,rfl⟩

public lemma origin_range : lower (label origin) = 0 ∧ upperBound origin = 0 := by
  have h : origin.integral := fun i => by simp [origin]
  have hm : origin.mass = 0 := by simp [origin,Base.mass]
  have h₁ := lower_bound h
  have h₂ := upper_bound h
  have h₃ := lower_le h
  omega

public lemma normalize_origin (ht : standard v f) :
    averageOf v f (label origin) 0 = 1 := by
  rw [averageOf,totalShare,unit_members,Finset.sum_singleton,Finset.sum_singleton]
  have hf : factor v origin = 1 := by simp [factor,index,origin,size]
  have he : piece v f origin 0 = (share v origin 0 : ℂ) := by
    rw [piece,share,← mul_one (((law v origin).real (stratum v origin 1 0) : ℂ)),
      ← Complex.real_smul,← setIntegral_const]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (box_ae v origin)] with c hc
    rw [rectangle_mem] at hc
    simp only [origin,Pi.zero_apply,pow_zero] at hc
    rw [density,hf,one_mul,origin,ht 1 c.1 c.2 hc.1 hc.2]
  rw [he,div_self (Complex.ofReal_ne_zero.mpr (share_pos v _ _ origin_range.2.ge).ne')]

public lemma projected_standard (ht : standard v f) : standard v (project v f) := by
  intro w y d hy hd
  have hi : origin.integral := fun i => by simp [origin]
  have hc : (y,d) ∈ rectangle v origin.b := by simpa [rectangle_mem,origin] using And.intro hy hd
  obtain ⟨e,he,ha⟩ := stratum_exists v origin w hi hc
  rw [origin_range.1,origin_range.2,mem_Icc] at he
  have hz : e = 0 := by omega
  subst e
  change project v f origin w y d = 1
  rw [project,assembled_value (averageOf v f) hi hc origin_range.1.le ha,normalize_origin ht]
  simp [factor,index,size,origin]

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
