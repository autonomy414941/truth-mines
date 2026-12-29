/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.Assembly

/-!
# Orthogonal projection onto symmetric stratum data
-/

noncomputable section

namespace TruthMines.Results.TripleProductBasic

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open MeasureTheory Finset
open Geometry
open scoped Classical ENNReal

variable {K : Type} [Field K] [NumberField K] (v : FinPlace K)

namespace Fourier

namespace Canonical

/-!
## The representative changes preserve exactly the required balls
-/

section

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

end

/-!
## Simultaneous averaging across all frames with the same label
-/

section

@[expose] public def totalShare (s : Label) (n : ℤ) : ℝ :=
  ∑ x ∈ members s, share v x n

@[expose] public def averageOf (f : Section v) : StratumValues := fun s n =>
  (∑ x ∈ members s, piece v f x n) / totalShare v s n

@[expose] public def project (f : Section v) : Section v :=
  assemble v (averageOf v f)

variable {v} {f : Section v} {s : Label} {n : ℤ}

public lemma share_le {x : Base} (h : x ∈ members s) (n : ℤ) :
    share v x n ≤ totalShare v s n :=
  single_le_sum (f := fun y => share v y n) (fun y _ => share_nonneg v y n) h

public lemma total_nonneg (v : FinPlace K) (s : Label) (n : ℤ) :
    0 ≤ totalShare v s n :=
  sum_nonneg fun x _ => share_nonneg v x n

public lemma vanish_of_empty (hf : Admissible f)
    (hz : totalShare v s n = 0) (x : Base) (hx : x ∈ members s) : piece v f x n = 0 := by
  have hn : upperBound x < n := by
    by_contra! hh
    exact (lt_of_lt_of_le (share_pos v x n hh) (share_le hx n)).ne hz.symm
  exact piece_vanish x n (mem_members.mp hx).1 hn hf.support hf.regular

public lemma projected_piece (C : StratumValues) {x : Base} (hi : x.integral)
    (hn : lower (label x) ≤ n) :
    piece v (assemble v C) x n = (share v x n : ℂ) * C (label x) n := by
  rw [piece,share,← Complex.real_smul,← setIntegral_const]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := law v x) (stratum_measurable v x 1 n),
    ae_restrict_of_ae (box_ae v x)] with c hc hb
  exact assembled_density C hi hb hn hc

public lemma projection_pieces (hf : Admissible f) :
    agreeAt (piece v (project v f)) (piece v f) := by
  intro s n hn
  calc
    _ = ∑ x ∈ members s, (share v x n : ℂ) * averageOf v f s n := by
      apply sum_congr rfl
      intro x hx
      obtain ⟨hi,hx⟩ := mem_members.mp hx
      rw [project,projected_piece _ hi (by rwa [hx]),hx]
    _ = _ := by
      rw [← sum_mul,← Complex.ofReal_sum,averageOf]
      by_cases hz : totalShare v s n = 0
      · rw [sum_eq_zero (vanish_of_empty hf hz),zero_div,mul_zero]
      · exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hz)

public lemma projection_observations (hf : Admissible f) (ξ : Scale v) :
    agreeAt (observation v ξ (project v f)) (observation v ξ f) :=
  (observation_iff (admissible_assemble v _) hf ξ).mpr (projection_pieces hf)

end

/-!
## Projection preserves normalization on the integral open orbit
-/

section

variable {v} {f : Section v}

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

end

end Canonical

end Fourier

end TruthMines.Results.TripleProductBasic
