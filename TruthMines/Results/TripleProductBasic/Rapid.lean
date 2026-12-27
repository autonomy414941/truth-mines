/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductBasic.HeightBound

/-!
# Uniform rapid decrease including the integral orbit

On the zero order the physical value is exactly one and the
spherical majorant is at least one. Off it the extra integer
saving pays for the uniform constant.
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

open IsUltrametricDist

namespace HC

public lemma zero_mass {x : Base} (hx : x.mass = 0) (hi : x.integral) :
    x = ⟨0,0,0,0⟩ := by
  have hz (i : B) : x.κ i + x.T i ≤ 0 :=
    (single_le_sum (f := fun j => x.κ j + x.T j) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
      hx.le
  have ht : x.T = 0 := funext fun i => Nat.eq_zero_of_le_zero
    ((Nat.le_add_left _ _).trans (hz i))
  have hk : x.κ = 0 := funext fun i => Nat.eq_zero_of_le_zero
    ((Nat.le_add_right _ _).trans (hz i))
  have ha : x.a = 0 := by
    funext i
    have h := hi i
    rw [ht,Pi.zero_apply] at h
    rw [Pi.zero_apply]; omega
  have hb : x.b = 0 := by
    funext i
    have h := hi i
    rw [ht,Pi.zero_apply] at h
    rw [Pi.zero_apply]; omega
  change Base.mk x.T x.κ x.a x.b = _
  rw [ht,hk,ha,hb]

private lemma zero_order {f : Section v} (hs : standard v f) (D : ℕ) {C : ℝ} (hC : 1 ≤ C)
    {x : Base} {w : Angles v} {y : Triple v} {d : LocalField v}
    (hx : x.mass = 0) (hi : x.integral) (hd : ‖d‖ ≤ 1)
    (hy : ∀ i, ‖y i * power v (x.b i)‖ ≤ 1) :
    rootQ v ^ (-(∑ i, (x.κ i : ℤ))) * ‖f x w y d‖ * sigma v x ^ D ≤ C * xi v x y := by
  have ht := lower (x := x) (y := y) hy
  have he := zero_mass hx hi
  have hk : ∑ i, (x.κ i : ℤ) = 0 := by simp [he]
  have h₁ (i : B) : ‖y i‖ ≤ 1 := by simpa [he,power] using hy i
  have hw (i : B) : width v x y i = 0 := by
    apply Nat.eq_zero_of_le_zero
    exact Nat.sInf_le ⟨by simp [he],by simpa using h₁ i⟩
  have hg : gauge v x y = 0 := by simp [gauge,hx,hw,show x.a = 0 by rw [he],
    show x.b = 0 by rw [he]]
  rw [hk,hg,sub_zero,zpow_zero] at ht
  have hf : f x w y d = 1 := he ▸ hs w y d h₁ hd
  rw [hk,neg_zero,zpow_zero,hf,norm_one,sigma,hx,Nat.cast_zero,zero_mul,add_zero,one_pow,
    one_mul,one_mul]
  exact one_le_mul_of_one_le_of_one_le hC ht

public lemma rapid_bound : ∃ cutoff : ℕ → ℝ,
    ∀ (K : Type) [Field K] [NumberField K] (v : FinPlace K) (f : Section v),
      supported v f → standard v f → decay v f → rapid v cutoff f := by
  obtain ⟨cutoff,hcut⟩ := uniform_cost
  refine ⟨cutoff,?_⟩
  intro K _ _ v f hs ht hd D
  obtain ⟨C,hC,h₁,h₂⟩ := hcut D _ (rootQ_pos v)
  have hp := zero_lt_one.trans_le hC
  refine ⟨C,hp,h₁,?_⟩
  intro x w y d
  by_cases hf : f x w y d = 0
  · rw [hf,norm_zero,mul_zero,zero_mul]
    exact mul_nonneg hp.le (Real.sqrt_nonneg _)
  obtain ⟨hi,hu,hy⟩ := hs x w y d hf
  rcases Nat.eq_zero_or_pos x.mass with hx|hx
  · exact zero_order ht D hC hx hi hu hy
  · exact positive_order hd D hC h₂ w d hx hy

end HC

end TruthMines.Results.TripleProductBasic
