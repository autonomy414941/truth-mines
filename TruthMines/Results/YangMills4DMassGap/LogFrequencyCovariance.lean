/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.LogFrequencyFourier
public import TruthMines.Results.YangMills4DMassGap.ThermalHalfMinimum
import Mathlib.Tactic

/-! # Averaging the true half-period transfer minimum

The weighted comparison follows whenever the Hilbert realization
has the actual noncontact Wilson score covariances. This identity
is an explicit premise, not a construction of the physical sweep
spectral measure. -/

@[expose] public noncomputable section
set_option autoImplicit false
open Finset
open scoped InnerProductSpace
namespace TruthMines.Results.YangMills4DMassGap.LogFrequency

variable {H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
variable {L:ℕ}[NeZero L]

theorem actualWindowWeight_support (W:BoxcarWidths L)(t:ZMod L)
    (ht:actualWindowWeight L t≠0):t.val≤L/8:=by
  have H: ((ZMod.finEquiv L).symm t).val=t.val:=by
    cases L with
    | zero=>exact (NeZero.ne 0 rfl).elim
    | succ n=>rfl
  by_contra hn
  apply ht
  unfold actualWindowWeight
  apply boxcarWindow_support
  rw [H]
  exact W.support_small.trans_lt (lt_of_not_ge hn)

omit [CompleteSpace H] in
theorem windowAverage_covariance_lower (W:BoxcarWidths L)(h:ZMod L→H)
    (τhalf:H≃ₗᵢ[ℂ]H)(c:ℝ)
    (hpair:∀t s:ZMod L,actualWindowWeight L t≠0→actualWindowWeight L s≠0→
      c≤(⟪h t,τhalf (h s)⟫_ℂ).re):
    (L:ℝ)^2*c≤(⟪windowAverage h,τhalf (windowAverage h)⟫_ℂ).re:=by
  let a:=actualWindowWeight L
  have hm:∑t:ZMod L,a t=1:=actualWindowWeight_mass W
  have hA:∀t,0≤a t:=actualWindowWeight_nonneg
  have h1:⟪windowAverage h,τhalf (windowAverage h)⟫_ℂ=
      (L:ℂ)^2*∑t:ZMod L,∑s:ZMod L,(a t:ℂ)*(a s:ℂ)*⟪h t,τhalf (h s)⟫_ℂ:=by
    unfold windowAverage
    simp only [map_smul,map_sum,inner_smul_left,inner_smul_right,Complex.conj_natCast,
      sum_inner,inner_sum,Complex.conj_ofReal]
    rw [pow_two, mul_assoc]
    congr 1
    simp only [a,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro s _
    ring
  rw [h1]
  have h2: ((L:ℂ)^2*∑t:ZMod L,∑s:ZMod L,(a t:ℂ)*(a s:ℂ)*⟪h t,τhalf (h s)⟫_ℂ).re=
      (L:ℝ)^2*∑t:ZMod L,∑s:ZMod L,a t*a s*(⟪h t,τhalf (h s)⟫_ℂ).re:=by
    simp [pow_two,Complex.mul_re,Complex.mul_im,Complex.re_sum]
  rw [h2]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hsum:∑t:ZMod L,∑s:ZMod L,a t*a s*c=c:=by
    simp_rw [mul_assoc,←Finset.mul_sum,←Finset.sum_mul,hm,one_mul]
  rw [←hsum]
  apply Finset.sum_le_sum
  intro t _
  apply Finset.sum_le_sum
  intro s _
  by_cases ht:a t=0
  · simp [ht]
  by_cases hs:a s=0
  · simp [hs]
  exact mul_le_mul_of_nonneg_left (hpair t s ht hs) (mul_nonneg (hA t) (hA s))

open TruthMines.Results.YangMills4DMassGap.RenyiAngle

variable {S:Fin 3→ℕ}[∀i,NeZero (S i)] {N:ℕ}
variable [∀i:Fin 4,NeZero ((Fin.cons L S:Fin 4→ℕ) i)]

omit [CompleteSpace H] in
/-- Actual finite Wilson half-period score covariance controls the
boxcar average once its Hilbert-space realization is given. -/
theorem original_window_covariance_lower (W:BoxcarWidths L)(h:ZMod L→H)
    (τhalf:H≃ₗᵢ[ℂ]H){b:ℝ}(hb:0<b){k:ℕ}(hL:L=2*k+2)
    (hrealize:∀t s:ZMod L,
      (⟪h t,τhalf (h s)⟫_ℂ).re=
        originalScoreCovariance (N:=N) (S:=S) b (((k+1:ℕ):ZMod L)+s-t)):
    (L:ℝ)^2*originalScoreCovariance (N:=N) (S:=S) b ((k+1:ℕ):ZMod L)≤
      (⟪windowAverage h,τhalf (windowAverage h)⟫_ℂ).re:=by
  apply windowAverage_covariance_lower W h τhalf
  intro t s ht hs
  have ht':t.val≤L/8:=actualWindowWeight_support W t ht
  have hs':s.val≤L/8:=actualWindowWeight_support W s hs
  have hlarge:=W.hL
  let u:=k+1+s.val-t.val
  have hu:1≤u:=by dsimp [u];omega
  have hu':u≤L-2:=by dsimp [u];omega
  have he:(u:ZMod L)=((k+1:ℕ):ZMod L)+s-t:=by
    dsimp [u]
    rw [Nat.cast_sub (by omega),Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  rw [hrealize,←he]
  exact originalScoreCovariance_half_minimum (N:=N) (S:=S) hb hL (by omega) hu hu'

end TruthMines.Results.YangMills4DMassGap.LogFrequency
end
