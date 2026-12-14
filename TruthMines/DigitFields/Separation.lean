module

public import TruthMines.DigitFields.Cones

/-!
# Separation of leading terms

Only the two intervals at the top rate have to be disjoint.
Enlarging the dilation makes their gap exceed the fixed losses
from all possible changes of basis in the rational tables.
-/

@[expose] public section
noncomputable section

namespace TruthMines.DigitFields

open Core.NumberTheory Arith Transcendence IndependentBases DigitIndependence LowComplexityNumbers MahlerPeriods Cobham PadicDynamics Filter Real Topology
open scoped Classical

open MahlerPeriods.Digits BetaExpansions

private theorem cone_gap {C D U L H L' H' M W : ℝ} (hC : 0 ≤ C)
    (h : W+2*C*M < D*(L'-H)) :
    Apart (Cone C (D*U) (D*L) (D*H)) (Cone C (D*U) (D*L') (D*H')) (D*U-M) W := by
  rintro a b c e ⟨_,_,hb⟩ ⟨_,he,_⟩ ha hc
  apply lt_of_lt_of_le _ (neg_le_abs _)
  have h₁ := mul_le_mul_of_nonneg_left (show D*U-a ≤ M by linarith) hC
  have h₂ := mul_le_mul_of_nonneg_left (show D*U-c ≤ M by linarith) hC
  linarith

variable [σ : Sampling] {x y : Limit} {w : Place ℚ} {C U L H L' H' : ℝ}

theorem Good.separate (hx : Good w C x U L H) (hy : Good w C y U L' H') (hC : 0 ≤ C)
    (hh : H < L') (hl : Level U x) : ¬Small U (x-y) := by
  rintro ⟨z,c,hz,hc,hz'⟩
  obtain ⟨u,hcu,hu⟩ := exists_between hc
  have hs : Small u (x-y) := ⟨z,c,hz,hcu,hz'⟩
  obtain ⟨A,iA,K,hK,hx⟩ := hx
  obtain ⟨B,iB,T,hT,hy⟩ := hy
  let v := realPlace
  let N := (Fintype.card (A ⊕ B) : ℝ)
  let J := (N+1)*(K+T)
  have hJ : 0 < J := by dsimp [J,N]; positivity
  let M := (1+J)/v.weight
  let S := (4+J+4*N*J)/v.weight+1
  let d := (8*N*J+3)/w.weight
  have hM : J < v.weight * M := by
    rw [show v.weight * M = 1+J from mul_div_cancel₀ _ v.weight_pos.ne']
    linarith
  have hS : 3 + J + 4*N*J < v.weight * (S-1) := by
    dsimp only [S]
    rw [add_sub_cancel_right,mul_div_cancel₀ _ v.weight_pos.ne']
    linarith
  have hd : 0 ≤ d := by
    have := w.weight_pos
    dsimp [d,N]
    positivity
  have hd' : 8*N*J + 2 < w.weight * d := by
    dsimp only [d]
    rw [mul_div_cancel₀ _ w.weight_pos.ne']
    linarith
  obtain ⟨D,hD⟩ := exists_nat_gt (max 0 (max ((M+S)/(U-u)) ((N*d+2*C*M)/(L'-H))))
  obtain ⟨h₀,h₁,h₂⟩ := (show 0 < (D:ℝ) ∧ M+S < D*(U-u) ∧ N*d+2*C*M < D*(L'-H) by
    simpa only [max_lt_iff,div_lt_iff₀ (sub_pos.mpr hu),div_lt_iff₀ (sub_pos.mpr hh)] using hD)
  obtain ⟨τ,⟨f⟩⟩ := dilate σ D (by exact_mod_cast h₀)
  let R := D*U - M
  obtain ⟨s,a,hs',ha,hea⟩ := hx f (min (R-S) (D*U))
  obtain ⟨t,b,ht',hb,heb⟩ := hy f (min (R-S) (D*U))
  have hs'' := (f.small hs).mono (show D*u ≤ R-S by dsimp [R]; linarith)
  rw [map_sub] at hs''
  have he := hs''.sub ((hea.sub heb).mono (min_le_left ..))
  rw [show f.hom x - f.hom y - (f.hom x - a - (f.hom y - b)) = a-b by ring] at he
  have h := separation hJ ((hs'.sum ht' hK hT).budget (add_pos hK hT)) hM hS hd hd'
    (left_table ha t) (right_table s hb) (cone_gap hC h₂) he
  have he' := (hea.mono (min_le_right ..)).add
    (h.mono (show M+R ≤ D*U by dsimp [R]; linarith))
  rw [sub_add_cancel] at he'
  exact (f.level hl).not_small he'

end TruthMines.DigitFields
