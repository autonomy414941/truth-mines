module

public import TruthMines.Results.FewDistances.ThreeDistance64.DirectionArithmetic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! # The quantitative large-epsilon half-turn budget -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

/-- Combining the three opposite-side pairs gives strictly less than
twelve units of allowed variation in any half-turn. -/
theorem large_epsilon_half_turn_budget {eps l A : ℝ} (he : 5/33≤eps) (he' : eps≤1/3)
    (hel : eps≤l) (hl : 2*l≤1-eps) (hA : A≤eps+l) :
    3+A*(2/eps+1/l)≤837/70 := by
  have hE : 0<eps := lt_of_lt_of_le (by norm_num) he
  have hL : 0<l := hE.trans_le hel
  let L := (1-eps)/2
  have hlL : l≤L := by dsimp [L]; linarith only [hl]
  have hLp : 0<L := hL.trans_le hlL
  have hA' : A*(2/eps+1/l)≤(eps+l)*(2/eps+1/l) :=
    mul_le_mul_of_nonneg_right hA (by positivity)
  have hfirst : 3+(eps+l)*(2/eps+1/l)=6+2*l/eps+eps/l := by
    field_simp [hE.ne',hL.ne'] <;> ring
  have hmul : eps*eps≤2*L*l := by
    have h1 := mul_le_mul hel (hel.trans hlL) hE.le hL.le
    nlinarith only [h1, mul_nonneg hLp.le hL.le]
  have heq : (6+2*L/eps+eps/L)-(6+2*l/eps+eps/l)=
      (L-l)*(2*L*l-eps*eps)/(eps*l*L) := by
    field_simp [hE.ne',hL.ne',hLp.ne'] <;> ring
  have hmon : 6+2*l/eps+eps/l≤6+2*L/eps+eps/L := by
    have hnon : 0≤(L-l)*(2*L*l-eps*eps)/(eps*l*L) :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr hlL) (sub_nonneg.mpr hmul)) (by positivity)
    linarith only [heq,hnon]
  have ht1 : 0<1-eps := by linarith only [he']
  have hsecond : 6+2*L/eps+eps/L=5+1/eps+2*eps/(1-eps) := by
    dsimp [L]
    field_simp [hE.ne',ht1.ne'] <;> ring
  let lo : ℝ := 5/33
  have hlo : 0<lo := by norm_num [lo]
  have hlo' : 0<1-lo := by norm_num [lo]
  have hbound : 0≤(1-lo)*(1-eps)-2*lo*eps := by
    have hL1 : (2/3:ℝ)≤1-lo := by norm_num [lo]
    have hE1 : (2/3:ℝ)≤1-eps := by linarith only [he']
    have h₁ := mul_le_mul hL1 hE1 (by norm_num : (0:ℝ)≤2/3) hlo'.le
    have h₂ := mul_le_mul (show lo≤1/3 by norm_num [lo]) he' hE.le (by norm_num : (0:ℝ)≤1/3)
    norm_num at h₁ h₂
    change 0≤(1-(5/33:ℝ))*(1-eps)-2*(5/33)*eps
    norm_num at h₁ h₂ ⊢
    linarith only [h₁,h₂]
  have hdiff : (5+1/lo+2*lo/(1-lo))-(5+1/eps+2*eps/(1-eps))=
      (eps-lo)*((1-lo)*(1-eps)-2*lo*eps)/(lo*eps*(1-lo)*(1-eps)) := by
    field_simp [hE.ne',hlo.ne',hlo'.ne',ht1.ne'] <;> ring
  have hnon' : 0≤(eps-lo)*((1-lo)*(1-eps)-2*lo*eps)/(lo*eps*(1-lo)*(1-eps)) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr he) hbound) (by positivity)
  have hnum : 5+1/lo+2*lo/(1-lo)=(837/70:ℝ) := by norm_num [lo]
  linarith only [hA',hfirst,hmon,hsecond,hdiff,hnon',hnum]

end TruthMines.FewDistances.ThreeDistance64
