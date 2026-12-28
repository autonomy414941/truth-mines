module

public import TruthMines.Results.MetricVoting.ThreeTypes.Checks
public import TruthMines.Results.MetricVoting.TwoLevel.Boundary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Paying for the pair tests near the sharp singleton parameters

Normalize the three singletons and the total first weight on nonleaders to
sum to one. In order of decreasing singleton weights x,y,z the top shares
are C,B,A. The extra weights e₂,e₁,e₀ are indexed by the omitted leader.
A nonleader after two leaders on a ballot contributes to the delay of
at least the second of them. The total delay of z is bounded by its own
column. The other two delays are paid directly by the moment comparison.
-/

@[expose] public section

namespace TruthMines.MetricVoting.ThreeTypes

open TwoLevel

/-- Bounds from `Near` in Checks.lean with weights in decreasing order.
The corresponding centers are `xc` and `ac` in the integer verifier. -/
structure Box (x y z A B C L : ℝ) : Prop where
  xlo : 0.20894 ≤ x
  xhi : x ≤ 0.21294
  ylo : 0.19947 ≤ y
  yhi : y ≤ 0.20347
  zlo : 0.11885 ≤ z
  zhi : z ≤ 0.12285
  alo : 0.18091 ≤ A
  ahi : A ≤ 0.18391
  blo : 0.38658 ≤ B
  bhi : B ≤ 0.38958
  clo : 0.42801 ≤ C
  chi : C ≤ 0.43101
  total : A+B+C = 1
  llo : 0.556317685 ≤ L
  lhi : L ≤ 0.557

namespace Box
variable {x y z A B C L M r s : ℝ}

private theorem budget (h : Box x y z A B C L)
    (hm : 0.556317685*(1-A*z-B*y-C*x) ≤ M)
    {t₀ : ℝ} (hd : t₀ + M ≤ (1-A)*(1-z)-B*x-C*y) :
    (1-C)*x+t₀ ≤ 0.2246 ∧ C*y+t₀ ≤ 0.2 := by
  obtain ⟨xl,xh,yl,yh,zl,zh,al,ah,bl,bh,cl,ch,abc,_,_⟩ := h
  have K : (1-C)*x+t₀ ≤ 0.2246 := by
    have hx : 0 ≤ A+0.556317685*C := by linarith
    have hy : 0 ≤ C-0.556317685*B := by linarith
    have hz : 0 ≤ 1-A-0.556317685*A := by linarith
    linarith only [hm,hd,al,bh,abc,congrArg (fun u => u*x) abc,
      mul_nonneg hx (sub_nonneg.mpr xh),mul_nonneg hy (sub_nonneg.mpr yl),
      mul_nonneg hz (sub_nonneg.mpr zl)]
  refine ⟨K,?_⟩
  have h₁ := mul_le_mul ch yh (by linarith : 0 ≤ y) (by norm_num)
  have h₂ := mul_le_mul (show 0.56899 ≤ 1-C by linarith) xl (by norm_num)
    (by linarith : 0 ≤ 1-C)
  linarith only [K,h₁,h₂]

private theorem slopes (h : Box x y z A B C L)
    (hr : (1-x)*r = x-z+x*s) (hs : (1-x-y)*s = y-z) :
    0.12 ≤ r ∧ 0.12 ≤ s ∧ 0 < 1-L*(r+s) ∧
    0.2246*(1-L*(r+s)) ≤ L*(C-r*(1-C)) ∧
    0.2*(1-L*(r+s)) ≤ L*(B-s*C) := by
  obtain ⟨xl,xh,yl,yh,zl,zh,_,_,bl,_,cl,ch,_,ll,lh⟩ := h
  have he : 0 < 1-x := by linarith
  have ht : 0 < 1-x-y := by linarith
  have sl : 0.12 ≤ s := by apply le_of_mul_le_mul_left _ ht; linarith
  have sh : s ≤ 0.15 := by apply le_of_mul_le_mul_left _ ht; linarith
  have sn : 0 ≤ s := by linarith
  have xn : 0 ≤ x := by linarith
  have rl : 0.12 ≤ r := by
    apply le_of_mul_le_mul_left _ he
    linarith [mul_le_mul xl sl (by norm_num) xn]
  have rh : r ≤ 0.17 := by
    apply le_of_mul_le_mul_left _ he
    linarith [mul_le_mul xh sh sn (by norm_num)]
  have rn : 0 ≤ r := by linarith
  have U := mul_le_mul lh (show r+s ≤ 0.32 by linarith)
    (by linarith : 0 ≤ r+s) (by norm_num)
  have V := mul_le_mul ll (show 0.24 ≤ r+s by linarith) (by norm_num)
    (by linarith : 0 ≤ L)
  refine ⟨rl,sl,by linarith,?_,?_⟩
  · have h₁ : 0.78706*r ≤ 0.09409+0.21294*s := by
      linarith only [hr,xh,zl,mul_le_mul_of_nonneg_right xh rn,
        mul_le_mul_of_nonneg_right xh sn]
    have h₂ : 0.78706*r ≤ 0.01347+0.80053*s := by
      linarith only [hr,hs,xh,yl,mul_le_mul_of_nonneg_right xh rn,
        mul_le_mul_of_nonneg_right yl sn]
    have cn : 0 ≤ C-r*(1-C) := by
      linarith [mul_nonneg rn (show 0 ≤ C by linarith)]
    linarith only [h₁,h₂,cl,mul_le_mul_of_nonneg_left cl rn,
      mul_le_mul_of_nonneg_right ll cn,
      mul_le_mul_of_nonneg_right ll (add_nonneg rn sn)]
  · have h₁ := mul_le_mul sh ch (show 0 ≤ C by linarith) (by norm_num)
    have h₂ : 0 ≤ B-s*C := by linarith
    linarith only [bl,h₁,V,mul_le_mul_of_nonneg_right ll h₂]

/-- Comparison with the sharp two-level formula. The delay of the two larger
leaders can pay for every pair test. Only the smallest leader's delay t₀
needs an additional bound. -/
theorem impossible (h : Box x y z A B C L) (hf : Family 0 (1+2*L))
    {t₀ t₁ t₂ e₀ e₁ e₂ E : ℝ}
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (he₀ : 0 ≤ e₀) (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂)
    (hc : M = L*(1-A*z-B*y-C*x+A*e₀+B*e₁+C*e₂))
    (hm : 2*E = 1-x^2-y^2-z^2)
    (h₀ : t₀ + M ≤ (1-A)*(1-z)-B*x-C*y)
    (h₁ : t₁ + M ≤ (1-B)*(1-y)-A*x+C*e₁)
    (h₂ : t₂ + M ≤ (1-C)*(1-x)+(1-C)*e₂)
    (bad : M < E + ((1-C)*x+t₀)*e₂ + (C*y+t₀)*e₁ + 0.00032*(t₁+t₂)) :
    False := by
  have hp : 0 < 1-x-y := by linarith only [h.xhi,h.yhi]
  have hx : 0 < 1-x := by linarith only [h.xhi]
  have hL : 0 < L := by linarith only [h.llo]
  have ha : 0 ≤ A := by linarith only [h.alo]
  have hb : 0 ≤ B := by linarith only [h.blo]
  have hg : 0 ≤ C := by linarith only [h.clo]
  have mlo : 0.556317685*(1-A*z-B*y-C*x) ≤ M := by
    have hg₀ : 0 ≤ 1-A*z-B*y-C*x := by
      linarith only [h.total, mul_le_mul_of_nonneg_left h.zhi ha,
        mul_le_mul_of_nonneg_left h.yhi hb,mul_le_mul_of_nonneg_left h.xhi hg,ha,hb,hg]
    rw [hc]
    apply (mul_le_mul_of_nonneg_right h.llo hg₀).trans
    apply mul_le_mul_of_nonneg_left _ hL.le
    linarith only [mul_nonneg ha he₀,mul_nonneg hb he₁,mul_nonneg hg he₂]
  obtain ⟨kd,kb⟩ := h.budget mlo h₀
  let s := (y-z)/(1-x-y)
  let r := (x-z+x*s)/(1-x)
  have hs : (1-x-y)*s = y-z := mul_div_cancel₀ _ hp.ne'
  have hr : (1-x)*r = x-z+x*s := mul_div_cancel₀ _ hx.ne'
  obtain ⟨rl,sl,hw,pr,ps⟩ := h.slopes hr hs
  have rn : 0 ≤ r := by linarith only [rl]
  have sn : 0 ≤ s := by linarith only [sl]
  let V := 1-x-y-z
  have w : Weights x y z V 0 := by
    have hn : 0 < z := by linarith only [h.zlo]
    exact ⟨le_rfl,by rw [zero_mul]; exact hn.le,
      by unfold V; linarith only [h.xhi,h.yhi,h.zhi],hn,
      by linarith only [h.zhi,h.ylo],by linarith only [h.yhi,h.xlo],by unfold V; ring⟩
  obtain ⟨a,b,c,p⟩ := w.point
  have env := family_envelope hf le_rfl (by norm_num) (Or.inr (by norm_num)) _ _ _ _ _ _ _ p
  have Ea : E = (1-x)*(1-a) := by linarith only [p.mean,hm]
  have Eb : (1-x-y)*b = a-y := by
    have := p.link
    unfold V at this
    linarith only [this]
  have ex : (1-x)*(C-a) ≤ E-M+(1-C)*e₂-t₂ := by linarith only [h₂,Ea]
  have ey : (1-x-y)*(B-b) ≤ E-M+x*(C-a)+C*e₁-t₁ := by
    linarith only [h₁,Ea,Eb,congrArg (fun u => u*x) h.total]
  have loss : (x-z)*(C-a)+(y-z)*(B-b) ≤
      (r+s)*(E-M)+r*((1-C)*e₂-t₂)+s*(C*e₁-t₁) := by
    linarith only [mul_le_mul_of_nonneg_left ex rn,mul_le_mul_of_nonneg_left ey sn,
      congrArg (fun u => u*(C-a)) hr,congrArg (fun u => u*(B-b)) hs]
  let W := 1-L*(r+s)
  have gap : W*(E-M) ≤ -L*(C-r*(1-C))*e₂ - L*(B-s*C)*e₁ - L*(r*t₂+s*t₁) := by
    unfold W
    linarith only [hc,env,Ea,mul_le_mul_of_nonneg_left loss hL.le,
      congrArg (fun u => L*z*u) h.total,mul_nonneg (mul_nonneg hL.le ha) he₀]
  have ws : W ≤ 1 := by unfold W; linarith only [mul_nonneg hL.le (add_nonneg rn sn)]
  have lr : 0.00032*W ≤ L*r := by
    linarith only [ws,mul_le_mul h.llo rl (by norm_num) hL.le]
  have ls : 0.00032*W ≤ L*s := by
    linarith only [ws,mul_le_mul h.llo sl (by norm_num) hL.le]
  have bad' : M < E+0.2246*e₂+0.2*e₁+0.00032*(t₁+t₂) := by
    linarith only [bad,mul_le_mul_of_nonneg_right kd he₂,mul_le_mul_of_nonneg_right kb he₁]
  change 0 < W at hw
  change 0.2246*W ≤ _ at pr
  change 0.2*W ≤ _ at ps
  linarith only [gap,mul_lt_mul_of_pos_left bad' hw,mul_le_mul_of_nonneg_right pr he₂,
    mul_le_mul_of_nonneg_right ps he₁,mul_le_mul_of_nonneg_right lr ht₂,
    mul_le_mul_of_nonneg_right ls ht₁]

end Box

end TruthMines.MetricVoting.ThreeTypes
