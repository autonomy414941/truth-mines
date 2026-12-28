module

public import TruthMines.Results.MetricVoting.ThreeTypes.Localization
public import TruthMines.Results.MetricVoting.ThreeTypes.Layout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Coupling parameters throughout the box -/

@[expose] public section

namespace TruthMines.MetricVoting.ThreeTypes

open TwoLevel

variable {x y z v a b c k g D r M : ℝ}

private theorem product {l u m t : ℝ} (h : l ≤ x ∧ x ≤ u) (h' : m ≤ y ∧ y ≤ t)
    (hl : 0 ≤ l) (hm : 0 ≤ m) : l*m ≤ x*y ∧ x*y ≤ u*t :=
  ⟨mul_le_mul h.1 h'.1 hm (hl.trans h.1),mul_le_mul h.2 h'.2 (hm.trans h'.1)
    (hl.trans (h.1.trans h.2))⟩

/-- Bounds on the two frequencies appearing in the cleared equations. -/
theorem Region.ranges (h : Region x y z) (p : Point x y z v 0 a b c)
    (eq : 2*M=1-x^2-y^2-z^2) :
    (0.46613 ≤ v ∧ v ≤ 0.46734) ∧ (0.45004 ≤ M ∧ M ≤ 0.45027) ∧
    (0.4292 ≤ a ∧ a ≤ 0.4298) ∧ (0.3869 ≤ b ∧ b ≤ 0.3893) := by
  obtain ⟨xl,xh,yl,yh,zl,zh⟩ := h
  have xx := product ⟨xl,xh⟩ ⟨xl,xh⟩ (by norm_num) (by norm_num)
  have yy := product ⟨yl,yh⟩ ⟨yl,yh⟩ (by norm_num) (by norm_num)
  have zz := product ⟨zl,zh⟩ ⟨zl,zh⟩ (by norm_num) (by norm_num)
  have hm : 0.45004 ≤ M ∧ M ≤ 0.45027 := by
    constructor <;> linarith only [xx,yy,zz,eq]
  have ma : M = (1-x)*(1-a) := by
    have e := p.mean
    simp only [zero_mul,sub_zero] at e
    linarith only [eq,e]
  have ha : 0.4292 ≤ a ∧ a ≤ 0.4298 := by
    constructor <;> apply le_of_mul_le_mul_left _ p.pos.1 <;> linarith only [ma,hm,xl,xh]
  have tot := p.total
  have hb : 0.3869 ≤ b ∧ b ≤ 0.3893 := by
    constructor <;> apply le_of_mul_le_mul_left _ p.pos.2 <;>
      linarith only [tot,p.link,ha,xl,xh,yl,yh]
  exact ⟨⟨by linarith,by linarith⟩,hm,ha,hb⟩

theorem Region.split_range (h : Region x y z) (p : Point x y z v 0 a b c)
    (eq : 2*M=1-x^2-y^2-z^2) (cut : M = a*(x+v)+b*(y+v*k)) (gap : g*v=b*z) :
    (0.439 ≤ k ∧ k ≤ 0.455) ∧ (0.0998 ≤ g ∧ g ≤ 0.1012) := by
  obtain ⟨hv,hm,ha,hb⟩ := h.ranges p eq
  have xv : 0.210742+0.46613 ≤ x+v ∧ x+v ≤ 0.211142+0.46734 :=
    ⟨add_le_add h.xlo hv.1,add_le_add h.xhi hv.2⟩
  have ax := product ha xv (by norm_num) (by norm_num)
  have by' := product hb ⟨h.ylo,h.yhi⟩ (by norm_num) (by norm_num)
  have bz := product hb ⟨h.zlo,h.zhi⟩ (by norm_num) (by norm_num)
  have bv := product hb hv (by norm_num) (by norm_num)
  have pos : 0 < b*v := by linarith only [bv]
  constructor
  · constructor <;> apply le_of_mul_le_mul_left _ pos <;>
      linarith only [cut,ax,by',bv,hm]
  constructor <;> apply le_of_mul_le_mul_left _ (show 0 < v by linarith only [hv]) <;>
    linarith only [bz,gap,hv]

theorem make_layout (ha : 0.4292 ≤ a ∧ a ≤ 0.4298) (hb : 0.3869 ≤ b ∧ b ≤ 0.3893)
    (hk : 0.439 ≤ k ∧ k ≤ 0.455) (hg : 0.0998 ≤ g ∧ g ≤ 0.1012)
    (tot : a+b+c=1) (goal : 2*D=1+2*g*(1-k))
    (endpt : r = 2*D-2*a+(a-b)*k-c) : Layout a b c k g D r := by
  have hc : 0.1809 ≤ c ∧ c ≤ 0.1839 := by constructor <;> linarith
  have hl : 0.545 ≤ 1-k ∧ 1-k ≤ 0.561 := by constructor <;> linarith
  have ab : 0.0399 ≤ a-b ∧ a-b ≤ 0.0429 := by constructor <;> linarith
  have gl := product hg hl (by norm_num) (by norm_num)
  have abk := product ab hk (by norm_num) (by norm_num)
  have hd : 0.55439 ≤ D ∧ D ≤ 0.55678 := by constructor <;> linarith only [goal,gl]
  have hr : 0.082 ≤ r ∧ r ≤ 0.094 := by constructor <;> linarith only [endpt,hd,ha,hc,abk]
  have cl := product hl hc (by norm_num) (by norm_num)
  have ak := product ha hk (by norm_num) (by norm_num)
  have bk := product hb hk (by norm_num) (by norm_num)
  have al := product ha hl (by norm_num) (by norm_num)
  have bl := product hb hl (by norm_num) (by norm_num)
  refine ⟨?_,?_,?_,tot,?_,?_,?_,?_,goal,?_,?_,?_,?_,?_,?_,?_⟩
  · linarith only [ha]
  · linarith only [hb]
  · linarith only [hc]
  · linarith only [hk]
  · linarith only [hk]
  · linarith only [hr]
  · linarith only [hr,cl]
  · linarith only [endpt]
  · linarith only [hd,al,hr,ak]
  · linarith only [hd,al,hr,bk]
  · linarith only [hd,al,hc]
  · linarith only [hd,bk,hg,al]
  · linarith only [hd,bk,hg,bl]
  · linarith only [hd,bk,hg,hc]

end TruthMines.MetricVoting.ThreeTypes
