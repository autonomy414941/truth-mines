module

public import TruthMines.Results.MetricVoting.ThreeTypes.Parameters
public import TruthMines.Results.MetricVoting.ThreeTypes.Force
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The three-ranking construction attains the full two-level lower threshold -/

@[expose] public section

namespace TruthMines.MetricVoting.ThreeTypes

open TwoLevel

variable {x y z v a b c k g D r M R : ℝ}

/-- Weighting the three leading columns and the limiting tail by their own
weights counts each pair once. The diffuse tail has zero collision mass. -/
private theorem tail_identity (vp : 0 < v) (sum : x+y+z+v=1)
    (abc : a+b+c=1) (mean : 2*M=1-x^2-y^2-z^2)
    (X : M = (b+c)*(y+z+v)) (Y : M = a*(x+z+v)+c*(z+v))
    (Z : M = a*(x+v)+b*(y+v*k))
    (gap : g*v=b*z) (goal : 2*D=1+2*g*(1-k)) :
    M = a*x+b*y+c*z+v*D := by
  have ht : v*D = v/2+b*z*(1-k) := by
    linarith only [congrArg (fun q : ℝ => q*v) goal,congrArg (fun q : ℝ => q*(1-k)) gap]
  have eq : x*M+y*M+z*M+v*(a*x+b*y+c*z+v*D) =
      x*y+x*z+y*z+v*(x+y+z)+v^2/2 := by
    rw [ht]
    linarith only [congrArg (fun q : ℝ => q*x) X,congrArg (fun q : ℝ => q*y) Y,
      congrArg (fun q : ℝ => q*z) Z,
      congrArg (fun q : ℝ => q*(x*y+x*z+y*z+v*(x+y+z))) abc]
  apply mul_left_cancel₀ vp.ne'
  linarith only [eq,mean,congrArg (fun q : ℝ => q^2) sum,congrArg (fun q : ℝ => q*M) sum]

theorem Region.plan (h : Region x y z) (p : Point x y z v 0 a b c)
    (eq : 2*M=1-x^2-y^2-z^2) :
    ∃ k g D r, Plan x y z v a b (1-a-b) k g D r M := by
  obtain ⟨hv,_,ha,hb⟩ := h.ranges p eq
  have vp : 0 < v := by linarith only [hv]
  have bp : 0 < b := by linarith only [hb]
  let k := (M-a*(x+v)-b*y)/(b*v)
  let g := b*z/v
  let D := 1/2+g*(1-k)
  let r := 2*D-2*a+(a-b)*k-(1-a-b)
  have cut : M = a*(x+v)+b*(y+v*k) := by
    have e : k*(b*v) = M-a*(x+v)-b*y := div_mul_cancel₀ _ (mul_pos bp vp).ne'
    linarith only [e]
  have gap : g*v=b*z := div_mul_cancel₀ _ vp.ne'
  have goal : 2*D=1+2*g*(1-k) := by unfold D; ring
  obtain ⟨hk,hg⟩ := h.split_range p eq cut gap
  have abc : a+b+(1-a-b)=1 := by ring
  have layout := make_layout ha hb hk hg abc goal (show r = _ from rfl)
  have ma : M = (1-x)*(1-a) := by
    have me := p.mean
    simp only [zero_mul,sub_zero] at me
    linarith only [eq,me]
  have X : M = (b+(1-a-b))*(y+z+v) := by
    rw [show y+z+v=1-x by linarith only [p.total],ma]
    ring
  have Y : M = a*(x+z+v)+(1-a-b)*(z+v) := by
    linarith only [ma,p.total,p.link]
  exact ⟨k,g,D,r,layout,p.zp.le.trans (p.zy.trans p.yx),p.zp.le.trans p.zy,
    p.zp.le,vp,p.total,gap,X,Y,cut,tail_identity vp p.total abc eq X Y cut gap goal⟩

theorem Region.force (h : Region x y z) (p : Point x y z v 0 a b c) (att : Equidistant R) :
    1-x^2-y^2-z^2 ≤ (max R 2-1)*(1-z-(x-z)*a-(y-z)*b) := by
  obtain ⟨_,_,_,_,s⟩ := h.plan p (show 2*((1-x^2-y^2-z^2)/2)=_ by ring)
  linarith only [s.force att]

theorem strict_lower (att : Equidistant R) : 2.11263537 < R := by
  have w : TwoLevel.Weights 0.210942 0.201474 0.120847 0.466737 0 :=
    ⟨le_rfl,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
  have h : Region 0.210942 0.201474 0.120847 := by constructor <;> norm_num
  obtain ⟨a,b,c,p⟩ := w.point
  have he : 2.11263537 < max R 2 := by
    apply lt_of_mul_lt_mul_right _ p.denom.le
    linarith only [p.ea,p.eb,h.force p att]
  rcases lt_max_iff.mp he with h|h
  · exact h
  norm_num at h

theorem necessary (h : Equidistant R) : TwoLevel.Family 0 R := by
  have lb := strict_lower h
  intro x y z v a b c hv hz hu hy hx ht _ _ _ _ _ _ ha hb hc
  have p : Point x y z v 0 a b c := ⟨⟨le_rfl,hu,hv,hz,hy,hx,ht⟩,ha,hb,hc⟩
  suffices 1-x^2-y^2-z^2 ≤ (R-1)*(1-z-(x-z)*a-(y-z)*b) by linarith
  rcases le_or_gt (1-x^2-y^2-z^2) (1.11263537*(1-z-(x-z)*a-(y-z)*b)) with le|gt
  · exact le.trans (mul_le_mul_of_nonneg_right (by linarith only [lb]) p.denom.le)
  simpa only [max_eq_left (show 2 ≤ R by linarith only [lb])] using (localize p gt).force p h

end TruthMines.MetricVoting.ThreeTypes
