module

public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.MinimalLocus
public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.AreaGeodesicMetric
import Mathlib.Tactic

/-! # A genuine distance-realizing bridge through every minimal-locus point

The degenerate axes are kept by the original compact area
pseudometric. Concatenate two genuine distance geodesics and use
triangle equality at the prescribed point. The resulting curve is
an isometry of the real distance parameter, not a concatenation
with an assumed smooth juncture. -/
@[expose] public noncomputable section
open Set
open scoped ENNReal
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterAreaMetricEstimates.Comparison
local notation "Plane" => (ℝ × ℝ)

theorem minimizing_geodesic_through {μ:ℝ}{F:Fields}{D:Set Plane}
    (hD:Convex ℝ D)(hK:IsCompact D)(hF:ContinuousOn (completionDensity F) D)
    (a b p:D)(hp:p∈minimalLocus μ F D a.val b.val):
    let dist:=finiteAreaDistance μ F D a.val b.val
    let r:=finiteAreaDistance μ F D a.val p.val
    ∃γ:ℝ→D,γ r=p ∧
      (∀s∈Icc 0 dist,finiteAreaDistance μ F D a.val (γ s).val=s ∧
        finiteAreaDistance μ F D (γ s).val b.val=dist-s) ∧
      ∀s∈Icc 0 dist,∀t∈Icc 0 dist,
        finiteAreaDistance μ F D (γ s).val (γ t).val=|s-t| := by
  dsimp only
  let d(x y:D):ℝ:=finiteAreaDistance μ F D x.val y.val
  have d0(x y:D):0≤d x y:=ENNReal.toReal_nonneg
  have sym(x y:D):d x y=d y x:=by dsimp [d,finiteAreaDistance];rw [areaDistance_symm]
  have tri(x y z:D):d x z≤d x y+d y z:=finiteAreaDistance_triangle hD hK hF x.property y.property z.property
  have self(x:D):d x x=0:=by dsimp [d,finiteAreaDistance];rw [areaDistance_self x.property];rfl
  let r:=d a p
  let l:=d p b
  let L:=d a b
  have eq:r+l=L:=by
    change d a p+d b p=d a b at hp
    rwa [sym b p] at hp
  have r0:0≤r:=d0 _ _
  have l0:0≤l:=d0 _ _
  obtain ⟨g,hg,ig⟩:=exists_area_geodesic (μ:=μ) hD hK hF a p
  obtain ⟨h,hh,ih⟩:=exists_area_geodesic (μ:=μ) hD hK hF p b
  let left(s:ℝ):D:=if hs:s∈Icc 0 r then g ⟨s,hs⟩ else p
  let right(s:ℝ):D:=if hs:s-r∈Icc 0 l then h ⟨s-r,hs⟩ else p
  let γ(s:ℝ):D:=if s=r then p else if s<r then left s else right s
  have left_data(s:ℝ)(hs:s∈Icc 0 r):
      d a (left s)=s∧d (left s) p=r-s:=by
    rw [show left s=g ⟨s,hs⟩ from dite_eq_left hs]
    exact hg ⟨s,hs⟩
  have right_data(s:ℝ)(hs:s-r∈Icc 0 l):
      d p (right s)=s-r∧d (right s) b=l-(s-r):=by
    rw [show right s=h ⟨s-r,hs⟩ from dite_eq_left hs]
    exact hh ⟨s-r,hs⟩
  have at_r:γ r=p:=by simp [γ]
  have left_eq(s:ℝ)(hs:s<r):γ s=left s:=by simp [γ,hs,hs.ne]
  have right_eq(s:ℝ)(hs:r<s):γ s=right s:=by simp [γ,hs.ne',not_lt.mpr hs.le]
  have data(s:ℝ)(hs:s∈Icc 0 L):
      d a (γ s)=s∧d (γ s) b=L-s∧d (γ s) p=|s-r|:=by
    rcases lt_trichotomy s r with lt|same|gt
    · rw [left_eq s lt]
      obtain ⟨A,B⟩:=left_data s ⟨hs.1,lt.le⟩
      rw [abs_of_nonpos (sub_nonpos.mpr lt.le)]
      have U:=tri (left s) p b
      have V:=tri a (left s) b
      change d (left s) b≤d (left s) p+l at U
      change L≤d a (left s)+d (left s) b at V
      exact ⟨A,by linarith only [A,B,U,V,eq],by linarith only [B]⟩
    · subst s
      rw [at_r,self,sub_self,abs_zero]
      exact ⟨rfl,by change l=L-r;linarith only [eq],rfl⟩
    · rw [right_eq s gt]
      have ht:s-r∈Icc 0 l:=⟨sub_nonneg.mpr gt.le,by linarith only [hs.2,eq]⟩
      obtain ⟨A,B⟩:=right_data s ht
      have U:=tri a p (right s)
      have V:=tri a (right s) b
      change d a (right s)≤r+d p (right s) at U
      change L≤d a (right s)+d (right s) b at V
      rw [abs_of_nonneg (sub_nonneg.mpr gt.le),sym (right s) p,A]
      exact ⟨by linarith only [A,B,U,V,eq],by linarith only [eq,B],rfl⟩
  have left_iso(s t:ℝ)(hs:s∈Icc 0 r)(ht:t∈Icc 0 r):d (left s) (left t)=|s-t|:=by
    rw [show left s=g ⟨s,hs⟩ from dite_eq_left hs,show left t=g ⟨t,ht⟩ from dite_eq_left ht]
    exact ig ⟨s,hs⟩ ⟨t,ht⟩
  have right_iso(s t:ℝ)(hs:s-r∈Icc 0 l)(ht:t-r∈Icc 0 l):d (right s) (right t)=|s-t|:=by
    have E:=ih ⟨s-r,hs⟩ ⟨t-r,ht⟩
    simp only [] at E
    rw [show s-r-(t-r)=s-t by ring] at E
    rw [show right s=h ⟨s-r,hs⟩ from dite_eq_left hs,show right t=h ⟨t-r,ht⟩ from dite_eq_left ht]
    exact E
  have isom(s t:ℝ)(hs:s∈Icc 0 L)(ht:t∈Icc 0 L)(st:s≤t):d (γ s) (γ t)=|s-t|:=by
    have A:=data s hs
    have B:=data t ht
    have lower:=tri a (γ s) (γ t)
    rw [A.1,B.1] at lower
    rw [abs_of_nonpos (sub_nonpos.mpr st)]
    apply le_antisymm ?_ (by linarith only [lower])
    by_cases tr:t<r
    · have sr:s<r:=st.trans_lt tr
      rw [left_eq s sr,left_eq t tr,left_iso s t ⟨hs.1,sr.le⟩ ⟨ht.1,tr.le⟩,
        abs_of_nonpos (sub_nonpos.mpr st)]
    · by_cases rs:r<s
      · have rt:r<t:=rs.trans_le st
        rw [right_eq s rs,right_eq t rt,right_iso s t ⟨sub_nonneg.mpr rs.le,by linarith only [hs.2,eq]⟩
          ⟨sub_nonneg.mpr rt.le,by linarith only [ht.2,eq]⟩,abs_of_nonpos (sub_nonpos.mpr st)]
      · have H:=tri (γ s) p (γ t)
        rw [A.2.2,sym p (γ t),B.2.2,abs_of_nonpos (sub_nonpos.mpr (not_lt.mp rs)),
          abs_of_nonneg (sub_nonneg.mpr (not_lt.mp tr))] at H
        linarith only [H]
  refine ⟨γ,at_r,fun s hs=>(data s hs).imp_right And.left,?_⟩
  intro s hs t ht
  change d (γ s) (γ t)=|s-t|
  rcases le_total s t with st|ts
  · exact isom s t hs ht st
  · rw [sym (γ s) (γ t),isom t s ht hs ts,abs_sub_comm]

end TruthMines.Results.KerrDeSitterAreaMetricEstimates.Comparison
