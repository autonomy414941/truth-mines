module

public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Tactic

/-! # A short regular reflected geodesic cannot recross a fixed edge

The normal coordinate of a geodesic in a smooth reflection-even metric
satisfies a scalar homogeneous equation with bounded coefficients.
When the velocity is small, the derivative coefficient is O(v) and
the positional coefficient O(v²). A two-zero estimate from Rolle's
theorem excludes any nonzero excursion between two edge crossings.
This provides local half-domain convexity without invoking a
geodesic convexity theorem for a singular metric. -/
@[expose] public noncomputable section
open Set
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

theorem short_zero_pair_rigidity {a b c:ℝ} (ab:a<b) (len:b-a≤1) (c0:0≤c) (cs:(b-a)*(2*c)<1)
    {f u v:ℝ→ℝ} (df:∀t∈Icc a b,HasDerivAt f (u t) t)
    (du:∀t∈Icc a b,HasDerivAt u (v t) t)
    (eqn:∀t∈Icc a b,|v t|≤c*(|u t|+|f t|))
    {x z:ℝ}(hx:x∈Icc a b)(hz:z∈Icc a b)(fx:f x=0)(uz:u z=0) :
    ∀t∈Icc a b,f t=0 := by
  have U:ContinuousOn u (Icc a b):=fun t ht=>(du t ht).continuousAt.continuousWithinAt
  obtain ⟨s,hs,hmax⟩:=isCompact_Icc.exists_isMaxOn ⟨a,left_mem_Icc.2 ab.le⟩ U.abs
  let M:=|u s|
  have M0:0≤M:=abs_nonneg _
  have ub(t:ℝ)(ht:t∈Icc a b):|u t|≤M:=hmax ht
  have fbnd(t:ℝ)(ht:t∈Icc a b):|f t|≤M := by
    have H:=Convex.norm_image_sub_le_of_norm_deriv_le
      (s:=Icc a b) (f:=f) (C:=M) (fun t ht=>(df t ht).differentiableAt)
      (fun t ht=>by rw [(df t ht).deriv,Real.norm_eq_abs];exact ub t ht)
      (convex_Icc a b) hx ht
    rw [fx,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs] at H
    have D:|t-x|≤1:=abs_le.2 ⟨by linarith only [len,ht.1,hx.2],by linarith only [len,ht.2,hx.1]⟩
    exact H.trans (by nlinarith only [mul_nonneg M0 (sub_nonneg.mpr D)])
  have vb(t:ℝ)(ht:t∈Icc a b):|v t|≤(2*c)*M := by
    calc _ ≤ c*(|u t|+|f t|):=eqn t ht
         _ ≤ c*(M+M):=mul_le_mul_of_nonneg_left (add_le_add (ub t ht) (fbnd t ht)) c0
         _ = _ := by ring
  have H:=Convex.norm_image_sub_le_of_norm_deriv_le
    (s:=Icc a b) (f:=u) (C:=(2*c)*M) (fun t ht=>(du t ht).differentiableAt)
    (fun t ht=>by rw [(du t ht).deriv,Real.norm_eq_abs];exact vb t ht)
    (convex_Icc a b) hz hs
  rw [uz,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs] at H
  have d:|s-z|≤b-a := abs_le.2 ⟨by linarith only [hs.1,hz.2],by linarith only [hs.2,hz.1]⟩
  have HM:M≤((b-a)*(2*c))*M := H.trans (by
    calc (2*c)*M*|s-z|≤(2*c)*M*(b-a):=mul_le_mul_of_nonneg_left d (by positivity)
       _ = _ :=by ring)
  have zM:M=0:=by
    by_contra hn
    have H:=mul_lt_mul_of_pos_right cs (lt_of_le_of_ne M0 (Ne.symm hn))
    linarith only [HM,H]
  intro t ht
  have A:=fbnd t ht
  rw [zM] at A
  exact abs_eq_zero.1 (le_antisymm A (abs_nonneg _))

theorem short_two_zero_rigidity {a b c:ℝ} (ab:a<b) (len:b-a≤1) (c0:0≤c) (cs:2*c<1)
    {f u v:ℝ→ℝ} (df:∀t∈Icc a b,HasDerivAt f (u t) t)
    (du:∀t∈Icc a b,HasDerivAt u (v t) t)
    (eqn:∀t∈Icc a b,|v t|≤c*(|u t|+|f t|)) (fa:f a=0) (fb:f b=0) :
    ∀t∈Icc a b,f t=0 := by
  have F:ContinuousOn f (Icc a b):=fun t ht=>(df t ht).continuousAt.continuousWithinAt
  obtain ⟨z,hz,dz⟩:=exists_deriv_eq_zero (f:=f) ab F (fa.trans fb.symm)
  have hz':z∈Icc a b:=Ioo_subset_Icc_self hz
  have uz:u z=0:=(df z hz').deriv.symm.trans dz
  exact short_zero_pair_rigidity ab len c0
    ((mul_le_mul_of_nonneg_right len (by positivity : 0≤2*c)).trans_lt (by simpa using cs))
    df du eqn (left_mem_Icc.2 ab.le) hz' fa uz

/-- In particular, when both endpoints lie on the same closed half-plane
side, no negative excursion is possible for this short scalar normal
equation. -/
theorem short_reflected_coordinate_nonnegative {c:ℝ} (c0:0≤c) (cs:2*c<1)
    {f u v:ℝ→ℝ} (df:∀t∈Icc (0:ℝ) 1,HasDerivAt f (u t) t)
    (du:∀t∈Icc (0:ℝ) 1,HasDerivAt u (v t) t)
    (eqn:∀t∈Icc (0:ℝ) 1,|v t|≤c*(|u t|+|f t|)) (f0:0≤f 0) (f1:0≤f 1) :
    ∀t∈Icc (0:ℝ) 1,0≤f t := by
  intro t ht
  by_contra! neg
  have t0:0<t := lt_of_le_of_ne ht.1 (fun e=>by subst t;linarith)
  have t1:t<1 := lt_of_le_of_ne ht.2 (fun e=>by subst t;linarith)
  have ft:ContinuousOn f (Icc (0:ℝ) 1):=fun s hs=>(df s hs).continuousAt.continuousWithinAt
  have F0:ContinuousOn f (Icc (0:ℝ) t):=ft.mono (Icc_subset_Icc_right ht.2)
  have F1:ContinuousOn f (Icc t (1:ℝ)):=ft.mono (Icc_subset_Icc_left ht.1)
  obtain ⟨a,ha,hfa⟩:=intermediate_value_Icc' t0.le F0 (show 0∈Icc (f t) (f 0) from ⟨neg.le,f0⟩)
  obtain ⟨b,hb,hfb⟩:=intermediate_value_Icc t1.le F1 (show 0∈Icc (f t) (f 1) from ⟨neg.le,f1⟩)
  have ab:a<b:=by
    have a':a<t:=lt_of_le_of_ne ha.2 (fun e=>by rw [e] at hfa;linarith)
    have b':t<b:=lt_of_le_of_ne hb.1 (fun e=>by rw [←e] at hfb;linarith)
    exact a'.trans b'
  have sub:Icc a b⊆Icc (0:ℝ) 1:=Icc_subset_Icc ha.1 hb.2
  have z:=short_two_zero_rigidity ab (by linarith only [ha.1,hb.2]) c0 cs
    (fun s hs=>df s (sub hs)) (fun s hs=>du s (sub hs)) (fun s hs=>eqn s (sub hs))
    hfa hfb t ⟨ha.2,hb.1⟩
  linarith

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
