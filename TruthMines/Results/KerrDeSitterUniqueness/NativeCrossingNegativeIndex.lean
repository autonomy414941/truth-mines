/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogJacobiTwoCutoffs
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCrossingEndpointCost
import Mathlib.Tactic

/-! # Strictly negative compact index test on the open nodal piece

Only compact subintervals of the true regular geodesic enter the index.
The test equals the radius on a fixed positive-source interval and
its two logarithmic endpoint ramps have arbitrarily small weighted cost.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval

namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

theorem exists_negativeJacobi_cutoff {r C:ℝ}(hr:0<r)(hC:0≤C)
    {ρ ρ₁ ρ₂ K V:ℝ→ℝ}
    (hρ:∀t∈Ioo 0 r,HasDerivAt ρ (ρ₁ t) t)
    (hρ₁:∀t∈Ioo 0 r,HasDerivAt ρ₁ (ρ₂ t) t)
    (cρ₂:ContinuousOn ρ₂ (Ioo 0 r))(cK:ContinuousOn K (Ioo 0 r))
    (cV:ContinuousOn V (Ioo 0 r))(ρp:∀t∈Ioo 0 r,0<ρ t)
    (Vp:∀t∈Ioo 0 r,0≤V t)
    (hJac:∀t∈Ioo 0 r,ρ₂ t+K t*ρ t=ρ t*V t)
    (hbound:∀t∈Icc 0 r,ρ t^2≤C*min t (r-t))
    (hstrict:∃s∈Ioo 0 r,0<V s):
    ∃a b:ℝ,0<a∧a<b∧2*b<r∧
      (∫t in a..(r-a),(deriv (fun s=>logJacobiCutoff a b r s*ρ s) t)^2-
        K t*(logJacobiCutoff a b r t*ρ t)^2)<0:=by
  obtain ⟨s,hs,hVs⟩:=hstrict
  let c:=s/2
  let d:=(s+r)/2
  have c0:0<c:=by dsimp[c];linarith [hs.1]
  have cs:c<s:=by dsimp[c];linarith [hs.1]
  have sd:s<d:=by dsimp[d];linarith [hs.2]
  have dr:d<r:=by dsimp[d];linarith [hs.2]
  have cd:c<d:=cs.trans sd
  have hsub:Icc c d⊆Ioo 0 r:=fun t ht=>⟨c0.trans_le ht.1,ht.2.trans_lt dr⟩
  have cρ:ContinuousOn ρ (Ioo 0 r):=fun t ht=>(hρ t ht).continuousAt.continuousWithinAt
  let F:=fun t=>ρ t^2*V t
  have Fc:ContinuousOn F (Ioo 0 r):=(cρ.pow 2).mul cV
  have Fn:∀t∈Ioo 0 r,0≤F t:=fun t ht=>mul_nonneg (sq_nonneg _) (Vp t ht)
  let mass:=∫t in c..d,F t
  have mp:0<mass:=intervalIntegral.integral_pos cd (Fc.mono hsub)
    (fun t ht=>Fn t (hsub (Ioc_subset_Icc_self ht)))
    ⟨s,⟨cs.le,sd.le⟩,mul_pos (sq_pos_of_pos (ρp s hs)) hVs⟩
  let δ:=min c (r-d)
  have δp:0<δ:=lt_min c0 (sub_pos.mpr dr)
  obtain ⟨a,b,ap,ab,bδ,br,hsml⟩:=exists_logJacobiCutoff_small hr δp mp hC
  let η:=logJacobiCutoff a b r
  have Es:ContDiff ℝ ∞ η:=logJacobiCutoff_smooth ap ab r
  have ηa:η a=0:=logJacobiCutoff_zero ap ab (Or.inl le_rfl)
  have ηr:η (r-a)=0:=logJacobiCutoff_zero ap ab (Or.inr le_rfl)
  have ar:a≤r-a:=by linarith
  have ac:a≤c:=ab.le.trans (bδ.trans (min_le_left _ _))
  have db:d≤r-a:=by have H:=bδ.trans (min_le_right c (r-d));linarith
  have sub:Icc a (r-a)⊆Ioo 0 r:=fun t ht=>⟨ap.trans_le ht.1,by linarith [ht.2]⟩
  have sub':Icc a (r-a)⊆Icc 0 r:=fun t ht=>Ioo_subset_Icc_self (sub ht)
  have eq1(t:ℝ)(ht:t∈Icc c d):η t=1:=
    logJacobiCutoff_one ap ab ⟨(bδ.trans (min_le_left _ _)).trans ht.1,
      by have H:=bδ.trans (min_le_right c (r-d));linarith [ht.2]⟩
  have Eder(t:ℝ)(ht:t∈Icc a (r-a)):
      deriv (fun t=>η t*ρ t) t=deriv η t*ρ t+η t*ρ₁ t:=by
    have H:=((Es.differentiable (by simp) t).hasDerivAt.mul (hρ t (sub ht))).deriv
    change deriv (fun t=>η t*ρ t) t=_ at H
    exact H
  have E:=radiusJacobi_cutoff_identity ar (fun t ht=>hρ t (sub ht))
    (fun t ht=>hρ₁ t (sub ht)) (fun t _=>(Es.differentiable (by simp) t).hasDerivAt)
    (cρ₂.mono sub) ((Es.continuous_deriv (by simp)).continuousOn) (cK.mono sub) ηa ηr
  have Di:ContinuousOn (fun t=>ρ t^2*(deriv η t)^2) (Icc a (r-a)):=
    ((cρ.mono sub).pow 2).mul (((Es.continuous_deriv (by simp)).pow 2).continuousOn)
  have De:Continuous (fun t=>C*min t (r-t)*(deriv η t)^2):=
    ((continuous_id.min (continuous_const.sub continuous_id)).const_mul C).mul
      ((Es.continuous_deriv (by simp)).pow 2)
  have M1: (∫t in a..(r-a),ρ t^2*(deriv η t)^2)≤
      ∫t in a..(r-a),C*min t (r-t)*(deriv η t)^2:=
    intervalIntegral.integral_mono_on ar (Di.intervalIntegrable_of_Icc ar) (De.intervalIntegrable _ _)
      (fun t ht=>mul_le_mul_of_nonneg_right (hbound t (sub' ht)) (sq_nonneg _))
  have M2: (∫t in a..(r-a),C*min t (r-t)*(deriv η t)^2)≤
      ∫t in (0:ℝ)..r,C*min t (r-t)*(deriv η t)^2:=
    intervalIntegral.integral_mono_interval ap.le ar (by linarith)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun t ht=>
        mul_nonneg (mul_nonneg hC (le_min ht.1.le (sub_nonneg.mpr ht.2))) (sq_nonneg _)))
      (De.intervalIntegrable _ _)
  let G:=fun t=>η t^2*F t
  have Gc:ContinuousOn G (Ioo 0 r):=(Es.continuous.pow 2).continuousOn.mul Fc
  have G0:∀t∈Ioo 0 r,0≤G t:=fun t ht=>mul_nonneg (sq_nonneg _) (Fn t ht)
  have Gm:mass≤∫t in a..(r-a),G t:=by
    calc mass=(∫t in c..d,G t):=by
          apply intervalIntegral.integral_congr
          intro t ht
          have hi:Icc c d=uIcc c d:=(uIcc_of_le cd.le).symm
          rw [←hi] at ht
          simp [G,eq1 t ht]
      _≤_:=intervalIntegral.integral_mono_interval ac cd.le db
        ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun t ht=>G0 t (sub (Ioc_subset_Icc_self ht))))
        ((Gc.mono sub).intervalIntegrable_of_Icc ar)
  refine ⟨a,b,ap,ab,br,?_⟩
  change (∫t in a..(r-a),(deriv (fun t=>η t*ρ t) t)^2-K t*(η t*ρ t)^2)<0
  calc
    _=(∫t in a..(r-a),(deriv η t*ρ t+η t*ρ₁ t)^2-K t*(η t*ρ t)^2):=by
      apply intervalIntegral.integral_congr
      intro t ht
      dsimp only
      rw [Eder t (uIcc_of_le ar ▸ ht)]
    _=(∫t in a..(r-a),ρ t^2*(deriv η t)^2-G t):=by
      rw [E]
      apply intervalIntegral.integral_congr
      intro t ht
      dsimp only
      rw [hJac t (sub (uIcc_of_le ar ▸ ht))]
      dsimp [G,F]
      ring
    _<0:=by
      rw [intervalIntegral.integral_sub (Di.intervalIntegrable_of_Icc ar)
        ((Gc.mono sub).intervalIntegrable_of_Icc ar)]
      exact sub_neg.mpr (lt_of_lt_of_le ((M1.trans M2).trans_lt hsml) Gm)

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
