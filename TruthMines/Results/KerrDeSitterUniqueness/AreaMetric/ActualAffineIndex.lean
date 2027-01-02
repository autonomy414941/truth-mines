module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.LocalMinimumSecond
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.AreaEnergyUpper
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.IndexTrace
import Mathlib.Tactic

/-! # Actual second variation of a minimizing area geodesic

Every variation considered here is a true curve in the regular
orbit region. Its endpoints are fixed. The second derivative test
for the integrated energy gives the nonnegative index form without
postulating any pointwise curvature or distance smoothness. -/
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
local notation "Plane" => (ℝ × ℝ)

theorem actual_affine_energy_minimum_second {μ:ℝ}{F:Fields}{D O:Set Plane}
    (hF:ContinuousOn (completionDensity F) D)(hO:IsOpen O)(OD:O⊆D)
    (pos:∀p∈O,0<F.axial p)(hk:ContDiffOn ℝ ∞ F.k O)
    {q v:ℝ→Plane}{J:Set ℝ}(hJ:IsOpen J){r:ℝ}(hr:0<r)(sub:Icc 0 r⊆J)
    (qs:ContDiffOn ℝ ∞ q J)(vs:ContDiffOn ℝ ∞ v J)
    (img:MapsTo q (Icc 0 r) O)
    (unit:∀t∈Icc 0 r,areaMetric μ F (q t) (deriv q t) (deriv q t)=1)
    (minim:finiteAreaDistance μ F D (q 0) (q r)=r)
    (v0:v 0=0)(vr:v r=0):
    0≤∫t in (0:ℝ)..r,deriv (deriv (affineAreaEnergy μ F (q t) (deriv q t) (v t) (deriv v t))) 0 := by
  let Ξ:=fun z:ℝ×ℝ=>q z.2+z.1•v z.2
  let T:=fun z:ℝ×ℝ=>deriv q z.2+z.1•deriv v z.2
  let Jp:=(univ:Set ℝ)×ˢJ
  have Jpo:IsOpen Jp:=isOpen_univ.prod hJ
  have Ξs:ContDiffOn ℝ ∞ Ξ Jp:=
    (qs.comp contDiffOn_snd (fun z hz=>hz.2)).add
      (contDiffOn_fst.smul (vs.comp contDiffOn_snd (fun z hz=>hz.2)))
  have Ts:ContDiffOn ℝ ∞ T Jp:=
    ((qs.deriv_of_isOpen hJ (by simp)).comp contDiffOn_snd (fun z hz=>hz.2)).add
      (contDiffOn_fst.smul ((vs.deriv_of_isOpen hJ (by simp)).comp contDiffOn_snd (fun z hz=>hz.2)))
  let W:=Jp∩Ξ⁻¹'O
  have Wo:IsOpen W:=Ξs.continuousOn.isOpen_inter_preimage Jpo hO
  have K:({0}:Set ℝ)×ˢIcc (0:ℝ) r⊆W:=by
    intro z hz
    refine ⟨⟨mem_univ _,sub hz.2⟩,?_⟩
    change q z.2+z.1•v z.2∈O
    rw [mem_singleton_iff.mp hz.1,zero_smul,add_zero]
    exact img hz.2
  obtain ⟨U,V,Uo,Vo,u0,vK,UW⟩:=generalized_tube_lemma isCompact_singleton isCompact_Icc Wo K
  have h0:(0:ℝ)∈U:=u0 (mem_singleton 0)
  have strip:U×ˢIcc (0:ℝ) r⊆W:=fun z hz=>UW ⟨hz.1,vK hz.2⟩
  let E:=fun z:ℝ×ℝ=>areaMetric μ F (Ξ z) (T z) (T z)
  have Es:ContDiffOn ℝ ∞ E W:=by
    have cΞ:=Ξs.mono (show W⊆Jp from inter_subset_left)
    have cT:=Ts.mono (show W⊆Jp from inter_subset_left)
    have k:=hk.comp cΞ (fun z hz=>hz.2)
    unfold E areaMetric areaScale
    exact ((contDiffOn_const.mul k).exp).mul
      (((contDiffOn_const.mul cT.fst).mul cT.fst).add (cT.snd.mul cT.snd))
  let f:=fun e:ℝ=>∫t in (0:ℝ)..r,E (e,t)
  have jd(e:ℝ)(he:e∈U):HasDerivAt (deriv f)
      (∫t in (0:ℝ)..r,deriv (deriv (fun z=>E (z,t))) e) e:=
    (compactInterval_two_jet_has Uo he hr.le Wo strip (Es.of_le (by simp))).2
  have df:∀ᶠ e in 𝓝 (0:ℝ),DifferentiableAt ℝ f e:=by
    filter_upwards [Uo.mem_nhds h0] with e he
    exact (compactInterval_two_jet_has Uo he hr.le Wo strip (Es.of_le (by simp))).1.differentiableAt
  have f0:f 0=r:=by
    unfold f
    have H:∀t∈uIcc (0:ℝ) r,E (0,t)=1:=by
      intro t ht
      change areaMetric μ F (q t+0•v t) (deriv q t+0•deriv v t) (deriv q t+0•deriv v t)=1
      simp only [zero_smul,add_zero]
      exact unit t (uIcc_of_le hr.le ▸ ht)
    rw [intervalIntegral.integral_congr H,intervalIntegral.integral_const]
    simp
  have lm:IsLocalMin f 0:=by
    filter_upwards [Uo.mem_nhds h0] with e he
    let γ:=fun t=>q t+e•v t
    have d(t:ℝ)(ht:t∈Icc 0 r):HasDerivAt γ (T (e,t)) t:=
      (((qs.contDiffAt (hJ.mem_nhds (sub ht))).differentiableAt (by simp)).hasDerivAt).add
        ((((vs.contDiffAt (hJ.mem_nhds (sub ht))).differentiableAt (by simp)).hasDerivAt).const_smul e)
    have g(t:ℝ)(ht:t∈Icc 0 r):ContDiffAt ℝ 1 γ t :=by
      have H:ContDiffAt ℝ ∞ γ t:=(qs.contDiffAt (hJ.mem_nhds (sub ht))).add
        ((contDiffAt_const (c:=e)).smul (vs.contDiffAt (hJ.mem_nhds (sub ht))))
      exact H.of_le (by simp)
    have inO(t:ℝ)(ht:t∈Icc 0 r):γ t∈O:=(strip (show (e,t)∈U×ˢIcc 0 r from ⟨he,ht⟩)).2
    have C:=area_energy_upper_distance_squared (μ:=μ) hF hr g
      (fun t ht=>OD (inO t ht)) (fun t ht=>pos _ (inO t ht))
    have e0:γ 0=q 0:=by simp [γ,v0]
    have er:γ r=q r:=by simp [γ,vr]
    rw [e0,er,minim] at C
    have I:∀t∈uIcc (0:ℝ) r,areaMetric μ F (γ t) (deriv γ t) (deriv γ t)=E (e,t):=by
      intro t ht
      rw [(d t (uIcc_of_le hr.le ▸ ht)).deriv]
    rw [intervalIntegral.integral_congr I] at C
    change r^2≤r*f e at C
    rw [f0]
    by_contra! h
    have H:=mul_lt_mul_of_pos_left h hr
    nlinarith only [H,C]
  have H:=localMinimum_second_nonneg lm df (jd 0 h0)
  exact H

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
