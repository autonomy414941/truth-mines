module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.EndpointEnergySupport
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.SmoothCompactIntegrals
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.NativeWarpedIndex
import Mathlib.Tactic

/-! # Differentiating the actual endpoint energy support.

All parameter derivatives are justified on a genuine open strip
around the compact reference geodesic. This applies also to
distance-realizing paths ending in the cut locus, because the
support is the energy of a chosen family and no differentiability
of the distance function is required. -/
@[expose] public noncomputable section
open Bundle Set Filter MeasureTheory
open scoped Topology ContDiff Manifold Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open Optical
local notation "Plane" => (ℝ × ℝ)

theorem actual_affine_energy_line_jet {μ:ℝ}{F:Fields}{O:Set Plane}
    (Oo:IsOpen O)(hk:ContDiffOn ℝ ∞ F.k O)
    {q v:ℝ→Plane}{J:Set ℝ}(Jo:IsOpen J){r:ℝ}(hr:0≤r)(sub:Icc 0 r⊆J)
    (qs:ContDiffOn ℝ ∞ q J)(vs:ContDiffOn ℝ ∞ v J)(img:MapsTo q (Icc 0 r) O):
    let f:=fun e:ℝ=>∫t in (0:ℝ)..r,affineAreaEnergy μ F (q t) (deriv q t) (v t) (deriv v t) e
    HasDerivAt f (∫t in (0:ℝ)..r,deriv (affineAreaEnergy μ F (q t) (deriv q t) (v t) (deriv v t)) 0) 0∧
    HasDerivAt (deriv f) (∫t in (0:ℝ)..r,deriv (deriv (affineAreaEnergy μ F (q t) (deriv q t) (v t) (deriv v t))) 0) 0 := by
  let Ξ:=fun z:ℝ×ℝ=>q z.2+z.1•v z.2
  let T:=fun z:ℝ×ℝ=>deriv q z.2+z.1•deriv v z.2
  let Jp:=(univ:Set ℝ)×ˢJ
  have Jpo:IsOpen Jp:=isOpen_univ.prod Jo
  have Ξs:ContDiffOn ℝ ∞ Ξ Jp:=
    (qs.comp contDiffOn_snd (fun z hz=>hz.2)).add
      (contDiffOn_fst.smul (vs.comp contDiffOn_snd (fun z hz=>hz.2)))
  have Ts:ContDiffOn ℝ ∞ T Jp:=
    ((qs.deriv_of_isOpen Jo (by simp)).comp contDiffOn_snd (fun z hz=>hz.2)).add
      (contDiffOn_fst.smul ((vs.deriv_of_isOpen Jo (by simp)).comp contDiffOn_snd (fun z hz=>hz.2)))
  let W:=Jp∩Ξ⁻¹'O
  have Wo:IsOpen W:=Ξs.continuousOn.isOpen_inter_preimage Jpo Oo
  have K:({0}:Set ℝ)×ˢIcc (0:ℝ) r⊆W:=by
    intro z hz
    refine ⟨⟨mem_univ _,sub hz.2⟩,?_⟩
    change q z.2+z.1•v z.2∈O
    rw [mem_singleton_iff.mp hz.1,zero_smul,add_zero]
    exact img hz.2
  obtain ⟨U,V,Uo,Vo,u0,vK,UW⟩:=generalized_tube_lemma isCompact_singleton isCompact_Icc Wo K
  let E:=fun z:ℝ×ℝ=>areaMetric μ F (Ξ z) (T z) (T z)
  have Es:ContDiffOn ℝ ∞ E W:=by
    have cΞ:=Ξs.mono (show W⊆Jp from inter_subset_left)
    have cT:=Ts.mono (show W⊆Jp from inter_subset_left)
    have k:=hk.comp cΞ (fun z hz=>hz.2)
    unfold E areaMetric areaScale
    exact ((contDiffOn_const.mul k).exp).mul
      (((contDiffOn_const.mul cT.fst).mul cT.fst).add (cT.snd.mul cT.snd))
  exact compactInterval_two_jet_has Uo (u0 (mem_singleton 0)) hr Wo
    (fun z hz=>UW ⟨hz.1,vK hz.2⟩) (Es.of_le (by simp))

theorem endpoint_support_smooth {μ:ℝ}{F:Fields}{O:Set Plane}
    (Oo:IsOpen O)(hk:ContDiffOn ℝ ∞ F.k O)
    {q:ℝ→Plane}{J:Set ℝ}(Jo:IsOpen J){r:ℝ}(hr:0≤r)(sub:Icc 0 r⊆J)
    (qs:ContDiffOn ℝ ∞ q J)(img:MapsTo q (Icc 0 r) O):
    ContDiffAt ℝ 2 (endpointEnergySupport μ F q (deriv q) r) (q r):=by
  let T:=deriv q
  let W:=fun z:Plane=>endpointWeights μ F (q r) (T r) z
  have Ws:ContDiff ℝ ∞ W:=by unfold W endpointWeights areaMetric;fun_prop
  let Jp:=(univ:Set Plane)×ˢJ
  have Jpo:IsOpen Jp:=isOpen_univ.prod Jo
  let Ξ:=fun z:Plane×ℝ=>endpointVariation μ F q T r z.1 z.2
  have Ts:ContDiffOn ℝ ∞ T J:=qs.deriv_of_isOpen Jo (by simp)
  have Ns:ContDiffOn ℝ ∞ (fun t=>rotateTangent μ (T t)) J:=
    (Ts.snd.neg.div_const μ).prodMk (contDiffOn_const.mul Ts.fst)
  let V:=fun z:Plane×ℝ=>((W z.1).1)•T z.2+(W z.1).2•rotateTangent μ (T z.2)
  have Vs:ContDiffOn ℝ ∞ V Jp:=
    ((Ws.fst.contDiffOn.comp contDiffOn_fst (fun z hz=>mem_univ _)).smul
        (Ts.comp contDiffOn_snd (fun z hz=>hz.2))).add
      ((Ws.snd.contDiffOn.comp contDiffOn_fst (fun z hz=>mem_univ _)).smul
        (Ns.comp contDiffOn_snd (fun z hz=>hz.2)))
  have Ξs:ContDiffOn ℝ ∞ Ξ Jp:=
    (qs.comp contDiffOn_snd (fun z hz=>hz.2)).add ((contDiffOn_snd.div_const r).smul Vs)
  let U:=Jp∩Ξ⁻¹'O
  have Uo:IsOpen U:=Ξs.continuousOn.isOpen_inter_preimage Jpo Oo
  have C:({q r}:Set Plane)×ˢIcc (0:ℝ) r⊆U:=by
    intro z hz
    refine ⟨⟨mem_univ _,sub hz.2⟩,?_⟩
    change endpointVariation μ F q T r z.1 z.2∈O
    rw [mem_singleton_iff.mp hz.1,endpointVariation_base]
    exact img hz.2
  obtain ⟨A,B,Ao,Bo,a0,b0,AB⟩:=generalized_tube_lemma isCompact_singleton isCompact_Icc Uo C
  let E:=fun z:Plane×ℝ=>areaMetric μ F (Ξ z) (fderiv ℝ Ξ z (0,1)) (fderiv ℝ Ξ z (0,1))
  have Ereg:ContDiffOn ℝ ∞ E U:=by
    have X:=Ξs.mono (show U⊆Jp from inter_subset_left)
    have Y:ContDiffOn ℝ ∞ (fun z=>fderiv ℝ Ξ z (0,1)) U:=
      ((Ξs.fderiv_of_isOpen Jpo (m:=∞) (by simp)).mono (show U⊆Jp from inter_subset_left)).clm_apply contDiffOn_const
    have C:=hk.comp X (fun z hz=>hz.2)
    unfold E areaMetric areaScale
    exact ((contDiffOn_const.mul C).exp).mul
      (((contDiffOn_const.mul Y.fst).mul Y.fst).add (Y.snd.mul Y.snd))
  have Q:ContDiffOn ℝ 2 (fun z=>∫t in (0:ℝ)..r,E (z,t)) A:=
    compactIntegral_contDiffOn_nat 2 hr Ao Uo (fun z hz=>AB ⟨hz.1,b0 hz.2⟩) (Ereg.of_le (by simp))
  have Q':ContDiffOn ℝ 2 (fun z=>r*∫t in (0:ℝ)..r,E (z,t)) A:=contDiffOn_const.mul Q
  have eq:EqOn (endpointEnergySupport μ F q T r) (fun z=>r*∫t in (0:ℝ)..r,E (z,t)) A:=by
    intro z hz
    unfold endpointEnergySupport
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hr] at ht
    have h:HasFDerivAt Ξ (fderiv ℝ Ξ (z,t)) (z,t):=
      ((Ξs.contDiffAt (Jpo.mem_nhds ⟨mem_univ _,sub ht⟩)).differentiableAt (by simp)).hasFDerivAt
    have d:HasDerivAt (endpointVariation μ F q T r z) (fderiv ℝ Ξ (z,t) (0,1)) t:=
      h.comp_hasDerivAt t ((hasDerivAt_const t z).prodMk (hasDerivAt_id t))
    change areaMetric μ F (endpointVariation μ F q T r z t) (deriv (endpointVariation μ F q T r z) t)
      (deriv (endpointVariation μ F q T r z) t)=E (z,t)
    rw [d.deriv]
  exact (Q'.congr eq).contDiffAt (Ao.mem_nhds (a0 (mem_singleton _)))

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
