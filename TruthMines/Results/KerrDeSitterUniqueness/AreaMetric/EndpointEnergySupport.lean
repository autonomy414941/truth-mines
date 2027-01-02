module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.AreaEnergyUpper
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.IndexTrace
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.SmoothCompactIntegrals
import Mathlib.Tactic

/-! # Genuine endpoint energy upper support for squared area distance

The support is the energy of an actual affine endpoint variation of
a unit-speed minimizing geodesic. An orthonormal frame at the endpoint
is transported along that geodesic by the oriented rotation. Compactness
keeps nearby varied paths in the regular orbit region. The support
does not require a smooth distance function or absence of cut points. -/
@[expose] public noncomputable section
open Filter Set Metric MeasureTheory
open scoped Topology ContDiff Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
local notation "Plane" => (ℝ × ℝ)

def endpointWeights (μ:ℝ) (F:Fields) (p T z:Plane):Plane:=
  (areaMetric μ F p T (z-p),areaMetric μ F p (rotateTangent μ T) (z-p))

theorem endpoint_frame_decomposition {μ:ℝ} (hm:μ≠0) {F:Fields} {p T:Plane}
    (unit:areaMetric μ F p T T=1) (v:Plane) :
    (areaMetric μ F p T v)•T+
      (areaMetric μ F p (rotateTangent μ T) v)•rotateTangent μ T=v := by
  have U:areaScale F p*(μ^2*T.1^2+T.2^2)=1:=by
    unfold areaMetric at unit
    linear_combination unit
  ext
  · simp only [areaMetric,rotateTangent,Prod.fst_add,Prod.smul_fst,smul_eq_mul]
    calc _ = (areaScale F p*(μ^2*T.1^2+T.2^2))*v.1:=by field_simp [hm];ring
         _ = _ := by rw [U,one_mul]
  · simp only [areaMetric,rotateTangent,Prod.snd_add,Prod.smul_snd,smul_eq_mul]
    calc _ = (areaScale F p*(μ^2*T.1^2+T.2^2))*v.2:=by field_simp [hm];ring
         _ = _ := by rw [U,one_mul]

def endpointVariation (μ:ℝ) (F:Fields) (q T:ℝ→Plane) (r:ℝ) (z:Plane)(t:ℝ):Plane:=
  let w:=endpointWeights μ F (q r) (T r) z
  q t+(t/r)•(w.1•T t+w.2•rotateTangent μ (T t))

def endpointEnergySupport (μ:ℝ) (F:Fields) (q T:ℝ→Plane) (r:ℝ) (z:Plane):ℝ:=
  r*(∫t in (0:ℝ)..r,
    areaMetric μ F (endpointVariation μ F q T r z t)
      (deriv (endpointVariation μ F q T r z) t)
      (deriv (endpointVariation μ F q T r z) t))

theorem endpointVariation_endpoints {μ:ℝ} (hm:μ≠0) {F:Fields} {q T:ℝ→Plane}
    {r:ℝ}(r0:r≠0) (unit:areaMetric μ F (q r) (T r) (T r)=1) (z:Plane) :
    endpointVariation μ F q T r z 0=q 0 ∧ endpointVariation μ F q T r z r=z := by
  constructor
  · simp [endpointVariation]
  · unfold endpointVariation endpointWeights
    dsimp only
    rw [div_self r0,one_smul,endpoint_frame_decomposition hm unit]
    abel

theorem endpointVariation_base (μ:ℝ) (F:Fields) (q T:ℝ→Plane)(r:ℝ):
    endpointVariation μ F q T r (q r)=q := by
  funext t
  simp [endpointVariation,endpointWeights,areaMetric]

/-- There is a genuine neighborhood of the endpoint on which this
actual energy is an upper support for the true global area distance.
At the unvaried endpoint, equality follows from unit speed and the
reference curve's true distance. -/
theorem endpointEnergySupport_upper {μ:ℝ} (hm:μ≠0) {F:Fields} {D O:Set Plane}
    (hF:ContinuousOn (completionDensity F) D) (hO:IsOpen O) (OD:O⊆D)
    (positive:∀z∈O,0<F.axial z) {q T:ℝ→Plane} {J:Set ℝ} (hJ:IsOpen J)
    {r:ℝ} (hr:0<r) (sub:Icc 0 r⊆J)
    (qs:ContDiffOn ℝ ∞ q J) (Ts:ContDiffOn ℝ ∞ T J)
    (image:MapsTo q (Icc 0 r) O)
    (velocity:∀t∈Icc 0 r,deriv q t=T t)
    (unit:∀t∈Icc 0 r,areaMetric μ F (q t) (T t) (T t)=1)
    (minimizing:finiteAreaDistance μ F D (q 0) (q r)=r) :
    endpointEnergySupport μ F q T r (q r)=(finiteAreaDistance μ F D (q 0) (q r))^2 ∧
      ∀ᶠ z in 𝓝 (q r),(finiteAreaDistance μ F D (q 0) z)^2≤endpointEnergySupport μ F q T r z := by
  let W:=fun z:Plane=>endpointWeights μ F (q r) (T r) z
  have Ws:ContDiff ℝ ∞ W:=by
    unfold W endpointWeights areaMetric
    fun_prop
  have rot:ContDiffOn ℝ ∞ (fun t=>rotateTangent μ (T t)) J:=
    (Ts.snd.neg.div_const μ).prodMk (contDiffOn_const.mul Ts.fst)
  let ψ:=fun z:Plane×ℝ=>endpointVariation μ F q T r z.1 z.2
  have e:ψ=(fun z:Plane×ℝ=>q z.2+(z.2/r)•((W z.1).1•T z.2+(W z.1).2•rotateTangent μ (T z.2))):=rfl
  have qs':ContDiffOn ℝ ∞ ψ ((univ:Set Plane)×ˢJ):=by
    rw [e]
    exact (qs.comp contDiffOn_snd (fun z hz=>hz.2)).add
      ((contDiffOn_snd.div_const r).smul
        (((Ws.fst.contDiffOn.comp contDiffOn_fst (fun z hz=>mem_univ _)).smul
          (Ts.comp contDiffOn_snd (fun z hz=>hz.2))).add
         ((Ws.snd.contDiffOn.comp contDiffOn_fst (fun z hz=>mem_univ _)).smul
          (rot.comp contDiffOn_snd (fun z hz=>hz.2)))))
  let V:=((univ:Set Plane)×ˢJ)∩ψ⁻¹' O
  have Vo:IsOpen V:=qs'.continuousOn.isOpen_inter_preimage (isOpen_univ.prod hJ) hO
  have K:({q r}:Set Plane)×ˢIcc (0:ℝ) r⊆V:=by
    intro z hz
    refine ⟨⟨mem_univ _,sub hz.2⟩,?_⟩
    change endpointVariation μ F q T r z.1 z.2∈O
    rw [mem_singleton_iff.mp hz.1,endpointVariation_base]
    exact image hz.2
  obtain ⟨U,J',hu,hj,u0,j0,prodV⟩:=generalized_tube_lemma isCompact_singleton isCompact_Icc Vo K
  have endUnit:=unit r (right_mem_Icc.2 hr.le)
  refine ⟨?_,?_⟩
  · unfold endpointEnergySupport
    rw [endpointVariation_base,minimizing]
    have E:∀t∈uIcc (0:ℝ) r,areaMetric μ F (q t) (deriv q t) (deriv q t)=1:=by
      intro t ht
      rw [uIcc_of_le hr.le] at ht
      rw [velocity t ht]
      exact unit t ht
    rw [intervalIntegral.integral_congr E,intervalIntegral.integral_const]
    simp [pow_two]
  · filter_upwards [hu.mem_nhds (u0 (mem_singleton _))] with z hz
    have path(t:ℝ)(ht:t∈Icc 0 r):endpointVariation μ F q T r z t∈O:=
      (prodV (show (z,t)∈U×ˢJ' from ⟨hz,j0 ht⟩)).2
    have reg(t:ℝ)(ht:t∈Icc 0 r):ContDiffAt ℝ 1 (endpointVariation μ F q T r z) t := by
      have B:ContDiffAt ℝ ∞ ψ (z,t):=qs'.contDiffAt ((isOpen_univ.prod hJ).mem_nhds ⟨mem_univ _,sub ht⟩)
      exact (B.of_le (by simp)).comp t (contDiffAt_const.prodMk contDiffAt_id)
    have H:=area_energy_upper_distance_squared (μ:=μ) hF hr reg
      (fun t ht=>OD (path t ht)) (fun t ht=>positive _ (path t ht))
    rw [(endpointVariation_endpoints hm hr.ne' endUnit z).1,(endpointVariation_endpoints hm hr.ne' endUnit z).2] at H
    exact H

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
