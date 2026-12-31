module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.ReflectedHorizonRigidity
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.EndpointSupportTrace
import Mathlib.Tactic

/-! # One-sided energy supports at regular horizons.
A transverse endpoint variation stays within the original rectangle on
the inward side of the boundary. This is a statement about the genuine
global distance, not the reflected continuation's distance. -/
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open Optical Prolate
local notation "Plane" => (ℝ × ℝ)

theorem endpointVariation_line {μ:ℝ}{F:Fields}{q T:ℝ→Plane}{r:ℝ}
    (v:Plane)(e t:ℝ):
    endpointVariation μ F q T r (q r+e•v) t=
      q t+e•((t/r)•((areaMetric μ F (q r) (T r) v)•T t+
        (areaMetric μ F (q r) (rotateTangent μ (T r)) v)•rotateTangent μ (T t))) := by
  unfold endpointVariation endpointWeights
  rw [show q r+e•v-q r=e•v by abel]
  have lin(w:Plane):areaMetric μ F (q r) w (e•v)=e*areaMetric μ F (q r) w v:=by
    unfold areaMetric
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul];ring
  rw [lin,lin]
  module

/-- The affine endpoint perturbation is admissible on the inward side of
a straight boundary. All earlier points are strictly inside; a uniform
neighborhood is obtained by compactness, not by a positive distance of the
entire unperturbed segment from the boundary. -/
theorem endpoint_support_inward {μ:ℝ}(hm:μ≠0){F:Fields}{q T:ℝ→Plane}{J:Set ℝ}
    (Jo:IsOpen J){r:ℝ}(hr:0<r)(inc:Icc 0 r⊆J)(qs:ContDiffOn ℝ ∞ q J)(Ts:ContDiffOn ℝ ∞ T J)
    (unit:∀t∈Icc 0 r,areaMetric μ F (q t) (T t) (T t)=1)
    (vel:∀t∈Icc 0 r,deriv q t=T t)
    {D:Set Plane}(hF:ContinuousOn (completionDensity F) D)
    {edge far c d sgn:ℝ}(sgn0:sgn≠0)
    (touch:(q r).1=edge)
    (near:∀t∈Ico 0 r,0<sgn*((q t).1-edge))
    (opp:∀t∈Icc 0 r,sgn*((q t).1-far)<0)
    (height:∀t∈Icc 0 r,(q t).2∈Ioo c d)
    (valid:∀z:Plane,0<sgn*(z.1-edge)→sgn*(z.1-far)<0→z.2∈Ioo c d→z∈D∧0<F.axial z):
    let U:=endpointEnergySupport μ F q T r
    let a:Plane:=(sgn,0)
    U (q r)=r^2 ∧
    ∀ᶠ e in 𝓝 (0:ℝ),0<e→(q r+e•a)∈D∧
      (finiteAreaDistance μ F D (q 0) (q r+e•a))^2≤U (q r+e•a) := by
  let U:=endpointEnergySupport μ F q T r
  let a:Plane:=(sgn,0)
  let W:=fun t:ℝ=>(t/r)•((areaMetric μ F (q r) (T r) a)•T t+
        (areaMetric μ F (q r) (rotateTangent μ (T r)) a)•rotateTangent μ (T t))
  have rot:ContDiffOn ℝ ∞ (fun t=>rotateTangent μ (T t)) J:=
    (Ts.snd.neg.div_const μ).prodMk (contDiffOn_const.mul Ts.fst)
  have Ws:ContDiffOn ℝ ∞ W J:=by
    unfold W
    exact (contDiffOn_id.div_const r).smul
      ((Ts.const_smul (areaMetric μ F (q r) (T r) a)).add
       (rot.const_smul (areaMetric μ F (q r) (rotateTangent μ (T r)) a)))
  have Wr:W r=a:=by
    unfold W
    rw [div_self hr.ne',one_smul,endpoint_frame_decomposition hm (unit r ⟨hr.le,le_rfl⟩)]
  let P:=fun z:ℝ×ℝ=>q z.2+z.1•W z.2
  let G:=(univ:Set ℝ)×ˢJ
  have Go:IsOpen G:=isOpen_univ.prod Jo
  have Ps:ContDiffOn ℝ ∞ P G:=(qs.comp contDiffOn_snd (fun z hz=>hz.2)).add
    (contDiffOn_fst.smul (Ws.comp contDiffOn_snd (fun z hz=>hz.2)))
  let N:= {z:Plane|0<sgn*(z.1-edge)}
  let O:= {z:Plane|sgn*(z.1-far)<0}∩(univ×ˢIoo c d)
  have No:IsOpen N:=isOpen_lt continuous_const (continuous_const.mul (continuous_fst.sub continuous_const))
  have Oo:IsOpen O:=(isOpen_lt (continuous_const.mul (continuous_fst.sub continuous_const)) continuous_const).inter
    (isOpen_univ.prod isOpen_Ioo)
  let B:=G∩P⁻¹'O
  let C:=G∩P⁻¹'N
  let E:=G∩{z:ℝ×ℝ|0<sgn*(W z.2).1}
  have Bo:IsOpen B:=Ps.continuousOn.isOpen_inter_preimage Go Oo
  have Co:IsOpen C:=Ps.continuousOn.isOpen_inter_preimage Go No
  have Eo:IsOpen E:=by
    have H:ContinuousOn (fun z:ℝ×ℝ=>sgn*(W z.2).1) G:=
      continuousOn_const.mul ((Ws.continuousOn.comp continuous_snd.continuousOn
        (fun z hz=>hz.2)).fst)
    exact H.isOpen_inter_preimage Go (isOpen_Ioi (a:=(0:ℝ)))
  have tube:({0}:Set ℝ)×ˢIcc (0:ℝ) r⊆B∩(C∪E):=by
    intro z hz
    have h0:z.1=0:=mem_singleton_iff.mp hz.1
    have g:z∈G:=⟨mem_univ _,inc hz.2⟩
    have p:P z=q z.2:=by simp [P,h0]
    refine ⟨⟨g,?_⟩,?_⟩
    · change P z∈O;rw [p]
      exact ⟨opp z.2 hz.2,mem_univ _,height z.2 hz.2⟩
    · rcases lt_or_eq_of_le hz.2.2 with h|h
      · left;refine ⟨g,?_⟩;change P z∈N;rw [p]
        exact near _ ⟨hz.2.1,h⟩
      · right;refine ⟨g,?_⟩
        change 0<sgn*(W z.2).1
        rw [h,Wr];exact mul_self_pos.mpr sgn0
  obtain ⟨I,J',Io,Jo',iz,jz,pr⟩:=generalized_tube_lemma isCompact_singleton isCompact_Icc (Bo.inter (Co.union Eo)) tube
  refine ⟨?_,?_⟩
  · unfold endpointEnergySupport
    rw [endpointVariation_base]
    have eq:∀t∈uIcc (0:ℝ) r,areaMetric μ F (q t) (deriv q t) (deriv q t)=1:=by
      intro t ht;rw [uIcc_of_le hr.le] at ht
      rw [vel t ht];exact unit t ht
    rw [intervalIntegral.integral_congr eq,intervalIntegral.integral_const];simp [pow_two]
  · filter_upwards [Io.mem_nhds (iz (mem_singleton _))] with e he ep
    have adm(t:ℝ)(ht:t∈Icc 0 r):P (e,t)∈D∧0<F.axial (P (e,t)):=by
      obtain ⟨b,H⟩:=pr (show (e,t)∈I×ˢJ' from ⟨he,jz ht⟩)
      have o:P (e,t)∈O:=b.2
      apply valid _ _ o.1 o.2.2
      rcases H with H|H
      · exact H.2
      · have Wp:0<sgn*(W t).1:=H.2
        have zp:0≤sgn*((q t).1-edge):=by
          rcases lt_or_eq_of_le ht.2 with h|h
          · exact (near _ ⟨ht.1,h⟩).le
          · rw [h,touch,sub_self,mul_zero]
        change 0<sgn*((q t+e•W t).1-edge)
        simp only [Prod.fst_add,Prod.smul_fst,smul_eq_mul]
        nlinarith only [zp,mul_pos ep Wp]
    let z:=q r+e•a
    have eq:∀t:ℝ,endpointVariation μ F q T r z t=P (e,t):=fun t=>endpointVariation_line a e t
    have reg(t:ℝ)(ht:t∈Icc 0 r):ContDiffAt ℝ 1 (endpointVariation μ F q T r z) t:=by
      have eq':endpointVariation μ F q T r z=fun t=>P (e,t):=funext eq
      rw [eq']
      exact ((Ps.contDiffAt (Go.mem_nhds ⟨mem_univ _,inc ht⟩)).of_le (by simp)).comp t
        (contDiffAt_const.prodMk contDiffAt_id)
    have H:=area_energy_upper_distance_squared (μ:=μ) hF hr reg
      (fun t ht=>by rw [eq];exact (adm t ht).1) (fun t ht=>by rw [eq];exact (adm t ht).2)
    obtain ⟨e0,er⟩:=endpointVariation_endpoints hm hr.ne' (unit r ⟨hr.le,le_rfl⟩) z
    rw [e0,er] at H
    exact ⟨by change z∈D;rw [←er,eq];exact (adm r ⟨hr.le,le_rfl⟩).1,H⟩


theorem endpoint_support_direction {μ:ℝ}(hm:μ≠0){F:Fields}{p T:Plane}{U:Plane→ℝ}{r:ℝ}
    (unit:areaMetric μ F p T T=1)
    (d1:directional T U p=2*r)(d2:directional (rotateTangent μ T) U p=0)(v:Plane):
    directional v U p=2*r*areaMetric μ F p T v := by
  calc directional v U p =
      directional ((areaMetric μ F p T v)•T+(areaMetric μ F p (rotateTangent μ T) v)•rotateTangent μ T) U p:=
      congrArg (fun z=>directional z U p) (endpoint_frame_decomposition hm unit v).symm
    _=areaMetric μ F p T v*directional T U p+
        areaMetric μ F p (rotateTangent μ T) v*directional (rotateTangent μ T) U p:=by
      unfold directional;simp only [map_add,map_smul,smul_eq_mul]
    _=_:=by rw [d1,d2];ring

/-- An inward first variation of a genuine squared-distance support
excludes a positive maximum of the Cheng--Yau cutoff on that boundary.
This uses only the actual one-sided comparison. -/
theorem cutoff_plus_no_horizon_max {E B U dist:Plane→ℝ}{D:Set Plane}{p a:Plane}{r R:ℝ}
    (r0:0≤r)(R0:0<R)(rad:r<R)(UV:U p=r^2)
    (E0:0<E p)(Es:ContDiffAt ℝ 1 E p)(Us:ContDiffAt ℝ 1 U p)
    (even:directional a E p=0)(inward:directional a U p<0)
    (Bs:ContDiffAt ℝ 1 B p)(Beven:directional a B p=0)
    (distance_nonneg:∀z∈D,0≤dist z)
    (support:∀ᶠ t in 𝓝 (0:ℝ),0<t→p+t•a∈D∧(dist (p+t•a))^2≤U (p+t•a))
    (max:∀z∈D,dist z≤R→E z*(R^2-(dist z)^2)^2+B z≤E p*(R^2-r^2)^2+B p):
    False := by
  let l:=fun t:ℝ=>p+t•a
  let f:=fun t:ℝ=>E (l t)*(R^2-U (l t))^2+B (l t)
  have dl(t:ℝ):HasDerivAt l a t:=by
    convert (hasDerivAt_const t p).add ((hasDerivAt_id t).smul_const a) using 1
    · rfl
    · simp
  have l0:l 0=p:=by simp [l]
  have de:HasDerivAt (E∘l) 0 0:=by
    have h:ContDiffAt ℝ 1 E (l 0):=by rw [l0];exact Es
    have H: (fderiv ℝ E (l 0)) a=0:=by rw [l0];exact even
    have Q:=(h.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 (dl 0)
    rw [H] at Q
    exact Q
  have db:HasDerivAt (B∘l) 0 0:=by
    have h:ContDiffAt ℝ 1 B (l 0):=by rw [l0];exact Bs
    have H:(fderiv ℝ B (l 0)) a=0:=by rw [l0];exact Beven
    have Q:=(h.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 (dl 0)
    rw [H] at Q
    exact Q
  have du:HasDerivAt (U∘l) (directional a U p) 0:=by
    have h:ContDiffAt ℝ 1 U (l 0):=by rw [l0];exact Us
    have H:(fderiv ℝ U (l 0)) a=directional a U p:=by rw [l0];rfl
    rw [←H]
    exact (h.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 (dl 0)
  have den:0<R^2-r^2:=by nlinarith only [mul_pos (sub_pos.mpr rad) (add_pos_of_pos_of_nonneg R0 r0)]
  have df:HasDerivAt f (E p*(2*(R^2-r^2)*(-directional a U p))) 0:=by
    have Q:=(de.mul (((hasDerivAt_const (0:ℝ) (R^2)).sub du).pow 2)).add db
    convert Q using 1
    · funext t; rfl
    · simp [Function.comp_apply,l0,UV]
  have Eev:∀ᶠ t in 𝓝 (0:ℝ),0<E (l t):=by
    have h:ContinuousAt E (l 0):=by rw [l0];exact Es.continuousAt
    exact (h.comp (dl 0).continuousAt).tendsto.eventually (by change Ioi (0:ℝ)∈𝓝 (E (l 0));rw [l0];exact Ioi_mem_nhds E0)
  have Uev:∀ᶠ t in 𝓝 (0:ℝ),U (l t)<R^2:=by
    have h:ContinuousAt U (l 0):=by rw [l0];exact Us.continuousAt
    exact (h.comp (dl 0).continuousAt).tendsto.eventually (by change Iio (R^2)∈𝓝 (U (l 0));rw [l0,UV];exact Iio_mem_nhds (sub_pos.mp den))
  have Max:IsLocalMaxOn f (Ici (0:ℝ)) 0:=by
    filter_upwards [support.filter_mono nhdsWithin_le_nhds,Eev.filter_mono nhdsWithin_le_nhds,
      Uev.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht et ut ht0
    change 0≤t at ht0
    rcases eq_or_lt_of_le ht0 with h|h
    · rw [←h]
    · obtain ⟨D',sup⟩:=ht h
      have N:=distance_nonneg _ D'
      have dr:dist (l t)≤R:=by
        by_contra! bad
        nlinarith only [sup,ut,mul_pos (sub_pos.mpr bad) (add_pos_of_pos_of_nonneg R0 N)]
      have P:0≤R^2-U (l t):=(sub_pos.mpr ut).le
      have Q:R^2-U (l t)≤R^2-(dist (l t))^2:=by linarith only [sup]
      calc f t≤E (l t)*(R^2-(dist (l t))^2)^2+B (l t):=
        add_le_add (mul_le_mul_of_nonneg_left ((sq_le_sq₀ P (P.trans Q)).2 Q) et.le) le_rfl
        _≤E p*(R^2-r^2)^2+B p:=max _ D' dr
        _=f 0:=by simp [f,l0,UV]
  have cone:(1:ℝ)∈posTangentConeAt (Ici (0:ℝ)) 0:=
    mem_posTangentConeAt_of_segment_subset (by
      apply (convex_Ici (0:ℝ)).segment_subset <;> norm_num)
  have H:=Max.hasFDerivWithinAt_nonpos df.hasFDerivAt.hasFDerivWithinAt cone
  have HP:0<E p*(2*(R^2-r^2)*(-directional a U p)):=
    mul_pos E0 (mul_pos (mul_pos (by norm_num) den) (neg_pos.mpr inward))
  exact HP.not_ge (by simpa using H)

theorem cutoff_no_horizon_max {E U dist:Plane→ℝ}{D:Set Plane}{p a:Plane}{r R:ℝ}
    (r0:0≤r)(R0:0<R)(rad:r<R)(UV:U p=r^2)
    (E0:0<E p)(Es:ContDiffAt ℝ 1 E p)(Us:ContDiffAt ℝ 1 U p)
    (even:directional a E p=0)(inward:directional a U p<0)
    (distance_nonneg:∀z∈D,0≤dist z)
    (support:∀ᶠ t in 𝓝 (0:ℝ),0<t→p+t•a∈D∧(dist (p+t•a))^2≤U (p+t•a))
    (max:∀z∈D,dist z≤R→E z*(R^2-(dist z)^2)^2≤E p*(R^2-r^2)^2):
    False := by
  exact cutoff_plus_no_horizon_max (B:=fun _=>0) r0 R0 rad UV E0 Es Us even inward
    contDiffAt_const (directional_const 0) distance_nonneg support
    (fun z hz hr=>by simpa only [add_zero] using max z hz hr)


end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
