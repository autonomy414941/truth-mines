/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.Lorentzian.GeodesicFlow.Exponential
import TruthMines.Core.Geometry.Lorentzian.GeodesicFlow.Endpoint
import TruthMines.Core.Geometry.Lorentzian.Jacobi.MetricRate
import TruthMines.Core.Geometry.Lorentzian.CausalChartCone
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Compact positive-metric phase and native affine completeness

For a compact boundaryless smooth manifold and a genuine positive
metric, the bounded-energy subsets of the actual tangent bundle
are compact. The true affine energy is constant for a compatible
connection, so the native compact phase escape lemma proves every
maximal geodesic has all real times. This is the classical compact
Riemannian completeness argument, not a causal completeness statement.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle FiberBundle Metric
open scoped ContDiff Manifold Topology BigOperators
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
open TruthMines.Core.Geometry.Lorentzian.GeodesicFlow

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity
variable {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace N]
  [ChartedSpace E N] [IsManifold 𝓘(ℝ,E) ∞ N]
local notation "I₀" => 𝓘(ℝ,E)
local notation "TN" => TangentBundle I₀ N

omit [CompleteSpace E] in
/-- Actual uniform coercivity on a compact subset of a genuine
tangent fiber trivialization, from its compact coordinate unit sphere. -/
theorem positiveMetric_trivialization_coercive
    (g : PseudoRiemannianMetric I₀ N)
    (hpos : ∀ p : N,∀v : TangentSpace I₀ p,v≠0→0<g.form p v v)
    (p : N) {K : Set N} (hK : IsCompact K)
    (hsub : K⊆(trivializationAt E (TangentSpace I₀) p).baseSet) :
    ∃ c : ℝ, 0<c ∧ ∀ q∈K,∀w : E,
      c*‖w‖^2≤g.form q ((trivializationAt E (TangentSpace I₀) p).symm q w)
        ((trivializationAt E (TangentSpace I₀) p).symm q w) := by
  let tr := trivializationAt E (TangentSpace I₀) p
  let L (q : N) := tr.symmL ℝ q
  have hL (q : N) (hq : q∈K) (w : E) : L q w=tr.symm q w :=
    Trivialization.symmL_apply (R := ℝ) tr (hsub hq) w
  let Q (x : N×E) := g.form x.1 (tr.symm x.1 x.2) (tr.symm x.1 x.2)
  let B := K ×ˢ sphere (0:E) 1
  have hBc : IsCompact B := hK.prod (isCompact_sphere _ _)
  have hV : ContinuousOn (fun x : N×E => TotalSpace.mk' E x.1 (tr.symm x.1 x.2)) B :=
    tr.continuousOn_symm.mono (fun x hx => tr.mem_target.2 (hsub hx.1))
  have hQ : ContinuousOn Q B := continuousOn_iff_continuous_domRestrict.2
    (g.continuous_pair (continuous_fst.comp continuous_subtype_val)
      (continuousOn_iff_continuous_domRestrict.1 hV)
      (continuousOn_iff_continuous_domRestrict.1 hV))
  have hQpos (x : N×E) (hx : x∈B) : 0<Q x := by
    have hw : ‖x.2‖=1 := by simpa [Metric.mem_sphere,dist_zero_right] using hx.2
    have hn : x.2≠0 := by intro h; simp [h] at hw
    apply hpos
    rw [← hL x.1 hx.1]
    have he : L x.1=(tr.continuousLinearEquivAt ℝ x.1 (hsub hx.1)).symm.toContinuousLinearMap :=
      (Trivialization.symm_continuousLinearEquivAt_eq' (R := ℝ) tr (hsub hx.1)).symm
    rw [he]
    intro h
    exact hn ((tr.continuousLinearEquivAt ℝ x.1 (hsub hx.1)).symm.injective
      (h.trans (map_zero _).symm))
  have hc : ∃ c>0,∀x∈B,c≤Q x := by
    by_cases hne : B.Nonempty
    · obtain ⟨x,hx,hmin⟩ := hBc.exists_isMinOn hne hQ
      exact ⟨Q x,hQpos x hx,fun y hy=>hmin hy⟩
    · exact ⟨1,zero_lt_one,fun x hx=>(hne ⟨x,hx⟩).elim⟩
  obtain ⟨c,hc,hb⟩ := hc
  refine ⟨c,hc,?_⟩
  intro q hq w
  change c*‖w‖^2≤g.form q (tr.symm q w) (tr.symm q w)
  by_cases hn : w=0
  · rw [hn,← hL q hq]
    simp
  have hw : 0<‖w‖ := norm_pos_iff.mpr hn
  let v := ‖w‖⁻¹ • w
  have hv : ‖v‖=1 := by
    dsimp [v]
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg hw.le,inv_mul_cancel₀ hw.ne']
  have hmem : (q,v)∈B := ⟨hq,by simpa [Metric.mem_sphere,dist_zero_right] using hv⟩
  have h := mul_le_mul_of_nonneg_right (hb (q,v) hmem) (sq_nonneg ‖w‖)
  calc
    _ ≤ Q (q,v)*‖w‖^2 := h
    _ = _ := by
      change g.form q (tr.symm q v) (tr.symm q v)*‖w‖^2=_
      rw [← hL q hq v,← hL q hq w]
      dsimp [v]
      simp only [map_smul,smul_apply,smul_eq_mul]
      field_simp [hw.ne']

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- The actual fiber-energy function is continuous on the genuine
tangent total space. -/
theorem positiveMetric_phaseEnergy_continuous (g : PseudoRiemannianMetric I₀ N) :
    Continuous (fun z : TN => g.form z.1 z.2 z.2) :=
  g.continuous_pair (FiberBundle.continuous_proj E (TangentSpace I₀))
    (show Continuous (fun z : TN => TotalSpace.mk' E z.1 z.2) from continuous_id)
    (show Continuous (fun z : TN => TotalSpace.mk' E z.1 z.2) from continuous_id)

variable [T2Space N] [CompactSpace N]

omit [CompleteSpace E] in
/-- The actual bounded-energy portion above a small open base
neighborhood lies in a genuine compact tangent-coordinate disk. -/
private theorem positiveMetric_local_phase_compact
    (g : PseudoRiemannianMetric I₀ N)
    (hpos : ∀ p : N,∀v : TangentSpace I₀ p,v≠0→0<g.form p v v)
    {a : ℝ} (_ha : 0≤a) (p : N) :
    ∃ (U : Set N) (C : Set TN),IsOpen U ∧ p∈U ∧ IsCompact C ∧
      ∀z : TN,z.1∈U→g.form z.1 z.2 z.2≤a→z∈C := by
  let tr := trivializationAt E (TangentSpace I₀) p
  have hp : p∈tr.baseSet := mem_baseSet_trivializationAt E (TangentSpace I₀) p
  let : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace E N
  obtain ⟨K,hKn,hKclosed,hKsub⟩ := exists_mem_nhds_isClosed_subset (tr.open_baseSet.mem_nhds hp)
  have hK : IsCompact K := hKclosed.isCompact
  obtain ⟨c,hc,hbound⟩ := positiveMetric_trivialization_coercive g hpos p hK hKsub
  let R := Real.sqrt (a/c)
  let f (x : N×E) : TN := TotalSpace.mk' E x.1 (tr.symm x.1 x.2)
  let C := f '' (K ×ˢ closedBall (0:E) R)
  have hfc : ContinuousOn f (K ×ˢ closedBall (0:E) R) :=
    tr.continuousOn_symm.mono (fun x hx=>tr.mem_target.2 (hKsub hx.1))
  have hC : IsCompact C := (hK.prod (isCompact_closedBall _ _)).image_of_continuousOn hfc
  refine ⟨interior K,C,isOpen_interior,mem_interior_iff_mem_nhds.mpr hKn,hC,?_⟩
  intro z hz he
  have hk : z.1∈K := interior_subset hz
  have hb : z.1∈tr.baseSet := hKsub hk
  let w := (tr z).2
  have hs : tr.symm z.1 w=z.2 := tr.symm_apply_apply_mk hb z.2
  have h := hbound z.1 hk w
  change c*‖w‖^2≤g.form z.1 (tr.symm z.1 w) (tr.symm z.1 w) at h
  rw [hs] at h
  have hsq : ‖w‖^2≤a/c := (le_div_iff₀ hc).mpr (by linarith [h.trans he])
  have hw : ‖w‖≤R := Real.le_sqrt_of_sq_le hsq
  refine ⟨(z.1,w),⟨hk,by simpa [Metric.mem_closedBall,dist_zero_right] using hw⟩,?_⟩
  exact TotalSpace.ext rfl (heq_of_eq hs)

omit [CompleteSpace E] in
/-- Genuine bounded-energy tangent phase compactness for a compact
smooth manifold with positive metric. -/
theorem positiveMetric_phaseSublevel_compact
    (g : PseudoRiemannianMetric I₀ N)
    (hpos : ∀ p : N,∀v : TangentSpace I₀ p,v≠0→0<g.form p v v)
    {a : ℝ} (ha : 0≤a) : IsCompact {z : TN | g.form z.1 z.2 z.2≤a} := by
  classical
  choose U C hU hmem hC hsub using fun p : N=>positiveMetric_local_phase_compact g hpos ha p
  have hcover : (univ : Set N)⊆⋃ p,U p := fun p _=>mem_iUnion.mpr ⟨p,hmem p⟩
  obtain ⟨F,hF⟩ := (isCompact_univ (X:=N)).elim_finite_subcover U hU hcover
  have hcompact : IsCompact (⋃ p∈F,C p) := F.finite_toSet.isCompact_biUnion fun p _=>hC p
  refine hcompact.of_isClosed_subset (isClosed_le (positiveMetric_phaseEnergy_continuous g) continuous_const) ?_
  intro z hz
  obtain ⟨p,hp,hzu⟩ := mem_iUnion₂.mp (hF (mem_univ z.1))
  exact mem_iUnion₂.mpr ⟨p,hp,hsub p z hzu hz⟩

omit [CompleteSpace E] in
theorem positiveMetric_unitPhase_compact
    (g : PseudoRiemannianMetric I₀ N)
    (hpos : ∀ p : N,∀v : TangentSpace I₀ p,v≠0→0<g.form p v v) :
    IsCompact {z : TN | g.form z.1 z.2 z.2=1} := by
  refine (positiveMetric_phaseSublevel_compact g hpos (by norm_num : (0:ℝ)≤1)).of_isClosed_subset
    (isClosed_eq (positiveMetric_phaseEnergy_continuous g) continuous_const) ?_
  exact fun z hz=>le_of_eq hz

omit [CompactSpace N] [CompleteSpace E] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ N] [T2Space N] in
private theorem compactOrbit_domain_univ
    {X : (p : N)→TangentSpace 𝓘(ℝ,E) p}
    (F : ManifoldFlow.NativeMaximalFlow X) (p : N) (K : Set N) (hK : IsCompact K)
    (hmem : ∀t : ℝ,(t,p)∈F.domain→F.flow t p∈K) :
    {t : ℝ | (t,p)∈F.domain}=univ := by
  let J : Set ℝ := {t | (t,p)∈F.domain}
  have hclosed : IsClosed J := by
    apply isClosed_of_closure_subset
    intro t ht
    by_contra hn
    let : (𝓝[J] t).NeBot := mem_closure_iff_nhdsWithin_neBot.1 ht
    have he := F.eventually_escape_compact (p := p) (b := t) hn hK
    have hm : ∀ᶠ s in 𝓝[J] t,F.flow s p∈K :=
      (show ∀ᶠ s in 𝓝[J] t,s∈J from self_mem_nhdsWithin).mono (fun s hs=>hmem s hs)
    obtain ⟨s,hs₁,hs₂⟩ := (he.and hm).exists
    exact hs₁ hs₂
  have ho : IsOpen J := F.open_domain.preimage (continuous_id.prodMk continuous_const)
  exact IsClopen.eq_univ ⟨hclosed,ho⟩ ⟨0,F.zero_mem p⟩

attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2
variable (D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : N→Type _))
variable (hreg : ∀ U : Set N,IsOpen U→ContMDiffCovariantDerivativeOn E ∞ D.toFun U)

omit [CompactSpace N] in
/-- The actual native phase energy is conserved for the genuine
compatible connection, with no signature restriction. -/
theorem positiveMetric_geodesic_phaseEnergy
    (g : PseudoRiemannianMetric I₀ N) (hcompat : g.Compatible D)
    (z : TN) {t : ℝ} (ht : t∈geodesicTimeDomain D hreg z) :
    let w := (maximalGeodesicFlow D hreg).flow t z
    g.form w.1 w.2 w.2=g.form z.1 z.2 z.2 := by
  let J := geodesicTimeDomain D hreg z
  let γ := maximalGeodesic D hreg z
  let V := curveVelocity (I:=I₀) γ
  have ho := geodesicTimeDomain_open D hreg z
  have geo := (maximalGeodesic_spec D hreg z).1
  have hrate (s : ℝ) (hs : s∈J) : HasDerivAt (fun t=>g.form (γ t) (V t) (V t)) 0 s := by
    have hγ := geo.1.contMDiffAt (ho.mem_nhds hs)
    have hV : Jacobi.SmoothAt γ V s := by
      unfold Jacobi.SmoothAt Jacobi.fieldLift
      have h := tangentLift_smoothAt hγ
      rw [modelWithCornersSelf_prod] at h
      exact h
    have h := Jacobi.metric_along_deriv g D hcompat hγ hV hV
    rw [Jacobi.alongRate_geodesic_velocity_zero D geo ho hs,map_zero,zero_apply,map_zero,add_zero] at h
    exact h
  have hconst := ho.is_const_of_deriv_eq_zero (geodesicTimeDomain_interval D hreg z).isPreconnected
    (fun s hs=>(hrate s hs).differentiableAt.differentiableWithinAt)
    (fun s hs=>(hrate s hs).deriv) ht (geodesicTimeDomain_zero D hreg z)
  have htLift := (maximalGeodesic_spec D hreg z).2 ht
  have h0Lift := maximalGeodesic_initial D hreg z
  let hpair (w : TN) := g.form w.1 w.2 w.2
  have h₁ := congrArg hpair htLift
  have h₂ := congrArg hpair h0Lift
  change hpair ((maximalGeodesicFlow D hreg).flow t z)=hpair z
  exact h₁.symm.trans (hconst.trans h₂)

/-- Every genuine affine geodesic on a compact boundaryless manifold
with positive metric and compatible smooth connection is complete. -/
theorem positiveMetric_geodesicTimeDomain_univ
    (g : PseudoRiemannianMetric I₀ N)
    (hpos : ∀ p : N,∀v : TangentSpace I₀ p,v≠0→0<g.form p v v)
    (hcompat : g.Compatible D) (z : TN) : geodesicTimeDomain D hreg z=univ := by
  let J := geodesicTimeDomain D hreg z
  let a := g.form z.1 z.2 z.2
  have ha : 0≤a := by
    by_cases hz : z.2=0
    · simp [a,hz]
    · exact (hpos z.1 z.2 hz).le
  let K : Set TN := {w | g.form w.1 w.2 w.2≤a}
  have hK : IsCompact K := positiveMetric_phaseSublevel_compact g hpos ha
  have hmem (t : ℝ) (ht : t∈J) : (maximalGeodesicFlow D hreg).flow t z∈K :=
    (positiveMetric_geodesic_phaseEnergy D hreg g hcompat z ht).le
  exact compactOrbit_domain_univ (E := E×E) (N := TN)
    (maximalGeodesicFlow D hreg) z K hK (fun t ht=>hmem t ht)

theorem positiveMetric_exponentialDomain_univ
    (g : PseudoRiemannianMetric I₀ N)
    (hpos : ∀ p : N,∀v : TangentSpace I₀ p,v≠0→0<g.form p v v)
    (hcompat : g.Compatible D) : exponentialDomain D hreg=univ := by
  ext z
  change (1:ℝ)∈geodesicTimeDomain D hreg z ↔ z∈univ
  rw [positiveMetric_geodesicTimeDomain_univ D hreg g hpos hcompat z]
  simp

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
