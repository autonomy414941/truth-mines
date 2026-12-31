/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicPreparedPositiveCylinder
public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicActualLogHelical

/-!
# The genuine mixed-curvature helical source absorbs the signed defect

The leading angular drift estimate and the finite tensor slot action
give a single bound on the sum over all 625 mixed components.
The source from angular localization is retained explicitly.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open Set Filter Finset Matrix
open scoped ContDiff Topology

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.FiveDimDegenerateHawkingRigidity

lemma helical_energy_with_source_bound {Ω C:ℝ} (hΩ:Ω≠0) (hC:0≤C)
    {K:Matrix I I ℝ} (hK:∀ a b:I,|K a b|≤C)
    (U V W Esource:I→(Fin 3→I)→ℝ)
    (he:∀ k i,V k i+Ω*W k i-frameSlotAction5 K U k i=Esource k i) :
    curvatureComponentEnergy W≤
      ((2+1250*(20*C)^2)/Ω^2)*(2*curvatureComponentEnergy V+
        2*curvatureComponentEnergy Esource+curvatureComponentEnergy U) := by
  have h:=helical_curvatureComponent_energy_bound_divided hΩ hC hK
    (U:=U) (V:=fun k i=>V k i-Esource k i) (W:=W) (fun k i=>by linarith only [he k i])
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add _ le_rfl
  unfold curvatureComponentEnergy
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _=>by nlinarith [sq_nonneg (V k i+Esource k i)]

/-- The signed density can be summed before applying the helical
estimate. The right side contains the actual nonzero source. -/
lemma cylTwistDefect_sum_le_source {ι:Type*} [Fintype ι]
    {μ a:E→ℝ} {Q:MetricField} {K:E→E} {δ η H:ℝ} {us:ι→E→ℝ} {z:E}
    (hμ:0≤μ z) (ha:0≤a z)
    (hT:(∑ i:ι,(cylDirection K (us i) z)^2)≤
      (1-δ/2)*(∑ i:ι,cylQuadratic Q (us i) z)+
        η*(∑ i:ι,((Real.exp (z 1)*D 0 (us i) z)^2+(a z)^2*(us i z)^2))+H) :
    (∑ i:ι,cylTwistDefect μ a Q K δ η (us i) z)≤μ z*(2*a z*H) := by
  unfold cylTwistDefect
  rw [←Finset.mul_sum,←Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ hμ
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
  linarith only [hT]

namespace NormalChart4
variable {S:HorizonShell4} (c:NormalChart4 S)

lemma chartHorizonPoint_eq_angularBase (z:E):
    c.chartHorizonPoint z=c.coord.symm (angularBaseCLM (angularProjectionCLM z)) := by
  unfold chartHorizonPoint
  congr 1
  funext i
  refine Fin.cases ?_ (fun a=>?_) i
  · change z 1-z 1*e 1 1=0
    simp [e]
  · change z a.succ.succ-z 1*e 1 a.succ.succ=z a.succ.succ
    have ha:a.succ.succ≠(1:I):=by fin_cases a <;> decide
    simp [e,ha]

lemma chartHorizonAngularVector_rot_eq {z:E} (hz:c.helicalStripPoint z) :
    c.chartHorizonAngularVector S.rotGen z=c.chartRotGenerator z := by
  let q:=c.coord.symm (angularBaseCLM (angularProjectionCLM z))
  have hq:S.crossSection q:=c.helicalStripPoint_base hz
  have hsource:q∈c.coord.source:=c.coord.map_target hz.1
  have hR:ContDiff ℝ ∞ (fun θ:ℝ=>S.rotFlow θ q) := by
    rw [←contDiffOn_univ]
    exact S.smooth_rot.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun _ _=>⟨mem_univ _,hq.1⟩)
  have hR0:S.rotFlow 0 q=q:=S.rot_zero q hq.1
  have hRv:HasDerivAt (fun θ:ℝ=>S.rotFlow θ q) (S.rotGen q) 0:=by
    rw [hasDerivAt_pi]
    intro a
    exact ((ContinuousLinearMap.proj a:E4→L[ℝ]ℝ).contDiff.comp hR).differentiable (by simp) 0 |>.hasDerivAt
  have hC: DifferentiableAt ℝ (c.coord:E4→E4) q :=
    ((c.smooth.contDiffAt (c.coord.open_source.mem_nhds hsource)).differentiableAt (by simp))
  have hC':HasFDerivAt (c.coord:E4→E4) (fderiv ℝ (c.coord:E4→E4) q) (S.rotFlow 0 q):=by
    rw [hR0]
    exact hC.hasFDerivAt
  have hc:=hC'.comp_hasDerivAt 0 hRv
  funext a
  have hproj:HasDerivAt (fun θ:ℝ=>c.coord (S.rotFlow θ q) a.succ)
      (fderiv ℝ (c.coord:E4→E4) q (S.rotGen q) a.succ) 0:=by
    exact (ContinuousLinearMap.proj a.succ:E4→L[ℝ]ℝ).hasFDerivAt.comp_hasDerivAt 0 hc
  have hlocal:(fun θ:ℝ=>c.coord (S.rotFlow θ q) a.succ)=ᶠ[𝓝 0]
      (fun θ:ℝ=>S.rotFlow θ q (c.index.succAbove a)):=by
    have hs:∀ᶠ θ in 𝓝 (0:ℝ),S.rotFlow θ q∈c.coord.source:=by
      have h:ContinuousAt (fun θ:ℝ=>S.rotFlow θ q) 0:=hR.continuous.continuousAt
      exact h (by
        change c.coord.source∈𝓝 (S.rotFlow 0 q)
        rw [hR0]
        exact c.coord.open_source.mem_nhds hsource)
    filter_upwards [hs] with θ hθ
    have hsec:=uniform_rot_section S θ hq
    rw [c.fromNormal,S.normalCoordinates_succ,S.normalProjection_section hsec]
  have he:=hlocal.deriv_eq
  rw [hproj.deriv] at he
  unfold chartHorizonAngularVector chartRotGenerator
  rw [c.chartHorizonPoint_eq_angularBase]
  exact he

lemma chartLeadingRotation_log_eq {Γ:E4→ℝ} {sgn:ℝ} {z:E}
    (hz:c.helicalStripPoint (c.chartAffineFromLog Γ sgn z)) (u:E→ℝ) :
    cylDirection (c.chartLeadingDrift S.rotGen) u z=
      ∑ a:Fin 3,c.chartRotGenerator z a*D (angularIndex a) u z := by
  unfold chartLeadingDrift
  rw [angularLift_direction]
  have hrot:c.chartHorizonAngularVector S.rotGen z=c.chartRotGenerator z:=by
    have h:=c.chartHorizonAngularVector_rot_eq (z:=c.chartAffineFromLog Γ sgn z) hz
    have he:c.chartLeadingDrift S.rotGen (c.chartAffineFromLog Γ sgn z)=c.chartLeadingDrift S.rotGen z:=by
      unfold chartAffineFromLog
      rw [c.chartLeadingDrift_shift S.rotGen _ _ 1 (Or.inr rfl),
        c.chartLeadingDrift_shift S.rotGen _ _ 0 (Or.inl rfl)]
    unfold chartLeadingDrift at he
    rw [h,c.chartRotGenerator_affineFromLog] at he
    funext a
    exact (congrFun he (angularIndex a)).symm
  rw [hrot]
  rfl

/-- Literal source after angular localization of the actual mixed
Riemann family. Its zero-order term is the actual slot action in
the affine helical frame. -/
def localizedHelicalSource (Ω:ℝ) (Γ:E4→ℝ) (sgn:ℝ) (z:E)
    (us:I→(Fin 3→I)→E→ℝ) (k:I) (i:Fin 3→I) : ℝ :=
  sgn*D 0 (us k i) z+
    Ω*(∑ a:Fin 3,c.chartRotGenerator z a*D (angularIndex a) (us k i) z)-
    frameSlotAction5 (c.helicalGenerator Ω (c.chartAffineFromLog Γ sgn z)) (fun a b=>us a b z) k i

theorem localizedHelicalDefect_bound {Ω δ η:ℝ} {g:MetricField} {Γ:E4→ℝ} {k:E4→E4}
    (hg:SubsonicExtremalCollarVacuum S Ω g Γ k δ) (hΩ:Ω≠0) (hη:0<η)
    {U:Set E} {R:ℝ} (hR:0<R) (_hU:IsOpen U) (hsub:radialCylinder U R⊆c.spacetimeDomain)
    {W:Set E} (hWo:IsOpen W) (hstrip:∀ z∈W,c.helicalStripPoint z)
    {K:Set E} (hK:IsCompact K) (hKW:K⊆W) :
    ∃ T≥0,∃ A≥1,∃ C≥0,∀ sgn,(sgn=1∨sgn= -1)→∀ z,
      z∈c.chartLogDomain Γ U R→c.chartAffineFromLog Γ sgn z∈K→T≤z 1→
      ∀ a:ℝ,A≤a→∀ us:I→(Fin 3→I)→E→ℝ,
      let μ:=c.chartSectionDensity g
      let Q:=c.chartLeadingAngularPrincipal g Γ
      let Kd:=c.chartLeadingDrift k
      (∑ j:I×(Fin 3→I),cylTwistDefect μ (fun _=>a) Q Kd δ η (us j.1 j.2) z)≤
        C*μ z*a*(∑ j:I×(Fin 3→I),(c.localizedHelicalSource Ω Γ sgn z us j.1 j.2)^2) := by
  obtain ⟨Crot,hCrot,hrot⟩:=c.chartLeadingAngular_subsonic hg hΩ
  obtain ⟨Cslot,hCslot,hslot⟩:=c.helicalGenerator_bound hg.toGaussianNullVacuumData4 hWo hstrip hK hKW
  let B:ℝ:=(2+1250*(20*Cslot)^2)/Ω^2
  let D₀:=Crot*B
  have hB:0≤B:=by positivity
  have hD₀:0≤D₀:=by positivity
  let A:=max 1 (D₀/η)
  have hbig:∀ᶠ t:ℝ in atTop, max 1 (2*D₀/η)≤Real.exp t :=
    Real.tendsto_exp_atTop.eventually_ge_atTop _
  obtain ⟨T,hT⟩:=eventually_atTop.mp hbig
  refine ⟨max 0 T,le_max_left _ _,A,le_max_left _ _,4*D₀,by positivity,?_⟩
  intro sgn hs z hz hw ht a ha us μ Q Kd
  have hdom:=c.chartLogDomain_horizonDomain hR hsub hz
  have hμ:0≤μ z:=(c.chartSectionDensity_pos hg.toGaussianNullVacuumData4 hdom).le
  have ha1:1≤a:=(le_max_left _ _).trans ha
  have hap:0≤a:=by linarith
  let F:=c.chartAffineFromLog Γ sgn z
  let U₀:I→(Fin 3→I)→ℝ:=fun j i=>us j i z
  let V₀:I→(Fin 3→I)→ℝ:=fun j i=>sgn*D 0 (us j i) z
  let W₀:I→(Fin 3→I)→ℝ:=fun j i=>∑ b:Fin 3,c.chartRotGenerator z b*D (angularIndex b) (us j i) z
  let E₀:=c.localizedHelicalSource Ω Γ sgn z us
  have he(j:I)(i:Fin 3→I):V₀ j i+Ω*W₀ j i-frameSlotAction5 (c.helicalGenerator Ω F) U₀ j i=E₀ j i:=rfl
  have hEnergy:=helical_energy_with_source_bound hΩ hCslot (hslot _ hw) U₀ V₀ W₀ E₀ he
  have hsgn:sgn^2=1:=by rcases hs with rfl|rfl <;> norm_num
  have hV:curvatureComponentEnergy V₀=∑ j:I×(Fin 3→I),(D 0 (us j.1 j.2) z)^2 := by
    unfold curvatureComponentEnergy V₀
    rw [Fintype.sum_prod_type]
    simp only [mul_pow,hsgn,one_mul]
  have hU:curvatureComponentEnergy U₀=∑ j:I×(Fin 3→I),(us j.1 j.2 z)^2 := by
    rw [Fintype.sum_prod_type]
    rfl
  have hW:curvatureComponentEnergy W₀=∑ j:I×(Fin 3→I),(cylDirection (c.chartLeadingDrift S.rotGen) (us j.1 j.2) z)^2 := by
    rw [Fintype.sum_prod_type]
    unfold curvatureComponentEnergy W₀
    simp_rw [c.chartLeadingRotation_log_eq (hstrip _ (hKW hw))]
  have hE:curvatureComponentEnergy E₀=∑ j:I×(Fin 3→I),(E₀ j.1 j.2)^2:=by rw [Fintype.sum_prod_type];rfl
  rw [hV,hU,hW,hE] at hEnergy
  have hKsum:=Finset.sum_le_sum (s:=(univ:Finset (I×(Fin 3→I)))) (fun j _=>hrot z hdom (us j.1 j.2))
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at hKsum
  have hb:=mul_le_mul_of_nonneg_left hEnergy hCrot
  have hcoef:2*D₀≤η*(Real.exp (z 1))^2 := by
    have h:=hT (z 1) ((le_max_right _ _).trans ht)
    have h1:1≤Real.exp (z 1):=(le_max_left _ _).trans h
    have h2:2*D₀/η≤Real.exp (z 1):=(le_max_right _ _).trans h
    have h2':2*D₀≤Real.exp (z 1)*η:=(div_le_iff₀ hη).mp h2
    have h3:=mul_le_mul_of_nonneg_right h1 (Real.exp_pos (z 1)).le
    have h4:=mul_le_mul_of_nonneg_left h3 hη.le
    nlinarith only [h2',h4]
  have hcoef':D₀≤η*a^2 := by
    have ha':D₀/η≤a:=(le_max_right _ _).trans ha
    have hp:D₀≤a*η:=(div_le_iff₀ hη).mp ha'
    have hs:=mul_le_mul_of_nonneg_right ha1 hap
    have hh:=mul_le_mul_of_nonneg_left hs hη.le
    nlinarith only [hp,hh]
  let Etime:=∑ j:I×(Fin 3→I),(D 0 (us j.1 j.2) z)^2
  let Eu:=∑ j:I×(Fin 3→I),(us j.1 j.2 z)^2
  let Es:=∑ j:I×(Fin 3→I),(E₀ j.1 j.2)^2
  have h1:=mul_le_mul_of_nonneg_right hcoef (show 0≤Etime from Finset.sum_nonneg fun _ _=>sq_nonneg _)
  have h2:=mul_le_mul_of_nonneg_right hcoef' (show 0≤Eu from Finset.sum_nonneg fun _ _=>sq_nonneg _)
  have hEs:η*(∑ j:I×(Fin 3→I),((Real.exp (z 1)*D 0 (us j.1 j.2) z)^2+a^2*(us j.1 j.2 z)^2))=
      η*((Real.exp (z 1))^2*Etime+a^2*Eu):=by
    simp only [mul_pow,Finset.sum_add_distrib,←Finset.mul_sum,Etime,Eu]
  have hTw:(∑ j:I×(Fin 3→I),(cylDirection Kd (us j.1 j.2) z)^2)≤
      (1-δ/2)*(∑ j:I×(Fin 3→I),cylQuadratic Q (us j.1 j.2) z)+
      η*(∑ j:I×(Fin 3→I),((Real.exp (z 1)*D 0 (us j.1 j.2) z)^2+a^2*(us j.1 j.2 z)^2))+
      2*D₀*Es := by
    rw [hEs]
    change Crot*(∑ j:I×(Fin 3→I),(cylDirection (c.chartLeadingDrift S.rotGen) (us j.1 j.2) z)^2)≤Crot*(B*(2*Etime+2*Es+Eu)) at hb
    change _≤(1-δ/2)*(∑ j:I×(Fin 3→I),cylQuadratic Q (us j.1 j.2) z)+Crot*(∑ j:I×(Fin 3→I),(cylDirection (c.chartLeadingDrift S.rotGen) (us j.1 j.2) z)^2) at hKsum
    unfold D₀ at *
    nlinarith only [hb,hKsum,h1,h2]
  have h:=cylTwistDefect_sum_le_source (μ:=μ) (a:=fun _=>a) (Q:=Q) (K:=Kd)
    (us:=fun j:I×(Fin 3→I)=>us j.1 j.2) hμ hap hTw
  exact h.trans_eq (by change μ z*(2*a*(2*D₀*Es))=4*D₀*μ z*a*Es;ring)

end NormalChart4
end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
