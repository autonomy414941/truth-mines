/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeMoserLocalBound3
import all TruthMines.Results.KerrDeSitterUniqueness.NativeMoserEnergy3
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-! # The genuine logarithmic Caccioppoli test for conductivity supersolutions

The smooth scalar case of the logarithmic step in MIT 18.156
(Spring 2016), De Giorgi--Nash--Moser lectures, Lemmas 3.2--3.3 (pp. 7--8).
The favorable sign holds for positive supersolutions as well.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff ENNReal RealInnerProductSpace
open TruthMines.Core.Analysis
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Analysis.HolderSpaces
namespace TruthMines.Results.KerrDeSitterUniqueness.MoserLocal

/-- Literal negative logarithm of the positive scalar physical field. -/
def conductivityNegLog (h:E→ℝ)(z:E):ℝ:=-Real.log (h z)

theorem conductivityNegLog_smoothOn {U:Set E}(h:E→ℝ)
    (hh:ContDiffOn ℝ ∞ h U)(hpos:∀x∈U,0<h x):
    ContDiffOn ℝ ∞ (conductivityNegLog h) U:=
  (hh.log (fun x hx=>(hpos x hx).ne')).neg

private theorem negLog_partial {U:Set E}(hU:IsOpen U)(h:E→ℝ)
    (hh:ContDiffOn ℝ ∞ h U)(hpos:∀x∈U,0<h x){x:E}(hx:x∈U)(i:Fin 3):
    partialDeriv i (conductivityNegLog h) x= -(h x)⁻¹*partialDeriv i h x:=by
  have hd:HasDerivAt (fun t:ℝ=>-Real.log t) (-(h x)⁻¹) (h x):=
    (Real.hasDerivAt_log (hpos x hx).ne').neg
  have H:=(hd.comp_hasFDerivAt x ((hh.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt).fderiv
  change (fderiv ℝ ((fun t:ℝ=>-Real.log t)∘h) x) (stdBasis i)=_
  rw [H]
  rfl

private theorem negInv_partial {h:E→ℝ}{x:E}(hh:DifferentiableAt ℝ h x)(hn:h x≠0)(i:Fin 3):
    partialDeriv i (fun y=>-(h y)⁻¹) x=(h x)⁻¹^2*partialDeriv i h x:=by
  have hd:= (hasDerivAt_inv hn).neg
  have H:=(hd.comp_hasFDerivAt x hh.hasFDerivAt).fderiv
  change (fderiv ℝ ((-fun y:ℝ=>y⁻¹)∘h) x) (stdBasis i)=_
  rw [H]
  simp [partialDeriv,inv_pow]

/-- Exact local conductivity chain rule for the actual negative log. -/
theorem conductivityNegLog_divergence {U:Set E}(hU:IsOpen U)(a h:E→ℝ)
    (ha:ContDiffOn ℝ ∞ a U)(hh:ContDiffOn ℝ ∞ h U)(hpos:∀x∈U,0<h x){x:E}(hx:x∈U):
    conductivityDiv a (conductivityNegLog h) x=
      -(h x)⁻¹*conductivityDiv a h x+a x*gradSq (conductivityNegLog h) x:=by
  let w:=conductivityNegLog h
  have hs:=hh.contDiffAt (hU.mem_nhds hx)
  have as:=ha.contDiffAt (hU.mem_nhds hx)
  have hd(i:Fin 3):DifferentiableAt ℝ (partialDeriv i h) x:=
    ((hs.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp)
  have H(i:Fin 3):partialDeriv i (fun y=>a y*partialDeriv i w y) x=
      -(h x)⁻¹*partialDeriv i (fun y=>a y*partialDeriv i h y) x+
        a x*(partialDeriv i w x)^2:=by
    have Eqg:(fun y=>a y*partialDeriv i w y)=ᶠ[𝓝 x] (fun y=>-(h y)⁻¹*(a y*partialDeriv i h y)):=by
      filter_upwards [hU.mem_nhds hx] with y hy
      change a y*partialDeriv i (conductivityNegLog h) y=_
      rw [negLog_partial hU h hh hpos hy i]
      ring
    have hi:DifferentiableAt ℝ (fun y=>-(h y)⁻¹) x:=
      ((hs.differentiableAt (by simp)).inv (hpos x hx).ne').neg
    have EE:partialDeriv i (fun y=>a y*partialDeriv i w y) x=
        partialDeriv i (fun y=>-(h y)⁻¹*(a y*partialDeriv i h y)) x:=by
      exact congrArg (fun L:E→L[ℝ]ℝ=>L (stdBasis i)) Eqg.fderiv_eq
    have P:=partialDeriv_mul (k:=i) (f:=fun y=>-(h y)⁻¹)
      (g:=fun y=>a y*partialDeriv i h y) hi ((as.differentiableAt (by simp)).mul (hd i))
    change partialDeriv i (fun y=>-(h y)⁻¹*(a y*partialDeriv i h y)) x=
      partialDeriv i (fun y=>-(h y)⁻¹) x*(a x*partialDeriv i h x)+
        -(h x)⁻¹*partialDeriv i (fun y=>a y*partialDeriv i h y) x at P
    rw [EE,P,negInv_partial (hs.differentiableAt (by simp)) (hpos x hx).ne']
    change _=-(h x)⁻¹*partialDeriv i (fun y=>a y*partialDeriv i h y) x+
      a x*(partialDeriv i (conductivityNegLog h) x)^2
    rw [negLog_partial hU h hh hpos hx i]
    ring
  change conductivityDiv a w x=_
  unfold conductivityDiv gradSq
  simp_rw [H,Finset.sum_add_distrib,←Finset.mul_sum]
  rfl

/-- Favorable supersolution sign for the negative logarithm. -/
theorem conductivityNegLog_subsolution {U:Set E}(hU:IsOpen U)(a h:E→ℝ)
    (ha:ContDiffOn ℝ ∞ a U)(hh:ContDiffOn ℝ ∞ h U)(hpos:∀x∈U,0<h x)
    {x:E}(hx:x∈U)(hdiv:conductivityDiv a h x≤0):
    a x*gradSq (conductivityNegLog h) x≤conductivityDiv a (conductivityNegLog h) x:=by
  rw [conductivityNegLog_divergence hU a h ha hh hpos hx]
  have H:0≤-(h x)⁻¹*conductivityDiv a h x:=
    mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (inv_nonneg.mpr (hpos x hx).le)) hdiv
  linarith

/-- Compact-test logarithmic energy estimate for the actual subsolution
with its stronger quadratic-gradient forcing. -/
private theorem log_compact_test_energy (a w η:E→ℝ)(ha:ContDiff ℝ ∞ a)(hw:ContDiff ℝ ∞ w)
    {K:Set E}(hη:IsSmoothTestOn K η){κ:ℝ}(hκ:1≤κ)
    (hp:∀x∈K,1/κ≤a x∧a x≤κ∧a x*gradSq w x≤conductivityDiv a w x):
    (∫x,η x^2*gradSq w x)≤4*κ^2*(∫x,gradSq η x):=by
  let φ:=fun z=>η z^2
  have hφ:IsSmoothTestOn K φ:=hη.sq
  let L:=fun z=>η z^2*gradSq w z
  let A:=fun z=>a z*L z
  let E0:=gradSq η
  let I:=fun (i:Fin 3) z=>a z*partialDeriv i w z*partialDeriv i φ z
  let J:=fun (i:Fin 3) z=>partialDeriv i (fun y=>a y*partialDeriv i w y) z*φ z
  let P:=fun z=>∑i,I i z
  let Q:=fun z=>∑i,J i z
  have hk:0<κ:=by linarith
  have hLI:Integrable L volume:=((hφ.continuous.mul (gradSq_continuous hw)).integrable_of_hasCompactSupport hφ.2.1.mul_right)
  have hAI:Integrable A volume:=((ha.continuous.mul (hφ.continuous.mul (gradSq_continuous hw))).integrable_of_hasCompactSupport
    hφ.2.1.mul_right.mul_left)
  have hEI:Integrable E0 volume:=(gradSq_continuous hη.1).integrable_of_hasCompactSupport (gradSq_compact hη.2.1)
  have hI(i:Fin 3):Integrable (I i) volume:=
    ((hφ.partialDeriv_test i).mul_left_of_contDiff (ha.mul (partialDeriv_smooth hw i))).integrable
  have hJ(i:Fin 3):Integrable (J i) volume:=
    (hφ.mul_left_of_contDiff (partialDeriv_smooth (ha.mul (partialDeriv_smooth hw i)) i)).integrable
  have hPI:Integrable P volume:=integrable_finsetSum _ fun i _=>hI i
  have hQI:Integrable Q volume:=integrable_finsetSum _ fun i _=>hJ i
  have hIBP(i:Fin 3):(∫z,I i z)= -(∫z,J i z):=
    (show IsC1TestOn K φ from ⟨hφ.contDiff_one,hφ.2⟩).integral_mul_fderiv
      (μ:=volume) ((ha.mul (partialDeriv_smooth hw i)).of_le (by simp)) (stdBasis i)
  have hPQ:(∫z,P z)= -(∫z,Q z):=by
    unfold P Q
    rw [integral_finsetSum _ (fun i _=>hI i),integral_finsetSum _ (fun i _=>hJ i)]
    simp_rw [hIBP,Finset.sum_neg_distrib]
  have hApoint(z:E):A z≤Q z:=by
    change a z*(η z^2*gradSq w z)≤∑i:Fin 3,partialDeriv i (fun y=>a y*partialDeriv i w y) z*φ z
    rw [←Finset.sum_mul]
    change a z*(η z^2*gradSq w z)≤conductivityDiv a w z*φ z
    by_cases hz:z∈K
    · dsimp [φ]
      nlinarith only [mul_le_mul_of_nonneg_right (hp z hz).2.2 (sq_nonneg (η z))]
    · rw [hη.eq_zero_of_notMem hz,hφ.eq_zero_of_notMem hz]
      simp
  have hSign:(∫z,A z)≤ -(∫z,P z):=by
    have I0:=integral_mono hAI hQI hApoint
    rw [hPQ,neg_neg]
    exact I0
  have hpoint(z:E):-P z≤(1/2)*A z+2*κ*E0 z:=by
    by_cases hz:z∈K
    · have ha0:0≤a z:=(div_nonneg zero_le_one hk.le).trans (hp z hz).1
      have H(i:Fin 3):-I i z≤(1/2)*a z*(η z*partialDeriv i w z)^2+2*κ*(partialDeriv i η z)^2:=by
        have hD:partialDeriv i φ z=2*η z*partialDeriv i η z:=
          partialDeriv_sq (hη.1.differentiable (by simp) z)
        unfold I
        rw [hD]
        nlinarith only [mul_nonneg ha0 (sq_nonneg (η z*partialDeriv i w z+2*partialDeriv i η z)),
          mul_le_mul_of_nonneg_right (hp z hz).2.1 (sq_nonneg (partialDeriv i η z))]
      have HS:(∑ i:Fin 3,(η z*partialDeriv i w z)^2)=η z^2*gradSq w z:=by
        unfold gradSq
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _=>by ring
      calc
        _=∑i:Fin 3,-I i z:=by simp [P,Finset.sum_neg_distrib]
        _≤∑i:Fin 3,((1/2)*a z*(η z*partialDeriv i w z)^2+2*κ*(partialDeriv i η z)^2):=
          Finset.sum_le_sum fun i _=>H i
        _=_:=by
          rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,HS]
          unfold A L E0 gradSq
          ring
    · have h0(i:Fin 3):partialDeriv i φ z=0:=(hφ.partialDeriv_test i).eq_zero_of_notMem hz
      have h1(i:Fin 3):partialDeriv i η z=0:=(hη.partialDeriv_test i).eq_zero_of_notMem hz
      simp [P,I,A,L,E0,gradSq,h0,h1,hη.eq_zero_of_notMem hz]
  have H0:=integral_mono hPI.neg ((hAI.const_mul (1/2:ℝ)).add (hEI.const_mul (2*κ))) hpoint
  change (∫z,-P z)≤∫z,(1/2)*A z+2*κ*E0 z at H0
  rw [integral_neg,integral_add (hAI.const_mul (1/2:ℝ)) (hEI.const_mul (2*κ)),
    integral_const_mul,integral_const_mul] at H0
  have hAB:(∫z,A z)≤4*κ*(∫z,E0 z):=by linarith only [hSign,H0]
  have hLpoint(z:E):L z≤κ*A z:=by
    by_cases hz:z∈K
    · have ha1:1≤κ*a z:=by
        have J0:1≤a z*κ:=(div_le_iff₀ hk).mp (hp z hz).1
        linarith
      have hl:0≤L z:=mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _=>sq_nonneg _)
      change L z≤κ*(a z*L z)
      nlinarith only [mul_le_mul_of_nonneg_right ha1 hl]
    · simp [L,A,hη.eq_zero_of_notMem hz]
  have H1:=integral_mono hLI (hAI.const_mul κ) hLpoint
  rw [integral_const_mul] at H1
  exact H1.trans ((mul_le_mul_of_nonneg_left hAB hk.le).trans_eq (by ring))

/-- Uniform ordinary logarithmic gradient energy in B(2R), for the
actual positive supersolution on B(4R). No derivatives of the
coefficient and no bound on the absolute size of the negative log
are assumed. -/
theorem conductivityNegLog_caccioppoli_uniform {R κ:ℝ}(hR:0<R)(hκ:1≤κ):
    ∃N≥0,∀(c:E)(a h:E→ℝ),
      ContDiffOn ℝ ∞ a (ball c (4*R))→ContDiffOn ℝ ∞ h (ball c (4*R))→
      (∀z∈ball c (4*R),1/κ≤a z∧a z≤κ∧0<h z∧conductivityDiv a h z≤0)→
      let w:=conductivityNegLog h
      IntegrableOn (gradSq w) (ball c (2*R))∧(∫z in ball c (2*R),gradSq w z)≤N:=by
  let D:=ballCutoffGradConst/(3*R-2*R)
  let N:=4*κ^2*(D^2*volume.real (ball (0:E) (3*R)))
  have hN:0≤N:=by unfold N;positivity
  refine ⟨N,hN,?_⟩
  intro c a h ha hh hp
  let U:=ball c (4*R)
  let K:=closedBall c (3*R)
  let w:=conductivityNegLog h
  have hws:ContDiffOn ℝ ∞ w U:=conductivityNegLog_smoothOn h hh (fun z hz=>(hp z hz).2.2.1)
  have hKU:K⊆U:=closedBall_subset_ball (by linarith)
  obtain ⟨a',ha',_,haeq⟩:=exists_compact_smooth_extension (isCompact_closedBall c (3*R)) isOpen_ball hKU
    (fun z hz=>ha.contDiffAt (isOpen_ball.mem_nhds hz))
  obtain ⟨w',hw',_,hweq⟩:=exists_compact_smooth_extension (isCompact_closedBall c (3*R)) isOpen_ball hKU
    (fun z hz=>hws.contDiffAt (isOpen_ball.mem_nhds hz))
  have hgeq(z:E)(hz:z∈K):gradSq w' z=gradSq w z:=by
    unfold gradSq partialDeriv
    rw [(hweq z hz).fderiv_eq]
  have hP':∀z∈K,1/κ≤a' z∧a' z≤κ∧a' z*gradSq w' z≤conductivityDiv a' w' z:=by
    intro z hz
    rw [(haeq z hz).self_of_nhds,hgeq z hz,conductivityDiv_congr_of_eventuallyEq (haeq z hz) (hweq z hz)]
    have h0:=hp z (hKU hz)
    exact ⟨h0.1,h0.2.1,conductivityNegLog_subsolution isOpen_ball a h ha hh
      (fun y hy=>(hp y hy).2.2.1) (hKU hz) h0.2.2.2⟩
  let η:=ballCutoff c (2*R) (3*R)
  have hη:IsSmoothTestOn K η:=isSmoothTestOn_ballCutoff (by positivity) (by linarith) Subset.rfl
  have HE:=log_compact_test_energy a' w' η ha' hw' hη hκ hP'
  have hIη:Integrable (gradSq η) volume:=(gradSq_continuous hη.1).integrable_of_hasCompactSupport (gradSq_compact hη.2.1)
  have hE:(∫z,gradSq η z)≤D^2*volume.real (ball (0:E) (3*R)):=by
    have hi:IntegrableOn (fun _:E=>D^2) K:=integrableOn_const measure_closedBall_lt_top.ne
    calc
      _=∫z in K,gradSq η z:=(setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun z hz=>gradSq_zero_of_notMem hη hz)).symm
      _≤∫z in K,D^2:=by
        apply setIntegral_mono_on hIη.integrableOn hi measurableSet_closedBall
        intro z _
        have H:=sum_partialDeriv_sq_le_norm_fderiv_sq (f:=η) (x:=z)
        have J:=norm_fderiv_ballCutoff_le (r:=2*R) (R:=3*R) (x₀:=c) (by positivity) (by linarith) z
        exact H.trans (pow_le_pow_left₀ (norm_nonneg _) J 2)
      _=∫z in ball c (3*R),D^2:=setIntegral_congr_set (ball_ae_eq_closedBall_of_pos c (by positivity)).symm
      _=_:=by
        rw [integral_const,smul_eq_mul,measureReal_restrict_apply_univ,measureReal_def,Measure.addHaar_ball_center volume c,measureReal_def]
        ring
  have hL:Integrable (fun z=>η z^2*gradSq w' z) volume:=
    ((hη.sq).continuous.mul (gradSq_continuous hw')).integrable_of_hasCompactSupport (hη.sq).2.1.mul_right
  have hsub:ball c (2*R)⊆K:=(ball_subset_ball (by linarith)).trans ball_subset_closedBall
  have hEq:∀z∈ball c (2*R),gradSq w z=η z^2*gradSq w' z:=by
    intro z hz
    change gradSq w z=ballCutoff c (2*R) (3*R) z^2*gradSq w' z
    rw [ballCutoff_eq_one_of_mem_closedBall (by positivity) (by linarith) (ball_subset_closedBall hz),one_pow,one_mul,hgeq z (hsub hz)]
  have hi:IntegrableOn (gradSq w) (ball c (2*R)):=
    hL.integrableOn.congr_fun (fun z hz=>(hEq z hz).symm) measurableSet_ball
  refine ⟨hi,?_⟩
  calc
    _=∫z in ball c (2*R),η z^2*gradSq w' z:=setIntegral_congr_fun measurableSet_ball hEq
    _≤∫z,η z^2*gradSq w' z:=setIntegral_le_integral hL (Eventually.of_forall fun z=>
      mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _=>sq_nonneg _))
    _≤4*κ^2*(∫z,gradSq η z):=HE
    _≤N:=mul_le_mul_of_nonneg_left hE (by positivity)

end TruthMines.Results.KerrDeSitterUniqueness.MoserLocal
end
