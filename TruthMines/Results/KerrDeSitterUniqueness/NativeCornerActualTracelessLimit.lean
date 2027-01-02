/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerShiftedVirasoro
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerInteriorTwistDecay
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskTracelessWeakLimit
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerHalfPlaneSystem
import all TruthMines.Results.KerrDeSitterUniqueness.LocalDiskTracelessWeakLimit
import Mathlib.Tactic

/-! # Conditional actual normalized static traceless limit

On the true interior strip, the density logarithm identity removes
the apparent division by the density from the nonlinear first-jet
source. The exact twist source has vanishing compact L¹ mass. Thus
stipulated compact C¹ convergence gives the actual L¹ traceless
source limit and the existing distributional passage. No extraction
or boundary limit is proved.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff BigOperators
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def cornerTracelessFirstPair (f g:E₂→ℝ)(z:E₂):ℝ :=
  partialDeriv 0 f z*partialDeriv 0 g z-partialDeriv 1 f z*partialDeriv 1 g z

/-- Polynomial first-jet form of the actual static source after using
the logarithmic density identity. -/
def cornerStaticTracelessSource (q p σ:E₂→ℝ)(z:E₂):ℝ :=
  2*cornerTracelessFirstPair σ q z+2*cornerTracelessFirstPair q p z-
    2*q z*cornerTracelessFirstPair p p z


/-- The actual symmetric mixed first-jet pairing. -/
def cornerMixedFirstPair (f g:E₂→ℝ)(z:E₂):ℝ :=
  (1/2:ℝ)*(partialDeriv 0 f z*partialDeriv 1 g z+partialDeriv 1 f z*partialDeriv 0 g z)

/-- Polynomial first-jet form of the actual static mixed source. -/
def cornerStaticMixedSource (q p σ:E₂→ℝ)(z:E₂):ℝ :=
  2*cornerMixedFirstPair σ q z+2*cornerMixedFirstPair q p z-
    2*q z*cornerMixedFirstPair p p z

private def selectedPair (mixed:Bool)(f g:E₂→ℝ)(z:E₂):ℝ :=
  if mixed then cornerMixedFirstPair f g z else cornerTracelessFirstPair f g z

private def selectedSource (mixed:Bool)(q p σ:E₂→ℝ)(z:E₂):ℝ :=
  2*selectedPair mixed σ q z+2*selectedPair mixed q p z-2*q z*selectedPair mixed p p z

private def selectedTwist (mixed:Bool)(Z:Fin 2→E₂→ℝ)(z:E₂):ℝ :=
  if mixed then Z 0 z*Z 1 z else (Z 0 z)^2-(Z 1 z)^2

private theorem selectedTwist_bound (mixed:Bool)(Z:Fin 2→E₂→ℝ)(z:E₂):
    |selectedTwist mixed Z z|≤∑i:Fin 2,(Z i z)^2:=by
  rw [Fin.sum_univ_two]
  cases mixed
  · change |(Z 0 z)^2-(Z 1 z)^2|≤_
    exact abs_le.mpr ⟨by linarith [sq_nonneg (Z 0 z)],by linarith [sq_nonneg (Z 1 z)]⟩
  · change |Z 0 z*Z 1 z|≤_
    rw [abs_mul]
    have H:=sq_nonneg (|Z 0 z|-|Z 1 z|)
    rw [sub_sq, sq_abs, sq_abs] at H
    nlinarith [abs_nonneg (Z 0 z),abs_nonneg (Z 1 z)]

private theorem partial_log_at {q:E₂→ℝ}{z:E₂}(hq:DifferentiableAt ℝ q z)
    (hn:q z≠0)(i:Fin 2):
    partialDeriv i (fun x=>Real.log (q x)) z=partialDeriv i q z/q z:=by
  unfold partialDeriv
  rw [(hq.hasFDerivAt.log hn).fderiv]
  simp [div_eq_mul_inv,mul_comm]

private theorem actual_shifted_static_source (mixed:Bool)(S:Space)(T:GlobalTwist S)(left north:Bool)
    {r0:ℝ}(hr:0<r0)(t:ℝ)(hD:0<nativeCornerDensityMoment S T left north r0 t){z:E₂}
    (hz:logCornerMap S.μ left north r0 (cornerShiftEquiv t z)∈Exterior):
    let q:=nativeCornerD0NormalizedDensity S T left north r0 t
    let p:=nativeCornerD0NormalizedP S T left north r0 t
    let σ:=nativeCornerD0NormalizedSigma S T left north r0 t
    let Z:=hyperbolicZ (nativeCornerShiftedRawP S T left north r0 t)
      (nativeCornerShiftedActualY S T left north r0 t)
    selectedSecond mixed q z=selectedSource mixed q p σ z-2*q z*selectedTwist mixed Z z ∧
    (∑i:Fin 2,(Z i z)^2)=logCornerTwistSource S T left north r0 (cornerShiftEquiv t z):=by
  let q:=nativeCornerD0NormalizedDensity S T left north r0 t
  let p:=nativeCornerD0NormalizedP S T left north r0 t
  let a:=nativeCornerD0NormalizedA S T left north r0 t
  let σ:=nativeCornerD0NormalizedSigma S T left north r0 t
  let Z:=hyperbolicZ (nativeCornerShiftedRawP S T left north r0 t)
    (nativeCornerShiftedActualY S T left north r0 t)
  have hq:ContDiff ℝ ∞ q:=nativeCornerD0NormalizedDensity_smooth S T left north r0 t
  have hqpos:0<q z:=div_pos (logCornerR_pos S T left north r0 hz) hD
  obtain ⟨hp0,_,ha0,_⟩:=corner_orbit_fields_smoothAt S T left north r0 hz
  have hp:ContDiffAt ℝ ∞ p z:=(cornerNormalizedPull_smoothAt 1 t hp0).sub contDiffAt_const
  have ha:ContDiffAt ℝ ∞ a z:=(cornerNormalizedPull_smoothAt 1 t ha0).sub contDiffAt_const
  have hgeom:∀ᶠ y in 𝓝 z,logCornerMap S.μ left north r0 (cornerShiftEquiv t y)∈Exterior:=
    ((logCornerMap_smooth S.μ left north r0).continuous.comp
      (euclideanPlane.contDiff.comp (horizonAffine_smooth t 0 false)).continuous).continuousAt.tendsto.eventually
        ((isOpen_Ioo.prod isOpen_Ioo:IsOpen Exterior).mem_nhds hz)
  have hgerm:(fun y=>Real.log (q y))=ᶠ[𝓝 z] fun y=>a y+p y:=by
    filter_upwards [hgeom] with y hy
    exact nativeCornerD0Normalized_log_eq S T left north r0 t hD hy
  have hA(i:Fin 2):partialDeriv i a z=partialDeriv i q z/q z-partialDeriv i p z:=by
    have H:partialDeriv i (fun y=>Real.log (q y)) z=partialDeriv i (fun y=>a y+p y) z:=by
      unfold partialDeriv
      rw [hgerm.fderiv_eq]
    rw [partial_log_at (hq.differentiable (by simp) z) hqpos.ne' i,
      partialDeriv_add (ha.differentiableAt (by simp)) (hp.differentiableAt (by simp))] at H
    linarith
  obtain ⟨H0,H1,hZ⟩:=nativeCornerD0Normalized_traceless_constraints S T left north hr t hD hz
  have hpair:q z*selectedPair mixed a p z=
      selectedPair mixed q p z-q z*selectedPair mixed p p z:=by
    cases mixed <;> simp only [selectedPair,Bool.false_eq_true,ite_false,ite_true,
      cornerMixedFirstPair,cornerTracelessFirstPair] <;> rw [hA 0,hA 1] <;>
      field_simp [hqpos.ne'] <;> ring
  change selectedSecond mixed q z=selectedSource mixed q p σ z-2*q z*selectedTwist mixed Z z∧_
  refine ⟨?_,hZ⟩
  unfold selectedSource
  cases mixed
  · change tracelessSecond q z-2*cornerTracelessFirstPair σ q z-
      2*q z*cornerTracelessFirstPair a p z+2*q z*((Z 0 z)^2-(Z 1 z)^2)=0 at H0
    change tracelessSecond q z=2*cornerTracelessFirstPair σ q z+
      2*cornerTracelessFirstPair q p z-2*q z*cornerTracelessFirstPair p p z-
      2*q z*((Z 0 z)^2-(Z 1 z)^2)
    change q z*cornerTracelessFirstPair a p z=
      cornerTracelessFirstPair q p z-q z*cornerTracelessFirstPair p p z at hpair
    linear_combination H0+2*hpair
  · change mixedSecond q z-partialDeriv 0 σ z*partialDeriv 1 q z-
      partialDeriv 1 σ z*partialDeriv 0 q z-
      q z*(partialDeriv 0 a z*partialDeriv 1 p z+partialDeriv 1 a z*partialDeriv 0 p z)+
      2*q z*Z 0 z*Z 1 z=0 at H1
    change mixedSecond q z=2*cornerMixedFirstPair σ q z+
      2*cornerMixedFirstPair q p z-2*q z*cornerMixedFirstPair p p z-
      2*q z*(Z 0 z*Z 1 z)
    change q z*cornerMixedFirstPair a p z=
      cornerMixedFirstPair q p z-q z*cornerMixedFirstPair p p z at hpair
    unfold cornerMixedFirstPair at hpair ⊢
    linear_combination H1+2*hpair

private theorem compact_uniform_real_bound {K:Set E₂}(hK:IsCompact K)
    {f:ℕ→E₂→ℝ}{g:E₂→ℝ}(hg:ContinuousOn g K)(h:TendstoUniformlyOn f g atTop K):
    ∃M≥0,∀ᶠ n in atTop,∀z∈K,|f n z|≤M:=by
  obtain ⟨B,hB⟩:=hK.exists_bound_of_continuousOn hg
  let M:=max B 0+1
  refine ⟨M,by dsimp [M];positivity,?_⟩
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp h) 1 (by norm_num)] with n hn z hz
  have H:=hn z hz
  rw [Real.dist_eq,abs_sub_comm] at H
  have hb:|g z|≤max B 0:=(show |g z|≤B by simpa [Real.norm_eq_abs] using hB z hz).trans (le_max_left _ _)
  calc
    |f n z|=|(f n z-g z)+g z|:=by ring_nf
    _≤|f n z-g z| + |g z|:=abs_add_le _ _
    _≤M:=by dsimp [M];linarith

private theorem compact_uniform_real_mul {K:Set E₂}(hK:IsCompact K)
    {f g:ℕ→E₂→ℝ}{u v:E₂→ℝ}(hu:ContinuousOn u K)(hv:ContinuousOn v K)
    (hf:TendstoUniformlyOn f u atTop K)(hg:TendstoUniformlyOn g v atTop K):
    TendstoUniformlyOn (fun n z=>f n z*g n z) (fun z=>u z*v z) atTop K:=by
  obtain ⟨B,hB⟩:=hK.exists_bound_of_continuousOn hu
  obtain ⟨C,hC,hgb⟩:=compact_uniform_real_bound hK hv hg
  let M:=max B C+1
  have hM:0<M:=by dsimp [M];linarith [le_max_right B C]
  have hBM:B≤M:=by dsimp [M];linarith [le_max_left B C]
  have hCM:C≤M:=by dsimp [M];linarith [le_max_right B C]
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  let e:=ε/(2*M+1)
  have he:0<e:=div_pos hε (by positivity)
  have heM:2*M*e<ε:=by
    have E:(2*M+1)*e=ε:=by dsimp [e];field_simp
    linarith
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hf) e he,(Metric.tendstoUniformlyOn_iff.mp hg) e he,hgb]
    with n hfn hgn hgbn z hz
  have Hf:=hfn z hz
  have Hg:=hgn z hz
  rw [Real.dist_eq,abs_sub_comm] at Hf Hg
  have huB:|u z|≤M:=(show |u z|≤B by simpa [Real.norm_eq_abs] using hB z hz).trans hBM
  have hgB:|g n z|≤M:=(hgbn z hz).trans hCM
  rw [Real.dist_eq,abs_sub_comm]
  calc
    |f n z*g n z-u z*v z|=|(f n z-u z)*g n z+u z*(g n z-v z)|:=by ring_nf
    _≤|(f n z-u z)*g n z| + |u z*(g n z-v z)|:=abs_add_le _ _
    _=|f n z-u z| * |g n z| + |u z| * |g n z-v z|:=by rw [abs_mul,abs_mul]
    _≤e*M+M*e:=add_le_add
      (mul_le_mul Hf.le hgB (abs_nonneg _) he.le)
      (mul_le_mul huB Hg.le (abs_nonneg _) hM.le)
    _<ε:=by linarith

private theorem compact_uniform_partial {K:Set E₂}{f:ℕ→E₂→ℝ}{g:E₂→ℝ}
    (h:TendstoUniformlyOn (fun n=>fderiv ℝ (f n)) (fderiv ℝ g) atTop K)(i:Fin 2):
    TendstoUniformlyOn (fun n=>partialDeriv i (f n)) (partialDeriv i g) atTop K:=by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp h) ε hε] with n hn z hz
  have H:=hn z hz
  rw [dist_eq_norm] at H
  rw [dist_eq_norm]
  have E:=ContinuousLinearMap.le_opNorm (fderiv ℝ g z-fderiv ℝ (f n) z) (stdBasis i)
  rw [norm_stdBasis,mul_one] at E
  exact E.trans_lt H

private theorem firstPair_continuousOn (mixed:Bool) {U:Set E₂}(hU:IsOpen U){f g:E₂→ℝ}
    (hf:ContDiffOn ℝ 1 f U)(hg:ContDiffOn ℝ 1 g U):
    ContinuousOn (selectedPair mixed f g) U:=by
  have H {v:E₂→ℝ}(hv:ContDiffOn ℝ 1 v U)(i:Fin 2):ContinuousOn (partialDeriv i v) U:=
    ((hv.fderiv_of_isOpen hU (m:=0) (by norm_num)).clm_apply contDiffOn_const).continuousOn
  cases mixed
  · exact ((H hf 0).mul (H hg 0)).sub ((H hf 1).mul (H hg 1))
  · exact continuousOn_const.mul (((H hf 0).mul (H hg 1)).add ((H hf 1).mul (H hg 0)))

private theorem firstPair_uniform (mixed:Bool) {U K:Set E₂}(hU:IsOpen U)(hK:IsCompact K)(hKU:K⊆U)
    {f g:ℕ→E₂→ℝ}{u v:E₂→ℝ}(hu:ContDiffOn ℝ 1 u U)(hv:ContDiffOn ℝ 1 v U)
    (hf:TendstoUniformlyOn (fun n=>fderiv ℝ (f n)) (fderiv ℝ u) atTop K)
    (hg:TendstoUniformlyOn (fun n=>fderiv ℝ (g n)) (fderiv ℝ v) atTop K):
    TendstoUniformlyOn (fun n=>selectedPair mixed (f n) (g n))
      (selectedPair mixed u v) atTop K:=by
  have H {w:E₂→ℝ}(hw:ContDiffOn ℝ 1 w U)(i:Fin 2):ContinuousOn (partialDeriv i w) K:=
    (((hw.fderiv_of_isOpen hU (m:=0) (by norm_num)).clm_apply contDiffOn_const).continuousOn).mono hKU
  have Z(i j:Fin 2):TendstoUniformlyOn (fun n z=>partialDeriv i (f n) z*partialDeriv j (g n) z)
      (fun z=>partialDeriv i u z*partialDeriv j v z) atTop K:=
    compact_uniform_real_mul hK (H hu i) (H hv j) (compact_uniform_partial hf i) (compact_uniform_partial hg j)
  cases mixed
  · exact (Z 0 0).sub (Z 1 1)
  · have hc:TendstoUniformlyOn (fun (_:ℕ) (_:E₂)=>(1/2:ℝ)) (fun _=>1/2) atTop K:=
      tendsto_const_nhds.tendstoUniformlyOn_const K
    exact compact_uniform_real_mul hK continuousOn_const
      (((H hu 0).mul (H hv 1)).add ((H hu 1).mul (H hv 0))) hc ((Z 0 1).add (Z 1 0))

private theorem staticSource_continuousOn (mixed:Bool) {U:Set E₂}(hU:IsOpen U){q p σ:E₂→ℝ}
    (hq:ContDiffOn ℝ 1 q U)(hp:ContDiffOn ℝ 1 p U)(hs:ContDiffOn ℝ 1 σ U):
    ContinuousOn (selectedSource mixed q p σ) U:=
  ((continuousOn_const.mul (firstPair_continuousOn mixed hU hs hq)).add
    (continuousOn_const.mul (firstPair_continuousOn mixed hU hq hp))).sub
      ((continuousOn_const.mul hq.continuousOn).mul (firstPair_continuousOn mixed hU hp hp))

private theorem staticSource_uniform (mixed:Bool) {U K:Set E₂}(hU:IsOpen U)(hK:IsCompact K)(hKU:K⊆U)
    {q p σ:ℕ→E₂→ℝ}{v w s:E₂→ℝ}(hv:ContDiffOn ℝ 1 v U)
    (hw:ContDiffOn ℝ 1 w U)(hs:ContDiffOn ℝ 1 s U)
    (hval:TendstoUniformlyOn q v atTop K)
    (hq:TendstoUniformlyOn (fun n=>fderiv ℝ (q n)) (fderiv ℝ v) atTop K)
    (hp:TendstoUniformlyOn (fun n=>fderiv ℝ (p n)) (fderiv ℝ w) atTop K)
    (hσ:TendstoUniformlyOn (fun n=>fderiv ℝ (σ n)) (fderiv ℝ s) atTop K):
    TendstoUniformlyOn (fun n=>selectedSource mixed (q n) (p n) (σ n))
      (selectedSource mixed v w s) atTop K:=by
  have two:TendstoUniformlyOn (fun (_:ℕ) (_:E₂)=>(2:ℝ)) (fun _=>2) atTop K:=
    tendsto_const_nhds.tendstoUniformlyOn_const K
  have H1:=firstPair_uniform mixed hU hK hKU hs hv hσ hq
  have H2:=firstPair_uniform mixed hU hK hKU hv hw hq hp
  have H3:=firstPair_uniform mixed hU hK hKU hw hw hp hp
  have T1:=compact_uniform_real_mul hK continuousOn_const ((firstPair_continuousOn mixed hU hs hv).mono hKU) two H1
  have T2:=compact_uniform_real_mul hK continuousOn_const ((firstPair_continuousOn mixed hU hv hw).mono hKU) two H2
  have T3:=compact_uniform_real_mul hK continuousOn_const (hv.continuousOn.mono hKU) two hval
  have T4:=compact_uniform_real_mul hK ((continuousOn_const.mul hv.continuousOn).mono hKU)
    ((firstPair_continuousOn mixed hU hw hw).mono hKU) T3 H3
  exact (T1.add T2).sub T4

private theorem interior_compact_rect {K:Set E₂}(hK:IsCompact K)
    (hKU:K⊆nativeCornerStrip 0 (Real.pi/2)):
    ∃L≥0,∃η>0,η<Real.pi/4∧K⊆cornerPackedRect (-L) L η (Real.pi/2-η):=by
  obtain ⟨B,hB⟩:=hK.exists_bound_of_continuousOn (EuclideanSpace.proj (0:Fin 2)).continuous.continuousOn
  let L:=max B 0
  have hL:0≤L:=le_max_right _ _
  obtain ⟨a,ha,haK⟩:=hK.exists_forall_le' (f:=fun z:E₂=>z 1)
    (EuclideanSpace.proj (1:Fin 2)).continuous.continuousOn (fun z hz=>(hKU hz).1)
  obtain ⟨b,hb,hbK⟩:=hK.exists_forall_le' (f:=fun z:E₂=>Real.pi/2-z 1)
    (continuous_const.sub (EuclideanSpace.proj (1:Fin 2)).continuous).continuousOn
    (fun z hz=>sub_pos.mpr (hKU hz).2)
  let η:=min (Real.pi/8) (min a b)
  have hη:0<η:=lt_min (by positivity) (lt_min ha hb)
  have hηπ:η<Real.pi/4:=(min_le_left _ _).trans_lt (by linarith [Real.pi_pos])
  refine ⟨L,hL,η,hη,hηπ,?_⟩
  intro z hz
  have hx:|z 0|≤L:=(show |z 0|≤B by simpa [Real.norm_eq_abs] using hB z hz).trans (le_max_left _ _)
  exact ⟨abs_le.mp hx,⟨(min_le_right _ _).trans ((min_le_left _ _).trans (haK z hz)),
    by linarith [(min_le_right (Real.pi/8) (min a b)).trans ((min_le_right a b).trans (hbK z hz))]⟩⟩

/-- Conditional actual pointwise static traceless limit on the true
principal strip. The three compact C¹ limits are explicit hypotheses,
not consequences of the equation proved here. -/
private theorem nativeCornerD0Normalized_static_selected_limit (mixed:Bool) {Λ r0 δ B d Mmax:ℝ}
    (hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)(left north:Bool)
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(t:ℕ→ℝ)(ht:Tendsto t atTop atTop)
    (hpar:∀ᶠ n in atTop,(S n).Λ=Λ∧r0≤(S n).μ*Real.pi/2∧
      (∀north p,p∈relativeAxisCollar north δ → |nativeAxisNormalizedTwist (S n) (T n) north p|≤B)∧
      nativePolarNormalization (S n) (T n) r0 δ B d≤Mmax)
    (v pInf sigmaInf:E₂→ℝ)
    (hv:ContDiffOn ℝ ∞ v (nativeCornerStrip 0 (Real.pi/2)))
    (hp:ContDiffOn ℝ 1 pInf (nativeCornerStrip 0 (Real.pi/2)))
    (hσ:ContDiffOn ℝ 1 sigmaInf (nativeCornerStrip 0 (Real.pi/2)))
    (hlim:∀K:Set E₂,IsCompact K → K⊆nativeCornerStrip 0 (Real.pi/2) →
      let q:=fun n=>nativeCornerD0NormalizedDensity (S n) (T n) left north r0 (t n)
      let p:=fun n=>nativeCornerD0NormalizedP (S n) (T n) left north r0 (t n)
      let σ:=fun n=>nativeCornerD0NormalizedSigma (S n) (T n) left north r0 (t n)
      TendstoUniformlyOn q v atTop K∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (q n)) (fderiv ℝ v) atTop K∧
      TendstoUniformlyOn p pInf atTop K∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (p n)) (fderiv ℝ pInf) atTop K∧
      TendstoUniformlyOn σ sigmaInf atTop K∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (σ n)) (fderiv ℝ sigmaInf) atTop K):
    EqOn (selectedSecond mixed v) (selectedSource mixed v pInf sigmaInf)
      (nativeCornerStrip 0 (Real.pi/2)):=by
  let U:=nativeCornerStrip 0 (Real.pi/2)
  let q:=fun n=>nativeCornerD0NormalizedDensity (S n) (T n) left north r0 (t n)
  let p:=fun n=>nativeCornerD0NormalizedP (S n) (T n) left north r0 (t n)
  let σ:=fun n=>nativeCornerD0NormalizedSigma (S n) (T n) left north r0 (t n)
  let F:=selectedSource mixed v pInf sigmaInf
  let Fn:=fun n=>selectedSource mixed (q n) (p n) (σ n)
  let Vn:=fun n z=>logCornerTwistSource (S n) (T n) left north r0 (cornerShiftEquiv (t n) z)
  have hU:IsOpen U:=nativeCornerStrip_open _ _
  have hq(n:ℕ):ContDiff ℝ ∞ (q n):=nativeCornerD0NormalizedDensity_smooth _ _ _ _ _ _
  have hv1:ContDiffOn ℝ 1 v U:=hv.of_le (by simp)
  have hFc:ContinuousOn F U:=staticSource_continuousOn mixed hU hv1 hp hσ
  obtain ⟨td,htd,c,hc,C,hC,C',hC',HD⟩:=nativeCornerDensityMoment_uniform_compare
    hΛ hr hry hrδ hδ hδπ hB hd hMmax left north
  have hDpos:∀ᶠ n in atTop,0<nativeCornerDensityMoment (S n) (T n) left north r0 (t n):=by
    filter_upwards [hpar,(tendsto_atTop.mp ht) td] with n hn htn
    exact (mul_pos hc (Real.exp_pos _)).trans_le (HD (S n) (T n) (t n) htn hn.1 hn.2.1 hn.2.2.1 hn.2.2.2).1
  have hgeom {K:Set E₂}(hK:IsCompact K)(hKU:K⊆U):
      ∀ᶠ n in atTop,∀z∈K,logCornerMap (S n).μ left north r0 (cornerShiftEquiv (t n) z)∈Exterior:=by
    obtain ⟨L,hL,η,hη,hηπ,hsub⟩:=interior_compact_rect hK hKU
    filter_upwards [hpar,(tendsto_atTop.mp ht) L] with n hn htn z hz
    apply logCornerMap_interior (S n).μ_pos hr (by linarith [hn.2.1,mul_pos (S n).μ_pos Real.pi_pos])
      (by linarith [Real.pi_pos]) left north
    · rw [cornerShiftEquiv_apply]
      exact by dsimp;linarith [(hsub hz).1.1]
    · rw [cornerShiftEquiv_apply]
      exact hKU hz
  have hsrc:∀K:Set E₂,IsCompact K → K⊆U →
      Tendsto (fun n=>∫z in K,|selectedSecond mixed (q n) z-F z|) atTop (𝓝 0):=by
    intro K hK hKU
    obtain ⟨L,hL,η,hη,hηπ,hsub⟩:=interior_compact_rect hK hKU
    obtain ⟨hQ,hQd,_,hPd,_,hSd⟩:=hlim K hK hKU
    have hFu:=staticSource_uniform mixed hU hK hKU hv1 hp hσ hQ hQd hPd hSd
    obtain ⟨M,hM,hqb⟩:=compact_uniform_real_bound hK (hv.continuousOn.mono hKU) hQ
    apply Metric.tendsto_nhds.2
    intro ε hε
    let W:=volume.real K
    have hW:0≤W:=measureReal_nonneg
    let e:=ε/(2*(W+1))
    let εT:=ε/(4*(M+1))
    have he:0<e:=div_pos hε (by positivity)
    have hεT:0<εT:=div_pos hε (by positivity)
    have heW:e*W<ε/2:=by
      have E:2*(W+1)*e=ε:=by dsimp [e];field_simp
      linarith
    have hεTM:2*M*εT<ε/2:=by
      have E:4*(M+1)*εT=ε:=by dsimp [εT];field_simp
      linarith
    obtain ⟨tb,htb,HB⟩:=nativeCorner_interior_twist_energy_uniform_decay
      hΛ hr hry hrδ hδ hδπ hB hd hMmax left north hL hη hηπ hεT
    filter_upwards [hpar,(tendsto_atTop.mp ht) tb,hDpos,hgeom hK hKU,hqb,
      (Metric.tendstoUniformlyOn_iff.mp hFu) e he] with n hn htn hDn hgn hbn hfn
    obtain ⟨hIb,hIV,hmass⟩:=HB (S n) (T n) (t n) htn hn.1 hn.2.1 hn.2.2.1 hn.2.2.2
    have hVK:IntegrableOn (Vn n) K volume:=hIV.mono_set hsub
    have hV0(z:E₂):0≤Vn n z:=logCornerTwistSource_nonneg _ _ _ _ _ _
    have hVN:(∫z in K,Vn n z)≤εT:=by
      have HH:=setIntegral_mono_set hIV (Eventually.of_forall hV0) hsub.eventuallySubset
      rw [integral_add hIb hIV] at hmass
      have hB0:0≤∫z in cornerPackedRect (-L) L η (Real.pi/2-η),‖planarGradient
        (logCornerTwistPlane (S n) (T n) left north r0∘horizonAffine (t n) 0 false) z‖^2:=
        integral_nonneg fun _=>sq_nonneg _
      change (∫z in K,Vn n z)≤∫z in cornerPackedRect (-L) L η (Real.pi/2-η),Vn n z at HH
      change (∫z in cornerPackedRect (-L) L η (Real.pi/2-η),‖planarGradient
        (logCornerTwistPlane (S n) (T n) left north r0∘horizonAffine (t n) 0 false) z‖^2)+
        (∫z in cornerPackedRect (-L) L η (Real.pi/2-η),Vn n z)≤εT at hmass
      exact HH.trans (by linarith)
    have hpoint(z:E₂)(hz:z∈K):|selectedSecond mixed (q n) z-F z|≤e+2*M*Vn n z:=by
      obtain ⟨H,Zsum⟩:=actual_shifted_static_source mixed (S n) (T n) left north hr (t n) hDn (hgn z hz)
      let Z:=hyperbolicZ (nativeCornerShiftedRawP (S n) (T n) left north r0 (t n))
        (nativeCornerShiftedActualY (S n) (T n) left north r0 (t n))
      change selectedSecond mixed (q n) z=Fn n z-2*q n z*selectedTwist mixed Z z at H
      change (∑i:Fin 2,(Z i z)^2)=Vn n z at Zsum
      have HZ:|selectedTwist mixed Z z|≤Vn n z:=
        (selectedTwist_bound mixed Z z).trans (le_of_eq Zsum)
      have HF:=hfn z hz
      rw [Real.dist_eq,abs_sub_comm] at HF
      rw [H,show Fn n z-2*q n z*selectedTwist mixed Z z-F z=
        (Fn n z-F z)-2*q n z*selectedTwist mixed Z z by ring]
      calc
        _≤|Fn n z-F z| + |2*q n z*selectedTwist mixed Z z|:=abs_sub _ _
        _=|Fn n z-F z|+2*|q n z| * |selectedTwist mixed Z z|:=by
          rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
        _≤e+2*M*Vn n z:=add_le_add HF.le
          (mul_le_mul (mul_le_mul_of_nonneg_left (hbn z hz) (by norm_num)) HZ (abs_nonneg _) (by positivity))
    have hIc:ContinuousOn (selectedSecond mixed (q n)) K:=fun z _=>
      (selectedSecond_contDiffAt mixed ((hq n).contDiffAt (x:=z))).continuousAt.continuousWithinAt
    have hI:IntegrableOn (fun z=>|selectedSecond mixed (q n) z-F z|) K volume:=
      ((hIc.sub (hFc.mono hKU)).abs).integrableOn_compact hK
    have hconst:IntegrableOn (fun _:E₂=>e) K volume:=
      continuous_const.continuousOn.integrableOn_compact hK
    have HI:=setIntegral_mono_on hI (hconst.add (hVK.const_mul (2*M))) hK.measurableSet hpoint
    change (∫z in K,|selectedSecond mixed (q n) z-F z|)≤∫z in K,e+2*M*Vn n z at HI
    rw [integral_add hconst (hVK.const_mul (2*M)),integral_const,smul_eq_mul,integral_const_mul,
      show (volume.restrict K).real univ=W by simp [W,measureReal_def]] at HI
    have Hbound:W*e+2*M*(∫z in K,Vn n z)<ε:=by
      have H:=mul_le_mul_of_nonneg_left hVN (by positivity:0≤2*M)
      linarith
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _=>abs_nonneg _)]
    exact HI.trans_lt Hbound
  have E:EqOn (selectedSecond mixed v) F U:=
    selectedSecond_eq_of_compact_uniform_L1_source mixed hU q v F
      (fun _ _ _=>Eventually.of_forall fun n z _=>(hq n).contDiffAt)
      hv hFc (fun K hK hKU=>(hlim K hK hKU).1) hsrc
  exact E

/-- Both actual static tracefree components, in polynomial first-jet form.
Only actual compact C1 convergence and the fixed late-time geometric
class are required; no premise that the density moment tends to zero. -/
theorem nativeCornerD0Normalized_static_both_components_limit {Λ r0 δ B d Mmax:ℝ}
    (hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)(left north:Bool)
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(t:ℕ→ℝ)(ht:Tendsto t atTop atTop)
    (hpar:∀ᶠ n in atTop,(S n).Λ=Λ∧r0≤(S n).μ*Real.pi/2∧
      (∀north p,p∈relativeAxisCollar north δ → |nativeAxisNormalizedTwist (S n) (T n) north p|≤B)∧
      nativePolarNormalization (S n) (T n) r0 δ B d≤Mmax)
    (v pInf sigmaInf:E₂→ℝ)
    (hv:ContDiffOn ℝ ∞ v (nativeCornerStrip 0 (Real.pi/2)))
    (hp:ContDiffOn ℝ 1 pInf (nativeCornerStrip 0 (Real.pi/2)))
    (hσ:ContDiffOn ℝ 1 sigmaInf (nativeCornerStrip 0 (Real.pi/2)))
    (hlim:∀K:Set E₂,IsCompact K → K⊆nativeCornerStrip 0 (Real.pi/2) →
      let q:=fun n=>nativeCornerD0NormalizedDensity (S n) (T n) left north r0 (t n)
      let p:=fun n=>nativeCornerD0NormalizedP (S n) (T n) left north r0 (t n)
      let σ:=fun n=>nativeCornerD0NormalizedSigma (S n) (T n) left north r0 (t n)
      TendstoUniformlyOn q v atTop K∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (q n)) (fderiv ℝ v) atTop K∧
      TendstoUniformlyOn p pInf atTop K∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (p n)) (fderiv ℝ pInf) atTop K∧
      TendstoUniformlyOn σ sigmaInf atTop K∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (σ n)) (fderiv ℝ sigmaInf) atTop K):
    ∀z∈nativeCornerStrip 0 (Real.pi/2),
      tracelessSecond v z=cornerStaticTracelessSource v pInf sigmaInf z ∧
      mixedSecond v z=cornerStaticMixedSource v pInf sigmaInf z:=by
  have H0:=nativeCornerD0Normalized_static_selected_limit false
    hΛ hr hry hrδ hδ hδπ hB hd hMmax left north S T t ht hpar v pInf sigmaInf hv hp hσ hlim
  have H1:=nativeCornerD0Normalized_static_selected_limit true
    hΛ hr hry hrδ hδ hδπ hB hd hMmax left north S T t ht hpar v pInf sigmaInf hv hp hσ hlim
  intro z hz
  exact ⟨H0 hz,H1 hz⟩

/-- The original diagonal statement, retaining its public hypotheses
and logarithmic form. The common passage no longer uses the density
moment convergence hypothesis. -/
theorem nativeCornerD0Normalized_static_traceless_limit {Λ r0 δ B d Mmax:ℝ}
    (hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)(left north:Bool)
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(t:ℕ→ℝ)(ht:Tendsto t atTop atTop)
    (hpar:∀ᶠ n in atTop,(S n).Λ=Λ∧r0≤(S n).μ*Real.pi/2∧
      (∀north p,p∈relativeAxisCollar north δ → |nativeAxisNormalizedTwist (S n) (T n) north p|≤B)∧
      nativePolarNormalization (S n) (T n) r0 δ B d≤Mmax)
    (_hD0:Tendsto (fun n=>nativeCornerDensityMoment (S n) (T n) left north r0 (t n)) atTop (𝓝 0))
    (v pInf sigmaInf:E₂→ℝ)
    (hv:ContDiffOn ℝ ∞ v (nativeCornerStrip 0 (Real.pi/2)))
    (hp:ContDiffOn ℝ 1 pInf (nativeCornerStrip 0 (Real.pi/2)))
    (hσ:ContDiffOn ℝ 1 sigmaInf (nativeCornerStrip 0 (Real.pi/2)))
    (hvpos:∀z∈nativeCornerStrip 0 (Real.pi/2),0<v z)
    (hlim:∀K:Set E₂,IsCompact K → K⊆nativeCornerStrip 0 (Real.pi/2) →
      let q:=fun n=>nativeCornerD0NormalizedDensity (S n) (T n) left north r0 (t n)
      let p:=fun n=>nativeCornerD0NormalizedP (S n) (T n) left north r0 (t n)
      let σ:=fun n=>nativeCornerD0NormalizedSigma (S n) (T n) left north r0 (t n)
      TendstoUniformlyOn q v atTop K∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (q n)) (fderiv ℝ v) atTop K∧
      TendstoUniformlyOn p pInf atTop K∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (p n)) (fderiv ℝ pInf) atTop K∧
      TendstoUniformlyOn σ sigmaInf atTop K∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (σ n)) (fderiv ℝ sigmaInf) atTop K):
    let aInf:=fun z=>Real.log (v z)-pInf z
    ∀z∈nativeCornerStrip 0 (Real.pi/2),
      tracelessSecond v z-2*cornerTracelessFirstPair sigmaInf v z-
        2*v z*cornerTracelessFirstPair aInf pInf z=0:=by
  let U:=nativeCornerStrip 0 (Real.pi/2)
  have hU:IsOpen U:=nativeCornerStrip_open _ _
  intro aInf z hz
  have hvz:0<v z:=hvpos z hz
  have HA(i:Fin 2):partialDeriv i aInf z=partialDeriv i v z/v z-partialDeriv i pInf z:=by
    change partialDeriv i (fun z=>Real.log (v z)-pInf z) z=_
    have hvs:DifferentiableAt ℝ v z:=(hv.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    rw [partialDeriv_sub (hvs.log hvz.ne')
      ((hp.contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num)),partial_log_at hvs hvz.ne']
  have Hpair:v z*cornerTracelessFirstPair aInf pInf z=
      cornerTracelessFirstPair v pInf z-v z*cornerTracelessFirstPair pInf pInf z:=by
    unfold cornerTracelessFirstPair
    rw [HA 0,HA 1]
    field_simp [hvz.ne']
    ring
  have E:=nativeCornerD0Normalized_static_both_components_limit
    hΛ hr hry hrδ hδ hδπ hB hd hMmax left north S T t ht hpar v pInf sigmaInf hv hp hσ hlim z hz
  have Ez:=E.1
  unfold cornerStaticTracelessSource at Ez
  linear_combination Ez-2*Hpair

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
