/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeAxisSuperharmonic
public import TruthMines.Results.KerrDeSitterUniqueness.NativeRelativeTwistCollar
public import TruthMines.Results.KerrDeSitterUniqueness.NativeBlowupPhysicalVolume
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskGradientMoments
import Mathlib.Tactic

/-! # Individual open-axis window finiteness

For each fixed smooth solution, the nonnegative axis-square measure and
the actual conformal gradient have finite mass in every unit physical
window separated from the two horizons. This is the fixed-chart part
of the finiteness assertion before the normalization in §3.2. The
constant is solution-dependent; no uniform estimate for a family or
choice of blow-up charts is asserted.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology ContDiff BigOperators ENNReal
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- Actual normalized strip corresponding to a physical interval [a,b].
The angular collar includes its regular rotation axis. -/
def nativeOpenAxisWindow (S : Space) (north : Bool) (δ a b : ℝ) : Set OrbitPlane :=
  Icc (a/S.μ) (b/S.μ) ×ˢ Icc (relativeAxisCollarLower north δ) (relativeAxisCollarUpper north δ)

/-- The actual flat physical norm of the conformal-factor gradient. -/
def nativeOpenAxisGradient (S : Space) (z : OrbitPlane) : ℝ :=
  Real.sqrt (conformalDot S.μ S.a S.a z)

/-- Actual negative Laplacian of the square-completed axis potential. -/
def nativeOpenAxisSquareDensity (S : Space) (T : GlobalTwist S) (north : Bool) (B : ℝ)
    (z : OrbitPlane) : ℝ :=
  -conformalLaplacian S.μ (nativeAxisSquarePotential S T north (axisSquareEta B)) z

private theorem collar_y_bounds (north : Bool) {δ : ℝ} (_hδ : 0<δ) (hδπ : δ<Real.pi) :
    0≤relativeAxisCollarLower north δ ∧
      relativeAxisCollarUpper north δ≤Real.pi ∧
      relativeAxisCollarUpper north δ-relativeAxisCollarLower north δ=δ := by
  cases north <;> simp [relativeAxisCollarLower,relativeAxisCollarUpper] <;> linarith

private theorem openAxisWindow_x_interior (S : Space) {a b δ : ℝ} (north : Bool)
    (ha : 0<a) (hb : b<S.μ*Real.pi)
    {z : OrbitPlane} (hz : z∈nativeOpenAxisWindow S north δ a b) :
    z.1∈Ioo (0:ℝ) Real.pi :=
  ⟨(div_pos ha S.μ_pos).trans_le hz.1.1,
    hz.1.2.trans_lt ((div_lt_iff₀ S.μ_pos).mpr (by linarith))⟩

private theorem openAxisWindow_mem_collar (S : Space) {a b δ : ℝ} (north : Bool)
    (ha : 0<a) (hb : b<S.μ*Real.pi) {z : OrbitPlane}
    (hz : z∈nativeOpenAxisWindow S north δ a b) :
    z∈relativeAxisCollar north δ := by
  have hx := openAxisWindow_x_interior S north ha hb hz
  exact ⟨Ioo_subset_Icc_self hx,hz.2⟩

private theorem axis_denom_nonzero (north : Bool) {δ y : ℝ} (hδπ : δ<Real.pi)
    (hy : y∈Icc (relativeAxisCollarLower north δ) (relativeAxisCollarUpper north δ)) :
    1+relativeAxisSign north*Real.cos y≠0 := by
  cases north
  · have hy' : y∈Icc (Real.pi-δ) Real.pi := hy
    have H := Real.cos_lt_cos_of_nonneg_of_le_pi (show (0:ℝ)≤0 by norm_num) hy'.2
      (show 0<y by linarith [hy'.1])
    rw [Real.cos_zero] at H
    simp [relativeAxisSign]
    linarith
  · have hy' : y∈Icc 0 δ := hy
    have H := Real.cos_lt_cos_of_nonneg_of_le_pi hy'.1 (le_refl Real.pi) (hy'.2.trans_lt hδπ)
    rw [Real.cos_pi] at H
    simp [relativeAxisSign]
    linarith

/-- The chosen-axis square potential is smooth even on the axis itself,
provided the physical window stays strictly between the two horizons. -/
theorem nativeOpenAxisSquarePotential_smoothAt (S : Space) (T : GlobalTwist S)
    (north : Bool) {a b δ η : ℝ} (ha : 0<a) (hb : b<S.μ*Real.pi)
    (hδ : 0<δ) (hδπ : δ<Real.pi)
    {z : OrbitPlane} (hz : z∈nativeOpenAxisWindow S north δ a b) :
    ContDiffAt ℝ ∞ (nativeAxisSquarePotential S T north η) z := by
  have hx := openAxisWindow_x_interior S north ha hb hz
  obtain ⟨hlo,hhi,_⟩ := collar_y_bounds north hδ hδπ
  have hc : z∈closedOrbitRect2 := ⟨Ioo_subset_Icc_self hx,hlo.trans hz.2.1,hz.2.2.trans hhi⟩
  have hup : 0<S.U z := mul_pos (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2) (S.quotient_pos z hc).1
  have hbreg := nativeAxisNormalizedTwist_smoothAt S T north (S.quotient_pos z hc).2.ne'
    (axis_denom_nonzero north hδπ hz.2)
  have hs : ContDiffAt ℝ ∞ (nativeAxisBasePotential S) z :=
    S.a_smooth.contDiffAt.add ((U_smooth S).contDiffAt.log hup.ne')
  have hl : ContDiffAt ℝ ∞ (fun w=>Real.log (1+(nativeAxisNormalizedTwist S T north w)^2)) z :=
    (contDiffAt_const.add (hbreg.pow 2)).log (by positivity)
  exact (hs.sub hl).sub (contDiffAt_const.mul (hbreg.pow 2))

private theorem directional_smoothAt' (v : OrbitPlane) {f : OrbitPlane→ℝ} {z : OrbitPlane}
    (hf : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (directional v f) z :=
  (hf.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const

theorem nativeOpenAxisGradient_continuous (S : Space) :
    Continuous (nativeOpenAxisGradient S) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have hx := (directional_smoothAt' (directions 0) (S.a_smooth.contDiffAt : ContDiffAt ℝ ∞ S.a z)).continuousAt
  have hy := (directional_smoothAt' (directions 1) (S.a_smooth.contDiffAt : ContDiffAt ℝ ∞ S.a z)).continuousAt
  unfold nativeOpenAxisGradient conformalDot
  exact (continuousAt_const.mul (hx.mul hx) |>.add (hy.mul hy)).sqrt

/-- The conformal norm on the normalized rectangle is the actual
Fréchet-derivative norm in Euclidean physical coordinates. This holds
also on the chosen regular axis. -/
theorem nativeOpenAxisGradient_eq_physical_fderiv (S : Space) (z : LocalDisk.Plane) :
    nativeOpenAxisGradient S (physicalTargetPoint S z)=
      ‖fderiv ℝ (physicalTargetScalar S S.a) z‖ := by
  have hf : DifferentiableAt ℝ S.a (physicalTargetPoint S z) :=
    (S.a_smooth.contDiffAt : ContDiffAt ℝ ∞ S.a (physicalTargetPoint S z)).differentiableAt (by simp)
  have h := LocalDisk.gradientMagnitude_sq_eq_gradSq (physicalTargetScalar S S.a) z
  change ‖fderiv ℝ (physicalTargetScalar S S.a) z‖^2 =
    TruthMines.Core.Analysis.EllipticRegularity.Frequency.gradSq (physicalTargetScalar S S.a) z at h
  unfold TruthMines.Core.Analysis.EllipticRegularity.Frequency.gradSq at h
  simp_rw [physicalTargetScalar_partial S hf] at h
  rw [nativeOpenAxisGradient,dot_eq_dsum]
  simp_rw [← pow_two]
  rw [← h,Real.sqrt_sq (norm_nonneg _)]

theorem nativeOpenAxisSquareDensity_continuousOn (S : Space) (T : GlobalTwist S)
    (north : Bool) {a b δ B : ℝ} (ha : 0<a) (hb : b<S.μ*Real.pi)
    (hδ : 0<δ) (hδπ : δ<Real.pi) :
    ContinuousOn (nativeOpenAxisSquareDensity S T north B) (nativeOpenAxisWindow S north δ a b) := by
  intro z hz
  have hs := nativeOpenAxisSquarePotential_smoothAt S T north (η:=axisSquareEta B) ha hb hδ hδπ hz
  have hx := (directional_smoothAt' (directions 0) (directional_smoothAt' (directions 0) hs)).continuousAt
  have hy := (directional_smoothAt' (directions 1) (directional_smoothAt' (directions 1) hs)).continuousAt
  unfold nativeOpenAxisSquareDensity conformalLaplacian
  exact ((continuousAt_const.mul hx).add hy).neg.continuousWithinAt

/-- The coercive density is nonnegative almost everywhere on such a strip.
Only the genuine exterior equations are needed; the angular boundary
has zero planar volume. -/
theorem nativeOpenAxisSquareDensity_ae_nonneg (S : Space) (T : GlobalTwist S)
    (north : Bool) {a b δ B : ℝ} (ha : 0<a) (hb : b<S.μ*Real.pi)
    (hδ : 0<δ) (hδπ : δ<Real.pi) (hB : 0≤B)
    (htwist : ∀ z∈relativeAxisCollar north δ,|nativeAxisNormalizedTwist S T north z|≤B) :
    ∀ᵐ z ∂(volume.restrict (nativeOpenAxisWindow S north δ a b)),
      0≤nativeOpenAxisSquareDensity S T north B z := by
  let K := nativeOpenAxisWindow S north δ a b
  let O := Icc (a/S.μ) (b/S.μ) ×ˢ Ioo (relativeAxisCollarLower north δ) (relativeAxisCollarUpper north δ)
  have hO : O =ᵐ[(volume : Measure OrbitPlane)] K := by
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq EventuallyEq.rfl Ioo_ae_eq_Icc
  change ∀ᵐ z ∂(volume.restrict K), _
  rw [← Measure.restrict_congr_set hO]
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Ioo : MeasurableSet O)] with z hz
  have hzK : z∈K := ⟨hz.1,Ioo_subset_Icc_self hz.2⟩
  have hx := openAxisWindow_x_interior S north ha hb hzK
  obtain ⟨hlo,hhi,_⟩ := collar_y_bounds north hδ hδπ
  have he : z∈Exterior := ⟨hx,hlo.trans_lt hz.2.1,hz.2.2.trans_le hhi⟩
  have H := nativeAxisSquare_coercive S T north hB he
    (htwist z (openAxisWindow_mem_collar S north ha hb hzK))
  have hq : 0≤2*targetPotential (actualTargetBackground S T) z := by
    unfold targetPotential
    exact mul_nonneg (by norm_num) (mul_nonneg S.Λ_pos.le (Real.exp_pos _).le)
  have hE : 0≤2*targetPotential (actualTargetBackground S T) z+
      (∑ i : Fin 2,(d S.μ i (nativeAxisLogLapse S) z)^2)+
      (∑ i : Fin 2,(targetB S.μ (actualTargetBackground S T) i z)^2)+
      (∑ i : Fin 2,(d S.μ i (nativeAxisNormalizedTwist S T north) z)^2) := by positivity
  exact (mul_nonneg (div_nonneg (axisSquareEta_pos B).le (by norm_num)) hE).trans H.1

/-- Each *fixed* solution has a finite bound for the true unweighted
axis-chart energy in every unit physical window with a prescribed
positive horizon margin. The integrals are taken in physical Euclidean
coordinates, using the actual modulus-dependent volume map. -/
theorem native_openAxis_unitWindow_individual_bound (S : Space) (T : GlobalTwist S)
    (north : Bool) {d₀ δ B : ℝ} (hd : 0<d₀) (hδ : 0<δ) (hδπ : δ<Real.pi) (hB : 0≤B)
    (htwist : ∀ z∈relativeAxisCollar north δ,|nativeAxisNormalizedTwist S T north z|≤B) :
    ∃ C≥0,∀ a b : ℝ,d₀≤a→a≤b→b≤S.μ*Real.pi-d₀→b-a≤1→
      let K := nativeOpenAxisWindow S north δ a b
      let P := physicalTargetPoint S ⁻¹' K
      let G := nativeOpenAxisGradient S
      let H := nativeOpenAxisSquareDensity S T north B
      IntegrableOn (fun z=>G (physicalTargetPoint S z)) P volume ∧
      IntegrableOn (fun z=>H (physicalTargetPoint S z)) P volume ∧
      0≤(∫ z in P,H (physicalTargetPoint S z)) ∧
      (∫ z in P,G (physicalTargetPoint S z))+(∫ z in P,H (physicalTargetPoint S z))≤C := by
  let K₀ := nativeOpenAxisWindow S north δ d₀ (S.μ*Real.pi-d₀)
  let G := nativeOpenAxisGradient S
  let H := nativeOpenAxisSquareDensity S T north B
  have hK₀ : IsCompact K₀ := isCompact_Icc.prod isCompact_Icc
  have hH : ContinuousOn H K₀ := nativeOpenAxisSquareDensity_continuousOn S T north hd
    (sub_lt_self _ hd) hδ hδπ
  have hG : Continuous G := nativeOpenAxisGradient_continuous S
  obtain ⟨M,hM⟩ := hK₀.bddAbove_image (hG.continuousOn.add hH)
  let M' := max M 0
  have hM' : 0≤M' := le_max_right _ _
  refine ⟨M'*δ,by positivity,?_⟩
  intro a b ha hab hb hw
  let K := nativeOpenAxisWindow S north δ a b
  have hsubset : K⊆K₀ := by
    intro z hz
    exact ⟨⟨(div_le_div_of_nonneg_right ha S.μ_pos.le).trans hz.1.1,
      hz.1.2.trans (div_le_div_of_nonneg_right hb S.μ_pos.le)⟩,hz.2⟩
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hIG : IntegrableOn G K volume := hG.continuousOn.integrableOn_compact hK
  have hIH : IntegrableOn H K volume := (hH.mono hsubset).integrableOn_compact hK
  have hN := nativeOpenAxisSquareDensity_ae_nonneg S T north (hd.trans_le ha)
    (hb.trans_lt (sub_lt_self _ hd)) hδ hδπ hB htwist
  have hI : IntegrableOn (fun z=>G z+H z) K volume := hIG.add hIH
  have hIf : IntegrableOn (fun _ : OrbitPlane=>M') K volume :=
    continuous_const.continuousOn.integrableOn_compact hK
  have hpt (z : OrbitPlane) (hz : z∈K) : G z+H z≤M' :=
    (hM (mem_image_of_mem (fun w=>G w+H w) (hsubset hz))).trans (le_max_left _ _)
  have hi := setIntegral_mono_on hI hIf hK.measurableSet hpt
  have hvol : volume.real K=((b-a)/S.μ)*δ := by
    unfold K nativeOpenAxisWindow
    rw [measureReal_def,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,Real.volume_Icc,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (sub_nonneg.mpr (div_le_div_of_nonneg_right hab S.μ_pos.le)),
      (collar_y_bounds north hδ hδπ).2.2,ENNReal.toReal_ofReal hδ.le]
    rw [sub_div]
  rw [integral_add hIG hIH,integral_const,smul_eq_mul,
    show (volume.restrict K).real univ=volume.real K by simp [measureReal_def],hvol] at hi
  refine ⟨physicalTargetPoint_integrableOn S hIG,physicalTargetPoint_integrableOn S hIH,?_,?_⟩
  · rw [physicalTargetPoint_integral]
    exact mul_nonneg S.μ_pos.le (integral_nonneg_of_ae hN)
  · rw [physicalTargetPoint_integral,physicalTargetPoint_integral,← mul_add]
    have hp := mul_le_mul_of_nonneg_left hi S.μ_pos.le
    have he : S.μ*(((b-a)/S.μ)*δ*M')=(b-a)*δ*M' := by field_simp [S.μ_pos.ne']
    rw [he] at hp
    calc
      _ ≤ (b-a)*δ*M' := hp
      _ ≤ 1*δ*M' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw hδ.le) hM'
      _ = M'*δ := by ring

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
