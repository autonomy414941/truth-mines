module

public import TruthMines.Core.Analysis.HyperbolicPDE.CauchyStrongDuality
import TruthMines.Core.Analysis.HyperbolicPDE.CauchyMomentum
public import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Strong time-averaging commutator for the mixed wave Cauchy problem

Time averaging does not commute with a varying coefficient in the top-order momentum.
For arbitrary Bochner L² states the derivative of the physical coefficient times the
actual Steklov average equals the translated material difference quotient plus an error
converging strongly to zero in L². Lipschitz coefficient paths with an a.e. derivative
include the constant endpoint extensions used for one-sided closed-slab estimates.
-/
set_option autoImplicit false
@[expose] public noncomputable section
open Set MeasureTheory Filter
open scoped Topology NNReal
open TruthMines.Core.Analysis.HyperbolicPDE.Variational
namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational.MaterialWave.Steklov
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
abbrev GlobalL2 (X : Type*) [NormedAddCommGroup X] := Lp X 2 (volume : Measure ℝ)


def integralPath (x : GlobalL2 X) (h r : ℝ) := ∫ z in r..r+h, x z

omit [CompleteSpace X] in
theorem integralPath_continuous (x : GlobalL2 X) (h : ℝ) : Continuous (integralPath x h) := by
  have loc := (Lp.memLp x).locallyIntegrable (by norm_num)
  have ic : ∀ a b, IntervalIntegrable (x : ℝ → X) volume a b := fun a b =>
    ⟨(loc.integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self,
      (loc.integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self⟩
  let F := fun r => ∫ z in (0:ℝ)..r, x z
  have cf : Continuous F := intervalIntegral.continuous_primitive ic 0
  have eq (r : ℝ) : integralPath x h r = F (r+h) - F r := by
    exact (intervalIntegral.integral_interval_sub_left (ic 0 (r+h)) (ic 0 r)).symm
  simp_rw [funext eq]
  exact (cf.comp (continuous_id.add continuous_const)).sub cf

/-- The L²-valued time integral of the translation orbit is represented by the
actual interval integral in time. No evaluation functional on L² is used. -/
theorem integral_orbit_ae (x : GlobalL2 X) (h : ℝ) :
    (⇑(∫ z in (0:ℝ)..h, timeTranslate z x)) =ᵐ[volume] integralPath x h := by
  let A := ∫ z in (0:ℝ)..h, timeTranslate z x
  let F := integralPath x h
  have cF : Continuous F := integralPath_continuous x h
  have ha := (Lp.memLp A).locallyIntegrable (by norm_num)
  have hf : LocallyIntegrable F volume := cF.locallyIntegrable
  have cf : Continuous (fun h => timeTranslate h x) := continuous_time_shift x
  apply ae_eq_of_integral_contDiff_smul_eq ha hf
  intro g cg kg
  apply ext_inner_left ℝ
  intro v
  let q := fun r => g r • v
  have cq : Continuous q := cg.continuous.smul continuous_const
  have kq : HasCompactSupport q := kg.smul_right (f' := fun _ => v)
  have mq : MemLp q 2 volume := cq.memLp_of_hasCompactSupport kq
  let q' := mq.toLp q
  have iqA := ha.integrable_smul_left_of_hasCompactSupport cg.continuous kg
  have iqF := hf.integrable_smul_left_of_hasCompactSupport cg.continuous kg
  let L := innerSL ℝ v
  change L (∫ r, g r • A r) = L (∫ r, g r • F r)
  rw [←L.integral_comp_comm iqA, ←L.integral_comp_comm iqF]
  calc
    _ = inner ℝ q' A := by
      rw [L2.inner_def]; apply integral_congr_ae
      filter_upwards [mq.coeFn_toLp] with r hr
      change L (g r • A r) = inner ℝ (q' r) (A r)
      rw [show q' r = g r • v from hr]
      simp [L,real_inner_smul_left]
    _ = ∫ z in (0:ℝ)..h, inner ℝ q' (timeTranslate z x) :=
      ((innerSL ℝ q').intervalIntegral_comp_comm (cf.intervalIntegrable 0 h)).symm
    _ = ∫ r, inner ℝ (q' r) (∫ z in (0:ℝ)..h, x (r+z)) :=
      (shift_inner_fubini_oriented q' x 0 h).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [mq.coeFn_toLp] with r hr
      rw [intervalIntegral.integral_comp_add_left, add_zero, show q' r = g r • v from hr]
      simp [F, integralPath,L,real_inner_smul_left]

def meanL2 (x : GlobalL2 X) (h : ℝ) := h⁻¹ • ∫ z in (0:ℝ)..h, timeTranslate z x

def meanField (x : GlobalL2 X) (h r : ℝ) := h⁻¹ • integralPath x h r

theorem meanL2_ae (x : GlobalL2 X) (h : ℝ) : ⇑(meanL2 x h) =ᵐ[volume] meanField x h := by
  filter_upwards [Lp.coeFn_smul h⁻¹ (∫ z in (0:ℝ)..h, timeTranslate z x), integral_orbit_ae x h] with r hr hu
  change meanL2 x h r = h⁻¹ • integralPath x h r
  exact hr.trans (congrArg (h⁻¹ • ·) hu)

theorem meanL2_tendsto (x : GlobalL2 X) : Tendsto (meanL2 x) (𝓝[≠] 0) (𝓝 x) :=
  average_translated_L2 x

end TruthMines.Core.Analysis.HyperbolicPDE.Variational.MaterialWave.Steklov

namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational.MaterialWave.Steklov
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
/-- Local notation for Mathlib's Hölder action after packaging a raw coefficient
as an essential-supremum class. All linearity and continuity are Mathlib's. -/
private abbrev mult (A : ℝ → X →L[ℝ] X) {K : ℝ} (mA : AEStronglyMeasurable A)
    (bA : ∀ᵐ r : ℝ, ‖A r‖ ≤ K) : GlobalL2 X →L[ℝ] GlobalL2 X :=
  (ContinuousLinearMap.id ℝ (X →L[ℝ] X)).holderL volume ⊤ 2 2 ((memLp_top_of_bound mA K bA).toLp A)

omit [CompleteSpace X] in
/-- Representative adapter for the standard Hölder map and an actual time field. -/
theorem holder_action_ae (A : ℝ → X →L[ℝ] X) {K : ℝ} (mA : AEStronglyMeasurable A)
    (bA : ∀ᵐ r : ℝ, ‖A r‖ ≤ K) (z : GlobalL2 X) :
    ⇑((ContinuousLinearMap.id ℝ (X→L[ℝ]X)).holderL volume ⊤ 2 2
      ((memLp_top_of_bound mA K bA).toLp A) z) =ᵐ[volume] (fun r => A r (z r)) := by
  let a := (memLp_top_of_bound mA K bA).toLp A
  filter_upwards [(ContinuousLinearMap.id ℝ (X→L[ℝ]X)).coeFn_holder (r:=2) a z,
    (memLp_top_of_bound mA K bA).coeFn_toLp] with r hz ha
  exact hz.trans (congrArg (fun L : X→L[ℝ]X => L (z r)) ha)

omit [CompleteSpace X] in
private theorem holder_action_norm (A : ℝ → X →L[ℝ] X) {K : ℝ} (hK : 0≤K)
    (mA : AEStronglyMeasurable A) (bA : ∀ᵐ r : ℝ, ‖A r‖ ≤ K) : ‖mult A mA bA‖≤K := by
  let a := (memLp_top_of_bound mA K bA).toLp A
  let B := ContinuousLinearMap.id ℝ (X→L[ℝ]X)
  have ha : ‖a‖≤K := by
    rw [Lp.norm_toLp,eLpNorm_exponent_top mA]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound bA)).trans_eq
      (ENNReal.toReal_ofReal hK)
  apply (mult A mA bA).opNorm_le_bound hK
  intro z
  have upper : ‖B‖*‖a‖≤K :=
    (mul_le_mul ContinuousLinearMap.norm_id_le ha (norm_nonneg _) zero_le_one).trans_eq (one_mul K)
  exact (B.norm_holder_apply_apply_le (r:=2) a z).trans (mul_le_mul_of_nonneg_right upper (norm_nonneg z))

omit [CompleteSpace X] in
private theorem mult_zero_limit {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (A : ι → ℝ → X →L[ℝ] X) {K : ℝ} (mA : ∀ i, AEStronglyMeasurable (A i))
    (bA : ∀ i, ∀ᵐ r : ℝ, ‖A i r‖ ≤ K) (lim : ∀ᵐ r : ℝ, Tendsto (fun i => A i r) l (𝓝 0))
    (z : GlobalL2 X) :
    Tendsto (fun i => mult (A i) (mA i) (bA i) z) l (𝓝 0) := by
  let Y := fun i => mult (A i) (mA i) (bA i) z
  let f (i : ι) (r : ℝ) := ‖A i r (z r)‖^2
  have integ : Integrable (fun r : ℝ => K^2 * ‖z r‖^2) := (Lp.memLp z).norm.integrable_sq.const_mul _
  have ev : ∀ i, AEStronglyMeasurable (f i) := by
    intro i
    exact ((ContinuousLinearMap.id ℝ (X→L[ℝ]X)).memLp_of_bilin 2
      (memLp_top_of_bound (mA i) K (bA i)) (Lp.memLp z)).aestronglyMeasurable.norm.pow 2
  have dt : Tendsto (fun i => ∫ r : ℝ, f i r) l (𝓝 (∫ _ : ℝ, (0:ℝ))) := by
    apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun r : ℝ => K^2 * ‖z r‖^2)
    · exact .of_forall ev
    · apply Filter.Eventually.of_forall
      intro i
      filter_upwards [bA i] with r hr
      have h := ((A i r).le_opNorm (z r)).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _))
      change ‖‖A i r (z r)‖^2‖ ≤ _
      rw [Real.norm_of_nonneg (sq_nonneg _),←mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) h 2
    · exact integ
    · filter_upwards [lim] with r hr
      have h := ((continuous_id.clm_apply (continuous_const (y := z r))).tendsto
        (0 : X →L[ℝ] X)).comp hr
      simpa [f] using h.norm.pow 2
  have sq (i : ι) : ‖Y i‖^2 = ∫ r : ℝ, f i r := by
    rw [←real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [holder_action_ae (A i) (mA i) (bA i) z] with r hr
    change inner ℝ (mult (A i) (mA i) (bA i) z r) (mult (A i) (mA i) (bA i) z r) = _
    rw [hr,real_inner_self_eq_norm_sq]
  have sq0 : Tendsto (fun i => ‖Y i‖^2) l (𝓝 0) := by simpa only [sq,integral_zero] using dt
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto (0:ℝ)).comp sq0

/-- The actual L² commutator in a Steklov derivative tends strongly to zero. Lipschitz
operator paths with an a.e. norm derivative include coefficient paths frozen across an endpoint. -/
theorem material_steklov_commutator (B D : ℝ → X →L[ℝ] X) (K : ℝ≥0) (lip : LipschitzWith K B)
    (mD : AEStronglyMeasurable D) (hd : ∀ᵐ r : ℝ, HasDerivAt B (D r) r)
    (z : GlobalL2 X) :
    ∃ e : ℝ → GlobalL2 X, (∀ h : ℝ, ⇑(e h) =ᵐ[volume] (fun r =>
      D r (meanField z h r) - (h⁻¹ • (B (r+h) - B r)) (z (r+h)))) ∧
      Tendsto e (𝓝[≠] 0) (𝓝 0) := by
  let Q (h r : ℝ) := h⁻¹ • (B (r+h)-B r)
  have mq (h : ℝ) : Continuous (Q h) := by
    have shift : Continuous (fun t : ℝ => B (t+h)) := lip.continuous.comp (continuous_id.add (continuous_const (y:=h)))
    change Continuous (fun t : ℝ => h⁻¹ • (B (t+h)-B t))
    exact (continuous_const (y:=h⁻¹)).smul (shift.sub lip.continuous)
  have qbd (h r : ℝ) : ‖Q h r‖ ≤ (K:ℝ) := by
    by_cases hz : h = 0
    · simp [Q,hz]
    have qq := lip.dist_le_mul (r+h) r
    rw [dist_eq_norm,Real.dist_eq,add_sub_cancel_left] at qq
    rw [show Q h r = h⁻¹ • (B (r+h)-B r) from rfl,norm_smul,Real.norm_eq_abs,abs_inv]
    calc
      _ ≤ |h|⁻¹*((K:ℝ)*|h|) := mul_le_mul_of_nonneg_left qq (inv_nonneg.mpr (abs_nonneg h))
      _ = _ := by field_simp [abs_ne_zero.mpr hz]
  have qlim : ∀ᵐ r : ℝ, Tendsto (fun h => Q h r) (𝓝[≠] 0) (𝓝 (D r)) :=
    hd.mono fun _ hr => hr.tendsto_slope_zero
  have bD : ∀ᵐ r : ℝ, ‖D r‖ ≤ (K:ℝ) := qlim.mono fun r hr =>
    le_of_tendsto_of_tendsto' hr.norm tendsto_const_nhds (fun h => qbd h r)
  let A (h : ℝ) := D - Q h
  have mA (h : ℝ) : AEStronglyMeasurable (A h) := mD.sub (mq h).aestronglyMeasurable
  have bA (h : ℝ) : ∀ᵐ r : ℝ, ‖A h r‖ ≤ (K:ℝ)+(K:ℝ) := bD.mono fun r hr =>
    (norm_sub_le _ _).trans (add_le_add hr (qbd h r))
  have limA : ∀ᵐ r : ℝ, Tendsto (fun h => A h r) (𝓝[≠] 0) (𝓝 0) := by
    filter_upwards [qlim] with r hr
    change Tendsto (fun h => D r - Q h r) (𝓝[≠] 0) (𝓝 0)
    simpa only [sub_self] using (tendsto_const_nhds (x := D r)).sub hr
  let zT (h : ℝ) := timeTranslate h z
  have t0 : zT 0 = z := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving z (measurePreserving_add_right volume (0:ℝ))] with r hr
    simpa [zT,timeTranslate,Function.comp_def] using hr
  have hT : Tendsto zT (𝓝[≠] 0) (𝓝 z) := t0 ▸
    (continuous_time_shift z).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  let M := mult D mD bD
  let P (h : ℝ) := mult (Q h) (mq h).aestronglyMeasurable (.of_forall (qbd h))
  have dm : Tendsto (fun h => M (meanL2 z h)-M z) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [Function.comp_def,sub_self] using ((M.continuous.tendsto z).comp (meanL2_tendsto z)).sub (tendsto_const_nhds (x:=M z))
  have dq : Tendsto (fun h => P h (zT h)-P h z) (𝓝[≠] 0) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have est (h : ℝ) : ‖P h (zT h)-P h z‖ ≤ (K:ℝ)*‖zT h-z‖ := by
      rw [←map_sub]
      exact ((P h).le_opNorm _).trans (mul_le_mul_of_nonneg_right
        (holder_action_norm (Q h) K.2 (mq h).aestronglyMeasurable (.of_forall (qbd h))) (norm_nonneg _))
    refine squeeze_zero (fun h => norm_nonneg _) est ?_
    simpa only [sub_self,norm_zero,mul_zero] using (tendsto_const_nhds (x:=(K:ℝ))).mul
      ((hT.sub (tendsto_const_nhds (x:=z))).norm)
  let E (h : ℝ) := M (meanL2 z h)-P h (zT h)
  refine ⟨E,?_,?_⟩
  · intro h
    filter_upwards [Lp.coeFn_sub (M (meanL2 z h)) (P h (zT h)),holder_action_ae D mD bD (meanL2 z h),
      holder_action_ae (Q h) (mq h).aestronglyMeasurable (.of_forall (qbd h)) (zT h),
      meanL2_ae z h,Lp.coeFn_compMeasurePreserving z (measurePreserving_add_right volume h)] with r h0 h1 h2 h3 h4
    change E h r = M (meanL2 z h) r - P h (zT h) r at h0
    change zT h r = z (r+h) at h4
    rw [h0,h1,h2,h3,h4]
  · have eq (h : ℝ) : M z - P h z = mult (A h) (mA h) (bA h) z := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub (M z) (P h z),holder_action_ae D mD bD z,
        holder_action_ae (Q h) (mq h).aestronglyMeasurable (.of_forall (qbd h)) z,
        holder_action_ae (A h) (mA h) (bA h) z] with r h0 h1 h2 h3
      change (M z-P h z) r = M z r-P h z r at h0
      rw [h0,h1,h2,h3]; rfl
    have limM := mult_zero_limit A mA bA limA z
    have total := (dm.add limM).sub dq
    simp only [zero_add,sub_zero] at total
    apply total.congr'
    apply Filter.Eventually.of_forall
    intro h
    change M (meanL2 z h)-M z + mult (A h) (mA h) (bA h) z - (P h (zT h)-P h z) = E h
    rw [←eq h]
    dsimp only [E]; abel

theorem meanField_hasDerivAt_ae (z : GlobalL2 X) (h : ℝ) :
    ∀ᵐ r : ℝ, HasDerivAt (meanField z h) (h⁻¹ • (z (r+h)-z r)) r := by
  have loc := (Lp.memLp z).locallyIntegrable (by norm_num)
  have ic (a b : ℝ) : IntervalIntegrable (z : ℝ → X) volume a b :=
    intervalIntegrable_iff.mpr ((loc.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
  let F (r : ℝ) := ∫ t in (0:ℝ)..r, z t
  have q : integralPath z h = fun r => F (r+h) - F r := by
    funext r; exact (intervalIntegral.integral_interval_sub_left (ic 0 (r+h)) (ic 0 r)).symm
  have ld : ∀ᵐ r : ℝ, HasDerivAt F (z r) r :=
    (LocallyIntegrable.ae_hasDerivAt_integral (f := (z : ℝ → X)) loc).mono fun r hr => hr 0
  have sld : ∀ᵐ r : ℝ, HasDerivAt F (z (r+h)) (r+h) :=
    (measurePreserving_add_right volume h).quasiMeasurePreserving.ae ld
  filter_upwards [ld,sld] with r hr hs
  have sh : HasDerivAt (fun t => F (t+h)) (z (r+h)) r := by
    simpa only [Function.comp_def,id_eq,one_smul] using hs.scomp r ((hasDerivAt_id r).add_const h)
  change HasDerivAt (fun t => h⁻¹ • integralPath z h t) _ r
  rw [q]
  exact (sh.sub hr).const_smul h⁻¹

/-- The primitive approximation is differentiable a.e. with precisely the translated
material derivative plus a genuine strongly vanishing L² error. -/
theorem material_steklov_derivative (B D : ℝ → X →L[ℝ] X) (K : ℝ≥0) (lip : LipschitzWith K B)
    (mD : AEStronglyMeasurable D) (hd : ∀ᵐ r : ℝ, HasDerivAt B (D r) r)
    (z : GlobalL2 X) :
    ∃ e : ℝ → GlobalL2 X, Tendsto e (𝓝[≠] 0) (𝓝 0) ∧ ∀ h : ℝ, ∀ᵐ r : ℝ,
      HasDerivAt (fun t => B t (meanField z h t))
        (h⁻¹ • (B (r+h) (z (r+h)) - B r (z r)) + e h r) r := by
  obtain ⟨e,ev,lim⟩ := material_steklov_commutator B D K lip mD hd z
  refine ⟨e,lim,?_⟩
  intro h
  filter_upwards [ev h,hd,meanField_hasDerivAt_ae z h] with r he hb hz
  convert hb.clm_apply hz using 1
  rw [he]
  simp only [smul_apply,sub_apply,map_smul,map_sub,smul_sub]
  abel

omit [CompleteSpace X] in
/-- Pairing two strongly convergent Bochner L² fields against an essentially bounded
operator on a fixed physical interval is continuous, without pointwise convergence. -/
theorem interval_inner_tendsto {ι : Type*} {l : Filter ι} (A : ℝ → X →L[ℝ] X)
    (K : ℝ≥0) (ma : AEStronglyMeasurable A) (ba : ∀ᵐ r : ℝ, ‖A r‖ ≤ (K:ℝ))
    {a b : ℝ} (ab : a ≤ b) {u v : GlobalL2 X} {U V : ι → GlobalL2 X}
    (hu : Tendsto U l (𝓝 u)) (hv : Tendsto V l (𝓝 v)) :
    Tendsto (fun i => ∫ r in a..b, inner ℝ (A r (U i r)) (V i r)) l
      (𝓝 (∫ r in a..b, inner ℝ (A r (u r)) (v r))) := by
  let P := (Ioc a b).indicator A
  have pm : AEStronglyMeasurable P := ma.indicator measurableSet_Ioc
  have pb : ∀ᵐ r : ℝ, ‖P r‖ ≤ (K:ℝ) := ba.mono fun r hr => by
    by_cases mem : r∈Ioc a b <;> simp [P,mem,hr]
  let L := mult P pm pb
  have idn (x y : GlobalL2 X) : inner ℝ (L x) y = ∫ r in a..b, inner ℝ (A r (x r)) (y r) := by
    rw [L2.inner_def,intervalIntegral.integral_of_le ab,←integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards [holder_action_ae P pm pb x] with r hr
    change inner ℝ (L x r) (y r) = _
    rw [show L x r = P r (x r) from hr]
    by_cases mem : r∈Ioc a b <;> simp [P,mem]
  simpa only [←idn,Function.comp_def] using ((L.continuous.continuousAt.tendsto.comp hu).inner hv)

end TruthMines.Core.Analysis.HyperbolicPDE.Variational.MaterialWave.Steklov
