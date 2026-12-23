import TruthMines.BoussinesqPlaneBlowup.LabelSpace
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Averages of translates

An average of the translates of a square integrable function, with an integrable and square
integrable weight, is bounded and continuous.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal NNReal BoundedContinuousFunction

namespace TruthMines.BoussinesqPlaneBlowup

/-- Translation of a square integrable function by a point of the label space. -/
noncomputable def trL (y : Lab) : L2Lab →ₗᵢ[ℝ] L2Lab :=
  Lp.compMeasurePreservingₗᵢ ℝ (fun x : Lab => x + y) (measurePreserving_add_right volume y)

theorem shift_eq_trL (v : Shifts) (h : L2Lab) : shift v h = trL (toLab v) h := rfl

theorem coeFn_trL (y : Lab) (h : L2Lab) : (trL y h : Lab → ℝ) =ᵐ[volume] fun x => h (x + y) :=
  Lp.coeFn_compMeasurePreserving h (measurePreserving_add_right volume y)

theorem continuous_trL (h : L2Lab) : Continuous fun y => trL y h := by
  let f : Lab → C(Lab, Lab) := fun y => ⟨fun x => x + y, continuous_add_const y⟩
  have hf : Continuous f :=
    ContinuousMap.continuous_of_continuous_uncurry _ (by
      change Continuous fun p : Lab × Lab => p.2 + p.1
      fun_prop)
  have hm : ∀ y, MeasurePreserving (f y) (volume : Measure Lab) volume :=
    fun y => measurePreserving_add_right volume y
  exact Continuous.compMeasurePreservingLp (continuous_const (y := h)) hf hm (by norm_num)

theorem trL_add (y z : Lab) (h : L2Lab) : trL (y + z) h = trL y (trL z h) := by
  refine Lp.ext ?_
  have h1 := (measurePreserving_add_right (volume : Measure Lab) y).quasiMeasurePreserving.ae_eq_comp
    (coeFn_trL z h)
  filter_upwards [coeFn_trL (y + z) h, coeFn_trL y (trL z h), h1] with x h2 h3 h4
  rw [h2, h3]
  refine Eq.trans ?_ h4.symm
  simp only [Function.comp_apply, add_assoc]

/-- The inner product of a weight and the translates of a function. -/
noncomputable def avgBC (k h : L2Lab) : BCLab :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => inner ℝ k (trL x h))
    (continuous_const.inner (continuous_trL h)) (‖k‖ * ‖h‖) fun x =>
      (norm_inner_le_norm _ _).trans (by rw [LinearIsometry.norm_map])

theorem avgBC_apply (k h : L2Lab) (x : Lab) : avgBC k h x = inner ℝ k (trL x h) := rfl

theorem norm_avgBC_le (k h : L2Lab) : ‖avgBC k h‖ ≤ ‖k‖ * ‖h‖ :=
  BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) _

theorem avgBC_eq_integral (k h : L2Lab) (x : Lab) :
    avgBC k h x = ∫ y, k y * h (x + y) := by
  rw [avgBC_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_trL x h] with y hy
  rw [hy, add_comm y x]
  exact mul_comm _ _

theorem integrable_smul_trL {k : L2Lab} (hk : Integrable k) (h : L2Lab) :
    Integrable fun y => (k y) • trL y h :=
  hk.smul_bdd ‖h‖ (continuous_trL h).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => by rw [LinearIsometry.norm_map])

/-- The weighted average of the translates of a function. -/
noncomputable def avgL2 (k h : L2Lab) : L2Lab := ∫ y, (k y) • trL y h

theorem norm_avgL2_le (k h : L2Lab) : ‖avgL2 k h‖ ≤ (∫ y, ‖k y‖) * ‖h‖ := by
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_mul_const]
  refine le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun y => ?_))
  change ‖(k y) • trL y h‖ = _
  rw [norm_smul, LinearIsometry.norm_map]

theorem integrable_weight_mul (k h : L2Lab) {s : Set Lab} (hμ : volume s < ∞) :
    Integrable (Function.uncurry fun x y : Lab => k y * h (x + y))
      ((volume.restrict s).prod volume) := by
  have hm : StronglyMeasurable (Function.uncurry fun x y : Lab => k y * h (x + y)) :=
    ((Lp.stronglyMeasurable k).comp_measurable measurable_snd).mul
      ((Lp.stronglyMeasurable h).comp_measurable (measurable_fst.add measurable_snd))
  have hi : ∀ x : Lab, Integrable fun y => k y * h (x + y) := fun x => by
    refine ((Lp.memLp k).integrable_mul (Lp.memLp (trL x h))).congr ?_
    filter_upwards [coeFn_trL x h] with y hy
    rw [Pi.mul_apply, hy, add_comm y x]
  have : IsFiniteMeasure ((volume : Measure Lab).restrict s) := ⟨by simpa using hμ⟩
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
    ⟨Filter.Eventually.of_forall hi, ?_⟩
  refine Integrable.of_bound hm.aestronglyMeasurable.norm.integral_prod_right' (‖k‖ * ‖h‖)
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun y => norm_nonneg _)]
  have h1 := (Lp.memLp k).norm
  have h2 := (Lp.memLp (trL x h)).norm
  calc ∫ y, ‖k y * h (x + y)‖ = ∫ y, ‖k y‖ * ‖trL x h y‖ := by
        refine integral_congr_ae ?_
        filter_upwards [coeFn_trL x h] with y hy
        rw [hy, add_comm y x, norm_mul]
    _ ≤ ‖k‖ * ‖trL x h‖ := by
        have h3 := norm_inner_le_norm (𝕜 := ℝ) (h1.toLp _) (h2.toLp _)
        rw [Lp.norm_toLp, Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable _),
          eLpNorm_norm _ (Lp.aestronglyMeasurable _), ← Lp.norm_def, ← Lp.norm_def] at h3
        refine le_trans (le_of_eq ?_) ((le_abs_self _).trans h3)
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [h1.coeFn_toLp, h2.coeFn_toLp] with y h4 h5
        rw [h4, h5]
        exact mul_comm _ _
    _ = ‖k‖ * ‖h‖ := by rw [LinearIsometry.norm_map]

theorem avgL2_ae {k : L2Lab} (hk : Integrable k) (h : L2Lab) :
    (avgL2 k h : Lab → ℝ) =ᵐ[volume] avgBC k h := by
  have hfin : ∀ s : Set Lab, volume s < ∞ → IsFiniteMeasure ((volume : Measure Lab).restrict s) :=
    fun s hs => ⟨by simpa using hs⟩
  have hbc : ∀ s : Set Lab, volume s < ∞ → IntegrableOn (avgBC k h) s := fun s hs =>
    Measure.integrableOn_of_bounded hs.ne (avgBC k h).continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall (avgBC k h).norm_coe_le_norm)
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun s hs hμ => by
      have := hfin s hμ
      exact ((Lp.memLp (avgL2 k h)).restrict s).integrable (by norm_num))
    (fun s hs hμ => hbc s hμ) fun s hs hμ => ?_
  have h1 : ∫ x in s, avgL2 k h x = ∫ y, k y * ∫ x in s, h (x + y) := by
    rw [← L2.inner_indicatorConstLp_one hs hμ.ne, avgL2,
      ← integral_inner (integrable_smul_trL hk h)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    change inner ℝ _ ((k y) • trL y h) = _
    rw [inner_smul_right, L2.inner_indicatorConstLp_one hs hμ.ne]
    congr 1
    exact integral_congr_ae (ae_restrict_of_ae (coeFn_trL y h))
  rw [h1]
  simp_rw [avgBC_eq_integral, ← integral_const_mul]
  exact (integral_integral_swap (integrable_weight_mul k h hμ)).symm

theorem avgBC_add (k h₁ h₂ : L2Lab) : avgBC k (h₁ + h₂) = avgBC k h₁ + avgBC k h₂ := by
  ext x
  rw [BoundedContinuousFunction.add_apply]
  simp only [avgBC_apply, map_add, inner_add_right]

theorem avgBC_smul (k : L2Lab) (c : ℝ) (h : L2Lab) : avgBC k (c • h) = c • avgBC k h := by
  ext x
  rw [BoundedContinuousFunction.smul_apply]
  simp only [avgBC_apply, map_smul, inner_smul_right, smul_eq_mul]

/-- The weighted average of the translates as an operator into fields. -/
noncomputable def avg (k : L2Lab) (hk : Integrable k) : L2Lab →L[ℝ] WaveField :=
  LinearMap.mkContinuous
    { toFun := fun h => WaveField.mk (avgL2 k h) (avgBC k h) (avgL2_ae hk h)
      map_add' := fun h₁ h₂ => WaveField.ext fun x => by
        rw [map_add, WaveField.bc_mk, WaveField.bc_mk, WaveField.bc_mk, avgBC_add]
      map_smul' := fun c h => WaveField.ext fun x => by
        rw [map_smul, WaveField.bc_mk, WaveField.bc_mk, avgBC_smul, RingHom.id_apply] }
    (max (∫ y, ‖k y‖) ‖k‖) fun h => by
      change max ‖avgL2 k h‖ ‖avgBC k h‖ ≤ _
      refine max_le ((norm_avgL2_le k h).trans ?_) ((norm_avgBC_le k h).trans ?_)
      · gcongr; exact le_max_left _ _
      · gcongr; exact le_max_right _ _

theorem l2_avg {k : L2Lab} (hk : Integrable k) (h : L2Lab) :
    WaveField.l2 (avg k hk h) = avgL2 k h := rfl

theorem bc_avg {k : L2Lab} (hk : Integrable k) (h : L2Lab) :
    WaveField.bc (avg k hk h) = avgBC k h := rfl

theorem avg_shift {k : L2Lab} (hk : Integrable k) (v : Shifts) (h : L2Lab) :
    avg k hk (shift v h) = shift v (avg k hk h) := WaveField.ext fun x => by
  rw [WaveField.bc_shift_apply, bc_avg, bc_avg, avgBC_apply, avgBC_apply, shift_eq_trL, trL_add]

end TruthMines.BoussinesqPlaneBlowup
