module

public import TruthMines.NoSlipInviscidLimit.Vorticity
public import TruthMines.NoSlipInviscidLimit.Integrability
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# The weak gradient of a smooth field

If a field in `H¹₀(Ω)` agrees in the domain with a smooth field, then its weak gradient is the
classical gradient. The square of the vorticity is at most twice the squared gradient norm.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal RealInnerProductSpace

namespace TruthMines.NoSlipInviscidLimit

variable {Ω : SmoothDomain}

/-- Integrals against a bounded continuous weight are continuous for convergence in `L²`. -/
theorem tendsto_integral_smul_of_eLpNorm {F : ℕ → Plane → Plane} {f : Plane → Plane}
    {g : Plane → ℝ} {D : ℝ} (hg : Continuous g) (hD : ∀ x, ‖g x‖ ≤ D)
    (hF : ∀ n, MemLp (F n) 2 (volume.restrict Ω.carrier))
    (hf : MemLp f 2 (volume.restrict Ω.carrier))
    (hlim : Tendsto (fun n => eLpNorm (fun x => F n x - f x) 2 (volume.restrict Ω.carrier)) atTop
      (𝓝 0)) :
    Tendsto (fun n => ∫ x in Ω.carrier, g x • F n x) atTop
      (𝓝 (∫ x in Ω.carrier, g x • f x)) := by
  have hbound : ∀ {k : Plane → Plane}, MemLp k 2 (volume.restrict Ω.carrier) →
      MemLp (fun x => g x • k x) 2 (volume.restrict Ω.carrier) := fun {k} hk =>
    MemLp.of_le_mul (c := D) hk (hg.aestronglyMeasurable.smul hk.aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        rw [norm_smul]
        gcongr
        exact hD x)
  have hint : ∀ {k : Plane → Plane}, MemLp k 2 (volume.restrict Ω.carrier) →
      Integrable (fun x => g x • k x) (volume.restrict Ω.carrier) := fun hk =>
    (hbound hk).integrable (by norm_num)
  refine tendsto_integral_of_L1' _ (Eventually.of_forall fun n => hint (hF n)) ?_
  let V : ℝ≥0∞ := (volume.restrict Ω.carrier) univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)
  have hV : V ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
  have hle : ∀ n, eLpNorm ((fun x => g x • F n x) - fun x => g x • f x) 1
      (volume.restrict Ω.carrier) ≤
        ENNReal.ofReal D * eLpNorm (fun x => F n x - f x) 2 (volume.restrict Ω.carrier) * V := by
    intro n
    have hm : AEStronglyMeasurable ((fun x => g x • F n x) - fun x => g x • f x)
        (volume.restrict Ω.carrier) :=
      (hbound (hF n)).aestronglyMeasurable.sub (hbound hf).aestronglyMeasurable
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1 : ℝ≥0∞) ≤ 2) hm).trans ?_
    gcongr
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm (Eventually.of_forall fun x => ?_) 2
    rw [Pi.sub_apply, ← smul_sub, norm_smul]
    gcongr
    exact hD x
  have hz : Tendsto (fun n => ENNReal.ofReal D *
      eLpNorm (fun x => F n x - f x) 2 (volume.restrict Ω.carrier) * V) atTop (𝓝 0) := by
    have h1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal D) hlim (Or.inr ENNReal.ofReal_ne_top)
    have h2 := ENNReal.Tendsto.mul_const (b := V) h1 (Or.inr hV)
    simpa using h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz (fun _ => zero_le) hle

/-- Integration by parts against a scalar test function. -/
theorem integral_smul_fderiv_test {g : Plane → ℝ} {V : Plane → Plane} (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) (hV : ContDiff ℝ ∞ V) (e : Plane) :
    ∫ x, g x • fderiv ℝ V x e = -∫ x, fderiv ℝ g x e • V x := by
  have hDg : Continuous fun x => fderiv ℝ g x e :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDV : Continuous fun x => fderiv ℝ V x e :=
    (hV.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDgc : HasCompactSupport fun x => fderiv ℝ g x e :=
    (hgc.fderiv ℝ).comp_left (g := fun L : Plane →L[ℝ] ℝ => L e) (by simp)
  exact integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    ((hDg.smul hV.continuous).integrable_of_hasCompactSupport hDgc.smul_right)
    ((hg.continuous.smul hDV).integrable_of_hasCompactSupport hgc.smul_right)
    ((hg.continuous.smul hV.continuous).integrable_of_hasCompactSupport hgc.smul_right)
    (fun x _ => (hg.differentiable (by simp)) x) (fun x _ => (hV.differentiable (by simp)) x)

/-- The weak gradient of a field that agrees with a smooth field in the domain is the classical
gradient. -/
theorem HasZeroTrace.gradient_eq {U V : Plane → Plane} {A : Plane → Plane →L[ℝ] Plane}
    (h : HasZeroTrace Ω U A) (hA : MemLp A 2 (volume.restrict Ω.carrier)) (hV : ContDiff ℝ ∞ V)
    (hUV : ∀ x ∈ Ω.carrier, U x = V x) :
    ∀ᵐ x ∂(volume.restrict Ω.carrier), ∀ i, A x (unit i) = fderiv ℝ V x (unit i) := by
  obtain ⟨φ, hφ, hφU, hφA⟩ := h
  have hVm : MemLp V 2 (volume.restrict Ω.carrier) := memLp_carrier_of_continuous Ω hV.continuous
  have hUm : MemLp U 2 (volume.restrict Ω.carrier) :=
    hVm.ae_eq (ae_restrict_of_forall_mem Ω.measurableSet_carrier fun x hx => (hUV x hx).symm)
  rw [ae_all_iff]
  intro i
  have hDV : Continuous fun x => fderiv ℝ V x (unit i) :=
    (hV.continuous_fderiv (by simp)).clm_apply continuous_const
  have hAi : MemLp (fun x => A x (unit i)) 2 (volume.restrict Ω.carrier) := memLp_apply_unit hA i
  have hDVm : MemLp (fun x => fderiv ℝ V x (unit i)) 2 (volume.restrict Ω.carrier) :=
    memLp_carrier_of_continuous Ω hDV
  have hint : IntegrableOn (fun x => A x (unit i) - fderiv ℝ V x (unit i)) Ω.carrier volume :=
    (hAi.sub hDVm).integrable (by norm_num)
  have hloc := hint.locallyIntegrableOn
  have hzero := Ω.isOpen_carrier.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc ?_
  · rw [ae_restrict_iff' Ω.measurableSet_carrier]
    filter_upwards [hzero] with x hx hxΩ
    exact sub_eq_zero.mp (hx hxΩ)
  · intro g hg hgc hgs
    have hgo : ∀ x ∉ Ω.carrier, g x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport fun hc => hx (hgs hc)
    have hDgo : ∀ x ∉ Ω.carrier, fderiv ℝ g x (unit i) = 0 := by
      intro x hx
      have h1 : x ∉ tsupport (fderiv ℝ g) := fun hc => hx (hgs (tsupport_fderiv_subset ℝ hc))
      rw [image_eq_zero_of_notMem_tsupport h1]
      rfl
    have hDg : Continuous fun x => fderiv ℝ g x (unit i) :=
      (hg.continuous_fderiv (by simp)).clm_apply continuous_const
    obtain ⟨D₁, hD₁⟩ := hg.continuous.bounded_above_of_compact_support hgc
    obtain ⟨D₂, hD₂⟩ := hDg.bounded_above_of_compact_support
      ((hgc.fderiv ℝ).comp_left (g := fun L : Plane →L[ℝ] ℝ => L (unit i)) (by simp))
    have hφc : ∀ n, Continuous fun x => fderiv ℝ (φ n) x (unit i) := fun n =>
      ((hφ n).1.continuous_fderiv (by simp)).clm_apply continuous_const
    have hlimA : Tendsto (fun n => eLpNorm (fun x => fderiv ℝ (φ n) x (unit i) - A x (unit i)) 2
        (volume.restrict Ω.carrier)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hφA
        (fun _ => zero_le) fun n => ?_
      refine eLpNorm_mono_ae ((hφc n).aestronglyMeasurable.sub hAi.aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      rw [← sub_apply]
      refine ((fderiv ℝ (φ n) x - A x).le_opNorm _).trans ?_
      rw [norm_unit, mul_one]
    have t1 := tendsto_integral_smul_of_eLpNorm hg.continuous hD₁
      (fun n => memLp_carrier_of_continuous Ω (hφc n)) hAi hlimA
    have t2 := tendsto_integral_smul_of_eLpNorm hDg hD₂
      (fun n => memLp_carrier_of_continuous Ω (hφ n).1.continuous) hUm hφU
    have hrestr : ∀ {k : Plane → Plane}, (∀ x ∉ Ω.carrier, k x = 0) →
        ∫ x in Ω.carrier, k x = ∫ x, k x := fun hk =>
      setIntegral_eq_integral_of_forall_compl_eq_zero hk
    have hparts : ∀ {W : Plane → Plane}, ContDiff ℝ ∞ W →
        ∫ x in Ω.carrier, g x • fderiv ℝ W x (unit i) =
          -∫ x in Ω.carrier, fderiv ℝ g x (unit i) • W x := by
      intro W hW
      rw [hrestr fun x hx => by rw [hgo x hx, zero_smul],
        hrestr fun x hx => by rw [hDgo x hx, zero_smul]]
      exact integral_smul_fderiv_test hg hgc hW (unit i)
    have e1 : ∫ x in Ω.carrier, g x • A x (unit i) =
        -∫ x in Ω.carrier, fderiv ℝ g x (unit i) • U x := by
      refine tendsto_nhds_unique t1 ?_
      simp_rw [hparts (hφ _).1]
      exact t2.neg
    have e2 : ∫ x in Ω.carrier, fderiv ℝ g x (unit i) • U x =
        ∫ x in Ω.carrier, fderiv ℝ g x (unit i) • V x :=
      setIntegral_congr_fun Ω.measurableSet_carrier fun x hx => by simp only [hUV x hx]
    have j1 : Integrable (fun x => g x • A x (unit i)) (volume.restrict Ω.carrier) :=
      (MemLp.of_le_mul (c := D₁) hAi
        (hg.continuous.aestronglyMeasurable.smul hAi.aestronglyMeasurable)
        (Eventually.of_forall fun x => by
          change ‖g x • A x (unit i)‖ ≤ _
          rw [norm_smul]
          gcongr
          exact hD₁ x)).integrable (by norm_num)
    have j2 : Integrable (fun x => g x • fderiv ℝ V x (unit i)) (volume.restrict Ω.carrier) :=
      integrable_carrier_of_continuous Ω (hg.continuous.smul hDV)
    rw [← hrestr fun x hx => by rw [hgo x hx, zero_smul]]
    simp_rw [smul_sub]
    rw [integral_sub j1 j2, e1, e2, hparts hV, sub_self]

/-- The square of the vorticity is at most twice the squared norm of the velocity gradient. -/
theorem lap_sq_le_frob {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (x : Plane) :
    lap f x ^ 2 ≤ 2 * frob (fderiv ℝ (rotGrad f) x) (fderiv ℝ (rotGrad f) x) := by
  have h1 : pd 0 (pd 0 f) x = fderiv ℝ (rotGrad f) x (unit 0) 1 := by
    rw [fderiv_rotGrad hf, ContinuousLinearMap.comp_apply, rot_apply, pd_pd_eq 0 0 hf]
    simp
  have h2 : pd 1 (pd 1 f) x = -(fderiv ℝ (rotGrad f) x (unit 1) 0) := by
    rw [fderiv_rotGrad hf, ContinuousLinearMap.comp_apply, rot_apply, pd_pd_eq 1 1 hf]
    simp
  have h3 : ∀ v : Plane, v 0 ^ 2 + v 1 ^ 2 = ‖v‖ ^ 2 := by
    intro v
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp
  rw [frob_self, Fin.sum_univ_two, ← h3, ← h3, lap, h1, h2]
  nlinarith [sq_nonneg (fderiv ℝ (rotGrad f) x (unit 0) 1 + fderiv ℝ (rotGrad f) x (unit 1) 0),
    sq_nonneg (fderiv ℝ (rotGrad f) x (unit 0) 0), sq_nonneg (fderiv ℝ (rotGrad f) x (unit 1) 1)]

end TruthMines.NoSlipInviscidLimit
