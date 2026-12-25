module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer.HaarActivity
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Haar refresh averaging in the genuine compact product group

The elementary regeneration estimate for a finite independent product of
densities bounded below by a positive Haar component. A function centered
in each selected coordinate retains only the product of residual densities.
This is the measure-theoretic step of the Wilson perimeter estimate.
-/
@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Function Set
open scoped BigOperators
namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonBlockMixing

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

private theorem continuous_integrable_compact {X E : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup E] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Average a continuous observable over one actual product coordinate,
leaving the other variables unchanged. -/
def haarCoordinateAverage (i : ι) (F : C(ι → SUN N, ℂ)) : C(ι → SUN N, ℂ) where
  toFun x := ∫ a, F (Function.update x i a) ∂sunHaar N
  continuous_toFun := by
    apply continuous_of_dominated (bound := fun _ => ‖F‖)
    · intro x
      exact (F.continuous.comp ((continuous_update (A := fun _ : ι => SUN N) i).comp
        (continuous_const.prodMk continuous_id))).aestronglyMeasurable
    · intro x
      exact Filter.Eventually.of_forall fun a => F.norm_coe_le_norm _
    · exact integrable_const _
    · exact Filter.Eventually.of_forall fun a => F.continuous.comp
        ((continuous_update (A := fun _ : ι => SUN N) i).comp (continuous_id.prodMk continuous_const))

@[simp] theorem haarCoordinateAverage_apply (i : ι) (F : C(ι → SUN N, ℂ)) (x : ι → SUN N) :
    haarCoordinateAverage i F x = ∫ a, F (Function.update x i a) ∂sunHaar N := rfl

theorem norm_haarCoordinateAverage_le (i : ι) (F : C(ι → SUN N, ℂ)) :
    ‖haarCoordinateAverage i F‖ ≤ ‖F‖ := by
  apply (ContinuousMap.norm_le (haarCoordinateAverage i F) (norm_nonneg F)).mpr
  intro x
  rw [haarCoordinateAverage_apply]
  simpa [Measure.real] using norm_integral_le_of_norm_le_const
    (μ := sunHaar N) (Filter.Eventually.of_forall fun a => F.norm_coe_le_norm (Function.update x i a))

@[simp] theorem haarCoordinateAverage_update (i : ι) (F : C(ι → SUN N, ℂ))
    (x : ι → SUN N) (a : SUN N) :
    haarCoordinateAverage i F (Function.update x i a) = haarCoordinateAverage i F x := by
  simp [haarCoordinateAverage_apply, Function.update_idem]

/-- Haar integration of a coordinate average leaves the original product
integral unchanged. -/
theorem integral_haarCoordinateAverage (i : ι) (F : C(ι → SUN N, ℂ)) :
    (∫ x, haarCoordinateAverage i F x ∂(Measure.pi (fun _ : ι => sunHaar N))) = ∫ x, F x ∂(Measure.pi (fun _ : ι => sunHaar N)) := by
  let T (a : SUN N) : ι → SUN N := Function.update 1 i a
  have hT : Continuous T := by
    apply continuous_pi
    intro k
    by_cases h : k = i
    · subst k
      have he : (fun a => T a i) = (id : SUN N → SUN N) := by funext a; simp [T]
      rw [he]; exact continuous_id
    · simpa [T, h] using (continuous_const : Continuous (fun _ : SUN N => (1 : SUN N)))
  have hu (x : ι → SUN N) (a : SUN N) :
      Function.update x i (a * x i) = T a * x := by
    funext j
    by_cases h : j = i
    · subst j; simp [T, Pi.mul_apply]
    · simp [T, Pi.mul_apply, Function.update_of_ne h, h]
  have havg (x : ι → SUN N) :
      haarCoordinateAverage i F x = ∫ a, F (T a * x) ∂sunHaar N := by
    rw [haarCoordinateAverage_apply, ← integral_mul_right_eq_self
      (μ := sunHaar N) (fun a => F (Function.update x i a)) (x i)]
    simp_rw [hu]
  simp_rw [havg]
  rw [integral_integral_swap]
  · have h (a : SUN N) : (∫ x, F (T a * x) ∂(Measure.pi (fun _ : ι => sunHaar N))) =
        ∫ x, F x ∂(Measure.pi (fun _ : ι => sunHaar N)) := integral_mul_left_eq_self F (T a)
    simp_rw [h]
    simp [Measure.real]
  · apply continuous_integrable_compact
    change Continuous (fun p : (ι → SUN N) × SUN N => F (T p.2 * p.1))
    exact F.continuous.comp ((hT.comp continuous_snd).mul continuous_fst)

theorem haarCoordinateAverage_center (i : ι) (F : C(ι → SUN N, ℂ)) (x : ι → SUN N) :
    (∫ a, (F - haarCoordinateAverage i F) (Function.update x i a) ∂sunHaar N) = 0 := by
  change (∫ a, F (Function.update x i a) -
    haarCoordinateAverage i F (Function.update x i a) ∂sunHaar N) = 0
  simp_rw [haarCoordinateAverage_update]
  rw [integral_sub]
  · simp [Measure.real, haarCoordinateAverage_apply]
  · exact continuous_integrable_compact (F.continuous.comp
      (by
        apply continuous_pi
        intro k
        by_cases h : k = i
        · subst k
          have he : (fun a => Function.update x i a i) = (id : SUN N → SUN N) := by
            funext a; simp
          rw [he]; exact continuous_id
        · simpa [Function.update_of_ne h] using (continuous_const : Continuous (fun _ : SUN N => x k))))
  · exact integrable_const _

/-- Centering is preserved by multiplication by a continuous factor that
does not depend on the refreshed coordinate. -/
private theorem integral_mul_eq_zero_of_centered (i : ι) (F G : C(ι → SUN N, ℂ))
    (hF : ∀ x, (∫ a, F (Function.update x i a) ∂sunHaar N) = 0)
    (hG : ∀ x a, G (Function.update x i a) = G x) :
    (∫ x, F x * G x ∂(Measure.pi (fun _ : ι => sunHaar N))) = 0 := by
  change (∫ x, (F * G) x ∂(Measure.pi (fun _ : ι => sunHaar N))) = 0
  rw [← integral_haarCoordinateAverage i (F * G)]
  have h0 : ∀ x, haarCoordinateAverage i (F * G) x = 0 := by
    intro x
    rw [haarCoordinateAverage_apply]
    change (∫ a, F (Function.update x i a) * G (Function.update x i a) ∂sunHaar N) = 0
    simp_rw [hG]
    rw [integral_mul_const, hF x, zero_mul]
  simp [h0]

/-- Replace a single independent positive density by its residual after
subtracting a constant Haar component. The integral of a centered
observable does not change. -/
private theorem integral_replace_one (F : C(ι → SUN N, ℂ))
    (w : ι → C(SUN N, ℝ)) (i : ι) (c : ℝ)
    (hF : ∀ x, (∫ a, F (Function.update x i a) ∂sunHaar N) = 0) :
    (∫ x, F x * (∏ j, (w j (x j) : ℂ)) ∂(Measure.pi (fun _ : ι => sunHaar N))) =
    ∫ x, F x * (∏ j, ((Function.update w i (w i - ContinuousMap.const _ c)) j (x j) : ℂ))
      ∂(Measure.pi (fun _ : ι => sunHaar N)) := by
  let w' := Function.update w i (w i - ContinuousMap.const _ c)
  let G : C(ι → SUN N, ℂ) :=
    ⟨fun x => (c : ℂ) * ∏ j ∈ Finset.univ.erase i, (w j (x j) : ℂ),
      continuous_const.mul (continuous_finsetProd _ fun j _ =>
        Complex.continuous_ofReal.comp ((w j).continuous.comp (continuous_apply j)))⟩
  have hG (x : ι → SUN N) (a : SUN N) :
      G (Function.update x i a) = G x := by
    change (c : ℂ) * (∏ j ∈ Finset.univ.erase i, (w j (Function.update x i a j) : ℂ)) =
      (c : ℂ) * ∏ j ∈ Finset.univ.erase i, (w j (x j) : ℂ)
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have hpoint (x : ι → SUN N) :
      F x * (∏ j, (w j (x j) : ℂ)) =
        F x * (∏ j, (w' j (x j) : ℂ)) + F x * G x := by
    rw [← Finset.mul_prod_erase Finset.univ (fun j => (w j (x j) : ℂ)) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j => (w' j (x j) : ℂ)) (Finset.mem_univ i)]
    have he : (∏ j ∈ Finset.univ.erase i, (w' j (x j) : ℂ)) =
        ∏ j ∈ Finset.univ.erase i, (w j (x j) : ℂ) := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [show w' j = w j from Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _]
    rw [he]
    change _ = _ + F x * ((c : ℂ) * ∏ j ∈ Finset.univ.erase i, (w j (x j) : ℂ))
    simp only [w', Function.update_self, ContinuousMap.sub_apply, ContinuousMap.const_apply, Complex.ofReal_sub]
    ring
  change _ = ∫ x, F x * (∏ j, (w' j (x j) : ℂ)) ∂(Measure.pi (fun _ : ι => sunHaar N))
  simp_rw [hpoint]
  rw [integral_add]
  · rw [integral_mul_eq_zero_of_centered i F G hF hG, add_zero]
  · exact continuous_integrable_compact (F.continuous.mul
      (continuous_finsetProd _ fun j _ =>
        Complex.continuous_ofReal.comp ((w' j).continuous.comp (continuous_apply j))))
  · exact continuous_integrable_compact (F.continuous.mul G.continuous)

theorem integral_replace_all (F : C(ι → SUN N, ℂ))
    (w : ι → C(SUN N, ℝ)) (c : ι → ℝ)
    (hF : ∀ i x, (∫ a, F (Function.update x i a) ∂sunHaar N) = 0) :
    (∫ x, F x * (∏ j, (w j (x j) : ℂ)) ∂(Measure.pi (fun _ : ι => sunHaar N))) =
    ∫ x, F x * (∏ j, ((w j (x j) - c j) : ℂ)) ∂(Measure.pi (fun _ : ι => sunHaar N)) := by
  classical
  let r (S : Finset ι) (j : ι) : C(SUN N, ℝ) :=
    if j ∈ S then w j - ContinuousMap.const _ (c j) else w j
  have hr (S : Finset ι) : (∫ x, F x * (∏ j, (w j (x j) : ℂ)) ∂(Measure.pi (fun _ : ι => sunHaar N))) =
      ∫ x, F x * (∏ j, (r S j (x j) : ℂ)) ∂(Measure.pi (fun _ : ι => sunHaar N)) := by
    induction S using Finset.induction_on with
    | empty => simp [r]
    | @insert i S hi ih =>
      rw [ih, integral_replace_one F (r S) i (c i) (hF i)]
      have hEq : Function.update (r S) i (r S i - ContinuousMap.const _ (c i)) =
          r (insert i S) := by
        funext j
        by_cases h : j = i
        · subst j; simp [r, hi]
        · simp [r, h, Function.update_of_ne h]
      rw [hEq]
  simpa [r] using hr Finset.univ

/-- Haar regeneration (Doeblin minorization) in a finite independent
product. No normalization of the individual weights is assumed:
each constant Haar component is a fraction `δ` of its integrated mass. -/
theorem norm_integral_weighted_centered_le (F : C(ι → SUN N, ℂ))
    (w : ι → C(SUN N, ℝ)) (δ M : ℝ) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hM : ∀ x, ‖F x‖ ≤ M)
    (hw : ∀ i a, 0 ≤ w i a)
    (hminor : ∀ i a, δ * (∫ b, w i b ∂sunHaar N) ≤ w i a)
    (hF : ∀ i x, (∫ a, F (Function.update x i a) ∂sunHaar N) = 0) :
    ‖∫ x, F x * (∏ j, (w j (x j) : ℂ)) ∂(Measure.pi (fun _ : ι => sunHaar N))‖ ≤
      M * (1 - δ) ^ Fintype.card ι * ∏ j, (∫ a, w j a ∂sunHaar N) := by
  let z (j : ι) := ∫ a, w j a ∂sunHaar N
  let r (j : ι) (a : SUN N) := w j a - δ * z j
  have hr (j : ι) (a : SUN N) : 0 ≤ r j a := sub_nonneg.mpr (hminor j a)
  have hc (j : ι) : Continuous (r j) := (w j).continuous.sub continuous_const
  rw [integral_replace_all F w (fun j => δ * z j) hF]
  have hnorm (x : ι → SUN N) : ‖F x * (∏ j, (r j (x j) : ℂ))‖ ≤
      M * ∏ j, r j (x j) := by
    rw [norm_mul, norm_prod]
    have hprod : (∏ j, ‖(r j (x j) : ℂ)‖) = ∏ j, r j (x j) := by
      simp_rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hr _ _)]
    rw [hprod]
    exact mul_le_mul_of_nonneg_right (hM x) (Finset.prod_nonneg fun j _ => hr j _)
  simp only [← Complex.ofReal_sub]
  change ‖∫ x, F x * (∏ j, (r j (x j) : ℂ)) ∂(Measure.pi (fun _ : ι => sunHaar N))‖ ≤ _
  apply (norm_integral_le_integral_norm _).trans
  calc
    _ ≤ ∫ x, M * ∏ j, r j (x j) ∂(Measure.pi (fun _ : ι => sunHaar N)) := by
      apply integral_mono
      · exact continuous_integrable_compact (F.continuous.mul
          (continuous_finsetProd _ fun j _ => Complex.continuous_ofReal.comp
            ((hc j).comp (continuous_apply j)))).norm
      · exact continuous_integrable_compact (continuous_const.mul
          (continuous_finsetProd _ fun j _ => (hc j).comp (continuous_apply j)))
      · exact hnorm
    _ = M * ∏ j, (∫ a, r j a ∂sunHaar N) := by
      rw [integral_const_mul, integral_fintype_prod_eq_prod]
    _ = M * (1 - δ) ^ Fintype.card ι * ∏ j, z j := by
      have hmass (j : ι) : (∫ a, r j a ∂sunHaar N) = (1 - δ) * z j := by
        change (∫ a, w j a - δ * z j ∂sunHaar N) = _
        rw [integral_sub (continuous_integrable_compact (w j).continuous) (integrable_const _)]
        simp [z, Measure.real]
        ring
      simp_rw [hmass, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      ring

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonBlockMixing
