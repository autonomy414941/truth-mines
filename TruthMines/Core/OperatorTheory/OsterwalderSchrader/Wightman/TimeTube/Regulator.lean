module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.WickModel
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FunProp

/-!
# Analytic cutoff pairings and real time differentiation

The common analytic regulator used for the full time-tube distribution
and its tested time-momentum transform. The actual spacetime gap lift
and the actual Euclidean time-shift lift will supply the two instances.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Complex
open scoped Topology Interval BigOperators SchwartzMap

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube

abbrev positiveProductTube (k : ℕ) : Set (Fin k → ℂ) :=
  Wick.tube ComplexTime.openHalf k

theorem positiveProductTube_open (k : ℕ) : IsOpen (positiveProductTube k) := by
  rw [show positiveProductTube k = ⋂ i : Fin k, {z | 0 < (z i).re} by
    ext z; simp [positiveProductTube, Wick.tube, ComplexTime.openHalf] ]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_apply i))

def realVectorCutoff {k : ℕ} (s : Fin k → ℝ) : Fin k → ℂ := fun i => (s i : ℂ)

theorem realVectorCutoff_mem {k : ℕ} {s : Fin k → ℝ} (hs : ∀ i, 0 < s i) :
    realVectorCutoff s ∈ positiveProductTube k := by
  intro i
  simpa [realVectorCutoff, ComplexTime.openHalf] using hs i

def rayCutoff {k : ℕ} (b : Fin k → ℂ) (v : Fin k → ℝ) (q : ℂ) : Fin k → ℂ :=
  fun i => b i + q * (v i : ℂ)

def rayEnd {k : ℕ} (b : Fin k → ℂ) (v : Fin k → ℝ) : Set ℂ :=
  rayCutoff b v ⁻¹' positiveProductTube k

theorem rayCutoff_continuous {k : ℕ} (b : Fin k → ℂ) (v : Fin k → ℝ) :
    Continuous (rayCutoff b v) :=
  continuous_pi fun i => continuous_const.add (continuous_id.mul continuous_const)

theorem rayEnd_open {k : ℕ} (b : Fin k → ℂ) (v : Fin k → ℝ) :
    IsOpen (rayEnd b v) :=
  (positiveProductTube_open k).preimage (rayCutoff_continuous b v)

theorem rayCutoff_zero {k : ℕ} (b : Fin k → ℂ) (v : Fin k → ℝ) :
    rayCutoff b v 0 = b := by
  funext i
  simp [rayCutoff]

theorem rayCutoff_add {k : ℕ} (b : Fin k → ℂ) (v : Fin k → ℝ) (r s : ℂ) :
    rayCutoff (rayCutoff b v r) v s = rayCutoff b v (r+s) := by
  funext i
  simp only [rayCutoff]
  ring

/-- An analytic family with actual imaginary-time advance and
polynomial control. The two concrete realizations used below are the
full absolute spacetime test and the joint temporal Fourier test.
The estimate controls all real parts simultaneously. -/
structure Regulator (k : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  value : (Fin k → ℂ) → E → ℂ
  lift : (Fin k → ℝ) →L[ℝ] E
  joint_cont : ContinuousOn (fun w : (Fin k → ℂ) × E => value w.1 w.2)
    (positiveProductTube k ×ˢ (univ : Set E))
  ray_hol : ∀ (x : E) (b : Fin k → ℂ) (v : Fin k → ℝ),
    DifferentiableOn ℂ (fun z => value (rayCutoff b v z) x) (rayEnd b v)
  advance : ∀ b v (s : ℝ) x,
    value (rayCutoff b v (I*(s:ℂ))) x = value b (x+s • lift v)
  timeOrder : ℕ
  spaceOrder : ℕ
  coefficient : ℝ
  coefficient_nonneg : 0 ≤ coefficient
  bound : ∀ z ∈ positiveProductTube k, ∀ x,
    ‖value z x‖ ≤ coefficient * (1+‖z‖)^timeOrder *
      (1+∑ i, (z i).re⁻¹)^timeOrder * (1+‖x‖)^spaceOrder

theorem local_cutoff_bounds {k : ℕ} {z : Fin k → ℂ}
    (hz : z ∈ positiveProductTube k) :
    ∃ (d R : ℝ), 0<d ∧ 0≤R ∧
      ∀ᶠ w in 𝓝 z, (∀ i, d ≤ (w i).re) ∧ ‖w‖ ≤ R := by
  let u (i : Fin k) := (z i).re
  have hu (i : Fin k) : 0<u i := hz i
  let D := 1+∑ i,(u i)⁻¹
  have hs : 0≤∑ i,(u i)⁻¹ := Finset.sum_nonneg fun i _ => inv_nonneg.mpr (hu i).le
  have hD : 0<D := by dsimp [D]; positivity
  let d := (2*D)⁻¹
  have hd : 0<d := inv_pos.mpr (mul_pos zero_lt_two hD)
  have hdu (i : Fin k) : d<u i := by
    have hi : (u i)⁻¹≤∑ j,(u j)⁻¹ :=
      Finset.single_le_sum (f:=fun j => (u j)⁻¹) (fun j _ => inv_nonneg.mpr (hu j).le)
        (Finset.mem_univ i)
    have hi' : (u i)⁻¹<2*D := by dsimp [D]; linarith
    calc
      d < ((u i)⁻¹)⁻¹ := (inv_lt_inv₀ (by positivity) (inv_pos.mpr (hu i))).2 hi'
      _ = u i := inv_inv _
  let A : Set (Fin k → ℂ) := ⋂ i : Fin k, {w | d < (w i).re}
  have hA : IsOpen A := isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_apply i))
  have hzA : z ∈ A := mem_iInter.mpr hdu
  refine ⟨d, ‖z‖+1, hd, by positivity, ?_⟩
  have hn : ∀ᶠ w : Fin k → ℂ in 𝓝 z, ‖w‖ < ‖z‖+1 :=
    (continuous_norm.tendsto z).eventually (Iio_mem_nhds (by linarith))
  filter_upwards [hA.mem_nhds hzA, hn] with w hw hR
  exact ⟨fun i => ((mem_iInter.mp hw) i).le, hR.le⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [(volume : Measure E).IsAddHaarMeasure]

theorem Regulator.value_continuous {k : ℕ} (K : Regulator k E) {z : Fin k → ℂ}
    (hz : z ∈ positiveProductTube k) : Continuous (K.value z) := by
  rw [←continuousOn_univ]
  exact K.joint_cont.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun x _ => ⟨hz, mem_univ x⟩)

private theorem Regulator.uniform_bound {k : ℕ} (K : Regulator k E)
    {z : Fin k → ℂ} {d R : ℝ} (hd : 0<d) (hR : ‖z‖≤R)
    (hlo : ∀ i, d ≤ (z i).re) (x : E) :
    ‖K.value z x‖ ≤ (K.coefficient*(1+R)^K.timeOrder*
      (1+(k:ℝ)*d⁻¹)^K.timeOrder)*(1+‖x‖)^K.spaceOrder := by
  have hz : z ∈ positiveProductTube k := fun i => hd.trans_le (hlo i)
  have hs : ∑ i, (z i).re⁻¹ ≤ (k:ℝ)*d⁻¹ := by
    calc
      _ ≤ ∑ _i : Fin k, d⁻¹ :=
        Finset.sum_le_sum fun i _ => inv_anti₀ hd (hlo i)
      _ = _ := by simp [nsmul_eq_mul]
  have hj : 0≤∑ i, (z i).re⁻¹ := Finset.sum_nonneg fun i _ => inv_nonneg.mpr (hz i).le
  have hK := K.coefficient_nonneg
  have hR0 := (norm_nonneg z).trans hR
  refine (K.bound z hz x).trans ?_
  gcongr <;> positivity


section IntegratedHolomorphy
variable {Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y] {μ : Measure Y} [SigmaFinite μ]

private theorem interval_integral_test_commute {A : Set ℂ}
    (F : ℂ→Y→ℂ)
    (hJ : ContinuousOn (fun w : ℂ×Y => F w.1 w.2) (A×ˢ (univ : Set Y)))
    (G : Y→ℝ) (hG : Integrable G μ) (hB : ∀ z∈A,∀ w,‖F z w‖≤G w)
    {a b : ℝ} {γ : ℝ→ℂ} (hγ : Continuous γ) (hM : MapsTo γ (uIcc a b) A) :
    (∫ t in a..b, ∫ w, F (γ t) w ∂μ) =
      ∫ w, (∫ t in a..b, F (γ t) w) ∂μ ∧
    Integrable (fun w => ∫ t in a..b, F (γ t) w) μ := by
  let I := Ι a b
  let ν := (volume : Measure ℝ).restrict I
  let J (p : ℝ×Y) := (γ p.1,p.2)
  have hJC : Continuous J := (hγ.comp continuous_fst).prodMk continuous_snd
  have hC : ContinuousOn (fun p : ℝ×Y => F (γ p.1) p.2) (I×ˢ (univ : Set Y)) :=
    hJ.comp hJC.continuousOn (fun w hw => ⟨hM (uIoc_subset_uIcc hw.1),mem_univ _⟩)
  have hMeas : AEStronglyMeasurable (fun p : ℝ×Y => F (γ p.1) p.2) (ν.prod μ) := by
    have h := hC.aestronglyMeasurable (μ:= (volume : Measure ℝ).prod μ)
      (measurableSet_uIoc.prod MeasurableSet.univ)
    rw [←Measure.prod_restrict,Measure.restrict_univ] at h
    exact h
  have hOne : Integrable (fun _ : ℝ => (1:ℝ)) ν :=
    intervalIntegrable_iff.mp (intervalIntegrable_const (c:=(1:ℝ)))
  have hIntB : Integrable (fun p : ℝ×Y => G p.2) (ν.prod μ) := by
    simpa only [one_smul] using hOne.smul_prod hG
  have hPairMem : ∀ᵐ p ∂ν.prod μ,p.1∈I := by
    have h₁ : ∀ᵐ p ∂((volume : Measure ℝ).prod μ).restrict (I×ˢ (univ : Set Y)),
        p∈I×ˢ (univ : Set Y) := self_mem_ae_restrict (measurableSet_uIoc.prod MeasurableSet.univ)
    rw [←Measure.prod_restrict,Measure.restrict_univ] at h₁
    exact h₁.mono fun _ hp => hp.1
  have hInt : Integrable (fun p : ℝ×Y => F (γ p.1) p.2) (ν.prod μ) :=
    hIntB.mono' hMeas (hPairMem.mono (fun p hp => hB _ (hM (uIoc_subset_uIcc hp)) p.2))
  refine ⟨intervalIntegral_integral_swap hInt,?_⟩
  have hSk := hInt.integral_prod_right
  rcases le_total a b with h|h
  · simpa only [intervalIntegral.integral_of_le h,ν,I,uIoc_of_le h] using hSk
  · have hI : Integrable (fun y => ∫ t in Ioc b a,F (γ t) y) μ := by
      simpa only [ν,I,uIoc_of_ge h] using hSk
    have e : (fun x => ∫ t in a..b,F (γ t) x) = -fun x => ∫ t in Ioc b a,F (γ t) x := by
      funext x
      rw [intervalIntegral.integral_of_ge h]
      rfl
    rw [e]
    exact hI.neg

private theorem wedge_integrated {A : Set ℂ} (F : ℂ→Y→ℂ)
    (hJ : ContinuousOn (fun w : ℂ×Y => F w.1 w.2) (A×ˢ (univ : Set Y)))
    (G : Y→ℝ) (hG : Integrable G μ) (hB : ∀ z∈A,∀ w,‖F z w‖≤G w)
    (z w : ℂ) (hR : Rectangle z w ⊆ A) :
    wedgeIntegral z w (fun c => ∫ y,F c y ∂μ) =
      ∫ y, wedgeIntegral z w (fun c => F c y) ∂μ := by
  have h₁ : MapsTo (fun x : ℝ => x+z.im*I) (uIcc z.re w.re) A := by
    intro x hx
    apply hR
    simpa [Complex.Rectangle,Complex.mem_reProdIm,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
      using (show x∈uIcc z.re w.re ∧ z.im∈uIcc z.im w.im from ⟨hx,left_mem_uIcc⟩)
  have h₂ : MapsTo (fun y : ℝ => w.re+y*I) (uIcc z.im w.im) A := by
    intro y hy
    apply hR
    simpa [Complex.Rectangle,Complex.mem_reProdIm,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
      using (show w.re∈uIcc z.re w.re ∧ y∈uIcc z.im w.im from ⟨right_mem_uIcc,hy⟩)
  obtain ⟨hA,ha⟩ := interval_integral_test_commute F hJ G hG hB (by fun_prop) h₁
  obtain ⟨hB',hb⟩ := interval_integral_test_commute F hJ G hG hB (by fun_prop) h₂
  unfold wedgeIntegral
  rw [hA,hB']
  simpa only [Pi.smul_apply,integral_smul] using (integral_add ha (hb.smul I)).symm

/-- Applying the tested regularized function, holomorphic in the
physical common cutoff for each space-time point, remains
holomorphic after Schwartz integration, using only an integrable
bound, joint continuity and Morera on physical rectangles. -/
private theorem holomorphic_integrated_family_of_local_uniform_bound {A : Set ℂ} (hA : IsOpen A)
    (F : ℂ→Y→ℂ)
    (hJ : ContinuousOn (fun w : ℂ×Y => F w.1 w.2) (A×ˢ (univ : Set Y)))
    (hH : ∀ y,DifferentiableOn ℂ (fun z => F z y) A)
    (G : Y→ℝ) (hG : Integrable G μ) (hB : ∀ z∈A,∀ w,‖F z w‖≤G w) :
    DifferentiableOn ℂ (fun z => ∫ y,F z y ∂μ) A := by
  apply (Complex.isConservativeOn_and_continuousOn_iff_isDifferentiableOn hA).mp
  refine ⟨?_,?_⟩
  · intro z w hR
    have hR' : Rectangle w z⊆A := by
      have he : Rectangle w z=Rectangle z w := by
        unfold Rectangle
        rw [uIcc_comm w.re z.re,uIcc_comm w.im z.im]
      rwa [he]
    rw [wedge_integrated F hJ G hG hB z w hR,wedge_integrated F hJ G hG hB w z hR',
      ←integral_neg]
    apply integral_congr_ae
    exact Eventually.of_forall (fun y => (hH y).isConservativeOn z w hR)
  · intro z hz
    let l : Filter ℂ := 𝓝[A] z
    have hE : ∀ᶠ w in l,w∈A := self_mem_nhdsWithin
    have hM : ∀ᶠ w in l,AEStronglyMeasurable (F w) μ := by
      filter_upwards [hE] with w hw
      have hp : Continuous (fun y : Y => (w,y)) := continuous_const.prodMk continuous_id
      exact (continuousOn_univ.mp (hJ.comp hp.continuousOn (fun y _ => ⟨hw,mem_univ _⟩))).aestronglyMeasurable
    have hB' : ∀ᶠ w in l,∀ᵐ y∂μ,‖F w y‖≤G y := hE.mono fun w hw => Eventually.of_forall (hB w hw)
    have hT : ∀ᵐ y∂μ,Tendsto (fun w => F w y) l (𝓝 (F z y)) := by
      apply Eventually.of_forall
      intro y
      have hp : Continuous (fun w : ℂ => (w,y)) := continuous_id.prodMk continuous_const
      exact (hJ.comp hp.continuousOn (fun w hw => ⟨hw,mem_univ _⟩) z hz).tendsto
    exact tendsto_integral_filter_of_dominated_convergence G hM hB' hG hT


end IntegratedHolomorphy


theorem weightedSchwartz_integrable (p : ℕ) (f : 𝓢(E,ℂ)) :
    Integrable (fun x => (1+‖x‖)^p*‖f x‖) := by
  have h₀ : Integrable (fun x => ‖f x‖) := f.integrable.norm
  have h₁ : Integrable (fun x => ‖x‖^p*‖f x‖) := f.integrable_pow_mul volume p
  apply ((h₀.add h₁).const_mul ((2:ℝ)^(p-1))).mono'
    ((((continuous_const.add continuous_norm).pow _).mul f.continuous.norm).aestronglyMeasurable)
  apply Eventually.of_forall
  intro x
  change ‖(1+‖x‖)^p*‖f x‖‖≤(2:ℝ)^(p-1)*(‖f x‖+‖x‖^p*‖f x‖)
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_right (add_pow_le zero_le_one (norm_nonneg x) p) (norm_nonneg _)).trans_eq ?_
  rw [one_pow]
  ring


def testedPair {k : ℕ} (K : Regulator k E) (f : 𝓢(E,ℂ)) (z : Fin k → ℂ) : ℂ :=
  ∫ x, K.value z x * f x

theorem testedPair_integrable {k : ℕ} (K : Regulator k E) (f : 𝓢(E,ℂ))
    {z : Fin k → ℂ} (hz : z ∈ positiveProductTube k) :
    Integrable (fun x => K.value z x * f x) := by
  let C := K.coefficient*(1+‖z‖)^K.timeOrder*(1+∑ i, (z i).re⁻¹)^K.timeOrder
  have hK := K.coefficient_nonneg
  have hs : 0≤∑ i, (z i).re⁻¹ := Finset.sum_nonneg fun i _ => inv_nonneg.mpr (hz i).le
  have hC : 0≤C := by dsimp [C]; positivity
  apply ((weightedSchwartz_integrable K.spaceOrder f).const_mul C).mono'
    (((K.value_continuous hz).mul f.continuous).aestronglyMeasurable)
  filter_upwards with x
  change ‖K.value z x * f x‖ ≤ C*((1+‖x‖)^K.spaceOrder*‖f x‖)
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right (K.bound z hz x) (norm_nonneg _)).trans_eq (by dsimp [C]; ring)

theorem testedPair_bound {k : ℕ} (K : Regulator k E) (f : 𝓢(E,ℂ))
    {z : Fin k → ℂ} (hz : z ∈ positiveProductTube k) :
    ‖testedPair K f z‖ ≤ (K.coefficient*(1+‖z‖)^K.timeOrder*
      (1+∑ i, (z i).re⁻¹)^K.timeOrder) *
        (∫ x, (1+‖x‖)^K.spaceOrder * ‖f x‖) := by
  let C := K.coefficient*(1+‖z‖)^K.timeOrder*(1+∑ i, (z i).re⁻¹)^K.timeOrder
  unfold testedPair
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [←integral_const_mul]
  apply integral_mono (testedPair_integrable K f hz).norm
    ((weightedSchwartz_integrable K.spaceOrder f).const_mul C)
  intro x
  change ‖K.value z x * f x‖ ≤ C*((1+‖x‖)^K.spaceOrder*‖f x‖)
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right (K.bound z hz x) (norm_nonneg _)).trans_eq (by dsimp [C]; ring)

theorem testedPair_continuousOn {k : ℕ} (K : Regulator k E) (f : 𝓢(E,ℂ)) :
    ContinuousOn (testedPair K f) (positiveProductTube k) := by
  intro z hz
  obtain ⟨d,R,hd,hR,hB⟩ := local_cutoff_bounds hz
  let C := K.coefficient*(1+R)^K.timeOrder*(1+(k:ℝ)*d⁻¹)^K.timeOrder
  let l : Filter (Fin k → ℂ) := 𝓝[positiveProductTube k] z
  let U (w : Fin k → ℂ) (x : E) := K.value w x * f x
  let D (x : E) := C*((1+‖x‖)^K.spaceOrder*‖f x‖)
  have hD : Integrable D := (weightedSchwartz_integrable K.spaceOrder f).const_mul C
  have hM : ∀ᶠ w in l, AEStronglyMeasurable (U w) volume := by
    filter_upwards [self_mem_nhdsWithin (s:=positiveProductTube k)] with w hw
    exact ((K.value_continuous hw).mul f.continuous).aestronglyMeasurable
  have hBd : ∀ᶠ w in l, ∀ᵐ x ∂(volume : Measure E), ‖U w x‖≤D x := by
    filter_upwards [hB.filter_mono (show l≤𝓝 z from nhdsWithin_le_nhds)] with w hw
    exact Eventually.of_forall fun x => by
      unfold U D
      rw [norm_mul, ←mul_assoc]
      exact mul_le_mul_of_nonneg_right (K.uniform_bound hd hw.2 hw.1 x) (norm_nonneg _)
  have hT : ∀ᵐ x ∂(volume : Measure E), Tendsto (fun w => U w x) l (𝓝 (U z x)) := by
    apply Eventually.of_forall
    intro x
    have hp : Continuous (fun w : Fin k → ℂ => (w,x)) := continuous_id.prodMk continuous_const
    exact ((K.joint_cont.comp hp.continuousOn (fun w hw => ⟨hw,mem_univ x⟩) z hz).mul
      continuousWithinAt_const).tendsto
  exact tendsto_integral_filter_of_dominated_convergence D hM hBd hD hT

theorem testedPair_hol {k : ℕ} (K : Regulator k E) (f : 𝓢(E,ℂ))
    (b : Fin k → ℂ) (v : Fin k → ℝ) :
    DifferentiableOn ℂ (fun z => testedPair K f (rayCutoff b v z)) (rayEnd b v) := by
  intro z hz
  obtain ⟨d,R,hd,hR,hB⟩ := local_cutoff_bounds (show rayCutoff b v z ∈ positiveProductTube k from hz)
  have hB' := (rayCutoff_continuous b v).continuousAt.tendsto.eventually hB
  obtain ⟨r,hr,hrB⟩ := Metric.mem_nhds_iff.mp hB'
  let A := Metric.ball z r
  let C := K.coefficient*(1+R)^K.timeOrder*(1+(k:ℝ)*d⁻¹)^K.timeOrder
  let U (w : ℂ) (x : E) := K.value (rayCutoff b v w) x * f x
  let D (x : E) := C*((1+‖x‖)^K.spaceOrder*‖f x‖)
  have hD : Integrable D := (weightedSchwartz_integrable K.spaceOrder f).const_mul C
  have hMaps : MapsTo (rayCutoff b v) A (positiveProductTube k) :=
    fun w hw i => hd.trans_le ((hrB hw).1 i)
  have hJ : ContinuousOn (fun p : ℂ×E => U p.1 p.2) (A ×ˢ (univ : Set E)) :=
    (K.joint_cont.comp (((rayCutoff_continuous b v).comp continuous_fst).prodMk continuous_snd).continuousOn
      (fun p hp => ⟨hMaps hp.1,hp.2⟩)).mul (f.continuous.comp continuous_snd).continuousOn
  have hH (x : E) : DifferentiableOn ℂ (fun w => U w x) A :=
    ((K.ray_hol x b v).mono hMaps).mul (differentiableOn_const _)
  have hBd (w : ℂ) (hw : w ∈ A) (x : E) : ‖U w x‖ ≤ D x := by
    unfold U D
    rw [norm_mul, ←mul_assoc]
    exact mul_le_mul_of_nonneg_right (K.uniform_bound hd (hrB hw).2 (hrB hw).1 x) (norm_nonneg _)
  have hW := holomorphic_integrated_family_of_local_uniform_bound Metric.isOpen_ball U hJ hH D hD hBd
  exact ((hW z (Metric.mem_ball_self hr)).differentiableAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).differentiableWithinAt

theorem testedPair_imag_advance {k : ℕ} (K : Regulator k E) (f : 𝓢(E,ℂ))
    (b : Fin k → ℂ) (v : Fin k → ℝ) (s : ℝ) :
    testedPair K f (rayCutoff b v (I*(s:ℂ))) =
      ∫ x, K.value b x * f (x-s • K.lift v) := by
  let d := s • K.lift v
  let B (x : E) := K.value b x * f (x-d)
  unfold testedPair
  simp only [K.advance]
  change (∫ x, K.value b (x+d) * f x) = ∫ x, B x
  have e : (fun x => K.value b (x+d)*f x) = fun x => B (x+d) := by
    funext x
    simp only [B,add_sub_cancel_right]
  rw [e]
  exact integral_add_right_eq_self B d

private theorem translated_rapid_weight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : ℝ} (hh : ‖h‖≤1) (w d : E) (m : ℕ) :
    (1+‖w-h • d‖)^(-(m:ℝ)) ≤ (1+‖d‖)^m*(1+‖w‖)^(-(m:ℝ)) := by
  have hL : ‖w‖≤‖w-h • d‖+‖d‖ := by
    calc
      ‖w‖ = ‖(w-h • d)+h • d‖ := by rw [sub_add_cancel]
      _ ≤ ‖w-h • d‖+‖h • d‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_smul]; exact add_le_add_right (mul_le_of_le_one_left (norm_nonneg _) hh) _
  let A := 1+‖w‖
  let B := 1+‖w-h • d‖
  let D := 1+‖d‖
  have hA : 0<A := by dsimp [A]; positivity
  have hB : 0<B := by dsimp [B]; positivity
  have hD : 0<D := by dsimp [D]; positivity
  have hBD : A≤D*B := by
    dsimp [A,B,D]
    nlinarith [mul_nonneg (norm_nonneg d) (norm_nonneg (w-h • d))]
  have hI : B⁻¹≤D*A⁻¹ := by
    rw [←div_eq_mul_inv]
    apply (le_div_iff₀ hA).2
    rw [mul_comm,←div_eq_mul_inv]
    exact (div_le_iff₀ hB).2 hBD
  have hP := pow_le_pow_left₀ (inv_nonneg.mpr hB.le) hI m
  change B^(-(m:ℝ))≤D^m*A^(-(m:ℝ))
  rw [Real.rpow_neg hB.le,Real.rpow_neg hA.le,Real.rpow_natCast,Real.rpow_natCast]
  simpa only [inv_pow,mul_pow] using hP

private theorem schwartz_rapid_constant (g : 𝓢(E,ℂ)) (r : ℕ) :
    ∃ A : ℝ,0≤A ∧ ∀ w,‖g w‖≤A*(1+‖w‖)^(-(r:ℝ)) := by
  let A := (2:ℝ)^r*(SchwartzMap.seminorm ℂ 0 0 g+SchwartzMap.seminorm ℂ r 0 g)
  refine ⟨A,by dsimp [A]; positivity,?_⟩
  intro w
  have h := pow_mul_le_of_le_of_pow_mul_le (k:=0) (l:=r) (norm_nonneg w) (norm_nonneg (g w))
    (SchwartzMap.norm_le_seminorm ℂ g w) (by simpa using SchwartzMap.norm_pow_mul_le_seminorm ℂ g r w)
  simpa only [pow_zero,one_mul,A] using h

abbrev timeGradient (d : E) :
    𝓢(E,ℂ)→L[ℂ]𝓢(E,ℂ) :=
  LineDeriv.lineDerivOpCLM ℂ 𝓢(E,ℂ) d

private theorem shifted_test_deriv (d : E) (f : 𝓢(E,ℂ))
    (w : E) (s : ℝ) :
    HasDerivAt (fun h : ℝ => f (w-h • d))
      (-timeGradient d f (w-s • d)) s := by
  have hS : HasDerivAt (fun h : ℝ => w-h • d) (-d) s := by
    let l : ℝ→E := (fun _ => w)-(fun h => h • d)
    have h₀ : HasDerivAt l (-d) s := by
      simpa only [l,id_eq,one_smul,zero_sub] using
        (hasDerivAt_const s w).sub ((hasDerivAt_id s).smul_const d)
    have he : l=(fun h : ℝ => w-h • d) := by funext h; rfl
    rwa [he] at h₀
  have hf := f.differentiableAt (x:=w-s • d)
  have h := hf.hasFDerivAt.comp_hasDerivAt s hS
  change HasDerivAt ((f : E→ℂ) ∘ fun h : ℝ => w-h • d)
    (-fderiv ℝ (f : E→ℂ) (w-s • d) d) s
  rwa [map_neg] at h

private theorem polyweight_translation_derivative {P : ℕ} {C : ℝ}
    (R : E→ℂ) (hRegCont : Continuous R) (hC : 0≤C)
    (hR : ∀ w, ‖R w‖≤C*(1+‖w‖)^P)
    (d : E) (f : 𝓢(E,ℂ)) :
    HasDerivAt (fun s : ℝ => ∫ w,R w*f (w-s • d))
      (-(∫ w,R w*timeGradient d f w)) 0 := by
  let L := (volume : Measure (E)).integrablePower
  let g := timeGradient d f
  obtain ⟨A,hA,hRapid⟩ := schwartz_rapid_constant g (P+L)
  let B := C*(A*(1+‖d‖)^(P+L))
  let D (w : E) := B*(1+‖w‖)^(-(L:ℝ))
  have hBD : Integrable D := (Measure.integrable_pow_neg_integrablePower
    (volume : Measure (E))).const_mul B
  let U (s : ℝ) (w : E) := R w * f (w-s • d)
  let U' (s : ℝ) (w : E) := R w * (-g (w-s • d))
  have hMeas (s : ℝ) : AEStronglyMeasurable (U s) := by
    have hv : Continuous (fun w : E => w-s • d) := continuous_id.sub continuous_const
    exact (hRegCont.mul (f.continuous.comp hv)).aestronglyMeasurable
  have hMeas' : AEStronglyMeasurable (U' 0) := by
    have hv : Continuous (fun w : E => w-(0:ℝ) • d) := continuous_id.sub continuous_const
    have hneg : Continuous (fun w : E => -g (w-(0:ℝ) • d)) := by
      change Continuous (-(g ∘ fun w : E => w-(0:ℝ) • d))
      exact (g.continuous.comp hv).neg
    have hh : Continuous (U' 0) := hRegCont.mul hneg
    exact hh.aestronglyMeasurable
  have hInt : Integrable (U 0) := by
    simp only [U,zero_smul,sub_zero]
    apply ((weightedSchwartz_integrable P f).const_mul C).mono'
      ((hRegCont.mul f.continuous).aestronglyMeasurable)
    exact Eventually.of_forall (fun w => by
      change ‖R w*f w‖≤C*((1+‖w‖)^P*‖f w‖)
      rw [norm_mul,←mul_assoc]
      exact mul_le_mul_of_nonneg_right (hR w) (norm_nonneg _))
  have hDiff (w : E) (s : ℝ) : HasDerivAt (fun t => U t w) (U' s w) s :=
    (shifted_test_deriv d f w s).const_mul (R w)
  have hBound (w : E) (s : ℝ) (hs : s∈Metric.ball (0:ℝ) 1) : ‖U' s w‖≤D w := by
    have hs' : ‖s‖≤1 := (by simpa only [Metric.mem_ball,dist_zero_right] using hs : ‖s‖<1).le
    have hL := hR w
    have hR := (hRapid (w-s • d)).trans
      (mul_le_mul_of_nonneg_left (translated_rapid_weight hs' w d (P+L)) hA)
    unfold U'
    rw [norm_mul,norm_neg]
    refine (mul_le_mul hL hR (norm_nonneg _) (by positivity)).trans_eq ?_
    dsimp only [D,B]
    have heq : (1+‖w‖)^P*(1+‖w‖)^(-((P+L:ℕ):ℝ))=(1+‖w‖)^(-(L:ℝ)) := by
      rw [←Real.rpow_natCast,←Real.rpow_add (by positivity)]
      congr 1
      push_cast
      ring
    change _*(1+‖w‖)^P*(A*((1+‖d‖)^(P+L)*(1+‖w‖)^(-((P+L:ℕ):ℝ)))) = _
    rw [←heq]
    ring
  obtain ⟨_,h⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=volume)
    (x₀:=(0:ℝ)) (s:=Metric.ball 0 1) (F:=U) (F':=U') (bound:=D) (Metric.ball_mem_nhds _ zero_lt_one)
    (Eventually.of_forall hMeas) hInt hMeas'
    (Eventually.of_forall hBound) hBD (Eventually.of_forall (fun w s _ => hDiff w s))
  simpa only [U,U',g,zero_smul,sub_zero,mul_neg,integral_neg] using h



private theorem testedPair_derivative_at_zero {k : ℕ} (K : Regulator k E)
    (b : Fin k → ℂ) (v : Fin k → ℝ) (hb : b ∈ positiveProductTube k)
    (f : 𝓢(E,ℂ)) :
    HasDerivAt (fun s : ℝ => testedPair K f (rayCutoff b v (s:ℂ)))
      (I*testedPair K (timeGradient (K.lift v) f) b) 0 := by
  let H (q : ℂ) := testedPair K f (rayCutoff b v q)
  let D := deriv H 0
  let g := timeGradient (K.lift v) f
  have hb₀ : 0∈rayEnd b v := by unfold rayEnd; simpa only [mem_preimage,rayCutoff_zero] using hb
  have hD : HasDerivAt H D 0 :=
    ((testedPair_hol K f b v 0 hb₀).differentiableAt
      ((rayEnd_open b v).mem_nhds hb₀)).hasDerivAt
  have hAffine : HasDerivAt (fun q : ℂ => I*q) I 0 := by
    simpa only [id_eq,mul_one] using (hasDerivAt_id (0:ℂ)).const_mul I
  have hD' : HasDerivAt H D (I*0) := by simpa only [mul_zero] using hD
  have hIm : HasDerivAt (fun s : ℝ => H (I*(s:ℂ))) (D*I) 0 :=
    ((hD'.comp (0:ℂ) hAffine).comp_ofReal (z:=(0:ℝ)))
  let C := K.coefficient*(1+‖b‖)^K.timeOrder*(1+∑ i, (b i).re⁻¹)^K.timeOrder
  have hK := K.coefficient_nonneg
  have hs : 0≤∑ i, (b i).re⁻¹ := Finset.sum_nonneg fun i _ => inv_nonneg.mpr (hb i).le
  have hC : 0≤C := by dsimp [C]; positivity
  have hIm' : HasDerivAt (fun s : ℝ => H (I*(s:ℂ))) (-testedPair K g b) 0 := by
    have e : (fun s : ℝ => H (I*(s:ℂ))) =
        fun s => ∫ w, K.value b w*f (w-s • K.lift v) :=
      funext (fun s => testedPair_imag_advance K f b v s)
    rw [e]
    exact polyweight_translation_derivative (K.value b) (K.value_continuous hb) hC
      (K.bound b hb) (K.lift v) f
  have hEq : D=I*testedPair K g b := by
    calc
      D = (D*I)*(-I) := by rw [mul_assoc,mul_neg,I_mul_I,neg_neg,mul_one]
      _ = _ := by rw [hIm.unique hIm']; ring
  exact hEq ▸ hD.comp_ofReal

theorem testedPair_derivative {k : ℕ} (K : Regulator k E) (b : Fin k → ℂ) (v : Fin k → ℝ)
    (f : 𝓢(E,ℂ)) (e : ℝ) (he : rayCutoff b v (e:ℂ) ∈ positiveProductTube k) :
    HasDerivAt (fun s : ℝ => testedPair K f (rayCutoff b v (s:ℂ)))
      (I*testedPair K (timeGradient (K.lift v) f) (rayCutoff b v (e:ℂ))) e := by
  let B := rayCutoff b v (e:ℂ)
  let D := I*testedPair K (timeGradient (K.lift v) f) B
  let L (s : ℝ) := s-e
  have hL : HasDerivAt L 1 e := (hasDerivAt_id e).sub_const e
  have hB : HasDerivAt (fun t : ℝ => testedPair K f (rayCutoff B v (t:ℂ))) D (L e) := by
    simpa only [L,sub_self] using testedPair_derivative_at_zero K B v he f
  have h := hB.scomp e hL
  have hZ (s : ℝ) : rayCutoff B v ((s-e:ℝ):ℂ)=rayCutoff b v (s:ℂ) := by
    unfold B
    rw [rayCutoff_add,←Complex.ofReal_add,show e+(s-e)=s by ring]
  simpa only [Function.comp_def,L,one_smul,hZ] using h

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube
