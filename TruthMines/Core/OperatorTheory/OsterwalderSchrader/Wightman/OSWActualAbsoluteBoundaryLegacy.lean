import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerOSII
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Topology.Hom.ContinuousEval

noncomputable section
open Set Filter MeasureTheory Complex
open scoped Topology Interval

namespace OSWIntegratedWickFamily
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
theorem holomorphic_integrated_family_of_local_uniform_bound {A : Set ℂ} (hA : IsOpen A)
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

#print axioms holomorphic_integrated_family_of_local_uniform_bound
end OSWIntegratedWickFamily

noncomputable section
open Set Filter MeasureTheory Complex
open scoped Topology BigOperators SchwartzMap
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
namespace OSWActualTemporalBoundary

abbrev RelativeVariables (k : ℕ) := (Fin k→ℝ)×(Fin k→SpatialGap)

def diagonalTimeRegulator {k : ℕ} (e : ℝ) (t : Fin k→ℝ) : Fin k→ℂ :=
  fun j => (e:ℂ)+I*(t j:ℂ)

private theorem diagonalTimeRegulator_positive {k : ℕ} {e : ℝ} (he : 0<e) (t : Fin k→ℝ) :
    diagonalTimeRegulator e t∈positiveProductTube k := by
  intro i
  simpa [diagonalTimeRegulator,Complex.mul_re] using he

def regularizedTimeValue {F : ScalarFamily} (K : TemperedSchwingerTimeTube F) {k : ℕ}
    (e : ℝ) (w : RelativeVariables k) : ℂ :=
  K.eval k (diagonalTimeRegulator e w.1) w.2

theorem regularizedTimeValue_continuous {F : ScalarFamily} (K : TemperedSchwingerTimeTube F) {k : ℕ}
    {e : ℝ} (he : 0<e) : Continuous (regularizedTimeValue K (k:=k) e) := by
  let J : RelativeVariables k→(Fin k→ℂ)×(Fin k→SpatialGap) :=
    fun w => (diagonalTimeRegulator e w.1,w.2)
  have hT : Continuous (fun t : Fin k→ℝ => diagonalTimeRegulator e t) := by
    apply continuous_pi
    intro i
    unfold diagonalTimeRegulator
    exact continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply i)))
  have hJ : Continuous J := (hT.comp continuous_fst).prodMk continuous_snd
  rw [←continuousOn_univ]
  exact (K.joint_cont k).comp hJ.continuousOn (fun w _ =>
    ⟨diagonalTimeRegulator_positive he w.1,mem_univ _⟩)

private theorem regulator_timeWeight_bound {k : ℕ} {e : ℝ} (he : e∈Ioc (0:ℝ) 1)
    (w : RelativeVariables k) :
    let z := diagonalTimeRegulator e w.1
    (1+‖w.2‖)*(1+∑ i,‖z i‖)*(1+∑ i,(z i).re⁻¹) ≤
      e⁻¹*((1+(k:ℝ))^2*(1+‖w‖)^2) := by
  let z := diagonalTimeRegulator e w.1
  have hF : ‖w.1‖≤‖w‖ := norm_fst_le w
  have hS : ‖w.2‖≤‖w‖ := norm_snd_le w
  have hZ (i : Fin k) : ‖z i‖≤1+‖w‖ := by
    change ‖(e:ℂ)+I*(w.1 i:ℂ)‖≤_
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos he.1]
    have hP : ‖w.1 i‖≤‖w‖ := (norm_le_pi_norm w.1 i).trans hF
    have hN : |w.1 i|≤‖w‖ := by simpa only [Real.norm_eq_abs] using hP
    linarith [he.2]
  have ht : 1+∑ i,‖z i‖ ≤ (1+(k:ℝ))*(1+‖w‖) := by
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hZ i)
    simp only [Finset.sum_const,Finset.card_fin,nsmul_eq_mul] at h
    linarith [norm_nonneg w]
  have hRe (i : Fin k) : (z i).re=e := by simp [z,diagonalTimeRegulator,Complex.mul_re]
  have hInv : 1+∑ i,(z i).re⁻¹≤(1+(k:ℝ))*e⁻¹ := by
    simp only [hRe,Finset.sum_const,Finset.card_fin,nsmul_eq_mul]
    have hIe : 1≤e⁻¹ := (one_le_inv₀ he.1).mpr he.2
    linarith
  change (1+‖w.2‖)*(1+∑ i,‖z i‖)*(1+∑ i,(z i).re⁻¹) ≤ _
  have heInv : 0≤e⁻¹ := inv_nonneg.mpr he.1.le
  have hsum : 0≤1+∑ i,(z i).re⁻¹ := by simp only [hRe]; positivity
  calc
    _ ≤ (1+‖w‖)*((1+(k:ℝ))*(1+‖w‖))*((1+(k:ℝ))*e⁻¹) :=
      mul_le_mul (mul_le_mul (add_le_add_right hS _) ht (by positivity) (by positivity))
        hInv hsum (by positivity)
    _ = _ := by ring

/-- The literal (4.6) time tube yields the uniform growth required
by the tested distributional boundary, with no assumption of
pointwise convergence at complex edge times. -/
theorem actualSchwinger_diagonalRegulator_growth {F : ScalarFamily}
    (K : TemperedSchwingerTimeTube F) :
    ∃ (M : ℕ) (C : ℕ→ℝ), 0<M ∧ (∀ k,0<C k) ∧
      ∀ (k : ℕ) (e : ℝ), e∈Ioc (0:ℝ) 1 → ∀ w : RelativeVariables k,
        ‖regularizedTimeValue K e w‖≤C k*(e⁻¹)^(M*k)*(1+‖w‖)^(2*M*k) := by
  obtain ⟨M,A,B,hM,hA,hB,h⟩ := K.linear_tube_growth
  let C (k : ℕ) : ℝ := A*Real.exp (B*(k:ℝ)^2)*(1+(k:ℝ))^(2*M*k)
  refine ⟨M,C,hM,(fun k => by dsimp [C]; positivity),?_⟩
  intro k e he w
  let z := diagonalTimeRegulator e w.1
  have hz : z∈positiveProductTube k := diagonalTimeRegulator_positive he.1 w.1
  have hC : 0≤A*Real.exp (B*(k:ℝ)^2) := by positivity
  have h₀ : 0≤(1+‖w.2‖)*(1+∑ i,‖z i‖)*(1+∑ i,(z i).re⁻¹) := by
    have hRe (i : Fin k) : (z i).re=e := by simp [z,diagonalTimeRegulator,Complex.mul_re]
    simp only [hRe]
    have hE := he.1
    positivity
  calc
    ‖regularizedTimeValue K e w‖ ≤ _ := h k z hz w.2
    _ ≤ (A*Real.exp (B*(k:ℝ)^2))*(e⁻¹*((1+(k:ℝ))^2*(1+‖w‖)^2))^(M*k) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ (regulator_timeWeight_bound he w) _) hC
    _ = _ := by
      dsimp [C]
      rw [mul_pow,mul_pow,←pow_mul,←pow_mul,show 2*(M*k)=2*M*k by ring]
      ring

private theorem relativeVolume_haar (k : ℕ) :
    (volume : Measure (RelativeVariables k)).IsAddHaarMeasure := by
  letI : (volume : Measure (Fin k→ℝ)).IsAddHaarMeasure := isAddHaarMeasure_volume_pi _
  letI : (volume : Measure SpatialGap).IsAddHaarMeasure := by
    rw [←(EuclideanSpace.basisFun (Fin 3) ℝ).addHaar_eq_volume]
    infer_instance
  letI : (volume : Measure (Fin k→SpatialGap)).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure _
  rw [Measure.volume_eq_prod]
  exact { toIsFiniteMeasureOnCompacts := inferInstance
          toIsAddLeftInvariant := inferInstance
          toIsOpenPosMeasure := inferInstance }

private theorem Schwartz_integrable_polyweight (k p : ℕ)
    (f : 𝓢(RelativeVariables k,ℂ)) :
    Integrable (fun w => (1+‖w‖)^p*‖f w‖) := by
  letI : (volume : Measure (RelativeVariables k)).IsAddHaarMeasure := relativeVolume_haar k
  have hi : Integrable (fun w => ‖w‖^p*‖f w‖) := f.integrable_pow_mul volume p
  have hf : Integrable (fun w => ‖f w‖) := (f.integrable (μ:=volume)).norm
  have hl : Integrable (fun w => (2:ℝ)^(p-1)*(‖f w‖+‖w‖^p*‖f w‖)) :=
    (hf.add hi).const_mul _
  apply hl.mono' ((continuous_const.add continuous_norm).pow p |>.mul f.continuous.norm).aestronglyMeasurable
  apply Eventually.of_forall
  intro w
  change ‖(1+‖w‖)^p*‖f w‖‖≤_
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have hb := mul_le_mul_of_nonneg_right (add_pow_le zero_le_one (norm_nonneg w) p) (norm_nonneg (f w))
  simp only [one_pow] at hb
  exact hb.trans_eq (by ring)

theorem actualSchwinger_regulator_Schwartz_pairing_integrable {F : ScalarFamily}
    (K : TemperedSchwingerTimeTube F) (k : ℕ) {e : ℝ} (he : e∈Ioc (0:ℝ) 1)
    (f : 𝓢(RelativeVariables k,ℂ)) :
    Integrable (fun w => regularizedTimeValue K e w*f w) := by
  obtain ⟨M,C,_,hC,hG⟩ := actualSchwinger_diagonalRegulator_growth K
  apply ((Schwartz_integrable_polyweight k (2*M*k) f).const_mul (C k*e⁻¹^(M*k))).mono'
      (((regularizedTimeValue_continuous K he.1).mul f.continuous).aestronglyMeasurable)
  apply Eventually.of_forall
  intro w
  change ‖regularizedTimeValue K e w*f w‖≤_
  rw [norm_mul,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (hG k e he w) (norm_nonneg _)

#print axioms actualSchwinger_diagonalRegulator_growth
#print axioms actualSchwinger_regulator_Schwartz_pairing_integrable
end OSWActualTemporalBoundary
noncomputable section
open Set Filter MeasureTheory Complex
open scoped Topology BigOperators SchwartzMap
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
namespace OSWActualTemporalBoundary

def complexTimeRegulator {k : ℕ} (q : ℂ) (t : Fin k→ℝ) : Fin k→ℂ :=
  fun i => q+I*(t i:ℂ)

def rightHalfPlane : Set ℂ := {q | 0<q.re}

private theorem complexRegulated_mem {k : ℕ} {q : ℂ} (hq : q∈rightHalfPlane) (t : Fin k→ℝ) :
    complexTimeRegulator q t∈positiveProductTube k := by
  intro i
  simpa [complexTimeRegulator,Complex.mul_re,rightHalfPlane] using hq

private theorem complexRegulated_map_continuous (k : ℕ) :
    Continuous (fun w : ℂ×RelativeVariables k => (complexTimeRegulator w.1 w.2.1,w.2.2)) := by
  apply Continuous.prodMk _ (continuous_snd.comp continuous_snd)
  apply continuous_pi
  intro i
  unfold complexTimeRegulator
  exact continuous_fst.add (continuous_const.mul
    (Complex.continuous_ofReal.comp ((continuous_apply i).comp (continuous_fst.comp continuous_snd))))

def complexRegulatedValue {F : ScalarFamily} (K : TemperedSchwingerTimeTube F)
    {k : ℕ} (q : ℂ) (w : RelativeVariables k) : ℂ :=
  K.eval k (complexTimeRegulator q w.1) w.2

theorem complexRegulated_joint_cont {F : ScalarFamily} (K : TemperedSchwingerTimeTube F) (k : ℕ) :
    ContinuousOn (fun w : ℂ×RelativeVariables k => complexRegulatedValue K w.1 w.2)
      (rightHalfPlane×ˢ (univ : Set (RelativeVariables k))) :=
  (K.joint_cont k).comp (complexRegulated_map_continuous k).continuousOn
    (fun w hw => ⟨complexRegulated_mem hw.1 w.2.1,mem_univ _⟩)

theorem complexRegulated_hol {F : ScalarFamily} (K : TemperedSchwingerTimeTube F)
    {k : ℕ} (w : RelativeVariables k) :
    DifferentiableOn ℂ (fun q => complexRegulatedValue K q w) rightHalfPlane := by
  have hd : Differentiable ℂ (fun q => complexTimeRegulator q w.1) := by
    apply differentiable_pi.mpr
    intro i
    unfold complexTimeRegulator
    exact differentiable_id.add (differentiable_const _)
  exact (K.time_hol k w.2).comp hd.differentiableOn (fun q hq => complexRegulated_mem hq w.1)

private theorem complexRegulated_compact_bounds {k : ℕ} {R d : ℝ} (hR : 0≤R) (hd : 0<d)
    {q : ℂ} (hq : d≤q.re) (hQ : ‖q‖≤R) (w : RelativeVariables k) :
    let z := complexTimeRegulator q w.1
    (1+‖w.2‖)*(1+∑ i,‖z i‖)*(1+∑ i,(z i).re⁻¹) ≤
      ((1+(k:ℝ)*(R+1))*(1+(k:ℝ)*d⁻¹))*(1+‖w‖)^2 := by
  let z := complexTimeRegulator q w.1
  have hF : ‖w.1‖≤‖w‖ := norm_fst_le w
  have hS : ‖w.2‖≤‖w‖ := norm_snd_le w
  have hZ (i : Fin k) : ‖z i‖≤R+‖w‖ := by
    change ‖q+I*(w.1 i:ℂ)‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real]
    exact add_le_add hQ ((norm_le_pi_norm w.1 i).trans hF)
  have ht' : 1+∑ i,‖z i‖≤1+(k:ℝ)*(R+‖w‖) := by
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hZ i)
    simpa only [Finset.sum_const,Finset.card_fin,nsmul_eq_mul,add_le_add_iff_left] using h
  have ht : 1+∑ i,‖z i‖ ≤ (1+(k:ℝ)*(R+1))*(1+‖w‖) := by
    refine ht'.trans ?_
    nlinarith [norm_nonneg w,(Nat.cast_nonneg k : 0≤(k:ℝ)),mul_nonneg (Nat.cast_nonneg k : 0≤(k:ℝ)) (norm_nonneg w),
      mul_nonneg (mul_nonneg (Nat.cast_nonneg k : 0≤(k:ℝ)) hR) (norm_nonneg w)]
  have hRe (i : Fin k) : (z i).re=q.re := by simp [z,complexTimeRegulator,Complex.mul_re]
  have hInv : 1+∑ i,(z i).re⁻¹≤1+(k:ℝ)*d⁻¹ := by
    simp only [hRe,Finset.sum_const,Finset.card_fin,nsmul_eq_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (inv_anti₀ hd hq) (Nat.cast_nonneg _)) _
  have hp : 0<q.re := hd.trans_le hq
  have hsum : 0≤1+∑ i,(z i).re⁻¹ := by simp only [hRe]; positivity
  change (1+‖w.2‖)*(1+∑ i,‖z i‖)*(1+∑ i,(z i).re⁻¹) ≤ _
  calc
    _ ≤ (1+‖w‖)*((1+(k:ℝ)*(R+1))*(1+‖w‖))*(1+(k:ℝ)*d⁻¹) :=
      mul_le_mul (mul_le_mul (add_le_add_right hS _) ht (by positivity) (by positivity))
        hInv hsum (by positivity)
    _ = _ := by ring

def WickTestedPairing {F : ScalarFamily} (K : TemperedSchwingerTimeTube F) {k : ℕ}
    (f : 𝓢(RelativeVariables k,ℂ)) (q : ℂ) : ℂ :=
  ∫ w, complexRegulatedValue K q w*f w

/-- The actual regulated Schwinger integral is holomorphic in the
single complex time advance, using its (4.6) growth and no
differentiation assumption in the untouched spatial variables. -/
theorem WickTestedPairing_hol {F : ScalarFamily} (K : TemperedSchwingerTimeTube F) {k : ℕ}
    (f : 𝓢(RelativeVariables k,ℂ)) :
    DifferentiableOn ℂ (WickTestedPairing K f) rightHalfPlane := by
  have hO : IsOpen rightHalfPlane := isOpen_lt continuous_const Complex.continuous_re
  obtain ⟨M,C,B,hM,hC,hB,hT⟩ := K.linear_tube_growth
  intro q hq
  let d := q.re/2
  let A := Metric.ball q d
  let R := ‖q‖+d
  have hd : 0<d := div_pos hq (by norm_num)
  have hRq : 0≤R := by dsimp [R]; positivity
  have hA (z : ℂ) (hz : z∈A) : d≤z.re ∧ ‖z‖≤R := by
    have hh : ‖z-q‖<d := by simpa only [A,Metric.mem_ball,dist_eq_norm] using hz
    constructor
    · have hb := (abs_re_le_norm (z-q)).trans hh.le
      rw [Complex.sub_re] at hb
      dsimp [d] at *
      linarith [(abs_le.mp hb).1]
    · calc
        ‖z‖ = ‖(z-q)+q‖ := by rw [sub_add_cancel]
        _ ≤ ‖z-q‖+‖q‖ := norm_add_le _ _
        _ ≤ R := by dsimp [R]; linarith
  have Asub : A⊆rightHalfPlane := fun z hz => hd.trans_le (hA z hz).1
  let D := ((1+(k:ℝ)*(R+1))*(1+(k:ℝ)*d⁻¹))
  let B₀ := C*Real.exp (B*(k:ℝ)^2)*D^(M*k)
  have hD : 0≤D := by dsimp [D]; positivity
  let G (w : RelativeVariables k) := B₀*((1+‖w‖)^(2*M*k)*‖f w‖)
  have hG : Integrable G := (Schwartz_integrable_polyweight k (2*M*k) f).const_mul B₀
  let Y (z : ℂ) (w : RelativeVariables k) := complexRegulatedValue K z w*f w
  have hQ (z : ℂ) (hz : z∈A) (w : RelativeVariables k) : ‖Y z w‖≤G w := by
    let z' := complexTimeRegulator z w.1
    have hz' : z'∈positiveProductTube k := complexRegulated_mem (Asub hz) w.1
    have hZ (i : Fin k) : (z' i).re=z.re := by simp [z',complexTimeRegulator,Complex.mul_re]
    have hp : 0<z.re := Asub hz
    have hPos : 0≤(1+‖w.2‖)*(1+∑ i,‖z' i‖)*(1+∑ i,(z' i).re⁻¹) := by
      simp only [hZ]
      positivity
    have h1 := complexRegulated_compact_bounds hRq hd (hA z hz).1 (hA z hz).2 w
    have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hPos h1 (M*k))
      (show 0≤C*Real.exp (B*(k:ℝ)^2) by positivity)
    have h3 : ‖complexRegulatedValue K z w‖≤B₀*(1+‖w‖)^(2*M*k) := by
      refine ((hT k z' hz' w.2).trans h2).trans_eq ?_
      dsimp [B₀,D]
      rw [mul_pow,←pow_mul,show 2*(M*k)=2*M*k by ring]
      ring
    unfold Y G
    rw [norm_mul,←mul_assoc]
    exact mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
  have hJ : ContinuousOn (fun w : ℂ×RelativeVariables k => Y w.1 w.2)
      (A×ˢ (univ : Set (RelativeVariables k))) :=
    ((complexRegulated_joint_cont K k).mono (Set.prod_mono Asub (Subset.refl _))).mul
      (f.continuous.comp continuous_snd).continuousOn
  have hH (w : RelativeVariables k) : DifferentiableOn ℂ (fun z => Y z w) A :=
    ((complexRegulated_hol K w).mono Asub).mul (differentiableOn_const _)
  have hW := OSWIntegratedWickFamily.holomorphic_integrated_family_of_local_uniform_bound
    Metric.isOpen_ball Y hJ hH G hG hQ
  have hq' : q∈A := Metric.mem_ball_self hd
  have hZ := (hW q hq').differentiableAt (Metric.isOpen_ball.mem_nhds hq')
  exact hZ.differentiableWithinAt

#print axioms WickTestedPairing_hol
end OSWActualTemporalBoundary
noncomputable section
open Set Filter MeasureTheory Complex
open scoped Topology BigOperators SchwartzMap
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
namespace OSWActualTemporalBoundary

def allTimeDirection (k : ℕ) : RelativeVariables k := (fun _ => 1,0)

private theorem commonRegulator_imag_advance {F : ScalarFamily} (K : TemperedSchwingerTimeTube F)
    {k : ℕ} (q : ℂ) (s : ℝ) (w : RelativeVariables k) :
    complexRegulatedValue K (q+I*(s:ℂ)) w =
      complexRegulatedValue K q (w+s • allTimeDirection k) := by
  unfold complexRegulatedValue
  have hS : (w+s • allTimeDirection k).2=w.2 := by
    simp [allTimeDirection]
  rw [hS]
  congr 1
  funext i
  change q+I*(s:ℂ)+I*(w.1 i:ℂ)=q+I*(((w+s • allTimeDirection k).1 i:ℝ):ℂ)
  have hT : (w+s • allTimeDirection k).1 i=w.1 i+s := by
    simp [allTimeDirection]
  rw [hT,Complex.ofReal_add]
  ring

/-- Imaginary advance of the actual common-cutoff pairing is real
translation of the full Schwartz test in all relative time
coordinates; the exact canonical product Lebesgue measure is used. -/
theorem WickTestedPairing_imag_advance {F : ScalarFamily}
    (K : TemperedSchwingerTimeTube F) {k : ℕ} (f : 𝓢(RelativeVariables k,ℂ))
    (q : ℂ) (s : ℝ) :
    WickTestedPairing K f (q+I*(s:ℂ)) =
      WickTestedPairing K (f.compSubConstCLM ℂ (s • allTimeDirection k)) q := by
  letI : (volume : Measure (RelativeVariables k)).IsAddHaarMeasure := relativeVolume_haar k
  let v := s • allTimeDirection k
  let B (w : RelativeVariables k) := complexRegulatedValue K q w*f (w-v)
  unfold WickTestedPairing
  simp only [commonRegulator_imag_advance,SchwartzMap.compSubConstCLM_apply]
  change (∫ w, complexRegulatedValue K q (w+v)*f w) = ∫ w,B w
  have h : (fun w => complexRegulatedValue K q (w+v)*f w) = fun w => B (w+v) := by
    funext w
    simp only [B,add_sub_cancel_right]
  rw [h]
  exact integral_add_right_eq_self B v

#print axioms WickTestedPairing_imag_advance
end OSWActualTemporalBoundary

noncomputable section
open Set Filter MeasureTheory Complex
open scoped Topology BigOperators SchwartzMap
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
namespace OSWActualTemporalBoundary

def allTimeDerivCLM (k : ℕ) : 𝓢(RelativeVariables k,ℂ)→L[ℂ]𝓢(RelativeVariables k,ℂ) :=
  (SchwartzMap.evalCLM ℂ (RelativeVariables k) ℂ (allTimeDirection k)).comp
    (SchwartzMap.fderivCLM ℂ (RelativeVariables k) ℂ)

private theorem shifted_test_deriv {k : ℕ} (f : 𝓢(RelativeVariables k,ℂ))
    (w : RelativeVariables k) (s : ℝ) :
    HasDerivAt (fun h : ℝ => f (w-h • allTimeDirection k))
      (-allTimeDerivCLM k f (w-s • allTimeDirection k)) s := by
  have hS : HasDerivAt (fun h : ℝ => w-h • allTimeDirection k) (-allTimeDirection k) s := by
    let l : ℝ→RelativeVariables k := (fun _ => w)-(fun h => h • allTimeDirection k)
    have h₀ : HasDerivAt l (-allTimeDirection k) s := by
      simpa only [l,id_eq,one_smul,zero_sub] using
        (hasDerivAt_const s w).sub ((hasDerivAt_id s).smul_const (allTimeDirection k))
    have he : l=(fun h : ℝ => w-h • allTimeDirection k) := by funext h; rfl
    rwa [he] at h₀
  have hf := f.differentiableAt (x:=w-s • allTimeDirection k)
  have h := hf.hasFDerivAt.comp_hasDerivAt s hS
  change HasDerivAt ((f : RelativeVariables k→ℂ) ∘ fun h : ℝ => w-h • allTimeDirection k)
    (-fderiv ℝ (f : RelativeVariables k→ℂ) (w-s • allTimeDirection k) (allTimeDirection k)) s
  rwa [map_neg] at h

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

private theorem Schwartz_rapid_constant {k : ℕ} (g : 𝓢(RelativeVariables k,ℂ)) (r : ℕ) :
    ∃ A : ℝ,0≤A ∧ ∀ w,‖g w‖≤A*(1+‖w‖)^(-(r:ℝ)) := by
  let A := (2:ℝ)^r*(SchwartzMap.seminorm ℂ 0 0 g+SchwartzMap.seminorm ℂ r 0 g)
  refine ⟨A,by dsimp [A]; positivity,?_⟩
  intro w
  have h := pow_mul_le_of_le_of_pow_mul_le (k:=0) (l:=r) (norm_nonneg w) (norm_nonneg (g w))
    (SchwartzMap.norm_le_seminorm ℂ g w) (by simpa using SchwartzMap.norm_pow_mul_le_seminorm ℂ g r w)
  simpa only [pow_zero,one_mul,A] using h

/-- Differentiate the actual regularized Schwartz pairing in
the imaginary advance by transferring the derivative to the
test translation. The domination uses the true (4.6) bound
and a Schwartz seminorm, so it also covers nonseparated tests. -/
theorem WickTestedPairing_imag_derivative {F : ScalarFamily}
    (K : TemperedSchwingerTimeTube F) (k : ℕ) (f : 𝓢(RelativeVariables k,ℂ))
    {e : ℝ} (he : e∈Ioc (0:ℝ) 1) :
    HasDerivAt (fun s : ℝ => WickTestedPairing K f ((e:ℂ)+I*(s:ℂ)))
      (-WickTestedPairing K (allTimeDerivCLM k f) (e:ℂ)) 0 := by
  letI : (volume : Measure (RelativeVariables k)).IsAddHaarMeasure := relativeVolume_haar k
  obtain ⟨M,C,_,hC,hG⟩ := actualSchwinger_diagonalRegulator_growth K
  let P := 2*M*k
  let L := (volume : Measure (RelativeVariables k)).integrablePower
  let g := allTimeDerivCLM k f
  let d := allTimeDirection k
  obtain ⟨A,hA,hRapid⟩ := Schwartz_rapid_constant g (P+L)
  let B := (C k*(e⁻¹)^(M*k))*(A*(1+‖d‖)^(P+L))
  let D (w : RelativeVariables k) := B*(1+‖w‖)^(-(L:ℝ))
  have hBD : Integrable D := (Measure.integrable_pow_neg_integrablePower
    (volume : Measure (RelativeVariables k))).const_mul B
  let U (s : ℝ) (w : RelativeVariables k) := regularizedTimeValue K e w * f (w-s • d)
  let U' (s : ℝ) (w : RelativeVariables k) := regularizedTimeValue K e w * (-g (w-s • d))
  have hRegCont := regularizedTimeValue_continuous K (k:=k) he.1
  have hMeas (s : ℝ) : AEStronglyMeasurable (U s) := by
    have hv : Continuous (fun w : RelativeVariables k => w-s • d) := continuous_id.sub continuous_const
    exact (hRegCont.mul (f.continuous.comp hv)).aestronglyMeasurable
  have hMeas' : AEStronglyMeasurable (U' 0) := by
    have hv : Continuous (fun w : RelativeVariables k => w-(0:ℝ) • d) := continuous_id.sub continuous_const
    have hneg : Continuous (fun w : RelativeVariables k => -g (w-(0:ℝ) • d)) := by
      change Continuous (-(g ∘ fun w : RelativeVariables k => w-(0:ℝ) • d))
      exact (g.continuous.comp hv).neg
    have hh : Continuous (U' 0) := hRegCont.mul hneg
    exact hh.aestronglyMeasurable
  have hInt : Integrable (U 0) := by
    simpa only [U,zero_smul,sub_zero] using actualSchwinger_regulator_Schwartz_pairing_integrable K k he f
  have hDiff (w : RelativeVariables k) (s : ℝ) : HasDerivAt (fun t => U t w) (U' s w) s :=
    (shifted_test_deriv f w s).const_mul (regularizedTimeValue K e w)
  have hBound (w : RelativeVariables k) (s : ℝ) (hs : s∈Metric.ball (0:ℝ) 1) : ‖U' s w‖≤D w := by
    have hs' : ‖s‖≤1 := (by simpa only [Metric.mem_ball,dist_zero_right] using hs : ‖s‖<1).le
    have hE := he.1
    have hL := hG k e he w
    have hR := (hRapid (w-s • d)).trans
      (mul_le_mul_of_nonneg_left (translated_rapid_weight hs' w d (P+L)) hA)
    unfold U'
    rw [norm_mul,norm_neg]
    have hCk : 0<C k := hC k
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
  have hApply : (fun s : ℝ => WickTestedPairing K f ((e:ℂ)+I*(s:ℂ))) = fun s => ∫ w,U s w := by
    funext s
    rw [WickTestedPairing_imag_advance]
    rfl
  have hD : (∫ w,U' 0 w) = -WickTestedPairing K g (e:ℂ) := by
    unfold U' WickTestedPairing
    simp only [zero_smul,sub_zero,mul_neg,integral_neg]
    rfl
  rwa [hApply,←hD]

/-- Cauchy–Riemann plus the exact translation identity moves the
real cutoff derivative onto the same time-gradient Schwartz test. -/
theorem WickTestedPairing_real_derivative {F : ScalarFamily}
    (K : TemperedSchwingerTimeTube F) (k : ℕ) (f : 𝓢(RelativeVariables k,ℂ))
    {e : ℝ} (he : e∈Ioc (0:ℝ) 1) :
    HasDerivAt (fun s : ℝ => WickTestedPairing K f (s:ℂ))
      (I*WickTestedPairing K (allTimeDerivCLM k f) (e:ℂ)) e := by
  let D := deriv (WickTestedPairing K f) (e:ℂ)
  let g := allTimeDerivCLM k f
  have ho : IsOpen rightHalfPlane := isOpen_lt continuous_const Complex.continuous_re
  have he' : (e:ℂ)∈rightHalfPlane := he.1
  have hD : HasDerivAt (WickTestedPairing K f) D (e:ℂ) :=
    (((WickTestedPairing_hol K f) _ he').differentiableAt (ho.mem_nhds he')).hasDerivAt
  let E (z : ℂ) := (e:ℂ)+I*z
  have hAffine : HasDerivAt E I 0 := by
    simpa only [E,id_eq,mul_one] using ((hasDerivAt_id (0:ℂ)).const_mul I).const_add (e:ℂ)
  have hD' : HasDerivAt (WickTestedPairing K f) D (E 0) := by simpa [E] using hD
  have hIm : HasDerivAt (fun s : ℝ => WickTestedPairing K f ((e:ℂ)+I*(s:ℂ))) (D*I) 0 := by
    have h := (hD'.comp (0:ℂ) hAffine)
    exact h.comp_ofReal (z:=(0:ℝ))
  have h := hIm.unique (WickTestedPairing_imag_derivative K k f he)
  have hE : D=I*WickTestedPairing K g (e:ℂ) := by
    calc
      D = (D*I)*(-I) := by rw [mul_assoc,mul_neg,I_mul_I,neg_neg,mul_one]
      _ = _ := by rw [h]; unfold g; ring
  exact hE ▸ hD.comp_ofReal

#print axioms WickTestedPairing_imag_derivative
#print axioms WickTestedPairing_real_derivative
end OSWActualTemporalBoundary

noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators Interval
namespace OSWPolynomialBoundary

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

def taylorRay (e t : ℝ) : ℝ := 1+t*(e-1)

private theorem taylorRay_pos {e t : ℝ} (he : 0<e) (ht : t∈Icc (0:ℝ) 1) :
    0<taylorRay e t := by
  unfold taylorRay
  rcases eq_or_lt_of_le ht.2 with rfl|ht'
  · simp [he]
  · nlinarith [mul_nonneg ht.1 he.le]

private theorem taylorRay_le_one {e t : ℝ} (he : e≤1) (ht : 0≤t) :
    taylorRay e t ≤ 1 := by
  unfold taylorRay
  nlinarith [mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.mpr he)]

def rayRemainder (f : ℝ→H) (p : ℕ) (e t : ℝ) : H :=
  ((1-t)^p) • iteratedFDeriv ℝ (p+1) f (taylorRay e t) (fun _ => e-1)

def rayTaylorPolynomial (f : ℝ→H) (p : ℕ) (e : ℝ) : H :=
  ∑ j ∈ Finset.range (p+1), (j.factorial:ℝ)⁻¹ • iteratedFDeriv ℝ j f 1 (fun _ => e-1)

private theorem remainderContinuous_in_t {f : ℝ→H} {p : ℕ}
    (hF : ∀ s>0,ContDiffAt ℝ (p+1:ℕ) f s) {e : ℝ} (he : 0<e) :
    ContinuousOn (rayRemainder f p e) (Icc (0:ℝ) 1) := by
  intro t ht
  have hT : Continuous (taylorRay e) := by unfold taylorRay; fun_prop
  have hd : ContinuousAt (iteratedFDeriv ℝ (p+1) f) (taylorRay e t) :=
    ((hF (taylorRay e t) (taylorRay_pos he ht)).iteratedFDeriv_right (i:=p+1) (m:=0) (by simp)).continuousAt
  have hS : ContinuousAt (fun t : ℝ => (1-t)^p) t := by fun_prop
  have hC := hS.smul ((hd.comp hT.continuousAt).eval_const (fun _ => e-1))
  exact hC.continuousWithinAt

private theorem remainderContinuous_in_cutoff {f : ℝ→H} {p : ℕ}
    (hF : ∀ s>0,ContDiffAt ℝ (p+1:ℕ) f s)
    {t : ℝ} (ht : t<1) : ContinuousAt (fun e => rayRemainder f p e t) 0 := by
  have hp : 0<taylorRay 0 t := by unfold taylorRay; linarith
  have hd : ContinuousAt (iteratedFDeriv ℝ (p+1) f) (taylorRay 0 t) :=
    ((hF _ hp).iteratedFDeriv_right (i:=p+1) (m:=0) (by simp)).continuousAt
  have hT : Continuous (fun e : ℝ => taylorRay e t) := by unfold taylorRay; fun_prop
  have hd' : Continuous (fun e : ℝ => fun _ : Fin (p+1) => e-1) :=
    continuous_pi fun _ => continuous_id.sub continuous_const
  have hD : ContinuousAt (fun e => iteratedFDeriv ℝ (p+1) f (taylorRay e t)) (0:ℝ) :=
    hd.comp_of_eq (f:=fun e => taylorRay e t) (x:=0) hT.continuousAt rfl
  exact continuousAt_const.smul (hD.eval hd'.continuousAt)

private theorem rayRemainder_bound {f : ℝ→H} {p : ℕ} {C : ℝ} (hC : 0≤C)
    (hf : ∀ s∈Ioc (0:ℝ) 1,‖iteratedFDeriv ℝ (p+1) f s‖≤C*(s⁻¹)^p)
    {e t : ℝ} (he : e∈Ioc (0:ℝ) 1) (ht : t∈Icc (0:ℝ) 1) :
    ‖rayRemainder f p e t‖≤C := by
  let s := taylorRay e t
  have hs : s∈Ioc (0:ℝ) 1 := ⟨taylorRay_pos he.1 ht,taylorRay_le_one he.2 ht.1⟩
  have hb : 0≤1-t := sub_nonneg.mpr ht.2
  have hts : 1-t≤s := by
    dsimp [s,taylorRay]
    nlinarith [mul_nonneg ht.1 he.1.le]
  have hDir : ‖e-1‖≤1 := by rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith [he.1],by linarith [he.2]⟩
  have hPow : (∏ _i : Fin (p+1),‖e-1‖)≤1 := by
    rw [Finset.prod_const,Finset.card_fin]
    exact pow_le_one₀ (norm_nonneg _) hDir
  have hh := (iteratedFDeriv ℝ (p+1) f s).le_opNorm (fun _ => e-1)
  have h₁ : ‖iteratedFDeriv ℝ (p+1) f s (fun _ => e-1)‖≤C*s⁻¹^p :=
    hh.trans ((mul_le_of_le_one_right (norm_nonneg _) hPow).trans (hf _ hs))
  unfold rayRemainder
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hb _)]
  refine (mul_le_mul_of_nonneg_left h₁ (pow_nonneg hb _)).trans ?_
  change (1-t)^p*(C*s⁻¹^p)≤C
  rw [mul_left_comm,←mul_pow]
  refine mul_le_of_le_one_right hC ?_
  exact pow_le_one₀ (mul_nonneg hb (inv_nonneg.mpr hs.1.le))
    (by rw [←div_eq_mul_inv]; exact (div_le_one₀ hs.1).mpr hts)

private theorem rayTaylor_at {f : ℝ→H} {p : ℕ}
    (hF : ∀ s>0,ContDiffAt ℝ (p+1:ℕ) f s) {e : ℝ} (he : 0<e) :
    f e=rayTaylorPolynomial f p e+(p.factorial:ℝ)⁻¹ • (∫ t in (0:ℝ)..1,rayRemainder f p e t) := by
  have hD (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      ContDiffAt ℝ (p+1:ℕ) f (1+t • (e-1)) := hF _ (taylorRay_pos he ht)
  have h := map_add_eq_sum_add_integral_iteratedFDeriv (x:=1) (y:=e-1) (n:=p) hD
  rw [show 1+(e-1)=e by ring] at h
  exact h

/-- The tested OS boundary follows from the derivative transfer to
Schwartz test functions and a polynomial t^(-p) estimate. Work on
the fixed Taylor interval: its (1-t)^p weight cancels the same
loss since 1+t(ε-1) ≥ 1-t. No pointwise boundary value of the
unregularized correlator is needed. -/
theorem polynomial_ray_taylor_boundary (f : ℝ→H) (p : ℕ)
    (hF : ∀ s>0,ContDiffAt ℝ (p+1:ℕ) f s) {C : ℝ} (hC : 0≤C)
    (hf : ∀ s∈Ioc (0:ℝ) 1,‖iteratedFDeriv ℝ (p+1) f s‖≤C*(s⁻¹)^p) :
    Tendsto f (𝓝[>] (0:ℝ))
      (𝓝 (rayTaylorPolynomial f p 0+(p.factorial:ℝ)⁻¹ •
        (∫ t in (0:ℝ)..1,rayRemainder f p 0 t))) := by
  let l : Filter ℝ := 𝓝[>] (0:ℝ)
  have hε : ∀ᶠ e:ℝ in l, e∈Ioc (0:ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin (a:=0) (s:=Ioi (0:ℝ)),
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with e h₁ h₂
    exact ⟨h₁,h₂.le⟩
  have hMeas : ∀ᶠ e in l, AEStronglyMeasurable (rayRemainder f p e)
      (volume.restrict (Ι (0:ℝ) 1)) := by
    filter_upwards [hε] with e he
    rw [uIoc_of_le zero_le_one]
    exact ((remainderContinuous_in_t hF he.1).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hB : ∀ᶠ e in l, ∀ᵐ t ∂(volume : Measure ℝ),t∈Ι (0:ℝ) 1 → ‖rayRemainder f p e t‖≤C := by
    filter_upwards [hε] with e he
    exact Eventually.of_forall fun t ht => rayRemainder_bound hC hf he
      (by rw [uIoc_of_le zero_le_one] at ht; exact Ioc_subset_Icc_self ht)
  have hNe : ∀ᵐ t ∂(volume : Measure ℝ),t≠1 := by
    rw [ae_iff]
    simpa only [not_not,setOf_eq_eq_singleton] using (measure_singleton (μ:=volume) (1:ℝ))
  have hLim : ∀ᵐ t ∂(volume : Measure ℝ),t∈Ι (0:ℝ) 1 →
      Tendsto (fun e => rayRemainder f p e t) l (𝓝 (rayRemainder f p 0 t)) := by
    filter_upwards [hNe] with t hne ht
    rw [uIoc_of_le zero_le_one] at ht
    exact (remainderContinuous_in_cutoff hF (lt_of_le_of_ne ht.2 hne)).tendsto.mono_left nhdsWithin_le_nhds
  have hI := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    hMeas hB intervalIntegrable_const hLim
  have hP : Continuous (rayTaylorPolynomial f p) := by
    unfold rayTaylorPolynomial
    apply continuous_finset_sum
    intro j hj
    exact continuous_const.smul ((iteratedFDeriv ℝ j f 1).cont.comp
      (continuous_pi fun _ => continuous_id.sub continuous_const))
  have hc : Tendsto (fun _ : ℝ => (p.factorial:ℝ)⁻¹) l (𝓝 ((p.factorial:ℝ)⁻¹)) := tendsto_const_nhds
  have hSum := ((hP.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds : l≤𝓝 0)).add
    (hc.smul hI)
  refine hSum.congr' ?_
  filter_upwards [hε] with e he
  exact (rayTaylor_at hF he.1).symm

#print axioms polynomial_ray_taylor_boundary
/-- The same limit is bounded by finitely many derivative data at
one fixed interior time plus the controlled remainder coefficient.
This is the estimate used for continuity of the boundary functional. -/
theorem polynomial_ray_taylor_boundary_continuity_bound (f : ℝ→H) (p : ℕ)
    (hF : ∀ s>0,ContDiffAt ℝ (p+1:ℕ) f s) {C : ℝ} (hC : 0≤C)
    (hf : ∀ s∈Ioc (0:ℝ) 1,‖iteratedFDeriv ℝ (p+1) f s‖≤C*(s⁻¹)^p) :
    ‖rayTaylorPolynomial f p 0+(p.factorial:ℝ)⁻¹ • (∫ t in (0:ℝ)..1,rayRemainder f p 0 t)‖ ≤
      (∑ j ∈ Finset.range (p+1), (j.factorial:ℝ)⁻¹*‖iteratedFDeriv ℝ j f 1‖) + (p.factorial:ℝ)⁻¹*C := by
  let l : Filter ℝ := 𝓝[>] (0:ℝ)
  haveI : l.NeBot := by dsimp [l]; infer_instance
  apply le_of_tendsto (polynomial_ray_taylor_boundary f p hF hC hf).norm
  have he (e : ℝ) (he : e∈Ioc (0:ℝ) 1) :
      ‖rayTaylorPolynomial f p e‖ ≤
        ∑ j ∈ Finset.range (p+1), (j.factorial:ℝ)⁻¹*‖iteratedFDeriv ℝ j f 1‖ := by
    unfold rayTaylorPolynomial
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro j hj
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤(j.factorial:ℝ)⁻¹)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hDir : ‖e-1‖≤1 := by rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith [he.1],by linarith [he.2]⟩
    have hprod : (∏ _i : Fin j, ‖e-1‖)≤1 := by
      rw [Finset.prod_const,Finset.card_fin]
      exact pow_le_one₀ (norm_nonneg _) hDir
    exact ((iteratedFDeriv ℝ j f 1).le_opNorm (fun _ => e-1)).trans
      (mul_le_of_le_one_right (norm_nonneg _) hprod)
  filter_upwards [self_mem_nhdsWithin (a:=0) (s:=Ioi (0:ℝ)),
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with e he₀ he₁
  have he' : e∈Ioc (0:ℝ) 1 := ⟨he₀,he₁.le⟩
  have hI : ‖∫ t in (0:ℝ)..1,rayRemainder f p e t‖ ≤ C := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=1)
      (fun t ht => rayRemainder_bound hC hf he' (by rw [uIoc_of_le zero_le_one] at ht; exact Ioc_subset_Icc_self ht))
    simpa using h
  rw [rayTaylor_at hF he₀]
  refine (norm_add_le _ _).trans (add_le_add (he e he') ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤(p.factorial:ℝ)⁻¹)]
  exact mul_le_mul_of_nonneg_left hI (by positivity)

#print axioms polynomial_ray_taylor_boundary_continuity_bound
end OSWPolynomialBoundary
noncomputable section
open Set Filter MeasureTheory Complex
open scoped Topology BigOperators SchwartzMap
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
namespace OSWActualTemporalBoundary

def iteratedTimeTests {k : ℕ} (f : 𝓢(RelativeVariables k,ℂ)) : ℕ→𝓢(RelativeVariables k,ℂ)
  | 0 => f
  | n+1 => allTimeDerivCLM k (iteratedTimeTests f n)

def scaledWickRay {F : ScalarFamily} (K : TemperedSchwingerTimeTube F) {k : ℕ}
    (f : 𝓢(RelativeVariables k,ℂ)) (s : ℝ) := WickTestedPairing K f (((s/2:ℝ)):ℂ)

private theorem scaledWickRay_deriv {F : ScalarFamily} (K : TemperedSchwingerTimeTube F) {k : ℕ}
    (f : 𝓢(RelativeVariables k,ℂ)) {s : ℝ} (hs : s∈Ioo (0:ℝ) 2) :
    HasDerivAt (scaledWickRay K f) ((I/2)*scaledWickRay K (allTimeDerivCLM k f) s) s := by
  have hZ : s/2∈Ioc (0:ℝ) 1 := ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have hF := WickTestedPairing_real_derivative K k f hZ
  have hS : HasDerivAt (fun x : ℝ => x/2) (1/2) s := (hasDerivAt_id s).div_const 2
  have h := hF.scomp s hS
  have he : ((1/2:ℝ) • (I*WickTestedPairing K (allTimeDerivCLM k f) ((s/2:ℝ):ℂ))) =
      (I/2)*scaledWickRay K (allTimeDerivCLM k f) s := by
    rw [Complex.real_smul,show ((1/2:ℝ):ℂ)=(1/2:ℂ) by norm_num]
    unfold scaledWickRay
    ring
  rw [he] at h
  exact h

private theorem scaledWickRay_iteratedDeriv {F : ScalarFamily}
    (K : TemperedSchwingerTimeTube F) {k : ℕ} (f : 𝓢(RelativeVariables k,ℂ)) (n : ℕ) :
    ∀ s∈Ioo (0:ℝ) 2,iteratedDeriv n (scaledWickRay K f) s =
      (I/2)^n*scaledWickRay K (iteratedTimeTests f n) s := by
  induction n with
  | zero => simp [iteratedTimeTests]
  | succ n ih =>
    intro s hs
    have hN : (fun v => (I/2)^n*scaledWickRay K (iteratedTimeTests f n) v) =ᶠ[𝓝 s]
        iteratedDeriv n (scaledWickRay K f) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with v hv
      exact (ih v hv).symm
    have h := ((scaledWickRay_deriv K (iteratedTimeTests f n) hs).const_mul ((I/2)^n)).congr_of_eventuallyEq hN.symm
    simpa only [iteratedDeriv_succ,iteratedTimeTests,pow_succ,mul_assoc] using h.deriv

private theorem scaledWickRay_smooth {F : ScalarFamily} (K : TemperedSchwingerTimeTube F)
    {k : ℕ} (f : 𝓢(RelativeVariables k,ℂ)) (p : ℕ) (s : ℝ) (hs : 0<s) :
    ContDiffAt ℝ (p+1:ℕ) (scaledWickRay K f) s := by
  have ho : IsOpen rightHalfPlane := isOpen_lt continuous_const Complex.continuous_re
  have hp : ((s/2:ℝ):ℂ)∈rightHalfPlane := div_pos hs (by norm_num)
  have hD : AnalyticAt ℂ (WickTestedPairing K f) ((s/2:ℝ):ℂ) :=
    (WickTestedPairing_hol K f).analyticAt (ho.mem_nhds hp)
  have hP : ContDiffAt ℂ (p+1:ℕ) (WickTestedPairing K f) ((s/2:ℝ):ℂ) := hD.contDiffAt
  have hDiv : ContDiffAt ℝ (p+1:ℕ) (fun z : ℝ => z/2) s := by fun_prop
  have hC : ContDiffAt ℝ (p+1:ℕ) (fun t : ℝ => ((t/2:ℝ):ℂ)) s :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp s hDiv
  exact (hP.restrict_scalars ℝ).comp s hC

private theorem WickTestedPairing_polynomial_integral_bound {F : ScalarFamily}
    (K : TemperedSchwingerTimeTube F) {M : ℕ} {C : ℕ→ℝ}
    (hG : ∀ (k : ℕ) (e : ℝ),e∈Ioc (0:ℝ) 1 → ∀ w : RelativeVariables k,
      ‖regularizedTimeValue K e w‖≤C k*(e⁻¹)^(M*k)*(1+‖w‖)^(2*M*k))
    {k : ℕ} (f : 𝓢(RelativeVariables k,ℂ)) {e : ℝ} (he : e∈Ioc (0:ℝ) 1) :
    ‖WickTestedPairing K f (e:ℂ)‖≤C k*(e⁻¹)^(M*k) *
      (∫ w,(1+‖w‖)^(2*M*k)*‖f w‖) := by
  unfold WickTestedPairing
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [←integral_const_mul]
  apply integral_mono_ae (actualSchwinger_regulator_Schwartz_pairing_integrable K k he f).norm
    ((Schwartz_integrable_polyweight k (2*M*k) f).const_mul _)
  apply Eventually.of_forall
  intro w
  change ‖regularizedTimeValue K e w*f w‖ ≤ (C k*e⁻¹^(M*k))*((1+‖w‖)^(2*M*k)*‖f w‖)
  rw [norm_mul,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (hG k e he w) (norm_nonneg _)

/-- Distributional boundary on the full nonseparated relative
Schwartz test space. Start the common time ray at half the canonical
regulator so the iterative derivative argument remains strictly
inside the open interval. Only the genuine time tube and its (4.6)
growth are used; no Euclidean reconstruction is presumed by this lemma. -/
theorem actual_Wick_common_cutoff_test_boundary {F : ScalarFamily}
    (K : TemperedSchwingerTimeTube F) {k : ℕ} (f : 𝓢(RelativeVariables k,ℂ)) :
    ∃ value : ℂ,Tendsto (fun e : ℝ => WickTestedPairing K f (e:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 value) := by
  obtain ⟨M,C,_,hC,hG⟩ := actualSchwinger_diagonalRegulator_growth K
  let p := M*k
  let g := iteratedTimeTests f (p+1)
  let J := ∫ w,(1+‖w‖)^(2*M*k)*‖g w‖
  have hJ : 0≤J := integral_nonneg fun _ => by positivity
  let c : ℝ := C k*(2:ℝ)^p*J
  have hc : 0≤c := by dsimp [c]; have := hC k; positivity
  have hPow : ‖(I/2:ℂ)^(p+1)‖≤1 := by
    rw [norm_pow,norm_div,Complex.norm_I]
    apply pow_le_one₀ (by positivity)
    norm_num
  have hDer (s : ℝ) (hs : s∈Ioc (0:ℝ) 1) :
      ‖iteratedFDeriv ℝ (p+1) (scaledWickRay K f) s‖≤c*s⁻¹^p := by
    have hm : s∈Ioo (0:ℝ) 2 := ⟨hs.1,lt_of_le_of_lt hs.2 (by norm_num)⟩
    have hn : s/2∈Ioc (0:ℝ) 1 := ⟨by linarith [hs.1],by linarith [hs.2]⟩
    have hX := WickTestedPairing_polynomial_integral_bound K hG g hn
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,scaledWickRay_iteratedDeriv K f _ _ hm,norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) hPow).trans (hX.trans_eq ?_)
    change C k*(s/2)⁻¹^p*J=(C k*2^p*J)*s⁻¹^p
    rw [inv_div,div_eq_mul_inv,mul_pow]
    ring
  have hLim := OSWPolynomialBoundary.polynomial_ray_taylor_boundary (scaledWickRay K f) p
    (fun s hs => scaledWickRay_smooth K f p s hs) hc hDer
  refine ⟨OSWPolynomialBoundary.rayTaylorPolynomial (scaledWickRay K f) p 0+
    (p.factorial:ℝ)⁻¹ • (∫ t in (0:ℝ)..1,OSWPolynomialBoundary.rayRemainder (scaledWickRay K f) p 0 t),?_⟩
  have hScale : Tendsto (fun s : ℝ => 2*s) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have ht : ContinuousAt (fun s : ℝ => 2*s) 0 := by fun_prop
      simpa only [mul_zero] using ht.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin (a:=0) (s:=Ioi (0:ℝ))] with s hs
      change 0 < 2*s
      exact mul_pos (by norm_num : (0:ℝ)<2) (show 0<s from hs)
  apply (hLim.comp hScale).congr'
  exact Eventually.of_forall fun s => by
    change WickTestedPairing K f ((2*s/2:ℝ):ℂ) = _
    rw [show 2*s/2=s by ring]

#print axioms actual_Wick_common_cutoff_test_boundary
end OSWActualTemporalBoundary
noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology SchwartzMap BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
namespace OSWPolynomialBoundary

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

private theorem polynomial_ray_taylor_uniform_bound (f : ℝ→H) (p : ℕ)
    (hF : ∀ s>0,ContDiffAt ℝ (p+1:ℕ) f s) {C : ℝ} (hC : 0≤C)
    (hf : ∀ s∈Ioc (0:ℝ) 1,‖iteratedFDeriv ℝ (p+1) f s‖≤C*(s⁻¹)^p)
    (e : ℝ) (he : e∈Ioc (0:ℝ) 1) :
    ‖f e‖ ≤
      (∑ j ∈ Finset.range (p+1), (j.factorial:ℝ)⁻¹*‖iteratedFDeriv ℝ j f 1‖) + (p.factorial:ℝ)⁻¹*C := by
  have hP : ‖rayTaylorPolynomial f p e‖ ≤
      ∑ j ∈ Finset.range (p+1), (j.factorial:ℝ)⁻¹*‖iteratedFDeriv ℝ j f 1‖ := by
    unfold rayTaylorPolynomial
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro j hj
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤(j.factorial:ℝ)⁻¹)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hDir : ‖e-1‖≤1 := by rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith [he.1],by linarith [he.2]⟩
    have hprod : (∏ _i : Fin j, ‖e-1‖)≤1 := by
      rw [Finset.prod_const,Finset.card_fin]
      exact pow_le_one₀ (norm_nonneg _) hDir
    exact ((iteratedFDeriv ℝ j f 1).le_opNorm (fun _ => e-1)).trans
      (mul_le_of_le_one_right (norm_nonneg _) hprod)
  have hI : ‖∫ t in (0:ℝ)..1,rayRemainder f p e t‖ ≤ C := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=1)
      (fun t ht => rayRemainder_bound hC hf he
        (by rw [uIoc_of_le zero_le_one] at ht; exact Ioc_subset_Icc_self ht))
    simpa using h
  rw [rayTaylor_at hF he.1]
  refine (norm_add_le _ _).trans (add_le_add hP ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤(p.factorial:ℝ)⁻¹)]
  exact mul_le_mul_of_nonneg_left hI (by positivity)

#print axioms polynomial_ray_taylor_uniform_bound
end OSWPolynomialBoundary

namespace OSWActualTemporalBoundary

private theorem weightedSchwartzL1_continuous_bound (k p : ℕ) :
    ∃ b : 𝓢(RelativeVariables k,ℂ)→ℝ, Continuous b ∧ b 0=0 ∧
      ∀ f, (∫ w,(1+‖w‖)^p*‖f w‖)≤b f := by
  let μ : Measure (RelativeVariables k) := volume
  letI : μ.IsAddHaarMeasure := relativeVolume_haar k
  let L := μ.integrablePower
  let C := (2:ℝ)^L*(∫ w,(1+‖w‖)^(-(L:ℝ)) ∂μ)
  let Q (d : ℕ) (f : 𝓢(RelativeVariables k,ℂ)) :=
    SchwartzMap.seminorm ℂ 0 0 f + SchwartzMap.seminorm ℂ (d+L) 0 f
  let b (f : 𝓢(RelativeVariables k,ℂ)) := (2:ℝ)^(p-1)*(C*Q 0 f+C*Q p f)
  have hQ (d : ℕ) : Continuous (Q d) :=
    ((schwartz_withSeminorms ℂ (RelativeVariables k) ℂ).continuous_seminorm (0,0)).add
      ((schwartz_withSeminorms ℂ (RelativeVariables k) ℂ).continuous_seminorm (d+L,0))
  have hI (d : ℕ) (f : 𝓢(RelativeVariables k,ℂ)) :
      (∫ w,‖w‖^d*‖f w‖ ∂μ)≤C*Q d f := by
    simpa only [C,Q,L,norm_iteratedFDeriv_zero] using f.integral_pow_mul_iteratedFDeriv_le ℂ μ d 0
  refine ⟨b,continuous_const.mul ((continuous_const.mul (hQ 0)).add (continuous_const.mul (hQ p))),?_,?_⟩
  · simp [b,Q]
  · intro f
    have hJ₀ : Integrable (fun w => ‖f w‖) μ := f.integrable.norm
    have hJ₁ : Integrable (fun w => ‖w‖^p*‖f w‖) μ := f.integrable_pow_mul μ p
    have hJ : Integrable (fun w => (1+‖w‖)^p*‖f w‖) μ :=
      Schwartz_integrable_polyweight k p f
    calc
      (∫ w,(1+‖w‖)^p*‖f w‖) ≤ ∫ w, (2:ℝ)^(p-1)*(‖f w‖+‖w‖^p*‖f w‖) ∂μ := by
        apply integral_mono hJ ((hJ₀.add hJ₁).const_mul _)
        intro w
        have hw := mul_le_mul_of_nonneg_right (add_pow_le (zero_le_one : (0:ℝ)≤1) (norm_nonneg w) p)
          (norm_nonneg (f w))
        change (1+‖w‖)^p*‖f w‖ ≤ (2:ℝ)^(p-1)*(‖f w‖+‖w‖^p*‖f w‖)
        refine (hw.trans_eq ?_)
        rw [one_pow]
        ring
      _ = (2:ℝ)^(p-1)*((∫ w,‖w‖^(0:ℕ)*‖f w‖ ∂μ)+(∫ w,‖w‖^p*‖f w‖ ∂μ)) := by
        rw [integral_const_mul,integral_add hJ₀ hJ₁]
        simp only [pow_zero,one_mul]
      _ ≤ b f := mul_le_mul_of_nonneg_left (add_le_add (hI 0 f) (hI p f)) (by positivity)

#print axioms weightedSchwartzL1_continuous_bound
end OSWActualTemporalBoundary

noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology SchwartzMap BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
namespace OSWActualTemporalBoundary

private theorem actual_Wick_common_cutoff_uniform {F : ScalarFamily}
    (K : TemperedSchwingerTimeTube F) (k : ℕ) :
    ∃ B : 𝓢(RelativeVariables k,ℂ)→ℝ, Continuous B ∧ B 0=0 ∧
      ∀ f (e : ℝ),e∈Ioc (0:ℝ) (1/2) → ‖WickTestedPairing K f (e:ℂ)‖≤B f := by
  obtain ⟨M,C,_,hC,hG⟩ := actualSchwinger_diagonalRegulator_growth K
  let p := M*k
  obtain ⟨b,hbc,hb0,hb⟩ := weightedSchwartzL1_continuous_bound k (2*M*k)
  let D := C k*(2:ℝ)^p
  have hD : 0≤D := by dsimp [D]; have := hC k; positivity
  let q (j : ℕ) (f : 𝓢(RelativeVariables k,ℂ)) := b (iteratedTimeTests f j)
  have htc (j : ℕ) : Continuous (fun f : 𝓢(RelativeVariables k,ℂ) => iteratedTimeTests f j) := by
    induction j with
    | zero => exact continuous_id
    | succ j ih => exact (allTimeDerivCLM k).continuous.comp ih
  have ht0 (j : ℕ) : iteratedTimeTests (0 : 𝓢(RelativeVariables k,ℂ)) j=0 := by
    induction j with
    | zero => rfl
    | succ j ih => simp only [iteratedTimeTests,ih,map_zero]
  have hqc (j : ℕ) : Continuous (q j) := hbc.comp (htc j)
  have hq0 (j : ℕ) : q j 0=0 := by simp only [q,ht0,hb0]
  have hq (j : ℕ) (f : 𝓢(RelativeVariables k,ℂ)) : 0≤q j f :=
    (integral_nonneg (fun _ => by positivity)).trans (hb (iteratedTimeTests f j))
  let B (f : 𝓢(RelativeVariables k,ℂ)) :=
    (∑ j ∈ Finset.range (p+1), (j.factorial:ℝ)⁻¹*(D*q j f)) + (p.factorial:ℝ)⁻¹*(D*q (p+1) f)
  have hB : Continuous B := by
    apply Continuous.add
    · apply continuous_finset_sum
      intro j hj
      exact continuous_const.mul (continuous_const.mul (hqc j))
    · exact continuous_const.mul (continuous_const.mul (hqc (p+1)))
  refine ⟨B,hB,by simp [B,hq0],?_⟩
  intro f e he
  have hDerv (j : ℕ) (s : ℝ) (hs : s∈Ioc (0:ℝ) 1) :
      ‖iteratedFDeriv ℝ j (scaledWickRay K f) s‖≤ (D*q j f)*(s⁻¹)^p := by
    have hm : s∈Ioo (0:ℝ) 2 := ⟨hs.1,lt_of_le_of_lt hs.2 (by norm_num)⟩
    have hn : s/2∈Ioc (0:ℝ) 1 := ⟨by linarith [hs.1],by linarith [hs.2]⟩
    have hPow : ‖(I/2:ℂ)^j‖≤1 := by
      rw [norm_pow,norm_div,Complex.norm_I]
      apply pow_le_one₀ (by positivity)
      norm_num
    have hX := WickTestedPairing_polynomial_integral_bound K hG (iteratedTimeTests f j) hn
    have hCp : 0≤C k*(s/2)⁻¹^p :=
      mul_nonneg (hC k).le (pow_nonneg (inv_nonneg.mpr (by linarith [hs.1])) _)
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,scaledWickRay_iteratedDeriv K f _ _ hm,norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) hPow).trans (hX.trans ?_)
    refine (mul_le_mul_of_nonneg_left (hb (iteratedTimeTests f j)) hCp).trans_eq ?_
    change C k*(s/2)⁻¹^p*q j f=(C k*2^p*q j f)*s⁻¹^p
    rw [inv_div,div_eq_mul_inv,mul_pow]
    ring
  have hs : 2*e∈Ioc (0:ℝ) 1 := ⟨by linarith [he.1],by linarith [he.2]⟩
  have h := OSWPolynomialBoundary.polynomial_ray_taylor_uniform_bound (scaledWickRay K f) p
    (fun s hs => scaledWickRay_smooth K f p s hs) (mul_nonneg hD (hq (p+1) f)) (hDerv (p+1)) (2*e) hs
  have h' (j : ℕ) : ‖iteratedFDeriv ℝ j (scaledWickRay K f) 1‖≤D*q j f := by
    simpa only [inv_one,one_pow,mul_one] using hDerv j 1 ⟨zero_lt_one,le_rfl⟩
  have heq : scaledWickRay K f (2*e)=WickTestedPairing K f (e:ℂ) := by
    unfold scaledWickRay
    rw [show 2*e/2=e by ring]
  rw [←heq]
  refine h.trans (add_le_add ?_ le_rfl)
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h' j)
    (inv_nonneg.mpr (Nat.cast_nonneg j.factorial))

#print axioms actual_Wick_common_cutoff_uniform

/-- The common-cutoff Minkowski boundary is a continuous linear
functional on the true full relative Schwartz space. The proof also
gives a shared continuous finite-seminorm majorant for the entire
small-cutoff family, not only for its limit. -/
theorem actual_Wick_common_cutoff_distribution {F : ScalarFamily}
    (K : TemperedSchwingerTimeTube F) (k : ℕ) :
    ∃ W : 𝓢(RelativeVariables k,ℂ)→L[ℂ]ℂ,
      ∀ f,Tendsto (fun e : ℝ => WickTestedPairing K f (e:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 (W f)) := by
  classical
  choose W hW using fun f => actual_Wick_common_cutoff_test_boundary K (k:=k) f
  let l : Filter ℝ := 𝓝[>] (0:ℝ)
  haveI : l.NeBot := by dsimp [l]; infer_instance
  have he : ∀ᶠ e in l, e∈Ioc (0:ℝ) (1/2) := by
    filter_upwards [self_mem_nhdsWithin (a:=0) (s:=Ioi (0:ℝ)),
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1/2))] with e he he'
    exact ⟨he,he'.le⟩
  have hAdd (f g : 𝓢(RelativeVariables k,ℂ)) : W (f+g)=W f+W g := by
    apply tendsto_nhds_unique (hW (f+g))
    apply ((hW f).add (hW g)).congr'
    filter_upwards [he] with e he'
    have h : e∈Ioc (0:ℝ) 1 := ⟨he'.1,he'.2.trans (by norm_num)⟩
    change WickTestedPairing K f (e:ℂ)+WickTestedPairing K g (e:ℂ)=WickTestedPairing K (f+g) (e:ℂ)
    change (∫ w,regularizedTimeValue K e w*f w)+(∫ w,regularizedTimeValue K e w*g w)=
      ∫ w,regularizedTimeValue K e w*(f+g) w
    rw [← integral_add (actualSchwinger_regulator_Schwartz_pairing_integrable K k h f)
      (actualSchwinger_regulator_Schwartz_pairing_integrable K k h g)]
    apply integral_congr_ae
    exact Eventually.of_forall fun w => by simp [mul_add]
  have hSMul (c : ℂ) (f : 𝓢(RelativeVariables k,ℂ)) : W (c•f)=c•W f := by
    apply tendsto_nhds_unique (hW (c•f))
    apply ((hW f).const_smul c).congr'
    filter_upwards with e
    change c*WickTestedPairing K f (e:ℂ)=WickTestedPairing K (c•f) (e:ℂ)
    unfold WickTestedPairing
    rw [←integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun w => by simp only [SchwartzMap.smul_apply,smul_eq_mul]; ring
  let L : 𝓢(RelativeVariables k,ℂ)→ₗ[ℂ]ℂ := ⟨⟨W,hAdd⟩,hSMul⟩
  obtain ⟨B,hBc,hB0,hB⟩ := actual_Wick_common_cutoff_uniform K k
  have hBd (f : 𝓢(RelativeVariables k,ℂ)) : ‖L f‖≤B f := by
    apply le_of_tendsto (hW f).norm
    exact he.mono (fun e he' => hB f e he')
  have hLn : Tendsto (fun f => ‖L f‖) (𝓝 0) (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _) hBd (by simpa only [hB0] using (hBc.continuousAt (x:=0)).tendsto)
  have hLc : Continuous L := by
    apply continuous_of_continuousAt_zero L
    rw [ContinuousAt,L.map_zero,tendsto_zero_iff_norm_tendsto_zero]
    exact hLn
  exact ⟨⟨L,hLc⟩,hW⟩

#print axioms actual_Wick_common_cutoff_distribution
end OSWActualTemporalBoundary
noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology SchwartzMap BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
namespace OSWActualTemporalBoundary

def independentTimeShift {k : ℕ} (z : Fin k→ℂ) (w : RelativeVariables k) : Fin k→ℂ :=
  fun i => z i+I*(w.1 i:ℂ)

def independentRegulatedValue {F : ScalarFamily} (K : TemperedSchwingerTimeTube F)
    {k : ℕ} (z : Fin k→ℂ) (w : RelativeVariables k) : ℂ :=
  K.eval k (independentTimeShift z w) w.2

def IndependentTestedPairing {F : ScalarFamily} (K : TemperedSchwingerTimeTube F)
    {k : ℕ} (f : 𝓢(RelativeVariables k,ℂ)) (z : Fin k→ℂ) : ℂ :=
  ∫ w, independentRegulatedValue K z w*f w

private theorem independentTimeShift_re {k : ℕ} (z : Fin k→ℂ) (w : RelativeVariables k) (i : Fin k) :
    (independentTimeShift z w i).re=(z i).re := by simp [independentTimeShift,Complex.mul_re]

private theorem independentTimeShift_maps {k : ℕ} {z : Fin k→ℂ} (hz : z∈positiveProductTube k)
    (w : RelativeVariables k) : independentTimeShift z w∈positiveProductTube k := by
  intro i; rw [independentTimeShift_re]; exact hz i

private theorem independentRegulated_joint_cont {F : ScalarFamily} (K : TemperedSchwingerTimeTube F) (k : ℕ) :
    ContinuousOn (fun p : (Fin k→ℂ)×RelativeVariables k => independentRegulatedValue K p.1 p.2)
        (positiveProductTube k ×ˢ (univ : Set (RelativeVariables k))) := by
  let Z (p : (Fin k→ℂ)×RelativeVariables k) := (independentTimeShift p.1 p.2,p.2.2)
  have hZ : Continuous Z := by
    apply Continuous.prodMk _ (continuous_snd.comp continuous_snd)
    apply continuous_pi
    intro i
    exact ((continuous_apply i).comp continuous_fst).add (continuous_const.mul
      (Complex.continuous_ofReal.comp ((continuous_apply i).comp (continuous_fst.comp continuous_snd))))
  exact (K.joint_cont k).comp hZ.continuousOn (fun p hp => ⟨independentTimeShift_maps hp.1 p.2,mem_univ _⟩)

private theorem independentRegulator_compact_bounds {k : ℕ} {R d : ℝ} (hR : 0≤R) (hd : 0<d)
    {q : Fin k→ℂ} (hq : ∀ i,d≤(q i).re) (hQ : ∀ i,‖q i‖≤R) (w : RelativeVariables k) :
    let z := independentTimeShift q w
    (1+‖w.2‖)*(1+∑ i,‖z i‖)*(1+∑ i,(z i).re⁻¹) ≤
      ((1+(k:ℝ)*(R+1))*(1+(k:ℝ)*d⁻¹))*(1+‖w‖)^2 := by
  let z := independentTimeShift q w
  have hF : ‖w.1‖≤‖w‖ := norm_fst_le w
  have hS : ‖w.2‖≤‖w‖ := norm_snd_le w
  have hZ (i : Fin k) : ‖z i‖≤R+‖w‖ := by
    change ‖q i+I*(w.1 i:ℂ)‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real]
    exact add_le_add (hQ i) ((norm_le_pi_norm w.1 i).trans hF)
  have ht' : 1+∑ i,‖z i‖≤1+(k:ℝ)*(R+‖w‖) := by
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hZ i)
    simpa only [Finset.sum_const,Finset.card_fin,nsmul_eq_mul,add_le_add_iff_left] using h
  have ht : 1+∑ i,‖z i‖ ≤ (1+(k:ℝ)*(R+1))*(1+‖w‖) := by
    refine ht'.trans ?_
    nlinarith [norm_nonneg w,(Nat.cast_nonneg k : 0≤(k:ℝ)),mul_nonneg (Nat.cast_nonneg k : 0≤(k:ℝ)) (norm_nonneg w),
      mul_nonneg (mul_nonneg (Nat.cast_nonneg k : 0≤(k:ℝ)) hR) (norm_nonneg w)]
  have hRe (i : Fin k) : (z i).re=(q i).re := independentTimeShift_re q w i
  have hInv : 1+∑ i,(z i).re⁻¹≤1+(k:ℝ)*d⁻¹ := by
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => inv_anti₀ hd (hq i))
    simpa only [hRe,Finset.sum_const,Finset.card_fin,nsmul_eq_mul,add_le_add_iff_left] using h
  have hp (i : Fin k) : 0<(z i).re := by rw [hRe]; exact hd.trans_le (hq i)
  have hsum : 0≤1+∑ i,(z i).re⁻¹ :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => inv_nonneg.mpr (hp i).le)
  calc
    _ ≤ (1+‖w‖)*((1+(k:ℝ)*(R+1))*(1+‖w‖))*(1+(k:ℝ)*d⁻¹) :=
      mul_le_mul (mul_le_mul (add_le_add_right hS _) ht (by positivity) (by positivity))
        hInv hsum (by positivity)
    _ = _ := by ring

private theorem independentRegulated_uniform_poly_bound {F : ScalarFamily}
    (K : TemperedSchwingerTimeTube F) :
    ∃ M : ℕ, 0<M ∧ ∀ k (R d : ℝ),0≤R → 0<d →
      ∃ C : ℝ, 0<C ∧
        ∀ (q : Fin k→ℂ),(∀ i,d≤(q i).re) → (∀ i,‖q i‖≤R) → ∀ w,
          ‖independentRegulatedValue K q w‖ ≤ C*(1+‖w‖)^(2*M*k) := by
  obtain ⟨M,A,B,hM,hA,hB,hT⟩ := K.linear_tube_growth
  refine ⟨M,hM,?_⟩
  intro k R d hR hd
  let D := ((1+(k:ℝ)*(R+1))*(1+(k:ℝ)*d⁻¹))
  let C := A*Real.exp (B*(k:ℝ)^2)*D^(M*k)
  have hD : 0<D := by dsimp [D]; positivity
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro q hr hn w
  let z := independentTimeShift q w
  have hRe (i : Fin k) : 0<(z i).re := by rw [show (z i).re=(q i).re from independentTimeShift_re q w i]; exact hd.trans_le (hr i)
  have hS : 0≤1+∑ i,(z i).re⁻¹ :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => inv_nonneg.mpr (hRe i).le)
  have h0 : 0≤(1+‖w.2‖)*(1+∑ i,‖z i‖)*(1+∑ i,(z i).re⁻¹) := by positivity
  calc
    ‖independentRegulatedValue K q w‖ ≤ _ := hT k z hRe w.2
    _ ≤ (A*Real.exp (B*(k:ℝ)^2))*(D*(1+‖w‖)^2)^(M*k) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 (independentRegulator_compact_bounds hR hd hr hn w) _)
        (by positivity)
    _ = C*(1+‖w‖)^(2*M*k) := by dsimp [C]; rw [mul_pow,←pow_mul]; ring

def rayCutoff {k : ℕ} (b : Fin k→ℂ) (v : Fin k→ℝ) (q : ℂ) : Fin k→ℂ :=
  fun i => b i+q*(v i:ℂ)

private def rayEnd {k : ℕ} (b : Fin k→ℂ) (v : Fin k→ℝ) : Set ℂ :=
  rayCutoff b v ⁻¹' positiveProductTube k

private theorem rayCutoff_continuous {k : ℕ} (b : Fin k→ℂ) (v : Fin k→ℝ) :
    Continuous (rayCutoff b v) :=
  continuous_pi fun i => continuous_const.add (continuous_id.mul continuous_const)

private theorem rayCutoff_holomorphic {k : ℕ} (b : Fin k→ℂ) (v : Fin k→ℝ) (w : RelativeVariables k) :
    Differentiable ℂ (fun q => independentTimeShift (rayCutoff b v q) w) := by
  apply differentiable_pi.mpr
  intro i
  unfold independentTimeShift rayCutoff
  exact ((differentiable_const _).add (differentiable_id.mul (differentiable_const _))).add (differentiable_const _)

private theorem ray_open_lowerBound {k : ℕ} (b : Fin k→ℂ) (v : Fin k→ℝ) {q : ℂ}
    (hq : q∈rayEnd b v) :
    ∃ (d r : ℝ),0<d ∧ 0<r ∧ ∀ z∈Metric.ball q r, ∀ i,d≤(rayCutoff b v z i).re := by
  let u (i : Fin k) := (rayCutoff b v q i).re
  have hu (i) : 0<u i := hq i
  let D := 1+∑ i,(u i)⁻¹
  have hs : 0≤∑ i,(u i)⁻¹ := Finset.sum_nonneg fun i _ => inv_nonneg.mpr (hu i).le
  have hD : 0<D := by dsimp [D]; positivity
  let d := (2*D)⁻¹
  have hd : 0<d := inv_pos.mpr (mul_pos zero_lt_two hD)
  have hdu (i : Fin k) : d<u i := by
    have hi : (u i)⁻¹≤∑ j,(u j)⁻¹ :=
      Finset.single_le_sum (f:=fun j => (u j)⁻¹) (fun j _ => inv_nonneg.mpr (hu j).le) (Finset.mem_univ i)
    have hi' : (u i)⁻¹<2*D := by dsimp [D]; linarith
    calc
      d < ((u i)⁻¹)⁻¹ := (inv_lt_inv₀ (by positivity) (inv_pos.mpr (hu i))).2 hi'
      _ = u i := inv_inv _
  let A : Set ℂ := ⋂ i : Fin k,{z | d<(rayCutoff b v z i).re}
  have hA : IsOpen A := isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (Complex.continuous_re.comp ((continuous_apply i).comp (rayCutoff_continuous b v)))
  have hqA : q∈A := mem_iInter.mpr hdu
  obtain ⟨r,hr,hAb⟩ := Metric.mem_nhds_iff.mp (hA.mem_nhds hqA)
  exact ⟨d,r,hd,hr,fun z hz i => ((mem_iInter.mp (hAb hz)) i).le⟩

private theorem rayCutoff_norm_bound {k : ℕ} (b : Fin k→ℂ) (v : Fin k→ℝ) {q z : ℂ} {r : ℝ}
    (hr : 0≤r) (hz : z∈Metric.ball q r) (i : Fin k) :
    ‖rayCutoff b v z i‖≤‖b‖+(‖q‖+r)*‖v‖ := by
  have hD : ‖z-q‖<r := by simpa only [Metric.mem_ball,dist_eq_norm] using hz
  have hZ : ‖z‖≤‖q‖+r := calc
    _ = ‖(z-q)+q‖ := by rw [sub_add_cancel]
    _ ≤ ‖z-q‖+‖q‖ := norm_add_le _ _
    _ ≤ _ := by linarith
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_real]
  exact add_le_add (norm_le_pi_norm b i)
    (mul_le_mul hZ (norm_le_pi_norm v i) (norm_nonneg _) (by positivity))

/-- Analyticity of arbitrary affine one-gap or simultaneous time
advances of the actual correlation pairing. The base is already
allowed to have independent imaginary components. -/
theorem independent_Wick_pairing_hol {F : ScalarFamily} (K : TemperedSchwingerTimeTube F)
    {k : ℕ} (f : 𝓢(RelativeVariables k,ℂ)) (b : Fin k→ℂ) (v : Fin k→ℝ) :
    DifferentiableOn ℂ (fun q => IndependentTestedPairing K f (rayCutoff b v q)) (rayEnd b v) := by
  intro q hq
  obtain ⟨d,r,hd,hr,hlo⟩ := ray_open_lowerBound b v hq
  let A := Metric.ball q r
  let R := ‖b‖+(‖q‖+r)*‖v‖
  have hR : 0≤R := by dsimp [R]; positivity
  obtain ⟨M,hM,hBound⟩ := independentRegulated_uniform_poly_bound K
  obtain ⟨C,hC,hB⟩ := hBound k R d hR hd
  have hA : MapsTo (rayCutoff b v) A (positiveProductTube k) :=
    fun z hz i => hd.trans_le (hlo z hz i)
  let Y (z : ℂ) (w : RelativeVariables k) := independentRegulatedValue K (rayCutoff b v z) w*f w
  let G (w : RelativeVariables k) := C*((1+‖w‖)^(2*M*k)*‖f w‖)
  have hG : Integrable G := (Schwartz_integrable_polyweight k (2*M*k) f).const_mul C
  have hQ (z : ℂ) (hz : z∈A) (w : RelativeVariables k) : ‖Y z w‖≤G w := by
    unfold Y G
    rw [norm_mul,←mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (hB _ (hlo z hz) (rayCutoff_norm_bound b v hr.le hz) w) (norm_nonneg _)
  have hL : Continuous (fun p : ℂ×RelativeVariables k => (rayCutoff b v p.1,p.2)) :=
    ((rayCutoff_continuous b v).comp continuous_fst).prodMk continuous_snd
  have hJ : ContinuousOn (fun p : ℂ×RelativeVariables k => Y p.1 p.2)
      (A ×ˢ (univ : Set (RelativeVariables k))) :=
    ((independentRegulated_joint_cont K k).comp hL.continuousOn (fun p hp => ⟨hA hp.1,hp.2⟩)).mul
      (f.continuous.comp continuous_snd).continuousOn
  have hH (w : RelativeVariables k) : DifferentiableOn ℂ (fun z => Y z w) A :=
    ((K.time_hol k w.2).comp (rayCutoff_holomorphic b v w).differentiableOn
      (fun z hz => independentTimeShift_maps (hA hz) w)).mul (differentiableOn_const _)
  have hW := OSWIntegratedWickFamily.holomorphic_integrated_family_of_local_uniform_bound
    Metric.isOpen_ball Y hJ hH G hG hQ
  exact ((hW q (Metric.mem_ball_self hr)).differentiableAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).differentiableWithinAt

#print axioms independentRegulated_uniform_poly_bound
#print axioms independent_Wick_pairing_hol
end OSWActualTemporalBoundary
noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology SchwartzMap BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
namespace OSWActualTemporalBoundary

private def timeDirectionGradient {k : ℕ} (d : RelativeVariables k) :
    𝓢(RelativeVariables k,ℂ)→L[ℂ]𝓢(RelativeVariables k,ℂ) :=
  (SchwartzMap.evalCLM ℂ (RelativeVariables k) ℂ d).comp
    (SchwartzMap.fderivCLM ℂ (RelativeVariables k) ℂ)

private def vectorTimeDirection {k : ℕ} (v : Fin k→ℝ) : RelativeVariables k := (v,0)

private theorem shifted_direction_test_deriv {k : ℕ} (d : RelativeVariables k) (f : 𝓢(RelativeVariables k,ℂ))
    (w : RelativeVariables k) (s : ℝ) :
    HasDerivAt (fun h : ℝ => f (w-h • d))
      (-timeDirectionGradient d f (w-s • d)) s := by
  have hS : HasDerivAt (fun h : ℝ => w-h • d) (-d) s := by
    let l : ℝ→RelativeVariables k := (fun _ => w)-(fun h => h • d)
    have h₀ : HasDerivAt l (-d) s := by
      simpa only [l,id_eq,one_smul,zero_sub] using
        (hasDerivAt_const s w).sub ((hasDerivAt_id s).smul_const d)
    have he : l=(fun h : ℝ => w-h • d) := by funext h; rfl
    rwa [he] at h₀
  have hf := f.differentiableAt (x:=w-s • d)
  have h := hf.hasFDerivAt.comp_hasDerivAt s hS
  change HasDerivAt ((f : RelativeVariables k→ℂ) ∘ fun h : ℝ => w-h • d)
    (-fderiv ℝ (f : RelativeVariables k→ℂ) (w-s • d) d) s
  rwa [map_neg] at h

private theorem polyweight_pair_translation_derivative {k P : ℕ} {C : ℝ}
    (R : RelativeVariables k→ℂ) (hRegCont : Continuous R) (hC : 0≤C)
    (hR : ∀ w, ‖R w‖≤C*(1+‖w‖)^P)
    (d : RelativeVariables k) (f : 𝓢(RelativeVariables k,ℂ)) :
    HasDerivAt (fun s : ℝ => ∫ w,R w*f (w-s • d))
      (-(∫ w,R w*timeDirectionGradient d f w)) 0 := by
  letI : (volume : Measure (RelativeVariables k)).IsAddHaarMeasure := relativeVolume_haar k
  let L := (volume : Measure (RelativeVariables k)).integrablePower
  let g := timeDirectionGradient d f
  obtain ⟨A,hA,hRapid⟩ := Schwartz_rapid_constant g (P+L)
  let B := C*(A*(1+‖d‖)^(P+L))
  let D (w : RelativeVariables k) := B*(1+‖w‖)^(-(L:ℝ))
  have hBD : Integrable D := (Measure.integrable_pow_neg_integrablePower
    (volume : Measure (RelativeVariables k))).const_mul B
  let U (s : ℝ) (w : RelativeVariables k) := R w * f (w-s • d)
  let U' (s : ℝ) (w : RelativeVariables k) := R w * (-g (w-s • d))
  have hMeas (s : ℝ) : AEStronglyMeasurable (U s) := by
    have hv : Continuous (fun w : RelativeVariables k => w-s • d) := continuous_id.sub continuous_const
    exact (hRegCont.mul (f.continuous.comp hv)).aestronglyMeasurable
  have hMeas' : AEStronglyMeasurable (U' 0) := by
    have hv : Continuous (fun w : RelativeVariables k => w-(0:ℝ) • d) := continuous_id.sub continuous_const
    have hneg : Continuous (fun w : RelativeVariables k => -g (w-(0:ℝ) • d)) := by
      change Continuous (-(g ∘ fun w : RelativeVariables k => w-(0:ℝ) • d))
      exact (g.continuous.comp hv).neg
    have hh : Continuous (U' 0) := hRegCont.mul hneg
    exact hh.aestronglyMeasurable
  have hInt : Integrable (U 0) := by
    simp only [U,zero_smul,sub_zero]
    apply ((Schwartz_integrable_polyweight k P f).const_mul C).mono'
      ((hRegCont.mul f.continuous).aestronglyMeasurable)
    exact Eventually.of_forall (fun w => by
      change ‖R w*f w‖≤C*((1+‖w‖)^P*‖f w‖)
      rw [norm_mul,←mul_assoc]
      exact mul_le_mul_of_nonneg_right (hR w) (norm_nonneg _))
  have hDiff (w : RelativeVariables k) (s : ℝ) : HasDerivAt (fun t => U t w) (U' s w) s :=
    (shifted_direction_test_deriv d f w s).const_mul (R w)
  have hBound (w : RelativeVariables k) (s : ℝ) (hs : s∈Metric.ball (0:ℝ) 1) : ‖U' s w‖≤D w := by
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

private theorem independentRegulated_continuous {F : ScalarFamily} (K : TemperedSchwingerTimeTube F)
    {k : ℕ} {b : Fin k→ℂ} (hb : b∈positiveProductTube k) :
    Continuous (independentRegulatedValue K b) :=
  continuousOn_univ.1 ((independentRegulated_joint_cont K k).comp
    (continuous_const.prodMk continuous_id).continuousOn
    (show MapsTo (fun w : RelativeVariables k => (b,w)) univ _ from fun w _ => ⟨hb,mem_univ _⟩))

private theorem rayCutoff_zero {k : ℕ} (b : Fin k→ℂ) (v : Fin k→ℝ) :
    rayCutoff b v 0=b := by
  funext i
  simp [rayCutoff]

private theorem independentRegulated_value_growth {F : ScalarFamily} (K : TemperedSchwingerTimeTube F)
    {k : ℕ} {b : Fin k→ℂ} (hb : b∈positiveProductTube k) :
    ∃ (P : ℕ) (C : ℝ), 0<C ∧ ∀ w,‖independentRegulatedValue K b w‖≤C*(1+‖w‖)^P := by
  have hb₀ : 0∈rayEnd b 0 := by unfold rayEnd; simpa only [mem_preimage,rayCutoff_zero] using hb
  obtain ⟨d,r,hd,hr,hlo⟩ := ray_open_lowerBound b 0 hb₀
  have hlo' (i : Fin k) : d≤(b i).re := by
    simpa only [rayCutoff_zero] using hlo 0 (Metric.mem_ball_self hr) i
  obtain ⟨M,hM,hB⟩ := independentRegulated_uniform_poly_bound K
  obtain ⟨C,hC,h⟩ := hB k ‖b‖ d (norm_nonneg _) hd
  exact ⟨2*M*k,C,hC,h b hlo' (norm_le_pi_norm b)⟩

private theorem independent_Wick_imag_shift {F : ScalarFamily} (K : TemperedSchwingerTimeTube F)
    {k : ℕ} (b : Fin k→ℂ) (v : Fin k→ℝ) (f : 𝓢(RelativeVariables k,ℂ)) (s : ℝ) :
    IndependentTestedPairing K f (rayCutoff b v (I*(s:ℂ)))=
      ∫ w,independentRegulatedValue K b w*f (w-s • vectorTimeDirection v) := by
  letI : (volume : Measure (RelativeVariables k)).IsAddHaarMeasure := relativeVolume_haar k
  let d := s • vectorTimeDirection v
  let B (w : RelativeVariables k) := independentRegulatedValue K b w*f (w-d)
  have hW (w : RelativeVariables k) :
      independentRegulatedValue K (rayCutoff b v (I*(s:ℂ))) w =
         independentRegulatedValue K b (w+d) := by
    unfold independentRegulatedValue
    have hSpace : (w+d).2=w.2 := by simp [d,vectorTimeDirection]
    rw [hSpace]
    congr 1
    funext i
    have hTime : (w+d).1 i=w.1 i+s*v i := rfl
    simp only [independentTimeShift,rayCutoff,hTime,Complex.ofReal_add,Complex.ofReal_mul]
    ring
  unfold IndependentTestedPairing
  simp only [hW]
  change (∫ w,independentRegulatedValue K b (w+d)*f w)=∫ w,B w
  have e : (fun w => independentRegulatedValue K b (w+d)*f w)=fun w => B (w+d) := by
    funext w
    simp only [B,add_sub_cancel_right]
  rw [e]
  exact integral_add_right_eq_self B d

private theorem independent_Wick_rayEnd_open {k : ℕ} (b : Fin k→ℂ) (v : Fin k→ℝ) :
    IsOpen (rayEnd b v) := by
  have e : rayEnd b v = ⋂ i,{q | 0<(rayCutoff b v q i).re} := by
    ext q
    simp [rayEnd,positiveProductTube]
  rw [e]
  exact isOpen_iInter_of_finite (fun i =>
    isOpen_lt continuous_const (Complex.continuous_re.comp ((continuous_apply i).comp (rayCutoff_continuous b v))))

/-- For any real direction of the actual independent regulators, the
real analytic derivative is the true translated time-test derivative. -/
theorem independent_Wick_real_derivative_at_zero {F : ScalarFamily} (K : TemperedSchwingerTimeTube F)
    {k : ℕ} (b : Fin k→ℂ) (v : Fin k→ℝ) (hb : b∈positiveProductTube k)
    (f : 𝓢(RelativeVariables k,ℂ)) :
    HasDerivAt (fun s : ℝ => IndependentTestedPairing K f (rayCutoff b v (s:ℂ)))
      (I*IndependentTestedPairing K (timeDirectionGradient (vectorTimeDirection v) f) b) 0 := by
  let H (q : ℂ) := IndependentTestedPairing K f (rayCutoff b v q)
  let D := deriv H 0
  let g := timeDirectionGradient (vectorTimeDirection v) f
  have hb₀ : 0∈rayEnd b v := by unfold rayEnd; simpa only [mem_preimage,rayCutoff_zero] using hb
  have hD : HasDerivAt H D 0 :=
    ((independent_Wick_pairing_hol K f b v 0 hb₀).differentiableAt
      ((independent_Wick_rayEnd_open b v).mem_nhds hb₀)).hasDerivAt
  have hAffine : HasDerivAt (fun q : ℂ => I*q) I 0 := by
    simpa only [id_eq,mul_one] using (hasDerivAt_id (0:ℂ)).const_mul I
  have hD' : HasDerivAt H D (I*0) := by simpa only [mul_zero] using hD
  have hIm : HasDerivAt (fun s : ℝ => H (I*(s:ℂ))) (D*I) 0 :=
    ((hD'.comp (0:ℂ) hAffine).comp_ofReal (z:=(0:ℝ)))
  obtain ⟨P,C,hC,hGrowth⟩ := independentRegulated_value_growth K hb
  have hIm' : HasDerivAt (fun s : ℝ => H (I*(s:ℂ))) (-IndependentTestedPairing K g b) 0 := by
    have e : (fun s : ℝ => H (I*(s:ℂ)))=fun s => ∫ w,independentRegulatedValue K b w*f (w-s • vectorTimeDirection v) :=
      funext (fun s => independent_Wick_imag_shift K b v f s)
    rw [e]
    exact polyweight_pair_translation_derivative (independentRegulatedValue K b)
      (independentRegulated_continuous K hb) hC.le hGrowth (vectorTimeDirection v) f
  have hEq : D=I*IndependentTestedPairing K g b := by
    calc
      D = (D*I)*(-I) := by rw [mul_assoc,mul_neg,I_mul_I,neg_neg,mul_one]
      _ = _ := by rw [hIm.unique hIm']; ring
  exact hEq ▸ hD.comp_ofReal

#print axioms independent_Wick_real_derivative_at_zero
end OSWActualTemporalBoundary
noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology SchwartzMap BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
namespace OSWActualTemporalBoundary

private def realVectorCutoff {k : ℕ} (e : Fin k→ℝ) : Fin k→ℂ := fun j => (e j:ℂ)

private theorem realVectorCutoff_mem {k : ℕ} {e : Fin k→ℝ} (he : ∀ i,0<e i) :
    realVectorCutoff e∈positiveProductTube k := by intro i; simpa only [realVectorCutoff,Complex.ofReal_re] using he i

private theorem rayCutoff_add {k : ℕ} (b : Fin k→ℂ) (v : Fin k→ℝ) (r s : ℂ) :
    rayCutoff (rayCutoff b v r) v s=rayCutoff b v (r+s) := by
  funext i
  simp only [rayCutoff]
  ring

theorem independent_Wick_real_derivative {F : ScalarFamily} (K : TemperedSchwingerTimeTube F)
    {k : ℕ} (b : Fin k→ℂ) (v : Fin k→ℝ) (f : 𝓢(RelativeVariables k,ℂ))
    (e : ℝ) (he : rayCutoff b v (e:ℂ)∈positiveProductTube k) :
    HasDerivAt (fun s : ℝ => IndependentTestedPairing K f (rayCutoff b v (s:ℂ)))
      (I*IndependentTestedPairing K (timeDirectionGradient (vectorTimeDirection v) f) (rayCutoff b v (e:ℂ))) e := by
  let B := rayCutoff b v (e:ℂ)
  let D := I*IndependentTestedPairing K (timeDirectionGradient (vectorTimeDirection v) f) B
  let E (s : ℝ) := s-e
  have hE : HasDerivAt E 1 e := (hasDerivAt_id e).sub_const e
  have hB : HasDerivAt (fun t : ℝ => IndependentTestedPairing K f (rayCutoff B v (t:ℂ))) D (E e) := by
    simpa only [E,sub_self] using independent_Wick_real_derivative_at_zero K B v he f
  have h := hB.scomp e hE
  have hZ (s : ℝ) : rayCutoff B v ((s-e:ℝ):ℂ)=rayCutoff b v (s:ℂ) := by
    unfold B
    rw [rayCutoff_add,←Complex.ofReal_add,show e+(s-e)=s by ring]
  simpa only [Function.comp_def,E,one_smul,hZ] using h

private theorem vectorCutoff_growth_explicit {F : ScalarFamily} (K : TemperedSchwingerTimeTube F)
    (M : ℕ) (A B : ℝ) (hA : 0 < A)
    (hT : ∀ k z,z∈positiveProductTube k → ∀ x,
      ‖K.eval k z x‖ ≤ A * Real.exp (B*(k:ℝ)^2) *
        (((1+‖x‖) * (1+∑ j, ‖z j‖) * (1+∑ j, (z j).re⁻¹))^(M*k))) :
    ∀ (k : ℕ) (e : Fin k→ℝ) (δ : ℝ),δ∈Ioc (0:ℝ) 1 →
        (∀ i,δ≤e i) → (∀ i,e i≤2) → ∀ w : RelativeVariables k,
          ‖independentRegulatedValue K (realVectorCutoff e) w‖ ≤
            (A*Real.exp (B*(k:ℝ)^2)*((1+(k:ℝ)*(2+1))*(1+(k:ℝ)))^(M*k))*
              (δ⁻¹)^(M*k)*(1+‖w‖)^(2*M*k) := by
  let D (k : ℕ) : ℝ := (1+(k:ℝ)*(2+1))*(1+(k:ℝ))
  let C (k : ℕ) : ℝ := A*Real.exp (B*(k:ℝ)^2)*(D k)^(M*k)
  intro k e δ hδ hl hu w
  let q := realVectorCutoff e
  let z := independentTimeShift q w
  have hlq (i : Fin k) : δ≤(q i).re := hl i
  have he (i : Fin k) : 0<e i := hδ.1.trans_le (hl i)
  have huq (i : Fin k) : ‖q i‖≤2 := by
    change ‖(e i:ℂ)‖≤2
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (he i).le]
    exact hu i
  have hz (i : Fin k) : 0<(z i).re := by change 0<(independentTimeShift q w i).re; rw [independentTimeShift_re]; exact he i
  have h1 := independentRegulator_compact_bounds (by norm_num) hδ.1 hlq huq w
  have hi : 1≤δ⁻¹ := by simpa only [inv_one] using inv_anti₀ hδ.1 hδ.2
  have hI : ((1+(k:ℝ)*(2+1))*(1+(k:ℝ)*δ⁻¹)) ≤ D k*δ⁻¹ := by
    have hX : 1+(k:ℝ)*δ⁻¹≤(1+(k:ℝ))*δ⁻¹ := by
      rw [add_mul,one_mul]
      exact add_le_add hi le_rfl
    calc
      _ ≤ (1+(k:ℝ)*(2+1))*((1+(k:ℝ))*δ⁻¹) := mul_le_mul_of_nonneg_left hX (by positivity)
      _ = _ := by unfold D; ring
  have hS : 0≤1+∑ i,(z i).re⁻¹ :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => inv_nonneg.mpr (hz i).le)
  have hp : 0≤(1+‖w.2‖)*(1+∑ i,‖z i‖)*(1+∑ i,(z i).re⁻¹) := by positivity
  have h1' : (1+‖w.2‖)*(1+∑ i,‖z i‖)*(1+∑ i,(z i).re⁻¹)≤
     (D k*δ⁻¹)*(1+‖w‖)^2 :=
    h1.trans (mul_le_mul_of_nonneg_right hI (by positivity))
  calc
    ‖independentRegulatedValue K q w‖≤_ := hT k z hz w.2
    _ ≤ (A*Real.exp (B*(k:ℝ)^2))*((D k*δ⁻¹)*(1+‖w‖)^2)^(M*k) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp h1' _) (by positivity)
    _ = _ := by
      change (A*Real.exp (B*(k:ℝ)^2))*((D k*δ⁻¹)*(1+‖w‖)^2)^(M*k)=C k*(δ⁻¹)^(M*k)*(1+‖w‖)^(2*M*k)
      dsimp only [C]
      rw [mul_pow,mul_pow,←pow_mul]
      ring


private theorem vectorCutoff_small_growth {F : ScalarFamily} (K : TemperedSchwingerTimeTube F) :
    ∃ (M : ℕ) (C : ℕ→ℝ), 0<M ∧ (∀ k,0<C k) ∧
      ∀ (k : ℕ) (e : Fin k→ℝ) (δ : ℝ),δ∈Ioc (0:ℝ) 1 →
        (∀ i,δ≤e i) → (∀ i,e i≤2) → ∀ w : RelativeVariables k,
          ‖independentRegulatedValue K (realVectorCutoff e) w‖ ≤ C k*(δ⁻¹)^(M*k)*(1+‖w‖)^(2*M*k) := by
  obtain ⟨M,A,B,hM,hA,hB,hT⟩ := K.linear_tube_growth
  let D (k : ℕ) : ℝ := (1+(k:ℝ)*(2+1))*(1+(k:ℝ))
  let C (k : ℕ) : ℝ := A*Real.exp (B*(k:ℝ)^2)*(D k)^(M*k)
  exact ⟨M,C,hM,(fun k => by dsimp [C,D]; positivity),vectorCutoff_growth_explicit K M A B hA hT⟩

#print axioms independent_Wick_real_derivative
#print axioms vectorCutoff_small_growth
end OSWActualTemporalBoundary
noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology SchwartzMap BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
namespace OSWActualTemporalBoundary

private def plusCutoff {k : ℕ} (o : Fin k→ℝ) (e : ℝ) : Fin k→ℝ := fun i => o i+e

private theorem plusCutoff_ray {k : ℕ} (o : Fin k→ℝ) (e : ℝ) :
    rayCutoff (realVectorCutoff o) (fun _ => 1) (e:ℂ)=realVectorCutoff (plusCutoff o e) := by
  funext i
  simp [rayCutoff,realVectorCutoff,plusCutoff]

private def scaledOffsetWickRay {F : ScalarFamily} (K : TemperedSchwingerTimeTube F)
    {k : ℕ} (o : Fin k→ℝ) (f : 𝓢(RelativeVariables k,ℂ)) (s : ℝ) :=
  IndependentTestedPairing K f (realVectorCutoff (plusCutoff o (s/2)))

private theorem offset_Wick_polynomial_integral_bound {F : ScalarFamily}
    (K : TemperedSchwingerTimeTube F) {M : ℕ} {C : ℕ→ℝ}
    (hG : ∀ (k : ℕ) (e : Fin k→ℝ) (δ : ℝ),δ∈Ioc (0:ℝ) 1 →
        (∀ i,δ≤e i) → (∀ i,e i≤2) → ∀ w : RelativeVariables k,
          ‖independentRegulatedValue K (realVectorCutoff e) w‖ ≤ C k*(δ⁻¹)^(M*k)*(1+‖w‖)^(2*M*k))
    {k : ℕ} (o : Fin k→ℝ) (ho : ∀ i,o i∈Icc (0:ℝ) 1)
    (f : 𝓢(RelativeVariables k,ℂ)) {e : ℝ} (he : e∈Ioc (0:ℝ) 1) :
    ‖IndependentTestedPairing K f (realVectorCutoff (plusCutoff o e))‖≤C k*(e⁻¹)^(M*k) *
      (∫ w,(1+‖w‖)^(2*M*k)*‖f w‖) := by
  let b := realVectorCutoff (plusCutoff o e)
  have hb : b∈positiveProductTube k :=
    realVectorCutoff_mem (fun i => add_pos_of_nonneg_of_pos (ho i).1 he.1)
  have h (w : RelativeVariables k) : ‖independentRegulatedValue K b w‖≤
      C k*(e⁻¹)^(M*k)*(1+‖w‖)^(2*M*k) :=
    hG k (plusCutoff o e) e he (fun i => le_add_of_nonneg_left (ho i).1)
      (fun i => by have hi := (ho i).2; have hend := he.2; dsimp [plusCutoff]; linarith) w
  have hi := (Schwartz_integrable_polyweight k (2*M*k) f).const_mul (C k*(e⁻¹)^(M*k))
  have hB (w : RelativeVariables k) : ‖independentRegulatedValue K b w*f w‖≤
      C k*(e⁻¹)^(M*k)*((1+‖w‖)^(2*M*k)*‖f w‖) := by
    rw [norm_mul,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (h w) (norm_nonneg _)
  have hf := hi.mono' (((independentRegulated_continuous K hb).mul f.continuous).aestronglyMeasurable)
    (Eventually.of_forall hB)
  unfold IndependentTestedPairing
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [←integral_const_mul]
  exact integral_mono_ae hf.norm hi (Eventually.of_forall hB)

private theorem scaledOffsetWickRay_deriv {F : ScalarFamily}
    (K : TemperedSchwingerTimeTube F) {k : ℕ} (o : Fin k→ℝ) (ho : ∀ i,o i∈Icc (0:ℝ) 1)
    (f : 𝓢(RelativeVariables k,ℂ)) {s : ℝ} (hs : s∈Ioo (0:ℝ) 2) :
    HasDerivAt (scaledOffsetWickRay K o f) ((I/2)*scaledOffsetWickRay K o (allTimeDerivCLM k f) s) s := by
  let v : Fin k→ℝ := fun _ => 1
  have hZ : rayCutoff (realVectorCutoff o) v ((s/2:ℝ):ℂ)∈positiveProductTube k := by
    rw [plusCutoff_ray]
    exact realVectorCutoff_mem (fun i => add_pos_of_nonneg_of_pos (ho i).1 (by linarith [hs.1]))
  have hF := independent_Wick_real_derivative K (realVectorCutoff o) v f (s/2) hZ
  have hS : HasDerivAt (fun x : ℝ => x/2) (1/2) s := (hasDerivAt_id s).div_const 2
  have h := hF.scomp s hS
  have hA : timeDirectionGradient (vectorTimeDirection v)=allTimeDerivCLM k := rfl
  have heq : (fun x : ℝ => IndependentTestedPairing K f (rayCutoff (realVectorCutoff o) v ((x/2:ℝ):ℂ))) =
      scaledOffsetWickRay K o f := by
    funext x
    simp only [scaledOffsetWickRay,plusCutoff_ray,v]
  have h' : HasDerivAt (scaledOffsetWickRay K o f)
      ((1/2:ℝ) • (I*scaledOffsetWickRay K o (allTimeDerivCLM k f) s)) s := by
    unfold scaledOffsetWickRay
    simpa only [Function.comp_def,hA,plusCutoff_ray,v] using h
  convert h' using 1
  rw [Complex.real_smul,show ((1/2:ℝ):ℂ)=(1/2:ℂ) by norm_num]
  ring

private theorem scaledOffsetWickRay_smooth {F : ScalarFamily}
    (K : TemperedSchwingerTimeTube F) {k : ℕ} (o : Fin k→ℝ) (ho : ∀ i,o i∈Icc (0:ℝ) 1)
    (f : 𝓢(RelativeVariables k,ℂ)) (p : ℕ) (s : ℝ) (hs : 0<s) :
    ContDiffAt ℝ (p+1:ℕ) (scaledOffsetWickRay K o f) s := by
  let v : Fin k→ℝ := fun _ => 1
  have hp : ((s/2:ℝ):ℂ)∈rayEnd (realVectorCutoff o) v := by
    change rayCutoff (realVectorCutoff o) v ((s/2:ℝ):ℂ)∈positiveProductTube k
    rw [plusCutoff_ray]
    exact realVectorCutoff_mem (fun i => add_pos_of_nonneg_of_pos (ho i).1 (by linarith))
  have hD := (independent_Wick_pairing_hol K f (realVectorCutoff o) v).analyticAt
    ((independent_Wick_rayEnd_open (realVectorCutoff o) v).mem_nhds hp)
  have hP := hD.contDiffAt (n:=(p+1:ℕ))
  have hDiv : ContDiffAt ℝ (p+1:ℕ) (fun z : ℝ => z/2) s := by fun_prop
  have hC : ContDiffAt ℝ (p+1:ℕ) (fun t : ℝ => ((t/2:ℝ):ℂ)) s :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp s hDiv
  unfold scaledOffsetWickRay
  simpa only [Function.comp_def,plusCutoff_ray,v] using
    (hP.restrict_scalars ℝ).comp s hC

private theorem scaledOffsetWickRay_iteratedDeriv {F : ScalarFamily}
    (K : TemperedSchwingerTimeTube F) {k : ℕ} (o : Fin k→ℝ)
    (ho : ∀ i,o i∈Icc (0:ℝ) 1) (f : 𝓢(RelativeVariables k,ℂ)) (n : ℕ) :
    ∀ s∈Ioo (0:ℝ) 2,iteratedDeriv n (scaledOffsetWickRay K o f) s =
      (I/2)^n*scaledOffsetWickRay K o (iteratedTimeTests f n) s := by
  induction n with
  | zero => simp [iteratedTimeTests]
  | succ n ih =>
    intro s hs
    have hN : (fun v => (I/2)^n*scaledOffsetWickRay K o (iteratedTimeTests f n) v) =ᶠ[𝓝 s]
        iteratedDeriv n (scaledOffsetWickRay K o f) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with v hv
      exact (ih v hv).symm
    have h := ((scaledOffsetWickRay_deriv K o ho (iteratedTimeTests f n) hs).const_mul ((I/2)^n)).congr_of_eventuallyEq hN.symm
    simpa only [iteratedDeriv_succ,iteratedTimeTests,pow_succ,mul_assoc] using h.deriv

private theorem actual_Wick_offset_cutoff_uniform {F : ScalarFamily}
    (K : TemperedSchwingerTimeTube F) (k : ℕ) :
    ∃ B : 𝓢(RelativeVariables k,ℂ)→ℝ, Continuous B ∧ B 0=0 ∧
      ∀ (o : Fin k→ℝ),(∀ i,o i∈Icc (0:ℝ) 1) → ∀ f (e : ℝ),e∈Ioc (0:ℝ) (1/2) →
        ‖IndependentTestedPairing K f (realVectorCutoff (plusCutoff o e))‖≤B f := by
  obtain ⟨M,C,_,hC,hG⟩ := vectorCutoff_small_growth K
  let p := M*k
  obtain ⟨b,hbc,hb0,hb⟩ := weightedSchwartzL1_continuous_bound k (2*M*k)
  let D := C k*(2:ℝ)^p
  have hD : 0≤D := by dsimp [D]; have := hC k; positivity
  let q (j : ℕ) (f : 𝓢(RelativeVariables k,ℂ)) := b (iteratedTimeTests f j)
  have htc (j : ℕ) : Continuous (fun f : 𝓢(RelativeVariables k,ℂ) => iteratedTimeTests f j) := by
    induction j with
    | zero => exact continuous_id
    | succ j ih => exact (allTimeDerivCLM k).continuous.comp ih
  have ht0 (j : ℕ) : iteratedTimeTests (0 : 𝓢(RelativeVariables k,ℂ)) j=0 := by
    induction j with
    | zero => rfl
    | succ j ih => simp only [iteratedTimeTests,ih,map_zero]
  have hqc (j : ℕ) : Continuous (q j) := hbc.comp (htc j)
  have hq0 (j : ℕ) : q j 0=0 := by simp only [q,ht0,hb0]
  have hq (j : ℕ) (f : 𝓢(RelativeVariables k,ℂ)) : 0≤q j f :=
    (integral_nonneg (fun _ => by positivity)).trans (hb (iteratedTimeTests f j))
  let B (f : 𝓢(RelativeVariables k,ℂ)) :=
    (∑ j ∈ Finset.range (p+1), (j.factorial:ℝ)⁻¹*(D*q j f)) + (p.factorial:ℝ)⁻¹*(D*q (p+1) f)
  have hB : Continuous B := by
    apply Continuous.add
    · apply continuous_finset_sum
      intro j hj
      exact continuous_const.mul (continuous_const.mul (hqc j))
    · exact continuous_const.mul (continuous_const.mul (hqc (p+1)))
  refine ⟨B,hB,by simp [B,hq0],?_⟩
  intro o ho f e he
  have hDerv (j : ℕ) (s : ℝ) (hs : s∈Ioc (0:ℝ) 1) :
      ‖iteratedFDeriv ℝ j (scaledOffsetWickRay K o f) s‖≤ (D*q j f)*(s⁻¹)^p := by
    have hm : s∈Ioo (0:ℝ) 2 := ⟨hs.1,lt_of_le_of_lt hs.2 (by norm_num)⟩
    have hn : s/2∈Ioc (0:ℝ) 1 := ⟨by linarith [hs.1],by linarith [hs.2]⟩
    have hPow : ‖(I/2:ℂ)^j‖≤1 := by
      rw [norm_pow,norm_div,Complex.norm_I]
      apply pow_le_one₀ (by positivity)
      norm_num
    have hX := offset_Wick_polynomial_integral_bound K hG o ho (iteratedTimeTests f j) hn
    have hCp : 0≤C k*(s/2)⁻¹^p :=
      mul_nonneg (hC k).le (pow_nonneg (inv_nonneg.mpr (by linarith [hs.1])) _)
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,scaledOffsetWickRay_iteratedDeriv K o ho f _ _ hm,norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) hPow).trans (hX.trans ?_)
    refine (mul_le_mul_of_nonneg_left (hb (iteratedTimeTests f j)) hCp).trans_eq ?_
    change C k*(s/2)⁻¹^p*q j f=(C k*2^p*q j f)*s⁻¹^p
    rw [inv_div,div_eq_mul_inv,mul_pow]
    ring
  have hs : 2*e∈Ioc (0:ℝ) 1 := ⟨by linarith [he.1],by linarith [he.2]⟩
  have h := OSWPolynomialBoundary.polynomial_ray_taylor_uniform_bound (scaledOffsetWickRay K o f) p
    (fun s hs => scaledOffsetWickRay_smooth K o ho f p s hs) (mul_nonneg hD (hq (p+1) f)) (hDerv (p+1)) (2*e) hs
  have h' (j : ℕ) : ‖iteratedFDeriv ℝ j (scaledOffsetWickRay K o f) 1‖≤D*q j f := by
    simpa only [inv_one,one_pow,mul_one] using hDerv j 1 ⟨zero_lt_one,le_rfl⟩
  have heq : scaledOffsetWickRay K o f (2*e)=IndependentTestedPairing K f (realVectorCutoff (plusCutoff o e)) := by
    unfold scaledOffsetWickRay
    rw [show 2*e/2=e by ring]
  rw [←heq]
  refine h.trans (add_le_add ?_ le_rfl)
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h' j)
    (inv_nonneg.mpr (Nat.cast_nonneg j.factorial))


#print axioms actual_Wick_offset_cutoff_uniform
end OSWActualTemporalBoundary
noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology SchwartzMap BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
namespace OSWActualTemporalBoundary

private def smallCutoffCube (k : ℕ) : Set (Fin k→ℝ) :=
  {e | ∀ i, e i∈Ioc (0:ℝ) (1/2)}

def positiveRealCutoffs (k : ℕ) : Set (Fin k→ℝ) :=
  {e | ∀ i,0<e i}

private theorem actual_Wick_vector_cutoff_uniform {F : ScalarFamily}
    (K : TemperedSchwingerTimeTube F) (k : ℕ) :
    ∃ B : 𝓢(RelativeVariables k,ℂ)→ℝ, Continuous B ∧ B 0=0 ∧
      ∀ f e, e∈smallCutoffCube k → ‖IndependentTestedPairing K f (realVectorCutoff e)‖≤B f := by
  obtain ⟨B,hBc,hB0,hB⟩ := actual_Wick_offset_cutoff_uniform K k
  refine ⟨B,hBc,hB0,?_⟩
  intro f e he
  let D := 1+∑ i,(e i)⁻¹
  have hp (i : Fin k) : 0<e i := (he i).1
  have hq (i : Fin k) : e i≤1/2 := (he i).2
  have hs : 0≤∑ i,(e i)⁻¹ := Finset.sum_nonneg fun i _ => inv_nonneg.mpr (hp i).le
  have hD : 0<D := by dsimp [D]; positivity
  let m := (2*D)⁻¹
  have hm : 0<m := inv_pos.mpr (mul_pos zero_lt_two hD)
  have hm' : m≤1/2 := by
    change (2*D)⁻¹≤(1/2:ℝ)
    rw [one_div]
    exact inv_anti₀ zero_lt_two (by dsimp [D]; linarith)
  have hm_e (i : Fin k) : m≤e i := by
    have hi : (e i)⁻¹≤∑ j,(e j)⁻¹ :=
      Finset.single_le_sum (f:=fun j => (e j)⁻¹) (fun j _ => inv_nonneg.mpr (hp j).le) (Finset.mem_univ i)
    have hi' : (e i)⁻¹<2*D := by dsimp [D]; linarith
    calc
      m ≤ ((e i)⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr (hp i)) hi'.le
      _ = e i := inv_inv _
  let o (i : Fin k) := e i-m
  have ho (i : Fin k) : o i∈Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (hm_e i),by dsimp [o]; linarith [hq i]⟩
  have hEq : plusCutoff o m=e := by funext i; exact sub_add_cancel _ _
  simpa only [hEq] using hB o ho f m ⟨hm,hm'⟩

private theorem timeDirectionGradient_vector_continuous {k : ℕ} (f : 𝓢(RelativeVariables k,ℂ)) :
    Continuous (fun v : Fin k→ℝ => timeDirectionGradient (vectorTimeDirection v) f) := by
  classical
  have hVec (v : Fin k→ℝ) :
      vectorTimeDirection v = ∑ i : Fin k, v i • vectorTimeDirection (Pi.single i 1) := by
    apply Prod.ext
    · funext j
      change v j = (∑ i : Fin k, v i • vectorTimeDirection (Pi.single i 1)).1 j
      rw [show (∑ i : Fin k, v i • vectorTimeDirection (Pi.single i 1)).1 =
          ∑ i : Fin k, v i • (Pi.single i (1:ℝ)) from
          map_sum (ContinuousLinearMap.fst ℝ (Fin k→ℝ) (Fin k→SpatialGap)) _ _]
      rw [Finset.sum_apply,Finset.sum_eq_single j]
      · simp
      · intro i _ h
        simp [Pi.single_apply,Ne.symm h,h]
      · simp
    · change (0:Fin k→SpatialGap)=(∑ i : Fin k, v i • vectorTimeDirection (Pi.single i 1)).2
      rw [show (∑ i : Fin k, v i • vectorTimeDirection (Pi.single i 1)).2 =
          ∑ i : Fin k, v i • (0:Fin k→SpatialGap) from
          map_sum (ContinuousLinearMap.snd ℝ (Fin k→ℝ) (Fin k→SpatialGap)) _ _]
      simp
  have hEq : (fun v : Fin k→ℝ => timeDirectionGradient (vectorTimeDirection v) f) =
      fun v => ∑ i : Fin k, v i • timeDirectionGradient (vectorTimeDirection (Pi.single i 1)) f := by
    funext v
    ext w
    simp only [timeDirectionGradient,ContinuousLinearMap.comp_apply,SchwartzMap.evalCLM_apply_apply,
      SchwartzMap.fderivCLM_apply,SchwartzMap.sum_apply,SchwartzMap.smul_apply]
    rw [hVec v,map_sum]
    exact Finset.sum_congr rfl (fun i _ => map_smul ..)
  rw [hEq]
  exact continuous_finset_sum _ (fun i _ => (continuous_apply i).smul continuous_const)

private theorem timeDirectionGradient_zero {k : ℕ} (f : 𝓢(RelativeVariables k,ℂ)) :
    timeDirectionGradient (vectorTimeDirection (0:Fin k→ℝ)) f=0 := by
  ext w
  simp only [timeDirectionGradient,vectorTimeDirection,ContinuousLinearMap.comp_apply,
    SchwartzMap.evalCLM_apply_apply,SchwartzMap.fderivCLM_apply,SchwartzMap.zero_apply]
  exact map_zero _

private theorem independent_Wick_cube_comparison {F : ScalarFamily} (K : TemperedSchwingerTimeTube F)
    {k : ℕ} (B : 𝓢(RelativeVariables k,ℂ)→ℝ)
    (hB : ∀ f e,e∈smallCutoffCube k → ‖IndependentTestedPairing K f (realVectorCutoff e)‖≤B f)
    (f : 𝓢(RelativeVariables k,ℂ)) {e u : Fin k→ℝ} (he : e∈smallCutoffCube k) (hu : u∈smallCutoffCube k) :
    ‖IndependentTestedPairing K f (realVectorCutoff u)-
      IndependentTestedPairing K f (realVectorCutoff e)‖ ≤ B (timeDirectionGradient (vectorTimeDirection (u-e)) f) := by
  let v := u-e
  let g := timeDirectionGradient (vectorTimeDirection v) f
  let a (s : ℝ) : Fin k→ℝ := fun i => e i+s*(v i)
  have ha (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : a s∈smallCutoffCube k := by
    intro i
    have hc := (convex_Ioc (𝕜:=ℝ) (0:ℝ) (1/2)) (he i) (hu i)
      (show 0≤1-s from sub_nonneg.mpr hs.2) hs.1 (show 1-s+s=1 by ring)
    have hEq : (1-s) • e i+s • u i=a s i := by
      simp only [smul_eq_mul,a,v,Pi.sub_apply]
      ring
    rwa [hEq] at hc
  let b := realVectorCutoff e
  let J (s : ℝ) := IndependentTestedPairing K f (rayCutoff b v (s:ℂ))
  let J' (s : ℝ) := I*IndependentTestedPairing K g (rayCutoff b v (s:ℂ))
  have hz (s : ℝ) : rayCutoff b v (s:ℂ)=realVectorCutoff (a s) := by
    funext i
    simp [b,rayCutoff,realVectorCutoff,a,v]
  have hJ (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : HasDerivWithinAt J (J' s) (Icc 0 1) s := by
    have hp : rayCutoff b v (s:ℂ)∈positiveProductTube k := by
      rw [hz]
      exact realVectorCutoff_mem (fun i => (ha s hs i).1)
    exact (independent_Wick_real_derivative K b v f s hp).hasDerivWithinAt
  have hJ' (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : ‖J' s‖≤B g := by
    unfold J'
    rw [norm_mul,Complex.norm_I,one_mul,hz]
    exact hB g _ (ha s hs)
  have he0 : a 0=e := by funext i; simp [a]
  have hu1 : a 1=u := by funext i; simp [a,v]
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hJ hJ' (convex_Icc (0:ℝ) 1)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  simpa only [J,hz,he0,hu1,sub_zero,norm_one,mul_one,g,v] using h

/-- Genuine joint cutoff boundary on the full product of the
independent physical positive time regulators. The result is the
same continuous Schwartz functional as the common ray. -/
theorem actual_Wick_independent_cutoff_distribution {F : ScalarFamily}
    (K : TemperedSchwingerTimeTube F) (k : ℕ) :
    ∃ W : 𝓢(RelativeVariables k,ℂ)→L[ℂ]ℂ,
      ∀ f,Tendsto (fun e : Fin k→ℝ => IndependentTestedPairing K f (realVectorCutoff e))
        (𝓝[positiveRealCutoffs k] (0:Fin k→ℝ)) (𝓝 (W f)) := by
  obtain ⟨W,hW⟩ := actual_Wick_common_cutoff_distribution K k
  obtain ⟨B,hBc,hB0,hB⟩ := actual_Wick_vector_cutoff_uniform K k
  refine ⟨W,?_⟩
  intro f
  let N := 𝓝[positiveRealCutoffs k] (0:Fin k→ℝ)
  let U (e : Fin k→ℝ) := IndependentTestedPairing K f (realVectorCutoff e)
  let M (v : Fin k→ℝ) := B (timeDirectionGradient (vectorTimeDirection v) f)
  have hM : Continuous M := hBc.comp (timeDirectionGradient_vector_continuous f)
  have hM0 : M 0=0 := by unfold M; rw [timeDirectionGradient_zero,hB0]
  have hL (e : Fin k→ℝ) (he : e∈smallCutoffCube k) : ‖U e-W f‖≤M e := by
    let l : Filter ℝ := 𝓝[>] (0:ℝ)
    haveI : l.NeBot := by dsimp [l]; infer_instance
    have hE : ∀ᶠ t in l, t∈Ioc (0:ℝ) (1/2) := by
      filter_upwards [self_mem_nhdsWithin (a:=0) (s:=Ioi (0:ℝ)),
        nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1/2))] with t ht hlt
      exact ⟨ht,hlt.le⟩
    have hT : Tendsto (fun t : ℝ => ‖U e-U (fun _ => t)‖) l (𝓝 ‖U e-W f‖) :=
      (tendsto_const_nhds.sub (hW f)).norm
    have hV : Continuous (fun t : ℝ => e-(fun _ : Fin k => t)) :=
      continuous_const.sub (continuous_pi (fun _ => continuous_id))
    have hV₀ : (fun t : ℝ => e-(fun _ : Fin k => t)) 0=e := by funext i; simp
    have hT' : Tendsto (fun t : ℝ => M (e-(fun _ => t))) l (𝓝 (M e)) := by
      have ht := ((hM.comp hV).continuousAt (x:=0)).tendsto.mono_left
        (show l≤𝓝 0 from nhdsWithin_le_nhds)
      have e' : M (e-(fun _ : Fin k=> (0:ℝ)))=M e := congrArg M hV₀
      simpa only [Function.comp_def,e'] using ht
    exact le_of_tendsto_of_tendsto hT hT'
      (hE.mono fun t ht => independent_Wick_cube_comparison K B hB f (fun _ => ht) he)
  have hSmall : ∀ᶠ e in N, e∈smallCutoffCube k := by
    let Q : Set (Fin k→ℝ) := ⋂ i,{e | e i<1/2}
    have hQ : IsOpen Q := isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i) continuous_const
    have hQ₀ : (0:Fin k→ℝ)∈Q := mem_iInter.mpr (fun _ => by norm_num)
    filter_upwards [self_mem_nhdsWithin (s:=positiveRealCutoffs k) (a:=(0:Fin k→ℝ)),
      nhdsWithin_le_nhds (hQ.mem_nhds hQ₀)] with e he hqe
    exact fun i => ⟨he i,(mem_iInter.mp hqe i).le⟩
  have hMn : Tendsto M N (𝓝 0) := by
    simpa only [hM0] using (hM.continuousAt (x:=0)).tendsto.mono_left (show N≤𝓝 0 from nhdsWithin_le_nhds)
  apply tendsto_iff_norm_sub_tendsto_zero.2
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (hSmall.mono hL) hMn

#print axioms actual_Wick_vector_cutoff_uniform
#print axioms independent_Wick_cube_comparison
#print axioms actual_Wick_independent_cutoff_distribution
end OSWActualTemporalBoundary
noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology SchwartzMap BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
namespace OSWActualTemporalBoundary

def pairCutoffR (m n : ℕ) (u : ℝ×ℝ) : Fin (m+(n+1))→ℝ :=
  Fin.append (fun _ : Fin m => u.1) (Fin.cons (u.1+u.2) (fun _ : Fin n => u.2))

private theorem pairCutoffR_cont (m n : ℕ) : Continuous (pairCutoffR m n) := by
  apply continuous_pi
  intro i
  refine Fin.addCases (fun j : Fin m => ?_) (fun j : Fin (n+1) => ?_) i
  · simpa only [pairCutoffR,Fin.append_left] using
      (continuous_fst : Continuous (Prod.fst : ℝ×ℝ→ℝ))
  · refine Fin.cases ?_ (fun j => ?_) j
    · simpa only [pairCutoffR,Fin.append_right,Fin.cons_zero] using
        (show Continuous (fun u : ℝ×ℝ => u.1+u.2) from continuous_fst.add continuous_snd)
    · simpa only [pairCutoffR,Fin.append_right,Fin.cons_succ] using
        (continuous_snd : Continuous (Prod.snd : ℝ×ℝ→ℝ))

private theorem pairCutoffR_zero (m n : ℕ) : pairCutoffR m n (0,0)=0 := by
  funext i
  refine Fin.addCases (fun j : Fin m => ?_) (fun j : Fin (n+1) => ?_) i
  · simp only [pairCutoffR,Fin.append_left,Pi.zero_apply]
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp only [pairCutoffR,Fin.append_right,Fin.cons_zero,add_zero,Pi.zero_apply]
    · simp only [pairCutoffR,Fin.append_right,Fin.cons_succ,Pi.zero_apply]

private theorem pairCutoffR_pos (m n : ℕ) (u : ℝ×ℝ) (ha : 0<u.1) (hb : 0<u.2) :
    pairCutoffR m n u∈positiveRealCutoffs (m+(n+1)) := by
  intro i
  refine Fin.addCases (fun j : Fin m => ?_) (fun j : Fin (n+1) => ?_) i
  · simpa only [pairCutoffR,Fin.append_left] using ha
  · refine Fin.cases ?_ (fun j => ?_) j
    · simpa only [pairCutoffR,Fin.append_right,Fin.cons_zero] using add_pos ha hb
    · simpa only [pairCutoffR,Fin.append_right,Fin.cons_succ] using hb

/-- Both independently vanishing packet cutoffs are legitimate
independent regulators for the true common Wightman test. -/
theorem pairCutoffR_tendsto (m n : ℕ) :
    Tendsto (pairCutoffR m n) ((𝓝[>] (0:ℝ)) ×ˢ (𝓝[>] (0:ℝ)))
      (𝓝[positiveRealCutoffs (m+(n+1))] (0:Fin (m+(n+1))→ℝ)) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have hprod : Tendsto (fun u : ℝ×ℝ => u) ((𝓝[>] (0:ℝ)) ×ˢ (𝓝[>] (0:ℝ))) (𝓝 ((0:ℝ),(0:ℝ))) :=
      (tendsto_fst.mono_right (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ)≤𝓝 0)).prodMk_nhds
        (tendsto_snd.mono_right (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ)≤𝓝 0))
    simpa only [pairCutoffR_zero,Function.comp_def] using
      (((pairCutoffR_cont m n).continuousAt (x:=((0:ℝ),(0:ℝ)))).tendsto.comp hprod)
  · filter_upwards [tendsto_fst.eventually_mem (self_mem_nhdsWithin : Ioi (0:ℝ)∈𝓝[>] 0),
      tendsto_snd.eventually_mem (self_mem_nhdsWithin : Ioi (0:ℝ)∈𝓝[>] 0)] with u hu hv
    exact pairCutoffR_pos m n u hu hv

theorem actual_Wick_two_packet_cutoffs {F : ScalarFamily} (K : TemperedSchwingerTimeTube F) :
    ∃ W : ∀ k, 𝓢(RelativeVariables k,ℂ)→L[ℂ]ℂ,
      ∀ m n f, Tendsto (fun v : ℝ×ℝ =>
        IndependentTestedPairing K f (realVectorCutoff (pairCutoffR m n v)))
        ((𝓝[>] (0:ℝ)) ×ˢ (𝓝[>] (0:ℝ))) (𝓝 (W (m+(n+1)) f)) := by
  choose W hW using fun k => actual_Wick_independent_cutoff_distribution K k
  exact ⟨W,fun m n f => (hW _ f).comp (pairCutoffR_tendsto m n)⟩

#print axioms actual_Wick_two_packet_cutoffs
end OSWActualTemporalBoundary
noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology SchwartzMap BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open OSWActualTemporalBoundary
namespace OSWActualTemporalBoundary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [(volume : Measure E).IsAddHaarMeasure]

/-- Read the signed real relative time gaps and spatial relative gaps
directly from a test space. The lift is a real time translation on that
space with exactly the specified gap advance and no spatial effect. -/
structure WickGapChart (k : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  read : E→L[ℝ]RelativeVariables k
  lift : (Fin k→ℝ)→L[ℝ]E
  read_lift : ∀ v,read (lift v)=vectorTimeDirection v

def ambientRegulatedValue {F : ScalarFamily} (K : TemperedSchwingerTimeTube F)
    {k : ℕ} (D : WickGapChart k E) (q : Fin k→ℂ) (x : E) : ℂ :=
  independentRegulatedValue K q (D.read x)

def ambientTestedPairing {F : ScalarFamily} (K : TemperedSchwingerTimeTube F)
    {k : ℕ} (D : WickGapChart k E) (f : 𝓢(E,ℂ)) (q : Fin k→ℂ) : ℂ :=
  ∫ x,ambientRegulatedValue K D q x*f x

private theorem ambient_regulator_weight {k p : ℕ} (D : WickGapChart k E) (x : E) :
    (1+‖D.read x‖)^p≤(1+‖D.read‖)^p*(1+‖x‖)^p := by
  rw [←mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have h := D.read.le_opNorm x
  nlinarith [norm_nonneg x,norm_nonneg D.read]

private theorem ambient_regulator_continuous {F : ScalarFamily} (K : TemperedSchwingerTimeTube F)
    {k : ℕ} (D : WickGapChart k E) {q : Fin k→ℂ} (hq : q∈positiveProductTube k) :
    Continuous (ambientRegulatedValue K D q) :=
  (independentRegulated_continuous K hq).comp D.read.continuous

private theorem ambient_regulator_joint {F : ScalarFamily} (K : TemperedSchwingerTimeTube F)
    {k : ℕ} (D : WickGapChart k E) :
    ContinuousOn (fun w : (Fin k→ℂ)×E => ambientRegulatedValue K D w.1 w.2)
      (positiveProductTube k ×ˢ (univ : Set E)) :=
  (independentRegulated_joint_cont K k).comp
    (continuous_fst.prodMk (D.read.continuous.comp continuous_snd)).continuousOn
    (fun w hw => ⟨hw.1,mem_univ _⟩)

theorem ambient_schwartz_integrable_polyweight (p : ℕ) (f : 𝓢(E,ℂ)) :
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

private theorem ambient_pair_hol {F : ScalarFamily} (K : TemperedSchwingerTimeTube F)
    {k : ℕ} (D : WickGapChart k E) (f : 𝓢(E,ℂ)) (b : Fin k→ℂ) (v : Fin k→ℝ) :
    DifferentiableOn ℂ (fun q => ambientTestedPairing K D f (rayCutoff b v q)) (rayEnd b v) := by
  intro q hq
  obtain ⟨d,r,hd,hr,hlo⟩ := ray_open_lowerBound b v hq
  let A := Metric.ball q r
  let R := ‖b‖+(‖q‖+r)*‖v‖
  have hR : 0≤R := by dsimp [R]; positivity
  obtain ⟨M,hM,hBound⟩ := independentRegulated_uniform_poly_bound K
  obtain ⟨C,hC,hB⟩ := hBound k R d hR hd
  let C' := C*(1+‖D.read‖)^(2*M*k)
  have hA : MapsTo (rayCutoff b v) A (positiveProductTube k) :=
    fun z hz i => hd.trans_le (hlo z hz i)
  let Y (z : ℂ) (w : E) := ambientRegulatedValue K D (rayCutoff b v z) w*f w
  let G (w : E) := C'*((1+‖w‖)^(2*M*k)*‖f w‖)
  have hG : Integrable G := (ambient_schwartz_integrable_polyweight (2*M*k) f).const_mul C'
  have hQ (z : ℂ) (hz : z∈A) (w : E) : ‖Y z w‖≤G w := by
    have hV : ‖ambientRegulatedValue K D (rayCutoff b v z) w‖≤ C'*(1+‖w‖)^(2*M*k) :=
      (hB _ (hlo z hz) (rayCutoff_norm_bound b v hr.le hz) (D.read w)).trans
        ((mul_le_mul_of_nonneg_left (ambient_regulator_weight D w) hC.le).trans_eq (by unfold C'; ring))
    unfold Y G
    rw [norm_mul,←mul_assoc]
    exact mul_le_mul_of_nonneg_right hV (norm_nonneg _)
  have hL : Continuous (fun p : ℂ×E => (rayCutoff b v p.1,p.2)) :=
    ((rayCutoff_continuous b v).comp continuous_fst).prodMk continuous_snd
  have hJ : ContinuousOn (fun p : ℂ×E => Y p.1 p.2) (A ×ˢ (univ : Set E)) :=
    ((ambient_regulator_joint K D).comp hL.continuousOn (fun p hp => ⟨hA hp.1,hp.2⟩)).mul
      (f.continuous.comp continuous_snd).continuousOn
  have hH (w : E) : DifferentiableOn ℂ (fun z => Y z w) A :=
    ((K.time_hol k (D.read w).2).comp (rayCutoff_holomorphic b v (D.read w)).differentiableOn
      (fun z hz => independentTimeShift_maps (hA hz) (D.read w))).mul (differentiableOn_const _)
  have hW := OSWIntegratedWickFamily.holomorphic_integrated_family_of_local_uniform_bound
    Metric.isOpen_ball Y hJ hH G hG hQ
  exact ((hW q (Metric.mem_ball_self hr)).differentiableAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).differentiableWithinAt

private theorem ambient_regulator_advance {F : ScalarFamily} (K : TemperedSchwingerTimeTube F)
    {k : ℕ} (D : WickGapChart k E) (f : 𝓢(E,ℂ)) (b : Fin k→ℂ) (v : Fin k→ℝ) (s : ℝ) :
    ambientTestedPairing K D f (rayCutoff b v (I*(s:ℂ)))=
      ∫ x,ambientRegulatedValue K D b x*f (x-s • D.lift v) := by
  let d := s • D.lift v
  let B (x : E) := ambientRegulatedValue K D b x*f (x-d)
  have hW (x : E) : ambientRegulatedValue K D (rayCutoff b v (I*(s:ℂ))) x =
      ambientRegulatedValue K D b (x+d) := by
    unfold ambientRegulatedValue independentRegulatedValue
    have hD : D.read (x+d)=D.read x+s • vectorTimeDirection v := by
      simp only [map_add,d,map_smul,D.read_lift]
    rw [hD]
    have hQ : (D.read x+s•vectorTimeDirection v).2=(D.read x).2 := by simp [vectorTimeDirection]
    rw [hQ]
    congr 1
    funext i
    have ht : (D.read x+s • vectorTimeDirection v).1 i=(D.read x).1 i+s*v i := rfl
    simp only [independentTimeShift,rayCutoff,ht,Complex.ofReal_add,Complex.ofReal_mul]
    ring
  unfold ambientTestedPairing
  simp only [hW]
  change (∫ x,ambientRegulatedValue K D b (x+d)*f x)=∫ x,B x
  have e : (fun x => ambientRegulatedValue K D b (x+d)*f x)=fun x => B (x+d) := by
    funext x
    simp only [B,add_sub_cancel_right]
  rw [e]
  exact integral_add_right_eq_self B d

#print axioms ambient_pair_hol
#print axioms ambient_regulator_advance
end OSWActualTemporalBoundary
noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology SchwartzMap BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
namespace OSWActualTemporalBoundary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [(volume : Measure E).IsAddHaarMeasure]

private theorem ambientSchwartz_rapid_constant (g : 𝓢(E,ℂ)) (r : ℕ) :
    ∃ A : ℝ,0≤A ∧ ∀ w,‖g w‖≤A*(1+‖w‖)^(-(r:ℝ)) := by
  let A := (2:ℝ)^r*(SchwartzMap.seminorm ℂ 0 0 g+SchwartzMap.seminorm ℂ r 0 g)
  refine ⟨A,by dsimp [A]; positivity,?_⟩
  intro w
  have h := pow_mul_le_of_le_of_pow_mul_le (k:=0) (l:=r) (norm_nonneg w) (norm_nonneg (g w))
    (SchwartzMap.norm_le_seminorm ℂ g w) (by simpa using SchwartzMap.norm_pow_mul_le_seminorm ℂ g r w)
  simpa only [pow_zero,one_mul,A] using h

def ambientGradient (d : E) :
    𝓢(E,ℂ)→L[ℂ]𝓢(E,ℂ) :=
  (SchwartzMap.evalCLM ℂ (E) ℂ d).comp
    (SchwartzMap.fderivCLM ℂ (E) ℂ)

private theorem ambient_shifted_test_deriv (d : E) (f : 𝓢(E,ℂ))
    (w : E) (s : ℝ) :
    HasDerivAt (fun h : ℝ => f (w-h • d))
      (-ambientGradient d f (w-s • d)) s := by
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

private theorem ambient_polyweight_translation_derivative {P : ℕ} {C : ℝ}
    (R : E→ℂ) (hRegCont : Continuous R) (hC : 0≤C)
    (hR : ∀ w, ‖R w‖≤C*(1+‖w‖)^P)
    (d : E) (f : 𝓢(E,ℂ)) :
    HasDerivAt (fun s : ℝ => ∫ w,R w*f (w-s • d))
      (-(∫ w,R w*ambientGradient d f w)) 0 := by
  let L := (volume : Measure (E)).integrablePower
  let g := ambientGradient d f
  obtain ⟨A,hA,hRapid⟩ := ambientSchwartz_rapid_constant g (P+L)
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
    apply ((ambient_schwartz_integrable_polyweight P f).const_mul C).mono'
      ((hRegCont.mul f.continuous).aestronglyMeasurable)
    exact Eventually.of_forall (fun w => by
      change ‖R w*f w‖≤C*((1+‖w‖)^P*‖f w‖)
      rw [norm_mul,←mul_assoc]
      exact mul_le_mul_of_nonneg_right (hR w) (norm_nonneg _))
  have hDiff (w : E) (s : ℝ) : HasDerivAt (fun t => U t w) (U' s w) s :=
    (ambient_shifted_test_deriv d f w s).const_mul (R w)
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


private theorem ambient_regulator_value_growth {F : ScalarFamily} (K : TemperedSchwingerTimeTube F)
    {k : ℕ} (D : WickGapChart k E) {q : Fin k→ℂ} (hq : q∈positiveProductTube k) :
    ∃ (P : ℕ) (C : ℝ), 0<C ∧ ∀ w : E,‖ambientRegulatedValue K D q w‖≤C*(1+‖w‖)^P := by
  obtain ⟨P,C,hC,h⟩ := independentRegulated_value_growth K hq
  refine ⟨P,C*(1+‖D.read‖)^P,by positivity,?_⟩
  intro w
  exact (h (D.read w)).trans ((mul_le_mul_of_nonneg_left (ambient_regulator_weight D w) hC.le).trans_eq (by ring))

/-- Arbitrary physical cutoff direction acts on the full ambient
Schwartz test by the actual chosen time lift. -/
private theorem ambient_derivative_at_zero {F : ScalarFamily} (K : TemperedSchwingerTimeTube F)
    {k : ℕ} (G : WickGapChart k E) (b : Fin k→ℂ) (v : Fin k→ℝ) (hb : b∈positiveProductTube k)
    (f : 𝓢(E,ℂ)) :
    HasDerivAt (fun s : ℝ => ambientTestedPairing K G f (rayCutoff b v (s:ℂ)))
      (I*ambientTestedPairing K G (ambientGradient (G.lift v) f) b) 0 := by
  let H (q : ℂ) := ambientTestedPairing K G f (rayCutoff b v q)
  let D := deriv H 0
  let g := ambientGradient (G.lift v) f
  have hb₀ : 0∈rayEnd b v := by unfold rayEnd; simpa only [mem_preimage,rayCutoff_zero] using hb
  have hD : HasDerivAt H D 0 :=
    ((ambient_pair_hol K G f b v 0 hb₀).differentiableAt
      ((independent_Wick_rayEnd_open b v).mem_nhds hb₀)).hasDerivAt
  have hAffine : HasDerivAt (fun q : ℂ => I*q) I 0 := by
    simpa only [id_eq,mul_one] using (hasDerivAt_id (0:ℂ)).const_mul I
  have hD' : HasDerivAt H D (I*0) := by simpa only [mul_zero] using hD
  have hIm : HasDerivAt (fun s : ℝ => H (I*(s:ℂ))) (D*I) 0 :=
    ((hD'.comp (0:ℂ) hAffine).comp_ofReal (z:=(0:ℝ)))
  obtain ⟨P,C,hC,hGrowth⟩ := ambient_regulator_value_growth K G hb
  have hIm' : HasDerivAt (fun s : ℝ => H (I*(s:ℂ))) (-ambientTestedPairing K G g b) 0 := by
    have e : (fun s : ℝ => H (I*(s:ℂ)))=fun s => ∫ w,ambientRegulatedValue K G b w*f (w-s • G.lift v) :=
      funext (fun s => ambient_regulator_advance K G f b v s)
    rw [e]
    exact ambient_polyweight_translation_derivative (ambientRegulatedValue K G b)
      (ambient_regulator_continuous K G hb) hC.le hGrowth (G.lift v) f
  have hEq : D=I*ambientTestedPairing K G g b := by
    calc
      D = (D*I)*(-I) := by rw [mul_assoc,mul_neg,I_mul_I,neg_neg,mul_one]
      _ = _ := by rw [hIm.unique hIm']; ring
  exact hEq ▸ hD.comp_ofReal

theorem ambient_derivative {F : ScalarFamily} (K : TemperedSchwingerTimeTube F)
    {k : ℕ} (G : WickGapChart k E) (b : Fin k→ℂ) (v : Fin k→ℝ) (f : 𝓢(E,ℂ))
    (e : ℝ) (he : rayCutoff b v (e:ℂ)∈positiveProductTube k) :
    HasDerivAt (fun s : ℝ => ambientTestedPairing K G f (rayCutoff b v (s:ℂ)))
      (I*ambientTestedPairing K G (ambientGradient (G.lift v) f) (rayCutoff b v (e:ℂ))) e := by
  let B := rayCutoff b v (e:ℂ)
  let D := I*ambientTestedPairing K G (ambientGradient (G.lift v) f) B
  let L (s : ℝ) := s-e
  have hL : HasDerivAt L 1 e := (hasDerivAt_id e).sub_const e
  have hB : HasDerivAt (fun t : ℝ => ambientTestedPairing K G f (rayCutoff B v (t:ℂ))) D (L e) := by
    simpa only [L,sub_self] using ambient_derivative_at_zero K G B v he f
  have h := hB.scomp e hL
  have hZ (s : ℝ) : rayCutoff B v ((s-e:ℝ):ℂ)=rayCutoff b v (s:ℂ) := by
    unfold B
    rw [rayCutoff_add,←Complex.ofReal_add,show e+(s-e)=s by ring]
  simpa only [Function.comp_def,L,one_smul,hZ] using h

private theorem ambient_small_growth {F : ScalarFamily} (K : TemperedSchwingerTimeTube F)
    {k : ℕ} (G : WickGapChart k E) :
    ∃ (M : ℕ) (C : ℝ), 0<M ∧ 0<C ∧
      ∀ (e : Fin k→ℝ) (δ : ℝ),δ∈Ioc (0:ℝ) 1 →
        (∀ i,δ≤e i) → (∀ i,e i≤2) → ∀ w : E,
          ‖ambientRegulatedValue K G (realVectorCutoff e) w‖ ≤ C*(δ⁻¹)^(M*k)*(1+‖w‖)^(2*M*k) := by
  obtain ⟨M,C,hM,hC,hG⟩ := vectorCutoff_small_growth K
  refine ⟨M,C k*(1+‖G.read‖)^(2*M*k),hM,by have := hC k; positivity,?_⟩
  intro e δ hd hlo hhi w
  have h0 : 0≤C k*(δ⁻¹)^(M*k) :=
    mul_nonneg (hC k).le (pow_nonneg (inv_nonneg.mpr hd.1.le) _)
  refine (hG k e δ hd hlo hhi (G.read w)).trans
    ((mul_le_mul_of_nonneg_left (ambient_regulator_weight G w) h0).trans_eq ?_)
  ring

#print axioms ambient_derivative
#print axioms ambient_small_growth
end OSWActualTemporalBoundary
noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology SchwartzMap BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
namespace OSWActualTemporalBoundary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [(volume : Measure E).IsAddHaarMeasure]

def ambientIteratedTests {k : ℕ} (G : WickGapChart k E) (f : 𝓢(E,ℂ)) : ℕ→𝓢(E,ℂ)
  | 0 => f
  | n+1 => ambientGradient (G.lift (fun _ => 1)) (ambientIteratedTests G f n)

theorem ambient_weightedSchwartzL1_continuous_bound (p : ℕ) :
    ∃ b : 𝓢(E,ℂ)→ℝ, Continuous b ∧ b 0=0 ∧
      ∀ f, (∫ w,(1+‖w‖)^p*‖f w‖)≤b f := by
  let μ : Measure (E) := volume
  let L := μ.integrablePower
  let C := (2:ℝ)^L*(∫ w,(1+‖w‖)^(-(L:ℝ)) ∂μ)
  let Q (d : ℕ) (f : 𝓢(E,ℂ)) :=
    SchwartzMap.seminorm ℂ 0 0 f + SchwartzMap.seminorm ℂ (d+L) 0 f
  let b (f : 𝓢(E,ℂ)) := (2:ℝ)^(p-1)*(C*Q 0 f+C*Q p f)
  have hQ (d : ℕ) : Continuous (Q d) :=
    ((schwartz_withSeminorms ℂ (E) ℂ).continuous_seminorm (0,0)).add
      ((schwartz_withSeminorms ℂ (E) ℂ).continuous_seminorm (d+L,0))
  have hI (d : ℕ) (f : 𝓢(E,ℂ)) :
      (∫ w,‖w‖^d*‖f w‖ ∂μ)≤C*Q d f := by
    simpa only [C,Q,L,norm_iteratedFDeriv_zero] using f.integral_pow_mul_iteratedFDeriv_le ℂ μ d 0
  refine ⟨b,continuous_const.mul ((continuous_const.mul (hQ 0)).add (continuous_const.mul (hQ p))),?_,?_⟩
  · simp [b,Q]
  · intro f
    have hJ₀ : Integrable (fun w => ‖f w‖) μ := f.integrable.norm
    have hJ₁ : Integrable (fun w => ‖w‖^p*‖f w‖) μ := f.integrable_pow_mul μ p
    have hJ : Integrable (fun w => (1+‖w‖)^p*‖f w‖) μ :=
      ambient_schwartz_integrable_polyweight p f
    calc
      (∫ w,(1+‖w‖)^p*‖f w‖) ≤ ∫ w, (2:ℝ)^(p-1)*(‖f w‖+‖w‖^p*‖f w‖) ∂μ := by
        apply integral_mono hJ ((hJ₀.add hJ₁).const_mul _)
        intro w
        have hw := mul_le_mul_of_nonneg_right (add_pow_le (zero_le_one : (0:ℝ)≤1) (norm_nonneg w) p)
          (norm_nonneg (f w))
        change (1+‖w‖)^p*‖f w‖ ≤ (2:ℝ)^(p-1)*(‖f w‖+‖w‖^p*‖f w‖)
        refine (hw.trans_eq ?_)
        rw [one_pow]
        ring
      _ = (2:ℝ)^(p-1)*((∫ w,‖w‖^(0:ℕ)*‖f w‖ ∂μ)+(∫ w,‖w‖^p*‖f w‖ ∂μ)) := by
        rw [integral_const_mul,integral_add hJ₀ hJ₁]
        simp only [pow_zero,one_mul]
      _ ≤ b f := mul_le_mul_of_nonneg_left (add_le_add (hI 0 f) (hI p f)) (by positivity)

private def scaledAmbientWickRay {F : ScalarFamily} (K : TemperedSchwingerTimeTube F)
    {k : ℕ} (G : WickGapChart k E) (o : Fin k→ℝ) (f : 𝓢(E,ℂ)) (s : ℝ) :=
  ambientTestedPairing K G f (realVectorCutoff (plusCutoff o (s/2)))

private theorem ambient_Wick_polynomial_integral_bound {F : ScalarFamily}
    (K : TemperedSchwingerTimeTube F) {k : ℕ} (G : WickGapChart k E) {M : ℕ} {C : ℝ}
    (hG : ∀ (e : Fin k→ℝ) (δ : ℝ),δ∈Ioc (0:ℝ) 1 →
        (∀ i,δ≤e i) → (∀ i,e i≤2) → ∀ w : E,
          ‖ambientRegulatedValue K G (realVectorCutoff e) w‖ ≤ C*(δ⁻¹)^(M*k)*(1+‖w‖)^(2*M*k))
    (o : Fin k→ℝ) (ho : ∀ i,o i∈Icc (0:ℝ) 1)
    (f : 𝓢(E,ℂ)) {e : ℝ} (he : e∈Ioc (0:ℝ) 1) :
    ‖ambientTestedPairing K G f (realVectorCutoff (plusCutoff o e))‖≤C*(e⁻¹)^(M*k) *
      (∫ w,(1+‖w‖)^(2*M*k)*‖f w‖) := by
  let b := realVectorCutoff (plusCutoff o e)
  have hb : b∈positiveProductTube k :=
    realVectorCutoff_mem (fun i => add_pos_of_nonneg_of_pos (ho i).1 he.1)
  have h (w : E) : ‖ambientRegulatedValue K G b w‖≤
      C*(e⁻¹)^(M*k)*(1+‖w‖)^(2*M*k) :=
    hG (plusCutoff o e) e he (fun i => le_add_of_nonneg_left (ho i).1)
      (fun i => by have hi := (ho i).2; have hend := he.2; dsimp [plusCutoff]; linarith) w
  have hi := (ambient_schwartz_integrable_polyweight (2*M*k) f).const_mul (C*(e⁻¹)^(M*k))
  have hB (w : E) : ‖ambientRegulatedValue K G b w*f w‖≤
      C*(e⁻¹)^(M*k)*((1+‖w‖)^(2*M*k)*‖f w‖) := by
    rw [norm_mul,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (h w) (norm_nonneg _)
  have hf := hi.mono' (((ambient_regulator_continuous K G hb).mul f.continuous).aestronglyMeasurable)
    (Eventually.of_forall hB)
  unfold ambientTestedPairing
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [←integral_const_mul]
  exact integral_mono_ae hf.norm hi (Eventually.of_forall hB)

private theorem scaledAmbientWickRay_deriv {F : ScalarFamily}
    (K : TemperedSchwingerTimeTube F) {k : ℕ} (G : WickGapChart k E) (o : Fin k→ℝ) (ho : ∀ i,o i∈Icc (0:ℝ) 1)
    (f : 𝓢(E,ℂ)) {s : ℝ} (hs : s∈Ioo (0:ℝ) 2) :
    HasDerivAt (scaledAmbientWickRay K G o f) ((I/2)*scaledAmbientWickRay K G o (ambientGradient (G.lift (fun _ => 1)) f) s) s := by
  let v : Fin k→ℝ := fun _ => 1
  have hZ : rayCutoff (realVectorCutoff o) v ((s/2:ℝ):ℂ)∈positiveProductTube k := by
    rw [plusCutoff_ray]
    exact realVectorCutoff_mem (fun i => add_pos_of_nonneg_of_pos (ho i).1 (by linarith [hs.1]))
  have hF := ambient_derivative K G (realVectorCutoff o) v f (s/2) hZ
  have hS : HasDerivAt (fun x : ℝ => x/2) (1/2) s := (hasDerivAt_id s).div_const 2
  have h := hF.scomp s hS
  have heq : (fun x : ℝ => ambientTestedPairing K G f (rayCutoff (realVectorCutoff o) v ((x/2:ℝ):ℂ))) =
      scaledAmbientWickRay K G o f := by
    funext x
    simp only [scaledAmbientWickRay,plusCutoff_ray,v]
  have h' : HasDerivAt (scaledAmbientWickRay K G o f)
      ((1/2:ℝ) • (I*scaledAmbientWickRay K G o (ambientGradient (G.lift (fun _ => 1)) f) s)) s := by
    unfold scaledAmbientWickRay
    simpa only [Function.comp_def,plusCutoff_ray,v] using h
  convert h' using 1
  rw [Complex.real_smul,show ((1/2:ℝ):ℂ)=(1/2:ℂ) by norm_num]
  ring

private theorem scaledAmbientWickRay_smooth {F : ScalarFamily}
    (K : TemperedSchwingerTimeTube F) {k : ℕ} (G : WickGapChart k E) (o : Fin k→ℝ) (ho : ∀ i,o i∈Icc (0:ℝ) 1)
    (f : 𝓢(E,ℂ)) (p : ℕ) (s : ℝ) (hs : 0<s) :
    ContDiffAt ℝ (p+1:ℕ) (scaledAmbientWickRay K G o f) s := by
  let v : Fin k→ℝ := fun _ => 1
  have hp : ((s/2:ℝ):ℂ)∈rayEnd (realVectorCutoff o) v := by
    change rayCutoff (realVectorCutoff o) v ((s/2:ℝ):ℂ)∈positiveProductTube k
    rw [plusCutoff_ray]
    exact realVectorCutoff_mem (fun i => add_pos_of_nonneg_of_pos (ho i).1 (by linarith))
  have hD := (ambient_pair_hol K G f (realVectorCutoff o) v).analyticAt
    ((independent_Wick_rayEnd_open (realVectorCutoff o) v).mem_nhds hp)
  have hP := hD.contDiffAt (n:=(p+1:ℕ))
  have hDiv : ContDiffAt ℝ (p+1:ℕ) (fun z : ℝ => z/2) s := by fun_prop
  have hC : ContDiffAt ℝ (p+1:ℕ) (fun t : ℝ => ((t/2:ℝ):ℂ)) s :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp s hDiv
  unfold scaledAmbientWickRay
  simpa only [Function.comp_def,plusCutoff_ray,v] using
    (hP.restrict_scalars ℝ).comp s hC

private theorem scaledAmbientWickRay_iteratedDeriv {F : ScalarFamily}
    (K : TemperedSchwingerTimeTube F) {k : ℕ} (G : WickGapChart k E) (o : Fin k→ℝ)
    (ho : ∀ i,o i∈Icc (0:ℝ) 1) (f : 𝓢(E,ℂ)) (n : ℕ) :
    ∀ s∈Ioo (0:ℝ) 2,iteratedDeriv n (scaledAmbientWickRay K G o f) s =
      (I/2)^n*scaledAmbientWickRay K G o (ambientIteratedTests G f n) s := by
  induction n with
  | zero => simp [ambientIteratedTests]
  | succ n ih =>
    intro s hs
    have hN : (fun v => (I/2)^n*scaledAmbientWickRay K G o (ambientIteratedTests G f n) v) =ᶠ[𝓝 s]
        iteratedDeriv n (scaledAmbientWickRay K G o f) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with v hv
      exact (ih v hv).symm
    have h := ((scaledAmbientWickRay_deriv K G o ho (ambientIteratedTests G f n) hs).const_mul ((I/2)^n)).congr_of_eventuallyEq hN.symm
    simpa only [iteratedDeriv_succ,ambientIteratedTests,pow_succ,mul_assoc] using h.deriv

private theorem actual_Wick_ambient_offset_uniform {F : ScalarFamily}
    (K : TemperedSchwingerTimeTube F) {k : ℕ} (G : WickGapChart k E) :
    ∃ B : 𝓢(E,ℂ)→ℝ, Continuous B ∧ B 0=0 ∧
      ∀ (o : Fin k→ℝ),(∀ i,o i∈Icc (0:ℝ) 1) → ∀ f (e : ℝ),e∈Ioc (0:ℝ) (1/2) →
        ‖ambientTestedPairing K G f (realVectorCutoff (plusCutoff o e))‖≤B f := by
  obtain ⟨M,C,_,hC,hG⟩ := ambient_small_growth K G
  let p := M*k
  obtain ⟨b,hbc,hb0,hb⟩ := ambient_weightedSchwartzL1_continuous_bound (E:=E) (2*M*k)
  let D := C*(2:ℝ)^p
  have hD : 0≤D := by dsimp [D]; have := hC; positivity
  let q (j : ℕ) (f : 𝓢(E,ℂ)) := b (ambientIteratedTests G f j)
  have htc (j : ℕ) : Continuous (fun f : 𝓢(E,ℂ) => ambientIteratedTests G f j) := by
    induction j with
    | zero => exact continuous_id
    | succ j ih => exact (ambientGradient (G.lift (fun _ => 1))).continuous.comp ih
  have ht0 (j : ℕ) : ambientIteratedTests G (0 : 𝓢(E,ℂ)) j=0 := by
    induction j with
    | zero => rfl
    | succ j ih => simp only [ambientIteratedTests,ih,map_zero]
  have hqc (j : ℕ) : Continuous (q j) := hbc.comp (htc j)
  have hq0 (j : ℕ) : q j 0=0 := by simp only [q,ht0,hb0]
  have hq (j : ℕ) (f : 𝓢(E,ℂ)) : 0≤q j f :=
    (integral_nonneg (fun _ => by positivity)).trans (hb (ambientIteratedTests G f j))
  let B (f : 𝓢(E,ℂ)) :=
    (∑ j ∈ Finset.range (p+1), (j.factorial:ℝ)⁻¹*(D*q j f)) + (p.factorial:ℝ)⁻¹*(D*q (p+1) f)
  have hB : Continuous B := by
    apply Continuous.add
    · apply continuous_finset_sum
      intro j hj
      exact continuous_const.mul (continuous_const.mul (hqc j))
    · exact continuous_const.mul (continuous_const.mul (hqc (p+1)))
  refine ⟨B,hB,by simp [B,hq0],?_⟩
  intro o ho f e he
  have hDerv (j : ℕ) (s : ℝ) (hs : s∈Ioc (0:ℝ) 1) :
      ‖iteratedFDeriv ℝ j (scaledAmbientWickRay K G o f) s‖≤ (D*q j f)*(s⁻¹)^p := by
    have hm : s∈Ioo (0:ℝ) 2 := ⟨hs.1,lt_of_le_of_lt hs.2 (by norm_num)⟩
    have hn : s/2∈Ioc (0:ℝ) 1 := ⟨by linarith [hs.1],by linarith [hs.2]⟩
    have hPow : ‖(I/2:ℂ)^j‖≤1 := by
      rw [norm_pow,norm_div,Complex.norm_I]
      apply pow_le_one₀ (by positivity)
      norm_num
    have hX := ambient_Wick_polynomial_integral_bound K G hG o ho (ambientIteratedTests G f j) hn
    have hCp : 0≤C*(s/2)⁻¹^p :=
      mul_nonneg (hC).le (pow_nonneg (inv_nonneg.mpr (by linarith [hs.1])) _)
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,scaledAmbientWickRay_iteratedDeriv K G o ho f _ _ hm,norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) hPow).trans (hX.trans ?_)
    refine (mul_le_mul_of_nonneg_left (hb (ambientIteratedTests G f j)) hCp).trans_eq ?_
    change C*(s/2)⁻¹^p*q j f=(C*2^p*q j f)*s⁻¹^p
    rw [inv_div,div_eq_mul_inv,mul_pow]
    ring
  have hs : 2*e∈Ioc (0:ℝ) 1 := ⟨by linarith [he.1],by linarith [he.2]⟩
  have h := OSWPolynomialBoundary.polynomial_ray_taylor_uniform_bound (scaledAmbientWickRay K G o f) p
    (fun s hs => scaledAmbientWickRay_smooth K G o ho f p s hs) (mul_nonneg hD (hq (p+1) f)) (hDerv (p+1)) (2*e) hs
  have h' (j : ℕ) : ‖iteratedFDeriv ℝ j (scaledAmbientWickRay K G o f) 1‖≤D*q j f := by
    simpa only [inv_one,one_pow,mul_one] using hDerv j 1 ⟨zero_lt_one,le_rfl⟩
  have heq : scaledAmbientWickRay K G o f (2*e)=ambientTestedPairing K G f (realVectorCutoff (plusCutoff o e)) := by
    unfold scaledAmbientWickRay
    rw [show 2*e/2=e by ring]
  rw [←heq]
  refine h.trans (add_le_add ?_ le_rfl)
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h' j)
    (inv_nonneg.mpr (Nat.cast_nonneg j.factorial))



#print axioms actual_Wick_ambient_offset_uniform
end OSWActualTemporalBoundary
noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology SchwartzMap BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
namespace OSWActualTemporalBoundary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [(volume : Measure E).IsAddHaarMeasure]

private theorem actual_Wick_ambient_vector_uniform {F : ScalarFamily}
    (K : TemperedSchwingerTimeTube F) {k : ℕ} (G : WickGapChart k E) :
    ∃ B : 𝓢(E,ℂ)→ℝ, Continuous B ∧ B 0=0 ∧
      ∀ f e, e∈smallCutoffCube k → ‖ambientTestedPairing K G f (realVectorCutoff e)‖≤B f := by
  obtain ⟨B,hBc,hB0,hB⟩ := actual_Wick_ambient_offset_uniform K G
  refine ⟨B,hBc,hB0,?_⟩
  intro f e he
  let D := 1+∑ i,(e i)⁻¹
  have hp (i : Fin k) : 0<e i := (he i).1
  have hq (i : Fin k) : e i≤1/2 := (he i).2
  have hs : 0≤∑ i,(e i)⁻¹ := Finset.sum_nonneg fun i _ => inv_nonneg.mpr (hp i).le
  have hD : 0<D := by dsimp [D]; positivity
  let m := (2*D)⁻¹
  have hm : 0<m := inv_pos.mpr (mul_pos zero_lt_two hD)
  have hm' : m≤1/2 := by
    change (2*D)⁻¹≤(1/2:ℝ)
    rw [one_div]
    exact inv_anti₀ zero_lt_two (by dsimp [D]; linarith)
  have hm_e (i : Fin k) : m≤e i := by
    have hi : (e i)⁻¹≤∑ j,(e j)⁻¹ :=
      Finset.single_le_sum (f:=fun j => (e j)⁻¹) (fun j _ => inv_nonneg.mpr (hp j).le) (Finset.mem_univ i)
    have hi' : (e i)⁻¹<2*D := by dsimp [D]; linarith
    calc
      m ≤ ((e i)⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr (hp i)) hi'.le
      _ = e i := inv_inv _
  let o (i : Fin k) := e i-m
  have ho (i : Fin k) : o i∈Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (hm_e i),by dsimp [o]; linarith [hq i]⟩
  have hEq : plusCutoff o m=e := by funext i; exact sub_add_cancel _ _
  simpa only [hEq] using hB o ho f m ⟨hm,hm'⟩


private theorem ambient_direction_continuous {k : ℕ} (G : WickGapChart k E) (f : 𝓢(E,ℂ)) :
    Continuous (fun v : Fin k→ℝ => ambientGradient (G.lift v) f) := by
  classical
  have heq (v : Fin k→ℝ) : (∑ i : Fin k, v i • (Pi.single i (1:ℝ)))=v := by
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp
    · intro i _ h
      simp [Pi.single_apply,h,Ne.symm h]
    · simp
  have hVec (v : Fin k→ℝ) : G.lift v=∑ i : Fin k,v i • G.lift (Pi.single i 1) := by
    calc
      G.lift v=G.lift (∑ i : Fin k, v i • Pi.single i (1:ℝ)) := congrArg G.lift (heq v).symm
      _ = _ := by rw [map_sum]; simp only [map_smul]
  have e : (fun v : Fin k→ℝ => ambientGradient (G.lift v) f)=
      fun v => ∑ i : Fin k,v i • ambientGradient (G.lift (Pi.single i 1)) f := by
    funext v
    ext w
    simp only [ambientGradient,ContinuousLinearMap.comp_apply,SchwartzMap.evalCLM_apply_apply,
      SchwartzMap.fderivCLM_apply,SchwartzMap.sum_apply,SchwartzMap.smul_apply]
    rw [hVec v,map_sum]
    exact Finset.sum_congr rfl (fun i _ => map_smul ..)
  rw [e]
  exact continuous_finset_sum _ (fun i _ => (continuous_apply i).smul continuous_const)

private theorem ambient_gradient_at_zero {k : ℕ} (G : WickGapChart k E) (f : 𝓢(E,ℂ)) :
    ambientGradient (G.lift (0:Fin k→ℝ)) f=0 := by
  ext w
  simp [ambientGradient,SchwartzMap.evalCLM_apply_apply]

private theorem ambient_Wick_cube_comparison {F : ScalarFamily} (K : TemperedSchwingerTimeTube F)
    {k : ℕ} (G : WickGapChart k E) (B : 𝓢(E,ℂ)→ℝ)
    (hB : ∀ f e,e∈smallCutoffCube k → ‖ambientTestedPairing K G f (realVectorCutoff e)‖≤B f)
    (f : 𝓢(E,ℂ)) {e u : Fin k→ℝ} (he : e∈smallCutoffCube k) (hu : u∈smallCutoffCube k) :
    ‖ambientTestedPairing K G f (realVectorCutoff u)-
      ambientTestedPairing K G f (realVectorCutoff e)‖ ≤ B (ambientGradient (G.lift (u-e)) f) := by
  let v := u-e
  let g := ambientGradient (G.lift v) f
  let a (s : ℝ) : Fin k→ℝ := fun i => e i+s*(v i)
  have ha (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : a s∈smallCutoffCube k := by
    intro i
    have hc := (convex_Ioc (𝕜:=ℝ) (0:ℝ) (1/2)) (he i) (hu i)
      (show 0≤1-s from sub_nonneg.mpr hs.2) hs.1 (show 1-s+s=1 by ring)
    have hEq : (1-s) • e i+s • u i=a s i := by
      simp only [smul_eq_mul,a,v,Pi.sub_apply]
      ring
    rwa [hEq] at hc
  let b := realVectorCutoff e
  let J (s : ℝ) := ambientTestedPairing K G f (rayCutoff b v (s:ℂ))
  let J' (s : ℝ) := I*ambientTestedPairing K G g (rayCutoff b v (s:ℂ))
  have hz (s : ℝ) : rayCutoff b v (s:ℂ)=realVectorCutoff (a s) := by
    funext i
    simp [b,rayCutoff,realVectorCutoff,a,v]
  have hJ (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : HasDerivWithinAt J (J' s) (Icc 0 1) s := by
    have hp : rayCutoff b v (s:ℂ)∈positiveProductTube k := by
      rw [hz]
      exact realVectorCutoff_mem (fun i => (ha s hs i).1)
    exact (ambient_derivative K G b v f s hp).hasDerivWithinAt
  have hJ' (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : ‖J' s‖≤B g := by
    unfold J'
    rw [norm_mul,Complex.norm_I,one_mul,hz]
    exact hB g _ (ha s hs)
  have he0 : a 0=e := by funext i; simp [a]
  have hu1 : a 1=u := by funext i; simp [a,v]
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hJ hJ' (convex_Icc (0:ℝ) 1)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  simpa only [J,hz,he0,hu1,sub_zero,norm_one,mul_one,g,v] using h


theorem ambient_positiveCutoffs_neBot (k : ℕ) :
    (𝓝[positiveRealCutoffs k] (0:Fin k→ℝ)).NeBot := by
  have hD : Tendsto (fun s : ℝ => fun _ : Fin k => s) (𝓝[>] (0:ℝ))
      (𝓝[positiveRealCutoffs k] (0:Fin k→ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h : Continuous (fun s : ℝ => fun _ : Fin k => s) := continuous_pi fun _ => continuous_id
      exact (h.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with s hs
      exact fun _ => hs
  exact hD.neBot

private theorem ambientSmallCutoff_eventually (k : ℕ) :
    ∀ᶠ e in 𝓝[positiveRealCutoffs k] (0:Fin k→ℝ), e∈smallCutoffCube k := by
  let Q : Set (Fin k→ℝ) := ⋂ i,{e | e i<1/2}
  have hQ : IsOpen Q := isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i) continuous_const
  have hQ₀ : (0:Fin k→ℝ)∈Q := mem_iInter.mpr (fun _ => by norm_num)
  filter_upwards [self_mem_nhdsWithin (s:=positiveRealCutoffs k) (a:=(0:Fin k→ℝ)),
    nhdsWithin_le_nhds (hQ.mem_nhds hQ₀)] with e he hqe
  exact fun i => ⟨he i,(mem_iInter.mp hqe i).le⟩

theorem ambient_Wick_pair_integrable {F : ScalarFamily} (K : TemperedSchwingerTimeTube F)
    {k : ℕ} (G : WickGapChart k E) (f : 𝓢(E,ℂ)) {q : Fin k→ℂ} (hq : q∈positiveProductTube k) :
    Integrable (fun w => ambientRegulatedValue K G q w*f w) := by
  obtain ⟨P,C,_,h⟩ := ambient_regulator_value_growth K G hq
  apply ((ambient_schwartz_integrable_polyweight P f).const_mul C).mono'
    (((ambient_regulator_continuous K G hq).mul f.continuous).aestronglyMeasurable)
  exact Eventually.of_forall fun w => by
    change ‖ambientRegulatedValue K G q w*f w‖ ≤ C*((1+‖w‖)^P*‖f w‖)
    rw [norm_mul,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (h w) (norm_nonneg _)

/-- Absolute test spaces are admitted directly. No passage to a
separated test or a marginal distribution is needed to take the
independent-cutoff limit. -/
theorem actual_Wick_ambient_joint_cutoff {F : ScalarFamily} (K : TemperedSchwingerTimeTube F)
    {k : ℕ} (G : WickGapChart k E) :
    ∃ W : 𝓢(E,ℂ)→L[ℂ]ℂ, ∀ f,
      Tendsto (fun e : Fin k→ℝ => ambientTestedPairing K G f (realVectorCutoff e))
        (𝓝[positiveRealCutoffs k] (0:Fin k→ℝ)) (𝓝 (W f)) := by
  let N := 𝓝[positiveRealCutoffs k] (0:Fin k→ℝ)
  haveI : N.NeBot := ambient_positiveCutoffs_neBot k
  have hSmall : ∀ᶠ e in N, e∈smallCutoffCube k := ambientSmallCutoff_eventually k
  obtain ⟨B,hBc,hB0,hB⟩ := actual_Wick_ambient_vector_uniform K G
  let U (f : 𝓢(E,ℂ)) (e : Fin k→ℝ) := ambientTestedPairing K G f (realVectorCutoff e)
  have hLim (f : 𝓢(E,ℂ)) : ∃ w : ℂ, Tendsto (U f) N (𝓝 w) := by
    apply cauchy_map_iff_exists_tendsto.mp
    apply cauchy_map_iff'.mpr
    rw [Metric.uniformity_basis_dist.tendsto_right_iff]
    intro ε hε
    let L (v : Fin k→ℝ) := B (ambientGradient (G.lift v) f)
    have hLc : Continuous L := hBc.comp (ambient_direction_continuous G f)
    have hL0 : L 0=0 := by unfold L; rw [ambient_gradient_at_zero,hB0]
    have h₀ : N≤𝓝 (0:Fin k→ℝ) := nhdsWithin_le_nhds
    have hd : Tendsto (fun p : (Fin k→ℝ)×(Fin k→ℝ) => p.1-p.2) (N×ˢ N) (𝓝 0) := by
      simpa only [sub_self] using (tendsto_fst.mono_right h₀).sub (tendsto_snd.mono_right h₀)
    have hV : Tendsto (fun p : (Fin k→ℝ)×(Fin k→ℝ) => L (p.1-p.2)) (N×ˢ N) (𝓝 0) := by
      simpa only [hL0,Function.comp_def] using ((hLc.continuousAt (x:=0)).tendsto.comp hd)
    filter_upwards [tendsto_fst.eventually hSmall,tendsto_snd.eventually hSmall,
      hV.eventually (gt_mem_nhds hε)] with p hp hq hL
    rw [dist_eq_norm]
    exact (ambient_Wick_cube_comparison K G B hB f hq hp).trans_lt hL
  choose W hW using hLim
  have hAdd (f g : 𝓢(E,ℂ)) : W (f+g)=W f+W g := by
    apply tendsto_nhds_unique (hW (f+g))
    apply ((hW f).add (hW g)).congr'
    filter_upwards [hSmall] with e he
    have hp : realVectorCutoff e∈positiveProductTube k := realVectorCutoff_mem (fun i => (he i).1)
    change ambientTestedPairing K G f _+ambientTestedPairing K G g _=ambientTestedPairing K G (f+g) _
    unfold ambientTestedPairing
    rw [←integral_add (ambient_Wick_pair_integrable K G f hp) (ambient_Wick_pair_integrable K G g hp)]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp [mul_add])
  have hSmul (c : ℂ) (f : 𝓢(E,ℂ)) : W (c•f)=c•W f := by
    apply tendsto_nhds_unique (hW (c•f))
    apply ((hW f).const_smul c).congr'
    filter_upwards with e
    change c*ambientTestedPairing K G f _=ambientTestedPairing K G (c•f) _
    unfold ambientTestedPairing
    rw [←integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only [SchwartzMap.smul_apply,smul_eq_mul]; ring)
  let L : 𝓢(E,ℂ)→ₗ[ℂ]ℂ := ⟨⟨W,hAdd⟩,hSmul⟩
  have hBd (f : 𝓢(E,ℂ)) : ‖L f‖≤B f :=
    le_of_tendsto (hW f).norm (hSmall.mono fun e he => hB f e he)
  have hNorm : Tendsto (fun f => ‖L f‖) (𝓝 0) (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _) hBd (by simpa only [hB0] using (hBc.continuousAt (x:=0)).tendsto)
  have hC : Continuous L := by
    apply continuous_of_continuousAt_zero L
    rw [ContinuousAt,L.map_zero,tendsto_zero_iff_norm_tendsto_zero]
    exact hNorm
  exact ⟨⟨L,hC⟩,hW⟩

#print axioms actual_Wick_ambient_joint_cutoff
end OSWActualTemporalBoundary
noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology SchwartzMap BigOperators NNReal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
namespace OSWActualTemporalBoundary

private abbrev AbsoluteTuple (n : ℕ) := Fin n→Euclidean4

private def liftPrefix {k : ℕ} (v : Fin k→ℝ) (j : Fin (k+1)) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j.val),v i

private theorem liftPrefix_succ {k : ℕ} (v : Fin k→ℝ) (i : Fin k) :
    liftPrefix v i.succ=liftPrefix v i.castSucc+v i := by
  classical
  have h : (Finset.univ.filter (fun j : Fin k => j.val < (i.succ).val)) =
      insert i (Finset.univ.filter (fun j : Fin k => j.val < (i.castSucc).val)) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Fin.val_succ,
      Fin.val_castSucc,← Fin.val_eq_val]
    omega
  unfold liftPrefix
  rw [h,Finset.sum_insert (by simp)]
  ring

private def absoluteGapLift (k : ℕ) : (Fin k→ℝ)→ₗ[ℝ]AbsoluteTuple (k+1) where
  toFun := fun v j => WithLp.toLp 2 (Fin.cons (-liftPrefix v j) (0:Fin 3→ℝ))
  map_add' v w := by
    funext j
    ext i
    refine Fin.cases ?_ (fun s => ?_) i
    · simp only [Pi.add_apply,PiLp.add_apply,WithLp.ofLp_toLp,Fin.cons_zero,liftPrefix,Finset.sum_add_distrib]
      ring
    · simp only [Pi.add_apply,PiLp.add_apply,WithLp.ofLp_toLp,Fin.cons_succ,Pi.zero_apply,add_zero]
  map_smul' c v := by
    funext j
    ext i
    refine Fin.cases ?_ (fun s => ?_) i
    · simp only [Pi.smul_apply,PiLp.smul_apply,WithLp.ofLp_toLp,Fin.cons_zero,liftPrefix,smul_eq_mul,
        RingHom.id_apply]
      rw [mul_neg,Finset.mul_sum]
    · simp only [Pi.smul_apply,PiLp.smul_apply,WithLp.ofLp_toLp,Fin.cons_succ,Pi.zero_apply,smul_zero]

private def absoluteGapRead (k : ℕ) : AbsoluteTuple (k+1)→ₗ[ℝ]RelativeVariables k where
  toFun := fun X => (fun i => -(X i.succ 0-X i.castSucc 0),spaceGaps X)
  map_add' X Y := by
    apply Prod.ext
    · funext j
      simp only [Prod.fst_add,Pi.add_apply,PiLp.add_apply]
      ring
    · funext j
      ext s
      simp only [Prod.snd_add,spaceGaps,Pi.add_apply,PiLp.add_apply,WithLp.ofLp_toLp]
      ring
  map_smul' c X := by
    apply Prod.ext
    · funext j
      change -(c * X j.succ 0 - c * X j.castSucc 0)=c * (-(X j.succ 0-X j.castSucc 0))
      ring
    · funext j
      ext s
      change c * X j.succ s.succ-c * X j.castSucc s.succ=c * (X j.succ s.succ-X j.castSucc s.succ)
      ring

/-- The physical absolute test chart. Its sign convention turns
the later-minus-earlier physical time into the negative imaginary
part of the Schwinger gap. -/
def absoluteWickGapChart (k : ℕ) : WickGapChart k (AbsoluteTuple (k+1)) where
  read := (absoluteGapRead k).toContinuousLinearMap
  lift := (absoluteGapLift k).toContinuousLinearMap
  read_lift := by
    intro v
    apply Prod.ext
    · funext i
      change -(-liftPrefix v i.succ-(-liftPrefix v i.castSucc))=v i
      rw [liftPrefix_succ]
      ring
    · funext i
      ext j
      change (0:ℝ)-(0:ℝ)=0
      exact sub_self _

theorem absoluteRegulatedValue_apply {F : ScalarFamily} (K : TemperedSchwingerTimeTube F)
    {k : ℕ} (q : Fin k→ℂ) (x : AbsoluteTuple (k+1)) :
    ambientRegulatedValue K (absoluteWickGapChart k) q x =
      K.eval k (fun i => q i-I*timeGaps x i) (spaceGaps x) := by
  unfold ambientRegulatedValue independentRegulatedValue
  change K.eval k (independentTimeShift q ((fun i => -(x i.succ 0-x i.castSucc 0)),spaceGaps x)) (spaceGaps x)=_
  congr 1
  funext i
  simp only [independentTimeShift,timeGaps,Complex.ofReal_neg]
  ring

theorem absolute_regulator_pair_integrable {F : ScalarFamily} (K : TemperedSchwingerTimeTube F)
    {k : ℕ} (e : Fin k→ℝ) (he : e∈positiveRealCutoffs k) (f : Test (k+1)) :
    Integrable (fun x : Fin (k+1)→Euclidean4 =>
      K.eval k (fun i=>(e i:ℂ)-I*timeGaps x i) (spaceGaps x)*f x) := by
  have he' : realVectorCutoff e∈positiveProductTube k := fun i=>he i
  simpa only [absoluteRegulatedValue_apply,realVectorCutoff] using
    ambient_Wick_pair_integrable K (absoluteWickGapChart k) f he'

private def zeroPointWickEval : Test 0→L[ℂ]ℂ := by
  let L : Test 0→ₗ[ℂ]ℂ := ⟨⟨fun f => f 0,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  have hBd (f : Test 0) : ‖L f‖≤SchwartzMap.seminorm ℂ 0 0 f :=
    SchwartzMap.norm_le_seminorm ℂ f 0
  have hBc := (schwartz_withSeminorms ℂ (AbsoluteTuple 0) ℂ).continuous_seminorm (0,0)
  have hNorm : Tendsto (fun f => ‖L f‖) (𝓝 0) (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _) hBd
      (by simpa only [Pi.zero_apply,schwartzSeminormFamily, map_zero] using (hBc.continuousAt (x:=0)).tendsto)
  have hc : Continuous L := by
    apply continuous_of_continuousAt_zero L
    rw [ContinuousAt,L.map_zero,tendsto_zero_iff_norm_tendsto_zero]
    exact hNorm
  exact ⟨L,hc⟩

/-- Absolute Minkowski distributions, including the normalized vacuum
entry. All physical time-gap cutoffs tend independently to zero
against the original, unrestricted absolute Schwartz test. -/
theorem actual_absolute_Wick_boundary {F : ScalarFamily} (K : TemperedSchwingerTimeTube F) :
    ∃ W : ScalarFamily,
      (∀ w f, W 0 w f=f 0) ∧ ∀ (k : ℕ) (f : Test (k+1)),
      Tendsto (fun e : Fin k→ℝ =>
        ∫ x,K.eval k (fun i => (e i:ℂ)-I*timeGaps x i) (spaceGaps x)*f x)
        (𝓝[positiveRealCutoffs k] (0:Fin k→ℝ)) (𝓝 (W (k+1) (fun _ => PUnit.unit) f)) := by
  choose W hW using fun k => actual_Wick_ambient_joint_cutoff K (absoluteWickGapChart k)
  let W' : ScalarFamily := fun n => match n with
    | 0 => fun _ => zeroPointWickEval
    | k+1 => fun _ => W k
  refine ⟨W',?_,?_⟩
  · intro w f
    change zeroPointWickEval f=f 0
    rfl
  · intro k f
    change Tendsto _ _ (𝓝 (W k f))
    apply (hW k f).congr'
    exact Eventually.of_forall fun e => by
      unfold ambientTestedPairing
      simp only [absoluteRegulatedValue_apply,realVectorCutoff]

#print axioms actual_absolute_Wick_boundary
end OSWActualTemporalBoundary

namespace OSWActualTemporalBoundary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [(volume : Measure E).IsAddHaarMeasure]

/-- Quantitative ray estimate retaining the exact derivative order in every
degree. All weighted derivative integrals enter with a single common majorant.
The power in the regulator is the time-tube order, not multiplied by the
number of independent gaps. -/
theorem quantitative_Wick_common_ray_bound {F : ScalarFamily}
    (K : TemperedSchwingerTimeTube F) {k M : ℕ} (G : WickGapChart k E) {C J : ℝ}
    (hC : 0 ≤ C) (hJ : 0 ≤ J)
    (hGrow : ∀ (e : Fin k→ℝ) (δ : ℝ),δ∈Ioc (0:ℝ) 1 →
      (∀ i,δ ≤ e i) → (∀ i,e i ≤ 2) → ∀ w : E,
        ‖ambientRegulatedValue K G (realVectorCutoff e) w‖ ≤ C*(δ⁻¹)^(M*k)*(1+‖w‖)^(2*M*k))
    (f : 𝓢(E,ℂ))
    (hWeight : ∀ j ≤ M*k+1,(∫ w,(1+‖w‖)^(2*M*k)*‖ambientIteratedTests G f j w‖) ≤ J)
    (e : ℝ) (he : e∈Ioc (0:ℝ) (1/2)) :
    ‖ambientTestedPairing K G f (realVectorCutoff (fun _=>e))‖ ≤ (M*k+2:ℕ)*(C*2^(M*k)*J) := by
  let p := M*k
  let o : Fin k→ℝ := 0
  have ho : ∀ i,o i∈Icc (0:ℝ) 1 := fun i=>⟨le_rfl,zero_le_one⟩
  let B := C*(2:ℝ)^p*J
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hDerv (j : ℕ) (hj : j ≤ p+1) (s : ℝ) (hs : s∈Ioc (0:ℝ) 1) :
      ‖iteratedFDeriv ℝ j (scaledAmbientWickRay K G o f) s‖ ≤ B*(s⁻¹)^p := by
    have hm : s∈Ioo (0:ℝ) 2 := ⟨hs.1,lt_of_le_of_lt hs.2 (by norm_num)⟩
    have hn : s/2∈Ioc (0:ℝ) 1 := ⟨by linarith [hs.1],by linarith [hs.2]⟩
    have hPow : ‖(I/2:ℂ)^j‖ ≤ 1 := by
      rw [norm_pow,norm_div,Complex.norm_I]
      apply pow_le_one₀ (by positivity)
      norm_num
    have hX := ambient_Wick_polynomial_integral_bound K G hGrow o ho (ambientIteratedTests G f j) hn
    have hCp : 0 ≤ C*(s/2)⁻¹^p :=
      mul_nonneg hC (pow_nonneg (inv_nonneg.mpr (by linarith [hs.1])) _)
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,scaledAmbientWickRay_iteratedDeriv K G o ho f _ _ hm,norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) hPow).trans (hX.trans ?_)
    refine (mul_le_mul_of_nonneg_left (hWeight j hj) hCp).trans_eq ?_
    change C*(s/2)⁻¹^p*J=(C*2^p*J)*s⁻¹^p
    rw [inv_div,div_eq_mul_inv,mul_pow]
    ring
  have hs : 2*e∈Ioc (0:ℝ) 1 := ⟨by linarith [he.1],by linarith [he.2]⟩
  have h := OSWPolynomialBoundary.polynomial_ray_taylor_uniform_bound (scaledAmbientWickRay K G o f) p
    (fun s hs => scaledAmbientWickRay_smooth K G o ho f p s hs) hB (hDerv (p+1) le_rfl) (2*e) hs
  have h' (j : ℕ) (hj : j∈Finset.range (p+1)) :
      (j.factorial:ℝ)⁻¹*‖iteratedFDeriv ℝ j (scaledAmbientWickRay K G o f) 1‖ ≤ B := by
    have h0 : (j.factorial:ℝ)⁻¹ ≤ 1 := by
      rw [←inv_one]
      exact inv_anti₀ zero_lt_one (by exact_mod_cast Nat.factorial_pos j)
    have hd := hDerv j ((Nat.le_of_lt (Finset.mem_range.mp hj))) 1 ⟨zero_lt_one,le_rfl⟩
    refine (mul_le_of_le_one_left (norm_nonneg _) h0).trans ?_
    simpa only [inv_one,one_pow,mul_one] using hd
  have rem : (p.factorial:ℝ)⁻¹*B ≤ B := by
    apply mul_le_of_le_one_left hB
    rw [←inv_one]
    exact inv_anti₀ zero_lt_one (by exact_mod_cast Nat.factorial_pos p)
  have heq : scaledAmbientWickRay K G o f (2*e)=ambientTestedPairing K G f (realVectorCutoff (fun _=>e)) := by
    unfold scaledAmbientWickRay
    rw [show 2*e/2=e by ring]
    congr 1
    funext j
    simp [realVectorCutoff,plusCutoff,o]
  rw [←heq]
  refine h.trans ((add_le_add (Finset.sum_le_sum h') rem).trans_eq ?_)
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  change ((p:ℝ)+1)*B+B=((p:ℝ)+2)*B
  ring

#print axioms quantitative_Wick_common_ray_bound
end OSWActualTemporalBoundary

namespace OSWActualTemporalBoundary

theorem absolute_gap_read_norm (k : ℕ) : ‖(absoluteWickGapChart k).read‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro X
  change ‖((fun i : Fin k=>-(X i.succ 0-X i.castSucc 0)),spaceGaps X)‖ ≤ _
  rw [Prod.norm_def]
  apply max_le
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro i
    rw [norm_neg]
    exact (norm_sub_le _ _).trans (by linarith [
      (PiLp.norm_apply_le (X i.succ) 0).trans (norm_le_pi_norm X i.succ),
      (PiLp.norm_apply_le (X i.castSucc) 0).trans (norm_le_pi_norm X i.castSucc)])
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro i
    let u := X i.succ - X i.castSucc
    have hp : ‖spaceGaps X i‖ ≤ ‖u‖ := by
      apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_succ]
      change (∑ t : Fin 3, ‖u t.succ‖^2) ≤ ‖u 0‖^2+∑ t : Fin 3,‖u t.succ‖^2
      exact le_add_of_nonneg_left (sq_nonneg _)
    exact (hp.trans (norm_sub_le _ _)).trans
      (by linarith [norm_le_pi_norm X i.succ,norm_le_pi_norm X i.castSucc])

theorem absolute_constant_gap_lift_norm (k : ℕ) :
    ‖(absoluteWickGapChart k).lift (fun _=>1)‖ ≤ (k:ℝ) := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro j
  let a := liftPrefix (fun _ : Fin k=>(1:ℝ)) j
  change ‖(WithLp.toLp 2 (Fin.cons (-a) (0 : Fin 3→ℝ)) : Euclidean4)‖ ≤ _
  have ha0 : 0 ≤ a := by dsimp [a,liftPrefix]; positivity
  have hNorm : ‖(WithLp.toLp 2 (Fin.cons (-a) (0 : Fin 3→ℝ)) : Euclidean4)‖=a := by
    apply (sq_eq_sq₀ (norm_nonneg _) ha0).mp
    rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_succ]
    simp [abs_of_nonneg ha0]
  rw [hNorm]
  simpa [a,liftPrefix] using
    (show (((Finset.univ : Finset (Fin k)).filter fun i=>i.val<j.val).card:ℝ) ≤ (k:ℝ) from
      by exact_mod_cast ((Finset.card_filter_le _ _).trans_eq (Finset.card_univ.trans (Fintype.card_fin _))))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem ambientGradient_seminorm_le (d : E) (f : 𝓢(E,ℂ)) (a b : ℕ) :
    SchwartzMap.seminorm ℂ a b (ambientGradient d f) ≤ ‖d‖*SchwartzMap.seminorm ℂ a (b+1) f := by
  apply SchwartzMap.seminorm_le_bound ℂ _ _ _ (by positivity)
  intro x
  let g := SchwartzMap.fderivCLM ℂ E ℂ f
  have he : (ambientGradient d f : E→ℂ)=fun x=>g x d := by
    funext x
    rfl
  rw [he]
  have hG := norm_iteratedFDeriv_clm_apply_const (c:=d) (n:=b) (x:=x) ((g.smooth b).contDiffAt) le_rfl
  have hN :
      ‖iteratedFDeriv ℝ b (g : E→(E→L[ℝ]ℂ)) x‖=‖iteratedFDeriv ℝ (b+1) (f : E→ℂ) x‖ := by
    exact norm_iteratedFDeriv_fderiv
  rw [hN] at hG
  calc
    _ ≤ ‖x‖^a*(‖d‖*‖iteratedFDeriv ℝ (b+1) (f : E→ℂ) x‖) :=
      mul_le_mul_of_nonneg_left hG (by positivity)
    _ = ‖d‖*(‖x‖^a*‖iteratedFDeriv ℝ (b+1) (f : E→ℂ) x‖) := by ring
    _ ≤ ‖d‖*SchwartzMap.seminorm ℂ a (b+1) f :=
      mul_le_mul_of_nonneg_left (SchwartzMap.le_seminorm ℂ a (b+1) f x) (norm_nonneg _)

theorem ambientIteratedTests_seminorm_le {k : ℕ} (G : WickGapChart k E) (f : 𝓢(E,ℂ)) (a : ℕ) :
    ∀ j b, SchwartzMap.seminorm ℂ a b (ambientIteratedTests G f j) ≤
      ‖G.lift (fun _=>1)‖^j*SchwartzMap.seminorm ℂ a (b+j) f := by
  intro j
  induction j with
  | zero => intro b; simp [ambientIteratedTests]
  | succ j ih =>
    intro b
    have h := ambientGradient_seminorm_le (G.lift (fun _=>1)) (ambientIteratedTests G f j) a b
    change SchwartzMap.seminorm ℂ a b (ambientIteratedTests G f (j+1)) ≤ _ at h
    refine (h.trans (mul_le_mul_of_nonneg_left (ih (b+1)) (norm_nonneg _))).trans_eq ?_
    rw [show b+1+j=b+(j+1) by omega,pow_succ,←mul_assoc,mul_comm ‖G.lift (fun _=>1)‖]

/-- Exact explicit growth inherited by the physical absolute test chart.
The constants contain no arity-dependent choice. -/
theorem absolute_Wick_regulator_growth_explicit {F : ScalarFamily} (K : TemperedSchwingerTimeTube F)
    (M : ℕ) (A B : ℝ) (hA : 0 < A)
    (hT : ∀ k z,z∈positiveProductTube k → ∀ x,
      ‖K.eval k z x‖ ≤ A * Real.exp (B*(k:ℝ)^2) *
        (((1+‖x‖) * (1+∑ j, ‖z j‖) * (1+∑ j, (z j).re⁻¹))^(M*k)))
    (k : ℕ) (e : Fin k→ℝ) (δ : ℝ) (hδ : δ∈Ioc (0:ℝ) 1)
    (hlo : ∀ i,δ ≤ e i) (hhi : ∀ i,e i ≤ 2) (X : AbsoluteTuple (k+1)) :
    ‖ambientRegulatedValue K (absoluteWickGapChart k) (realVectorCutoff e) X‖ ≤
      (A*Real.exp (B*(k:ℝ)^2)*((1+3*(k:ℝ))*(1+(k:ℝ))*9)^(M*k))*
      (δ⁻¹)^(M*k)*(1+‖X‖)^(2*M*k) := by
  let G := absoluteWickGapChart k
  let D : ℝ := (1+(k:ℝ)*(2+1))*(1+(k:ℝ))
  let C := A*Real.exp (B*(k:ℝ)^2)*D^(M*k)
  have h0 : 0 ≤ C*(δ⁻¹)^(M*k) := by dsimp [C,D]; positivity [hδ.1]
  have h2 : (1+‖G.read‖)^(2*M*k) ≤ 3^(2*M*k) := by
    apply pow_le_pow_left₀ (by positivity)
    linarith [absolute_gap_read_norm k]
  have hG := vectorCutoff_growth_explicit K M A B hA hT k e δ hδ hlo hhi (G.read X)
  change ‖ambientRegulatedValue K G (realVectorCutoff e) X‖ ≤ C*(δ⁻¹)^(M*k)*(1+‖G.read X‖)^(2*M*k) at hG
  refine hG.trans ((mul_le_mul_of_nonneg_left ((ambient_regulator_weight G X).trans
    (mul_le_mul_of_nonneg_right h2 (by positivity))) h0).trans_eq ?_)
  have hD : D=(1+3*(k:ℝ))*(1+(k:ℝ)) := by dsimp [D]; ring
  have h3 : (3:ℝ)^(2*M*k)=9^(M*k) := by
    rw [show 2*M*k=2*(M*k) by ring,pow_mul,show (3:ℝ)^2=9 by norm_num]
  rw [h3]
  dsimp [C]
  simp only [hD,mul_pow]
  ring

theorem quantitative_absolute_Wick_common_test {F : ScalarFamily}
    (K : TemperedSchwingerTimeTube F) (M : ℕ) (A B : ℝ) (hA : 0 < A)
    (hT : ∀ k z,z∈positiveProductTube k → ∀ x,
      ‖K.eval k z x‖ ≤ A * Real.exp (B*(k:ℝ)^2) *
        (((1+‖x‖) * (1+∑ j, ‖z j‖) * (1+∑ j, (z j).re⁻¹))^(M*k)))
    (k : ℕ) (f : Test (k+1)) {J : ℝ} (hJ : 0 ≤ J)
    (hWeight : ∀ j ≤ M*k+1,(∫ w,(1+‖w‖)^(2*M*k)*
      ‖ambientIteratedTests (absoluteWickGapChart k) f j w‖) ≤ J)
    (e : ℝ) (he : e∈Ioc (0:ℝ) (1/2)) :
    ‖(∫ x,K.eval k (fun i => (e:ℂ)-I*timeGaps x i) (spaceGaps x)*f x)‖ ≤
      (M*k+2:ℕ) * ((A*Real.exp (B*(k:ℝ)^2)*((1+3*(k:ℝ))*(1+(k:ℝ))*9)^(M*k))*2^(M*k)*J) := by
  letI : (volume : Measure Euclidean4).IsAddHaarMeasure := by
    rw [←(EuclideanSpace.basisFun (Fin 4) ℝ).addHaar_eq_volume]
    infer_instance
  letI : (volume : Measure (AbsoluteTuple (k+1))).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  have h := quantitative_Wick_common_ray_bound K (absoluteWickGapChart k)
    (show 0 ≤ A*Real.exp (B*(k:ℝ)^2)*((1+3*(k:ℝ))*(1+(k:ℝ))*9)^(M*k) by positivity) hJ
    (absolute_Wick_regulator_growth_explicit K M A B hA hT k) f hWeight e he
  unfold ambientTestedPairing at h
  simp only [absoluteRegulatedValue_apply,realVectorCutoff] at h
  exact h

#print axioms absolute_Wick_regulator_growth_explicit
#print axioms quantitative_absolute_Wick_common_test
end OSWActualTemporalBoundary


noncomputable section
open Set Filter Complex MeasureTheory
open scoped Topology SchwartzMap BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

namespace OSWActualTemporalBoundary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [(volume : Measure E).IsAddHaarMeasure]

/-- Local uniform polynomial control of the existing ambient ray.
It is uniform in the variable Schwartz test, as needed to
differentiate a moving compact-momentum test through the same ray. -/
theorem ambient_ray_local_weight_bound {F : ScalarFamily} (K : TemperedSchwingerTimeTube F)
    {k : ℕ} (D : WickGapChart k E) (b : Fin k→ℂ) (v : Fin k→ℝ) {t : ℝ}
    (ht : rayCutoff b v (t:ℂ)∈positiveProductTube k) :
    ∃ (N : ℕ) (A : ℝ), 0≤A ∧
      ∀ᶠ s : ℝ in 𝓝 t, ∀ x : E,
        ‖ambientRegulatedValue K D (rayCutoff b v (s:ℂ)) x‖≤A*(1+‖x‖)^N := by
  obtain ⟨d,r,hd,hr,hlo⟩ := ray_open_lowerBound b v (q:=(t:ℂ)) ht
  let R := ‖b‖+(‖(t:ℂ)‖+r)*‖v‖
  have hR : 0≤R := by dsimp [R]; positivity
  obtain ⟨M,_,hBound⟩ := independentRegulated_uniform_poly_bound K
  obtain ⟨C,hC,hB⟩ := hBound k R d hR hd
  let A := C*(1+‖D.read‖)^(2*M*k)
  refine ⟨2*M*k,A,by dsimp [A]; positivity,?_⟩
  have hB₀ : ∀ᶠ s : ℝ in 𝓝 t, (s:ℂ)∈Metric.ball (t:ℂ) r :=
    (Complex.continuous_ofReal.tendsto t).eventually (Metric.ball_mem_nhds _ hr)
  filter_upwards [hB₀] with s hs x
  exact (hB _ (hlo _ hs) (rayCutoff_norm_bound b v hr.le hs) (D.read x)).trans
    ((mul_le_mul_of_nonneg_left (ambient_regulator_weight D x) hC.le).trans_eq (by dsimp [A]; ring))

#print axioms ambient_ray_local_weight_bound
end OSWActualTemporalBoundary
