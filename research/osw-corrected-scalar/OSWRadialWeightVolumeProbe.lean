import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerScaleLimit
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger

namespace OSWRadialWeightVolume

def radialKernel (d : ℕ) (r : ℝ) : ℝ := r^(d-1)*((1+r)^(d+1))⁻¹

private theorem radial_le_invSq {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r) :
    radialKernel d r ≤ (1+r)^(-2:ℝ) := by
  have hP : 0 < (1+r:ℝ) := by positivity
  rw [radialKernel,Real.rpow_neg hP.le,show (2:ℝ)=(2:ℕ) from rfl,Real.rpow_natCast]
  have hD : d+1=(d-1)+2 := by omega
  have hbr : r^(d-1) ≤ (1+r)^(d-1) := pow_le_pow_left₀ hr.le (by linarith) _
  refine (mul_le_mul_of_nonneg_right hbr (by positivity)).trans_eq ?_
  rw [hD]
  rw [pow_add,mul_inv_rev]
  have h0 : (1+r)^(d-1)≠0 := by positivity
  field_simp

private theorem radial_small {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : r∈Ioc (0:ℝ) 1) :
    radialKernel d r ≤ 1 := by
  have h := radial_le_invSq hd hr.1
  rw [Real.rpow_neg (by linarith [hr.1] : 0 ≤ 1+r),show (2:ℝ)=(2:ℕ) from rfl,Real.rpow_natCast] at h
  apply h.trans
  rw [←inv_one]
  exact inv_anti₀ zero_lt_one (one_le_pow₀ (by linarith [hr.1]))

private theorem radial_large {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : r∈Ioi (1:ℝ)) :
    radialKernel d r ≤ r^(-2:ℝ) := by
  have h0 : 0 < r := zero_lt_one.trans hr
  have h := radial_le_invSq hd h0
  apply h.trans
  rw [Real.rpow_neg (by positivity : 0 ≤ 1+r),Real.rpow_neg h0.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos h0 _) (Real.rpow_le_rpow h0.le (by linarith) (by norm_num))

theorem radial_integral_le_two {d : ℕ} (hd : 1 ≤ d) :
    IntegrableOn (radialKernel d) (Ioi 0) ∧ (∫ r in Ioi (0:ℝ),radialKernel d r) ≤ 2 := by
  have hA : IntegrableOn (fun _ : ℝ=>(1:ℝ)) (Ioc 0 1) := intervalIntegrable_const.1
  have hB : IntegrableOn (fun r : ℝ=>r^(-2:ℝ)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  have hC : ContinuousOn (radialKernel d) (Ioi (0:ℝ)) := by
    apply ContinuousOn.mul (continuous_id.pow _).continuousOn
    apply ContinuousOn.inv₀ ((continuous_const.add continuous_id).pow _).continuousOn
    intro x hx
    apply pow_ne_zero
    change 1+x≠0
    linarith [show 0 < x from hx]
  have hPos (r : ℝ) (hr : 0 < r) : 0 ≤ radialKernel d r := by unfold radialKernel; positivity
  have hC₁ := hC.mono (show Ioc (0:ℝ) 1 ⊆ Ioi (0:ℝ) from fun _ hx=>hx.1)
  have hC₂ := hC.mono (show Ioi (1:ℝ) ⊆ Ioi (0:ℝ) from fun x hx=>show 0 < x from zero_lt_one.trans (show 1 < x from hx))
  have hI₁ : IntegrableOn (radialKernel d) (Ioc (0:ℝ) 1) := by
    apply hA.mono' (hC₁.aestronglyMeasurable measurableSet_Ioc)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (hPos x hx.1)]
    exact radial_small hd hx
  have hI₂ : IntegrableOn (radialKernel d) (Ioi (1:ℝ)) := by
    apply hB.mono' (hC₂.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (hPos x (zero_lt_one.trans hx))]
    exact radial_large hd hx
  have hCover : Ioc (0:ℝ) 1 ∪ Ioi 1=Ioi 0 := by
    ext x
    change ((0 < x ∧ x ≤ 1) ∨ 1 < x) ↔ 0 < x
    constructor
    · rintro (h|h) <;> linarith
    · intro h
      by_cases h' : x ≤ 1
      · exact Or.inl ⟨h,h'⟩
      · exact Or.inr (lt_of_not_ge h')
  have hDis : Disjoint (Ioc (0:ℝ) 1) (Ioi 1) := Set.disjoint_left.2 fun x a b=>not_lt_of_ge a.2 b
  refine ⟨by simpa only [hCover] using hI₁.union hI₂,?_⟩
  rw [←hCover,setIntegral_union hDis measurableSet_Ioi hI₁ hI₂]
  have h₁ := setIntegral_mono_on hI₁ hA measurableSet_Ioc (fun x hx=>radial_small hd hx)
  have h₂ := setIntegral_mono_on hI₂ hB measurableSet_Ioi (fun x hx=>radial_large hd hx)
  have h11 : (∫ _ : ℝ in Ioc (0:ℝ) 1,(1:ℝ))=1 := by simp [integral_const,Real.volume_Ioc]
  have h22 : (∫ r : ℝ in Ioi (1:ℝ),r^(-2:ℝ))=1 := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
    norm_num
  rw [h11] at h₁
  rw [h22] at h₂
  linarith

#print axioms radial_integral_le_two
end OSWRadialWeightVolume

namespace OSWRadialWeightVolume

private theorem volumeBall_abs (n : ℕ) :
    (volume : Measure (Fin n→Euclidean4)).real (ball 0 1)=
      ((volume : Measure Euclidean4).real (ball 0 1))^n := by
  rw [Measure.real_def,MeasureTheory.volume_pi_ball _ zero_lt_one]
  simp only [Pi.zero_apply,Finset.prod_const,Finset.card_univ,Fintype.card_fin,ENNReal.toReal_pow,
    Measure.real_def]

/-- Explicit linear radial decay exponent and controlled Haar L¹ mass
in the genuine (block-supremum) norm on absolute spacetime variables. -/
theorem absolute_radial_weight_bound (n : ℕ) (hn : 0 < n) :
    Integrable (fun X : Fin n→Euclidean4=> ((1+‖X‖)^((4*n)+1))⁻¹) ∧
      (∫ X : Fin n→Euclidean4,((1+‖X‖)^((4*n)+1))⁻¹) ≤
        (8*(n:ℝ))*((volume : Measure Euclidean4).real (ball 0 1))^n := by
  let E := Fin n→Euclidean4
  haveI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  letI : (volume : Measure Euclidean4).IsAddHaarMeasure := by
    rw [←(EuclideanSpace.basisFun (Fin 4) ℝ).addHaar_eq_volume]
    infer_instance
  letI : (volume : Measure E).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  have hdim : Module.finrank ℝ E=4*n := by
    dsimp [E]
    rw [Module.finrank_pi_fintype]
    simp [finrank_euclideanSpace_fin,mul_comm]
  have hdim' : 1 ≤ 4*n := by omega
  obtain ⟨hi,hI⟩ := radial_integral_le_two hdim'
  let G (r : ℝ) := ((1+r)^((4*n)+1))⁻¹
  refine ⟨?_,?_⟩
  · change Integrable (fun X : E=>G ‖X‖)
    rw [integrable_fun_norm_addHaar (volume : Measure E),hdim]
    exact hi
  · change (∫ X : E,G ‖X‖) ≤ _
    rw [integral_fun_norm_addHaar (volume : Measure E),hdim,volumeBall_abs,nsmul_eq_mul,smul_eq_mul]
    change ((4*n:ℕ):ℝ)*((((volume : Measure Euclidean4).real (ball 0 1))^n)*
      (∫ r in Ioi (0:ℝ),radialKernel (4*n) r)) ≤ _
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hI (by positivity)) (by positivity)).trans_eq ?_
    push_cast
    ring

#print axioms absolute_radial_weight_bound
end OSWRadialWeightVolume
