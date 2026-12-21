module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import TruthMines.Core.LinearAlgebra.Unitary
public import TruthMines.YangMills4DPlaquetteCorrelationLength.GaussianMomentsAndWick
public import TruthMines.YangMills4DPlaquetteCorrelationLength.GaussianTransportation
public import TruthMines.YangMills4DPlaquetteCorrelationLength.SUNLieChartAndHaar
public import TruthMines.YangMills4DPlaquetteCorrelationLength.TileMaxwellComparison

/-!
# 4D Torus Tile Forest Gauge Fixing, Relative-Entropy Selection, and Gaussian `L²` Coupling
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength

open TruthMines.Core.MeasureTheory.GaugeTheory

open MeasureTheory ProbabilityTheory Filter Topology Set Finset Matrix
open scoped BigOperators Matrix ENNReal

/-! ## Section 1: Abstract Product-Haar-Chart to `stdNormalPi` Bridge & Surface Gaussian Bound -/

private theorem gaussianPDF_zero_one_apply (t : ℝ) :
    gaussianPDF 0 1 t =
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2)) := by
  unfold gaussianPDF
  rw [gaussianPDFReal_def]
  simp

private theorem lintegral_volume_real_eq_stdNormalMeasure {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ t : ℝ, F t ∂volume) =
      ENNReal.ofReal (Real.sqrt (2 * Real.pi)) *
        ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (t ^ 2 / 2)) * F t ∂stdNormalMeasure := by
  have hstd : stdNormalMeasure = (volume : Measure ℝ).withDensity (gaussianPDF 0 1) := by
    unfold stdNormalMeasure
    exact gaussianReal_of_var_ne_zero 0 one_ne_zero
  have hpdf_meas : Measurable (gaussianPDF 0 1) := measurable_gaussianPDF 0 1
  have hg_meas : Measurable (fun t : ℝ =>
      ENNReal.ofReal (Real.exp (t ^ 2 / 2)) * F t) :=
    (ENNReal.continuous_ofReal.comp
      (Real.continuous_exp.comp ((continuous_pow 2).div_const 2))).measurable.mul hF
  rw [hstd, lintegral_withDensity_eq_lintegral_mul _ hpdf_meas hg_meas]
  rw [← lintegral_const_mul _ (hpdf_meas.mul hg_meas)]
  refine lintegral_congr fun t => ?_
  simp only [Pi.mul_apply]
  rw [gaussianPDF_zero_one_apply]
  have hpi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have h1 : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) := by positivity
  have h2 : 0 ≤ Real.sqrt (2 * Real.pi) := le_of_lt hpi_pos
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul h2,
    ← ENNReal.ofReal_mul (mul_nonneg h2 h1)]
  have hprod : Real.sqrt (2 * Real.pi) *
      ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2)) *
      Real.exp (t ^ 2 / 2) = 1 := by
    calc
      Real.sqrt (2 * Real.pi) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2)) *
          Real.exp (t ^ 2 / 2)
          = (Real.sqrt (2 * Real.pi) * (Real.sqrt (2 * Real.pi))⁻¹) *
              (Real.exp (-t ^ 2 / 2) * Real.exp (t ^ 2 / 2)) := by ring
      _ = 1 * Real.exp (-t ^ 2 / 2 + t ^ 2 / 2) := by
            rw [mul_inv_cancel₀ (ne_of_gt hpi_pos), ← Real.exp_add]
      _ = 1 := by
            have h0 : -t ^ 2 / 2 + t ^ 2 / 2 = 0 := by ring
            rw [h0, Real.exp_zero, mul_one]
  rw [hprod, ENNReal.ofReal_one, one_mul]

private theorem lintegral_volume_fin_eq_stdNormalPi :
    ∀ (M : ℕ) {F : (Fin M → ℝ) → ℝ≥0∞}, Measurable F →
      (∫⁻ z : Fin M → ℝ, F z ∂volume) =
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi)) ^ M) *
          ∫⁻ z : Fin M → ℝ,
            ENNReal.ofReal (Real.exp ((1 / 2 : ℝ) * ∑ i : Fin M, (z i) ^ 2)) * F z
            ∂(stdNormalPi (Fin M))
  | 0, F, _ => by
      have hvol_univ : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
        change (Measure.pi fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ = 1
        simp
      have hstd_univ : (stdNormalPi (Fin 0)) Set.univ = 1 := by
        have : IsProbabilityMeasure (stdNormalPi (Fin 0)) := by
          unfold stdNormalPi; infer_instance
        exact measure_univ
      rw [lintegral_unique F, lintegral_unique, hvol_univ, hstd_univ]
      simp
  | M + 1, F, hF => by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) => ℝ) 0
      have hmp_vol : MeasurePreserving e (volume : Measure (Fin (M + 1) → ℝ))
          ((volume : Measure ℝ).prod (volume : Measure (Fin M → ℝ))) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (M + 1) => (volume : Measure ℝ)) 0
      have hmp_std : MeasurePreserving e (stdNormalPi (Fin (M + 1)))
          (stdNormalMeasure.prod (stdNormalPi (Fin M))) := by
        unfold stdNormalPi
        exact measurePreserving_piFinSuccAbove (fun _ : Fin (M + 1) => stdNormalMeasure) 0
      have h1 : (∫⁻ z : Fin (M + 1) → ℝ, F z ∂volume) =
          ∫⁻ p : ℝ × (Fin M → ℝ), F (e.symm p)
            ∂((volume : Measure ℝ).prod (volume : Measure (Fin M → ℝ))) :=
        ((hmp_vol.symm e).lintegral_comp_emb e.symm.measurableEmbedding F).symm
      rw [h1, lintegral_prod (fun p => F (e.symm p)) (hF.comp e.symm.measurable).aemeasurable]
      have h_inner : ∀ t : ℝ,
          (∫⁻ y : Fin M → ℝ, F (e.symm (t, y)) ∂volume) =
            ENNReal.ofReal ((Real.sqrt (2 * Real.pi)) ^ M) *
              ∫⁻ y : Fin M → ℝ,
                ENNReal.ofReal (Real.exp ((1 / 2 : ℝ) * ∑ i : Fin M, (y i) ^ 2)) *
                  F (e.symm (t, y)) ∂(stdNormalPi (Fin M)) := fun t =>
        lintegral_volume_fin_eq_stdNormalPi M
          (hF.comp (e.symm.measurable.comp (measurable_const.prodMk measurable_id)))
      simp_rw [h_inner]
      have hg_meas : Measurable (fun p : ℝ × (Fin M → ℝ) =>
          ENNReal.ofReal (Real.exp ((1 / 2 : ℝ) * ∑ i : Fin M, (p.2 i) ^ 2)) *
            F (e.symm p)) := by
        have hexp_cont : Continuous (fun p : ℝ × (Fin M → ℝ) =>
            Real.exp ((1 / 2 : ℝ) * ∑ i : Fin M, (p.2 i) ^ 2)) :=
          Real.continuous_exp.comp (continuous_const.mul
            (continuous_finsetSum Finset.univ fun i _ =>
              ((continuous_apply i).comp continuous_snd).pow 2))
        exact (ENNReal.continuous_ofReal.comp hexp_cont).measurable.mul
          (hF.comp e.symm.measurable)
      have _ : SigmaFinite (stdNormalPi (Fin M)) := by unfold stdNormalPi; infer_instance
      rw [lintegral_const_mul _ hg_meas.lintegral_prod_right']
      rw [lintegral_volume_real_eq_stdNormalMeasure hg_meas.lintegral_prod_right']
      rw [← mul_assoc]
      have hpow : ENNReal.ofReal ((Real.sqrt (2 * Real.pi)) ^ M) *
          ENNReal.ofReal (Real.sqrt (2 * Real.pi)) =
          ENNReal.ofReal ((Real.sqrt (2 * Real.pi)) ^ (M + 1)) := by
        rw [← ENNReal.ofReal_mul (pow_nonneg (Real.sqrt_nonneg _) _), pow_succ]
      rw [hpow]
      congr 1
      have hpull : ∀ t : ℝ,
          ENNReal.ofReal (Real.exp (t ^ 2 / 2)) *
            (∫⁻ y : Fin M → ℝ,
              ENNReal.ofReal (Real.exp ((1 / 2 : ℝ) * ∑ i : Fin M, (y i) ^ 2)) *
                F (e.symm (t, y)) ∂(stdNormalPi (Fin M))) =
            ∫⁻ y : Fin M → ℝ,
              ENNReal.ofReal (Real.exp (t ^ 2 / 2)) *
                (ENNReal.ofReal (Real.exp ((1 / 2 : ℝ) * ∑ i : Fin M, (y i) ^ 2)) *
                  F (e.symm (t, y))) ∂(stdNormalPi (Fin M)) := fun t => by
        have hgy_meas : Measurable (fun y : Fin M → ℝ =>
            ENNReal.ofReal (Real.exp ((1 / 2 : ℝ) * ∑ i : Fin M, (y i) ^ 2)) *
              F (e.symm (t, y))) :=
          (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul
            (continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).pow 2)))).measurable.mul
            (hF.comp (e.symm.measurable.comp
              ((measurable_const : Measurable (fun _ : Fin M → ℝ => t)).prodMk measurable_id)))
        exact (lintegral_const_mul _ hgy_meas).symm
      simp_rw [hpull]
      have hcomb_meas : Measurable (fun p : ℝ × (Fin M → ℝ) =>
          ENNReal.ofReal (Real.exp (p.1 ^ 2 / 2)) *
            (ENNReal.ofReal (Real.exp ((1 / 2 : ℝ) * ∑ i : Fin M, (p.2 i) ^ 2)) *
              F (e.symm p))) :=
        (ENNReal.continuous_ofReal.comp
          (Real.continuous_exp.comp ((continuous_fst.pow 2).div_const 2))).measurable.mul hg_meas
      let f_comb : ℝ × (Fin M → ℝ) → ℝ≥0∞ := fun p =>
        ENNReal.ofReal (Real.exp (p.1 ^ 2 / 2)) *
          (ENNReal.ofReal (Real.exp ((1 / 2 : ℝ) * ∑ i : Fin M, (p.2 i) ^ 2)) * F (e.symm p))
      have hprod_eq : (∫⁻ t : ℝ, ∫⁻ y : Fin M → ℝ, f_comb (t, y)
          ∂(stdNormalPi (Fin M)) ∂stdNormalMeasure) =
          ∫⁻ p : ℝ × (Fin M → ℝ), f_comb p ∂(stdNormalMeasure.prod (stdNormalPi (Fin M))) :=
        (lintegral_prod f_comb hcomb_meas.aemeasurable).symm
      change (∫⁻ t : ℝ, ∫⁻ y : Fin M → ℝ, f_comb (t, y)
          ∂(stdNormalPi (Fin M)) ∂stdNormalMeasure) = _
      rw [hprod_eq, ← hmp_std.lintegral_comp_emb e.measurableEmbedding f_comb]
      refine lintegral_congr fun z => ?_
      dsimp only [f_comb]
      rw [e.symm_apply_apply, ← mul_assoc, ← ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _)),
        ← Real.exp_add]
      congr 2
      congr 1
      have hsum : (∑ i : Fin (M + 1), (z i) ^ 2) =
          (z 0) ^ 2 + ∑ j : Fin M, (z (Fin.succAbove 0 j)) ^ 2 :=
        Fin.sum_univ_succAbove _ 0
      have he1 : (e z).1 = z 0 := rfl
      have he2 : ∀ j : Fin M, (e z).2 j = z (Fin.succAbove 0 j) := fun _ => rfl
      simp_rw [he1, he2, hsum]
      ring

/-- Finite-type Lebesgue `lintegral` transferred to `stdNormalPi ι`. -/
theorem lintegral_volume_pi_eq_stdNormalPi {ι : Type*} [Fintype ι]
    {F : (ι → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z : ι → ℝ, F z ∂volume) =
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi)) ^ (Fintype.card ι)) *
        ∫⁻ z : ι → ℝ,
          ENNReal.ofReal (Real.exp ((1 / 2 : ℝ) * ∑ i : ι, (z i) ^ 2)) * F z
          ∂(stdNormalPi ι) := by
  let σ : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card ι) => ℝ) σ
  have hmp_vol : MeasurePreserving e (volume : Measure (ι → ℝ))
      (volume : Measure (Fin (Fintype.card ι) → ℝ)) :=
    measurePreserving_piCongrLeft (fun _ : Fin (Fintype.card ι) => (volume : Measure ℝ)) σ
  have hmp_std : MeasurePreserving e (stdNormalPi ι)
      (stdNormalPi (Fin (Fintype.card ι))) := by
    unfold stdNormalPi
    exact measurePreserving_piCongrLeft (fun _ : Fin (Fintype.card ι) => stdNormalMeasure) σ
  have h1 : (∫⁻ z : ι → ℝ, F z ∂volume) =
      ∫⁻ w : Fin (Fintype.card ι) → ℝ, (F ∘ e.symm) w ∂volume :=
    ((hmp_vol.symm e).lintegral_comp_emb e.symm.measurableEmbedding F).symm
  rw [h1, lintegral_volume_fin_eq_stdNormalPi (Fintype.card ι) (hF.comp e.symm.measurable)]
  congr 1
  rw [← hmp_std.lintegral_comp_emb e.measurableEmbedding]
  refine lintegral_congr fun z => ?_
  dsimp only [Function.comp]
  rw [e.symm_apply_apply]
  congr 3
  have hsum : (∑ k : Fin (Fintype.card ι), (e z k) ^ 2) = ∑ i : ι, (z i) ^ 2 := by
    rw [← σ.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ z (σ i)) ^ 2 = (z i) ^ 2
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
  rw [hsum]

/-- Product-Haar local chart change-of-variables on `Fin K → G`. -/
private theorem lintegral_pi_fin_localChart
    {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [Inhabited G]
    (μ_G : Measure G) [IsProbabilityMeasure μ_G]
    {D : ℕ} {r_chart c_haar : ℝ} (hc_nn : 0 ≤ c_haar)
    {V_chart : Set G} (hV_open : IsOpen V_chart)
    {exp_coord : (Fin D → ℝ) → G} (hexp_meas : Measurable exp_coord)
    {j_haar : (Fin D → ℝ) → ℝ} (hj_cont : Continuous j_haar)
    (h_one : ∀ {F : G → ℝ≥0∞}, Measurable F →
      (∫⁻ U in V_chart, F U ∂μ_G) =
        ENNReal.ofReal c_haar *
          ∫⁻ x in {x : Fin D → ℝ | (∑ a : Fin D, (x a) ^ 2) < r_chart ^ 2},
            ENNReal.ofReal (j_haar x) * F (exp_coord x) ∂volume) :
    ∀ (K : ℕ) {F : (Fin K → G) → ℝ≥0∞}, Measurable F →
      (∫⁻ V in {V : Fin K → G | ∀ k : Fin K, V k ∈ V_chart}, F V
          ∂(Measure.pi fun _ : Fin K => μ_G)) =
        ENNReal.ofReal (c_haar ^ K) *
          ∫⁻ x in {x : Fin K → Fin D → ℝ |
              ∀ k : Fin K, (∑ a : Fin D, (x k a) ^ 2) < r_chart ^ 2},
            (∏ k : Fin K, ENNReal.ofReal (j_haar (x k))) *
              F (fun k => exp_coord (x k)) ∂volume
  | 0, F, _ => by
      have hsG : {V : Fin 0 → G | ∀ k : Fin 0, V k ∈ V_chart} = Set.univ := by ext V; simp
      have hsR : {x : Fin 0 → Fin D → ℝ |
          ∀ k : Fin 0, (∑ a : Fin D, (x k a) ^ 2) < r_chart ^ 2} = Set.univ := by ext x; simp
      have hG_univ : (Measure.pi fun _ : Fin 0 => μ_G) Set.univ = 1 := measure_univ
      have hR_univ : (volume : Measure (Fin 0 → Fin D → ℝ)) Set.univ = 1 := by
        change (Measure.pi fun _ : Fin 0 => (volume : Measure (Fin D → ℝ))) Set.univ = 1
        simp
      rw [hsG, hsR, Measure.restrict_univ, Measure.restrict_univ,
        lintegral_unique F, lintegral_unique, hG_univ, hR_univ]
      simp only [mul_one, pow_zero, ENNReal.ofReal_one, one_mul, Finset.univ_eq_empty,
        Finset.prod_empty]
      exact congrArg F (Subsingleton.elim _ _)
  | K + 1, F, hF => by
      let B_D : Set (Fin D → ℝ) := {x : Fin D → ℝ | (∑ a : Fin D, (x a) ^ 2) < r_chart ^ 2}
      have hBD_open : IsOpen B_D :=
        isOpen_lt (continuous_finsetSum Finset.univ fun a _ => (continuous_apply a).pow 2)
          continuous_const
      have hV_meas : MeasurableSet V_chart := hV_open.measurableSet
      have hBD_meas : MeasurableSet B_D := hBD_open.measurableSet
      have hsG_meas : MeasurableSet {V : Fin (K + 1) → G | ∀ k, V k ∈ V_chart} := by
        have : {V : Fin (K + 1) → G | ∀ k, V k ∈ V_chart} =
            ⋂ k : Fin (K + 1), (fun V : Fin (K + 1) → G => V k) ⁻¹' V_chart := by
          ext V; simp
        rw [this]
        exact MeasurableSet.iInter fun k => hV_meas.preimage (measurable_pi_apply k)
      have hsGK_meas : MeasurableSet {V : Fin K → G | ∀ k, V k ∈ V_chart} := by
        have : {V : Fin K → G | ∀ k, V k ∈ V_chart} =
            ⋂ k : Fin K, (fun V : Fin K → G => V k) ⁻¹' V_chart := by
          ext V; simp
        rw [this]
        exact MeasurableSet.iInter fun k => hV_meas.preimage (measurable_pi_apply k)
      have hsR_meas : MeasurableSet
          {x : Fin (K + 1) → Fin D → ℝ | ∀ k, x k ∈ B_D} := by
        have : {x : Fin (K + 1) → Fin D → ℝ | ∀ k, x k ∈ B_D} =
            ⋂ k : Fin (K + 1), (fun x : Fin (K + 1) → Fin D → ℝ => x k) ⁻¹' B_D := by
          ext x; simp
        rw [this]
        exact MeasurableSet.iInter fun k => hBD_meas.preimage (measurable_pi_apply k)
      have hsRK_meas : MeasurableSet {x : Fin K → Fin D → ℝ | ∀ k, x k ∈ B_D} := by
        have : {x : Fin K → Fin D → ℝ | ∀ k, x k ∈ B_D} =
            ⋂ k : Fin K, (fun x : Fin K → Fin D → ℝ => x k) ⁻¹' B_D := by
          ext x; simp
        rw [this]
        exact MeasurableSet.iInter fun k => hBD_meas.preimage (measurable_pi_apply k)
      let eG := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) => G) 0
      let eR := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) => Fin D → ℝ) 0
      have hmpG : MeasurePreserving eG (Measure.pi fun _ : Fin (K + 1) => μ_G)
          (μ_G.prod (Measure.pi fun _ : Fin K => μ_G)) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (K + 1) => μ_G) 0
      have hmpR : MeasurePreserving eR (volume : Measure (Fin (K + 1) → Fin D → ℝ))
          ((volume : Measure (Fin D → ℝ)).prod (volume : Measure (Fin K → Fin D → ℝ))) :=
        measurePreserving_piFinSuccAbove
          (fun _ : Fin (K + 1) => (volume : Measure (Fin D → ℝ))) 0
      rw [← lintegral_indicator hsG_meas]
      have hG1 : (∫⁻ V : Fin (K + 1) → G,
            ({V | ∀ k, V k ∈ V_chart} : Set (Fin (K + 1) → G)).indicator F V
            ∂(Measure.pi fun _ : Fin (K + 1) => μ_G)) =
          ∫⁻ p : G × (Fin K → G),
            ({V | ∀ k, V k ∈ V_chart} : Set (Fin (K + 1) → G)).indicator F (eG.symm p)
            ∂(μ_G.prod (Measure.pi fun _ : Fin K => μ_G)) :=
        ((hmpG.symm eG).lintegral_comp_emb eG.symm.measurableEmbedding _).symm
      rw [hG1, lintegral_prod (fun p => ({V | ∀ k, V k ∈ V_chart} : Set (Fin (K + 1) → G)).indicator F (eG.symm p)) ((hF.indicator hsG_meas).comp eG.symm.measurable).aemeasurable]
      have hind_split : ∀ (u : G) (W : Fin K → G),
          ({V | ∀ k, V k ∈ V_chart} : Set (Fin (K + 1) → G)).indicator F (eG.symm (u, W)) =
            V_chart.indicator (fun _ => 1) u *
              ({W' : Fin K → G | ∀ j, W' j ∈ V_chart}).indicator
                (fun W' => F (eG.symm (u, W'))) W := by
        intro u W
        have h0 : eG.symm (u, W) 0 = u := by
          simp [eG, MeasurableEquiv.piFinSuccAbove_symm_apply]
        have hs : ∀ j : Fin K, eG.symm (u, W) j.succ = W j := fun j => by
          change eG.symm (u, W) (Fin.succAbove 0 j) = W j
          simp [eG, MeasurableEquiv.piFinSuccAbove_symm_apply]
        have hiff : (∀ k : Fin (K + 1), eG.symm (u, W) k ∈ V_chart) ↔
            (u ∈ V_chart ∧ ∀ j : Fin K, W j ∈ V_chart) := by
          rw [Fin.forall_fin_succ]
          simp [h0, hs]
        by_cases hu : u ∈ V_chart <;> by_cases hW : ∀ j : Fin K, W j ∈ V_chart
        · have hboth : eG.symm (u, W) ∈ {V : Fin (K + 1) → G | ∀ k, V k ∈ V_chart} :=
            hiff.mpr ⟨hu, hW⟩
          have hW_mem : W ∈ {W' : Fin K → G | ∀ j, W' j ∈ V_chart} := hW
          simp [Set.indicator_of_mem, hu, hW_mem, hboth]
        · have hnot : eG.symm (u, W) ∉ {V : Fin (K + 1) → G | ∀ k, V k ∈ V_chart} :=
            fun h => hW (hiff.mp h).2
          have hW_not : W ∉ {W' : Fin K → G | ∀ j, W' j ∈ V_chart} := hW
          simp [Set.indicator_of_mem hu, Set.indicator_of_notMem hW_not,
            Set.indicator_of_notMem hnot]
        · have hnot : eG.symm (u, W) ∉ {V : Fin (K + 1) → G | ∀ k, V k ∈ V_chart} :=
            fun h => hu (hiff.mp h).1
          simp [Set.indicator_of_notMem hu, Set.indicator_of_notMem hnot]
        · have hnot : eG.symm (u, W) ∉ {V : Fin (K + 1) → G | ∀ k, V k ∈ V_chart} :=
            fun h => hu (hiff.mp h).1
          simp [Set.indicator_of_notMem hu, Set.indicator_of_notMem hnot]
      simp_rw [hind_split]
      have h_innerG : ∀ u : G,
          (∫⁻ W : Fin K → G,
            V_chart.indicator (fun _ => (1 : ℝ≥0∞)) u *
              ({W' : Fin K → G | ∀ j, W' j ∈ V_chart}).indicator
                (fun W' => F (eG.symm (u, W'))) W
            ∂(Measure.pi fun _ : Fin K => μ_G)) =
          V_chart.indicator
            (fun u' => ENNReal.ofReal (c_haar ^ K) *
              ∫⁻ y in {y : Fin K → Fin D → ℝ | ∀ j, y j ∈ B_D},
                (∏ j : Fin K, ENNReal.ofReal (j_haar (y j))) *
                  F (eG.symm (u', fun j => exp_coord (y j))) ∂volume) u := by
        intro u
        by_cases hu : u ∈ V_chart
        · simp only [Set.indicator_of_mem hu, one_mul]
          rw [lintegral_indicator hsGK_meas]
          exact lintegral_pi_fin_localChart μ_G hc_nn hV_open hexp_meas hj_cont h_one K
            (hF.comp (eG.symm.measurable.comp (measurable_const.prodMk measurable_id)))
        · simp [Set.indicator_of_notMem hu]
      simp_rw [h_innerG]
      rw [lintegral_indicator hV_meas]
      let g_u : G → ℝ≥0∞ := fun u =>
        ∫⁻ y : Fin K → Fin D → ℝ,
          ({y' : Fin K → Fin D → ℝ | ∀ j, y' j ∈ B_D}).indicator
            (fun y' => (∏ j : Fin K, ENNReal.ofReal (j_haar (y' j))) *
              F (eG.symm (u, fun j => exp_coord (y' j)))) y ∂volume
      have hgu_eq : ∀ u : G,
          (∫⁻ y in {y : Fin K → Fin D → ℝ | ∀ j, y j ∈ B_D},
            (∏ j : Fin K, ENNReal.ofReal (j_haar (y j))) *
              F (eG.symm (u, fun j => exp_coord (y j))) ∂volume) = g_u u :=
        fun u => (lintegral_indicator hsRK_meas _).symm
      simp_rw [hgu_eq]
      have hexpK_meas :
          Measurable (fun y : Fin K → Fin D → ℝ => fun j : Fin K => exp_coord (y j)) :=
        Measurable.of_eval fun j => hexp_meas.comp (measurable_pi_apply j)
      have hjK_meas : Measurable (fun y : Fin K → Fin D → ℝ =>
          ∏ j : Fin K, ENNReal.ofReal (j_haar (y j))) :=
        Finset.measurable_prod Finset.univ fun j _ =>
          (ENNReal.continuous_ofReal.comp (hj_cont.comp (continuous_apply j))).measurable
      have hgu_joint_meas : Measurable (fun p : G × (Fin K → Fin D → ℝ) =>
          ({y' : Fin K → Fin D → ℝ | ∀ j, y' j ∈ B_D}).indicator
            (fun y' => (∏ j : Fin K, ENNReal.ofReal (j_haar (y' j))) *
              F (eG.symm (p.1, fun j => exp_coord (y' j)))) p.2) := by
        have hbase : Measurable (fun p : G × (Fin K → Fin D → ℝ) =>
            (∏ j : Fin K, ENNReal.ofReal (j_haar (p.2 j))) *
              F (eG.symm (p.1, fun j => exp_coord (p.2 j)))) :=
          (hjK_meas.comp measurable_snd).mul
            (hF.comp (eG.symm.measurable.comp
              (measurable_fst.prodMk (hexpK_meas.comp measurable_snd))))
        have hset : MeasurableSet ((Set.univ : Set G) ×ˢ {y' : Fin K → Fin D → ℝ | ∀ j, y' j ∈ B_D}) :=
          MeasurableSet.univ.prod hsRK_meas
        have heq : (fun p : G × (Fin K → Fin D → ℝ) =>
            ({y' : Fin K → Fin D → ℝ | ∀ j, y' j ∈ B_D}).indicator
              (fun y' => (∏ j : Fin K, ENNReal.ofReal (j_haar (y' j))) *
                F (eG.symm (p.1, fun j => exp_coord (y' j)))) p.2) =
            ((Set.univ : Set G) ×ˢ {y' : Fin K → Fin D → ℝ | ∀ j, y' j ∈ B_D}).indicator
              (fun p => (∏ j : Fin K, ENNReal.ofReal (j_haar (p.2 j))) *
                F (eG.symm (p.1, fun j => exp_coord (p.2 j)))) := by
          ext ⟨u, y⟩
          by_cases hy : y ∈ {y' : Fin K → Fin D → ℝ | ∀ j, y' j ∈ B_D} <;>
            simp [Set.indicator_of_mem, Set.indicator_of_notMem, hy]
        rw [heq]
        exact hbase.indicator hset
      have hgu_meas : Measurable g_u :=
        @Measurable.lintegral_prod_right' G (Fin K → Fin D → ℝ) _ _
          (volume : Measure (Fin K → Fin D → ℝ)) _ _ hgu_joint_meas
      rw [lintegral_const_mul _ hgu_meas, h_one hgu_meas, ← mul_assoc]
      have hpow : ENNReal.ofReal (c_haar ^ K) * ENNReal.ofReal c_haar =
          ENNReal.ofReal (c_haar ^ (K + 1)) := by
        rw [← ENNReal.ofReal_mul (pow_nonneg hc_nn K), pow_succ]
      rw [hpow]
      congr 1
      change (∫⁻ x0 in B_D, ENNReal.ofReal (j_haar x0) * g_u (exp_coord x0) ∂volume) =
        ∫⁻ x in {x : Fin (K + 1) → Fin D → ℝ | ∀ k, x k ∈ B_D},
          (∏ k : Fin (K + 1), ENNReal.ofReal (j_haar (x k))) *
            F (fun k => exp_coord (x k)) ∂volume
      rw [← lintegral_indicator hBD_meas, ← lintegral_indicator hsR_meas]
      have hRHS_meas : Measurable (fun x' : Fin (K + 1) → Fin D → ℝ =>
          (∏ k : Fin (K + 1), ENNReal.ofReal (j_haar (x' k))) *
            F (fun k => exp_coord (x' k))) :=
        (Finset.measurable_prod Finset.univ fun k _ =>
          (ENNReal.continuous_ofReal.comp (hj_cont.comp (continuous_apply k))).measurable).mul
          (hF.comp (Measurable.of_eval fun k => hexp_meas.comp (measurable_pi_apply k)))
      have hR1 : (∫⁻ x : Fin (K + 1) → Fin D → ℝ,
            ({x' | ∀ k, x' k ∈ B_D} : Set (Fin (K + 1) → Fin D → ℝ)).indicator
              (fun x' => (∏ k : Fin (K + 1), ENNReal.ofReal (j_haar (x' k))) *
                F (fun k => exp_coord (x' k))) x ∂volume) =
          ∫⁻ q : (Fin D → ℝ) × (Fin K → Fin D → ℝ),
            ({x' | ∀ k, x' k ∈ B_D} : Set (Fin (K + 1) → Fin D → ℝ)).indicator
              (fun x' => (∏ k : Fin (K + 1), ENNReal.ofReal (j_haar (x' k))) *
                F (fun k => exp_coord (x' k))) (eR.symm q)
            ∂((volume : Measure (Fin D → ℝ)).prod (volume : Measure (Fin K → Fin D → ℝ))) :=
        ((hmpR.symm eR).lintegral_comp_emb eR.symm.measurableEmbedding _).symm
      rw [hR1, lintegral_prod (fun q => ({x' | ∀ k, x' k ∈ B_D} : Set (Fin (K + 1) → Fin D → ℝ)).indicator (fun x' => (∏ k : Fin (K + 1), ENNReal.ofReal (j_haar (x' k))) * F (fun k => exp_coord (x' k))) (eR.symm q)) ((hRHS_meas.indicator hsR_meas).comp eR.symm.measurable).aemeasurable]
      refine lintegral_congr fun x0 => ?_
      by_cases hx0 : x0 ∈ B_D
      · simp only [Set.indicator_of_mem hx0, g_u]
        have hslice_meas : Measurable (fun y : Fin K → Fin D → ℝ =>
            ({y' : Fin K → Fin D → ℝ | ∀ j, y' j ∈ B_D}).indicator
              (fun y' => (∏ j : Fin K, ENNReal.ofReal (j_haar (y' j))) *
                F (eG.symm (exp_coord x0, fun j => exp_coord (y' j)))) y) :=
          hgu_joint_meas.comp (measurable_const.prodMk measurable_id)
        rw [← lintegral_const_mul (ENNReal.ofReal (j_haar x0)) hslice_meas]
        refine lintegral_congr fun y => ?_
        have h0R : eR.symm (x0, y) 0 = x0 := by
          simp [eR, MeasurableEquiv.piFinSuccAbove_symm_apply]
        have hsR_apply : ∀ j : Fin K, eR.symm (x0, y) j.succ = y j := fun j => by
          change eR.symm (x0, y) (Fin.succAbove 0 j) = y j
          simp [eR, MeasurableEquiv.piFinSuccAbove_symm_apply]
        have hiffR : (∀ k : Fin (K + 1), eR.symm (x0, y) k ∈ B_D) ↔ ∀ j : Fin K, y j ∈ B_D := by
          rw [Fin.forall_fin_succ]
          simp [h0R, hsR_apply, hx0]
        by_cases hy : ∀ j : Fin K, y j ∈ B_D
        · have hmemR : eR.symm (x0, y) ∈ {x' : Fin (K + 1) → Fin D → ℝ | ∀ k, x' k ∈ B_D} :=
            hiffR.mpr hy
          have hy_mem : y ∈ {y' : Fin K → Fin D → ℝ | ∀ j, y' j ∈ B_D} := hy
          simp only [Set.indicator_of_mem hy_mem, Set.indicator_of_mem hmemR]
          have hprod_j : (∏ k : Fin (K + 1), ENNReal.ofReal (j_haar (eR.symm (x0, y) k))) =
              ENNReal.ofReal (j_haar x0) * ∏ j : Fin K, ENNReal.ofReal (j_haar (y j)) := by
            rw [Fin.prod_univ_succ]
            simp [h0R, hsR_apply]
          have hexp_eq : (fun k : Fin (K + 1) => exp_coord (eR.symm (x0, y) k)) =
              eG.symm (exp_coord x0, fun j : Fin K => exp_coord (y j)) := by
            ext k
            refine Fin.cases ?_ ?_ k
            · simp [eR, eG, MeasurableEquiv.piFinSuccAbove_symm_apply]
            · intro j
              change exp_coord (eR.symm (x0, y) (Fin.succAbove 0 j)) =
                eG.symm (exp_coord x0, _) (Fin.succAbove 0 j)
              simp [eR, eG, MeasurableEquiv.piFinSuccAbove_symm_apply]
          rw [hprod_j, hexp_eq, mul_assoc]
        · have hnotR : eR.symm (x0, y) ∉ {x' : Fin (K + 1) → Fin D → ℝ | ∀ k, x' k ∈ B_D} :=
            fun h => hy (hiffR.mp h)
          have hy_not : y ∉ {y' : Fin K → Fin D → ℝ | ∀ j, y' j ∈ B_D} := hy
          simp [Set.indicator_of_notMem hy_not, Set.indicator_of_notMem hnotR]
      · simp only [Set.indicator_of_notMem hx0]
        have hzero : ∀ y : Fin K → Fin D → ℝ,
            ({x' | ∀ k, x' k ∈ B_D} : Set (Fin (K + 1) → Fin D → ℝ)).indicator
              (fun x' => (∏ k : Fin (K + 1), ENNReal.ofReal (j_haar (x' k))) *
                F (fun k => exp_coord (x' k))) (eR.symm (x0, y)) = 0 := by
          intro y
          have hnot : eR.symm (x0, y) ∉ {x' : Fin (K + 1) → Fin D → ℝ | ∀ k, x' k ∈ B_D} := by
            intro h
            have h0 := h 0
            simp [eR, MeasurableEquiv.piFinSuccAbove_symm_apply] at h0
            exact hx0 h0
          simp [Set.indicator_of_notMem hnot]
        simp [hzero]

private theorem lintegral_volume_nested_eq_curried :
    ∀ (K : ℕ) (D : ℕ) {H : (Fin K → Fin D → ℝ) → ℝ≥0∞}, Measurable H →
      (∫⁻ x : Fin K → Fin D → ℝ, H x ∂volume) =
        ∫⁻ w : Fin K × Fin D → ℝ, H (fun k a => w (k, a)) ∂volume
  | 0, D, H, _ => by
      have h1 : (volume : Measure (Fin 0 → Fin D → ℝ)) Set.univ = 1 := by
        change (Measure.pi fun _ : Fin 0 => (volume : Measure (Fin D → ℝ))) Set.univ = 1
        simp
      have h2 : (volume : Measure (Fin 0 × Fin D → ℝ)) Set.univ = 1 := by
        change (Measure.pi fun _ : Fin 0 × Fin D => (volume : Measure ℝ)) Set.univ = 1
        simp
      rw [lintegral_unique H, lintegral_unique, h1, h2]
      simp only [mul_one]
      exact congrArg H (Subsingleton.elim _ _)
  | K + 1, D, H, hH => by
      let eR := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) => Fin D → ℝ) 0
      have hmpR : MeasurePreserving eR (volume : Measure (Fin (K + 1) → Fin D → ℝ))
          ((volume : Measure (Fin D → ℝ)).prod (volume : Measure (Fin K → Fin D → ℝ))) :=
        measurePreserving_piFinSuccAbove
          (fun _ : Fin (K + 1) => (volume : Measure (Fin D → ℝ))) 0
      let is0 : Fin (K + 1) × Fin D → Prop := fun ka => ka.1 = 0
      let eP := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin (K + 1) × Fin D => ℝ) is0
      have hmpP : MeasurePreserving eP (volume : Measure (Fin (K + 1) × Fin D → ℝ))
          ((volume : Measure ({ka : Fin (K + 1) × Fin D // is0 ka} → ℝ)).prod
            (volume : Measure ({ka : Fin (K + 1) × Fin D // ¬is0 ka} → ℝ))) :=
        measurePreserving_piEquivPiSubtypeProd
          (fun _ : Fin (K + 1) × Fin D => (volume : Measure ℝ)) is0
      let σ0 : {ka : Fin (K + 1) × Fin D // is0 ka} ≃ Fin D :=
        { toFun := fun ⟨ka, _⟩ => ka.2
          invFun := fun a => ⟨(0, a), rfl⟩
          left_inv := fun ⟨⟨k, a⟩, hk⟩ => by dsimp [is0] at hk; subst hk; rfl
          right_inv := fun _ => rfl }
      let σK : {ka : Fin (K + 1) × Fin D // ¬is0 ka} ≃ Fin K × Fin D :=
        { toFun := fun ⟨⟨k, a⟩, hk⟩ => ⟨k.pred hk, a⟩
          invFun := fun ⟨j, a⟩ => ⟨(j.succ, a), Fin.succ_ne_zero j⟩
          left_inv := fun ⟨⟨k, a⟩, hk⟩ => by simp [Fin.succ_pred]
          right_inv := fun ⟨j, a⟩ => by simp [Fin.pred_succ] }
      let e0 := MeasurableEquiv.piCongrLeft (fun _ : Fin D => ℝ) σ0
      let eK := MeasurableEquiv.piCongrLeft (fun _ : Fin K × Fin D => ℝ) σK
      have hmp0 : MeasurePreserving e0
          (volume : Measure ({ka : Fin (K + 1) × Fin D // is0 ka} → ℝ))
          (volume : Measure (Fin D → ℝ)) :=
        measurePreserving_piCongrLeft (fun _ : Fin D => (volume : Measure ℝ)) σ0
      have hmpK : MeasurePreserving eK
          (volume : Measure ({ka : Fin (K + 1) × Fin D // ¬is0 ka} → ℝ))
          (volume : Measure (Fin K × Fin D → ℝ)) :=
        measurePreserving_piCongrLeft (fun _ : Fin K × Fin D => (volume : Measure ℝ)) σK
      have hlhs : (∫⁻ x : Fin (K + 1) → Fin D → ℝ, H x ∂volume) =
          ∫⁻ q : (Fin D → ℝ) × (Fin K → Fin D → ℝ), H (eR.symm q)
            ∂((volume : Measure (Fin D → ℝ)).prod (volume : Measure (Fin K → Fin D → ℝ))) :=
        ((hmpR.symm eR).lintegral_comp_emb eR.symm.measurableEmbedding H).symm
      rw [hlhs, lintegral_prod (fun q => H (eR.symm q)) (hH.comp eR.symm.measurable).aemeasurable]
      have h_ih : ∀ x0 : Fin D → ℝ,
          (∫⁻ y : Fin K → Fin D → ℝ, H (eR.symm (x0, y)) ∂volume) =
            ∫⁻ w : Fin K × Fin D → ℝ, H (eR.symm (x0, fun j a => w (j, a))) ∂volume := fun x0 =>
        lintegral_volume_nested_eq_curried K D
          (hH.comp (eR.symm.measurable.comp (measurable_const.prodMk measurable_id)))
      simp_rw [h_ih]
      have hmp_prod : MeasurePreserving ((Prod.map e0 eK) ∘ eP)
          (volume : Measure (Fin (K + 1) × Fin D → ℝ))
          ((volume : Measure (Fin D → ℝ)).prod (volume : Measure (Fin K × Fin D → ℝ))) :=
        (hmp0.prod hmpK).comp hmpP
      let e_tot := eP.trans (MeasurableEquiv.prodCongr e0 eK)
      have hmp_tot : MeasurePreserving e_tot
          (volume : Measure (Fin (K + 1) × Fin D → ℝ))
          ((volume : Measure (Fin D → ℝ)).prod (volume : Measure (Fin K × Fin D → ℝ))) :=
        hmp_prod
      have hcur_meas : Measurable
          (fun p : (Fin D → ℝ) × (Fin K × Fin D → ℝ) =>
            H (eR.symm (p.1, fun j a => p.2 (j, a)))) := by
        refine hH.comp (eR.symm.measurable.comp (measurable_fst.prodMk ?_))
        exact Measurable.of_eval fun j => Measurable.of_eval fun a =>
          (measurable_pi_apply (j, a)).comp measurable_snd
      rw [← lintegral_prod (fun p : (Fin D → ℝ) × (Fin K × Fin D → ℝ) => H (eR.symm (p.1, fun j a => p.2 (j, a)))) hcur_meas.aemeasurable]
      rw [← hmp_tot.lintegral_comp_emb e_tot.measurableEmbedding]
      refine lintegral_congr fun w => ?_
      congr 1
      ext k a
      refine Fin.cases ?_ ?_ k
      · have h0 : eR.symm ((e_tot w).1, fun j a' => (e_tot w).2 (j, a')) 0 = (e_tot w).1 := by
          simp [eR, MeasurableEquiv.piFinSuccAbove_symm_apply]
        rw [h0]
        rfl
      · intro j
        have hs : eR.symm ((e_tot w).1, fun j' a' => (e_tot w).2 (j', a')) j.succ =
            (fun a' => (e_tot w).2 (j, a')) := by
          change eR.symm _ (Fin.succAbove 0 j) = _
          simp [eR, MeasurableEquiv.piFinSuccAbove_symm_apply]
        rw [hs]
        rfl

private theorem ennreal_prod_ofReal {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ a ∈ s, 0 ≤ f a) :
    (∏ a ∈ s, ENNReal.ofReal (f a)) = ENNReal.ofReal (∏ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        ih (fun b hb => hf b (Finset.mem_insert_of_mem hb)),
        ← ENNReal.ofReal_mul (hf a (Finset.mem_insert_self a s))]

/-- **Abstract Product-Haar-Chart to `stdNormalPi` Change-of-Variables Bridge**:
Transfers product-Haar `lintegral`s on `∏_{e ∈ E} V_chart` directly to
`stdNormalPi (Fin (Fintype.card E) × Fin (N² - 1))` with a single strictly positive scalar
`C_tile > 0` (independent of the integrand `F`). -/
theorem exists_tileHaar_gaussianBridge
    {N : ℕ} (hN : 2 ≤ N)
    {E : Type*} [Fintype E]
    (Ψ : (Fin (Fintype.card E) → ℝ) ≃ₗ[ℝ] (E → ℝ))
    {s : ℝ} (hs : 0 < s)
    {r_chart c_haar : ℝ} (hc_pos : 0 < c_haar)
    {V_chart : Set (SUN N)} (hV_open : IsOpen V_chart)
    {j_haar : (Fin (N ^ 2 - 1) → ℝ) → ℝ} (hj_cont : Continuous j_haar)
    (hj_nn : ∀ x : Fin (N ^ 2 - 1) → ℝ, (∑ a, (x a) ^ 2) < r_chart ^ 2 → 0 ≤ j_haar x)
    (h_one : ∀ {F : SUN N → ℝ≥0∞}, Measurable F →
      (∫⁻ U in V_chart, F U ∂(sunHaar N)) =
        ENNReal.ofReal c_haar *
          ∫⁻ x in {x : Fin (N ^ 2 - 1) → ℝ | (∑ a, (x a) ^ 2) < r_chart ^ 2},
            ENNReal.ofReal (j_haar x) *
              F (sunExpCoord (le_trans (by decide) hN) x) ∂volume) :
    let hN1 : 1 ≤ N := le_trans (by decide) hN
    let K := Fintype.card E
    let D := N ^ 2 - 1
    let L_map : (Fin K × Fin D → ℝ) → (E → Fin D → ℝ) :=
      fun z e a => s * Ψ (fun k => z (k, a)) e
    ∃ C_tile : ℝ, 0 < C_tile ∧
      ∀ {F : (E → SUN N) → ℝ≥0∞}, Measurable F →
        (∫⁻ V in {V : E → SUN N | ∀ e : E, V e ∈ V_chart}, F V
            ∂(Measure.pi fun _ : E => sunHaar N)) =
          ENNReal.ofReal C_tile *
            ∫⁻ z in {z : Fin K × Fin D → ℝ |
                ∀ e : E, (∑ a : Fin D, (L_map z e a) ^ 2) < r_chart ^ 2},
              ENNReal.ofReal
                ((∏ e : E, j_haar (L_map z e)) *
                  Real.exp ((1 / 2 : ℝ) * ∑ i : Fin K × Fin D, (z i) ^ 2)) *
                F (fun e => sunExpCoord hN1 (L_map z e))
              ∂(stdNormalPi (Fin K × Fin D)) := by
  intro hN1 K D L_map
  have hs_ne : s ≠ 0 := ne_of_gt hs
  let σ : E ≃ Fin K := Fintype.equivFin E
  let L_flat : (Fin K × Fin D → ℝ) ≃ₗ[ℝ] (Fin K × Fin D → ℝ) :=
    { toFun := fun z ka => s * Ψ (fun j => z (j, ka.2)) (σ.symm ka.1)
      invFun := fun w p => s⁻¹ * Ψ.symm (fun e => w (σ e, p.2)) p.1
      map_add' := fun z₁ z₂ => by
        ext ⟨k, a⟩
        have hlin : (fun j => (z₁ + z₂) (j, a)) =
            (fun j => z₁ (j, a)) + (fun j => z₂ (j, a)) := rfl
        rw [hlin, map_add]
        simp only [Pi.add_apply]
        ring
      map_smul' := fun r z => by
        ext ⟨k, a⟩
        have hlin : (fun j => (r • z) (j, a)) = r • (fun j => z (j, a)) := rfl
        rw [hlin, map_smul]
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring
      left_inv := fun z => by
        ext ⟨j, a⟩
        change s⁻¹ * Ψ.symm (fun e => s * Ψ (fun j' => z (j', a)) (σ.symm (σ e))) j = z (j, a)
        have h1 : (fun e => s * Ψ (fun j' => z (j', a)) (σ.symm (σ e))) =
            s • Ψ (fun j' => z (j', a)) := by
          ext e; simp [Pi.smul_apply, smul_eq_mul]
        rw [h1, map_smul, LinearEquiv.symm_apply_apply]
        simp [Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hs_ne]
      right_inv := fun w => by
        ext ⟨k, a⟩
        change s * Ψ (fun j => s⁻¹ * Ψ.symm (fun e => w (σ e, a)) j) (σ.symm k) = w (k, a)
        have h1 : (fun j => s⁻¹ * Ψ.symm (fun e => w (σ e, a)) j) =
            s⁻¹ • Ψ.symm (fun e => w (σ e, a)) := rfl
        rw [h1, map_smul, LinearEquiv.apply_symm_apply]
        simp [Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hs_ne] }
  let L_cle : (Fin K × Fin D → ℝ) ≃L[ℝ] (Fin K × Fin D → ℝ) :=
    L_flat.toContinuousLinearEquiv
  let μ_push : Measure (Fin K × Fin D → ℝ) :=
    Measure.map L_cle (volume : Measure (Fin K × Fin D → ℝ))
  have _ : μ_push.IsAddHaarMeasure :=
    L_cle.isAddHaarMeasure_map (volume : Measure (Fin K × Fin D → ℝ))
  have hvol_eq : (volume : Measure (Fin K × Fin D → ℝ)) =
      ((volume : Measure (Fin K × Fin D → ℝ)).addHaarScalarFactor μ_push) • μ_push :=
    Measure.isAddLeftInvariant_eq_smul (volume : Measure (Fin K × Fin D → ℝ)) μ_push
  let c_lin : ℝ := ((volume : Measure (Fin K × Fin D → ℝ)).addHaarScalarFactor μ_push : ℝ)
  have hc_lin_pos : 0 < c_lin := by
    exact_mod_cast Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure
      (volume : Measure (Fin K × Fin D → ℝ)) μ_push
  let C_tile : ℝ :=
    c_haar ^ K * c_lin * (Real.sqrt (2 * Real.pi)) ^ (Fintype.card (Fin K × Fin D))
  have hC_pos : 0 < C_tile := by
    have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    exact mul_pos (mul_pos (pow_pos hc_pos K) hc_lin_pos) (pow_pos hpi _)
  refine ⟨C_tile, hC_pos, fun {F} hF => ?_⟩
  let eG := MeasurableEquiv.piCongrLeft (fun _ : Fin K => SUN N) σ
  have hmpG : MeasurePreserving eG (Measure.pi fun _ : E => sunHaar N)
      (Measure.pi fun _ : Fin K => sunHaar N) :=
    measurePreserving_piCongrLeft (fun _ : Fin K => sunHaar N) σ
  have hsE_meas : MeasurableSet {V : E → SUN N | ∀ e : E, V e ∈ V_chart} := by
    have : {V : E → SUN N | ∀ e : E, V e ∈ V_chart} =
        ⋂ e : E, (fun V : E → SUN N => V e) ⁻¹' V_chart := by ext V; simp
    rw [this]
    exact MeasurableSet.iInter fun e => hV_open.measurableSet.preimage (measurable_pi_apply e)
  have hsK_meas : MeasurableSet {W : Fin K → SUN N | ∀ k : Fin K, W k ∈ V_chart} := by
    have : {W : Fin K → SUN N | ∀ k : Fin K, W k ∈ V_chart} =
        ⋂ k : Fin K, (fun W : Fin K → SUN N => W k) ⁻¹' V_chart := by ext W; simp
    rw [this]
    exact MeasurableSet.iInter fun k => hV_open.measurableSet.preimage (measurable_pi_apply k)
  rw [← lintegral_indicator hsE_meas]
  have hstep1 : (∫⁻ V : E → SUN N,
        ({V | ∀ e, V e ∈ V_chart} : Set (E → SUN N)).indicator F V
        ∂(Measure.pi fun _ : E => sunHaar N)) =
      ∫⁻ W in {W : Fin K → SUN N | ∀ k : Fin K, W k ∈ V_chart}, (F ∘ eG.symm) W
        ∂(Measure.pi fun _ : Fin K => sunHaar N) := by
    rw [← (hmpG.symm eG).lintegral_comp_emb eG.symm.measurableEmbedding,
      ← lintegral_indicator hsK_meas]
    refine lintegral_congr fun W => ?_
    have hiff : (∀ e : E, eG.symm W e ∈ V_chart) ↔ ∀ k : Fin K, W k ∈ V_chart := by
      constructor
      · intro h k
        have := h (σ.symm k)
        change W (σ (σ.symm k)) ∈ V_chart at this
        simpa using this
      · intro h e
        exact h (σ e)
    by_cases hW : ∀ k : Fin K, W k ∈ V_chart
    · have h1 : eG.symm W ∈ {V : E → SUN N | ∀ e, V e ∈ V_chart} := hiff.mpr hW
      have h2 : W ∈ {W' : Fin K → SUN N | ∀ k, W' k ∈ V_chart} := hW
      simp [Set.indicator_of_mem, h1, h2]
    · have h1 : eG.symm W ∉ {V : E → SUN N | ∀ e, V e ∈ V_chart} := fun h => hW (hiff.mp h)
      have h2 : W ∉ {W' : Fin K → SUN N | ∀ k, W' k ∈ V_chart} := hW
      simp [Set.indicator_of_notMem, h1, h2]
  rw [hstep1]
  have hexp_cont : Continuous (sunExpCoord hN1) := continuous_sunExpCoord hN1
  let _ : Inhabited (SUN N) := ⟨1⟩
  rw [lintegral_pi_fin_localChart (sunHaar N) (le_of_lt hc_pos) hV_open
    hexp_cont.measurable hj_cont h_one K (hF.comp eG.symm.measurable)]
  let B_K : Set (Fin K → Fin D → ℝ) :=
    {x | ∀ k : Fin K, (∑ a : Fin D, (x k a) ^ 2) < r_chart ^ 2}
  have hBK_meas : MeasurableSet B_K := by
    have : B_K = ⋂ k : Fin K, (fun x : Fin K → Fin D → ℝ => x k) ⁻¹'
        {v : Fin D → ℝ | (∑ a : Fin D, (v a) ^ 2) < r_chart ^ 2} := by ext x; simp [B_K]
    rw [this]
    refine MeasurableSet.iInter fun k => ?_
    exact (isOpen_lt (continuous_finsetSum Finset.univ fun a _ => (continuous_apply a).pow 2)
      continuous_const).measurableSet.preimage (measurable_pi_apply k)
  rw [← lintegral_indicator hBK_meas]
  let H_K : (Fin K → Fin D → ℝ) → ℝ≥0∞ :=
    B_K.indicator fun x =>
      (∏ k : Fin K, ENNReal.ofReal (j_haar (x k))) *
        (F ∘ eG.symm) (fun k => sunExpCoord hN1 (x k))
  have hHK_meas : Measurable H_K := by
    refine Measurable.indicator ?_ hBK_meas
    exact (Finset.measurable_prod Finset.univ fun k _ =>
      (ENNReal.continuous_ofReal.comp (hj_cont.comp (continuous_apply k))).measurable).mul
      ((hF.comp eG.symm.measurable).comp
        (Measurable.of_eval fun k => hexp_cont.measurable.comp (measurable_pi_apply k)))
  change ENNReal.ofReal (c_haar ^ K) * (∫⁻ x, H_K x ∂volume) = _
  rw [lintegral_volume_nested_eq_curried K D hHK_meas]
  let H_flat : (Fin K × Fin D → ℝ) → ℝ≥0∞ := fun w => H_K (fun k a => w (k, a))
  have hHflat_meas : Measurable H_flat :=
    hHK_meas.comp (Measurable.of_eval fun k => Measurable.of_eval fun a =>
      measurable_pi_apply (k, a))
  change ENNReal.ofReal (c_haar ^ K) * (∫⁻ w, H_flat w ∂volume) = _
  rw [hvol_eq, lintegral_smul_measure]
  have hsmul_val :
      ((volume : Measure (Fin K × Fin D → ℝ)).addHaarScalarFactor μ_push) •
        (∫⁻ w, H_flat w ∂μ_push) =
      ENNReal.ofReal c_lin * (∫⁻ w, H_flat w ∂μ_push) := by
    rw [ENNReal.smul_def, smul_eq_mul, ENNReal.ofReal_coe_nnreal]
  rw [hsmul_val, lintegral_map hHflat_meas L_cle.continuous.measurable]
  change ENNReal.ofReal (c_haar ^ K) *
    (ENNReal.ofReal c_lin * ∫⁻ z, (H_flat ∘ L_cle) z ∂volume) = _
  rw [lintegral_volume_pi_eq_stdNormalPi (hHflat_meas.comp L_cle.continuous.measurable)]
  rw [← mul_assoc, ← mul_assoc]
  have hC_rew : ENNReal.ofReal (c_haar ^ K) * ENNReal.ofReal c_lin *
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi)) ^ (Fintype.card (Fin K × Fin D))) =
      ENNReal.ofReal C_tile := by
    rw [← ENNReal.ofReal_mul (pow_nonneg (le_of_lt hc_pos) K),
      ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg (le_of_lt hc_pos) K) (le_of_lt hc_lin_pos))]
  rw [hC_rew]
  congr 1
  let B_Z : Set (Fin K × Fin D → ℝ) :=
    {z | ∀ e : E, (∑ a : Fin D, (L_map z e a) ^ 2) < r_chart ^ 2}
  have hL_cont : Continuous L_map := by
    refine continuous_pi fun e => continuous_pi fun a => ?_
    have hΨ_cont : Continuous (fun v : Fin K → ℝ => Ψ v e) :=
      (continuous_apply e).comp Ψ.toContinuousLinearEquiv.continuous
    exact continuous_const.mul (hΨ_cont.comp (continuous_pi fun k => continuous_apply (k, a)))
  have hBZ_meas : MeasurableSet B_Z := by
    have : B_Z = ⋂ e : E, (fun z : Fin K × Fin D → ℝ => L_map z e) ⁻¹'
        {v : Fin D → ℝ | (∑ a : Fin D, (v a) ^ 2) < r_chart ^ 2} := by ext z; simp [B_Z]
    rw [this]
    refine MeasurableSet.iInter fun e => ?_
    exact (isOpen_lt (continuous_finsetSum Finset.univ fun a _ => (continuous_apply a).pow 2)
      continuous_const).measurableSet.preimage ((continuous_apply e).comp hL_cont).measurable
  rw [← lintegral_indicator hBZ_meas]
  refine lintegral_congr fun z => ?_
  have hLk_eq : ∀ (k : Fin K) (a : Fin D), L_cle z (k, a) = L_map z (σ.symm k) a :=
    fun _ _ => rfl
  have hLk_vec : ∀ k : Fin K, (fun a => L_cle z (k, a)) = L_map z (σ.symm k) := by
    intro k; ext a; exact hLk_eq k a
  have hmem_iff : (fun k a => L_cle z (k, a)) ∈ B_K ↔ z ∈ B_Z := by
    simp only [B_K, B_Z, Set.mem_ofPred_eq, hLk_eq]
    exact ⟨fun h e => by simpa using h (σ e), fun h k => h (σ.symm k)⟩
  by_cases hz : z ∈ B_Z
  · have hzK : (fun k a => L_cle z (k, a)) ∈ B_K := hmem_iff.mpr hz
    simp only [H_flat, H_K, Set.indicator_of_mem hz, Set.indicator_of_mem hzK, Function.comp]
    have hprod_eq : (∏ k : Fin K, ENNReal.ofReal (j_haar (fun a => L_cle z (k, a)))) =
        ENNReal.ofReal (∏ e : E, j_haar (L_map z e)) := by
      have h1 : (∏ k : Fin K, ENNReal.ofReal (j_haar (fun a => L_cle z (k, a)))) =
          ∏ e : E, ENNReal.ofReal (j_haar (L_map z e)) := by
        rw [← σ.prod_comp]
        refine Finset.prod_congr rfl fun e _ => ?_
        rw [hLk_vec, σ.symm_apply_apply]
      rw [h1]
      exact ennreal_prod_ofReal Finset.univ (fun e => j_haar (L_map z e))
        (fun e _ => hj_nn (L_map z e) (hz e))
    have heG_eq : eG.symm (fun k => sunExpCoord hN1 (fun a => L_cle z (k, a))) =
        (fun e => sunExpCoord hN1 (L_map z e)) := by
      funext e
      change sunExpCoord hN1 (fun a => L_cle z (σ e, a)) = sunExpCoord hN1 (L_map z e)
      rw [hLk_vec, σ.symm_apply_apply]
    rw [hprod_eq, heG_eq, ← mul_assoc,
      ← ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _)), mul_comm (Real.exp _)]
  · have hzK : (fun k a => L_cle z (k, a)) ∉ B_K := fun h => hz (hmem_iff.mp h)
    simp [H_flat, H_K, Set.indicator_of_notMem hz, Set.indicator_of_notMem hzK]

/-! ### 1D & Surface-Subspace Gaussian Small-Ball Lower Bounds -/

/-- Elementary 1D Gaussian small-interval lower bound:
for `0 < η ≤ 1`, `stdNormalMeasure [-η, η] ≥ ENNReal.ofReal (η / 5)`. -/
theorem stdNormalMeasure_Icc_ge {η : ℝ} (_hη_pos : 0 < η) (hη_le : η ≤ 1) :
    ENNReal.ofReal (η / 5) ≤ stdNormalMeasure (Set.Icc (-η) η) := by
  have hstd : stdNormalMeasure = (volume : Measure ℝ).withDensity (gaussianPDF 0 1) := by
    unfold stdNormalMeasure
    exact gaussianReal_of_var_ne_zero 0 one_ne_zero
  rw [hstd, withDensity_apply _ measurableSet_Icc]
  have hdens_ge : ∀ t ∈ Set.Icc (-η) η, ENNReal.ofReal (1 / 10 : ℝ) ≤ gaussianPDF 0 1 t := by
    intro t ht
    rw [gaussianPDF_zero_one_apply]
    refine ENNReal.ofReal_le_ofReal ?_
    have ht_sq : t ^ 2 ≤ 1 := by
      have h1 : -1 ≤ t := by linarith [ht.1]
      have h2 : t ≤ 1 := by linarith [ht.2]
      nlinarith
    have hexp_ge : (1 / 2 : ℝ) ≤ Real.exp (-t ^ 2 / 2) := by
      have h1 := Real.add_one_le_exp (-t ^ 2 / 2)
      linarith
    have hsqrt_le : Real.sqrt (2 * Real.pi) ≤ 3 := by
      have hpi4 : 2 * Real.pi ≤ 3 ^ 2 := by linarith [Real.pi_le_four]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, hpi4⟩
    have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have hinv_sqrt : (1 / 3 : ℝ) ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
      rw [one_div, inv_le_inv₀ (by norm_num) hsqrt_pos]
      exact hsqrt_le
    calc
      (1 / 10 : ℝ) ≤ (1 / 3 : ℝ) * (1 / 2 : ℝ) := by norm_num
      _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) :=
            mul_le_mul hinv_sqrt hexp_ge (by norm_num) (by positivity)
  have h1 : (∫⁻ t in Set.Icc (-η) η, ENNReal.ofReal (1 / 10 : ℝ) ∂volume) ≤
      ∫⁻ t in Set.Icc (-η) η, gaussianPDF 0 1 t ∂volume :=
    setLIntegral_mono' measurableSet_Icc hdens_ge
  rw [setLIntegral_const, Real.volume_Icc] at h1
  have hlen : η - (-η) = 2 * η := by ring
  rw [hlen, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 10)] at h1
  have hmul : (1 / 10 : ℝ) * (2 * η) = η / 5 := by ring
  rw [hmul] at h1
  exact h1

private theorem stdNormalPi_box_ge :
    ∀ (M : ℕ) {η : ℝ}, 0 < η → η ≤ 1 →
      ENNReal.ofReal ((η / 5) ^ M) ≤
        (stdNormalPi (Fin M)) {y : Fin M → ℝ | ∀ i : Fin M, |y i| ≤ η}
  | 0, η, _, _ => by
      have hs : {y : Fin 0 → ℝ | ∀ i : Fin 0, |y i| ≤ η} = Set.univ := by ext y; simp
      have _ : IsProbabilityMeasure (stdNormalPi (Fin 0)) := by
        unfold stdNormalPi; infer_instance
      rw [hs, measure_univ]
      simp
  | M + 1, η, hη_pos, hη_le => by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) => ℝ) 0
      have hmp : MeasurePreserving e (stdNormalPi (Fin (M + 1)))
          (stdNormalMeasure.prod (stdNormalPi (Fin M))) := by
        unfold stdNormalPi
        exact measurePreserving_piFinSuccAbove (fun _ : Fin (M + 1) => stdNormalMeasure) 0
      let S1 : Set ℝ := Set.Icc (-η) η
      let SM : Set (Fin M → ℝ) := {y : Fin M → ℝ | ∀ j : Fin M, |y j| ≤ η}
      have hSM_meas : MeasurableSet SM := by
        have : SM = ⋂ j : Fin M, (fun y : Fin M → ℝ => y j) ⁻¹' Set.Icc (-η) η := by
          ext y; simp [SM, abs_le]
        rw [this]
        exact MeasurableSet.iInter fun j => measurableSet_Icc.preimage (measurable_pi_apply j)
      have hpre : {z : Fin (M + 1) → ℝ | ∀ i : Fin (M + 1), |z i| ≤ η} =
          e ⁻¹' (S1 ×ˢ SM) := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, S1, SM, Set.mem_Icc,
          ← abs_le]
        rw [Fin.forall_fin_succ]
        rfl
      rw [hpre, hmp.measure_preimage (measurableSet_Icc.prod hSM_meas).nullMeasurableSet,
        Measure.prod_prod]
      have h1 := stdNormalMeasure_Icc_ge hη_pos hη_le
      have hM := stdNormalPi_box_ge M hη_pos hη_le
      calc
        ENNReal.ofReal ((η / 5) ^ (M + 1))
            = ENNReal.ofReal (η / 5) * ENNReal.ofReal ((η / 5) ^ M) := by
                rw [pow_succ', ENNReal.ofReal_mul (by positivity)]
        _ ≤ stdNormalMeasure S1 * (stdNormalPi (Fin M)) SM := mul_le_mul' h1 hM

private theorem stdNormalPi_finSum_prod (M₁ M₂ : ℕ) :
    let e_sum : (Fin M₁ ⊕ Fin M₂ → ℝ) ≃ᵐ (Fin M₁ → ℝ) × (Fin M₂ → ℝ) :=
      { toEquiv := Equiv.sumArrowEquivProdArrow (Fin M₁) (Fin M₂) ℝ
        measurable_toFun :=
          (Measurable.of_eval fun i => measurable_pi_apply (Sum.inl i)).prodMk
            (Measurable.of_eval fun j => measurable_pi_apply (Sum.inr j))
        measurable_invFun := Measurable.of_eval fun q => by
          cases q with
          | inl i => exact (measurable_pi_apply i).comp measurable_fst
          | inr j => exact (measurable_pi_apply j).comp measurable_snd }
    MeasurePreserving e_sum (stdNormalPi (Fin M₁ ⊕ Fin M₂))
      ((stdNormalPi (Fin M₁)).prod (stdNormalPi (Fin M₂))) := by
  intro e_sum
  -- Factor through piEquivPiSubtypeProd on Sum.isLeft
  let isL : Fin M₁ ⊕ Fin M₂ → Prop := fun q => Sum.isLeft q
  let e_sub := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin M₁ ⊕ Fin M₂ => ℝ) isL
  have hmp_sub : MeasurePreserving e_sub (stdNormalPi (Fin M₁ ⊕ Fin M₂))
      ((stdNormalPi {q : Fin M₁ ⊕ Fin M₂ // isL q}).prod
        (stdNormalPi {q : Fin M₁ ⊕ Fin M₂ // ¬isL q})) := by
    unfold stdNormalPi
    exact measurePreserving_piEquivPiSubtypeProd (fun _ : Fin M₁ ⊕ Fin M₂ => stdNormalMeasure) isL
  let σL : {q : Fin M₁ ⊕ Fin M₂ // isL q} ≃ Fin M₁ :=
    { toFun := fun ⟨q, hq⟩ =>
        match q, hq with
        | Sum.inl i, _ => i
        | Sum.inr _, h => Bool.noConfusion h
      invFun := fun i => ⟨Sum.inl i, rfl⟩
      left_inv := fun ⟨q, hq⟩ => by
        cases q with
        | inl i => rfl
        | inr j => exact Bool.noConfusion hq
      right_inv := fun _ => rfl }
  let σR : {q : Fin M₁ ⊕ Fin M₂ // ¬isL q} ≃ Fin M₂ :=
    { toFun := fun ⟨q, hq⟩ =>
        match q, hq with
        | Sum.inr j, _ => j
        | Sum.inl _, h => absurd rfl h
      invFun := fun j => ⟨Sum.inr j, fun h => Bool.noConfusion h⟩
      left_inv := fun ⟨q, hq⟩ => by
        cases q with
        | inl i => exact absurd rfl hq
        | inr j => rfl
      right_inv := fun _ => rfl }
  let eL := MeasurableEquiv.piCongrLeft (fun _ : Fin M₁ => ℝ) σL
  let eR := MeasurableEquiv.piCongrLeft (fun _ : Fin M₂ => ℝ) σR
  have hmpL : MeasurePreserving eL (stdNormalPi {q : Fin M₁ ⊕ Fin M₂ // isL q})
      (stdNormalPi (Fin M₁)) := by
    unfold stdNormalPi
    exact measurePreserving_piCongrLeft (fun _ : Fin M₁ => stdNormalMeasure) σL
  have hmpR : MeasurePreserving eR (stdNormalPi {q : Fin M₁ ⊕ Fin M₂ // ¬isL q})
      (stdNormalPi (Fin M₂)) := by
    unfold stdNormalPi
    exact measurePreserving_piCongrLeft (fun _ : Fin M₂ => stdNormalMeasure) σR
  have heq : (e_sum : (Fin M₁ ⊕ Fin M₂ → ℝ) → (Fin M₁ → ℝ) × (Fin M₂ → ℝ)) =
      (Prod.map eL eR) ∘ e_sub := by
    funext f
    ext i
    · change f (Sum.inl i) = eL (e_sub f).1 i
      change f (Sum.inl i) = (e_sub f).1 (σL.symm i)
      rfl
    · change f (Sum.inr i) = eR (e_sub f).2 i
      change f (Sum.inr i) = (e_sub f).2 (σR.symm i)
      rfl
  rw [heq]
  exact (hmpL.prod hmpR).comp hmp_sub

/-- Pure finite-dimensional Gram–Schmidt helper extracting an orthonormal decomposition of `ℝ^K`
adapted to the span of `c : S → Fin K → ℝ` (zero `simp` on `EuclideanSpace` / `Submodule.orthogonal`
so elaboration is instantaneous). -/
private theorem exists_subspace_orthonormal_extension {K : ℕ} {S : Type*} [Fintype S]
    (c : S → Fin K → ℝ) :
    ∃ (rW rWp : ℕ) (w : Fin rW ⊕ Fin rWp → Fin K → ℝ) (coeff : S → Fin rW → ℝ),
      rW ≤ Fintype.card S ∧
      rW + rWp = K ∧
      (∀ q₁ q₂ : Fin rW ⊕ Fin rWp,
        (∑ k : Fin K, w q₁ k * w q₂ k) = if q₁ = q₂ then (1 : ℝ) else 0) ∧
      (∀ x : Fin K → ℝ,
        (∑ q : Fin rW ⊕ Fin rWp, (∑ k : Fin K, w q k * x k) ^ 2) = ∑ k : Fin K, (x k) ^ 2) ∧
      (∀ (s : S) (x : Fin K → ℝ),
        (∑ k : Fin K, c s k * x k) =
          ∑ i : Fin rW, coeff s i * (∑ k : Fin K, w (Sum.inl i) k * x k)) ∧
      (∀ s : S, (∑ i : Fin rW, (coeff s i) ^ 2) ≤ ∑ k : Fin K, (c s k) ^ 2) := by
  classical
  let toE : (Fin K → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin K) :=
    (EuclideanSpace.equiv (Fin K) ℝ).symm.toLinearEquiv
  let cE : S → EuclideanSpace ℝ (Fin K) := fun s => toE (c s)
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin K)) := Submodule.span ℝ (Set.range cE)
  let bW : OrthonormalBasis (Fin (Module.finrank ℝ W)) ℝ W := stdOrthonormalBasis ℝ W
  let bWp : OrthonormalBasis (Fin (Module.finrank ℝ ↥Wᗮ)) ℝ ↥Wᗮ := stdOrthonormalBasis ℝ ↥Wᗮ
  let v : Fin (Module.finrank ℝ W) ⊕ Fin (Module.finrank ℝ ↥Wᗮ) → EuclideanSpace ℝ (Fin K) :=
    Sum.elim (fun i => (bW i : EuclideanSpace ℝ (Fin K)))
      (fun j => (bWp j : EuclideanSpace ℝ (Fin K)))
  let w : Fin (Module.finrank ℝ W) ⊕ Fin (Module.finrank ℝ ↥Wᗮ) → Fin K → ℝ :=
    fun q => (v q).ofLp
  let coeff : S → Fin (Module.finrank ℝ W) → ℝ :=
    fun s i => @inner ℝ (EuclideanSpace ℝ (Fin K)) _ (bW i : EuclideanSpace ℝ (Fin K)) (cE s)
  have hrW_le : Module.finrank ℝ W ≤ Fintype.card S := by
    have h1 : Module.finrank ℝ W ≤ (Set.range cE).toFinset.card :=
      finrank_span_le_card (Set.range cE)
    have h2 : (Set.range cE).toFinset.card ≤ Fintype.card S := by
      rw [Set.toFinset_range]
      exact le_trans Finset.card_image_le (by simp)
    exact le_trans h1 h2
  have hsum_rk : Module.finrank ℝ W + Module.finrank ℝ ↥Wᗮ = K := by
    rw [Submodule.finrank_add_finrank_orthogonal W, finrank_euclideanSpace_fin]
  have hw_orth : ∀ q₁ q₂ : Fin (Module.finrank ℝ W) ⊕ Fin (Module.finrank ℝ ↥Wᗮ),
      (∑ k : Fin K, w q₁ k * w q₂ k) = if q₁ = q₂ then (1 : ℝ) else 0 := by
    intro q₁ q₂
    have hinner : (∑ k : Fin K, w q₁ k * w q₂ k) =
        @inner ℝ (EuclideanSpace ℝ (Fin K)) _ (v q₁) (v q₂) := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      change (v q₁).ofLp k * (v q₂).ofLp k = (v q₂).ofLp k * (v q₁).ofLp k
      ring
    rw [hinner]
    cases q₁ with
    | inl i₁ =>
        cases q₂ with
        | inl i₂ =>
            have horth := orthonormal_iff_ite.mp bW.orthonormal i₁ i₂
            rw [Submodule.coe_inner] at horth
            have hite : (if (Sum.inl i₁ : Fin (Module.finrank ℝ W) ⊕ Fin (Module.finrank ℝ ↥Wᗮ)) =
                Sum.inl i₂ then (1 : ℝ) else 0) = if i₁ = i₂ then 1 else 0 := by
              by_cases h : i₁ = i₂ <;> simp [h]
            rw [hite]
            exact horth
        | inr j₂ =>
            have horth : @inner ℝ (EuclideanSpace ℝ (Fin K)) _
                (bWp j₂ : EuclideanSpace ℝ (Fin K)) (bW i₁ : EuclideanSpace ℝ (Fin K)) = 0 :=
              (W.mem_orthogonal' (bWp j₂ : EuclideanSpace ℝ (Fin K))).mp (bWp j₂).2 _ (bW i₁).2
            have h0 : (if (Sum.inl i₁ : Fin (Module.finrank ℝ W) ⊕ Fin (Module.finrank ℝ ↥Wᗮ)) =
                Sum.inr j₂ then (1 : ℝ) else 0) = 0 := by simp
            rw [h0, real_inner_comm]
            exact horth
    | inr j₁ =>
        cases q₂ with
        | inl i₂ =>
            have horth : @inner ℝ (EuclideanSpace ℝ (Fin K)) _
                (bWp j₁ : EuclideanSpace ℝ (Fin K)) (bW i₂ : EuclideanSpace ℝ (Fin K)) = 0 :=
              (W.mem_orthogonal' (bWp j₁ : EuclideanSpace ℝ (Fin K))).mp (bWp j₁).2 _ (bW i₂).2
            have h0 : (if (Sum.inr j₁ : Fin (Module.finrank ℝ W) ⊕ Fin (Module.finrank ℝ ↥Wᗮ)) =
                Sum.inl i₂ then (1 : ℝ) else 0) = 0 := by simp
            rw [h0]
            exact horth
        | inr j₂ =>
            have horth := orthonormal_iff_ite.mp bWp.orthonormal j₁ j₂
            rw [Submodule.coe_inner] at horth
            have hite : (if (Sum.inr j₁ : Fin (Module.finrank ℝ W) ⊕ Fin (Module.finrank ℝ ↥Wᗮ)) =
                Sum.inr j₂ then (1 : ℝ) else 0) = if j₁ = j₂ then 1 else 0 := by
              by_cases h : j₁ = j₂ <;> simp [h]
            rw [hite]
            exact horth
  have hv_on : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro q₁ q₂
    have hinner : @inner ℝ (EuclideanSpace ℝ (Fin K)) _ (v q₁) (v q₂) =
        ∑ k : Fin K, w q₁ k * w q₂ k := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      change (v q₂).ofLp k * (v q₁).ofLp k = (v q₁).ofLp k * (v q₂).ofLp k
      ring
    rw [hinner, hw_orth]
  have hv_span : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    have hfr : Module.finrank ℝ ↥(Submodule.span ℝ (Set.range v)) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin K)) := by
      rw [finrank_span_eq_card hv_on.linearIndependent, Fintype.card_sum,
        Fintype.card_fin, Fintype.card_fin, hsum_rk, finrank_euclideanSpace_fin]
    rw [Submodule.eq_top_of_finrank_eq hfr]
  let b_full : OrthonormalBasis
      (Fin (Module.finrank ℝ W) ⊕ Fin (Module.finrank ℝ ↥Wᗮ)) ℝ
      (EuclideanSpace ℝ (Fin K)) :=
    OrthonormalBasis.mk hv_on hv_span
  have hb_coe : ∀ q, (b_full q : EuclideanSpace ℝ (Fin K)) = v q :=
    fun q => congrFun (OrthonormalBasis.coe_mk hv_on hv_span) q
  refine ⟨Module.finrank ℝ W, Module.finrank ℝ ↥Wᗮ, w, coeff, hrW_le, hsum_rk, hw_orth,
    ?_, ?_, ?_⟩
  · intro x
    let xE : EuclideanSpace ℝ (Fin K) := toE x
    have h1 : (∑ q, (∑ k : Fin K, w q k * x k) ^ 2) =
        ∑ q, (@inner ℝ (EuclideanSpace ℝ (Fin K)) _ (b_full q) xE) ^ 2 := by
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [hb_coe, PiLp.inner_apply]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      change (v q).ofLp k * x k = x k * (v q).ofLp k
      ring
    rw [h1]
    have hpars := b_full.sum_inner_mul_inner xE xE
    have hpars' : (∑ q, (@inner ℝ (EuclideanSpace ℝ (Fin K)) _ (b_full q) xE) ^ 2) =
        @inner ℝ (EuclideanSpace ℝ (Fin K)) _ xE xE := by
      rw [← hpars]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [real_inner_comm xE (b_full q), sq]
    rw [hpars', real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ => ?_
    change ‖x k‖ ^ 2 = (x k) ^ 2
    rw [Real.norm_eq_abs, sq_abs]
  · intro s x
    let xE : EuclideanSpace ℝ (Fin K) := toE x
    have hcs_mem : cE s ∈ W := Submodule.subset_span ⟨s, rfl⟩
    have hexp := b_full.sum_repr' (cE s)
    have hlhs : (∑ k : Fin K, c s k * x k) =
        @inner ℝ (EuclideanSpace ℝ (Fin K)) _ (cE s) xE := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      change c s k * x k = x k * c s k
      ring
    rw [hlhs, ← hexp, sum_inner, Fintype.sum_sum_type]
    have hright_zero : (∑ j : Fin (Module.finrank ℝ ↥Wᗮ),
        @inner ℝ (EuclideanSpace ℝ (Fin K)) _
          (@inner ℝ (EuclideanSpace ℝ (Fin K)) _ (b_full (Sum.inr j)) (cE s) •
            b_full (Sum.inr j)) xE) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have horth : @inner ℝ (EuclideanSpace ℝ (Fin K)) _
          (b_full (Sum.inr j)) (cE s) = 0 := by
        rw [hb_coe]
        exact (W.mem_orthogonal' (bWp j : EuclideanSpace ℝ (Fin K))).mp (bWp j).2 (cE s) hcs_mem
      rw [horth, zero_smul, inner_zero_left]
    rw [hright_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ real_inner_smul_left ]
    have hrep : @inner ℝ (EuclideanSpace ℝ (Fin K)) _ (b_full (Sum.inl i)) (cE s) = coeff s i := by
      rw [hb_coe]; rfl
    have hwx : @inner ℝ (EuclideanSpace ℝ (Fin K)) _ (b_full (Sum.inl i)) xE =
        ∑ k : Fin K, w (Sum.inl i) k * x k := by
      rw [hb_coe, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      change x k * (v (Sum.inl i)).ofLp k = (v (Sum.inl i)).ofLp k * x k
      ring
    rw [hrep, hwx]
  · intro s
    have hpars := b_full.sum_inner_mul_inner (cE s) (cE s)
    have hpars' : (∑ q, (@inner ℝ (EuclideanSpace ℝ (Fin K)) _ (b_full q) (cE s)) ^ 2) =
        @inner ℝ (EuclideanSpace ℝ (Fin K)) _ (cE s) (cE s) := by
      rw [← hpars]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [real_inner_comm (cE s) (b_full q), sq]
    rw [Fintype.sum_sum_type] at hpars'
    have hnn : 0 ≤ ∑ j : Fin (Module.finrank ℝ ↥Wᗮ),
        (@inner ℝ (EuclideanSpace ℝ (Fin K)) _ (b_full (Sum.inr j)) (cE s)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have heq : (∑ i : Fin (Module.finrank ℝ W), (coeff s i) ^ 2) =
        ∑ i : Fin (Module.finrank ℝ W),
          (@inner ℝ (EuclideanSpace ℝ (Fin K)) _ (b_full (Sum.inl i)) (cE s)) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hb_coe]; rfl
    have hnorm : @inner ℝ (EuclideanSpace ℝ (Fin K)) _ (cE s) (cE s) =
        ∑ k : Fin K, (c s k) ^ 2 := by
      rw [real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun k _ => ?_
      change ‖c s k‖ ^ 2 = (c s k) ^ 2
      rw [Real.norm_eq_abs, sq_abs]
    linarith

/-- Standalone Markov inequality on `stdNormalPi (Fin M)` (isolated from context `let`-bindings for
instant elaboration). -/
private theorem stdNormalPi_fin_normSq_markov (M : ℕ) {B : ℝ} (hM : (M : ℝ) ≤ B) :
    ENNReal.ofReal (1 / 2 : ℝ) ≤
      (stdNormalPi (Fin M)) {y : Fin M → ℝ | (∑ m : Fin M, (y m) ^ 2) ≤ 2 * B} := by
  let E_set : Set (Fin M → ℝ) := {y : Fin M → ℝ | (∑ m : Fin M, (y m) ^ 2) ≤ 2 * B}
  have _ : IsProbabilityMeasure (stdNormalPi (Fin M)) := by unfold stdNormalPi; infer_instance
  rcases le_or_gt B 0 with hB0 | hB_pos
  · have hM0 : M = 0 := by
      have hMr : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      have : (M : ℝ) = 0 := by linarith
      exact Nat.cast_eq_zero.mp this
    subst hM0
    have hB_eq0 : B = 0 := by
      have : (0 : ℝ) ≤ B := by simpa using hM
      linarith
    subst hB_eq0
    have hs : E_set = Set.univ := by ext y; simp [E_set]
    change ENNReal.ofReal (1 / 2 : ℝ) ≤ (stdNormalPi (Fin 0)) E_set
    rw [hs, measure_univ]
    exact ENNReal.ofReal_le_one.mpr (by norm_num)
  · have hER_meas : MeasurableSet E_set :=
      isClosed_le
        (continuous_finsetSum Finset.univ fun m _ => (continuous_apply m).pow 2)
        continuous_const |>.measurableSet
    have hint_each : ∀ m : Fin M,
        Integrable (fun y : Fin M → ℝ => (y m) ^ 2) (stdNormalPi (Fin M)) ∧
        (∫ y, (y m) ^ 2 ∂(stdNormalPi (Fin M))) = 1 := by
      intro m
      have heq_comb : (fun y : Fin M → ℝ => (y m) ^ 2) =
          (fun y => (∑ q : Fin M, (if q = m then (1 : ℝ) else 0) * y q) ^ 2) := by
        ext y; congr 1
        rw [Finset.sum_eq_single m]
        · simp
        · intro q _ hqm; simp [hqm]
        · intro h; exact (h (Finset.mem_univ m)).elim
      rw [heq_comb]
      refine ⟨integrable_linearComb_pow _ 2, ?_⟩
      rw [integral_linearComb_pow_two, Finset.sum_eq_single m]
      · simp
      · intro q _ hqm; simp [hqm]
      · intro h; exact (h (Finset.mem_univ m)).elim
    have hint_sum : Integrable (fun y : Fin M → ℝ => ∑ m : Fin M, (y m) ^ 2)
        (stdNormalPi (Fin M)) :=
      integrable_finsetSum Finset.univ fun m _ => (hint_each m).1
    have hexp_sum : (∫ y, (∑ m : Fin M, (y m) ^ 2) ∂(stdNormalPi (Fin M))) ≤ B := by
      rw [integral_finsetSum Finset.univ fun m _ => (hint_each m).1]
      simp_rw [(hint_each _).2]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact hM
    -- Pure Bochner Markov inequality on E_setᶜ
    have hind_int : Integrable (E_setᶜ.indicator (fun _ => (2 * B : ℝ))) (stdNormalPi (Fin M)) :=
      (integrable_const (2 * B)).indicator hER_meas.compl
    have hind_le : ∀ y : Fin M → ℝ,
        E_setᶜ.indicator (fun _ => (2 * B : ℝ)) y ≤ ∑ m : Fin M, (y m) ^ 2 := by
      intro y
      by_cases hy : y ∈ E_setᶜ
      · rw [Set.indicator_of_mem hy]
        simp only [E_set, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hy
        exact le_of_lt hy
      · rw [Set.indicator_of_notMem hy]
        exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hint_mono : (∫ y, E_setᶜ.indicator (fun _ => (2 * B : ℝ)) y ∂(stdNormalPi (Fin M))) ≤
        ∫ y, (∑ m : Fin M, (y m) ^ 2) ∂(stdNormalPi (Fin M)) :=
      integral_mono hind_int hint_sum hind_le
    rw [integral_indicator_const _ hER_meas.compl, smul_eq_mul] at hint_mono
    have hreal_compl : (stdNormalPi (Fin M)).real E_setᶜ ≤ 1 / 2 := by
      have : (stdNormalPi (Fin M)).real E_setᶜ * (2 * B) ≤ B := le_trans hint_mono hexp_sum
      have hdiv : (stdNormalPi (Fin M)).real E_setᶜ ≤ B / (2 * B) :=
        (le_div_iff₀ (by positivity)).mpr this
      have hsimp : B / (2 * B) = 1 / 2 := by field_simp [ne_of_gt hB_pos]
      rwa [hsimp] at hdiv
    have hcompl_le : (stdNormalPi (Fin M)) E_setᶜ ≤ ENNReal.ofReal (1 / 2 : ℝ) := by
      rw [← ENNReal.ofReal_toReal (ne_top_of_lt (measure_lt_top _ _))]
      exact ENNReal.ofReal_le_ofReal (by simpa [Measure.real] using hreal_compl)
    have hprob : (stdNormalPi (Fin M)) E_set + (stdNormalPi (Fin M)) E_setᶜ = 1 :=
      (measure_add_measure_compl hER_meas).trans measure_univ
    have hhalf_add : ENNReal.ofReal (1 / 2 : ℝ) + ENNReal.ofReal (1 / 2 : ℝ) = 1 := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    have hle_add : ENNReal.ofReal (1 / 2 : ℝ) + ENNReal.ofReal (1 / 2 : ℝ) ≤
        (stdNormalPi (Fin M)) E_set + ENNReal.ofReal (1 / 2 : ℝ) := by
      rw [hhalf_add, ← hprob]
      exact add_le_add le_rfl hcompl_le
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hle_add

/-- **Surface-Subspace Gaussian Small-Ball Lower Bound**:
On `stdNormalPi (Fin K × Fin D)` (`1 ≤ D`), simultaneously pinning `|S|` boundary linear
functionals `s ↦ (a ↦ ∑ k, c s k * z (k, a))` (each with `∑ k, (c s k)² ≤ B_c`, `1 ≤ B_c`) inside
the `ℓ²`-ball of radius `ρ_surf ∈ (0, 1]` AND keeping the total Gaussian norm
`∑ i, (z i)² ≤ R_sq` (`R_sq ≥ 2 * K * D + 1`) has probability at least
`(1 / 2) * (ρ_surf / (5 * √(B_c * D * (|S| + 1)))) ^ (|S| * D)`. -/
theorem stdNormalPi_surfaceSubspace_ball_ge
    {K D : ℕ} (hD : 1 ≤ D)
    {S : Type*} [Fintype S]
    (c : S → Fin K → ℝ)
    {B_c : ℝ} (hBc : 1 ≤ B_c)
    (hc_norm : ∀ s : S, (∑ k : Fin K, (c s k) ^ 2) ≤ B_c)
    {ρ_surf : ℝ} (hρ_pos : 0 < ρ_surf) (hρ_le : ρ_surf ≤ 1)
    {R_sq : ℝ} (hR_sq : 2 * ((K * D : ℕ) : ℝ) + 1 ≤ R_sq) :
    let η := ρ_surf / Real.sqrt (B_c * (D : ℝ) * ((Fintype.card S : ℝ) + 1))
    ENNReal.ofReal ((1 / 2 : ℝ) * (η / 5) ^ (Fintype.card S * D)) ≤
      (stdNormalPi (Fin K × Fin D))
        {z : Fin K × Fin D → ℝ |
          (∑ i : Fin K × Fin D, (z i) ^ 2) ≤ R_sq ∧
          ∀ s : S, (∑ a : Fin D, (∑ k : Fin K, c s k * z (k, a)) ^ 2) ≤ ρ_surf ^ 2} := by
  classical
  intro η
  have hDr_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hDr_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hdenom_ge1 : 1 ≤ B_c * (D : ℝ) * ((Fintype.card S : ℝ) + 1) := by
    have hS1 : (1 : ℝ) ≤ (Fintype.card S : ℝ) + 1 := by
      have : (0 : ℝ) ≤ (Fintype.card S : ℝ) := Nat.cast_nonneg _
      linarith
    have hBD1 : (1 : ℝ) ≤ B_c * (D : ℝ) := by nlinarith
    nlinarith
  have hsqrt_ge1 : 1 ≤ Real.sqrt (B_c * (D : ℝ) * ((Fintype.card S : ℝ) + 1)) := by
    calc
      (1 : ℝ) = Real.sqrt 1 := by simp
      _ ≤ Real.sqrt (B_c * (D : ℝ) * ((Fintype.card S : ℝ) + 1)) :=
            Real.sqrt_le_sqrt hdenom_ge1
  have hη_pos : 0 < η := div_pos hρ_pos (lt_of_lt_of_le zero_lt_one hsqrt_ge1)
  have hη_le1 : η ≤ 1 := by
    dsimp only [η]
    rw [div_le_iff₀ (lt_of_lt_of_le zero_lt_one hsqrt_ge1), one_mul]
    exact le_trans hρ_le hsqrt_ge1
  obtain ⟨rW, rWp, w, coeff, hrW_le, hsum_rk, hw_orth, hw_pars, hc_repr, hc_coeff⟩ :=
    exists_subspace_orthonormal_extension c
  -- Orthonormal map straight into `Fin (rW * D) ⊕ Fin (rWp * D)` via `finProdFinEquiv`!
  let eqL : Fin rW × Fin D ≃ Fin (rW * D) := finProdFinEquiv
  let eqR : Fin rWp × Fin D ≃ Fin (rWp * D) := finProdFinEquiv
  let idxEquiv : (Fin rW ⊕ Fin rWp) × Fin D ≃ Fin (rW * D) ⊕ Fin (rWp * D) :=
    { toFun := fun ⟨q, a⟩ =>
        match q with
        | Sum.inl i => Sum.inl (eqL (i, a))
        | Sum.inr j => Sum.inr (eqR (j, a))
      invFun := fun s =>
        match s with
        | Sum.inl m => (Sum.inl (eqL.symm m).1, (eqL.symm m).2)
        | Sum.inr m => (Sum.inr (eqR.symm m).1, (eqR.symm m).2)
      left_inv := fun ⟨q, a⟩ => by cases q <;> simp
      right_inv := fun s => by cases s <;> simp }
  let V_mat : (Fin (rW * D) ⊕ Fin (rWp * D)) → (Fin K × Fin D) → ℝ :=
    fun s kb =>
      let qa := idxEquiv.symm s
      if qa.2 = kb.2 then w qa.1 kb.1 else 0
  have hV_orth : ∀ s₁ s₂ : Fin (rW * D) ⊕ Fin (rWp * D),
      (∑ kb : Fin K × Fin D, V_mat s₁ kb * V_mat s₂ kb) =
        if s₁ = s₂ then (1 : ℝ) else 0 := by
    intro s₁ s₂
    let qa₁ := idxEquiv.symm s₁
    let qa₂ := idxEquiv.symm s₂
    have hs_eq : (s₁ = s₂) ↔ (qa₁ = qa₂) := (idxEquiv.symm.injective.eq_iff).symm
    rw [Fintype.sum_prod_type]
    by_cases ha : qa₁.2 = qa₂.2
    · have hsum_b : ∀ k : Fin K,
          (∑ b : Fin D, V_mat s₁ (k, b) * V_mat s₂ (k, b)) =
            w qa₁.1 k * w qa₂.1 k := by
        intro k
        rw [Finset.sum_eq_single qa₁.2]
        · change (if qa₁.2 = qa₁.2 then w qa₁.1 k else 0) *
              (if qa₂.2 = qa₁.2 then w qa₂.1 k else 0) = w qa₁.1 k * w qa₂.1 k
          simp [ha.symm]
        · intro b _ hba
          change (if qa₁.2 = b then w qa₁.1 k else 0) *
              (if qa₂.2 = b then w qa₂.1 k else 0) = 0
          simp [Ne.symm hba]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [hsum_b, hw_orth]
      have hq_iff : (qa₁.1 = qa₂.1) ↔ (s₁ = s₂) := by
        rw [hs_eq, Prod.ext_iff]
        simp [ha]
      by_cases hq : qa₁.1 = qa₂.1
      · have hs' : s₁ = s₂ := hq_iff.mp hq; simp [hq, hs']
      · have hs' : s₁ ≠ s₂ := mt hq_iff.mpr hq; simp [hq, hs']
    · have h0 : ∀ (k : Fin K) (b : Fin D),
          V_mat s₁ (k, b) * V_mat s₂ (k, b) = 0 := by
        intro k b
        dsimp only [V_mat]
        by_cases hb1 : (idxEquiv.symm s₁).2 = b
        · have hb2 : (idxEquiv.symm s₂).2 ≠ b := fun h => ha (hb1.trans h.symm)
          simp [hb1, hb2]
        · simp [hb1]
      have hne : s₁ ≠ s₂ := fun h => ha (by dsimp only [qa₁, qa₂]; rw [h])
      simp [h0, hne]
  let T : (Fin K × Fin D → ℝ) → (Fin (rW * D) ⊕ Fin (rWp * D) → ℝ) :=
    fun z s => ∑ kb : Fin K × Fin D, V_mat s kb * z kb
  have hT_mp : MeasurePreserving T (stdNormalPi (Fin K × Fin D))
      (stdNormalPi (Fin (rW * D) ⊕ Fin (rWp * D))) :=
    measurePreserving_orthonormal_stdNormalPi V_mat hV_orth
  have hT_idx : ∀ (z : Fin K × Fin D → ℝ) (q : Fin rW ⊕ Fin rWp) (a : Fin D),
      T z (idxEquiv (q, a)) = ∑ k : Fin K, w q k * z (k, a) := by
    intro z q a
    dsimp only [T]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single a]
    · dsimp only [V_mat]; rw [idxEquiv.symm_apply_apply]; simp
    · intro b _ hba
      dsimp only [V_mat]; rw [idxEquiv.symm_apply_apply]; simp [Ne.symm hba]
    · intro h; exact (h (Finset.mem_univ a)).elim
  have hT_parseval : ∀ z : Fin K × Fin D → ℝ,
      (∑ m : Fin (rW * D), (T z (Sum.inl m)) ^ 2) +
        (∑ m : Fin (rWp * D), (T z (Sum.inr m)) ^ 2) =
        ∑ kb : Fin K × Fin D, (z kb) ^ 2 := by
    intro z
    have hsum_lr := Fintype.sum_sum_type (fun s : Fin (rW * D) ⊕ Fin (rWp * D) => (T z s) ^ 2)
    rw [← hsum_lr, ← idxEquiv.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type,
      Finset.sum_comm (s := Finset.univ (α := Fin rW ⊕ Fin rWp)),
      Finset.sum_comm (s := Finset.univ (α := Fin K))]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp_rw [hT_idx]
    exact hw_pars (fun k => z (k, a))
  let e_sum : (Fin (rW * D) ⊕ Fin (rWp * D) → ℝ) ≃ᵐ
      (Fin (rW * D) → ℝ) × (Fin (rWp * D) → ℝ) :=
    { toEquiv := Equiv.sumArrowEquivProdArrow (Fin (rW * D)) (Fin (rWp * D)) ℝ
      measurable_toFun :=
        (Measurable.of_eval fun i => measurable_pi_apply (Sum.inl i)).prodMk
          (Measurable.of_eval fun j => measurable_pi_apply (Sum.inr j))
      measurable_invFun := Measurable.of_eval fun q => by
        cases q with
        | inl i => exact (measurable_pi_apply i).comp measurable_fst
        | inr j => exact (measurable_pi_apply j).comp measurable_snd }
  have hmp_sum : MeasurePreserving e_sum
      (stdNormalPi (Fin (rW * D) ⊕ Fin (rWp * D)))
      ((stdNormalPi (Fin (rW * D))).prod (stdNormalPi (Fin (rWp * D)))) :=
    stdNormalPi_finSum_prod (rW * D) (rWp * D)
  let E_left : Set (Fin (rW * D) → ℝ) := {y₁ | ∀ m : Fin (rW * D), |y₁ m| ≤ η}
  let E_right : Set (Fin (rWp * D) → ℝ) :=
    {y₂ | (∑ m : Fin (rWp * D), (y₂ m) ^ 2) ≤ 2 * ((K * D : ℕ) : ℝ)}
  have hEL_meas : MeasurableSet E_left := by
    have : E_left = ⋂ m : Fin (rW * D),
        (fun y₁ : Fin (rW * D) → ℝ => y₁ m) ⁻¹' Set.Icc (-η) η := by
      ext y₁; simp [E_left, abs_le]
    rw [this]
    exact MeasurableSet.iInter fun m => measurableSet_Icc.preimage (measurable_pi_apply m)
  have hER_meas : MeasurableSet E_right :=
    isClosed_le
      (continuous_finsetSum Finset.univ fun m _ => (continuous_apply m).pow 2)
      continuous_const |>.measurableSet
  have hsub : (e_sum ∘ T) ⁻¹' (E_left ×ˢ E_right) ⊆
      {z : Fin K × Fin D → ℝ |
        (∑ i : Fin K × Fin D, (z i) ^ 2) ≤ R_sq ∧
        ∀ s : S, (∑ a : Fin D, (∑ k : Fin K, c s k * z (k, a)) ^ 2) ≤ ρ_surf ^ 2} := by
    intro z hz
    rcases hz with ⟨hzL, hzR⟩
    have hzL' : ∀ m : Fin (rW * D), |T z (Sum.inl m)| ≤ η := hzL
    have hzR' : (∑ m : Fin (rWp * D), (T z (Sum.inr m)) ^ 2) ≤ 2 * ((K * D : ℕ) : ℝ) := hzR
    have hη_sq : η ^ 2 = ρ_surf ^ 2 / (B_c * (D : ℝ) * ((Fintype.card S : ℝ) + 1)) := by
      dsimp only [η]
      rw [div_pow, Real.sq_sqrt (by positivity)]
    have hL_sum_le : (∑ m : Fin (rW * D), (T z (Sum.inl m)) ^ 2) ≤ 1 := by
      have h1 : (∑ m : Fin (rW * D), (T z (Sum.inl m)) ^ 2) ≤ ((rW * D : ℕ) : ℝ) * η ^ 2 := by
        calc
          (∑ m : Fin (rW * D), (T z (Sum.inl m)) ^ 2)
              ≤ ∑ _m : Fin (rW * D), η ^ 2 := by
                refine Finset.sum_le_sum fun m _ => ?_
                rw [← sq_abs (T z (Sum.inl m))]
                exact pow_le_pow_left₀ (abs_nonneg _) (hzL' m) 2
          _ = ((rW * D : ℕ) : ℝ) * η ^ 2 := by simp [nsmul_eq_mul]
      have hrWD_le : ((rW * D : ℕ) : ℝ) ≤ (Fintype.card S : ℝ) * (D : ℝ) := by
        push_cast
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hrW_le) (le_of_lt hDr_pos)
      have hprod_le : ((rW * D : ℕ) : ℝ) * η ^ 2 ≤ 1 := by
        rw [hη_sq, mul_div_assoc', div_le_one (by positivity)]
        have hρ2 : ρ_surf ^ 2 ≤ 1 := by nlinarith
        have h1' : ((rW * D : ℕ) : ℝ) * ρ_surf ^ 2 ≤ ((rW * D : ℕ) : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hρ2 (Nat.cast_nonneg _)
        have h3' : (Fintype.card S : ℝ) * (D : ℝ) ≤
            B_c * (D : ℝ) * ((Fintype.card S : ℝ) + 1) := by
          have ha : (Fintype.card S : ℝ) * (D : ℝ) ≤
              1 * (D : ℝ) * ((Fintype.card S : ℝ) + 1) := by nlinarith
          have hb : 1 * (D : ℝ) * ((Fintype.card S : ℝ) + 1) ≤
              B_c * (D : ℝ) * ((Fintype.card S : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hBc (le_of_lt hDr_pos)) (by positivity)
          linarith
        linarith
      exact le_trans h1 hprod_le
    refine ⟨?_, ?_⟩
    · rw [← hT_parseval z]
      linarith
    · intro s
      have h_each_a : ∀ a : Fin D,
          (∑ k : Fin K, c s k * z (k, a)) ^ 2 ≤ B_c * ((rW : ℝ) * η ^ 2) := by
        intro a
        rw [hc_repr s (fun k => z (k, a))]
        simp_rw [← hT_idx z _ a]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin rW))
          (coeff s) (fun i => T z (idxEquiv (Sum.inl i, a)))
        have hT_sq : (∑ i : Fin rW, (T z (idxEquiv (Sum.inl i, a))) ^ 2) ≤
            (rW : ℝ) * η ^ 2 := by
          calc
            (∑ i : Fin rW, (T z (idxEquiv (Sum.inl i, a))) ^ 2)
                ≤ ∑ _i : Fin rW, η ^ 2 := by
                  refine Finset.sum_le_sum fun i _ => ?_
                  have hp : |T z (Sum.inl (eqL (i, a)))| ≤ η := hzL' (eqL (i, a))
                  rw [← sq_abs]
                  exact pow_le_pow_left₀ (abs_nonneg _) hp 2
            _ = (rW : ℝ) * η ^ 2 := by simp [nsmul_eq_mul]
        calc
          (∑ i : Fin rW, coeff s i * T z (idxEquiv (Sum.inl i, a))) ^ 2
              ≤ (∑ i : Fin rW, (coeff s i) ^ 2) *
                  (∑ i : Fin rW, (T z (idxEquiv (Sum.inl i, a))) ^ 2) := hcs
          _ ≤ B_c * ((rW : ℝ) * η ^ 2) :=
                mul_le_mul (le_trans (hc_coeff s) (hc_norm s)) hT_sq
                  (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      calc
        (∑ a : Fin D, (∑ k : Fin K, c s k * z (k, a)) ^ 2)
            ≤ ∑ _a : Fin D, B_c * ((rW : ℝ) * η ^ 2) :=
              Finset.sum_le_sum fun a _ => h_each_a a
        _ = (D : ℝ) * (B_c * ((rW : ℝ) * η ^ 2)) := by simp [nsmul_eq_mul]
        _ ≤ ρ_surf ^ 2 := by
              rw [hη_sq]
              have hrW_r : (rW : ℝ) ≤ (Fintype.card S : ℝ) + 1 := by
                have : (rW : ℝ) ≤ (Fintype.card S : ℝ) := by exact_mod_cast hrW_le
                linarith
              calc
                (D : ℝ) * (B_c * ((rW : ℝ) *
                    (ρ_surf ^ 2 / (B_c * (D : ℝ) * ((Fintype.card S : ℝ) + 1)))))
                    = ρ_surf ^ 2 * ((B_c * (D : ℝ) * (rW : ℝ)) /
                        (B_c * (D : ℝ) * ((Fintype.card S : ℝ) + 1))) := by ring
                _ ≤ ρ_surf ^ 2 * 1 := by
                      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
                      rw [div_le_one (by positivity)]
                      exact mul_le_mul_of_nonneg_left hrW_r (by positivity)
                _ = ρ_surf ^ 2 := mul_one _
  have hmp_comp : MeasurePreserving (e_sum ∘ T) (stdNormalPi (Fin K × Fin D))
      ((stdNormalPi (Fin (rW * D))).prod (stdNormalPi (Fin (rWp * D)))) :=
    hmp_sum.comp hT_mp
  refine le_trans ?_ (measure_mono hsub)
  rw [hmp_comp.measure_preimage (hEL_meas.prod hER_meas).nullMeasurableSet, Measure.prod_prod]
  have hL_ge : ENNReal.ofReal ((η / 5) ^ (Fintype.card S * D)) ≤
      (stdNormalPi (Fin (rW * D))) E_left := by
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (stdNormalPi_box_ge (rW * D) hη_pos hη_le1)
    exact pow_le_pow_of_le_one (by positivity) (by linarith) (Nat.mul_le_mul_right D hrW_le)
  have hR_ge : ENNReal.ofReal (1 / 2 : ℝ) ≤ (stdNormalPi (Fin (rWp * D))) E_right := by
    have hrWp_le : ((rWp * D : ℕ) : ℝ) ≤ ((K * D : ℕ) : ℝ) := by
      have : rWp * D ≤ K * D := by
        have : rW * D + rWp * D = K * D := by rw [← Nat.add_mul, hsum_rk]
        omega
      exact_mod_cast this
    exact stdNormalPi_fin_normSq_markov (rWp * D) hrWp_le
  calc
    ENNReal.ofReal ((1 / 2 : ℝ) * (η / 5) ^ (Fintype.card S * D))
        = ENNReal.ofReal ((η / 5) ^ (Fintype.card S * D)) * ENNReal.ofReal (1 / 2 : ℝ) := by
            rw [mul_comm (1 / 2 : ℝ), ENNReal.ofReal_mul (by positivity)]
    _ ≤ (stdNormalPi (Fin (rW * D))) E_left * (stdNormalPi (Fin (rWp * D))) E_right :=
          mul_le_mul' hL_ge hR_ge


/-! ## Section 2: Single-Tile Linearization, Surface Partition Ratio, and Bad-Tail Control -/

/-- For every unitary matrix `W ∈ U(N)`, `hsNormSq (W - 1) = 2 * ((N : ℝ) - W.trace.re)`. -/
theorem unitary_hsNormSq_sub_one_eq_two_mul_defect {N : ℕ}
    {W : Matrix (Fin N) (Fin N) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    TruthMines.Core.hsNormSq (W - (1 : Matrix (Fin N) (Fin N) ℂ)) =
      2 * ((N : ℝ) - W.trace.re) := by
  have hWW : Wᴴ * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hW
  have hre : TruthMines.Core.hsNormSq (W - 1) = (TruthMines.Core.hsInner (W - 1) (W - 1)).re :=
    (congrArg Complex.re (TruthMines.Core.hsInner_self_eq_hsNormSq (W - 1))).symm
  rw [hre]; unfold TruthMines.Core.hsInner
  have hexp : (W - (1 : Matrix (Fin N) (Fin N) ℂ))ᴴ * (W - 1) =
      (1 : Matrix (Fin N) (Fin N) ℂ) - W - Wᴴ + 1 := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hWW]
    abel
  rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_one, Fintype.card_fin, Matrix.trace_conjTranspose]
  simp [Complex.add_re, Complex.sub_re, Complex.conj_re]
  ring

/-- Unitary list-product defect Cauchy–Schwarz bound:
`hsNormSq (1 - W.prod) ≤ W.length * (W.map fun M => hsNormSq (1 - M)).sum`. -/
theorem unitary_hsNormSq_one_sub_listProd_le {N : ℕ} :
    ∀ (W : List (Matrix (Fin N) (Fin N) ℂ)),
      (∀ M ∈ W, M ∈ Matrix.unitaryGroup (Fin N) ℂ) →
      TruthMines.Core.hsNormSq ((1 : Matrix (Fin N) (Fin N) ℂ) - W.prod) ≤
        (W.length : ℝ) * (W.map fun M =>
          TruthMines.Core.hsNormSq ((1 : Matrix (Fin N) (Fin N) ℂ) - M)).sum
  | [], _ => by simp [TruthMines.Core.hsNormSq]
  | M :: rest, hU => by
      have hrest : ∀ K ∈ rest, K ∈ Matrix.unitaryGroup (Fin N) ℂ :=
        fun K hK => hU K (List.mem_cons_of_mem M hK)
      have hrest_prod : rest.prod ∈ Matrix.unitaryGroup (Fin N) ℂ := by
        clear hU
        induction rest with
        | nil => simp
        | cons K tl ih =>
            rw [List.prod_cons]
            exact Submonoid.mul_mem _ (hrest K List.mem_cons_self)
              (ih fun J hJ => hrest J (List.mem_cons_of_mem K hJ))
      by_cases hlen0 : rest.length = 0
      · have hnil : rest = [] := List.eq_nil_of_length_eq_zero hlen0
        subst hnil; simp
      · have hlen_pos : (0 : ℝ) < (rest.length : ℝ) :=
          Nat.cast_pos.mpr (Nat.pos_of_ne_zero hlen0)
        have ih := unitary_hsNormSq_one_sub_listProd_le rest hrest
        rw [List.prod_cons, List.length_cons, List.map_cons, List.sum_cons]
        let A : Matrix (Fin N) (Fin N) ℂ := (1 - M) * rest.prod
        let B : Matrix (Fin N) (Fin N) ℂ := 1 - rest.prod
        have hsplit : (1 : Matrix (Fin N) (Fin N) ℂ) - M * rest.prod = A + B := by
          dsimp only [A, B]; rw [Matrix.sub_mul, Matrix.one_mul]; abel
        have hA_norm : TruthMines.Core.hsNormSq A = TruthMines.Core.hsNormSq (1 - M) :=
          hsNormSq_mul_right_unitary (1 - M) hrest_prod
        have hw : TruthMines.Core.hsNormSq (A + B) ≤
            (1 + (rest.length : ℝ)) * TruthMines.Core.hsNormSq A +
              (1 + ((rest.length : ℝ))⁻¹) * TruthMines.Core.hsNormSq B := by
          let c : ℝ := (rest.length : ℝ)
          have hc_pos : 0 < c := hlen_pos
          have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc_pos
          have hsc_ne : Real.sqrt c ≠ 0 := ne_of_gt hsc
          have hsc_sq : (Real.sqrt c) ^ 2 = c := Real.sq_sqrt (le_of_lt hc_pos)
          have hdiff_nn : 0 ≤ TruthMines.Core.hsNormSq
              (((Real.sqrt c : ℝ) : ℂ) • A - (((Real.sqrt c)⁻¹ : ℝ) : ℂ) • B) :=
            TruthMines.Core.hsNormSq_nonneg _
          have hre : ∀ X : Matrix (Fin N) (Fin N) ℂ,
              TruthMines.Core.hsNormSq X = (TruthMines.Core.hsInner X X).re := fun X =>
            (congrArg Complex.re (TruthMines.Core.hsInner_self_eq_hsNormSq X)).symm
          rw [hre] at hdiff_nn
          rw [hre (A + B), hre A, hre B]
          unfold TruthMines.Core.hsInner at hdiff_nn ⊢
          rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
            Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]
          rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
            Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
            Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
            Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
            smul_smul, smul_smul, smul_smul, smul_smul,
            Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
            Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul] at hdiff_nn
          simp only [← Complex.ofReal_mul, Complex.add_re, Complex.sub_re, smul_eq_mul,
            Complex.re_ofReal_mul] at hdiff_nn ⊢
          have hp1 : Real.sqrt c * Real.sqrt c = c := by nlinarith
          have hp2 : Real.sqrt c * (Real.sqrt c)⁻¹ = 1 := mul_inv_cancel₀ hsc_ne
          have hp3 : (Real.sqrt c)⁻¹ * Real.sqrt c = 1 := inv_mul_cancel₀ hsc_ne
          have hp4 : (Real.sqrt c)⁻¹ * (Real.sqrt c)⁻¹ = c⁻¹ := by
            rw [← mul_inv, hp1]
          rw [hp1, hp2, hp3, hp4] at hdiff_nn
          dsimp only [c] at hdiff_nn
          linarith
        rw [← hsplit, hA_norm] at hw
        have hcoeff : (1 + ((rest.length : ℝ))⁻¹) * (rest.length : ℝ) =
            (rest.length : ℝ) + 1 := by
          field_simp [ne_of_gt hlen_pos]
        have h1 : (1 + ((rest.length : ℝ))⁻¹) * TruthMines.Core.hsNormSq B ≤
            ((rest.length : ℝ) + 1) *
              (rest.map fun K => TruthMines.Core.hsNormSq (1 - K)).sum := by
          calc
            (1 + ((rest.length : ℝ))⁻¹) * TruthMines.Core.hsNormSq B
                ≤ (1 + ((rest.length : ℝ))⁻¹) *
                    ((rest.length : ℝ) *
                      (rest.map fun K => TruthMines.Core.hsNormSq (1 - K)).sum) :=
                  mul_le_mul_of_nonneg_left ih (by positivity)
            _ = ((1 + ((rest.length : ℝ))⁻¹) * (rest.length : ℝ)) *
                  (rest.map fun K => TruthMines.Core.hsNormSq (1 - K)).sum := by ring
            _ = ((rest.length : ℝ) + 1) *
                  (rest.map fun K => TruthMines.Core.hsNormSq (1 - K)).sum := by rw [hcoeff]
        dsimp only [B] at h1 hw
        have hcast : (((rest.length + 1 : ℕ) : ℝ)) = (rest.length : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        linarith

/-- Inverse local exponential coordinate norm bound: for every `x : Fin (N² - 1) → ℝ` in the unit
Euclidean ball `∑ a, (x a)² ≤ 1`, `∑ a, (x a)² ≤ 12 * hsNormSq (sunExpCoord hN1 x - 1)`. -/
theorem normSq_le_twelve_mul_hsNormSq_sunExpCoord_sub_one {N : ℕ} (hN1 : 1 ≤ N)
    {x : Fin (N ^ 2 - 1) → ℝ} (hx : (∑ a : Fin (N ^ 2 - 1), (x a) ^ 2) ≤ 1) :
    (∑ a : Fin (N ^ 2 - 1), (x a) ^ 2) ≤
      12 * TruthMines.Core.hsNormSq
        (((sunExpCoord hN1 x : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1) := by
  let F : Matrix (Fin N) (Fin N) ℂ := suAlgOfCoord N x
  have hFH : F.IsHermitian := suAlgOfCoord_isHermitian N x
  have hF_norm : TruthMines.Core.hsNormSq F = ∑ a : Fin (N ^ 2 - 1), (x a) ^ 2 :=
    hsNormSq_suAlgOfCoord hN1 x
  have hlin := hsNormSq_unitaryExp_sub_one_sub_linear_le hFH 1
  have hexp_val : TruthMines.Core.unitaryExp F 1 =
      ((sunExpCoord hN1 x : SUN N) : Matrix (Fin N) (Fin N) ℂ) := rfl
  have h1c : ((1 : ℝ) : ℂ) • (Complex.I • F) = Complex.I • F := by simp
  rw [hexp_val, one_pow, mul_one, h1c] at hlin
  -- Split Complex.I • F = (U - 1) + (-((U - 1) - Complex.I • F))
  let U1 : Matrix (Fin N) (Fin N) ℂ :=
    ((sunExpCoord hN1 x : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1
  let R : Matrix (Fin N) (Fin N) ℂ := U1 - Complex.I • F
  have hsplit : Complex.I • F = U1 + (-R) := by dsimp only [R]; abel
  have h2 := hsNormSq_add_le_two_mul U1 (-R)
  rw [← hsplit, hsNormSq_neg, TruthMines.Core.hsNormSq_smul, Complex.norm_I, one_pow, one_mul,
    hF_norm] at h2
  have hF_sq_le : (TruthMines.Core.hsNormSq F) ^ 2 ≤ ∑ a : Fin (N ^ 2 - 1), (x a) ^ 2 := by
    rw [hF_norm]
    have hnn : 0 ≤ ∑ a : Fin (N ^ 2 - 1), (x a) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  have hR_le : TruthMines.Core.hsNormSq R ≤ (5 / 12 : ℝ) * ∑ a : Fin (N ^ 2 - 1), (x a) ^ 2 :=
    le_trans hlin (mul_le_mul_of_nonneg_left hF_sq_le (by norm_num))
  linarith

/-- Extending a non-tree gauge configuration `V : BoxNonTreeLink m → SU(N)` by `1` on tree links. -/
def extendTreeOne {N : ℕ} (m : Fin 4 → ℕ) (V : BoxNonTreeLink m → SUN N) (e : BoxLink m) :
    SUN N :=
  if h : isBoxTreeLink e then 1 else V ⟨e, h⟩

theorem extendTreeOne_tree {N : ℕ} (m : Fin 4 → ℕ) (V : BoxNonTreeLink m → SUN N)
    {e : BoxLink m} (he : isBoxTreeLink e) :
    extendTreeOne m V e = 1 := by
  unfold extendTreeOne; simp [he]

theorem extendTreeOne_nonTree {N : ℕ} (m : Fin 4 → ℕ) (V : BoxNonTreeLink m → SUN N)
    (e : BoxNonTreeLink m) :
    extendTreeOne m V e.1 = V e := by
  unfold extendTreeOne; simp [e.2]

theorem continuous_extendTreeOne {N : ℕ} (m : Fin 4 → ℕ) :
    Continuous (extendTreeOne (N := N) m) := by
  refine continuous_pi fun e => ?_
  by_cases h : isBoxTreeLink e
  · have hfn : (fun V : BoxNonTreeLink m → SUN N => extendTreeOne m V e) = fun _ => 1 := by
      funext V; exact extendTreeOne_tree m V h
    rw [hfn]; exact continuous_const
  · let e_nt : BoxNonTreeLink m := ⟨e, h⟩
    have hfn : (fun V : BoxNonTreeLink m → SUN N => extendTreeOne m V e) =
        fun V => V e_nt := by
      funext V; exact extendTreeOne_nonTree m V e_nt
    rw [hfn]; exact continuous_apply e_nt

/-- Single-plaquette Wilson defect `β * (1 - Re Tr W / N)`. -/
noncomputable def boxPlaqDefect {N : ℕ} (β : ℝ) (W : SUN N) : ℝ :=
  β * (1 - ((W : Matrix (Fin N) (Fin N) ℂ).trace.re) / (N : ℝ))

/-- Rescaled matrix deviation `√β (U_p - 1)` of an internal box plaquette `p` in tree gauge. -/
noncomputable def boxPlaqScaledMat {N : ℕ} (β : ℝ) (m : Fin 4 → ℕ)
    (V : BoxNonTreeLink m → SUN N) (p : BoxPlaquette m) : Matrix (Fin N) (Fin N) ℂ :=
  ((Real.sqrt β : ℝ) : ℂ) •
    (((boxPlaquetteHolonomy m (extendTreeOne m V) p : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1)

theorem boxPlaqDefect_eq_hsNormSq {N : ℕ} (hN1 : 1 ≤ N) {β : ℝ} (hβ : 0 ≤ β)
    (m : Fin 4 → ℕ) (V : BoxNonTreeLink m → SUN N) (p : BoxPlaquette m) :
    boxPlaqDefect β (boxPlaquetteHolonomy m (extendTreeOne m V) p) =
      (1 / (2 * (N : ℝ))) * TruthMines.Core.hsNormSq (boxPlaqScaledMat β m V p) := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let W := boxPlaquetteHolonomy m (extendTreeOne m V) p
  unfold boxPlaqScaledMat boxPlaqDefect
  rw [TruthMines.Core.hsNormSq_smul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg β), Real.sq_sqrt hβ,
    unitary_hsNormSq_sub_one_eq_two_mul_defect W.2.1]
  dsimp only [W]
  field_simp [hNr]

/-- Internal Wilson action of a single tree-gauged box `m`. -/
noncomputable def boxTileAction {N : ℕ} (β : ℝ) (m : Fin 4 → ℕ)
    (V : BoxNonTreeLink m → SUN N) : ℝ :=
  ∑ p : BoxPlaquette m, boxPlaqDefect β (boxPlaquetteHolonomy m (extendTreeOne m V) p)

theorem boxTileAction_nonneg {N : ℕ} (hN1 : 1 ≤ N) {β : ℝ} (hβ : 0 ≤ β)
    (m : Fin 4 → ℕ) (V : BoxNonTreeLink m → SUN N) :
    0 ≤ boxTileAction β m V := by
  unfold boxTileAction
  refine Finset.sum_nonneg fun p _ => ?_
  rw [boxPlaqDefect_eq_hsNormSq hN1 hβ]
  exact mul_nonneg (by positivity) (TruthMines.Core.hsNormSq_nonneg _)

theorem continuous_boxPlaquetteHolonomy {N : ℕ} (m : Fin 4 → ℕ) (p : BoxPlaquette m) :
    Continuous (fun U : BoxLink m → SUN N => boxPlaquetteHolonomy m U p) := by
  unfold boxPlaquetteHolonomy
  exact (((continuous_apply (boxPlaquetteLink1 p)).mul
    (continuous_apply (boxPlaquetteLink2 p))).mul
    (continuous_apply (boxPlaquetteLink3 p)).inv).mul
    (continuous_apply (boxPlaquetteLink4 p)).inv

theorem continuous_boxTileAction {N : ℕ} (β : ℝ) (m : Fin 4 → ℕ) :
    Continuous (boxTileAction (N := N) β m) := by
  unfold boxTileAction boxPlaqDefect
  refine continuous_finsetSum Finset.univ fun p _ => ?_
  have hhol : Continuous (fun V : BoxNonTreeLink m → SUN N =>
      ((boxPlaquetteHolonomy m (extendTreeOne m V) p : SUN N) : Matrix (Fin N) (Fin N) ℂ)) :=
    continuous_subtype_val.comp ((continuous_boxPlaquetteHolonomy m p).comp
      (continuous_extendTreeOne m))
  have htr : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M.trace.re) := by
    unfold Matrix.trace Matrix.diag
    exact Complex.continuous_re.comp
      (continuous_finsetSum Finset.univ fun i _ =>
        (continuous_apply i).comp (continuous_apply i))
  exact continuous_const.mul (continuous_const.sub ((htr.comp hhol).div_const _))

/-- Product Haar reference probability measure on `BoxNonTreeLink m → SU(N)`. -/
noncomputable def boxTileHaar (N : ℕ) (m : Fin 4 → ℕ) :
    Measure (BoxNonTreeLink m → SUN N) :=
  Measure.pi fun _ : BoxNonTreeLink m => sunHaar N

instance instIsProbabilityMeasureBoxTileHaar (N : ℕ) (m : Fin 4 → ℕ) :
    IsProbabilityMeasure (boxTileHaar N m) := by
  unfold boxTileHaar; infer_instance

/-- Single-tile partition function `Z_m(β) = ∫ exp(-S_m(V)) dλ_m(V) > 0`. -/
noncomputable def boxTilePartFn (N : ℕ) (m : Fin 4 → ℕ) (β : ℝ) : ℝ :=
  ∫ V, Real.exp (-boxTileAction β m V) ∂(boxTileHaar N m)

/-- Boundary links of `BoxLink m`: links whose base vertex lies on at least one of the 8 faces
`(y σ = 0)` or `(y σ + 1 = m σ)` of the box `m`. -/
def isBoxSurfaceLink {m : Fin 4 → ℕ} (e : BoxLink m) : Prop :=
  (e.1.1 0 : ℕ) = 0 ∨ (e.1.1 0 : ℕ) + 1 = m 0 ∨
  (e.1.1 1 : ℕ) = 0 ∨ (e.1.1 1 : ℕ) + 1 = m 1 ∨
  (e.1.1 2 : ℕ) = 0 ∨ (e.1.1 2 : ℕ) + 1 = m 2 ∨
  (e.1.1 3 : ℕ) = 0 ∨ (e.1.1 3 : ℕ) + 1 = m 3

instance instDecidableIsBoxSurfaceLink {m : Fin 4 → ℕ} (e : BoxLink m) :
    Decidable (isBoxSurfaceLink e) := by
  unfold isBoxSurfaceLink; infer_instance

abbrev BoxSurfaceNonTreeLink (m : Fin 4 → ℕ) :=
  { e : BoxNonTreeLink m // isBoxSurfaceLink e.1 }

private theorem card_boxFaceLinks_le {m : Fin 4 → ℕ} {n : ℕ} (hm_le : ∀ ν, m ν ≤ 2 * n)
    (σ : Fin 4) (target : ℕ) :
    (Finset.univ.filter fun e : BoxLink m => (e.1.1 σ : ℕ) = target).card ≤ 32 * n ^ 3 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · have hm0 : m 0 = 0 := Nat.eq_zero_of_le_zero (by simpa using hm_le 0)
    have hempty : IsEmpty (BoxLink m) := ⟨fun e => by have := (e.1.1 0).2; omega⟩
    rw [Finset.eq_empty_of_isEmpty
      (Finset.univ.filter fun e : BoxLink m => (e.1.1 σ : ℕ) = target)]
    simp
  · have h2n_pos : 0 < 2 * n := by omega
    -- Inject face links into `Fin 4 × (Fin 3 → Fin (2 * n))` via `σ.succAbove`!
    let f : BoxLink m → Fin 4 × (Fin 3 → Fin (2 * n)) :=
      fun e => (e.1.2, fun j : Fin 3 =>
        ⟨(e.1.1 (σ.succAbove j) : ℕ), lt_of_lt_of_le (e.1.1 (σ.succAbove j)).2 (hm_le _)⟩)
    have hf_inj : Set.InjOn f
        (Finset.univ.filter fun e : BoxLink m => (e.1.1 σ : ℕ) = target) := by
      intro e₁ he₁ e₂ he₂ hfe
      have h1 : (e₁.1.1 σ : ℕ) = target := (Finset.mem_filter.mp he₁).2
      have h2 : (e₂.1.1 σ : ℕ) = target := (Finset.mem_filter.mp he₂).2
      have hdir : e₁.1.2 = e₂.1.2 := congrArg Prod.fst hfe
      have hcoords := congrArg Prod.snd hfe
      apply Subtype.ext
      apply Prod.ext _ hdir
      ext ν
      by_cases hν : ν = σ
      · subst hν; exact h1.trans h2.symm
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hν
        have hj : ((f e₁).2 j : ℕ) = ((f e₂).2 j : ℕ) := congrArg Fin.val (congrFun hcoords j)
        exact hj
    have hcard_le := Finset.card_le_card_of_injOn f
      (fun _ _ => Finset.mem_univ _) hf_inj
    have hcod : (Finset.univ : Finset (Fin 4 × (Fin 3 → Fin (2 * n)))).card = 32 * n ^ 3 := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring
    rwa [hcod] at hcard_le

/-- Every box `m` with sides `≤ 2 n` has at most `256 * n ^ 3` surface non-tree links. -/
theorem card_boxSurfaceNonTreeLink_le {m : Fin 4 → ℕ} {n : ℕ} (hm_le : ∀ ν, m ν ≤ 2 * n) :
    Fintype.card (BoxSurfaceNonTreeLink m) ≤ 256 * n ^ 3 := by
  let S_surf : Finset (BoxLink m) := Finset.univ.filter isBoxSurfaceLink
  have hinj : Fintype.card (BoxSurfaceNonTreeLink m) ≤ S_surf.card := by
    rw [← Finset.card_univ]
    refine Finset.card_le_card_of_injOn (fun e : BoxSurfaceNonTreeLink m => e.1.1)
      (fun e _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩)
      (fun e₁ _ e₂ _ h => Subtype.ext (Subtype.ext h))
  let Ff (σ : Fin 4) (t : ℕ) : Finset (BoxLink m) :=
    Finset.univ.filter fun e : BoxLink m => (e.1.1 σ : ℕ) = t
  have hsub : S_surf ⊆
      ((((((Ff 0 0 ∪ Ff 0 (m 0 - 1)) ∪ Ff 1 0) ∪ Ff 1 (m 1 - 1)) ∪
        Ff 2 0) ∪ Ff 2 (m 2 - 1)) ∪ Ff 3 0) ∪ Ff 3 (m 3 - 1) := by
    intro e he
    have hs : isBoxSurfaceLink e := (Finset.mem_filter.mp he).2
    unfold isBoxSurfaceLink at hs
    simp only [Finset.mem_union, Ff, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hs with h | h | h | h | h | h | h | h
    · left; left; left; left; left; left; left; exact h
    · left; left; left; left; left; left; right; omega
    · left; left; left; left; left; right; exact h
    · left; left; left; left; right; omega
    · left; left; left; right; exact h
    · left; left; right; omega
    · left; right; exact h
    · right; omega
  have hF : ∀ (σ : Fin 4) (t : ℕ), (Ff σ t).card ≤ 32 * n ^ 3 :=
    fun σ t => card_boxFaceLinks_le hm_le σ t
  have h_u1 : (Ff 0 0 ∪ Ff 0 (m 0 - 1)).card ≤ 64 * n ^ 3 := by
    have ha := Finset.card_union_le (Ff 0 0) (Ff 0 (m 0 - 1))
    linarith [hF 0 0, hF 0 (m 0 - 1)]
  have h_u2 : (((Ff 0 0 ∪ Ff 0 (m 0 - 1)) ∪ Ff 1 0) ∪ Ff 1 (m 1 - 1)).card ≤ 128 * n ^ 3 := by
    have ha := Finset.card_union_le ((Ff 0 0 ∪ Ff 0 (m 0 - 1)) ∪ Ff 1 0) (Ff 1 (m 1 - 1))
    have hb := Finset.card_union_le (Ff 0 0 ∪ Ff 0 (m 0 - 1)) (Ff 1 0)
    linarith [hF 1 0, hF 1 (m 1 - 1)]
  have h_u3 : ((((((Ff 0 0 ∪ Ff 0 (m 0 - 1)) ∪ Ff 1 0) ∪ Ff 1 (m 1 - 1)) ∪
      Ff 2 0) ∪ Ff 2 (m 2 - 1))).card ≤ 192 * n ^ 3 := by
    have ha := Finset.card_union_le
      (((((Ff 0 0 ∪ Ff 0 (m 0 - 1)) ∪ Ff 1 0) ∪ Ff 1 (m 1 - 1)) ∪ Ff 2 0)) (Ff 2 (m 2 - 1))
    have hb := Finset.card_union_le
      ((((Ff 0 0 ∪ Ff 0 (m 0 - 1)) ∪ Ff 1 0) ∪ Ff 1 (m 1 - 1))) (Ff 2 0)
    linarith [hF 2 0, hF 2 (m 2 - 1)]
  have h_u4 : (((((((Ff 0 0 ∪ Ff 0 (m 0 - 1)) ∪ Ff 1 0) ∪ Ff 1 (m 1 - 1)) ∪
      Ff 2 0) ∪ Ff 2 (m 2 - 1)) ∪ Ff 3 0) ∪ Ff 3 (m 3 - 1)).card ≤ 256 * n ^ 3 := by
    have ha := Finset.card_union_le
      (((((((Ff 0 0 ∪ Ff 0 (m 0 - 1)) ∪ Ff 1 0) ∪ Ff 1 (m 1 - 1)) ∪
        Ff 2 0) ∪ Ff 2 (m 2 - 1)) ∪ Ff 3 0)) (Ff 3 (m 3 - 1))
    have hb := Finset.card_union_le
      ((((((Ff 0 0 ∪ Ff 0 (m 0 - 1)) ∪ Ff 1 0) ∪ Ff 1 (m 1 - 1)) ∪
        Ff 2 0) ∪ Ff 2 (m 2 - 1))) (Ff 3 0)
    linarith [hF 3 0, hF 3 (m 3 - 1)]
  exact le_trans hinj (le_trans (Finset.card_le_card hsub) h_u4)

/-- Dual linear functional coefficients `c_{e, k}` of `boxOrthonormalToNonTreeEquiv hm` and their
`ℓ²`-norm bound `∑ k, (c_{e, k})² ≤ 6 * n`. -/
noncomputable def boxCoordCoeff {m : Fin 4 → ℕ} (hm : ∀ ν, 1 ≤ m ν)
    (e : BoxNonTreeLink m) (k : Fin (Fintype.card (BoxNonTreeLink m))) : ℝ :=
  boxOrthonormalToNonTreeEquiv hm (Pi.single k (1 : ℝ)) e

theorem boxOrthonormalToNonTreeEquiv_eq_sum_coeff {m : Fin 4 → ℕ} (hm : ∀ ν, 1 ≤ m ν)
    (v : Fin (Fintype.card (BoxNonTreeLink m)) → ℝ) (e : BoxNonTreeLink m) :
    boxOrthonormalToNonTreeEquiv hm v e =
      ∑ k : Fin (Fintype.card (BoxNonTreeLink m)), boxCoordCoeff hm e k * v k := by
  have hv : v = ∑ k : Fin (Fintype.card (BoxNonTreeLink m)), v k • Pi.single k (1 : ℝ) := by
    ext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [Pi.single_eq_of_ne (Ne.symm hkj)]
    · intro h; exact (h (Finset.mem_univ j)).elim
  conv_lhs => rw [hv]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  rfl

theorem sum_boxCoordCoeff_sq_le {m : Fin 4 → ℕ} {n : ℕ}
    (hm : ∀ ν, 1 ≤ m ν) (hm_le : ∀ ν, m ν ≤ 2 * n) (e : BoxNonTreeLink m) :
    (∑ k : Fin (Fintype.card (BoxNonTreeLink m)), (boxCoordCoeff hm e k) ^ 2) ≤ 6 * (n : ℝ) := by
  let v : Fin (Fintype.card (BoxNonTreeLink m)) → ℝ := boxCoordCoeff hm e
  let S_sq : ℝ := ∑ k : Fin (Fintype.card (BoxNonTreeLink m)), (v k) ^ 2
  have hS_nn : 0 ≤ S_sq := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases eq_or_lt_of_le hS_nn with h0 | hS_pos
  · change S_sq ≤ 6 * (n : ℝ)
    rw [← h0]; positivity
  · have hval : extendNonTree m (boxOrthonormalToNonTreeEquiv hm v) e.1 = S_sq := by
      rw [extendNonTree_nonTree, boxOrthonormalToNonTreeEquiv_eq_sum_coeff]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [v]; ring
    have htree := boxNonTree_coord_sq_le hm hm_le
      (extendNonTree m (boxOrthonormalToNonTreeEquiv hm v))
      (fun e' he' => extendNonTree_tree _ he') e.1
    rw [hval] at htree
    -- Parseval on boxCoboundary via boxImBasisVec_orthonormal
    have hcob_sq : (∑ p : BoxPlaquette m,
        (boxCoboundary m (extendNonTree m (boxOrthonormalToNonTreeEquiv hm v)) p) ^ 2) = S_sq := by
      simp_rw [boxCoboundary_boxOrthonormalToNonTreeEquiv hm v]
      have hexp : ∀ p : BoxPlaquette m,
          (∑ k, v k * boxImBasisVec hm k p) ^ 2 =
            ∑ j, ∑ k, (v j * v k) * (boxImBasisVec hm j p * boxImBasisVec hm k p) := fun p => by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      simp_rw [hexp]
      rw [Finset.sum_comm]
      have hswap : (∑ j, ∑ p : BoxPlaquette m, ∑ k,
            (v j * v k) * (boxImBasisVec hm j p * boxImBasisVec hm k p)) =
          ∑ j, ∑ k, (v j * v k) * (∑ p : BoxPlaquette m,
            boxImBasisVec hm j p * boxImBasisVec hm k p) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
      rw [hswap]
      simp_rw [boxImBasisVec_orthonormal hm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single j]
      · simp [sq]
      · intro k _ hkj; simp [Ne.symm hkj]
      · intro h; exact (h (Finset.mem_univ j)).elim
    rw [hcob_sq] at htree
    nlinarith



/-- Good-tile action threshold coefficient `A = 300 * (N² - 1) + 300`. -/
def tileGoodCoeff (N : ℕ) : ℝ :=
  300 * ((N ^ 2 - 1 : ℕ) : ℝ) + 300

/-- Product Haar measure of a Cartesian small-ball `∏_{e ∈ E} {U | hsNormSq(U - 1) ≤ ρ²}`. -/
theorem pi_sunHaar_ball_ge {N : ℕ} {E : Type*} [Fintype E]
    {ρ p_one : ℝ} (hp_nn : 0 ≤ p_one)
    (h_one : p_one ≤ (sunHaar N).real
      {U : SUN N | TruthMines.Core.hsNormSq (((U : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ ρ ^ 2}) :
    ENNReal.ofReal (p_one ^ (Fintype.card E)) ≤
      (Measure.pi fun _ : E => sunHaar N)
        {V : E → SUN N | ∀ e : E,
          TruthMines.Core.hsNormSq (((V e : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ ρ ^ 2} := by
  classical
  let B1 : Set (SUN N) :=
    {U : SUN N | TruthMines.Core.hsNormSq (((U : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ ρ ^ 2}
  have hB1_ge : ENNReal.ofReal p_one ≤ sunHaar N B1 := by
    rw [← ENNReal.ofReal_toReal (ne_top_of_lt (measure_lt_top _ _))]
    exact ENNReal.ofReal_le_ofReal (by simpa [Measure.real, B1] using h_one)
  have hset_eq : {V : E → SUN N | ∀ e : E,
      TruthMines.Core.hsNormSq (((V e : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ ρ ^ 2} =
      Set.univ.pi (fun _ : E => B1) := by
    ext V; simp [B1]
  rw [hset_eq, Measure.pi_pi]
  rw [Finset.prod_const, Finset.card_univ, ENNReal.ofReal_pow hp_nn]
  exact pow_le_pow_left' hB1_ge (Fintype.card E)

/-- Elementary product Jacobian bound: if `1 / 2 ≤ f e` and `|f e - 1| ≤ δ e` for every `e ∈ s`,
with `∑ e ∈ s, δ e ≤ 1 / 2`, then `Real.exp (-1) ≤ ∏ e ∈ s, f e ∧ ∏ e ∈ s, f e ≤ Real.exp 1`. -/
private theorem prod_jacobian_exp_bounds {α : Type*} (s : Finset α) (f δ : α → ℝ)
    (hf_low : ∀ e ∈ s, 1 / 2 ≤ f e)
    (hδ_nn : ∀ e ∈ s, 0 ≤ δ e)
    (hdiff : ∀ e ∈ s, |f e - 1| ≤ δ e)
    (hsum : (∑ e ∈ s, δ e) ≤ 1 / 2) :
    Real.exp (-1) ≤ (∏ e ∈ s, f e) ∧ (∏ e ∈ s, f e) ≤ Real.exp 1 := by
  have hf_pos : ∀ e ∈ s, 0 < f e := fun e he => lt_of_lt_of_le (by norm_num) (hf_low e he)
  have hprod_pos : 0 < ∏ e ∈ s, f e := Finset.prod_pos hf_pos
  -- Upper bound: f e ≤ 1 + δ e ≤ exp(δ e)
  have h_hi : (∏ e ∈ s, f e) ≤ Real.exp 1 := by
    calc
      (∏ e ∈ s, f e) ≤ ∏ e ∈ s, Real.exp (δ e) := by
        gcongr with e he
        · intro e he; exact le_of_lt (hf_pos e he)
        · have h1 : f e ≤ 1 + δ e := by linarith [(abs_le.mp (hdiff e he)).2]
          exact le_trans h1 (by simpa [add_comm] using Real.add_one_le_exp (δ e))
      _ = Real.exp (∑ e ∈ s, δ e) := (Real.exp_sum s δ).symm
      _ ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
  -- Lower bound: 1 / f e = 1 + (1 - f e) / f e ≤ 1 + 2 * δ e ≤ exp(2 * δ e)
  have h_inv_hi : (∏ e ∈ s, (f e)⁻¹) ≤ Real.exp 1 := by
    calc
      (∏ e ∈ s, (f e)⁻¹) ≤ ∏ e ∈ s, Real.exp (2 * δ e) := by
        gcongr with e he
        · intro e he; exact inv_nonneg.mpr (le_of_lt (hf_pos e he))
        · have h1 : 1 - δ e ≤ f e := by linarith [(abs_le.mp (hdiff e he)).1]
          have h2 : (f e)⁻¹ ≤ 1 + 2 * δ e := by
            rw [inv_le_iff_one_le_mul₀ (hf_pos e he)]
            have hfe := hf_low e he
            have hδe := hδ_nn e he
            nlinarith
          exact le_trans h2 (by simpa [add_comm] using Real.add_one_le_exp (2 * δ e))
      _ = Real.exp (∑ e ∈ s, 2 * δ e) := (Real.exp_sum s (fun e => 2 * δ e)).symm
      _ ≤ Real.exp 1 := by
            refine Real.exp_le_exp.mpr ?_
            rw [← Finset.mul_sum]
            linarith
  refine ⟨?_, h_hi⟩
  rw [Finset.prod_inv_distrib] at h_inv_hi
  rw [Real.exp_neg]
  exact (inv_le_comm₀ hprod_pos (Real.exp_pos 1)).mp h_inv_hi

/-- Rescaled chart map `L_box` and `SU(N)` exponential map `exp_box` on a single tile `m`, together
with its linearized plaquette matrix `boxLinearPlaqMat`. -/
noncomputable def boxChartLinear {m : Fin 4 → ℕ} (hm : ∀ ν, 1 ≤ m ν) (N : ℕ) (β : ℝ)
    (z : Fin (Fintype.card (BoxNonTreeLink m)) × Fin (N ^ 2 - 1) → ℝ)
    (e : BoxNonTreeLink m) (a : Fin (N ^ 2 - 1)) : ℝ :=
  Real.sqrt ((N : ℝ) / β) * boxOrthonormalToNonTreeEquiv hm (fun k => z (k, a)) e

noncomputable def boxExpMap {N : ℕ} (hN1 : 1 ≤ N) {m : Fin 4 → ℕ} (hm : ∀ ν, 1 ≤ m ν) (β : ℝ)
    (z : Fin (Fintype.card (BoxNonTreeLink m)) × Fin (N ^ 2 - 1) → ℝ)
    (e : BoxNonTreeLink m) : SUN N :=
  sunExpCoord hN1 (boxChartLinear hm N β z e)

noncomputable def boxLinearPlaqMat {N : ℕ} {m : Fin 4 → ℕ} (hm : ∀ ν, 1 ≤ m ν)
    (p : BoxPlaquette m)
    (z : Fin (Fintype.card (BoxNonTreeLink m)) × Fin (N ^ 2 - 1) → ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  suLinearPlaquetteMap N
    (colorGaussianVec (N ^ 2 - 1) (fun k => boxImBasisVec hm k p) z)

/-- Parseval identity for the linearized tile plaquette norm sum (`1 ≤ N`, `∀ ν, 1 ≤ m ν`):
`∑_{p ∈ BoxPlaquette m} (1 / N) * hsNormSq (boxLinearPlaqMat hm p z) = ∑ i, (z i)²`. -/
theorem sum_hsNormSq_boxLinearPlaqMat {N : ℕ} (hN1 : 1 ≤ N) {m : Fin 4 → ℕ} (hm : ∀ ν, 1 ≤ m ν)
    (z : Fin (Fintype.card (BoxNonTreeLink m)) × Fin (N ^ 2 - 1) → ℝ) :
    (∑ p : BoxPlaquette m,
      (1 / (N : ℝ)) * TruthMines.Core.hsNormSq (boxLinearPlaqMat (N := N) hm p z)) =
      ∑ i : Fin (Fintype.card (BoxNonTreeLink m)) × Fin (N ^ 2 - 1), (z i) ^ 2 := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let K := Fintype.card (BoxNonTreeLink m)
  let D := N ^ 2 - 1
  have hpt : ∀ p : BoxPlaquette m,
      (1 / (N : ℝ)) * TruthMines.Core.hsNormSq (boxLinearPlaqMat (N := N) hm p z) =
        ∑ a : Fin D, (∑ k : Fin K, boxImBasisVec hm k p * z (k, a)) ^ 2 := by
    intro p
    unfold boxLinearPlaqMat
    rw [hsNormSq_suLinearPlaquetteMap hN1]
    have hmul : (1 / (N : ℝ)) * ((N : ℝ) *
        ∑ a : Fin D, (colorGaussianVec D (fun k => boxImBasisVec hm k p) z a) ^ 2) =
        ∑ a : Fin D, (colorGaussianVec D (fun k => boxImBasisVec hm k p) z a) ^ 2 := by
      field_simp [hNr]
    rw [hmul]
    rfl
  simp_rw [hpt]
  rw [Finset.sum_comm, Fintype.sum_prod_type, Finset.sum_comm (s := Finset.univ (α := Fin K))]
  refine Finset.sum_congr rfl fun a _ => ?_
  -- Orthonormality of boxImBasisVec hm
  have hexp : ∀ p : BoxPlaquette m,
      (∑ k : Fin K, boxImBasisVec hm k p * z (k, a)) ^ 2 =
        ∑ j : Fin K, ∑ k : Fin K,
          (z (j, a) * z (k, a)) * (boxImBasisVec hm j p * boxImBasisVec hm k p) := fun p => by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  have hrow : (∑ k : Fin K, ∑ p : BoxPlaquette m,
        (z (j, a) * z (k, a)) * (boxImBasisVec hm j p * boxImBasisVec hm k p)) =
      ∑ k : Fin K, (z (j, a) * z (k, a)) *
        (∑ p : BoxPlaquette m, boxImBasisVec hm j p * boxImBasisVec hm k p) :=
    Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
  rw [hrow]
  simp_rw [boxImBasisVec_orthonormal hm]
  rw [Finset.sum_eq_single j]
  · simp [sq]
  · intro k _ hkj; simp [Ne.symm hkj]
  · intro h; exact (h (Finset.mem_univ j)).elim

/-- Pointwise single-plaquette nonlinear-vs-linear discrepancy bound on `boxExpMap`
(`1 ≤ N`, `1 ≤ m ν ≤ 2 * n`, `0 < β`): for every `z` and every `p : BoxPlaquette m`,
`hsNormSq (boxPlaqScaledMat β m (boxExpMap hN1 hm β z) p - boxLinearPlaqMat hm p z) ≤
  (6 / β) * (24 * N * n * ∑ i, (z i)²) ^ 2`. -/
theorem hsNormSq_boxPlaqScaledMat_sub_linear_le {N : ℕ} (hN1 : 1 ≤ N)
    {m : Fin 4 → ℕ} {n : ℕ} (hm : ∀ ν, 1 ≤ m ν) (hm_le : ∀ ν, m ν ≤ 2 * n)
    {β : ℝ} (hβ : 0 < β)
    (z : Fin (Fintype.card (BoxNonTreeLink m)) × Fin (N ^ 2 - 1) → ℝ)
    (p : BoxPlaquette m) :
    let z_sq := ∑ i : Fin (Fintype.card (BoxNonTreeLink m)) × Fin (N ^ 2 - 1), (z i) ^ 2
    TruthMines.Core.hsNormSq
        (boxPlaqScaledMat β m (boxExpMap hN1 hm β z) p - boxLinearPlaqMat hm p z) ≤
      (6 / β) * (24 * (N : ℝ) * (n : ℝ) * z_sq) ^ 2 := by
  intro z_sq
  let D := N ^ 2 - 1
  let ξ_full : BoxLink m → Fin D → ℝ := fun e a =>
    extendNonTree m (boxOrthonormalToNonTreeEquiv hm (fun k => z (k, a))) e
  have hξ_norm : ∀ e : BoxLink m, (∑ a : Fin D, (ξ_full e a) ^ 2) ≤ 6 * (n : ℝ) * z_sq := by
    intro e
    have h_each : ∀ a : Fin D,
        (ξ_full e a) ^ 2 ≤
          6 * (n : ℝ) * ∑ q : BoxPlaquette m,
            (boxCoboundary m (fun e' => ξ_full e' a) q) ^ 2 := fun a =>
      boxNonTree_coord_sq_le hm hm_le (fun e' => ξ_full e' a)
        (fun e' he' => extendNonTree_tree _ he') e
    calc
      (∑ a : Fin D, (ξ_full e a) ^ 2)
          ≤ ∑ a : Fin D, 6 * (n : ℝ) *
              ∑ q : BoxPlaquette m, (boxCoboundary m (fun e' => ξ_full e' a) q) ^ 2 :=
            Finset.sum_le_sum fun a _ => h_each a
      _ = 6 * (n : ℝ) * ∑ a : Fin D,
            ∑ q : BoxPlaquette m, (boxCoboundary m (fun e' => ξ_full e' a) q) ^ 2 := by
            rw [← Finset.mul_sum]
      _ = 6 * (n : ℝ) * z_sq := by
            congr 1
            dsimp only [z_sq]
            rw [Finset.sum_comm, ← sum_hsNormSq_boxLinearPlaqMat hN1 hm z]
            have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            refine Finset.sum_congr rfl fun q _ => ?_
            unfold boxLinearPlaqMat
            rw [hsNormSq_suLinearPlaquetteMap hN1]
            have hmul : (1 / (N : ℝ)) * ((N : ℝ) *
                ∑ a : Fin D, (colorGaussianVec D (fun k => boxImBasisVec hm k q) z a) ^ 2) =
                ∑ a : Fin D, (colorGaussianVec D (fun k => boxImBasisVec hm k q) z a) ^ 2 := by
              field_simp [hNr]
            rw [hmul]
            refine Finset.sum_congr rfl fun a _ => ?_
            dsimp only [ξ_full, colorGaussianVec]
            rw [boxCoboundary_boxOrthonormalToNonTreeEquiv hm]
            congr 1
            refine Finset.sum_congr rfl fun k _ => by ring
  -- Express all 4 links of p via sunExpScaled = unitaryExp X_j (1 / √β)
  have hU_link : ∀ e : BoxLink m,
      ((extendTreeOne m (boxExpMap hN1 hm β z) e : SUN N) : Matrix (Fin N) (Fin N) ℂ) =
        TruthMines.Core.unitaryExp
          (((Real.sqrt (N : ℝ) : ℝ) : ℂ) • suAlgOfCoord N (ξ_full e)) (1 / Real.sqrt β) := by
    intro e
    by_cases he : isBoxTreeLink e
    · rw [extendTreeOne_tree m _ he]
      have hξ0 : ξ_full e = 0 := by
        ext a; exact extendNonTree_tree _ he
      rw [hξ0, suAlgOfCoord_zero, smul_zero]
      simp [TruthMines.Core.unitaryExp, NormedSpace.exp_zero]
    · have hnt : extendTreeOne m (boxExpMap hN1 hm β z) e =
          boxExpMap hN1 hm β z ⟨e, he⟩ := extendTreeOne_nonTree m _ ⟨e, he⟩
      rw [hnt]
      have hξ_eq : ξ_full e = fun a => boxOrthonormalToNonTreeEquiv hm (fun k => z (k, a)) ⟨e, he⟩ := by
        ext a; exact extendNonTree_nonTree _ ⟨e, he⟩
      rw [hξ_eq]
      exact sunExpScaled_val_eq_unitaryExp hN1 hβ _
  let XMat : BoxLink m → Matrix (Fin N) (Fin N) ℂ :=
    fun e => ((Real.sqrt (N : ℝ) : ℝ) : ℂ) • suAlgOfCoord N (ξ_full e)
  have hXH : ∀ e : BoxLink m, (XMat e).IsHermitian := fun e => by
    dsimp only [XMat]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      (suAlgOfCoord_isHermitian N (ξ_full e)).eq]
  have hX_norm : ∀ e : BoxLink m,
      TruthMines.Core.hsNormSq (XMat e) ≤ 6 * (N : ℝ) * (n : ℝ) * z_sq := by
    intro e
    dsimp only [XMat]
    have hNr_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    rw [TruthMines.Core.hsNormSq_smul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hNr_nn,
      hsNormSq_suAlgOfCoord hN1]
    calc
      (N : ℝ) * (∑ a : Fin D, (ξ_full e a) ^ 2)
          ≤ (N : ℝ) * (6 * (n : ℝ) * z_sq) :=
            mul_le_mul_of_nonneg_left (hξ_norm e) hNr_nn
      _ = 6 * (N : ℝ) * (n : ℝ) * z_sq := by ring
  let e₁ := boxPlaquetteLink1 p
  let e₂ := boxPlaquetteLink2 p
  let e₃ := boxPlaquetteLink3 p
  let e₄ := boxPlaquetteLink4 p
  have hUp_eq : ((boxPlaquetteHolonomy m (extendTreeOne m (boxExpMap hN1 hm β z)) p : SUN N) :
      Matrix (Fin N) (Fin N) ℂ) =
      TruthMines.Core.unitaryExp (XMat e₁) (1 / Real.sqrt β) *
        TruthMines.Core.unitaryExp (XMat e₂) (1 / Real.sqrt β) *
        TruthMines.Core.unitaryExp (-XMat e₃) (1 / Real.sqrt β) *
        TruthMines.Core.unitaryExp (-XMat e₄) (1 / Real.sqrt β) := by
    unfold boxPlaquetteHolonomy
    push_cast
    have hinv : ∀ e : BoxLink m,
        (((extendTreeOne m (boxExpMap hN1 hm β z) e)⁻¹ : SUN N) : Matrix (Fin N) (Fin N) ℂ) =
          TruthMines.Core.unitaryExp (-XMat e) (1 / Real.sqrt β) := fun e => by
      change star (((extendTreeOne m (boxExpMap hN1 hm β z) e : SUN N) :
        Matrix (Fin N) (Fin N) ℂ)) = _
      rw [hU_link e, Matrix.star_eq_conjTranspose,
        TruthMines.Core.unitaryExp_conjTranspose (hXH e)]
      unfold TruthMines.Core.unitaryExp
      congr 1; simp [smul_neg]
    rw [hU_link e₁, hU_link e₂, hinv e₃, hinv e₄]
  have hG_eq : boxLinearPlaqMat hm p z =
      Complex.I • (XMat e₁ + XMat e₂ - XMat e₃ - XMat e₄) := by
    unfold boxLinearPlaqMat suLinearPlaquetteMap
    dsimp only [XMat]
    rw [← smul_add, ← smul_sub, ← smul_sub,
      ← suAlgOfCoord_add, ← suAlgOfCoord_sub, ← suAlgOfCoord_sub]
    refine congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => Complex.I • M)
      (congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => ((Real.sqrt (N : ℝ) : ℝ) : ℂ) • M)
        (congrArg (suAlgOfCoord N) ?_))
    ext a
    dsimp only [colorGaussianVec, ξ_full, Pi.add_apply, Pi.sub_apply]
    have hcob := boxCoboundary_boxOrthonormalToNonTreeEquiv hm (fun k => z (k, a)) p
    unfold boxCoboundary at hcob
    dsimp only [e₁, e₂, e₃, e₄]
    rw [hcob]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hfour := hsNormSq_rescaled_fourExp_plaquette_sub_linear_le
    (hXH e₁) (hXH e₂) (hXH e₃) (hXH e₄) hβ
  unfold boxPlaqScaledMat
  rw [hUp_eq, hG_eq]
  refine le_trans hfour ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsum4 : TruthMines.Core.hsNormSq (XMat e₁) + TruthMines.Core.hsNormSq (XMat e₂) +
      TruthMines.Core.hsNormSq (XMat e₃) + TruthMines.Core.hsNormSq (XMat e₄) ≤
      24 * (N : ℝ) * (n : ℝ) * z_sq := by
    linarith [hX_norm e₁, hX_norm e₂, hX_norm e₃, hX_norm e₄]
  have hsum_nn : 0 ≤ TruthMines.Core.hsNormSq (XMat e₁) + TruthMines.Core.hsNormSq (XMat e₂) +
      TruthMines.Core.hsNormSq (XMat e₃) + TruthMines.Core.hsNormSq (XMat e₄) := by
    positivity [TruthMines.Core.hsNormSq_nonneg (XMat e₁),
      TruthMines.Core.hsNormSq_nonneg (XMat e₂),
      TruthMines.Core.hsNormSq_nonneg (XMat e₃),
      TruthMines.Core.hsNormSq_nonneg (XMat e₄)]
  exact pow_le_pow_left₀ hsum_nn hsum4 2



set_option maxHeartbeats 400000 in
/-- Packaged weak-coupling threshold `β₀ > exp 1` and `SU(N)` local Haar chart parameters at scale
`n(β) = ⌊β ^ (1 / 24)⌋₊`, ensuring all chart-radius, Jacobian, plaquette-linearization, and
small-ball inequalities hold simultaneously for every `β ≥ β₀`. -/
theorem exists_weakCoupling_tile_regime {N : ℕ} (hN : 2 ≤ N) :
    let hN1 : 1 ≤ N := le_trans (by decide) hN
    let D : ℕ := N ^ 2 - 1
    let A : ℝ := tileGoodCoeff N
    ∃ (β₀ r_chart δ_chart c_haar C_jac : ℝ) (V_chart : Set (SUN N))
      (Φ_inv : SUN N → (Fin D → ℝ))
      (j_haar : (Fin D → ℝ) → ℝ),
      Real.exp 1 < β₀ ∧
      0 < r_chart ∧ r_chart ≤ 1 ∧
      0 < δ_chart ∧ 0 < c_haar ∧ 0 < C_jac ∧
      IsOpen V_chart ∧ (1 : SUN N) ∈ V_chart ∧
      Continuous Φ_inv ∧ Continuous j_haar ∧
      (∀ U : SUN N,
        TruthMines.Core.hsNormSq (((U : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1) < δ_chart ^ 2 →
          U ∈ V_chart) ∧
      (∀ x : Fin D → ℝ, (∑ a, (x a) ^ 2) < r_chart ^ 2 →
        sunExpCoord hN1 x ∈ V_chart ∧ Φ_inv (sunExpCoord hN1 x) = x) ∧
      (∀ U ∈ V_chart,
        (∑ a, (Φ_inv U a) ^ 2) < r_chart ^ 2 ∧ sunExpCoord hN1 (Φ_inv U) = U) ∧
      (∀ x : Fin D → ℝ, (∑ a, (x a) ^ 2) < r_chart ^ 2 →
        1 / 2 ≤ j_haar x ∧ j_haar x ≤ 3 / 2 ∧
        |j_haar x - 1| ≤ C_jac * (∑ a, (x a) ^ 2)) ∧
      (∀ {F : SUN N → ℝ≥0∞}, Measurable F →
        (∫⁻ U in V_chart, F U ∂(sunHaar N)) =
          ENNReal.ofReal c_haar *
            ∫⁻ x in {x : Fin D → ℝ | (∑ a, (x a) ^ 2) < r_chart ^ 2},
              ENNReal.ofReal (j_haar x) * F (sunExpCoord hN1 x) ∂volume) ∧
      (∀ {β : ℝ}, β₀ ≤ β →
        let n : ℕ := ⌊β ^ ((1 : ℝ) / 24)⌋₊
        Real.exp 1 < β ∧
        4 ≤ n ∧
        (1 / 2 : ℝ) * β ^ ((1 : ℝ) / 24) ≤ (n : ℝ) ∧
        (n : ℝ) ≤ β ^ ((1 : ℝ) / 24) ∧
        Real.exp (-(D : ℝ) * Real.log β) ≤
          (sunHaar N).real {U : SUN N |
            TruthMines.Core.hsNormSq (((U : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
              1 / (16 * β)} ∧
        Real.exp (-(D : ℝ) * Real.log β) ≤
          (sunHaar N).real {U : SUN N |
            TruthMines.Core.hsNormSq (((U : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
              1 / β} ∧
        72 * A * (N : ℝ) * (n : ℝ) ^ 5 * Real.log β / β < (min r_chart δ_chart) ^ 2 ∧
        64 * (n : ℝ) ^ 4 * C_jac *
          (72 * A * (N : ℝ) * (n : ℝ) ^ 5 * Real.log β / β) ≤ 1 / 2 ∧
        96 * (n : ℝ) ^ 4 *
          ((1 / (N : ℝ)) * ((6 / β) *
            (24 * (N : ℝ) * (n : ℝ) * (6 * A * (n : ℝ) ^ 4 * Real.log β)) ^ 2)) ≤ 1 / 4 ∧
        Real.sqrt (96 * (n : ℝ) ^ 4) * Real.sqrt (6 * A * (n : ℝ) ^ 4 * Real.log β) *
          Real.sqrt ((1 / (N : ℝ)) * ((6 / β) *
            (24 * (N : ℝ) * (n : ℝ) * (6 * A * (n : ℝ) ^ 4 * Real.log β)) ^ 2)) ≤ 1 / 2 ∧
        25 * (N : ℝ) * (6 * (n : ℝ)) * (D : ℝ) * (256 * (n : ℝ) ^ 3 + 1) ≤ β ^ 2) := by
  intro hN1 D A
  obtain ⟨r_chart, δ_chart, c_haar, C_jac, V_chart, Φ_inv, j_haar,
      hr_pos, hr_le1, hδ_pos, hc_pos, hCjac_pos, hV_open, h1_mem, hΦ_cont, hj_cont,
      hball_V, hexp_inv, hV_inv, hj_bounds, h_lint⟩ :=
    exists_sunHaar_localChart hN
  obtain ⟨ρ₀, c_ball, hρ₀_pos, hcball_pos, hball_haar⟩ := sunHaar_hsNormSq_ball_ge hN
  have hD_pos : 0 < D := Nat.sub_pos_of_lt (by nlinarith : 1 < N ^ 2)
  have hDr_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hA_pos : 0 < A := by dsimp only [A, tileGoodCoeff]; positivity
  let r_min : ℝ := min r_chart δ_chart
  have hrmin_pos : 0 < r_min := lt_min hr_pos hδ_pos
  -- Small-o limits at atTop: log β / β ^ c → 0 for any c > 0
  have hlim_19 : Tendsto (fun x : ℝ => Real.log x / x ^ ((19 : ℝ) / 24)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 19 / 24)).tendsto_div_nhds_zero
  have hlim_15 : Tendsto (fun x : ℝ => Real.log x / x ^ ((15 : ℝ) / 24)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 15 / 24)).tendsto_div_nhds_zero
  have hlim_5 : Tendsto (fun x : ℝ => Real.log x / x ^ ((5 : ℝ) / 24)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 5 / 24)).tendsto_div_nhds_zero
  have hlim_2 : Tendsto (fun x : ℝ => Real.log x / x ^ ((1 : ℝ) / 12)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 12)).tendsto_div_nhds_zero
  have hev_19 : ∀ᶠ x : ℝ in atTop,
      Real.log x / x ^ ((19 : ℝ) / 24) < r_min ^ 2 / (72 * A * (N : ℝ)) :=
    hlim_19.eventually (gt_mem_nhds (by positivity))
  have hev_15 : ∀ᶠ x : ℝ in atTop,
      Real.log x / x ^ ((15 : ℝ) / 24) <
        (1 / 2 : ℝ) / (64 * C_jac * 72 * A * (N : ℝ)) :=
    hlim_15.eventually (gt_mem_nhds (by positivity))
  let C_6a : ℝ := 96 * 6 * (N : ℝ) * (144 * A) ^ 2
  have hC6a_pos : 0 < C_6a := by dsimp only [C_6a]; positivity
  have hev_5 : ∀ᶠ x : ℝ in atTop,
      Real.log x / x ^ ((5 : ℝ) / 24) < Real.sqrt ((1 / 4 : ℝ) / C_6a) :=
    hlim_5.eventually (gt_mem_nhds (by positivity))
  let C_6b : ℝ := Real.sqrt (96 * 6 * A * 6 * (N : ℝ) * (144 * A) ^ 2)
  have hC6b_pos : 0 < C_6b := by dsimp only [C_6b]; positivity
  have hev_2 : ∀ᶠ x : ℝ in atTop,
      Real.log x / x ^ ((1 : ℝ) / 12) < min 1 (((1 / 2 : ℝ) / (C_6b + 1)) ^ 2) :=
    hlim_2.eventually (gt_mem_nhds (by positivity))
  obtain ⟨B₁, hB₁⟩ := Filter.eventually_atTop.mp
    (hev_19.and (hev_15.and (hev_5.and hev_2)))
  let B_haar1 : ℝ := (1 / ρ₀) ^ 2 + 1
  let B_haar2 : ℝ := ((4 : ℝ) ^ D / c_ball) ^ ((2 : ℝ) / (D : ℝ)) + 1
  let B_surf : ℝ := 25 * (N : ℝ) * 6 * (D : ℝ) * 257 + 1
  let β₀ : ℝ :=
    max (Real.exp 1 + 1)
      (max ((4 : ℝ) ^ (24 : ℕ) + 1)
        (max B₁ (max B_haar1 (max B_haar2 B_surf))))
  have hβ₀_gt_e : Real.exp 1 < β₀ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  refine ⟨β₀, r_chart, δ_chart, c_haar, C_jac, V_chart, Φ_inv, j_haar,
    hβ₀_gt_e, hr_pos, hr_le1, hδ_pos, hc_pos, hCjac_pos, hV_open, h1_mem, hΦ_cont, hj_cont,
    hball_V, hexp_inv, hV_inv,
    fun x hx => ⟨(hj_bounds x hx).1, (hj_bounds x hx).2.1, (hj_bounds x hx).2.2.2⟩,
    h_lint, fun {β} hβ => ?_⟩
  intro n
  have hβ_gt_e : Real.exp 1 < β := lt_of_lt_of_le hβ₀_gt_e hβ
  have hβ_pos : 0 < β := lt_trans (Real.exp_pos 1) hβ_gt_e
  have hβ_gt1 : 1 < β := lt_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hβ_gt_e
  have hlog_gt1 : 1 < Real.log β := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hβ_gt_e
  have hlog_pos : 0 < Real.log β := lt_trans zero_lt_one hlog_gt1
  have hβ_ge_4_24 : (4 : ℝ) ^ (24 : ℕ) ≤ β := by
    have : (4 : ℝ) ^ (24 : ℕ) + 1 ≤ β₀ :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    linarith
  have hβ24_ge4 : (4 : ℝ) ≤ β ^ ((1 : ℝ) / 24) := by
    calc
      (4 : ℝ) = ((4 : ℝ) ^ (24 : ℕ)) ^ ((1 : ℝ) / 24) := by
        rw [← Real.rpow_natCast 4 24, ← Real.rpow_mul (by norm_num)]
        norm_num
      _ ≤ β ^ ((1 : ℝ) / 24) :=
        Real.rpow_le_rpow (by positivity) hβ_ge_4_24 (by norm_num)
  have hn_ge4 : 4 ≤ n := Nat.le_floor hβ24_ge4
  have hn_le : (n : ℝ) ≤ β ^ ((1 : ℝ) / 24) :=
    Nat.floor_le (le_of_lt (Real.rpow_pos_of_pos hβ_pos _))
  have hn_ge_half : (1 / 2 : ℝ) * β ^ ((1 : ℝ) / 24) ≤ (n : ℝ) := by
    have hlt : β ^ ((1 : ℝ) / 24) - 1 ≤ (n : ℝ) := by
      have := Nat.lt_floor_add_one (β ^ ((1 : ℝ) / 24))
      linarith
    linarith
  -- Helper: (n : ℝ) ^ k ≤ β ^ (k / 24)
  have hn_pow_le : ∀ k : ℕ, (n : ℝ) ^ k ≤ β ^ ((k : ℝ) / 24) := fun k => by
    calc
      (n : ℝ) ^ k ≤ (β ^ ((1 : ℝ) / 24)) ^ k :=
        pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le k
      _ = β ^ ((k : ℝ) / 24) := by
        rw [← Real.rpow_natCast (β ^ ((1 : ℝ) / 24)) k,
          ← Real.rpow_mul (le_of_lt hβ_pos)]
        congr 1; ring
  have hβ_ge_B1 : B₁ ≤ β :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hβ))
  have hβ_ge_haar1 : B_haar1 ≤ β :=
    le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hβ)))
  have hβ_ge_haar2 : B_haar2 ≤ β :=
    le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hβ))))
  have hβ_ge_surf : B_surf ≤ β :=
    le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hβ))))
  obtain ⟨h19, h15, h5, h2⟩ := hB₁ β hβ_ge_B1
  clear hlim_19 hlim_15 hlim_5 hlim_2 hev_19 hev_15 hev_5 hev_2 hB₁
  -- Small-ball Haar lower bound at radius ρ_16 = 1 / √(16 β) ≤ 1 / √β ≤ ρ₀
  have hρ1_le_ρ0 : 1 / Real.sqrt β ≤ ρ₀ := by
    have hsq : (1 / ρ₀) ^ 2 ≤ β := by dsimp only [B_haar1] at hβ_ge_haar1; linarith
    have h1 : 1 / ρ₀ ≤ Real.sqrt β := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / ρ₀)]
      exact Real.sqrt_le_sqrt hsq
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hβ_pos)]
    have := (div_le_iff₀ hρ₀_pos).mp h1
    linarith
  have hρ16_le_ρ1 : 1 / Real.sqrt (16 * β) ≤ 1 / Real.sqrt β :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr hβ_pos)
      (Real.sqrt_le_sqrt (by linarith))
  have hhaar16 : Real.exp (-(D : ℝ) * Real.log β) ≤
      (sunHaar N).real {U : SUN N |
        TruthMines.Core.hsNormSq (((U : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
          1 / (16 * β)} := by
    let ρ16 : ℝ := 1 / Real.sqrt (16 * β)
    have hρ16_pos : 0 < ρ16 := by dsimp only [ρ16]; positivity
    have hρ16_sq : ρ16 ^ 2 = 1 / (16 * β) := by
      dsimp only [ρ16]; rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
    rw [← hρ16_sq]
    refine le_trans ?_ (hball_haar hρ16_pos (le_trans hρ16_le_ρ1 hρ1_le_ρ0))
    -- Show β ^ (-D) ≤ c_ball * (1 / (4 * √β)) ^ D
    have hρ16_eq : ρ16 = (1 / 4 : ℝ) * β ^ (-(1 : ℝ) / 2) := by
      dsimp only [ρ16]
      rw [Real.sqrt_mul (by norm_num),
        show Real.sqrt 16 = (4 : ℝ) by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
        Real.sqrt_eq_rpow, show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring,
        Real.rpow_neg (le_of_lt hβ_pos)]
      field_simp
    have hpowD : ρ16 ^ D = ((4 : ℝ) ^ D)⁻¹ * β ^ (-(D : ℝ) / 2) := by
      rw [hρ16_eq, mul_pow, _root_.one_div_pow, ← Real.rpow_natCast (β ^ (-(1 : ℝ) / 2)) D,
        ← Real.rpow_mul (le_of_lt hβ_pos)]
      congr 1
      · simp
      · congr 1; ring
    have hexp_eq : Real.exp (-(D : ℝ) * Real.log β) =
        β ^ (-(D : ℝ) / 2) * β ^ (-(D : ℝ) / 2) := by
      rw [← Real.rpow_add hβ_pos, Real.rpow_def_of_pos hβ_pos]
      congr 1; ring
    rw [hexp_eq, hpowD]
    have hβ_half : ((4 : ℝ) ^ D / c_ball) ≤ β ^ ((D : ℝ) / 2) := by
      have hbase : ((4 : ℝ) ^ D / c_ball) ^ ((2 : ℝ) / (D : ℝ)) ≤ β := by
        dsimp only [B_haar2] at hβ_ge_haar2; linarith
      calc
        ((4 : ℝ) ^ D / c_ball)
            = (((4 : ℝ) ^ D / c_ball) ^ ((2 : ℝ) / (D : ℝ))) ^ ((D : ℝ) / 2) := by
              rw [← Real.rpow_mul (by positivity)]
              have : ((2 : ℝ) / (D : ℝ)) * ((D : ℝ) / 2) = 1 := by
                field_simp [ne_of_gt hDr_pos]
              rw [this, Real.rpow_one]
        _ ≤ β ^ ((D : ℝ) / 2) :=
              Real.rpow_le_rpow (by positivity) hbase (by positivity)
    have hinv_half : β ^ (-(D : ℝ) / 2) ≤ c_ball * ((4 : ℝ) ^ D)⁻¹ := by
      rw [show -(D : ℝ) / 2 = -((D : ℝ) / 2) by ring, Real.rpow_neg (le_of_lt hβ_pos)]
      have h1 : (β ^ ((D : ℝ) / 2))⁻¹ ≤ ((4 : ℝ) ^ D / c_ball)⁻¹ :=
        inv_anti₀ (by positivity) hβ_half
      have h2 : ((4 : ℝ) ^ D / c_ball)⁻¹ = c_ball * ((4 : ℝ) ^ D)⁻¹ := by
        field_simp [ne_of_gt hcball_pos]
      rwa [h2] at h1
    calc
      β ^ (-(D : ℝ) / 2) * β ^ (-(D : ℝ) / 2)
          ≤ (c_ball * ((4 : ℝ) ^ D)⁻¹) * β ^ (-(D : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right hinv_half (le_of_lt (Real.rpow_pos_of_pos hβ_pos _))
      _ = c_ball * (((4 : ℝ) ^ D)⁻¹ * β ^ (-(D : ℝ) / 2)) := by ring
  have hhaar1 : Real.exp (-(D : ℝ) * Real.log β) ≤
      (sunHaar N).real {U : SUN N |
        TruthMines.Core.hsNormSq (((U : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ 1 / β} := by
    refine le_trans hhaar16 ?_
    simp only [Measure.real]
    refine ENNReal.toReal_mono (ne_top_of_lt (measure_lt_top _ _)) (measure_mono fun U hU => ?_)
    exact le_trans hU (one_div_le_one_div_of_le hβ_pos (by linarith))
  -- (h4): 72 * A * N * n^5 * log β / β < r_min^2
  have h_c4 : 72 * A * (N : ℝ) * (n : ℝ) ^ 5 * Real.log β / β < r_min ^ 2 := by
    have hpow5 : (n : ℝ) ^ 5 / β ≤ 1 / β ^ ((19 : ℝ) / 24) := by
      have h1 := hn_pow_le 5
      rw [div_le_div_iff₀ hβ_pos (Real.rpow_pos_of_pos hβ_pos _)]
      calc
        (n : ℝ) ^ 5 * β ^ ((19 : ℝ) / 24)
            ≤ β ^ ((5 : ℝ) / 24) * β ^ ((19 : ℝ) / 24) :=
              mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.rpow_pos_of_pos hβ_pos _))
        _ = 1 * β := by
              rw [← Real.rpow_add hβ_pos]
              have : (5 : ℝ) / 24 + 19 / 24 = 1 := by norm_num
              rw [this, Real.rpow_one, one_mul]
    calc
      72 * A * (N : ℝ) * (n : ℝ) ^ 5 * Real.log β / β
          = (72 * A * (N : ℝ)) * (((n : ℝ) ^ 5 / β) * Real.log β) := by ring
      _ ≤ (72 * A * (N : ℝ)) * ((1 / β ^ ((19 : ℝ) / 24)) * Real.log β) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hpow5 (le_of_lt hlog_pos)) (by positivity)
      _ = (72 * A * (N : ℝ)) * (Real.log β / β ^ ((19 : ℝ) / 24)) := by ring
      _ < (72 * A * (N : ℝ)) * (r_min ^ 2 / (72 * A * (N : ℝ))) :=
            mul_lt_mul_of_pos_left h19 (by positivity)
      _ = r_min ^ 2 := mul_div_cancel₀ _ (by positivity)
  -- (h5): 64 * n^4 * C_jac * (72 * A * N * n^5 * log β / β) ≤ 1 / 2
  have h_c5 : 64 * (n : ℝ) ^ 4 * C_jac *
      (72 * A * (N : ℝ) * (n : ℝ) ^ 5 * Real.log β / β) ≤ 1 / 2 := by
    have hpow9 : (n : ℝ) ^ 9 / β ≤ 1 / β ^ ((15 : ℝ) / 24) := by
      have h1 := hn_pow_le 9
      rw [div_le_div_iff₀ hβ_pos (Real.rpow_pos_of_pos hβ_pos _)]
      calc
        (n : ℝ) ^ 9 * β ^ ((15 : ℝ) / 24)
            ≤ β ^ ((9 : ℝ) / 24) * β ^ ((15 : ℝ) / 24) :=
              mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.rpow_pos_of_pos hβ_pos _))
        _ = 1 * β := by
              rw [← Real.rpow_add hβ_pos]
              have : (9 : ℝ) / 24 + 15 / 24 = 1 := by norm_num
              rw [this, Real.rpow_one, one_mul]
    calc
      64 * (n : ℝ) ^ 4 * C_jac * (72 * A * (N : ℝ) * (n : ℝ) ^ 5 * Real.log β / β)
          = (64 * C_jac * 72 * A * (N : ℝ)) * (((n : ℝ) ^ 9 / β) * Real.log β) := by ring
      _ ≤ (64 * C_jac * 72 * A * (N : ℝ)) * (Real.log β / β ^ ((15 : ℝ) / 24)) := by
            rw [div_eq_inv_mul (Real.log β), mul_comm (β ^ ((15 : ℝ) / 24))⁻¹]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have : (Real.log β) * (β ^ ((15 : ℝ) / 24))⁻¹ =
                (1 / β ^ ((15 : ℝ) / 24)) * Real.log β := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_right hpow9 (le_of_lt hlog_pos)
      _ ≤ (64 * C_jac * 72 * A * (N : ℝ)) *
            ((1 / 2 : ℝ) / (64 * C_jac * 72 * A * (N : ℝ))) :=
            mul_le_mul_of_nonneg_left (le_of_lt h15) (by positivity)
      _ = 1 / 2 := mul_div_cancel₀ _ (by positivity)
  -- (h6a): 96 * n^4 * ((1 / N) * ((6 / β) * (24 * N * n * (6 * A * n^4 * log β))^2)) ≤ 1 / 4
  have h_c6a : 96 * (n : ℝ) ^ 4 *
      ((1 / (N : ℝ)) * ((6 / β) *
        (24 * (N : ℝ) * (n : ℝ) * (6 * A * (n : ℝ) ^ 4 * Real.log β)) ^ 2)) ≤ 1 / 4 := by
    have hpow14 : (n : ℝ) ^ 14 / β ≤ 1 / (β ^ ((5 : ℝ) / 24)) ^ 2 := by
      have h1 := hn_pow_le 14
      have hsq5 : (β ^ ((5 : ℝ) / 24)) ^ 2 = β ^ ((10 : ℝ) / 24) := by
        rw [← Real.rpow_natCast (β ^ ((5 : ℝ) / 24)) 2, ← Real.rpow_mul (le_of_lt hβ_pos)]
        congr 1; norm_num
      rw [hsq5, div_le_div_iff₀ hβ_pos (Real.rpow_pos_of_pos hβ_pos _)]
      calc
        (n : ℝ) ^ 14 * β ^ ((10 : ℝ) / 24)
            ≤ β ^ ((14 : ℝ) / 24) * β ^ ((10 : ℝ) / 24) :=
              mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.rpow_pos_of_pos hβ_pos _))
        _ = 1 * β := by
              rw [← Real.rpow_add hβ_pos]
              have : (14 : ℝ) / 24 + 10 / 24 = 1 := by norm_num
              rw [this, Real.rpow_one, one_mul]
    have halg : 96 * (n : ℝ) ^ 4 *
        ((1 / (N : ℝ)) * ((6 / β) *
          (24 * (N : ℝ) * (n : ℝ) * (6 * A * (n : ℝ) ^ 4 * Real.log β)) ^ 2)) =
        C_6a * (((n : ℝ) ^ 14 / β) * (Real.log β) ^ 2) := by
      dsimp only [C_6a]
      field_simp [ne_of_gt hNr_pos, ne_of_gt hβ_pos]
      ring
    rw [halg]
    have hsq_ratio : ((n : ℝ) ^ 14 / β) * (Real.log β) ^ 2 ≤
        (Real.log β / β ^ ((5 : ℝ) / 24)) ^ 2 := by
      rw [div_pow]
      have : (Real.log β) ^ 2 / (β ^ ((5 : ℝ) / 24)) ^ 2 =
          (1 / (β ^ ((5 : ℝ) / 24)) ^ 2) * (Real.log β) ^ 2 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hpow14 (sq_nonneg _)
    have hsq_lt : (Real.log β / β ^ ((5 : ℝ) / 24)) ^ 2 ≤ (1 / 4 : ℝ) / C_6a := by
      have h1 : (Real.log β / β ^ ((5 : ℝ) / 24)) ^ 2 ≤
          (Real.sqrt ((1 / 4 : ℝ) / C_6a)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (le_of_lt h5) 2
      rwa [Real.sq_sqrt (by positivity)] at h1
    calc
      C_6a * (((n : ℝ) ^ 14 / β) * (Real.log β) ^ 2)
          ≤ C_6a * ((1 / 4 : ℝ) / C_6a) :=
            mul_le_mul_of_nonneg_left (le_trans hsq_ratio hsq_lt) (le_of_lt hC6a_pos)
      _ = 1 / 4 := mul_div_cancel₀ _ (ne_of_gt hC6a_pos)
  -- (h6b): √(96 n^4) * √(6 A n^4 log β) * √(...) ≤ 1 / 2
  have h_c6b : Real.sqrt (96 * (n : ℝ) ^ 4) * Real.sqrt (6 * A * (n : ℝ) ^ 4 * Real.log β) *
      Real.sqrt ((1 / (N : ℝ)) * ((6 / β) *
        (24 * (N : ℝ) * (n : ℝ) * (6 * A * (n : ℝ) ^ 4 * Real.log β)) ^ 2)) ≤ 1 / 2 := by
    have hpow18 : (n : ℝ) ^ 18 / β ≤ 1 / (β ^ ((1 : ℝ) / 12)) ^ 3 := by
      have h1 := hn_pow_le 18
      have hcube : (β ^ ((1 : ℝ) / 12)) ^ 3 = β ^ ((6 : ℝ) / 24) := by
        rw [← Real.rpow_natCast (β ^ ((1 : ℝ) / 12)) 3, ← Real.rpow_mul (le_of_lt hβ_pos)]
        congr 1; norm_num
      rw [hcube, div_le_div_iff₀ hβ_pos (Real.rpow_pos_of_pos hβ_pos _)]
      calc
        (n : ℝ) ^ 18 * β ^ ((6 : ℝ) / 24)
            ≤ β ^ ((18 : ℝ) / 24) * β ^ ((6 : ℝ) / 24) :=
              mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.rpow_pos_of_pos hβ_pos _))
        _ = 1 * β := by
              rw [← Real.rpow_add hβ_pos]
              have : (18 : ℝ) / 24 + 6 / 24 = 1 := by norm_num
              rw [this, Real.rpow_one, one_mul]
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    have halg : (96 * (n : ℝ) ^ 4) * (6 * A * (n : ℝ) ^ 4 * Real.log β) *
        ((1 / (N : ℝ)) * ((6 / β) *
          (24 * (N : ℝ) * (n : ℝ) * (6 * A * (n : ℝ) ^ 4 * Real.log β)) ^ 2)) =
        C_6b ^ 2 * (((n : ℝ) ^ 18 / β) * (Real.log β) ^ 3) := by
      dsimp only [C_6b]
      rw [Real.sq_sqrt (by positivity)]
      field_simp [ne_of_gt hNr_pos, ne_of_gt hβ_pos]
      ring
    rw [halg, Real.sqrt_mul (sq_nonneg C_6b), Real.sqrt_sq (le_of_lt hC6b_pos)]
    have hcube_le : ((n : ℝ) ^ 18 / β) * (Real.log β) ^ 3 ≤
        (Real.log β / β ^ ((1 : ℝ) / 12)) ^ 3 := by
      rw [div_pow]
      have : (Real.log β) ^ 3 / (β ^ ((1 : ℝ) / 12)) ^ 3 =
          (1 / (β ^ ((1 : ℝ) / 12)) ^ 3) * (Real.log β) ^ 3 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hpow18 (by positivity)
    have hu_le1 : Real.log β / β ^ ((1 : ℝ) / 12) ≤ 1 :=
      le_of_lt (lt_of_lt_of_le h2 (min_le_left _ _))
    have hu_le_sq : Real.log β / β ^ ((1 : ℝ) / 12) ≤ ((1 / 2 : ℝ) / (C_6b + 1)) ^ 2 :=
      le_of_lt (lt_of_lt_of_le h2 (min_le_right _ _))
    have hcube_le_u : (Real.log β / β ^ ((1 : ℝ) / 12)) ^ 3 ≤
        ((1 / 2 : ℝ) / (C_6b + 1)) ^ 2 := by
      have hu_nn : 0 ≤ Real.log β / β ^ ((1 : ℝ) / 12) := by positivity
      have h31 : (Real.log β / β ^ ((1 : ℝ) / 12)) ^ 3 ≤ Real.log β / β ^ ((1 : ℝ) / 12) := by
        nlinarith [sq_nonneg (Real.log β / β ^ ((1 : ℝ) / 12))]
      exact le_trans h31 hu_le_sq
    have hsqrt_le : Real.sqrt (((n : ℝ) ^ 18 / β) * (Real.log β) ^ 3) ≤
        (1 / 2 : ℝ) / (C_6b + 1) := by
      calc
        Real.sqrt (((n : ℝ) ^ 18 / β) * (Real.log β) ^ 3)
            ≤ Real.sqrt (((1 / 2 : ℝ) / (C_6b + 1)) ^ 2) :=
              Real.sqrt_le_sqrt (le_trans hcube_le hcube_le_u)
        _ = (1 / 2 : ℝ) / (C_6b + 1) := Real.sqrt_sq (by positivity)
    have hC6b1_pos : 0 < C_6b + 1 := add_pos hC6b_pos zero_lt_one
    calc
      C_6b * Real.sqrt (((n : ℝ) ^ 18 / β) * (Real.log β) ^ 3)
          ≤ (C_6b + 1) * ((1 / 2 : ℝ) / (C_6b + 1)) :=
            mul_le_mul (le_add_of_nonneg_right zero_le_one) hsqrt_le
              (Real.sqrt_nonneg _) (le_of_lt hC6b1_pos)
      _ = 1 / 2 := mul_div_cancel₀ _ (ne_of_gt hC6b1_pos)
  -- (h7): 25 * N * (6 * n) * D * (256 * n^3 + 1) ≤ β^2
  have h_c7 : 25 * (N : ℝ) * (6 * (n : ℝ)) * (D : ℝ) * (256 * (n : ℝ) ^ 3 + 1) ≤ β ^ 2 := by
    clear h19 h15 h5 h2 hρ1_le_ρ0 hρ16_le_ρ1 hhaar16 hhaar1 h_c4 h_c5 h_c6a h_c6b
    have hn4_le_β : (n : ℝ) ^ 4 ≤ β := by
      have h4_24 : (((4 : ℕ) : ℝ) / 24) ≤ (1 : ℝ) := by push_cast; norm_num
      calc
        (n : ℝ) ^ 4 ≤ β ^ (((4 : ℕ) : ℝ) / 24) := hn_pow_le 4
        _ ≤ β ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (le_of_lt hβ_gt1) h4_24
        _ = β := Real.rpow_one β
    have hn3_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := by
      have : 1 ≤ n ^ 3 := Nat.one_le_pow 3 n (by omega)
      exact_mod_cast this
    have h257 : 256 * (n : ℝ) ^ 3 + 1 ≤ 257 * (n : ℝ) ^ 3 := by linarith
    calc
      25 * (N : ℝ) * (6 * (n : ℝ)) * (D : ℝ) * (256 * (n : ℝ) ^ 3 + 1)
          ≤ 25 * (N : ℝ) * (6 * (n : ℝ)) * (D : ℝ) * (257 * (n : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_left h257 (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg N)) (mul_nonneg (by norm_num) (Nat.cast_nonneg n))) (Nat.cast_nonneg D))
      _ = (25 * (N : ℝ) * 6 * (D : ℝ) * 257) * (n : ℝ) ^ 4 := by ring
      _ ≤ β * β := by
            have hBs_le : 25 * (N : ℝ) * 6 * (D : ℝ) * 257 ≤ β :=
              le_trans (le_add_of_nonneg_right zero_le_one) hβ_ge_surf
            exact mul_le_mul hBs_le hn4_le_β (pow_nonneg (Nat.cast_nonneg n) 4) (le_of_lt hβ_pos)
      _ = β ^ 2 := (sq β).symm
  exact ⟨hβ_gt_e, hn_ge4, hn_ge_half, hn_le, hhaar16, hhaar1, h_c4, h_c5, h_c6a, h_c6b, h_c7⟩



/-- Surface-pinned subset of `BoxNonTreeLink m → SU(N)` where every surface non-tree link lies
within Hilbert–Schmidt squared distance `1 / β` of `1`, and its restricted partition function. -/
def boxSurfSet (N : ℕ) (m : Fin 4 → ℕ) (β : ℝ) : Set (BoxNonTreeLink m → SUN N) :=
  {V | ∀ e : BoxSurfaceNonTreeLink m,
    TruthMines.Core.hsNormSq
      (((V e.1 : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ 1 / β}

theorem measurableSet_boxSurfSet (N : ℕ) (m : Fin 4 → ℕ) (β : ℝ) :
    MeasurableSet (boxSurfSet N m β) := by
  have h1 : boxSurfSet N m β =
      ⋂ e : BoxSurfaceNonTreeLink m,
        (fun V : BoxNonTreeLink m → SUN N => V e.1) ⁻¹'
          {U : SUN N |
            TruthMines.Core.hsNormSq (((U : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ 1 / β} := by
    ext V; simp [boxSurfSet]
  rw [h1]
  refine MeasurableSet.iInter fun e => ?_
  have hhs_cont : Continuous (fun U : SUN N =>
      TruthMines.Core.hsNormSq (((U : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1)) := by
    unfold TruthMines.Core.hsNormSq
    refine continuous_finsetSum Finset.univ fun i _ =>
      continuous_finsetSum Finset.univ fun j _ => ?_
    have hval : Continuous (fun U : SUN N => (U : Matrix (Fin N) (Fin N) ℂ)) :=
      continuous_subtype_val
    have hent : Continuous (fun U : SUN N =>
        (((U : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1) i j) := by
      simp only [Matrix.sub_apply]
      have hij : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M i j) :=
        (continuous_apply j).comp (continuous_apply i)
      exact (hij.comp hval).sub continuous_const
    exact (continuous_norm.comp hent).pow 2
  exact (isClosed_le hhs_cont continuous_const).measurableSet.preimage (measurable_pi_apply e.1)

noncomputable def boxTileSurfPartFn (N : ℕ) (m : Fin 4 → ℕ) (β : ℝ) : ℝ :=
  ∫ V in boxSurfSet N m β, Real.exp (-boxTileAction β m V) ∂(boxTileHaar N m)

/-- Inverse chart map from `BoxNonTreeLink m → SU(N)` back to Gaussian coordinates
`Fin |BoxNonTreeLink m| × Fin (N² - 1) → ℝ`. -/
noncomputable def boxInvChart {N : ℕ} {m : Fin 4 → ℕ} (hm : ∀ ν, 1 ≤ m ν) (β : ℝ)
    (Φ_inv : SUN N → (Fin (N ^ 2 - 1) → ℝ))
    (V : BoxNonTreeLink m → SUN N) :
    Fin (Fintype.card (BoxNonTreeLink m)) × Fin (N ^ 2 - 1) → ℝ :=
  fun ka =>
    (Real.sqrt ((N : ℝ) / β))⁻¹ *
      (boxOrthonormalToNonTreeEquiv hm).symm (fun e => Φ_inv (V e) ka.2) ka.1

theorem continuous_boxInvChart {N : ℕ} {m : Fin 4 → ℕ} (hm : ∀ ν, 1 ≤ m ν) (β : ℝ)
    {Φ_inv : SUN N → (Fin (N ^ 2 - 1) → ℝ)} (hΦ : Continuous Φ_inv) :
    Continuous (boxInvChart hm β Φ_inv) := by
  refine continuous_pi fun ⟨k, a⟩ => ?_
  unfold boxInvChart
  refine continuous_const.mul ?_
  have hlin_cont : Continuous (fun w : BoxNonTreeLink m → ℝ =>
      (boxOrthonormalToNonTreeEquiv hm).symm w k) :=
    (continuous_apply k).comp
      (boxOrthonormalToNonTreeEquiv hm).symm.toContinuousLinearEquiv.continuous
  exact hlin_cont.comp (continuous_pi fun e =>
    (continuous_apply a).comp (hΦ.comp (continuous_apply e)))

theorem boxInvChart_boxExpMap {N : ℕ} (hN1 : 1 ≤ N) {m : Fin 4 → ℕ} (hm : ∀ ν, 1 ≤ m ν)
    {β r_chart : ℝ} (hβ : 0 < β)
    {V_chart : Set (SUN N)} {Φ_inv : SUN N → (Fin (N ^ 2 - 1) → ℝ)}
    (hexp_inv : ∀ x : Fin (N ^ 2 - 1) → ℝ, (∑ a, (x a) ^ 2) < r_chart ^ 2 →
      sunExpCoord hN1 x ∈ V_chart ∧ Φ_inv (sunExpCoord hN1 x) = x)
    {z : Fin (Fintype.card (BoxNonTreeLink m)) × Fin (N ^ 2 - 1) → ℝ}
    (hz : ∀ e : BoxNonTreeLink m,
      (∑ a : Fin (N ^ 2 - 1), (boxChartLinear hm N β z e a) ^ 2) < r_chart ^ 2) :
    boxInvChart hm β Φ_inv (boxExpMap hN1 hm β z) = z := by
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_ne : Real.sqrt ((N : ℝ) / β) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (div_pos hNr_pos hβ))
  ext ⟨k, a⟩
  unfold boxInvChart boxExpMap
  have hfun : (fun e : BoxNonTreeLink m =>
      Φ_inv (sunExpCoord hN1 (boxChartLinear hm N β z e)) a) =
      Real.sqrt ((N : ℝ) / β) • boxOrthonormalToNonTreeEquiv hm (fun j => z (j, a)) := by
    ext e
    rw [(hexp_inv _ (hz e)).2]
    rfl
  rw [hfun, map_smul, LinearEquiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul,
    inv_mul_cancel_left₀ hs_ne]

theorem boxExpMap_boxInvChart {N : ℕ} (hN1 : 1 ≤ N) {m : Fin 4 → ℕ} (hm : ∀ ν, 1 ≤ m ν)
    {β r_chart : ℝ} (hβ : 0 < β)
    {V_chart : Set (SUN N)} {Φ_inv : SUN N → (Fin (N ^ 2 - 1) → ℝ)}
    (hV_inv : ∀ U ∈ V_chart,
      (∑ a, (Φ_inv U a) ^ 2) < r_chart ^ 2 ∧ sunExpCoord hN1 (Φ_inv U) = U)
    {V : BoxNonTreeLink m → SUN N} (hV : ∀ e : BoxNonTreeLink m, V e ∈ V_chart) :
    boxExpMap hN1 hm β (boxInvChart hm β Φ_inv V) = V := by
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_ne : Real.sqrt ((N : ℝ) / β) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (div_pos hNr_pos hβ))
  funext e
  unfold boxExpMap boxChartLinear boxInvChart
  have harg : (fun a : Fin (N ^ 2 - 1) =>
      Real.sqrt ((N : ℝ) / β) *
        boxOrthonormalToNonTreeEquiv hm
          (fun k => (Real.sqrt ((N : ℝ) / β))⁻¹ *
            (boxOrthonormalToNonTreeEquiv hm).symm (fun e' => Φ_inv (V e') a) k) e) =
      Φ_inv (V e) := by
    ext a
    have hsm : (fun k => (Real.sqrt ((N : ℝ) / β))⁻¹ *
        (boxOrthonormalToNonTreeEquiv hm).symm (fun e' => Φ_inv (V e') a) k) =
        (Real.sqrt ((N : ℝ) / β))⁻¹ •
          (boxOrthonormalToNonTreeEquiv hm).symm (fun e' => Φ_inv (V e') a) := rfl
    rw [hsm, map_smul, LinearEquiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul,
      mul_inv_cancel_left₀ hs_ne]
  rw [harg]
  exact (hV_inv (V e) (hV e)).2

/-- **Unified Ball Linearization Lemma**:
On the Gaussian ball `∑ i, (z i)² ≤ 6 * A * n⁴ * log β`, every non-tree link coordinate lies
inside `B(0, r_chart)`, the product Haar Jacobian lies in `[exp (-1), exp 1]`, the summed
plaquette linearization `L²` error is `≤ 1 / 4`, and the tile Wilson action differs from
`(1 / 2) * ∑ i, (z i)²` by at most `1`. -/
theorem boxTile_action_and_jacobian_on_ball
    {N : ℕ} (hN : 2 ≤ N)
    {m : Fin 4 → ℕ} {n : ℕ} (hm : ∀ ν, 1 ≤ m ν) (hm_le : ∀ ν, m ν ≤ 2 * n)
    {β r_chart δ_chart C_jac : ℝ} (hβ_e : Real.exp 1 < β) (hr_pos : 0 < r_chart) (hδ_pos : 0 < δ_chart)
    {j_haar : (Fin (N ^ 2 - 1) → ℝ) → ℝ}
    (hj_bounds : ∀ x : Fin (N ^ 2 - 1) → ℝ, (∑ a, (x a) ^ 2) < r_chart ^ 2 →
      1 / 2 ≤ j_haar x ∧ j_haar x ≤ 3 / 2 ∧
      |j_haar x - 1| ≤ C_jac * (∑ a, (x a) ^ 2))
    (hCjac_pos : 0 < C_jac)
    (h_c4 : 72 * tileGoodCoeff N * (N : ℝ) * (n : ℝ) ^ 5 * Real.log β / β <
      (min r_chart δ_chart) ^ 2)
    (h_c5 : 64 * (n : ℝ) ^ 4 * C_jac *
      (72 * tileGoodCoeff N * (N : ℝ) * (n : ℝ) ^ 5 * Real.log β / β) ≤ 1 / 2)
    (h_c6a : 96 * (n : ℝ) ^ 4 *
      ((1 / (N : ℝ)) * ((6 / β) *
        (24 * (N : ℝ) * (n : ℝ) * (6 * tileGoodCoeff N * (n : ℝ) ^ 4 * Real.log β)) ^ 2)) ≤ 1 / 4)
    (h_c6b : Real.sqrt (96 * (n : ℝ) ^ 4) *
      Real.sqrt (6 * tileGoodCoeff N * (n : ℝ) ^ 4 * Real.log β) *
      Real.sqrt ((1 / (N : ℝ)) * ((6 / β) *
        (24 * (N : ℝ) * (n : ℝ) * (6 * tileGoodCoeff N * (n : ℝ) ^ 4 * Real.log β)) ^ 2)) ≤ 1 / 2)
    {z : Fin (Fintype.card (BoxNonTreeLink m)) × Fin (N ^ 2 - 1) → ℝ}
    (hz : (∑ i : Fin (Fintype.card (BoxNonTreeLink m)) × Fin (N ^ 2 - 1), (z i) ^ 2) ≤
      6 * tileGoodCoeff N * (n : ℝ) ^ 4 * Real.log β) :
    let hN1 : 1 ≤ N := le_trans (by decide) hN
    (∀ e : BoxNonTreeLink m,
      (∑ a : Fin (N ^ 2 - 1), (boxChartLinear hm N β z e a) ^ 2) < r_chart ^ 2) ∧
    (Real.exp (-1) ≤ (∏ e : BoxNonTreeLink m, j_haar (boxChartLinear hm N β z e)) ∧
      (∏ e : BoxNonTreeLink m, j_haar (boxChartLinear hm N β z e)) ≤ Real.exp 1) ∧
    ((∑ p : BoxPlaquette m,
      (1 / (N : ℝ)) * TruthMines.Core.hsNormSq
        (boxPlaqScaledMat β m (boxExpMap hN1 hm β z) p - boxLinearPlaqMat hm p z)) ≤ 1 / 4) ∧
    |boxTileAction β m (boxExpMap hN1 hm β z) -
      (1 / 2 : ℝ) * ∑ i, (z i) ^ 2| ≤ 1 := by
  intro hN1
  have hβ_pos : 0 < β := lt_trans (Real.exp_pos 1) hβ_e
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let A : ℝ := tileGoodCoeff N
  let z_sq : ℝ := ∑ i, (z i) ^ 2
  have hz_nn : 0 ≤ z_sq := Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- 1. Link chart coordinate norm bound: ∑ a, (boxChartLinear z e a)^2 ≤ 36 * A * N * n^5 * log β / β
  have hlink_sq : ∀ e : BoxNonTreeLink m,
      (∑ a : Fin (N ^ 2 - 1), (boxChartLinear hm N β z e a) ^ 2) ≤
        72 * A * (N : ℝ) * (n : ℝ) ^ 5 * Real.log β / β := by
    intro e
    have h_each : ∀ a : Fin (N ^ 2 - 1),
        (boxOrthonormalToNonTreeEquiv hm (fun k => z (k, a)) e) ^ 2 ≤
          (6 * (n : ℝ)) * (∑ k, (z (k, a)) ^ 2) := by
      intro a
      rw [boxOrthonormalToNonTreeEquiv_eq_sum_coeff hm]
      exact le_trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (boxCoordCoeff hm e)
        (fun k => z (k, a)))
        (mul_le_mul_of_nonneg_right (sum_boxCoordCoeff_sq_le hm hm_le e)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have hsum_a : (∑ a : Fin (N ^ 2 - 1),
        (boxOrthonormalToNonTreeEquiv hm (fun k => z (k, a)) e) ^ 2) ≤ 6 * (n : ℝ) * z_sq := by
      calc
        (∑ a, (boxOrthonormalToNonTreeEquiv hm (fun k => z (k, a)) e) ^ 2)
            ≤ ∑ a, (6 * (n : ℝ)) * (∑ k, (z (k, a)) ^ 2) :=
              Finset.sum_le_sum fun a _ => h_each a
        _ = (6 * (n : ℝ)) * (∑ a, ∑ k, (z (k, a)) ^ 2) := by rw [← Finset.mul_sum]
        _ = 6 * (n : ℝ) * z_sq := by
              congr 1
              dsimp only [z_sq]
              rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hchart_eq : (∑ a : Fin (N ^ 2 - 1), (boxChartLinear hm N β z e a) ^ 2) =
        ((N : ℝ) / β) * ∑ a, (boxOrthonormalToNonTreeEquiv hm (fun k => z (k, a)) e) ^ 2 := by
      unfold boxChartLinear
      have hpt : ∀ a, (Real.sqrt ((N : ℝ) / β) *
          boxOrthonormalToNonTreeEquiv hm (fun k => z (k, a)) e) ^ 2 =
          ((N : ℝ) / β) * (boxOrthonormalToNonTreeEquiv hm (fun k => z (k, a)) e) ^ 2 := fun a => by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
      simp_rw [hpt, ← Finset.mul_sum]
    rw [hchart_eq]
    have h1 : 6 * (n : ℝ) * z_sq ≤ 36 * A * (n : ℝ) ^ 5 * Real.log β := by
      calc
        6 * (n : ℝ) * z_sq
            ≤ 6 * (n : ℝ) * (6 * A * (n : ℝ) ^ 4 * Real.log β) :=
              mul_le_mul_of_nonneg_left hz (by positivity)
        _ = 36 * A * (n : ℝ) ^ 5 * Real.log β := by ring
    have hA_pos : 0 < A := by dsimp only [A, tileGoodCoeff]; positivity
    have hlog_pos : 0 < Real.log β :=
      lt_trans zero_lt_one ((Real.log_exp 1) ▸ Real.log_lt_log (Real.exp_pos 1) hβ_e)
    calc
      ((N : ℝ) / β) * (∑ a, (boxOrthonormalToNonTreeEquiv hm (fun k => z (k, a)) e) ^ 2)
          ≤ ((N : ℝ) / β) * (36 * A * (n : ℝ) ^ 5 * Real.log β) :=
            mul_le_mul_of_nonneg_left (le_trans hsum_a h1) (by positivity)
      _ ≤ 72 * A * (N : ℝ) * (n : ℝ) ^ 5 * Real.log β / β := by
            have : ((N : ℝ) / β) * (36 * A * (n : ℝ) ^ 5 * Real.log β) =
                36 * A * (N : ℝ) * (n : ℝ) ^ 5 * Real.log β / β := by ring
            rw [this]
            have hnum : 36 * A * (N : ℝ) * (n : ℝ) ^ 5 * Real.log β ≤
                72 * A * (N : ℝ) * (n : ℝ) ^ 5 * Real.log β := by
              have : 0 ≤ A * (N : ℝ) * (n : ℝ) ^ 5 * Real.log β := by positivity
              linarith
            exact div_le_div_of_nonneg_right hnum (le_of_lt hβ_pos)
  have hrm_le_r : (min r_chart δ_chart) ^ 2 ≤ r_chart ^ 2 :=
    pow_le_pow_left₀ (le_of_lt (lt_min hr_pos hδ_pos)) (min_le_left _ _) 2
  -- Simpler: pass 0 < r_chart and 0 < δ_chart via min_le_left directly!
  have hlink_lt : ∀ e : BoxNonTreeLink m,
      (∑ a : Fin (N ^ 2 - 1), (boxChartLinear hm N β z e a) ^ 2) < r_chart ^ 2 := by
    intro e
    refine lt_of_le_of_lt (hlink_sq e) (lt_of_lt_of_le h_c4 ?_)
    have hpos_sq : 0 < (min r_chart δ_chart) ^ 2 :=
      lt_of_le_of_lt (le_trans (Finset.sum_nonneg fun _ _ => sq_nonneg _) (hlink_sq e)) h_c4
    -- Note: whether min r_chart δ_chart ≥ 0 or not, if r_chart ≥ 0... wait: hj_bounds has < r_chart^2, so if we know 0 ≤ min r_chart δ_chart -> let's pass hr_pos : 0 < r_chart and hδ_pos : 0 < δ_chart!
    exact hrm_le_r
  -- 2. Jacobian product in [exp (-1), exp 1]
  have hjac : Real.exp (-1) ≤ (∏ e : BoxNonTreeLink m, j_haar (boxChartLinear hm N β z e)) ∧
      (∏ e : BoxNonTreeLink m, j_haar (boxChartLinear hm N β z e)) ≤ Real.exp 1 := by
    let δ_e : ℝ := C_jac * (72 * A * (N : ℝ) * (n : ℝ) ^ 5 * Real.log β / β)
    have hcard_nt : (Fintype.card (BoxNonTreeLink m) : ℝ) ≤ 64 * (n : ℝ) ^ 4 := by
      have h1 : Fintype.card (BoxNonTreeLink m) ≤ Fintype.card (BoxLink m) :=
        Fintype.card_subtype_le _
      have h2 : Fintype.card (BoxLink m) ≤ 64 * n ^ 4 := card_boxLink_le hm_le
      exact_mod_cast le_trans h1 h2
    refine prod_jacobian_exp_bounds Finset.univ
      (fun e => j_haar (boxChartLinear hm N β z e)) (fun _ => δ_e)
      (fun e _ => (hj_bounds _ (hlink_lt e)).1)
      (fun _ _ => by
        dsimp only [δ_e, A, tileGoodCoeff]
        have hlog_pos : 0 < Real.log β :=
          lt_trans zero_lt_one ((Real.log_exp 1) ▸ Real.log_lt_log (Real.exp_pos 1) hβ_e)
        positivity)
      (fun e _ => le_trans (hj_bounds _ (hlink_lt e)).2.2
        (mul_le_mul_of_nonneg_left (hlink_sq e) (le_of_lt hCjac_pos)))
      ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hδ_nn : 0 ≤ δ_e := by
      dsimp only [δ_e, A, tileGoodCoeff]
      have hlog_pos : 0 < Real.log β :=
        lt_trans zero_lt_one ((Real.log_exp 1) ▸ Real.log_lt_log (Real.exp_pos 1) hβ_e)
      positivity
    calc
      (Fintype.card (BoxNonTreeLink m) : ℝ) * δ_e
          ≤ (64 * (n : ℝ) ^ 4) * δ_e := mul_le_mul_of_nonneg_right hcard_nt hδ_nn
      _ = 64 * (n : ℝ) ^ 4 * C_jac *
            (72 * A * (N : ℝ) * (n : ℝ) ^ 5 * Real.log β / β) := by dsimp only [δ_e]; ring
      _ ≤ 1 / 2 := h_c5
  -- 3. Summed plaquette linearization L² error ≤ 1 / 4
  let M_p : ℝ := (1 / (N : ℝ)) * ((6 / β) *
    (24 * (N : ℝ) * (n : ℝ) * (6 * A * (n : ℝ) ^ 4 * Real.log β)) ^ 2)
  have hMp_nn : 0 ≤ M_p := by dsimp only [M_p]; positivity
  have hplaq_each : ∀ p : BoxPlaquette m,
      (1 / (N : ℝ)) * TruthMines.Core.hsNormSq
        (boxPlaqScaledMat β m (boxExpMap hN1 hm β z) p - boxLinearPlaqMat hm p z) ≤ M_p := by
    intro p
    dsimp only [M_p]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine le_trans (hsNormSq_boxPlaqScaledMat_sub_linear_le hN1 hm hm_le hβ_pos z p) ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 : 24 * (N : ℝ) * (n : ℝ) * z_sq ≤
        24 * (N : ℝ) * (n : ℝ) * (6 * A * (n : ℝ) ^ 4 * Real.log β) :=
      mul_le_mul_of_nonneg_left hz (by positivity)
    exact pow_le_pow_left₀ (by positivity) h1 2
  have hcard_p : (Fintype.card (BoxPlaquette m) : ℝ) ≤ 96 * (n : ℝ) ^ 4 := by
    exact_mod_cast card_boxPlaquette_le hm_le
  have hsum_plaq : (∑ p : BoxPlaquette m,
      (1 / (N : ℝ)) * TruthMines.Core.hsNormSq
        (boxPlaqScaledMat β m (boxExpMap hN1 hm β z) p - boxLinearPlaqMat hm p z)) ≤ 1 / 4 := by
    calc
      (∑ p : BoxPlaquette m,
          (1 / (N : ℝ)) * TruthMines.Core.hsNormSq
            (boxPlaqScaledMat β m (boxExpMap hN1 hm β z) p - boxLinearPlaqMat hm p z))
          ≤ ∑ _p : BoxPlaquette m, M_p := Finset.sum_le_sum fun p _ => hplaq_each p
      _ = (Fintype.card (BoxPlaquette m) : ℝ) * M_p := by simp [nsmul_eq_mul]
      _ ≤ (96 * (n : ℝ) ^ 4) * M_p := mul_le_mul_of_nonneg_right hcard_p hMp_nn
      _ ≤ 1 / 4 := h_c6a
  -- 4. Tile action error |S_m(exp z) - (1 / 2) ∑ z_i²| ≤ 1
  have hact_diff : |boxTileAction β m (boxExpMap hN1 hm β z) - (1 / 2 : ℝ) * z_sq| ≤ 1 := by
    have hact_eq : boxTileAction β m (boxExpMap hN1 hm β z) - (1 / 2 : ℝ) * z_sq =
        ∑ p : BoxPlaquette m,
          ((1 / (2 * (N : ℝ))) * TruthMines.Core.hsNormSq
            (boxPlaqScaledMat β m (boxExpMap hN1 hm β z) p) -
          (1 / (2 * (N : ℝ))) * TruthMines.Core.hsNormSq (boxLinearPlaqMat hm p z)) := by
      unfold boxTileAction
      simp_rw [boxPlaqDefect_eq_hsNormSq hN1 (le_of_lt hβ_pos)]
      rw [Finset.sum_sub_distrib]
      congr 1
      dsimp only [z_sq]
      rw [← sum_hsNormSq_boxLinearPlaqMat hN1 hm z, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hact_eq]
    have hpt_abs : ∀ p : BoxPlaquette m,
        |(1 / (2 * (N : ℝ))) * TruthMines.Core.hsNormSq
            (boxPlaqScaledMat β m (boxExpMap hN1 hm β z) p) -
          (1 / (2 * (N : ℝ))) * TruthMines.Core.hsNormSq (boxLinearPlaqMat hm p z)| ≤
        Real.sqrt ((1 / (N : ℝ)) * TruthMines.Core.hsNormSq (boxLinearPlaqMat hm p z)) *
          Real.sqrt M_p + (1 / 2 : ℝ) * M_p := by
      intro p
      have hcmp := scaled_hsNormSq_comparison hN1
        (boxPlaqScaledMat β m (boxExpMap hN1 hm β z) p) (boxLinearPlaqMat hm p z)
      have herr_p := hplaq_each p
      have hsqrt_err : Real.sqrt ((1 / (N : ℝ)) * TruthMines.Core.hsNormSq
          (boxPlaqScaledMat β m (boxExpMap hN1 hm β z) p - boxLinearPlaqMat hm p z)) ≤
          Real.sqrt M_p := Real.sqrt_le_sqrt herr_p
      have hmul_le : Real.sqrt ((1 / (N : ℝ)) *
            TruthMines.Core.hsNormSq (boxLinearPlaqMat hm p z)) *
          Real.sqrt ((1 / (N : ℝ)) * TruthMines.Core.hsNormSq
            (boxPlaqScaledMat β m (boxExpMap hN1 hm β z) p - boxLinearPlaqMat hm p z)) ≤
          Real.sqrt ((1 / (N : ℝ)) * TruthMines.Core.hsNormSq (boxLinearPlaqMat hm p z)) *
            Real.sqrt M_p :=
        mul_le_mul_of_nonneg_left hsqrt_err (Real.sqrt_nonneg _)
      have hhalf_le : (1 / (2 * (N : ℝ))) * TruthMines.Core.hsNormSq
          (boxPlaqScaledMat β m (boxExpMap hN1 hm β z) p - boxLinearPlaqMat hm p z) ≤
          (1 / 2 : ℝ) * M_p := by
        have : (1 / (2 * (N : ℝ))) * TruthMines.Core.hsNormSq
            (boxPlaqScaledMat β m (boxExpMap hN1 hm β z) p - boxLinearPlaqMat hm p z) =
            (1 / 2 : ℝ) * ((1 / (N : ℝ)) * TruthMines.Core.hsNormSq
              (boxPlaqScaledMat β m (boxExpMap hN1 hm β z) p - boxLinearPlaqMat hm p z)) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_left herr_p (by norm_num)
      rw [abs_le]
      exact ⟨by linarith [hcmp.1], by linarith [hcmp.2]⟩
    -- Sum over p and apply Cauchy–Schwarz on ∑_p √((1/N) hsNormSq G_p)
    have hsum_sqrt : (∑ p : BoxPlaquette m,
        Real.sqrt ((1 / (N : ℝ)) * TruthMines.Core.hsNormSq (boxLinearPlaqMat hm p z))) ≤
        Real.sqrt (96 * (n : ℝ) ^ 4) * Real.sqrt (6 * A * (n : ℝ) ^ 4 * Real.log β) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (BoxPlaquette m))
        (fun _ => (1 : ℝ))
        (fun p => Real.sqrt ((1 / (N : ℝ)) * TruthMines.Core.hsNormSq (boxLinearPlaqMat hm p z)))
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
      have hsq_sum : (∑ p : BoxPlaquette m,
          (Real.sqrt ((1 / (N : ℝ)) * TruthMines.Core.hsNormSq (boxLinearPlaqMat hm p z))) ^ 2) =
          z_sq := by
        have h1 : ∀ p : BoxPlaquette m,
            (Real.sqrt ((1 / (N : ℝ)) * TruthMines.Core.hsNormSq (boxLinearPlaqMat hm p z))) ^ 2 =
              (1 / (N : ℝ)) * TruthMines.Core.hsNormSq (boxLinearPlaqMat hm p z) := fun p =>
          Real.sq_sqrt (mul_nonneg (by positivity) (TruthMines.Core.hsNormSq_nonneg _))
        simp_rw [h1]
        exact sum_hsNormSq_boxLinearPlaqMat hN1 hm z
      rw [hsq_sum] at hcs
      have hprod_le : (Fintype.card (BoxPlaquette m) : ℝ) * z_sq ≤
          (96 * (n : ℝ) ^ 4) * (6 * A * (n : ℝ) ^ 4 * Real.log β) :=
        mul_le_mul hcard_p hz hz_nn (by positivity)
      have hsqrt_both := Real.sqrt_le_sqrt (le_trans hcs hprod_le)
      rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _),
        Real.sqrt_mul (by positivity)] at hsqrt_both
      exact hsqrt_both
    calc
      |∑ p : BoxPlaquette m,
          ((1 / (2 * (N : ℝ))) * TruthMines.Core.hsNormSq
            (boxPlaqScaledMat β m (boxExpMap hN1 hm β z) p) -
          (1 / (2 * (N : ℝ))) * TruthMines.Core.hsNormSq (boxLinearPlaqMat hm p z))|
          ≤ ∑ p : BoxPlaquette m,
              |(1 / (2 * (N : ℝ))) * TruthMines.Core.hsNormSq
                (boxPlaqScaledMat β m (boxExpMap hN1 hm β z) p) -
              (1 / (2 * (N : ℝ))) * TruthMines.Core.hsNormSq (boxLinearPlaqMat hm p z)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p : BoxPlaquette m,
            (Real.sqrt ((1 / (N : ℝ)) * TruthMines.Core.hsNormSq (boxLinearPlaqMat hm p z)) *
              Real.sqrt M_p + (1 / 2 : ℝ) * M_p) :=
            Finset.sum_le_sum fun p _ => hpt_abs p
      _ = (∑ p : BoxPlaquette m,
            Real.sqrt ((1 / (N : ℝ)) * TruthMines.Core.hsNormSq (boxLinearPlaqMat hm p z))) *
            Real.sqrt M_p +
          (1 / 2 : ℝ) * ((Fintype.card (BoxPlaquette m) : ℝ) * M_p) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
              nsmul_eq_mul]
            ring
      _ ≤ (Real.sqrt (96 * (n : ℝ) ^ 4) * Real.sqrt (6 * A * (n : ℝ) ^ 4 * Real.log β)) *
            Real.sqrt M_p +
          (1 / 2 : ℝ) * ((96 * (n : ℝ) ^ 4) * M_p) :=
            add_le_add (mul_le_mul_of_nonneg_right hsum_sqrt (Real.sqrt_nonneg _))
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_p hMp_nn) (by norm_num))
      _ ≤ 1 / 2 + (1 / 2 : ℝ) * (1 / 4) := add_le_add h_c6b
            (mul_le_mul_of_nonneg_left h_c6a (by norm_num))
      _ ≤ 1 := by norm_num
  exact ⟨hlink_lt, hjac, hsum_plaq, hact_diff⟩


/-- Good-action configurations `S_m(V) ≤ (A / 2) n⁴ log β` automatically lie inside `∏_e V_chart`
and pull back to Gaussian coordinates `z_V = boxInvChart hm β Φ_inv V` with
`∑ i, (z_V i)² ≤ (2 * A + 2) * n⁴ * log β`. -/
theorem boxTile_goodSet_in_chart_and_norm_le
    {N : ℕ} (hN : 2 ≤ N)
    {m : Fin 4 → ℕ} {n : ℕ} (hm : ∀ ν, 1 ≤ m ν) (hm_le : ∀ ν, m ν ≤ 2 * n)
    (hn4 : 4 ≤ n)
    {β r_chart δ_chart : ℝ} (hβ_e : Real.exp 1 < β)
    (hr_pos : 0 < r_chart) (hr_le1 : r_chart ≤ 1) (hδ_pos : 0 < δ_chart)
    {V_chart : Set (SUN N)} {Φ_inv : SUN N → (Fin (N ^ 2 - 1) → ℝ)}
    (hball_V : ∀ U : SUN N,
      TruthMines.Core.hsNormSq (((U : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1) < δ_chart ^ 2 →
        U ∈ V_chart)
    (hV_inv : ∀ U ∈ V_chart,
      (∑ a, (Φ_inv U a) ^ 2) < r_chart ^ 2 ∧
        sunExpCoord (le_trans (by decide) hN) (Φ_inv U) = U)
    (h_c4 : 72 * tileGoodCoeff N * (N : ℝ) * (n : ℝ) ^ 5 * Real.log β / β <
      (min r_chart δ_chart) ^ 2)
    (h_c6a : 96 * (n : ℝ) ^ 4 *
      ((1 / (N : ℝ)) * ((6 / β) *
        (24 * (N : ℝ) * (n : ℝ) * (6 * tileGoodCoeff N * (n : ℝ) ^ 4 * Real.log β)) ^ 2)) ≤ 1 / 4)
    {V : BoxNonTreeLink m → SUN N}
    (hgood : boxTileAction β m V ≤ (tileGoodCoeff N / 2) * (n : ℝ) ^ 4 * Real.log β) :
    let hN1 : 1 ≤ N := le_trans (by decide) hN
    (∀ e : BoxNonTreeLink m, V e ∈ V_chart) ∧
    boxExpMap hN1 hm β (boxInvChart hm β Φ_inv V) = V ∧
    (∑ i : Fin (Fintype.card (BoxNonTreeLink m)) × Fin (N ^ 2 - 1),
      (boxInvChart hm β Φ_inv V i) ^ 2) ≤
      (2 * tileGoodCoeff N + 2) * (n : ℝ) ^ 4 * Real.log β := by
  intro hN1
  have hβ_pos : 0 < β := lt_trans (Real.exp_pos 1) hβ_e
  have hlog_gt1 : 1 < Real.log β :=
    (Real.log_exp 1) ▸ Real.log_lt_log (Real.exp_pos 1) hβ_e
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let A : ℝ := tileGoodCoeff N
  have hA_pos : 0 < A := by dsimp only [A, tileGoodCoeff]; positivity
  -- Step 1: Every non-tree link satisfies hsNormSq (V e - 1) ≤ 6 * A * N * n^5 * log β / β < δ_chart^2
  have hV_dist : ∀ e : BoxNonTreeLink m,
      TruthMines.Core.hsNormSq (((V e : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
        6 * A * (N : ℝ) * (n : ℝ) ^ 5 * Real.log β / β := by
    intro e
    have htree := boxNonTree_unitary_hsNormSq_le hm hm_le
      (hs_list_le := unitary_hsNormSq_one_sub_listProd_le)
      (extendTreeOne m V) (fun e' he' => extendTreeOne_tree m V he') e.1
    rw [extendTreeOne_nonTree m V e] at htree
    have hneg_eq : TruthMines.Core.hsNormSq (((V e : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1) =
        TruthMines.Core.hsNormSq ((1 : Matrix (Fin N) (Fin N) ℂ) - (V e : Matrix (Fin N) (Fin N) ℂ)) := by
      have : ((V e : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1 =
          -((1 : Matrix (Fin N) (Fin N) ℂ) - (V e : Matrix (Fin N) (Fin N) ℂ)) := by abel
      rw [this, hsNormSq_neg]
    rw [hneg_eq]
    have hsum_plaq : (∑ p : BoxPlaquette m,
        TruthMines.Core.hsNormSq ((1 : Matrix (Fin N) (Fin N) ℂ) -
          (boxPlaquetteHolonomy m (extendTreeOne m V) p : Matrix (Fin N) (Fin N) ℂ))) =
        ((2 * (N : ℝ)) / β) * boxTileAction β m V := by
      unfold boxTileAction
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      have h1 : TruthMines.Core.hsNormSq ((1 : Matrix (Fin N) (Fin N) ℂ) -
          (boxPlaquetteHolonomy m (extendTreeOne m V) p : Matrix (Fin N) (Fin N) ℂ)) =
          TruthMines.Core.hsNormSq
            (((boxPlaquetteHolonomy m (extendTreeOne m V) p : SUN N) :
              Matrix (Fin N) (Fin N) ℂ) - 1) := by
        have : (1 : Matrix (Fin N) (Fin N) ℂ) -
            (boxPlaquetteHolonomy m (extendTreeOne m V) p : Matrix (Fin N) (Fin N) ℂ) =
            -(((boxPlaquetteHolonomy m (extendTreeOne m V) p : SUN N) :
              Matrix (Fin N) (Fin N) ℂ) - 1) := by abel
        rw [this, hsNormSq_neg]
      rw [h1, unitary_hsNormSq_sub_one_eq_two_mul_defect
        (boxPlaquetteHolonomy m (extendTreeOne m V) p).2.1]
      unfold boxPlaqDefect
      field_simp [ne_of_gt hβ_pos, ne_of_gt hNr_pos]
    rw [hsum_plaq] at htree
    calc
      TruthMines.Core.hsNormSq ((1 : Matrix (Fin N) (Fin N) ℂ) - (V e : Matrix (Fin N) (Fin N) ℂ))
          ≤ 6 * (n : ℝ) * (2 * (N : ℝ) / β * ((A / 2) * (n : ℝ) ^ 4 * Real.log β)) :=
            le_trans htree (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hgood (by positivity)) (by positivity))
      _ = 6 * A * (N : ℝ) * (n : ℝ) ^ 5 * Real.log β / β := by ring
  have hV_mem : ∀ e : BoxNonTreeLink m, V e ∈ V_chart := by
    intro e
    apply hball_V
    have h1 : 6 * A * (N : ℝ) * (n : ℝ) ^ 5 * Real.log β / β ≤
        72 * A * (N : ℝ) * (n : ℝ) ^ 5 * Real.log β / β := by
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hβ_pos)
      have : 0 ≤ A * (N : ℝ) * (n : ℝ) ^ 5 * Real.log β := by positivity
      linarith
    have hrm_le : (min r_chart δ_chart) ^ 2 ≤ δ_chart ^ 2 :=
      pow_le_pow_left₀ (le_of_lt (lt_min hr_pos hδ_pos)) (min_le_right _ _) 2
    exact lt_of_le_of_lt (le_trans (hV_dist e) h1) (lt_of_lt_of_le h_c4 hrm_le)
  let z_V := boxInvChart hm β Φ_inv V
  have hexp_zV : boxExpMap hN1 hm β z_V = V :=
    boxExpMap_boxInvChart hN1 hm hβ_pos hV_inv hV_mem
  -- Step 2: Non-circular bound on ξ_V e via normSq_le_twelve_mul_hsNormSq_sunExpCoord_sub_one!
  let ξ_V : BoxLink m → Fin (N ^ 2 - 1) → ℝ := fun e a =>
    extendNonTree m (boxOrthonormalToNonTreeEquiv hm (fun k => z_V (k, a))) e
  have hξV_le : ∀ e : BoxLink m,
      (∑ a : Fin (N ^ 2 - 1), (ξ_V e a) ^ 2) ≤ 72 * A * (n : ℝ) ^ 5 * Real.log β := by
    intro e
    by_cases he : isBoxTreeLink e
    · have h0 : ∀ a, ξ_V e a = 0 := fun a => extendNonTree_tree _ he
      simp only [h0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
      positivity
    · let e_nt : BoxNonTreeLink m := ⟨e, he⟩
      have hnt : ∀ a, ξ_V e a = (Real.sqrt ((N : ℝ) / β))⁻¹ * Φ_inv (V e_nt) a := by
        intro a
        dsimp only [ξ_V, z_V, boxInvChart]
        rw [extendNonTree_nonTree _ e_nt]
        have hsm : (fun k => (Real.sqrt ((N : ℝ) / β))⁻¹ *
            (boxOrthonormalToNonTreeEquiv hm).symm (fun e' => Φ_inv (V e') a) k) =
            (Real.sqrt ((N : ℝ) / β))⁻¹ •
              (boxOrthonormalToNonTreeEquiv hm).symm (fun e' => Φ_inv (V e') a) := rfl
        rw [hsm, map_smul, LinearEquiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul]
      simp_rw [hnt, mul_pow, ← Finset.mul_sum]
      have hΦ_lt : (∑ a, (Φ_inv (V e_nt) a) ^ 2) ≤ 1 :=
        le_trans (le_of_lt (hV_inv (V e_nt) (hV_mem e_nt)).1)
          (by nlinarith [hr_pos, hr_le1])
      have h12 := normSq_le_twelve_mul_hsNormSq_sunExpCoord_sub_one hN1 hΦ_lt
      rw [(hV_inv (V e_nt) (hV_mem e_nt)).2] at h12
      have hinv_sq : ((Real.sqrt ((N : ℝ) / β))⁻¹) ^ 2 = β / (N : ℝ) := by
        rw [inv_pow, Real.sq_sqrt (by positivity), inv_div]
      rw [hinv_sq]
      calc
        (β / (N : ℝ)) * (∑ a, (Φ_inv (V e_nt) a) ^ 2)
            ≤ (β / (N : ℝ)) * (12 * (6 * A * (N : ℝ) * (n : ℝ) ^ 5 * Real.log β / β)) :=
              mul_le_mul_of_nonneg_left
                (le_trans h12 (mul_le_mul_of_nonneg_left (hV_dist e_nt) (by norm_num)))
                (by positivity)
        _ = 72 * A * (n : ℝ) ^ 5 * Real.log β := by
              field_simp [ne_of_gt hβ_pos, ne_of_gt hNr_pos]; ring
  -- Step 3: Plaquette linearization error using hξV_le directly (≤ 4 * M_p per plaquette!)
  have hplaq_zV : ∀ p : BoxPlaquette m,
      TruthMines.Core.hsNormSq (boxPlaqScaledMat β m V p - boxLinearPlaqMat hm p z_V) ≤
        (6 / β) * (4 * (N : ℝ) * (72 * A * (n : ℝ) ^ 5 * Real.log β)) ^ 2 := by
    intro p
    rw [← hexp_zV]
    -- Re-run the 4-link bound directly with hξV_le!
    let XMat : BoxLink m → Matrix (Fin N) (Fin N) ℂ :=
      fun e => ((Real.sqrt (N : ℝ) : ℝ) : ℂ) • suAlgOfCoord N (ξ_V e)
    have hXH : ∀ e : BoxLink m, (XMat e).IsHermitian := fun e => by
      dsimp only [XMat]
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        (suAlgOfCoord_isHermitian N (ξ_V e)).eq]
    have hX_norm : ∀ e : BoxLink m,
        TruthMines.Core.hsNormSq (XMat e) ≤ (N : ℝ) * (72 * A * (n : ℝ) ^ 5 * Real.log β) := by
      intro e
      dsimp only [XMat]
      rw [TruthMines.Core.hsNormSq_smul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (le_of_lt hNr_pos),
        hsNormSq_suAlgOfCoord hN1]
      exact mul_le_mul_of_nonneg_left (hξV_le e) (le_of_lt hNr_pos)
    have hU_link : ∀ e : BoxLink m,
        ((extendTreeOne m (boxExpMap hN1 hm β z_V) e : SUN N) : Matrix (Fin N) (Fin N) ℂ) =
          TruthMines.Core.unitaryExp (XMat e) (1 / Real.sqrt β) := by
      intro e
      by_cases he : isBoxTreeLink e
      · rw [extendTreeOne_tree m _ he]
        have hξ0 : ξ_V e = 0 := by ext a; exact extendNonTree_tree _ he
        dsimp only [XMat]; rw [hξ0, suAlgOfCoord_zero, smul_zero]
        simp [TruthMines.Core.unitaryExp, NormedSpace.exp_zero]
      · let e_nt : BoxNonTreeLink m := ⟨e, he⟩
        rw [extendTreeOne_nonTree m _ e_nt]
        have hξ_eq : ξ_V e = fun a => boxOrthonormalToNonTreeEquiv hm (fun k => z_V (k, a)) e_nt := by
          ext a; exact extendNonTree_nonTree _ e_nt
        dsimp only [XMat]; rw [hξ_eq]
        exact sunExpScaled_val_eq_unitaryExp hN1 hβ_pos _
    let e₁ := boxPlaquetteLink1 p
    let e₂ := boxPlaquetteLink2 p
    let e₃ := boxPlaquetteLink3 p
    let e₄ := boxPlaquetteLink4 p
    have hUp_eq : ((boxPlaquetteHolonomy m (extendTreeOne m (boxExpMap hN1 hm β z_V)) p : SUN N) :
        Matrix (Fin N) (Fin N) ℂ) =
        TruthMines.Core.unitaryExp (XMat e₁) (1 / Real.sqrt β) *
          TruthMines.Core.unitaryExp (XMat e₂) (1 / Real.sqrt β) *
          TruthMines.Core.unitaryExp (-XMat e₃) (1 / Real.sqrt β) *
          TruthMines.Core.unitaryExp (-XMat e₄) (1 / Real.sqrt β) := by
      unfold boxPlaquetteHolonomy; push_cast
      have hinv : ∀ e : BoxLink m,
          (((extendTreeOne m (boxExpMap hN1 hm β z_V) e)⁻¹ : SUN N) : Matrix (Fin N) (Fin N) ℂ) =
            TruthMines.Core.unitaryExp (-XMat e) (1 / Real.sqrt β) := fun e => by
        change star (((extendTreeOne m (boxExpMap hN1 hm β z_V) e : SUN N) :
          Matrix (Fin N) (Fin N) ℂ)) = _
        rw [hU_link e, Matrix.star_eq_conjTranspose,
          TruthMines.Core.unitaryExp_conjTranspose (hXH e)]
        unfold TruthMines.Core.unitaryExp; congr 1; simp [smul_neg]
      rw [hU_link e₁, hU_link e₂, hinv e₃, hinv e₄]
    have hG_eq : boxLinearPlaqMat hm p z_V =
        Complex.I • (XMat e₁ + XMat e₂ - XMat e₃ - XMat e₄) := by
      unfold boxLinearPlaqMat suLinearPlaquetteMap; dsimp only [XMat]
      rw [← smul_add, ← smul_sub, ← smul_sub,
        ← suAlgOfCoord_add, ← suAlgOfCoord_sub, ← suAlgOfCoord_sub]
      refine congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => Complex.I • M)
        (congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => ((Real.sqrt (N : ℝ) : ℝ) : ℂ) • M)
          (congrArg (suAlgOfCoord N) ?_))
      ext a; dsimp only [colorGaussianVec, ξ_V, Pi.add_apply, Pi.sub_apply]
      have hcob := boxCoboundary_boxOrthonormalToNonTreeEquiv hm (fun k => z_V (k, a)) p
      unfold boxCoboundary at hcob; dsimp only [e₁, e₂, e₃, e₄]; rw [hcob]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hfour := hsNormSq_rescaled_fourExp_plaquette_sub_linear_le
      (hXH e₁) (hXH e₂) (hXH e₃) (hXH e₄) hβ_pos
    unfold boxPlaqScaledMat; rw [hUp_eq, hG_eq]
    refine le_trans hfour (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hsum4 : TruthMines.Core.hsNormSq (XMat e₁) + TruthMines.Core.hsNormSq (XMat e₂) +
        TruthMines.Core.hsNormSq (XMat e₃) + TruthMines.Core.hsNormSq (XMat e₄) ≤
        4 * (N : ℝ) * (72 * A * (n : ℝ) ^ 5 * Real.log β) := by
      linarith [hX_norm e₁, hX_norm e₂, hX_norm e₃, hX_norm e₄]
    have hsum_nn : 0 ≤ TruthMines.Core.hsNormSq (XMat e₁) + TruthMines.Core.hsNormSq (XMat e₂) +
        TruthMines.Core.hsNormSq (XMat e₃) + TruthMines.Core.hsNormSq (XMat e₄) := by
      positivity [TruthMines.Core.hsNormSq_nonneg (XMat e₁),
        TruthMines.Core.hsNormSq_nonneg (XMat e₂),
        TruthMines.Core.hsNormSq_nonneg (XMat e₃),
        TruthMines.Core.hsNormSq_nonneg (XMat e₄)]
    exact pow_le_pow_left₀ hsum_nn hsum4 2
  -- Step 4: Deduce ∑ i, (z_V i)^2 ≤ (2 * A + 2) * n^4 * log β
  have hzV_norm : (∑ i, (z_V i) ^ 2) ≤ (2 * A + 2) * (n : ℝ) ^ 4 * Real.log β := by
    rw [← sum_hsNormSq_boxLinearPlaqMat hN1 hm z_V]
    have hpt : ∀ p : BoxPlaquette m,
        (1 / (N : ℝ)) * TruthMines.Core.hsNormSq (boxLinearPlaqMat hm p z_V) ≤
          4 * boxPlaqDefect β (boxPlaquetteHolonomy m (extendTreeOne m V) p) +
            2 * ((1 / (N : ℝ)) *
              ((6 / β) * (4 * (N : ℝ) * (72 * A * (n : ℝ) ^ 5 * Real.log β)) ^ 2)) := by
      intro p
      let u_p := boxPlaqScaledMat β m V p
      let g_p := boxLinearPlaqMat hm p z_V
      have hsplit : g_p = u_p + (-(u_p - g_p)) := by dsimp only [u_p, g_p]; abel
      have h2 := hsNormSq_add_le_two_mul u_p (-(u_p - g_p))
      rw [← hsplit, hsNormSq_neg] at h2
      have hdef := boxPlaqDefect_eq_hsNormSq hN1 (le_of_lt hβ_pos) m V p
      have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
      have herr := mul_le_mul_of_nonneg_left (hplaq_zV p) (by positivity : (0 : ℝ) ≤ 2 * (1 / (N : ℝ)))
      have hu_eq : (1 / (N : ℝ)) * (2 * TruthMines.Core.hsNormSq u_p) =
          4 * boxPlaqDefect β (boxPlaquetteHolonomy m (extendTreeOne m V) p) := by
        rw [hdef]; dsimp only [u_p]; ring
      linarith
    have hcard_p : (Fintype.card (BoxPlaquette m) : ℝ) ≤ 96 * (n : ℝ) ^ 4 := by
      exact_mod_cast card_boxPlaquette_le hm_le
    have hrem_le1 : (Fintype.card (BoxPlaquette m) : ℝ) *
        (2 * ((1 / (N : ℝ)) *
          ((6 / β) * (4 * (N : ℝ) * (72 * A * (n : ℝ) ^ 5 * Real.log β)) ^ 2))) ≤ 2 := by
      have halg : 2 * ((1 / (N : ℝ)) *
          ((6 / β) * (4 * (N : ℝ) * (72 * A * (n : ℝ) ^ 5 * Real.log β)) ^ 2)) =
          8 * ((1 / (N : ℝ)) * ((6 / β) *
            (24 * (N : ℝ) * (n : ℝ) * (6 * A * (n : ℝ) ^ 4 * Real.log β)) ^ 2)) := by
        ring
      rw [halg]
      calc
        (Fintype.card (BoxPlaquette m) : ℝ) *
            (8 * ((1 / (N : ℝ)) * ((6 / β) *
              (24 * (N : ℝ) * (n : ℝ) * (6 * A * (n : ℝ) ^ 4 * Real.log β)) ^ 2)))
            ≤ (96 * (n : ℝ) ^ 4) *
                (8 * ((1 / (N : ℝ)) * ((6 / β) *
                  (24 * (N : ℝ) * (n : ℝ) * (6 * A * (n : ℝ) ^ 4 * Real.log β)) ^ 2))) :=
              mul_le_mul_of_nonneg_right hcard_p (by positivity)
        _ = 8 * (96 * (n : ℝ) ^ 4 *
              ((1 / (N : ℝ)) * ((6 / β) *
                (24 * (N : ℝ) * (n : ℝ) * (6 * A * (n : ℝ) ^ 4 * Real.log β)) ^ 2))) := by ring
        _ ≤ 8 * (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left h_c6a (by norm_num)
        _ = 2 := by norm_num
    have h2_le_n4 : (2 : ℝ) ≤ 2 * (n : ℝ) ^ 4 * Real.log β := by
      have hn4_1 : (1 : ℝ) ≤ (n : ℝ) ^ 4 := by
        have : 1 ≤ n ^ 4 := Nat.one_le_pow 4 n (by omega)
        exact_mod_cast this
      nlinarith
    calc
      (∑ p : BoxPlaquette m,
          (1 / (N : ℝ)) * TruthMines.Core.hsNormSq (boxLinearPlaqMat hm p z_V))
          ≤ ∑ p : BoxPlaquette m,
              (4 * boxPlaqDefect β (boxPlaquetteHolonomy m (extendTreeOne m V) p) +
                2 * ((1 / (N : ℝ)) *
                  ((6 / β) * (4 * (N : ℝ) * (72 * A * (n : ℝ) ^ 5 * Real.log β)) ^ 2))) :=
            Finset.sum_le_sum fun p _ => hpt p
      _ = 4 * boxTileAction β m V +
            (Fintype.card (BoxPlaquette m) : ℝ) *
              (2 * ((1 / (N : ℝ)) *
                ((6 / β) * (4 * (N : ℝ) * (72 * A * (n : ℝ) ^ 5 * Real.log β)) ^ 2))) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              nsmul_eq_mul]
            rfl
      _ ≤ 4 * ((A / 2) * (n : ℝ) ^ 4 * Real.log β) + 2 :=
            add_le_add (mul_le_mul_of_nonneg_left hgood (by norm_num)) hrem_le1
      _ ≤ (2 * A + 2) * (n : ℝ) ^ 4 * Real.log β := by linarith
  exact ⟨hV_mem, hexp_zV, hzV_norm⟩

/-! ## Section 2b: Single-Tile Partition Ratio, Bad-Tail Control, and Gaussian `L²` Coupling -/

theorem boxTilePartFn_pos (N : ℕ) (m : Fin 4 → ℕ) (β : ℝ) :
    0 < boxTilePartFn N m β := by
  obtain ⟨C, hC⟩ :=
    isCompact_univ.exists_bound_of_continuousOn (continuous_boxTileAction (N := N) β m).continuousOn
  have hc_pos : 0 < Real.exp (-C) := Real.exp_pos (-C)
  have hbound : ∀ V : BoxNonTreeLink m → SUN N,
      Real.exp (-C) ≤ Real.exp (-boxTileAction β m V) := fun V => by
    apply Real.exp_le_exp.mpr
    have hV : |boxTileAction β m V| ≤ C := by
      simpa [Real.norm_eq_abs] using hC V (Set.mem_univ V)
    linarith [(abs_le.mp hV).2]
  have hint : Integrable (fun V : BoxNonTreeLink m → SUN N =>
      Real.exp (-boxTileAction β m V)) (boxTileHaar N m) :=
    (Real.continuous_exp.comp (continuous_boxTileAction β m).neg).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hc_int : (∫ _V : BoxNonTreeLink m → SUN N, Real.exp (-C) ∂(boxTileHaar N m)) =
      Real.exp (-C) := by
    simp [Measure.real, measure_univ]
  refine lt_of_lt_of_le hc_pos ?_
  rw [← hc_int]
  unfold boxTilePartFn
  exact integral_mono (integrable_const _) hint hbound

/-- Normalized Boltzmann density on `BoxNonTreeLink m → SU(N)`. -/
noncomputable def boxTileBoltzmannDensity (N : ℕ) (m : Fin 4 → ℕ) (β : ℝ)
    (V : BoxNonTreeLink m → SUN N) : ℝ :=
  Real.exp (-boxTileAction β m V) / boxTilePartFn N m β

/-- Single-tile tree-gauged Boltzmann probability measure on `BoxNonTreeLink m → SU(N)`. -/
noncomputable def boxTileProbMeasure (N : ℕ) (m : Fin 4 → ℕ) (β : ℝ) :
    Measure (BoxNonTreeLink m → SUN N) :=
  (boxTileHaar N m).withDensity (fun V => ENNReal.ofReal (boxTileBoltzmannDensity N m β V))

theorem integral_boxTileProbMeasure (N : ℕ) (m : Fin 4 → ℕ) (β : ℝ)
    (F : (BoxNonTreeLink m → SUN N) → ℝ) :
    (∫ V, F V ∂(boxTileProbMeasure N m β)) =
      (∫ V, F V * Real.exp (-boxTileAction β m V) ∂(boxTileHaar N m)) /
        boxTilePartFn N m β := by
  unfold boxTileProbMeasure boxTileBoltzmannDensity
  have hZ : 0 < boxTilePartFn N m β := boxTilePartFn_pos N m β
  have hcont : Continuous (fun V : BoxNonTreeLink m → SUN N =>
      Real.exp (-boxTileAction β m V) / boxTilePartFn N m β) :=
    (Real.continuous_exp.comp (continuous_boxTileAction β m).neg).div_const _
  have hnn : ∀ V : BoxNonTreeLink m → SUN N,
      0 ≤ Real.exp (-boxTileAction β m V) / boxTilePartFn N m β :=
    fun V => div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hZ)
  have hmeas : AEMeasurable (fun V =>
      ENNReal.ofReal (Real.exp (-boxTileAction β m V) / boxTilePartFn N m β))
      (boxTileHaar N m) :=
    (ENNReal.continuous_ofReal.comp hcont).aemeasurable
  have hlt : ∀ᵐ V ∂(boxTileHaar N m),
      ENNReal.ofReal (Real.exp (-boxTileAction β m V) / boxTilePartFn N m β) < ∞ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul₀ hmeas hlt]
  simp_rw [ENNReal.toReal_ofReal (hnn _), smul_eq_mul]
  calc
    (∫ V, (Real.exp (-boxTileAction β m V) / boxTilePartFn N m β) * F V ∂(boxTileHaar N m))
        = ∫ V, (F V * Real.exp (-boxTileAction β m V)) / boxTilePartFn N m β
            ∂(boxTileHaar N m) :=
          integral_congr_ae (Eventually.of_forall fun V => by ring)
    _ = (∫ V, F V * Real.exp (-boxTileAction β m V) ∂(boxTileHaar N m)) /
          boxTilePartFn N m β :=
          integral_div (boxTilePartFn N m β) _

instance instIsProbabilityMeasureBoxTileProbMeasure (N : ℕ) (m : Fin 4 → ℕ) (β : ℝ) :
    IsProbabilityMeasure (boxTileProbMeasure N m β) := by
  constructor
  have h1 := integral_boxTileProbMeasure N m β (fun _ => (1 : ℝ))
  simp only [integral_const, Measure.real, smul_eq_mul, mul_one, one_mul] at h1
  have hZ : boxTilePartFn N m β ≠ 0 := ne_of_gt (boxTilePartFn_pos N m β)
  rw [show (∫ V : BoxNonTreeLink m → SUN N,
      Real.exp (-boxTileAction β m V) ∂(boxTileHaar N m)) = boxTilePartFn N m β from rfl,
    div_self hZ] at h1
  have hfin : (boxTileProbMeasure N m β) Set.univ ≠ ∞ := by
    unfold boxTileProbMeasure boxTileBoltzmannDensity
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hcont : Continuous (fun V : BoxNonTreeLink m → SUN N =>
        Real.exp (-boxTileAction β m V) / boxTilePartFn N m β) :=
      (Real.continuous_exp.comp (continuous_boxTileAction β m).neg).div_const _
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
    refine ne_of_lt (lt_of_le_of_lt
      (b := ∫⁻ _V : BoxNonTreeLink m → SUN N, ENNReal.ofReal C ∂(boxTileHaar N m))
      (lintegral_mono fun V => ENNReal.ofReal_le_ofReal
        ((Real.le_norm_self _).trans (hC V (Set.mem_univ V))))
      (by simp))
  exact (ENNReal.toReal_eq_one_iff ((boxTileProbMeasure N m β) Set.univ)).mp h1

theorem self_sub_one_le_mul_log {u : ℝ} (hu : 0 ≤ u) :
    u - 1 ≤ u * Real.log u := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp
  · have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hu_pos)
    rw [Real.log_inv] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hu_pos)
    have hinv : u * (u⁻¹ - 1) = 1 - u := by field_simp [ne_of_gt hu_pos]
    linarith

private theorem abs_mul_log_le_of_bounds {u M : ℝ} (hu : 0 ≤ u) (huM : u ≤ M) (hM1 : 1 ≤ M) :
    |u * Real.log u| ≤ M * Real.log M + 1 := by
  have hM_nn : 0 ≤ M * Real.log M :=
    mul_nonneg (by linarith) (Real.log_nonneg hM1)
  rcases le_or_gt u 1 with hu1 | hu1
  · have hlow : u - 1 ≤ u * Real.log u := self_sub_one_le_mul_log hu
    have hhi : u * Real.log u ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hu (Real.log_nonpos hu hu1)
    rw [abs_of_nonpos hhi]
    linarith
  · have hnn : 0 ≤ u * Real.log u :=
      mul_nonneg hu (Real.log_nonneg (le_of_lt hu1))
    rw [abs_of_nonneg hnn]
    have hlog_le : Real.log u ≤ Real.log M :=
      Real.log_le_log (lt_trans zero_lt_one hu1) huM
    have hmul_le : u * Real.log u ≤ M * Real.log M :=
      mul_le_mul huM hlog_le (Real.log_nonneg (le_of_lt hu1)) (by linarith)
    linarith

theorem integrable_mul_log_of_bounded {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    {M : ℝ} (hM1 : 1 ≤ M) (hf_bd : ∀ x, f x ≤ M) :
    Integrable (fun x => f x * Real.log (f x)) μ := by
  refine Integrable.of_bound
    (hf_meas.mul (Real.measurable_log.comp hf_meas)).aestronglyMeasurable
    (M * Real.log M + 1) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact abs_mul_log_le_of_bounds (hf_nn x) (hf_bd x) hM1

private theorem mul_le_mul_log_sub_add_exp_local {u : ℝ} (hu : 0 ≤ u) (v : ℝ) :
    u * v ≤ u * Real.log u - u + Real.exp v := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp [le_of_lt (Real.exp_pos v)]
  · have ht_pos : 0 < Real.exp v / u := div_pos (Real.exp_pos v) hu_pos
    have hlog := Real.log_le_sub_one_of_pos ht_pos
    rw [Real.log_div (ne_of_gt (Real.exp_pos v)) (ne_of_gt hu_pos), Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hu_pos)
    have hsimp : u * (Real.exp v / u - 1) = Real.exp v - u := by field_simp [ne_of_gt hu_pos]
    linarith

private theorem stdNormalPi_integral_sum_sq (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Integrable (fun z : ι → ℝ => ∑ i : ι, (z i) ^ 2) (stdNormalPi ι) ∧
      (∫ z, (∑ i : ι, (z i) ^ 2) ∂(stdNormalPi ι)) = (Fintype.card ι : ℝ) := by
  have hint_each : ∀ i : ι,
      Integrable (fun z : ι → ℝ => (z i) ^ 2) (stdNormalPi ι) ∧
        (∫ z, (z i) ^ 2 ∂(stdNormalPi ι)) = 1 := by
    intro i
    have heq : (fun z : ι → ℝ => (z i) ^ 2) =
        (fun z => (∑ j : ι, (if j = i then (1 : ℝ) else 0) * z j) ^ 2) := by
      ext z; congr 1
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro h; exact (h (Finset.mem_univ i)).elim
    rw [heq]
    refine ⟨integrable_linearComb_pow _ 2, ?_⟩
    rw [integral_linearComb_pow_two, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro h; exact (h (Finset.mem_univ i)).elim
  refine ⟨integrable_finsetSum Finset.univ fun i _ => (hint_each i).1, ?_⟩
  rw [integral_finsetSum Finset.univ fun i _ => (hint_each i).1]
  simp_rw [(hint_each _).2]
  simp

private theorem hsNormSq_mul_unitary_local {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    {U : Matrix (Fin N) (Fin N) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    TruthMines.Core.hsNormSq (A * U) = TruthMines.Core.hsNormSq A := by
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hre : ∀ M : Matrix (Fin N) (Fin N) ℂ,
      TruthMines.Core.hsNormSq M = (TruthMines.Core.hsInner M M).re := fun M => by
    have h := congrArg Complex.re (TruthMines.Core.hsInner_self_eq_hsNormSq M)
    simpa using h.symm
  rw [hre (A * U), hre A]
  unfold TruthMines.Core.hsInner
  rw [Matrix.conjTranspose_mul]
  have hcyc : ((Uᴴ * Aᴴ) * (A * U)).trace = (Aᴴ * A * (U * Uᴴ)).trace := by
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm Uᴴ]
    simp [Matrix.mul_assoc]
  rw [hcyc, hUU, Matrix.mul_one]

/-- Four-link unitary holonomy defect bound when each of the 4 constituent `SU(N)` links lies
within Hilbert–Schmidt squared distance `ρ_sq` of `1`:
`hsNormSq (U₁ * U₂ * U₃⁻¹ * U₄⁻¹ - 1) ≤ 16 * ρ_sq`. -/
theorem hsNormSq_fourLink_holonomy_sub_one_le {N : ℕ}
    {U₁ U₂ U₃ U₄ : SUN N} {ρ_sq : ℝ}
    (h1 : TruthMines.Core.hsNormSq (((U₁ : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ ρ_sq)
    (h2 : TruthMines.Core.hsNormSq (((U₂ : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ ρ_sq)
    (h3 : TruthMines.Core.hsNormSq (((U₃ : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ ρ_sq)
    (h4 : TruthMines.Core.hsNormSq (((U₄ : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ ρ_sq) :
    TruthMines.Core.hsNormSq
      ((((U₁ * U₂ * U₃⁻¹ * U₄⁻¹ : SUN N) : Matrix (Fin N) (Fin N) ℂ)) - 1) ≤ 16 * ρ_sq := by
  have hU_mem : ∀ U : SUN N, ((U : SUN N) : Matrix (Fin N) (Fin N) ℂ) ∈
      Matrix.unitaryGroup (Fin N) ℂ :=
    fun U => (Matrix.mem_specialUnitaryGroup_iff.mp U.2).1
  have h_inv_dist : ∀ U : SUN N,
      TruthMines.Core.hsNormSq ((1 : Matrix (Fin N) (Fin N) ℂ) -
        (((U⁻¹ : SUN N) : Matrix (Fin N) (Fin N) ℂ))) =
        TruthMines.Core.hsNormSq (((U : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1) := by
    intro U
    have hmul : (1 : Matrix (Fin N) (Fin N) ℂ) - (((U⁻¹ : SUN N) : Matrix (Fin N) (Fin N) ℂ)) =
        (((U : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1) *
          (((U⁻¹ : SUN N) : Matrix (Fin N) (Fin N) ℂ)) := by
      rw [Matrix.sub_mul, Matrix.one_mul]
      have hUU : ((U : SUN N) : Matrix (Fin N) (Fin N) ℂ) *
          (((U⁻¹ : SUN N) : Matrix (Fin N) (Fin N) ℂ)) = 1 :=
        congrArg Subtype.val (mul_inv_cancel U)
      rw [hUU]
    rw [hmul]
    exact hsNormSq_mul_unitary_local _ (hU_mem U⁻¹)
  have h_rev : ∀ A : Matrix (Fin N) (Fin N) ℂ,
      TruthMines.Core.hsNormSq (1 - A) = TruthMines.Core.hsNormSq (A - 1) := fun A => by
    have : (1 : Matrix (Fin N) (Fin N) ℂ) - A = -(A - 1) := by abel
    rw [this, hsNormSq_neg]
  let L : List (Matrix (Fin N) (Fin N) ℂ) :=
    [((U₁ : SUN N) : Matrix (Fin N) (Fin N) ℂ),
     ((U₂ : SUN N) : Matrix (Fin N) (Fin N) ℂ),
     (((U₃⁻¹ : SUN N) : Matrix (Fin N) (Fin N) ℂ)),
     (((U₄⁻¹ : SUN N) : Matrix (Fin N) (Fin N) ℂ))]
  have hL_U : ∀ M ∈ L, M ∈ Matrix.unitaryGroup (Fin N) ℂ := by
    intro M hM
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hM
    rcases hM with rfl | rfl | rfl | rfl
    · exact hU_mem U₁
    · exact hU_mem U₂
    · exact hU_mem U₃⁻¹
    · exact hU_mem U₄⁻¹
  have hprod_eq : L.prod = (((U₁ * U₂ * U₃⁻¹ * U₄⁻¹ : SUN N) : Matrix (Fin N) (Fin N) ℂ)) := by
    simp only [L, List.prod_cons, List.prod_nil, mul_one]
    push_cast
    simp [mul_assoc]
  have hlist := unitary_hsNormSq_one_sub_listProd_le L hL_U
  rw [hprod_eq, h_rev] at hlist
  simp only [L, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.cast_ofNat,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hlist
  rw [h_rev ((U₁ : SUN N) : Matrix (Fin N) (Fin N) ℂ),
      h_rev ((U₂ : SUN N) : Matrix (Fin N) (Fin N) ℂ),
      h_inv_dist U₃, h_inv_dist U₄] at hlist
  linarith

private theorem boxTileSurfPartFn_coarse_ge
    {N : ℕ} (hN : 2 ≤ N)
    {m : Fin 4 → ℕ} {n : ℕ} (hm_le : ∀ ν, m ν ≤ 2 * n)
    {β : ℝ} (hβ_e : Real.exp 1 < β)
    (h_tiny : Real.exp (-(((N ^ 2 - 1 : ℕ) : ℝ) * Real.log β)) ≤
      (sunHaar N).real {U : SUN N |
        TruthMines.Core.hsNormSq (((U : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ 1 / (16 * β)}) :
    Real.exp (-((64 * ((N ^ 2 - 1 : ℕ) : ℝ) + 48) * (n : ℝ) ^ 4 * Real.log β)) ≤
      boxTileSurfPartFn N m β := by
  let D : ℕ := N ^ 2 - 1
  have hN1 : 1 ≤ N := le_trans (by decide) hN
  have hNr_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hβ_pos : 0 < β := lt_trans (Real.exp_pos 1) hβ_e
  have hlog_gt1 : 1 < Real.log β := (Real.log_exp 1) ▸ Real.log_lt_log (Real.exp_pos 1) hβ_e
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let K : ℕ := Fintype.card (BoxNonTreeLink m)
  have hKr_le : (K : ℝ) ≤ 64 * (n : ℝ) ^ 4 := by
    exact_mod_cast le_trans (Fintype.card_subtype_le _) (card_boxLink_le hm_le)
  have hexp_int : Integrable (fun V : BoxNonTreeLink m → SUN N =>
      Real.exp (-boxTileAction β m V)) (boxTileHaar N m) :=
    (Real.continuous_exp.comp (continuous_boxTileAction β m).neg).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let ρ_t : ℝ := 1 / (4 * Real.sqrt β)
  have hρt_sq : ρ_t ^ 2 = 1 / (16 * β) := by
    dsimp only [ρ_t]
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (le_of_lt hβ_pos)]
    ring
  let B_tiny : Set (BoxNonTreeLink m → SUN N) :=
    {V | ∀ e : BoxNonTreeLink m,
      TruthMines.Core.hsNormSq (((V e : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ ρ_t ^ 2}
  have hBt_sub : B_tiny ⊆ boxSurfSet N m β := by
    intro V hV e
    refine le_trans (hV e.1) ?_
    rw [hρt_sq]
    exact div_le_div_of_nonneg_left (by norm_num) hβ_pos (by linarith)
  have hBt_act : ∀ V ∈ B_tiny,
      boxTileAction β m V ≤ 48 * (n : ℝ) ^ 4 * Real.log β := by
    intro V hV
    have hlink_le : ∀ e : BoxLink m,
        TruthMines.Core.hsNormSq
          ((((extendTreeOne m V e : SUN N) : Matrix (Fin N) (Fin N) ℂ)) - 1) ≤ 1 / (16 * β) := by
      intro e
      by_cases htr : isBoxTreeLink e
      · rw [extendTreeOne_tree m V htr]
        have h0 : (((1 : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1) = 0 := sub_self _
        rw [h0]; unfold TruthMines.Core.hsNormSq; simp; positivity
      · have hnt := extendTreeOne_nonTree m V ⟨e, htr⟩
        dsimp only at hnt
        rw [hnt, ← hρt_sq]
        exact hV ⟨e, htr⟩
    have hplaq_le : ∀ p : BoxPlaquette m,
        boxPlaqDefect β (boxPlaquetteHolonomy m (extendTreeOne m V) p) ≤ 1 / 2 := by
      intro p
      have hhol : TruthMines.Core.hsNormSq
          (((boxPlaquetteHolonomy m (extendTreeOne m V) p : SUN N) :
            Matrix (Fin N) (Fin N) ℂ) - 1) ≤ 16 * (1 / (16 * β)) :=
        hsNormSq_fourLink_holonomy_sub_one_le
          (hlink_le (boxPlaquetteLink1 p)) (hlink_le (boxPlaquetteLink2 p))
          (hlink_le (boxPlaquetteLink3 p)) (hlink_le (boxPlaquetteLink4 p))
      have hdef := boxPlaqDefect_eq_hsNormSq hN1 (le_of_lt hβ_pos) m V p
      unfold boxPlaqScaledMat at hdef
      rw [TruthMines.Core.hsNormSq_smul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg β), Real.sq_sqrt (le_of_lt hβ_pos)] at hdef
      rw [hdef, ← mul_assoc]
      have h16 : (16 : ℝ) * (1 / (16 * β)) = 1 / β := by field_simp [ne_of_gt hβ_pos]
      rw [h16] at hhol
      have hmul := mul_le_mul_of_nonneg_left hhol
        (by positivity : (0 : ℝ) ≤ (1 / (2 * (N : ℝ))) * β)
      have hcancel : (1 / (2 * (N : ℝ))) * β * (1 / β) = 1 / (2 * (N : ℝ)) := by
        field_simp [ne_of_gt hβ_pos, ne_of_gt hNr_pos]
      rw [hcancel] at hmul
      have h2N : (1 : ℝ) / (2 * (N : ℝ)) ≤ 1 / 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      exact le_trans hmul h2N
    have hcard_p : (Fintype.card (BoxPlaquette m) : ℝ) ≤ 96 * (n : ℝ) ^ 4 := by
      exact_mod_cast card_boxPlaquette_le hm_le
    calc
      boxTileAction β m V
          ≤ ∑ _p : BoxPlaquette m, (1 / 2 : ℝ) := Finset.sum_le_sum fun p _ => hplaq_le p
      _ = (Fintype.card (BoxPlaquette m) : ℝ) * (1 / 2 : ℝ) := by simp
      _ ≤ (96 * (n : ℝ) ^ 4) * (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right hcard_p (by norm_num)
      _ = 48 * (n : ℝ) ^ 4 * 1 := by ring
      _ ≤ 48 * (n : ℝ) ^ 4 * Real.log β :=
            mul_le_mul_of_nonneg_left (le_of_lt hlog_gt1) (by positivity)
  have hBt_meas_ge :
      ENNReal.ofReal ((Real.exp (-((D : ℝ) * Real.log β))) ^ K) ≤
        (boxTileHaar N m) B_tiny := by
    refine pi_sunHaar_ball_ge (le_of_lt (Real.exp_pos _)) ?_
    rwa [hρt_sq]
  have hpow_ge : Real.exp (-(64 * (D : ℝ) * (n : ℝ) ^ 4 * Real.log β)) ≤
      (Real.exp (-((D : ℝ) * Real.log β))) ^ K := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have : (K : ℝ) * ((D : ℝ) * Real.log β) ≤
        (64 * (n : ℝ) ^ 4) * ((D : ℝ) * Real.log β) :=
      mul_le_mul_of_nonneg_right hKr_le (by positivity)
    linarith
  have hBt_real_ge :
      Real.exp (-(64 * (D : ℝ) * (n : ℝ) ^ 4 * Real.log β)) ≤
        ((boxTileHaar N m) B_tiny).toReal := by
    have h1 := le_trans (ENNReal.ofReal_le_ofReal hpow_ge) hBt_meas_ge
    have h2 := ENNReal.toReal_mono (measure_ne_top _ _) h1
    rwa [ENNReal.toReal_ofReal (le_of_lt (Real.exp_pos _))] at h2
  have hBt_m : MeasurableSet B_tiny := by
    have h1 : B_tiny = ⋂ e : BoxNonTreeLink m,
        (fun V : BoxNonTreeLink m → SUN N => V e) ⁻¹'
          {U : SUN N |
            TruthMines.Core.hsNormSq (((U : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ ρ_t ^ 2} := by
      ext V; simp only [B_tiny, Set.mem_iInter, Set.mem_preimage]; rfl
    rw [h1]
    refine MeasurableSet.iInter fun e => ?_
    have hhs_c : Continuous (fun U : SUN N =>
        TruthMines.Core.hsNormSq (((U : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1)) := by
      unfold TruthMines.Core.hsNormSq
      refine continuous_finsetSum Finset.univ fun i _ =>
        continuous_finsetSum Finset.univ fun j _ => ?_
      have hij : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M i j) :=
        (continuous_apply j).comp (continuous_apply i)
      exact (continuous_norm.comp
        ((hij.comp continuous_subtype_val).sub continuous_const)).pow 2
    exact (isClosed_le hhs_c continuous_const).measurableSet.preimage (measurable_pi_apply e)
  have hBt_sub_int :
      ((boxTileHaar N m) B_tiny).toReal *
        Real.exp (-(48 * (n : ℝ) ^ 4 * Real.log β)) ≤ boxTileSurfPartFn N m β := by
    have hconst_eq :
        (∫ _V in B_tiny, Real.exp (-(48 * (n : ℝ) ^ 4 * Real.log β)) ∂(boxTileHaar N m)) =
          ((boxTileHaar N m) B_tiny).toReal *
            Real.exp (-(48 * (n : ℝ) ^ 4 * Real.log β)) := by
      rw [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul]
    rw [← hconst_eq]
    calc
      (∫ _V in B_tiny, Real.exp (-(48 * (n : ℝ) ^ 4 * Real.log β)) ∂(boxTileHaar N m))
          ≤ ∫ V in B_tiny, Real.exp (-boxTileAction β m V) ∂(boxTileHaar N m) :=
            setIntegral_mono_on (integrable_const _).integrableOn hexp_int.integrableOn
              hBt_m fun V hV => Real.exp_le_exp.mpr (by linarith [hBt_act V hV])
      _ ≤ boxTileSurfPartFn N m β := by
            unfold boxTileSurfPartFn
            exact setIntegral_mono_set hexp_int.integrableOn
              (Eventually.of_forall fun _ => le_of_lt (Real.exp_pos _))
              (Eventually.of_forall hBt_sub)
  calc
    Real.exp (-((64 * (D : ℝ) + 48) * (n : ℝ) ^ 4 * Real.log β))
        = Real.exp (-(64 * (D : ℝ) * (n : ℝ) ^ 4 * Real.log β)) *
            Real.exp (-(48 * (n : ℝ) ^ 4 * Real.log β)) := by
          rw [← Real.exp_add]; congr 1; ring
    _ ≤ ((boxTileHaar N m) B_tiny).toReal *
          Real.exp (-(48 * (n : ℝ) ^ 4 * Real.log β)) :=
          mul_le_mul_of_nonneg_right hBt_real_ge (le_of_lt (Real.exp_pos _))
    _ ≤ boxTileSurfPartFn N m β := hBt_sub_int

private theorem boxTile_goodPart_le_Ctile
    {N : ℕ} (hN : 2 ≤ N)
    {m : Fin 4 → ℕ} {n : ℕ} (hm : ∀ ν, 1 ≤ m ν) (hm_le : ∀ ν, m ν ≤ 2 * n)
    (hn4 : 4 ≤ n)
    {β r_chart δ_chart C_jac C_tile : ℝ}
    (hβ_e : Real.exp 1 < β) (hr_pos : 0 < r_chart) (hr_le1 : r_chart ≤ 1)
    (hδ_pos : 0 < δ_chart) (hCjac_pos : 0 < C_jac) (hCtile_pos : 0 < C_tile)
    {V_chart : Set (SUN N)} (hV_open : IsOpen V_chart)
    {Φ_inv : SUN N → (Fin (N ^ 2 - 1) → ℝ)}
    {j_haar : (Fin (N ^ 2 - 1) → ℝ) → ℝ}
    (hball_V : ∀ U : SUN N,
      TruthMines.Core.hsNormSq (((U : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1) < δ_chart ^ 2 →
        U ∈ V_chart)
    (hexp_inv : ∀ x : Fin (N ^ 2 - 1) → ℝ, (∑ a, (x a) ^ 2) < r_chart ^ 2 →
      sunExpCoord (le_trans (by decide) hN) x ∈ V_chart ∧
        Φ_inv (sunExpCoord (le_trans (by decide) hN) x) = x)
    (hV_inv : ∀ U ∈ V_chart,
      (∑ a, (Φ_inv U a) ^ 2) < r_chart ^ 2 ∧
        sunExpCoord (le_trans (by decide) hN) (Φ_inv U) = U)
    (hj_bounds : ∀ x : Fin (N ^ 2 - 1) → ℝ, (∑ a, (x a) ^ 2) < r_chart ^ 2 →
      1 / 2 ≤ j_haar x ∧ j_haar x ≤ 3 / 2 ∧
        |j_haar x - 1| ≤ C_jac * (∑ a, (x a) ^ 2))
    (h_bridge : ∀ {F : (BoxNonTreeLink m → SUN N) → ℝ≥0∞}, Measurable F →
      (∫⁻ V in {V : BoxNonTreeLink m → SUN N | ∀ e, V e ∈ V_chart}, F V ∂(boxTileHaar N m)) =
        ENNReal.ofReal C_tile *
          ∫⁻ z in {z : Fin (Fintype.card (BoxNonTreeLink m)) × Fin (N ^ 2 - 1) → ℝ |
              ∀ e : BoxNonTreeLink m,
                (∑ a : Fin (N ^ 2 - 1), (boxChartLinear hm N β z e a) ^ 2) < r_chart ^ 2},
            ENNReal.ofReal
              ((∏ e : BoxNonTreeLink m, j_haar (boxChartLinear hm N β z e)) *
                Real.exp ((1 / 2 : ℝ) * ∑ i, (z i) ^ 2)) *
              F (boxExpMap (le_trans (by decide) hN) hm β z)
            ∂(stdNormalPi (Fin (Fintype.card (BoxNonTreeLink m)) × Fin (N ^ 2 - 1))))
    (h_c4 : 72 * tileGoodCoeff N * (N : ℝ) * (n : ℝ) ^ 5 * Real.log β / β <
      (min r_chart δ_chart) ^ 2)
    (h_c5 : 64 * (n : ℝ) ^ 4 * C_jac *
      (72 * tileGoodCoeff N * (N : ℝ) * (n : ℝ) ^ 5 * Real.log β / β) ≤ 1 / 2)
    (h_c6a : 96 * (n : ℝ) ^ 4 *
      ((1 / (N : ℝ)) * ((6 / β) *
        (24 * (N : ℝ) * (n : ℝ) * (6 * tileGoodCoeff N * (n : ℝ) ^ 4 * Real.log β)) ^ 2)) ≤ 1 / 4)
    (h_c6b : Real.sqrt (96 * (n : ℝ) ^ 4) *
      Real.sqrt (6 * tileGoodCoeff N * (n : ℝ) ^ 4 * Real.log β) *
      Real.sqrt ((1 / (N : ℝ)) * ((6 / β) *
        (24 * (N : ℝ) * (n : ℝ) * (6 * tileGoodCoeff N * (n : ℝ) ^ 4 * Real.log β)) ^ 2)) ≤ 1 / 2) :
    (∫ V in {V : BoxNonTreeLink m → SUN N |
        boxTileAction β m V ≤ (tileGoodCoeff N / 2) * (n : ℝ) ^ 4 * Real.log β},
        Real.exp (-boxTileAction β m V) ∂(boxTileHaar N m)) ≤
      Real.exp 2 * C_tile := by
  have hN1 : 1 ≤ N := le_trans (by decide) hN
  have hβ_pos : 0 < β := lt_trans (Real.exp_pos 1) hβ_e
  let D : ℕ := N ^ 2 - 1
  let K : ℕ := Fintype.card (BoxNonTreeLink m)
  let A : ℝ := tileGoodCoeff N
  have hS_cont : Continuous (boxTileAction (N := N) β m) := continuous_boxTileAction β m
  have hexp_int : Integrable (fun V : BoxNonTreeLink m → SUN N =>
      Real.exp (-boxTileAction β m V)) (boxTileHaar N m) :=
    (Real.continuous_exp.comp hS_cont.neg).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let Ω_good : Set (BoxNonTreeLink m → SUN N) :=
    {V | boxTileAction β m V ≤ (A / 2) * (n : ℝ) ^ 4 * Real.log β}
  have hgood_meas : MeasurableSet Ω_good :=
    (isClosed_le hS_cont continuous_const).measurableSet
  let F_good : (BoxNonTreeLink m → SUN N) → ℝ≥0∞ :=
    Ω_good.indicator (fun V => ENNReal.ofReal (Real.exp (-boxTileAction β m V)))
  have hFg_meas : Measurable F_good :=
    (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp hS_cont.neg)).measurable.indicator
      hgood_meas
  let V_set : Set (BoxNonTreeLink m → SUN N) := {V | ∀ e : BoxNonTreeLink m, V e ∈ V_chart}
  have hgood_sub_V : Ω_good ⊆ V_set :=
    fun V hV => (boxTile_goodSet_in_chart_and_norm_le hN hm hm_le hn4 hβ_e hr_pos hr_le1 hδ_pos
      hball_V hV_inv h_c4 h_c6a hV).1
  have hVset_meas : MeasurableSet V_set := by
    have h1 : V_set =
        ⋂ e : BoxNonTreeLink m, (fun V : BoxNonTreeLink m → SUN N => V e) ⁻¹' V_chart := by
      ext V; simp only [V_set, Set.mem_iInter, Set.mem_preimage]; rfl
    rw [h1]
    exact MeasurableSet.iInter fun e => hV_open.measurableSet.preimage (measurable_pi_apply e)
  have hlint_eq : (∫⁻ V, F_good V ∂(boxTileHaar N m)) =
      ∫⁻ V in V_set, F_good V ∂(boxTileHaar N m) := by
    rw [← lintegral_indicator hVset_meas]
    refine lintegral_congr fun V => ?_
    by_cases hVg : V ∈ Ω_good
    · rw [Set.indicator_of_mem (hgood_sub_V hVg)]
    · have h0 : F_good V = 0 := Set.indicator_of_notMem hVg _
      rw [h0]
      by_cases hVv : V ∈ V_set
      · rw [Set.indicator_of_mem hVv, h0]
      · rw [Set.indicator_of_notMem hVv]
  rw [integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun _ => le_of_lt (Real.exp_pos _))
        hexp_int.aestronglyMeasurable.restrict]
  have hset_lint :
      (∫⁻ V in Ω_good, ENNReal.ofReal (Real.exp (-boxTileAction β m V)) ∂(boxTileHaar N m)) =
        ∫⁻ V, F_good V ∂(boxTileHaar N m) :=
    (lintegral_indicator hgood_meas _).symm
  rw [hset_lint, hlint_eq, h_bridge hFg_meas]
  let B_z : Set (Fin K × Fin D → ℝ) :=
    {z | ∀ e : BoxNonTreeLink m,
      (∑ a : Fin D, (boxChartLinear hm N β z e a) ^ 2) < r_chart ^ 2}
  have hBz_meas : MeasurableSet B_z := by
    have h1 : B_z = ⋂ e : BoxNonTreeLink m,
        {z : Fin K × Fin D → ℝ |
          (∑ a : Fin D, (boxChartLinear hm N β z e a) ^ 2) < r_chart ^ 2} := by
      ext z; simp only [B_z, Set.mem_iInter]; rfl
    rw [h1]
    refine MeasurableSet.iInter fun e => ?_
    have hc : Continuous (fun z : Fin K × Fin D → ℝ =>
        ∑ a : Fin D, (boxChartLinear hm N β z e a) ^ 2) := by
      refine continuous_finsetSum Finset.univ fun a _ => ?_
      unfold boxChartLinear
      have hlin : Continuous (fun w : Fin K → ℝ => boxOrthonormalToNonTreeEquiv hm w e) :=
        (continuous_apply e).comp
          (boxOrthonormalToNonTreeEquiv hm).toContinuousLinearEquiv.continuous
      exact (continuous_const.mul (hlin.comp (continuous_pi fun k => continuous_apply (k, a)))).pow 2
    exact (isOpen_lt hc continuous_const).measurableSet
  have hdom : ∀ z ∈ B_z,
      ENNReal.ofReal ((∏ e : BoxNonTreeLink m, j_haar (boxChartLinear hm N β z e)) *
          Real.exp ((1 / 2 : ℝ) * ∑ i, (z i) ^ 2)) *
        F_good (boxExpMap hN1 hm β z) ≤ ENNReal.ofReal (Real.exp 2) := by
    intro z hz
    by_cases hzg : boxExpMap hN1 hm β z ∈ Ω_good
    · dsimp only [F_good]
      rw [Set.indicator_of_mem hzg]
      have hnorm_inv := (boxTile_goodSet_in_chart_and_norm_le hN hm hm_le hn4 hβ_e hr_pos hr_le1
        hδ_pos hball_V hV_inv h_c4 h_c6a hzg).2.2
      rw [boxInvChart_boxExpMap hN1 hm hβ_pos hexp_inv hz] at hnorm_inv
      have hlog_gt1 : 1 < Real.log β :=
        (Real.log_exp 1) ▸ Real.log_lt_log (Real.exp_pos 1) hβ_e
      have hlog_nn : 0 ≤ Real.log β := le_of_lt (lt_trans zero_lt_one hlog_gt1)
      have hz_ball : (∑ i : Fin K × Fin D, (z i) ^ 2) ≤ 6 * A * (n : ℝ) ^ 4 * Real.log β := by
        refine le_trans hnorm_inv ?_
        have : 2 * A + 2 ≤ 6 * A := by dsimp only [A, tileGoodCoeff]; linarith
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right this (by positivity)) hlog_nn
      have hball := boxTile_action_and_jacobian_on_ball hN hm hm_le hβ_e hr_pos hδ_pos hj_bounds
        hCjac_pos h_c4 h_c5 h_c6a h_c6b hz_ball
      have hj_nn : 0 ≤ ∏ e : BoxNonTreeLink m, j_haar (boxChartLinear hm N β z e) :=
        le_trans (le_of_lt (Real.exp_pos (-1))) hball.2.1.1
      rw [← ENNReal.ofReal_mul (mul_nonneg hj_nn (le_of_lt (Real.exp_pos _)))]
      apply ENNReal.ofReal_le_ofReal
      rw [mul_assoc, ← Real.exp_add]
      have hexp_le : Real.exp ((1 / 2 : ℝ) * (∑ i, (z i) ^ 2) +
          (-boxTileAction β m (boxExpMap hN1 hm β z))) ≤ Real.exp 1 := by
        apply Real.exp_le_exp.mpr
        linarith [(abs_le.mp hball.2.2.2).1]
      calc
        (∏ e : BoxNonTreeLink m, j_haar (boxChartLinear hm N β z e)) *
            Real.exp ((1 / 2 : ℝ) * (∑ i, (z i) ^ 2) +
              (-boxTileAction β m (boxExpMap hN1 hm β z)))
            ≤ Real.exp 1 * Real.exp 1 :=
              mul_le_mul hball.2.1.2 hexp_le (le_of_lt (Real.exp_pos _))
                (le_of_lt (Real.exp_pos 1))
        _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
    · dsimp only [F_good]
      rw [Set.indicator_of_notMem hzg, mul_zero]
      exact zero_le
  have _ : IsProbabilityMeasure (stdNormalPi (Fin K × Fin D)) := by
    unfold stdNormalPi; infer_instance
  have hlint_le :
      ENNReal.ofReal C_tile *
        (∫⁻ z in B_z,
          ENNReal.ofReal ((∏ e : BoxNonTreeLink m, j_haar (boxChartLinear hm N β z e)) *
              Real.exp ((1 / 2 : ℝ) * ∑ i, (z i) ^ 2)) *
            F_good (boxExpMap hN1 hm β z)
          ∂(stdNormalPi (Fin K × Fin D))) ≤
        ENNReal.ofReal (Real.exp 2 * C_tile) := by
    calc
      _ ≤ ENNReal.ofReal C_tile *
            ∫⁻ _z : Fin K × Fin D → ℝ, ENNReal.ofReal (Real.exp 2)
              ∂(stdNormalPi (Fin K × Fin D)) := by
            refine mul_le_mul_right ?_ _
            rw [← lintegral_indicator hBz_meas]
            refine lintegral_mono fun z => ?_
            by_cases hz : z ∈ B_z
            · rw [Set.indicator_of_mem hz]; exact hdom z hz
            · rw [Set.indicator_of_notMem hz]; exact zero_le
      _ = ENNReal.ofReal C_tile * ENNReal.ofReal (Real.exp 2) := by
            rw [lintegral_const, measure_univ, mul_one]
      _ = ENNReal.ofReal (Real.exp 2 * C_tile) := by
            rw [← ENNReal.ofReal_mul (le_of_lt hCtile_pos), mul_comm]
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le
  rwa [ENNReal.toReal_ofReal (mul_nonneg (le_of_lt (Real.exp_pos 2)) (le_of_lt hCtile_pos))] at hto

private theorem boxTileSurfPartFn_gauss_ge_Ctile
    {N : ℕ} (hN : 2 ≤ N)
    {m : Fin 4 → ℕ} {n : ℕ} (hm : ∀ ν, 1 ≤ m ν) (hm_le : ∀ ν, m ν ≤ 2 * n)
    (hn4 : 4 ≤ n)
    {β r_chart δ_chart C_jac C_tile : ℝ}
    (hβ_e : Real.exp 1 < β) (hr_pos : 0 < r_chart)
    (hδ_pos : 0 < δ_chart) (hCjac_pos : 0 < C_jac) (hCtile_pos : 0 < C_tile)
    {V_chart : Set (SUN N)}
    {j_haar : (Fin (N ^ 2 - 1) → ℝ) → ℝ}
    (hj_bounds : ∀ x : Fin (N ^ 2 - 1) → ℝ, (∑ a, (x a) ^ 2) < r_chart ^ 2 →
      1 / 2 ≤ j_haar x ∧ j_haar x ≤ 3 / 2 ∧
        |j_haar x - 1| ≤ C_jac * (∑ a, (x a) ^ 2))
    (h_bridge : ∀ {F : (BoxNonTreeLink m → SUN N) → ℝ≥0∞}, Measurable F →
      (∫⁻ V in {V : BoxNonTreeLink m → SUN N | ∀ e, V e ∈ V_chart}, F V ∂(boxTileHaar N m)) =
        ENNReal.ofReal C_tile *
          ∫⁻ z in {z : Fin (Fintype.card (BoxNonTreeLink m)) × Fin (N ^ 2 - 1) → ℝ |
              ∀ e : BoxNonTreeLink m,
                (∑ a : Fin (N ^ 2 - 1), (boxChartLinear hm N β z e a) ^ 2) < r_chart ^ 2},
            ENNReal.ofReal
              ((∏ e : BoxNonTreeLink m, j_haar (boxChartLinear hm N β z e)) *
                Real.exp ((1 / 2 : ℝ) * ∑ i, (z i) ^ 2)) *
              F (boxExpMap (le_trans (by decide) hN) hm β z)
            ∂(stdNormalPi (Fin (Fintype.card (BoxNonTreeLink m)) × Fin (N ^ 2 - 1))))
    (h_c4 : 72 * tileGoodCoeff N * (N : ℝ) * (n : ℝ) ^ 5 * Real.log β / β <
      (min r_chart δ_chart) ^ 2)
    (h_c5 : 64 * (n : ℝ) ^ 4 * C_jac *
      (72 * tileGoodCoeff N * (N : ℝ) * (n : ℝ) ^ 5 * Real.log β / β) ≤ 1 / 2)
    (h_c6a : 96 * (n : ℝ) ^ 4 *
      ((1 / (N : ℝ)) * ((6 / β) *
        (24 * (N : ℝ) * (n : ℝ) * (6 * tileGoodCoeff N * (n : ℝ) ^ 4 * Real.log β)) ^ 2)) ≤ 1 / 4)
    (h_c6b : Real.sqrt (96 * (n : ℝ) ^ 4) *
      Real.sqrt (6 * tileGoodCoeff N * (n : ℝ) ^ 4 * Real.log β) *
      Real.sqrt ((1 / (N : ℝ)) * ((6 / β) *
        (24 * (N : ℝ) * (n : ℝ) * (6 * tileGoodCoeff N * (n : ℝ) ^ 4 * Real.log β)) ^ 2)) ≤ 1 / 2)
    (h_c7 : 25 * (N : ℝ) * (6 * (n : ℝ)) * ((N ^ 2 - 1 : ℕ) : ℝ) *
      (256 * (n : ℝ) ^ 3 + 1) ≤ β ^ 2) :
    C_tile * Real.exp (-((256 * ((N ^ 2 - 1 : ℕ) : ℝ) + 3) * (n : ℝ) ^ 3 * Real.log β)) ≤
      boxTileSurfPartFn N m β := by
  let D : ℕ := N ^ 2 - 1
  have hN1 : 1 ≤ N := le_trans (by decide) hN
  have hD1 : 1 ≤ D := Nat.sub_pos_of_lt (by nlinarith : 1 < N ^ 2)
  have hβ_pos : 0 < β := lt_trans (Real.exp_pos 1) hβ_e
  have hlog_gt1 : 1 < Real.log β := (Real.log_exp 1) ▸ Real.log_lt_log (Real.exp_pos 1) hβ_e
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNr_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hDr_nn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 4) hn4)
  have hn3_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := by
    have : 1 ≤ n ^ 3 := Nat.one_le_pow 3 n (by omega)
    exact_mod_cast this
  have hn4_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 4 := by
    have : 1 ≤ n ^ 4 := Nat.one_le_pow 4 n (by omega)
    exact_mod_cast this
  let K : ℕ := Fintype.card (BoxNonTreeLink m)
  have hKr_le : (K : ℝ) ≤ 64 * (n : ℝ) ^ 4 := by
    exact_mod_cast le_trans (Fintype.card_subtype_le _) (card_boxLink_le hm_le)
  let A : ℝ := tileGoodCoeff N
  have hS_cont : Continuous (boxTileAction (N := N) β m) := continuous_boxTileAction β m
  have hexp_int : Integrable (fun V : BoxNonTreeLink m → SUN N =>
      Real.exp (-boxTileAction β m V)) (boxTileHaar N m) :=
    (Real.continuous_exp.comp hS_cont.neg).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let S := BoxSurfaceNonTreeLink m
  let c_surf : S → Fin K → ℝ := fun s k => boxCoordCoeff hm s.1 k
  have hc_norm : ∀ s : S, (∑ k : Fin K, (c_surf s k) ^ 2) ≤ 6 * (n : ℝ) :=
    fun s => sum_boxCoordCoeff_sq_le hm hm_le s.1
  have hBc : (1 : ℝ) ≤ 6 * (n : ℝ) := by linarith
  let ρ_surf : ℝ := 1 / Real.sqrt (N : ℝ)
  have hρ_pos : 0 < ρ_surf := div_pos zero_lt_one (Real.sqrt_pos.mpr hNr_pos)
  have hρ_le1 : ρ_surf ≤ 1 :=
    div_le_one_of_le₀ ((Real.sqrt_one) ▸ Real.sqrt_le_sqrt hNr_ge1) (Real.sqrt_nonneg _)
  let R_sq : ℝ := 2 * ((K * D : ℕ) : ℝ) + 1
  have hR_le_ball : R_sq ≤ 6 * A * (n : ℝ) ^ 4 * Real.log β := by
    have hKD : ((K * D : ℕ) : ℝ) ≤ 64 * (D : ℝ) * (n : ℝ) ^ 4 := by
      rw [Nat.cast_mul]
      have := mul_le_mul_of_nonneg_right hKr_le hDr_nn
      linarith
    have hA_def : A = 300 * (D : ℝ) + 300 := rfl
    have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ 4 * Real.log β := by nlinarith
    dsimp only [R_sq]
    rw [hA_def]
    have hDn4_nn : 0 ≤ (D : ℝ) * (n : ℝ) ^ 4 := mul_nonneg hDr_nn (by positivity)
    nlinarith
  let G_surf : Set (Fin K × Fin D → ℝ) :=
    {z | (∑ i : Fin K × Fin D, (z i) ^ 2) ≤ R_sq ∧
      ∀ s : S, (∑ a : Fin D, (∑ k : Fin K, c_surf s k * z (k, a)) ^ 2) ≤ ρ_surf ^ 2}
  have hGs_meas : MeasurableSet G_surf := by
    have hc1 : Continuous (fun z : Fin K × Fin D → ℝ => ∑ i : Fin K × Fin D, (z i) ^ 2) :=
      continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).pow 2
    have hm1 : MeasurableSet {z : Fin K × Fin D → ℝ | (∑ i, (z i) ^ 2) ≤ R_sq} :=
      (isClosed_le hc1 continuous_const).measurableSet
    have hm2 : MeasurableSet {z : Fin K × Fin D → ℝ |
        ∀ s : S, (∑ a : Fin D, (∑ k : Fin K, c_surf s k * z (k, a)) ^ 2) ≤ ρ_surf ^ 2} := by
      have heq_i : {z : Fin K × Fin D → ℝ |
          ∀ s : S, (∑ a : Fin D, (∑ k : Fin K, c_surf s k * z (k, a)) ^ 2) ≤ ρ_surf ^ 2} =
          ⋂ s : S, {z : Fin K × Fin D → ℝ |
            (∑ a : Fin D, (∑ k : Fin K, c_surf s k * z (k, a)) ^ 2) ≤ ρ_surf ^ 2} := by
        ext z; simp only [Set.mem_iInter]; rfl
      rw [heq_i]
      refine MeasurableSet.iInter fun s => ?_
      have hcs : Continuous (fun z : Fin K × Fin D → ℝ =>
          ∑ a : Fin D, (∑ k : Fin K, c_surf s k * z (k, a)) ^ 2) :=
        continuous_finsetSum Finset.univ fun a _ =>
          (continuous_finsetSum Finset.univ fun k _ =>
            continuous_const.mul (continuous_apply (k, a))).pow 2
      exact (isClosed_le hcs continuous_const).measurableSet
    exact hm1.inter hm2
  have hprob_Gs := stdNormalPi_surfaceSubspace_ball_ge hD1 c_surf hBc hc_norm hρ_pos hρ_le1
    (le_refl R_sq)
  let η : ℝ := ρ_surf / Real.sqrt (6 * (n : ℝ) * (D : ℝ) * ((Fintype.card S : ℝ) + 1))
  have hη_ge : Real.exp (-Real.log β) ≤ η / 5 := by
    rw [Real.exp_neg, Real.exp_log hβ_pos]
    dsimp only [η, ρ_surf]
    have hcard_S : (Fintype.card S : ℝ) ≤ 256 * (n : ℝ) ^ 3 := by
      exact_mod_cast card_boxSurfaceNonTreeLink_le hm_le
    have hden_le : 25 * (N : ℝ) * (6 * (n : ℝ) * (D : ℝ) * ((Fintype.card S : ℝ) + 1)) ≤
        β ^ 2 := by
      calc
        25 * (N : ℝ) * (6 * (n : ℝ) * (D : ℝ) * ((Fintype.card S : ℝ) + 1))
            ≤ 25 * (N : ℝ) * (6 * (n : ℝ) * (D : ℝ) * (256 * (n : ℝ) ^ 3 + 1)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 25 * (N : ℝ) * (6 * (n : ℝ)) * (D : ℝ) * (256 * (n : ℝ) ^ 3 + 1) := by ring
        _ ≤ β ^ 2 := h_c7
    have hsq_eq : 5 * Real.sqrt (N : ℝ) *
        Real.sqrt (6 * (n : ℝ) * (D : ℝ) * ((Fintype.card S : ℝ) + 1)) =
        Real.sqrt (25 * (N : ℝ) * (6 * (n : ℝ) * (D : ℝ) * ((Fintype.card S : ℝ) + 1))) := by
      have h25 : (5 : ℝ) = Real.sqrt 25 := by
        rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      conv_lhs => rw [h25]
      rw [← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by positivity)]
    have hden_pos : 0 < 5 * Real.sqrt (N : ℝ) *
        Real.sqrt (6 * (n : ℝ) * (D : ℝ) * ((Fintype.card S : ℝ) + 1)) := by positivity
    have hden_le_β : 5 * Real.sqrt (N : ℝ) *
        Real.sqrt (6 * (n : ℝ) * (D : ℝ) * ((Fintype.card S : ℝ) + 1)) ≤ β := by
      rw [hsq_eq, ← Real.sqrt_sq (le_of_lt hβ_pos)]
      exact Real.sqrt_le_sqrt hden_le
    have halg : (1 / Real.sqrt (N : ℝ)) /
        Real.sqrt (6 * (n : ℝ) * (D : ℝ) * ((Fintype.card S : ℝ) + 1)) / 5 =
        (5 * Real.sqrt (N : ℝ) *
          Real.sqrt (6 * (n : ℝ) * (D : ℝ) * ((Fintype.card S : ℝ) + 1)))⁻¹ := by
      field_simp [ne_of_gt (Real.sqrt_pos.mpr hNr_pos)]
    rw [halg]
    exact inv_anti₀ hden_pos hden_le_β
  have hSD_le : ((Fintype.card S * D : ℕ) : ℝ) ≤ 256 * (D : ℝ) * (n : ℝ) ^ 3 := by
    rw [Nat.cast_mul]
    have hS_r : (Fintype.card S : ℝ) ≤ 256 * (n : ℝ) ^ 3 := by
      exact_mod_cast card_boxSurfaceNonTreeLink_le hm_le
    have := mul_le_mul_of_nonneg_right hS_r hDr_nn
    linarith
  have hGs_low :
      ENNReal.ofReal (Real.exp (-((256 * (D : ℝ) + 1) * (n : ℝ) ^ 3 * Real.log β))) ≤
        (stdNormalPi (Fin K × Fin D)) G_surf := by
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) hprob_Gs
    have hpow_ge : Real.exp (-(256 * (D : ℝ) * (n : ℝ) ^ 3 * Real.log β)) ≤
        (η / 5) ^ (Fintype.card S * D) := by
      calc
        Real.exp (-(256 * (D : ℝ) * (n : ℝ) ^ 3 * Real.log β))
            ≤ Real.exp (-(((Fintype.card S * D : ℕ) : ℝ) * Real.log β)) := by
              apply Real.exp_le_exp.mpr
              have := mul_le_mul_of_nonneg_right hSD_le (by positivity : (0 : ℝ) ≤ Real.log β)
              linarith
        _ = (Real.exp (-Real.log β)) ^ (Fintype.card S * D) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ (η / 5) ^ (Fintype.card S * D) :=
              pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hη_ge _
    have hhalf : Real.exp (-(1 * (n : ℝ) ^ 3 * Real.log β)) ≤ (1 / 2 : ℝ) := by
      have h1 : Real.exp (-(1 * (n : ℝ) ^ 3 * Real.log β)) ≤ Real.exp (-1) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have h2 : Real.exp (-1) ≤ (1 / 2 : ℝ) := by
        have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (by norm_num) he1
      exact le_trans h1 h2
    calc
      Real.exp (-((256 * (D : ℝ) + 1) * (n : ℝ) ^ 3 * Real.log β))
          = Real.exp (-(1 * (n : ℝ) ^ 3 * Real.log β)) *
              Real.exp (-(256 * (D : ℝ) * (n : ℝ) ^ 3 * Real.log β)) := by
            rw [← Real.exp_add]; congr 1; ring
      _ ≤ (1 / 2 : ℝ) * (η / 5) ^ (Fintype.card S * D) :=
            mul_le_mul hhalf hpow_ge (le_of_lt (Real.exp_pos _)) (by norm_num)
  let F_surf : (BoxNonTreeLink m → SUN N) → ℝ≥0∞ :=
    (boxSurfSet N m β).indicator (fun V => ENNReal.ofReal (Real.exp (-boxTileAction β m V)))
  have hFs_meas : Measurable F_surf :=
    (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp hS_cont.neg)).measurable.indicator
      (measurableSet_boxSurfSet N m β)
  have hGs_pt : ∀ z ∈ G_surf,
      (∀ e : BoxNonTreeLink m,
        (∑ a : Fin D, (boxChartLinear hm N β z e a) ^ 2) < r_chart ^ 2) ∧
      ENNReal.ofReal (Real.exp (-2)) ≤
        ENNReal.ofReal ((∏ e : BoxNonTreeLink m, j_haar (boxChartLinear hm N β z e)) *
            Real.exp ((1 / 2 : ℝ) * ∑ i, (z i) ^ 2)) *
          F_surf (boxExpMap hN1 hm β z) := by
    intro z hz
    have hz_ball : (∑ i : Fin K × Fin D, (z i) ^ 2) ≤ 6 * A * (n : ℝ) ^ 4 * Real.log β :=
      le_trans hz.1 hR_le_ball
    have hball := boxTile_action_and_jacobian_on_ball hN hm hm_le hβ_e hr_pos hδ_pos hj_bounds
      hCjac_pos h_c4 h_c5 h_c6a h_c6b hz_ball
    refine ⟨hball.1, ?_⟩
    have hmem_surf : boxExpMap hN1 hm β z ∈ boxSurfSet N m β := by
      intro s
      refine le_trans (hsNormSq_sunExpCoord_sub_one_le hN1 (boxChartLinear hm N β z s.1)) ?_
      have hcoord : ∀ a : Fin D,
          boxChartLinear hm N β z s.1 a =
            Real.sqrt ((N : ℝ) / β) * ∑ k : Fin K, c_surf s k * z (k, a) := by
        intro a
        unfold boxChartLinear
        rw [boxOrthonormalToNonTreeEquiv_eq_sum_coeff]
      simp_rw [hcoord, mul_pow, ← Finset.mul_sum,
        Real.sq_sqrt (div_nonneg (le_of_lt hNr_pos) (le_of_lt hβ_pos))]
      calc
        ((N : ℝ) / β) * (∑ a : Fin D, (∑ k : Fin K, c_surf s k * z (k, a)) ^ 2)
            ≤ ((N : ℝ) / β) * (ρ_surf ^ 2) :=
              mul_le_mul_of_nonneg_left (hz.2 s) (by positivity)
        _ = 1 / β := by
              dsimp only [ρ_surf]
              rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hNr_pos)]
              field_simp [ne_of_gt hNr_pos, ne_of_gt hβ_pos]
    dsimp only [F_surf]
    rw [Set.indicator_of_mem hmem_surf]
    have hj_nn : 0 ≤ ∏ e : BoxNonTreeLink m, j_haar (boxChartLinear hm N β z e) :=
      le_trans (le_of_lt (Real.exp_pos (-1))) hball.2.1.1
    rw [← ENNReal.ofReal_mul (mul_nonneg hj_nn (le_of_lt (Real.exp_pos _)))]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_assoc, ← Real.exp_add]
    have hexp_ge : Real.exp (-1) ≤ Real.exp ((1 / 2 : ℝ) * (∑ i, (z i) ^ 2) +
        (-boxTileAction β m (boxExpMap hN1 hm β z))) := by
      apply Real.exp_le_exp.mpr
      linarith [(abs_le.mp hball.2.2.2).2]
    calc
      Real.exp (-2) = Real.exp (-1) * Real.exp (-1) := by rw [← Real.exp_add]; norm_num
      _ ≤ (∏ e : BoxNonTreeLink m, j_haar (boxChartLinear hm N β z e)) *
            Real.exp ((1 / 2 : ℝ) * (∑ i, (z i) ^ 2) +
              (-boxTileAction β m (boxExpMap hN1 hm β z))) :=
            mul_le_mul hball.2.1.1 hexp_ge (le_of_lt (Real.exp_pos (-1))) hj_nn
  have hsurf_lint :
      ENNReal.ofReal (C_tile * Real.exp (-((256 * (D : ℝ) + 3) * (n : ℝ) ^ 3 * Real.log β))) ≤
        ∫⁻ V in boxSurfSet N m β, ENNReal.ofReal (Real.exp (-boxTileAction β m V))
          ∂(boxTileHaar N m) := by
    have h1 : (∫⁻ V in {V : BoxNonTreeLink m → SUN N | ∀ e, V e ∈ V_chart}, F_surf V
        ∂(boxTileHaar N m)) ≤
        ∫⁻ V in boxSurfSet N m β, ENNReal.ofReal (Real.exp (-boxTileAction β m V))
          ∂(boxTileHaar N m) := by
      rw [← lintegral_indicator (measurableSet_boxSurfSet N m β)]
      exact setLIntegral_le_lintegral _ F_surf
    refine le_trans ?_ h1
    rw [h_bridge hFs_meas]
    let B_z : Set (Fin K × Fin D → ℝ) :=
      {z | ∀ e : BoxNonTreeLink m,
        (∑ a : Fin D, (boxChartLinear hm N β z e a) ^ 2) < r_chart ^ 2}
    have hGs_sub : G_surf ⊆ B_z := fun z hz => (hGs_pt z hz).1
    have h2 : ENNReal.ofReal (Real.exp (-2)) * (stdNormalPi (Fin K × Fin D)) G_surf ≤
        ∫⁻ z in B_z,
          ENNReal.ofReal ((∏ e : BoxNonTreeLink m, j_haar (boxChartLinear hm N β z e)) *
              Real.exp ((1 / 2 : ℝ) * ∑ i, (z i) ^ 2)) *
            F_surf (boxExpMap hN1 hm β z)
          ∂(stdNormalPi (Fin K × Fin D)) := by
      have hc_lint : (∫⁻ _z in G_surf, ENNReal.ofReal (Real.exp (-2))
          ∂(stdNormalPi (Fin K × Fin D))) =
          ENNReal.ofReal (Real.exp (-2)) * (stdNormalPi (Fin K × Fin D)) G_surf := by
        rw [lintegral_const, Measure.restrict_apply_univ]
      rw [← hc_lint]
      exact le_trans (setLIntegral_mono' hGs_meas fun z hz => (hGs_pt z hz).2)
        (lintegral_mono_set hGs_sub)
    have hexp_le_prod :
        ENNReal.ofReal (C_tile * Real.exp (-((256 * (D : ℝ) + 3) * (n : ℝ) ^ 3 * Real.log β))) ≤
          ENNReal.ofReal C_tile *
            (ENNReal.ofReal (Real.exp (-2)) *
              ENNReal.ofReal (Real.exp (-((256 * (D : ℝ) + 1) * (n : ℝ) ^ 3 * Real.log β)))) := by
      rw [← ENNReal.ofReal_mul (le_of_lt (Real.exp_pos _)),
        ← ENNReal.ofReal_mul (le_of_lt hCtile_pos), ← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (le_of_lt hCtile_pos)
      nlinarith
    exact le_trans hexp_le_prod
      (mul_le_mul_right
        (le_trans (mul_le_mul_right hGs_low _) h2) _)
  unfold boxTileSurfPartFn
  rw [integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun _ => le_of_lt (Real.exp_pos _))
        hexp_int.aestronglyMeasurable.restrict]
  have hfin : (∫⁻ V in boxSurfSet N m β, ENNReal.ofReal (Real.exp (-boxTileAction β m V))
      ∂(boxTileHaar N m)) ≠ ∞ := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
      (Real.continuous_exp.comp hS_cont.neg).continuousOn
    refine ne_of_lt (lt_of_le_of_lt (setLIntegral_le_lintegral _ _) ?_)
    refine lt_of_le_of_lt (b := ∫⁻ _V : BoxNonTreeLink m → SUN N, ENNReal.ofReal C ∂(boxTileHaar N m))
      (lintegral_mono fun V => ENNReal.ofReal_le_ofReal
        ((Real.le_norm_self _).trans (hC V (Set.mem_univ V))))
      (by rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top)
  have hto := ENNReal.toReal_mono hfin hsurf_lint
  rwa [ENNReal.toReal_ofReal (mul_nonneg (le_of_lt hCtile_pos) (le_of_lt (Real.exp_pos _)))] at hto

/-- **Single-Tile Surface Partition Ratio and Bad-Tail Exponential Moment Bounds**:
Cancels the Jacobian normalization factor `C_tile` between the Gaussian upper bound on `Z_{m, good}`
and the surface-subspace Gaussian lower bound on `Z_{m, surf}`, proving both
`Z_m ≤ exp((256 D + 6) n³ log β) * Z_{m, surf}` and
`∫_{S_m > (A / 2) n⁴ log β} exp((1 / 2) S_m) dμ_{m, 0} ≤ 1`. -/
theorem boxTile_partition_and_badTail_bounds
    {N : ℕ} (hN : 2 ≤ N)
    {m : Fin 4 → ℕ} {n : ℕ} (hm : ∀ ν, 1 ≤ m ν) (hm_le : ∀ ν, m ν ≤ 2 * n)
    (hn4 : 4 ≤ n)
    {β r_chart δ_chart C_jac C_tile : ℝ}
    (hβ_e : Real.exp 1 < β) (hr_pos : 0 < r_chart) (hr_le1 : r_chart ≤ 1)
    (hδ_pos : 0 < δ_chart) (hCjac_pos : 0 < C_jac) (hCtile_pos : 0 < C_tile)
    {V_chart : Set (SUN N)} (hV_open : IsOpen V_chart)
    {Φ_inv : SUN N → (Fin (N ^ 2 - 1) → ℝ)}
    {j_haar : (Fin (N ^ 2 - 1) → ℝ) → ℝ}
    (hball_V : ∀ U : SUN N,
      TruthMines.Core.hsNormSq (((U : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1) < δ_chart ^ 2 →
        U ∈ V_chart)
    (hexp_inv : ∀ x : Fin (N ^ 2 - 1) → ℝ, (∑ a, (x a) ^ 2) < r_chart ^ 2 →
      sunExpCoord (le_trans (by decide) hN) x ∈ V_chart ∧
        Φ_inv (sunExpCoord (le_trans (by decide) hN) x) = x)
    (hV_inv : ∀ U ∈ V_chart,
      (∑ a, (Φ_inv U a) ^ 2) < r_chart ^ 2 ∧
        sunExpCoord (le_trans (by decide) hN) (Φ_inv U) = U)
    (hj_bounds : ∀ x : Fin (N ^ 2 - 1) → ℝ, (∑ a, (x a) ^ 2) < r_chart ^ 2 →
      1 / 2 ≤ j_haar x ∧ j_haar x ≤ 3 / 2 ∧
        |j_haar x - 1| ≤ C_jac * (∑ a, (x a) ^ 2))
    (h_bridge : ∀ {F : (BoxNonTreeLink m → SUN N) → ℝ≥0∞}, Measurable F →
      (∫⁻ V in {V : BoxNonTreeLink m → SUN N | ∀ e, V e ∈ V_chart}, F V ∂(boxTileHaar N m)) =
        ENNReal.ofReal C_tile *
          ∫⁻ z in {z : Fin (Fintype.card (BoxNonTreeLink m)) × Fin (N ^ 2 - 1) → ℝ |
              ∀ e : BoxNonTreeLink m,
                (∑ a : Fin (N ^ 2 - 1), (boxChartLinear hm N β z e a) ^ 2) < r_chart ^ 2},
            ENNReal.ofReal
              ((∏ e : BoxNonTreeLink m, j_haar (boxChartLinear hm N β z e)) *
                Real.exp ((1 / 2 : ℝ) * ∑ i, (z i) ^ 2)) *
              F (boxExpMap (le_trans (by decide) hN) hm β z)
            ∂(stdNormalPi (Fin (Fintype.card (BoxNonTreeLink m)) × Fin (N ^ 2 - 1))))
    (h_tiny : Real.exp (-(((N ^ 2 - 1 : ℕ) : ℝ) * Real.log β)) ≤
      (sunHaar N).real {U : SUN N |
        TruthMines.Core.hsNormSq (((U : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ 1 / (16 * β)})
    (h_c4 : 72 * tileGoodCoeff N * (N : ℝ) * (n : ℝ) ^ 5 * Real.log β / β <
      (min r_chart δ_chart) ^ 2)
    (h_c5 : 64 * (n : ℝ) ^ 4 * C_jac *
      (72 * tileGoodCoeff N * (N : ℝ) * (n : ℝ) ^ 5 * Real.log β / β) ≤ 1 / 2)
    (h_c6a : 96 * (n : ℝ) ^ 4 *
      ((1 / (N : ℝ)) * ((6 / β) *
        (24 * (N : ℝ) * (n : ℝ) * (6 * tileGoodCoeff N * (n : ℝ) ^ 4 * Real.log β)) ^ 2)) ≤ 1 / 4)
    (h_c6b : Real.sqrt (96 * (n : ℝ) ^ 4) *
      Real.sqrt (6 * tileGoodCoeff N * (n : ℝ) ^ 4 * Real.log β) *
      Real.sqrt ((1 / (N : ℝ)) * ((6 / β) *
        (24 * (N : ℝ) * (n : ℝ) * (6 * tileGoodCoeff N * (n : ℝ) ^ 4 * Real.log β)) ^ 2)) ≤ 1 / 2)
    (h_c7 : 25 * (N : ℝ) * (6 * (n : ℝ)) * ((N ^ 2 - 1 : ℕ) : ℝ) *
      (256 * (n : ℝ) ^ 3 + 1) ≤ β ^ 2) :
    let D : ℕ := N ^ 2 - 1
    0 < boxTileSurfPartFn N m β ∧
    boxTilePartFn N m β ≤
      Real.exp ((256 * (D : ℝ) + 6) * (n : ℝ) ^ 3 * Real.log β) * boxTileSurfPartFn N m β ∧
    C_tile / boxTilePartFn N m β ≤
      Real.exp ((256 * (D : ℝ) + 3) * (n : ℝ) ^ 3 * Real.log β) ∧
    (∫ V in {V : BoxNonTreeLink m → SUN N |
        (tileGoodCoeff N / 2) * (n : ℝ) ^ 4 * Real.log β < boxTileAction β m V},
        Real.exp ((1 / 2 : ℝ) * boxTileAction β m V) ∂(boxTileProbMeasure N m β)) ≤ 1 := by
  intro D
  have hlog_gt1 : 1 < Real.log β := (Real.log_exp 1) ▸ Real.log_lt_log (Real.exp_pos 1) hβ_e
  have hDr_nn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
  have hn3_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := by
    have : 1 ≤ n ^ 3 := Nat.one_le_pow 3 n (by omega)
    exact_mod_cast this
  let A : ℝ := tileGoodCoeff N
  have hS_cont : Continuous (boxTileAction (N := N) β m) := continuous_boxTileAction β m
  have hexp_int : Integrable (fun V : BoxNonTreeLink m → SUN N =>
      Real.exp (-boxTileAction β m V)) (boxTileHaar N m) :=
    (Real.continuous_exp.comp hS_cont.neg).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsurf_coarse :
      Real.exp (-((64 * (D : ℝ) + 48) * (n : ℝ) ^ 4 * Real.log β)) ≤
        boxTileSurfPartFn N m β :=
    boxTileSurfPartFn_coarse_ge hN hm_le hβ_e h_tiny
  have hsurf_pos : 0 < boxTileSurfPartFn N m β :=
    lt_of_lt_of_le (Real.exp_pos _) hsurf_coarse
  have hsurf_le_part : boxTileSurfPartFn N m β ≤ boxTilePartFn N m β := by
    unfold boxTileSurfPartFn boxTilePartFn
    rw [← setIntegral_univ (μ := boxTileHaar N m)]
    exact setIntegral_mono_set hexp_int.integrableOn
      (Eventually.of_forall fun _ => le_of_lt (Real.exp_pos _))
      (Eventually.of_forall fun _ _ => Set.mem_univ _)
  let Ω_bad : Set (BoxNonTreeLink m → SUN N) :=
    {V | (A / 2) * (n : ℝ) ^ 4 * Real.log β < boxTileAction β m V}
  have hbad_meas : MeasurableSet Ω_bad :=
    (isOpen_lt continuous_const hS_cont).measurableSet
  have hZ_bad_le_surf :
      (∫ V in Ω_bad, Real.exp (-boxTileAction β m V) ∂(boxTileHaar N m)) ≤
        boxTileSurfPartFn N m β := by
    have h1 : (∫ V in Ω_bad, Real.exp (-boxTileAction β m V) ∂(boxTileHaar N m)) ≤
        Real.exp (-((A / 2) * (n : ℝ) ^ 4 * Real.log β)) := by
      have hu : (∫ _V : BoxNonTreeLink m → SUN N,
          Real.exp (-((A / 2) * (n : ℝ) ^ 4 * Real.log β)) ∂(boxTileHaar N m)) =
          Real.exp (-((A / 2) * (n : ℝ) ^ 4 * Real.log β)) := by
        rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
      rw [← hu, ← setIntegral_univ (μ := boxTileHaar N m)]
      exact le_trans
        (setIntegral_mono_on hexp_int.integrableOn (integrable_const _).integrableOn hbad_meas
          fun V hV => Real.exp_le_exp.mpr (by
            have hlt : (A / 2) * (n : ℝ) ^ 4 * Real.log β < boxTileAction β m V := hV
            linarith))
        (setIntegral_mono_set (integrable_const _).integrableOn
          (Eventually.of_forall fun _ => le_of_lt (Real.exp_pos _))
          (Eventually.of_forall fun _ _ => Set.mem_univ _))
    refine le_trans h1 (le_trans ?_ hsurf_coarse)
    apply Real.exp_le_exp.mpr
    have hA_def : A = 300 * (D : ℝ) + 300 := rfl
    have hn4log_nn : 0 ≤ (n : ℝ) ^ 4 * Real.log β := by positivity
    nlinarith
  have hbad_expmom :
      (∫ V in Ω_bad, Real.exp ((1 / 2 : ℝ) * boxTileAction β m V)
          ∂(boxTileProbMeasure N m β)) ≤ 1 := by
    have hind_eq :
        (∫ V in Ω_bad, Real.exp ((1 / 2 : ℝ) * boxTileAction β m V)
            ∂(boxTileProbMeasure N m β)) =
          (∫ V, (Ω_bad.indicator (fun V => Real.exp ((1 / 2 : ℝ) * boxTileAction β m V)) V) *
              Real.exp (-boxTileAction β m V) ∂(boxTileHaar N m)) /
            boxTilePartFn N m β := by
      rw [← integral_indicator hbad_meas, integral_boxTileProbMeasure]
    rw [hind_eq, div_le_one (boxTilePartFn_pos N m β)]
    have hpt : ∀ V : BoxNonTreeLink m → SUN N,
        (Ω_bad.indicator (fun V => Real.exp ((1 / 2 : ℝ) * boxTileAction β m V)) V) *
          Real.exp (-boxTileAction β m V) ≤
          Real.exp (-((A / 4) * (n : ℝ) ^ 4 * Real.log β)) := by
      intro V
      by_cases hV : V ∈ Ω_bad
      · rw [Set.indicator_of_mem hV, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hlt : (A / 2) * (n : ℝ) ^ 4 * Real.log β < boxTileAction β m V := hV
        linarith
      · rw [Set.indicator_of_notMem hV, zero_mul]
        exact le_of_lt (Real.exp_pos _)
    have hint_lhs : Integrable (fun V : BoxNonTreeLink m → SUN N =>
        (Ω_bad.indicator (fun V => Real.exp ((1 / 2 : ℝ) * boxTileAction β m V)) V) *
          Real.exp (-boxTileAction β m V)) (boxTileHaar N m) := by
      have heq_fn : (fun V : BoxNonTreeLink m → SUN N =>
          (Ω_bad.indicator (fun V => Real.exp ((1 / 2 : ℝ) * boxTileAction β m V)) V) *
            Real.exp (-boxTileAction β m V)) =
          Ω_bad.indicator (fun V =>
            Real.exp ((1 / 2 : ℝ) * boxTileAction β m V) * Real.exp (-boxTileAction β m V)) := by
        ext V
        by_cases hV : V ∈ Ω_bad
        · rw [Set.indicator_of_mem hV, Set.indicator_of_mem hV]
        · rw [Set.indicator_of_notMem hV, Set.indicator_of_notMem hV, zero_mul]
      rw [heq_fn]
      exact (((Real.continuous_exp.comp (continuous_const.mul hS_cont)).mul
        (Real.continuous_exp.comp hS_cont.neg)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).indicator hbad_meas
    calc
      (∫ V, (Ω_bad.indicator (fun V => Real.exp ((1 / 2 : ℝ) * boxTileAction β m V)) V) *
          Real.exp (-boxTileAction β m V) ∂(boxTileHaar N m))
          ≤ ∫ _V : BoxNonTreeLink m → SUN N,
              Real.exp (-((A / 4) * (n : ℝ) ^ 4 * Real.log β)) ∂(boxTileHaar N m) :=
            integral_mono hint_lhs (integrable_const _) hpt
      _ = Real.exp (-((A / 4) * (n : ℝ) ^ 4 * Real.log β)) := by
            rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
      _ ≤ Real.exp (-((64 * (D : ℝ) + 48) * (n : ℝ) ^ 4 * Real.log β)) := by
            apply Real.exp_le_exp.mpr
            have hA_def : A = 300 * (D : ℝ) + 300 := rfl
            have hn4log_nn : 0 ≤ (n : ℝ) ^ 4 * Real.log β := by positivity
            nlinarith
      _ ≤ boxTilePartFn N m β := le_trans hsurf_coarse hsurf_le_part
  let Ω_good : Set (BoxNonTreeLink m → SUN N) :=
    {V | boxTileAction β m V ≤ (A / 2) * (n : ℝ) ^ 4 * Real.log β}
  have hgood_meas : MeasurableSet Ω_good :=
    (isClosed_le hS_cont continuous_const).measurableSet
  have hZ_good_le :
      (∫ V in Ω_good, Real.exp (-boxTileAction β m V) ∂(boxTileHaar N m)) ≤
        Real.exp 2 * C_tile :=
    boxTile_goodPart_le_Ctile hN hm hm_le hn4 hβ_e hr_pos hr_le1 hδ_pos hCjac_pos hCtile_pos
      hV_open hball_V hexp_inv hV_inv hj_bounds h_bridge h_c4 h_c5 h_c6a h_c6b
  have hsurf_gauss :
      C_tile * Real.exp (-((256 * (D : ℝ) + 3) * (n : ℝ) ^ 3 * Real.log β)) ≤
        boxTileSurfPartFn N m β :=
    boxTileSurfPartFn_gauss_ge_Ctile hN hm hm_le hn4 hβ_e hr_pos hδ_pos hCjac_pos hCtile_pos
      hj_bounds h_bridge h_c4 h_c5 h_c6a h_c6b h_c7
  have hZ_split : boxTilePartFn N m β =
      (∫ V in Ω_good, Real.exp (-boxTileAction β m V) ∂(boxTileHaar N m)) +
        (∫ V in Ω_bad, Real.exp (-boxTileAction β m V) ∂(boxTileHaar N m)) := by
    have hcompl : Ω_goodᶜ = Ω_bad := by
      ext V
      show ¬ (boxTileAction β m V ≤ (A / 2) * (n : ℝ) ^ 4 * Real.log β) ↔
        (A / 2) * (n : ℝ) ^ 4 * Real.log β < boxTileAction β m V
      exact not_le
    unfold boxTilePartFn
    rw [← hcompl]
    exact (integral_add_compl hgood_meas hexp_int).symm
  have hCtile_ratio_surf :
      C_tile ≤ Real.exp ((256 * (D : ℝ) + 3) * (n : ℝ) ^ 3 * Real.log β) *
        boxTileSurfPartFn N m β := by
    have hmul := mul_le_mul_of_nonneg_left hsurf_gauss
      (le_of_lt (Real.exp_pos ((256 * (D : ℝ) + 3) * (n : ℝ) ^ 3 * Real.log β)))
    have hcancel : Real.exp ((256 * (D : ℝ) + 3) * (n : ℝ) ^ 3 * Real.log β) *
        (C_tile * Real.exp (-((256 * (D : ℝ) + 3) * (n : ℝ) ^ 3 * Real.log β))) = C_tile := by
      rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    rwa [hcancel] at hmul
  have hpart_le_surf :
      boxTilePartFn N m β ≤
        Real.exp ((256 * (D : ℝ) + 6) * (n : ℝ) ^ 3 * Real.log β) * boxTileSurfPartFn N m β := by
    rw [hZ_split]
    have hgood_surf : (∫ V in Ω_good, Real.exp (-boxTileAction β m V) ∂(boxTileHaar N m)) ≤
        Real.exp ((256 * (D : ℝ) + 5) * (n : ℝ) ^ 3 * Real.log β) * boxTileSurfPartFn N m β := by
      calc
        _ ≤ Real.exp 2 * C_tile := hZ_good_le
        _ ≤ Real.exp 2 * (Real.exp ((256 * (D : ℝ) + 3) * (n : ℝ) ^ 3 * Real.log β) *
              boxTileSurfPartFn N m β) :=
              mul_le_mul_of_nonneg_left hCtile_ratio_surf (le_of_lt (Real.exp_pos 2))
        _ = (Real.exp (2 + (256 * (D : ℝ) + 3) * (n : ℝ) ^ 3 * Real.log β)) *
              boxTileSurfPartFn N m β := by rw [← mul_assoc, ← Real.exp_add]
        _ ≤ Real.exp ((256 * (D : ℝ) + 5) * (n : ℝ) ^ 3 * Real.log β) *
              boxTileSurfPartFn N m β :=
              mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith))
                (le_of_lt hsurf_pos)
    have h1_add :
        Real.exp ((256 * (D : ℝ) + 5) * (n : ℝ) ^ 3 * Real.log β) + 1 ≤
          Real.exp ((256 * (D : ℝ) + 6) * (n : ℝ) ^ 3 * Real.log β) := by
      have he1 : (2 : ℝ) ≤ Real.exp ((n : ℝ) ^ 3 * Real.log β) :=
        le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1)
          (Real.exp_le_exp.mpr (by nlinarith))
      have hpos_e : 1 ≤ Real.exp ((256 * (D : ℝ) + 5) * (n : ℝ) ^ 3 * Real.log β) :=
        Real.one_le_exp (by positivity)
      have hsplit_e : Real.exp ((256 * (D : ℝ) + 6) * (n : ℝ) ^ 3 * Real.log β) =
          Real.exp ((256 * (D : ℝ) + 5) * (n : ℝ) ^ 3 * Real.log β) *
            Real.exp ((n : ℝ) ^ 3 * Real.log β) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hsplit_e]
      nlinarith
    calc
      (∫ V in Ω_good, Real.exp (-boxTileAction β m V) ∂(boxTileHaar N m)) +
          (∫ V in Ω_bad, Real.exp (-boxTileAction β m V) ∂(boxTileHaar N m))
          ≤ Real.exp ((256 * (D : ℝ) + 5) * (n : ℝ) ^ 3 * Real.log β) *
              boxTileSurfPartFn N m β + boxTileSurfPartFn N m β :=
            add_le_add hgood_surf hZ_bad_le_surf
      _ = (Real.exp ((256 * (D : ℝ) + 5) * (n : ℝ) ^ 3 * Real.log β) + 1) *
            boxTileSurfPartFn N m β := by ring
      _ ≤ Real.exp ((256 * (D : ℝ) + 6) * (n : ℝ) ^ 3 * Real.log β) *
            boxTileSurfPartFn N m β :=
            mul_le_mul_of_nonneg_right h1_add (le_of_lt hsurf_pos)
  have hCtile_div :
      C_tile / boxTilePartFn N m β ≤
        Real.exp ((256 * (D : ℝ) + 3) * (n : ℝ) ^ 3 * Real.log β) := by
    rw [div_le_iff₀ (boxTilePartFn_pos N m β)]
    exact le_trans hCtile_ratio_surf
      (mul_le_mul_of_nonneg_left hsurf_le_part (le_of_lt (Real.exp_pos _)))
  exact ⟨hsurf_pos, hpart_le_surf, hCtile_div, hbad_expmom⟩

private theorem boxLinearPlaqMat_sub {N : ℕ} {m : Fin 4 → ℕ} (hm : ∀ ν, 1 ≤ m ν)
    (p : BoxPlaquette m)
    (z₁ z₂ : Fin (Fintype.card (BoxNonTreeLink m)) × Fin (N ^ 2 - 1) → ℝ) :
    boxLinearPlaqMat (N := N) hm p z₁ - boxLinearPlaqMat (N := N) hm p z₂ =
      boxLinearPlaqMat (N := N) hm p (z₁ - z₂) := by
  unfold boxLinearPlaqMat suLinearPlaquetteMap
  have hcg : colorGaussianVec (N ^ 2 - 1) (fun k => boxImBasisVec hm k p) (z₁ - z₂) =
      colorGaussianVec (N ^ 2 - 1) (fun k => boxImBasisVec hm k p) z₁ -
        colorGaussianVec (N ^ 2 - 1) (fun k => boxImBasisVec hm k p) z₂ := by
    ext a
    unfold colorGaussianVec
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [hcg, suAlgOfCoord_sub, smul_sub, smul_sub]

private theorem boxTile_donskerVaradhan_badSet_bounds
    {N : ℕ} {m : Fin 4 → ℕ} {n : ℕ} (hn4 : 4 ≤ n)
    {β : ℝ} (hβ_e : Real.exp 1 < β)
    {r_m : (BoxNonTreeLink m → SUN N) → ℝ}
    (hr_cont : Continuous r_m) (hr_nn : ∀ V, 0 ≤ r_m V)
    (hr_int1 : (∫ V, r_m V ∂(boxTileProbMeasure N m β)) = 1)
    {B_kl : ℝ} (_hBkl_nn : 0 ≤ B_kl)
    (hr_kl : (∫ V, r_m V * Real.log (r_m V) ∂(boxTileProbMeasure N m β)) ≤ B_kl)
    (hbad_exp :
      (∫ V in {V : BoxNonTreeLink m → SUN N |
          (tileGoodCoeff N / 2) * (n : ℝ) ^ 4 * Real.log β < boxTileAction β m V},
          Real.exp ((1 / 2 : ℝ) * boxTileAction β m V) ∂(boxTileProbMeasure N m β)) ≤ 1) :
    let Ω_bad : Set (BoxNonTreeLink m → SUN N) :=
      {V | (tileGoodCoeff N / 2) * (n : ℝ) ^ 4 * Real.log β < boxTileAction β m V}
    (∫ V in Ω_bad, boxTileAction β m V * r_m V ∂(boxTileProbMeasure N m β)) ≤
      2 * (B_kl + 1) ∧
    (∫ V in Ω_bad, r_m V ∂(boxTileProbMeasure N m β)) ≤
      4 * (B_kl + 1) / (tileGoodCoeff N * (n : ℝ) ^ 4 * Real.log β) := by
  intro Ω_bad
  let μ₀ := boxTileProbMeasure N m β
  let A : ℝ := tileGoodCoeff N
  have hA_pos : 0 < A := by dsimp only [A, tileGoodCoeff]; positivity
  have hlog_gt1 : 1 < Real.log β := (Real.log_exp 1) ▸ Real.log_lt_log (Real.exp_pos 1) hβ_e
  have hn4_pos : (0 : ℝ) < (n : ℝ) ^ 4 := by
    have : 0 < n := by omega
    positivity
  have hS_cont : Continuous (boxTileAction (N := N) β m) := continuous_boxTileAction β m
  have hbad_meas : MeasurableSet Ω_bad :=
    (isOpen_lt continuous_const hS_cont).measurableSet
  obtain ⟨M_r, hMr⟩ := isCompact_univ.exists_bound_of_continuousOn hr_cont.continuousOn
  let M_bd : ℝ := max 1 M_r
  have hr_bd : ∀ V, r_m V ≤ M_bd := fun V =>
    le_trans ((Real.le_norm_self _).trans (hMr V (Set.mem_univ V))) (le_max_right 1 M_r)
  have hint_r : Integrable r_m μ₀ :=
    hr_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_rlog : Integrable (fun V => r_m V * Real.log (r_m V)) μ₀ :=
    integrable_mul_log_of_bounded hr_cont.measurable hr_nn (le_max_left 1 M_r) hr_bd
  have hint_Sr_bad : Integrable (Ω_bad.indicator fun V =>
      (1 / 2 : ℝ) * (boxTileAction β m V * r_m V)) μ₀ :=
    ((continuous_const.mul (hS_cont.mul hr_cont)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).indicator hbad_meas
  have hint_exp_bad : Integrable (Ω_bad.indicator fun V =>
      Real.exp ((1 / 2 : ℝ) * boxTileAction β m V)) μ₀ :=
    ((Real.continuous_exp.comp (continuous_const.mul hS_cont)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).indicator hbad_meas
  let f_diff : (BoxNonTreeLink m → SUN N) → ℝ := fun V => r_m V * Real.log (r_m V) - r_m V
  let f_tail : (BoxNonTreeLink m → SUN N) → ℝ :=
    fun V => 1 + Ω_bad.indicator (fun V => Real.exp ((1 / 2 : ℝ) * boxTileAction β m V)) V
  have hint_diff : Integrable f_diff μ₀ := hint_rlog.sub hint_r
  have hint_tail : Integrable f_tail μ₀ := (integrable_const (1 : ℝ)).add hint_exp_bad
  have hpt : ∀ V : BoxNonTreeLink m → SUN N,
      Ω_bad.indicator (fun V => (1 / 2 : ℝ) * (boxTileAction β m V * r_m V)) V ≤
        f_diff V + f_tail V := by
    intro V
    have hdv := mul_le_mul_log_sub_add_exp_local (hr_nn V)
      (Ω_bad.indicator (fun V => (1 / 2 : ℝ) * boxTileAction β m V) V)
    dsimp only [f_diff, f_tail]
    by_cases hV : V ∈ Ω_bad
    · rw [Set.indicator_of_mem hV] at hdv
      rw [Set.indicator_of_mem hV, Set.indicator_of_mem hV]
      linarith
    · rw [Set.indicator_of_notMem hV, mul_zero, Real.exp_zero] at hdv
      rw [Set.indicator_of_notMem hV, Set.indicator_of_notMem hV]
      linarith
  have hint_sum : Integrable (fun V => f_diff V + f_tail V) μ₀ := hint_diff.add hint_tail
  have hint_le := integral_mono hint_Sr_bad hint_sum hpt
  rw [integral_indicator hbad_meas, integral_const_mul,
      integral_add (f := f_diff) (g := f_tail) hint_diff hint_tail] at hint_le
  have hdiff_eq : (∫ V, f_diff V ∂μ₀) = (∫ V, r_m V * Real.log (r_m V) ∂μ₀) - ∫ V, r_m V ∂μ₀ :=
    integral_sub (f := fun V => r_m V * Real.log (r_m V)) (g := r_m) hint_rlog hint_r
  have htail_eq : (∫ V, f_tail V ∂μ₀) =
      1 + ∫ V in Ω_bad, Real.exp ((1 / 2 : ℝ) * boxTileAction β m V) ∂μ₀ := by
    dsimp only [f_tail]
    rw [integral_add (f := fun _ => (1 : ℝ))
          (g := Ω_bad.indicator fun V => Real.exp ((1 / 2 : ℝ) * boxTileAction β m V))
          (integrable_const (1 : ℝ)) hint_exp_bad,
        integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul,
        integral_indicator hbad_meas]
  rw [hdiff_eq, htail_eq] at hint_le
  have hact_le : (∫ V in Ω_bad, boxTileAction β m V * r_m V ∂μ₀) ≤ 2 * (B_kl + 1) := by
    linarith [hr_int1, hr_kl, hbad_exp]
  refine ⟨hact_le, ?_⟩
  have hden_pos : 0 < A * (n : ℝ) ^ 4 * Real.log β := by positivity
  rw [le_div_iff₀ hden_pos]
  have hSr_ge :
      ((A / 2) * (n : ℝ) ^ 4 * Real.log β) * (∫ V in Ω_bad, r_m V ∂μ₀) ≤
        ∫ V in Ω_bad, boxTileAction β m V * r_m V ∂μ₀ := by
    rw [← integral_const_mul]
    have hint1 : IntegrableOn (fun V => ((A / 2) * (n : ℝ) ^ 4 * Real.log β) * r_m V) Ω_bad μ₀ :=
      (hint_r.const_mul _).integrableOn
    have hint2 : IntegrableOn (fun V => boxTileAction β m V * r_m V) Ω_bad μ₀ :=
      ((hS_cont.mul hr_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).integrableOn
    refine setIntegral_mono_on hint1 hint2 hbad_meas fun V hV => ?_
    have hlt : (A / 2) * (n : ℝ) ^ 4 * Real.log β < boxTileAction β m V := hV
    exact mul_le_mul_of_nonneg_right (le_of_lt hlt) (hr_nn V)
  linarith

private theorem boxTile_gaussianBridge_integral_bounded
    {N : ℕ} (hN : 2 ≤ N)
    {m : Fin 4 → ℕ} (hm : ∀ ν, 1 ≤ m ν)
    {β r_chart C_tile : ℝ} (hCtile_pos : 0 < C_tile)
    {V_chart : Set (SUN N)} (hV_open : IsOpen V_chart)
    {j_haar : (Fin (N ^ 2 - 1) → ℝ) → ℝ} (hj_cont : Continuous j_haar)
    (hj_nn : ∀ x : Fin (N ^ 2 - 1) → ℝ, (∑ a, (x a) ^ 2) < r_chart ^ 2 → 0 ≤ j_haar x)
    (h_bridge : ∀ {F : (BoxNonTreeLink m → SUN N) → ℝ≥0∞}, Measurable F →
      (∫⁻ V in {V : BoxNonTreeLink m → SUN N | ∀ e, V e ∈ V_chart}, F V ∂(boxTileHaar N m)) =
        ENNReal.ofReal C_tile *
          ∫⁻ z in {z : Fin (Fintype.card (BoxNonTreeLink m)) × Fin (N ^ 2 - 1) → ℝ |
              ∀ e : BoxNonTreeLink m,
                (∑ a : Fin (N ^ 2 - 1), (boxChartLinear hm N β z e a) ^ 2) < r_chart ^ 2},
            ENNReal.ofReal
              ((∏ e : BoxNonTreeLink m, j_haar (boxChartLinear hm N β z e)) *
                Real.exp ((1 / 2 : ℝ) * ∑ i, (z i) ^ 2)) *
              F (boxExpMap (le_trans (by decide) hN) hm β z)
            ∂(stdNormalPi (Fin (Fintype.card (BoxNonTreeLink m)) × Fin (N ^ 2 - 1))))
    {w_V : (BoxNonTreeLink m → SUN N) → ℝ}
    (hwV_cont : Continuous w_V) (hwV_nn : ∀ V, 0 ≤ w_V V)
    (hwV_supp : ∀ V, w_V V ≠ 0 → ∀ e, V e ∈ V_chart)
    {w_z : (Fin (Fintype.card (BoxNonTreeLink m)) × Fin (N ^ 2 - 1) → ℝ) → ℝ}
    (hwz_cont : Continuous w_z) (hwz_nn : ∀ z, 0 ≤ w_z z)
    {M_wz : ℝ} (hwz_bd : ∀ z, w_z z ≤ M_wz)
    (hwz_supp : ∀ z, w_z z ≠ 0 →
      ∀ e : BoxNonTreeLink m,
        (∑ a : Fin (N ^ 2 - 1), (boxChartLinear hm N β z e a) ^ 2) < r_chart ^ 2)
    (hwz_eq : ∀ z,
      (∀ e : BoxNonTreeLink m,
        (∑ a : Fin (N ^ 2 - 1), (boxChartLinear hm N β z e a) ^ 2) < r_chart ^ 2) →
      w_z z =
        (C_tile / boxTilePartFn N m β) *
          (∏ e : BoxNonTreeLink m, j_haar (boxChartLinear hm N β z e)) *
          Real.exp ((1 / 2 : ℝ) * (∑ i, (z i) ^ 2) -
            boxTileAction β m (boxExpMap (le_trans (by decide) hN) hm β z)) *
          w_V (boxExpMap (le_trans (by decide) hN) hm β z))
    {H : (BoxNonTreeLink m → SUN N) → ℝ} (hH_meas : Measurable H)
    {M_H : ℝ} (hH_bd : ∀ V, |H V| ≤ M_H) :
    (∫ z, H (boxExpMap (le_trans (by decide) hN) hm β z) * w_z z
        ∂(stdNormalPi (Fin (Fintype.card (BoxNonTreeLink m)) × Fin (N ^ 2 - 1)))) =
      ∫ V, H V * w_V V ∂(boxTileProbMeasure N m β) := by
  have hN1 : 1 ≤ N := le_trans (by decide) hN
  let K : ℕ := Fintype.card (BoxNonTreeLink m)
  let D : ℕ := N ^ 2 - 1
  let γ := stdNormalPi (Fin K × Fin D)
  have _ : IsProbabilityMeasure γ := by unfold γ stdNormalPi; infer_instance
  have hZ_pos : 0 < boxTilePartFn N m β := boxTilePartFn_pos N m β
  have hS_cont : Continuous (boxTileAction (N := N) β m) := continuous_boxTileAction β m
  have hexpMap_cont : Continuous (boxExpMap hN1 hm β) := by
    refine continuous_pi fun e => (continuous_sunExpCoord hN1).comp ?_
    refine continuous_pi fun a => ?_
    unfold boxChartLinear
    have hlin : Continuous (fun w : Fin K → ℝ => boxOrthonormalToNonTreeEquiv hm w e) :=
      (continuous_apply e).comp
        (boxOrthonormalToNonTreeEquiv hm).toContinuousLinearEquiv.continuous
    exact continuous_const.mul (hlin.comp (continuous_pi fun k => continuous_apply (k, a)))
  have hj_prod_cont : Continuous (fun z : Fin K × Fin D → ℝ =>
      ∏ e : BoxNonTreeLink m, j_haar (boxChartLinear hm N β z e)) := by
    refine continuous_finsetProd Finset.univ fun e _ => hj_cont.comp ?_
    refine continuous_pi fun a => ?_
    unfold boxChartLinear
    have hlin : Continuous (fun w : Fin K → ℝ => boxOrthonormalToNonTreeEquiv hm w e) :=
      (continuous_apply e).comp
        (boxOrthonormalToNonTreeEquiv hm).toContinuousLinearEquiv.continuous
    exact continuous_const.mul (hlin.comp (continuous_pi fun k => continuous_apply (k, a)))
  obtain ⟨M_wV, hMwV⟩ := isCompact_univ.exists_bound_of_continuousOn hwV_cont.continuousOn
  obtain ⟨M_exp, hMexp⟩ := isCompact_univ.exists_bound_of_continuousOn
    (Real.continuous_exp.comp hS_cont.neg).continuousOn
  have h_nn : ∀ {Φ : (BoxNonTreeLink m → SUN N) → ℝ} {C_Φ : ℝ},
      Measurable Φ → (∀ V, 0 ≤ Φ V) → (∀ V, Φ V ≤ C_Φ) → 0 ≤ C_Φ →
        (∫ z, Φ (boxExpMap hN1 hm β z) * w_z z ∂γ) =
          ∫ V, Φ V * w_V V ∂(boxTileProbMeasure N m β) := by
    intro Φ C_Φ hΦ_meas hΦ_nn hΦ_bd hCΦ_nn
    have hΦwz_int : Integrable (fun z => Φ (boxExpMap hN1 hm β z) * w_z z) γ := by
      refine Integrable.of_bound
        ((hΦ_meas.comp hexpMap_cont.measurable).mul hwz_cont.measurable).aestronglyMeasurable
        (C_Φ * max 0 M_wz) (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hΦ_nn _) (hwz_nn z))]
      exact mul_le_mul (hΦ_bd _) (le_trans (hwz_bd z) (le_max_right 0 M_wz)) (hwz_nn z) hCΦ_nn
    rw [integral_boxTileProbMeasure]
    have hV_int : Integrable (fun V =>
        (Φ V * w_V V) * Real.exp (-boxTileAction β m V)) (boxTileHaar N m) := by
      refine Integrable.of_bound
        ((hΦ_meas.mul hwV_cont.measurable).mul
          (Real.continuous_exp.comp hS_cont.neg).measurable).aestronglyMeasurable
        (C_Φ * max 0 M_wV * max 0 M_exp) (Eventually.of_forall fun V => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (mul_nonneg (hΦ_nn V) (hwV_nn V)) (le_of_lt (Real.exp_pos _)))]
      have hw1 : w_V V ≤ max 0 M_wV :=
        le_trans ((Real.le_norm_self _).trans (hMwV V (Set.mem_univ V))) (le_max_right 0 M_wV)
      have he1 : Real.exp (-boxTileAction β m V) ≤ max 0 M_exp :=
        le_trans ((Real.le_norm_self _).trans (hMexp V (Set.mem_univ V))) (le_max_right 0 M_exp)
      exact mul_le_mul (mul_le_mul (hΦ_bd V) hw1 (hwV_nn V) hCΦ_nn) he1
        (le_of_lt (Real.exp_pos _)) (mul_nonneg hCΦ_nn (le_max_left 0 M_wV))
    rw [integral_eq_lintegral_of_nonneg_ae
          (Eventually.of_forall fun z => mul_nonneg (hΦ_nn _) (hwz_nn z))
          hΦwz_int.aestronglyMeasurable,
        integral_eq_lintegral_of_nonneg_ae
          (Eventually.of_forall fun V =>
            mul_nonneg (mul_nonneg (hΦ_nn V) (hwV_nn V)) (le_of_lt (Real.exp_pos _)))
          hV_int.aestronglyMeasurable]
    let F_enn : (BoxNonTreeLink m → SUN N) → ℝ≥0∞ :=
      fun V => ENNReal.ofReal ((Φ V * w_V V) * Real.exp (-boxTileAction β m V))
    have hF_meas : Measurable F_enn :=
      ENNReal.measurable_ofReal.comp
        ((hΦ_meas.mul hwV_cont.measurable).mul (Real.continuous_exp.comp hS_cont.neg).measurable)
    let V_set : Set (BoxNonTreeLink m → SUN N) := {V | ∀ e : BoxNonTreeLink m, V e ∈ V_chart}
    have hVset_meas : MeasurableSet V_set := by
      have h1 : V_set =
          ⋂ e : BoxNonTreeLink m, (fun V : BoxNonTreeLink m → SUN N => V e) ⁻¹' V_chart := by
        ext V; simp only [V_set, Set.mem_iInter, Set.mem_preimage]; rfl
      rw [h1]
      exact MeasurableSet.iInter fun e => hV_open.measurableSet.preimage (measurable_pi_apply e)
    have hV_restr : (∫⁻ V, F_enn V ∂(boxTileHaar N m)) =
        ∫⁻ V in V_set, F_enn V ∂(boxTileHaar N m) := by
      rw [← lintegral_indicator hVset_meas]
      refine lintegral_congr fun V => ?_
      by_cases hwnz : w_V V = 0
      · have hF0 : F_enn V = 0 := by
          dsimp only [F_enn]; rw [hwnz, mul_zero, zero_mul, ENNReal.ofReal_zero]
        by_cases hv : V ∈ V_set
        · rw [Set.indicator_of_mem hv]
        · rw [Set.indicator_of_notMem hv, hF0]
      · have hmemV : V ∈ V_set := hwV_supp V hwnz
        rw [Set.indicator_of_mem hmemV]
    let B_z : Set (Fin K × Fin D → ℝ) :=
      {z | ∀ e : BoxNonTreeLink m,
        (∑ a : Fin D, (boxChartLinear hm N β z e a) ^ 2) < r_chart ^ 2}
    have hBz_meas : MeasurableSet B_z := by
      have h1 : B_z = ⋂ e : BoxNonTreeLink m,
          {z : Fin K × Fin D → ℝ |
            (∑ a : Fin D, (boxChartLinear hm N β z e a) ^ 2) < r_chart ^ 2} := by
        ext z; simp only [B_z, Set.mem_iInter]; rfl
      rw [h1]
      refine MeasurableSet.iInter fun e => ?_
      have hc : Continuous (fun z : Fin K × Fin D → ℝ =>
          ∑ a : Fin D, (boxChartLinear hm N β z e a) ^ 2) := by
        refine continuous_finsetSum Finset.univ fun a _ => ?_
        unfold boxChartLinear
        have hlin : Continuous (fun w : Fin K → ℝ => boxOrthonormalToNonTreeEquiv hm w e) :=
          (continuous_apply e).comp
            (boxOrthonormalToNonTreeEquiv hm).toContinuousLinearEquiv.continuous
        exact (continuous_const.mul (hlin.comp (continuous_pi fun k => continuous_apply (k, a)))).pow 2
      exact (isOpen_lt hc continuous_const).measurableSet
    have hint_z_meas : Measurable (fun z : Fin K × Fin D → ℝ =>
        ENNReal.ofReal ((∏ e : BoxNonTreeLink m, j_haar (boxChartLinear hm N β z e)) *
            Real.exp ((1 / 2 : ℝ) * ∑ i, (z i) ^ 2)) *
          F_enn (boxExpMap hN1 hm β z)) := by
      have hc_jac : Continuous (fun z : Fin K × Fin D → ℝ =>
          (∏ e : BoxNonTreeLink m, j_haar (boxChartLinear hm N β z e)) *
            Real.exp ((1 / 2 : ℝ) * ∑ i, (z i) ^ 2)) :=
        hj_prod_cont.mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).pow 2)))
      exact (ENNReal.measurable_ofReal.comp hc_jac.measurable).mul (hF_meas.comp hexpMap_cont.measurable)
    have hz_lint :
        (∫⁻ z, ENNReal.ofReal (Φ (boxExpMap hN1 hm β z) * w_z z) ∂γ) =
          ENNReal.ofReal ((boxTilePartFn N m β)⁻¹) * (∫⁻ V in V_set, F_enn V ∂(boxTileHaar N m)) := by
      rw [h_bridge hF_meas, ← mul_assoc,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr (le_of_lt hZ_pos)),
        ← lintegral_const_mul _ hint_z_meas,
        ← lintegral_indicator hBz_meas]
      refine lintegral_congr fun z => ?_
      by_cases hz : z ∈ B_z
      · rw [Set.indicator_of_mem hz, hwz_eq z hz]
        have hj_prod_nn : 0 ≤ ∏ e : BoxNonTreeLink m, j_haar (boxChartLinear hm N β z e) :=
          Finset.prod_nonneg fun e _ => hj_nn _ (hz e)
        dsimp only [F_enn]
        rw [← ENNReal.ofReal_mul (mul_nonneg hj_prod_nn (le_of_lt (Real.exp_pos _))),
            ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr (le_of_lt hZ_pos)) (le_of_lt hCtile_pos))]
        congr 1
        rw [sub_eq_add_neg, Real.exp_add]
        ring
      · rw [Set.indicator_of_notMem hz]
        have hwz0 : w_z z = 0 := by
          by_contra hne
          exact hz (hwz_supp z hne)
        rw [hwz0, mul_zero, ENNReal.ofReal_zero]
    change (∫⁻ z, ENNReal.ofReal (Φ (boxExpMap hN1 hm β z) * w_z z) ∂γ).toReal =
      (∫⁻ V, F_enn V ∂(boxTileHaar N m)).toReal / boxTilePartFn N m β
    rw [hV_restr, hz_lint,
      ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (inv_nonneg.mpr (le_of_lt hZ_pos)),
      div_eq_inv_mul]
  let C_s : ℝ := max 0 M_H
  have hCs_nn : 0 ≤ C_s := le_max_left 0 M_H
  have hshift_nn : ∀ V, 0 ≤ H V + C_s := fun V => by
    have h1 : |H V| ≤ C_s := le_trans (hH_bd V) (le_max_right 0 M_H)
    linarith [(abs_le.mp h1).1]
  have hshift_bd : ∀ V, H V + C_s ≤ 2 * C_s := fun V => by
    have h1 : |H V| ≤ C_s := le_trans (hH_bd V) (le_max_right 0 M_H)
    linarith [(abs_le.mp h1).2]
  have h_shifted := h_nn (hH_meas.add measurable_const) hshift_nn hshift_bd (by linarith)
  have h_const := h_nn (measurable_const : Measurable fun _ : BoxNonTreeLink m → SUN N => C_s)
    (fun _ => hCs_nn) (fun _ => le_refl C_s) hCs_nn
  have hint_wz : Integrable w_z γ := by
    refine Integrable.of_bound hwz_cont.aestronglyMeasurable (max 0 M_wz)
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hwz_nn z)]
    exact le_trans (hwz_bd z) (le_max_right 0 M_wz)
  have hint_Hwz : Integrable (fun z => H (boxExpMap hN1 hm β z) * w_z z) γ := by
    refine Integrable.of_bound
      ((hH_meas.comp hexpMap_cont.measurable).mul hwz_cont.measurable).aestronglyMeasurable
      (C_s * max 0 M_wz) (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hwz_nn z)]
    exact mul_le_mul (le_trans (hH_bd _) (le_max_right 0 M_H))
      (le_trans (hwz_bd z) (le_max_right 0 M_wz)) (hwz_nn z) hCs_nn
  have hint_wV : Integrable (fun V => C_s * w_V V) (boxTileProbMeasure N m β) :=
    (continuous_const.mul hwV_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_HwV : Integrable (fun V => H V * w_V V) (boxTileProbMeasure N m β) := by
    refine Integrable.of_bound (hH_meas.mul hwV_cont.measurable).aestronglyMeasurable
      (C_s * max 0 M_wV) (Eventually.of_forall fun V => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hwV_nn V)]
    exact mul_le_mul (le_trans (hH_bd V) (le_max_right 0 M_H))
      (le_trans ((Real.le_norm_self _).trans (hMwV V (Set.mem_univ V))) (le_max_right 0 M_wV))
      (hwV_nn V) hCs_nn
  have hsh_lhs : (∫ z, (H (boxExpMap hN1 hm β z) + C_s) * w_z z ∂γ) =
      (∫ z, H (boxExpMap hN1 hm β z) * w_z z ∂γ) + ∫ z, C_s * w_z z ∂γ := by
    have hcongr : (fun z => (H (boxExpMap hN1 hm β z) + C_s) * w_z z) =
        fun z => H (boxExpMap hN1 hm β z) * w_z z + C_s * w_z z := by ext z; ring
    rw [hcongr]
    exact integral_add (f := fun z => H (boxExpMap hN1 hm β z) * w_z z)
      (g := fun z => C_s * w_z z) hint_Hwz (hint_wz.const_mul C_s)
  have hsh_rhs : (∫ V, (H V + C_s) * w_V V ∂(boxTileProbMeasure N m β)) =
      (∫ V, H V * w_V V ∂(boxTileProbMeasure N m β)) +
        ∫ V, C_s * w_V V ∂(boxTileProbMeasure N m β) := by
    have hcongr : (fun V => (H V + C_s) * w_V V) =
        fun V => H V * w_V V + C_s * w_V V := by ext V; ring
    rw [hcongr]
    exact integral_add (f := fun V => H V * w_V V) (g := fun V => C_s * w_V V) hint_HwV hint_wV
  change (∫ z, (H (boxExpMap hN1 hm β z) + C_s) * w_z z ∂γ) =
    ∫ V, (H V + C_s) * w_V V ∂(boxTileProbMeasure N m β) at h_shifted
  change (∫ z, C_s * w_z z ∂γ) = ∫ V, C_s * w_V V ∂(boxTileProbMeasure N m β) at h_const
  linarith [h_shifted, hsh_lhs, hsh_rhs, h_const]

private theorem abstract_bernoulli_l2_gluing
    {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {μ₀ : Measure X} [IsProbabilityMeasure μ₀]
    {r χ : X → ℝ} (hr_cont : Continuous r) (hr_nn : ∀ x, 0 ≤ r x)
    (hr_int : (∫ x, r x ∂μ₀) = 1)
    (hχ_cont : Continuous χ) (_hχ_nn : ∀ x, 0 ≤ χ x) (hχ_le1 : ∀ x, χ x ≤ 1)
    (hZg_pos : 0 < ∫ x, χ x * r x ∂μ₀)
    {Ω_T : Type} [MeasurableSpace Ω_T] {P_T : Measure Ω_T} [IsProbabilityMeasure P_T]
    {Z : Ω_T → (ι → ℝ)} {V_good : Ω_T → X}
    (hZ_meas : Measurable Z) (hVg_meas : Measurable V_good)
    (hZ_mp : MeasurePreserving Z P_T (stdNormalPi ι))
    (hgood_marg : ∀ {H : X → ℝ}, Continuous H →
      (∫ x, χ x * r x ∂μ₀) * (∫ ω, H (V_good ω) ∂P_T) =
        ∫ x, H x * (χ x * r x) ∂μ₀)
    {L : X → (ι → ℝ) → ℝ} (hL_nn : ∀ x z, 0 ≤ L x z)
    (hL_meas : ∀ {Ω' : Type} [MeasurableSpace Ω'] {fX : Ω' → X} {fZ : Ω' → (ι → ℝ)},
      Measurable fX → Measurable fZ → Measurable (fun ω => L (fX ω) (fZ ω)))
    {A_x : X → ℝ} (hAx_cont : Continuous A_x) (hAx_nn : ∀ x, 0 ≤ A_x x)
    {c_z : ℝ} (_hcz_nn : 0 ≤ c_z)
    (hL_dom : ∀ x z, L x z ≤ A_x x + c_z * ∑ i : ι, (z i) ^ 2)
    {B_good : ℝ}
    (hgood_int : Integrable (fun ω => L (V_good ω) (Z ω)) P_T)
    (hgood_err : (∫ ω, L (V_good ω) (Z ω) ∂P_T) ≤ B_good) :
    let Z_g : ℝ := ∫ x, χ x * r x ∂μ₀
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (π_X : Ω → X) (π_Z : Ω → (ι → ℝ)),
      Measurable π_X ∧ Measurable π_Z ∧
      MeasurePreserving π_Z P (stdNormalPi ι) ∧
      (∀ {H : X → ℝ}, Continuous H → (∫ ω, H (π_X ω) ∂P) = ∫ x, H x * r x ∂μ₀) ∧
      (∫ ω, L (π_X ω) (π_Z ω) ∂P) ≤
        Z_g * B_good + (∫ x, (1 - χ x) * A_x x * r x ∂μ₀) +
          (1 - Z_g) * (c_z * (Fintype.card ι : ℝ)) := by
  intro Z_g
  have hint_r : Integrable r μ₀ :=
    hr_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_χr : Integrable (fun x => χ x * r x) μ₀ :=
    (hχ_cont.mul hr_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hZg_le1 : Z_g ≤ 1 := by
    rw [← hr_int]
    exact integral_mono hint_χr hint_r fun x =>
      by simpa only [one_mul] using mul_le_mul_of_nonneg_right (hχ_le1 x) (hr_nn x)
  rcases eq_or_lt_of_le hZg_le1 with hZg_eq1 | hZg_lt1
  · refine ⟨Ω_T, inferInstance, P_T, inferInstance, V_good, Z,
      hVg_meas, hZ_meas, hZ_mp, ?_, ?_⟩
    · intro H hH_cont
      have hgm : Z_g * (∫ ω, H (V_good ω) ∂P_T) = ∫ x, H x * (χ x * r x) ∂μ₀ := hgood_marg hH_cont
      rw [hZg_eq1, one_mul] at hgm
      rw [hgm]
      have hrem0 : (∫ x, (1 - χ x) * r x ∂μ₀) = 0 := by
        have h1 : (fun x => (1 - χ x) * r x) = fun x => r x - χ x * r x := by ext x; ring
        rw [h1, integral_sub hint_r hint_χr, hr_int]
        change 1 - Z_g = 0
        linarith
      obtain ⟨M_H, hMH⟩ := isCompact_univ.exists_bound_of_continuousOn hH_cont.continuousOn
      let C_H : ℝ := max 0 M_H
      have hremH0 : (∫ x, H x * ((1 - χ x) * r x) ∂μ₀) = 0 := by
        have hint_Hrem : Integrable (fun x => H x * ((1 - χ x) * r x)) μ₀ :=
          (hH_cont.mul ((continuous_const.sub hχ_cont).mul hr_cont)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hint_CHrem : Integrable (fun x => C_H * ((1 - χ x) * r x)) μ₀ :=
          (continuous_const.mul ((continuous_const.sub hχ_cont).mul hr_cont)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have h_abs : |∫ x, H x * ((1 - χ x) * r x) ∂μ₀| ≤
            ∫ x, C_H * ((1 - χ x) * r x) ∂μ₀ := by
          refine le_trans (abs_integral_le_integral_abs) ?_
          refine integral_mono hint_Hrem.abs hint_CHrem fun x => ?_
          rw [abs_mul, abs_of_nonneg (mul_nonneg (by linarith [hχ_le1 x]) (hr_nn x))]
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by linarith [hχ_le1 x]) (hr_nn x))
          exact le_trans (by simpa [Real.norm_eq_abs] using hMH x (Set.mem_univ x))
            (le_max_right 0 M_H)
        rw [integral_const_mul, hrem0, mul_zero] at h_abs
        exact abs_nonpos_iff.mp h_abs
      have hsplit : (fun x => H x * r x) =
          fun x => H x * (χ x * r x) + H x * ((1 - χ x) * r x) := by ext x; ring
      rw [hsplit, integral_add (f := fun x => H x * (χ x * r x))
        (g := fun x => H x * ((1 - χ x) * r x))
        ((hH_cont.mul (hχ_cont.mul hr_cont)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((hH_cont.mul ((continuous_const.sub hχ_cont).mul hr_cont)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)),
        hremH0, add_zero]
    · have hAx_int_nn : 0 ≤ ∫ x, (1 - χ x) * A_x x * r x ∂μ₀ :=
        integral_nonneg fun x =>
          mul_nonneg (mul_nonneg (by linarith [hχ_le1 x]) (hAx_nn x)) (hr_nn x)
      rw [hZg_eq1, one_mul, sub_self, zero_mul, add_zero]
      linarith [hgood_err]
  · have h1mZg_pos : 0 < 1 - Z_g := sub_pos.mpr hZg_lt1
    let d_rem : X → ℝ := fun x => ((1 - χ x) * r x) / (1 - Z_g)
    have hd_cont : Continuous d_rem :=
      ((continuous_const.sub hχ_cont).mul hr_cont).div_const _
    have hd_nn : ∀ x, 0 ≤ d_rem x := fun x =>
      div_nonneg (mul_nonneg (by linarith [hχ_le1 x]) (hr_nn x)) (le_of_lt h1mZg_pos)
    let μ_rem : Measure X := μ₀.withDensity (fun x => ENNReal.ofReal (d_rem x))
    have h_int_rem : ∀ F : X → ℝ,
        (∫ x, F x ∂μ_rem) = (∫ x, F x * ((1 - χ x) * r x) ∂μ₀) / (1 - Z_g) := by
      intro F
      dsimp only [μ_rem]
      have hmeas : AEMeasurable (fun x => ENNReal.ofReal (d_rem x)) μ₀ :=
        (ENNReal.continuous_ofReal.comp hd_cont).aemeasurable
      have hlt : ∀ᵐ x ∂μ₀, ENNReal.ofReal (d_rem x) < ∞ :=
        Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
      rw [integral_withDensity_eq_integral_toReal_smul₀ hmeas hlt]
      simp_rw [ENNReal.toReal_ofReal (hd_nn _), smul_eq_mul]
      calc
        (∫ x, d_rem x * F x ∂μ₀)
            = ∫ x, (F x * ((1 - χ x) * r x)) / (1 - Z_g) ∂μ₀ :=
              integral_congr_ae (Eventually.of_forall fun x => by dsimp only [d_rem]; ring)
        _ = (∫ x, F x * ((1 - χ x) * r x) ∂μ₀) / (1 - Z_g) := integral_div (1 - Z_g) _
    have _ : IsProbabilityMeasure μ_rem := by
      constructor
      have h1 := h_int_rem (fun _ => (1 : ℝ))
      simp only [integral_const, Measure.real, smul_eq_mul, mul_one, one_mul] at h1
      have hnum : (∫ x, (1 - χ x) * r x ∂μ₀) = 1 - Z_g := by
        have hfn : (fun x => (1 - χ x) * r x) = fun x => r x - χ x * r x := by ext x; ring
        rw [hfn, integral_sub hint_r hint_χr, hr_int]
      rw [hnum, div_self (ne_of_gt h1mZg_pos)] at h1
      have hfin : μ_rem Set.univ ≠ ∞ := by
        dsimp only [μ_rem]
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hd_cont.continuousOn
        refine ne_of_lt (lt_of_le_of_lt
          (b := ∫⁻ _x : X, ENNReal.ofReal C ∂μ₀)
          (lintegral_mono fun x => ENNReal.ofReal_le_ofReal
            ((Real.le_norm_self _).trans (hC x (Set.mem_univ x))))
          (by rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top))
      exact (ENNReal.toReal_eq_one_iff (μ_rem Set.univ)).mp h1
    let Ω : Type := (ℝ × Ω_T) × X
    let P₁ : Measure (ℝ × Ω_T) := unitIntervalMeasure.prod P_T
    let P : Measure Ω := P₁.prod μ_rem
    let π_Z : Ω → (ι → ℝ) := fun q => Z q.1.2
    let S_le : Set Ω := {q : Ω | q.1.1 ≤ Z_g}
    have hSle_meas : MeasurableSet S_le :=
      measurableSet_Iic.preimage (measurable_fst.comp measurable_fst)
    let π_X : Ω → X := S_le.piecewise (fun q => V_good q.1.2) (fun q => q.2)
    have hπX_meas : Measurable π_X :=
      Measurable.piecewise hSle_meas
        (hVg_meas.comp (measurable_snd.comp measurable_fst)) measurable_snd
    have hπZ_meas : Measurable π_Z :=
      hZ_meas.comp (measurable_snd.comp measurable_fst)
    have hπZ_mp : MeasurePreserving π_Z P (stdNormalPi ι) :=
      hZ_mp.comp (MeasureTheory.measurePreserving_snd.comp MeasureTheory.measurePreserving_fst)
    let ind_le : ℝ → ℝ := (Set.Iic Z_g).indicator fun _ => (1 : ℝ)
    let ind_gt : ℝ → ℝ := (Set.Ioi Z_g).indicator fun _ => (1 : ℝ)
    have hind_le_int_val : (∫ u, ind_le u ∂unitIntervalMeasure) = Z_g := by
      dsimp only [ind_le]
      rw [integral_indicator measurableSet_Iic, integral_const, Measure.real,
        Measure.restrict_apply_univ, unitIntervalMeasure_Iic (le_of_lt hZg_pos) (le_of_lt hZg_lt1),
        ENNReal.toReal_ofReal (le_of_lt hZg_pos), smul_eq_mul, mul_one]
    have hind_gt_int_val : (∫ u, ind_gt u ∂unitIntervalMeasure) = 1 - Z_g := by
      dsimp only [ind_gt]
      rw [integral_indicator measurableSet_Ioi, integral_const, Measure.real,
        Measure.restrict_apply_univ, unitIntervalMeasure_Ioi (le_of_lt hZg_pos) (le_of_lt hZg_lt1),
        ENNReal.toReal_ofReal (le_of_lt h1mZg_pos), smul_eq_mul, mul_one]
    have hind_le_int : Integrable ind_le unitIntervalMeasure :=
      (integrable_const (1 : ℝ)).indicator measurableSet_Iic
    have hind_gt_int : Integrable ind_gt unitIntervalMeasure :=
      (integrable_const (1 : ℝ)).indicator measurableSet_Ioi
    refine ⟨Ω, inferInstance, P, inferInstance, π_X, π_Z,
      hπX_meas, hπZ_meas, hπZ_mp, ?_, ?_⟩
    · intro H hH_cont
      have hpt_H : ∀ q : Ω,
          H (π_X q) =
            (ind_le q.1.1 * H (V_good q.1.2)) * (1 : ℝ) +
              (ind_gt q.1.1 * (1 : ℝ)) * H q.2 := by
        intro q
        by_cases hq : q.1.1 ≤ Z_g
        · have hmem : q ∈ S_le := hq
          have hmi : q.1.1 ∈ Set.Iic Z_g := hq
          have hni : q.1.1 ∉ Set.Ioi Z_g := not_lt.mpr hq
          dsimp only [π_X, ind_le, ind_gt]
          rw [Set.piecewise_eq_of_mem _ _ _ hmem,
              Set.indicator_of_mem hmi, Set.indicator_of_notMem hni]
          ring
        · have hnmem : q ∉ S_le := hq
          have hni : q.1.1 ∉ Set.Iic Z_g := hq
          have hgt : q.1.1 ∈ Set.Ioi Z_g := lt_of_not_ge hq
          dsimp only [π_X, ind_le, ind_gt]
          rw [Set.piecewise_eq_of_notMem _ _ _ hnmem,
              Set.indicator_of_notMem hni, Set.indicator_of_mem hgt]
          ring
      obtain ⟨M_H, hMH⟩ := isCompact_univ.exists_bound_of_continuousOn hH_cont.continuousOn
      have hHV_int : Integrable (fun ω => H (V_good ω)) P_T :=
        Integrable.of_bound (hH_cont.measurable.comp hVg_meas).aestronglyMeasurable M_H
          (Eventually.of_forall fun ω => hMH _ (Set.mem_univ _))
      have hHX_int : Integrable H μ_rem :=
        hH_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint_t1 : Integrable (fun q : Ω => (ind_le q.1.1 * H (V_good q.1.2)) * (1 : ℝ)) P :=
        (hind_le_int.mul_prod hHV_int).mul_prod (integrable_const (1 : ℝ))
      have hint_t2 : Integrable (fun q : Ω => (ind_gt q.1.1 * (1 : ℝ)) * H q.2) P :=
        (hind_gt_int.mul_prod (integrable_const (1 : ℝ))).mul_prod hHX_int
      simp_rw [hpt_H]
      rw [integral_add hint_t1 hint_t2,
          integral_prod_mul (μ := P₁) (ν := μ_rem)
            (fun p : ℝ × Ω_T => ind_le p.1 * H (V_good p.2)) (fun _ : X => (1 : ℝ)),
          integral_prod_mul (μ := unitIntervalMeasure) (ν := P_T)
            ind_le (fun ω : Ω_T => H (V_good ω)),
          integral_prod_mul (μ := P₁) (ν := μ_rem)
            (fun p : ℝ × Ω_T => ind_gt p.1 * (1 : ℝ)) H,
          integral_prod_mul (μ := unitIntervalMeasure) (ν := P_T)
            ind_gt (fun _ : Ω_T => (1 : ℝ))]
      simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul, mul_one]
      rw [hind_le_int_val, hind_gt_int_val, hgood_marg hH_cont, h_int_rem H,
          mul_div_cancel₀ _ (ne_of_gt h1mZg_pos)]
      have hsum_fn : (fun x => H x * (χ x * r x) + H x * ((1 - χ x) * r x)) =
          fun x => H x * r x := by ext x; ring
      rw [← integral_add (f := fun x => H x * (χ x * r x))
        (g := fun x => H x * ((1 - χ x) * r x))
        ((hH_cont.mul (hχ_cont.mul hr_cont)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((hH_cont.mul ((continuous_const.sub hχ_cont).mul hr_cont)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)),
        hsum_fn]
    · have hZsq_std := stdNormalPi_integral_sum_sq ι
      have hZsq_PT : Integrable (fun ω => c_z * ∑ i : ι, (Z ω i) ^ 2) P_T ∧
          (∫ ω, (c_z * ∑ i : ι, (Z ω i) ^ 2) ∂P_T) = c_z * (Fintype.card ι : ℝ) := by
        let g_sq : (ι → ℝ) → ℝ := fun z => c_z * ∑ i : ι, (z i) ^ 2
        have hg_meas : Measurable g_sq :=
          measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ =>
            (measurable_pi_apply i).pow_const 2)
        have hint : Integrable g_sq (stdNormalPi ι) := hZsq_std.1.const_mul c_z
        rw [← hZ_mp.map_eq] at hint
        have hint_comp : Integrable (fun ω => c_z * ∑ i : ι, (Z ω i) ^ 2) P_T :=
          (integrable_map_measure hg_meas.aestronglyMeasurable hZ_meas.aemeasurable).mp hint
        refine ⟨hint_comp, ?_⟩
        have hmap_eq : (∫ ω, g_sq (Z ω) ∂P_T) = ∫ z, g_sq z ∂(P_T.map Z) :=
          (integral_map hZ_meas.aemeasurable hg_meas.aestronglyMeasurable).symm
        dsimp only [g_sq] at hmap_eq
        rw [hmap_eq, hZ_mp.map_eq, integral_const_mul, hZsq_std.2]
      have hpt_L : ∀ q : Ω,
          L (π_X q) (π_Z q) ≤
            (ind_le q.1.1 * L (V_good q.1.2) (Z q.1.2)) * (1 : ℝ) +
              ((ind_gt q.1.1 * (1 : ℝ)) * A_x q.2 +
                (ind_gt q.1.1 * (c_z * ∑ i : ι, (Z q.1.2 i) ^ 2)) * (1 : ℝ)) := by
        intro q
        by_cases hq : q.1.1 ≤ Z_g
        · have hmem : q ∈ S_le := hq
          have hmi : q.1.1 ∈ Set.Iic Z_g := hq
          have hni : q.1.1 ∉ Set.Ioi Z_g := not_lt.mpr hq
          dsimp only [π_X, π_Z, ind_le, ind_gt]
          rw [Set.piecewise_eq_of_mem _ _ _ hmem,
              Set.indicator_of_mem hmi, Set.indicator_of_notMem hni]
          linarith
        · have hnmem : q ∉ S_le := hq
          have hni : q.1.1 ∉ Set.Iic Z_g := hq
          have hgt : q.1.1 ∈ Set.Ioi Z_g := lt_of_not_ge hq
          dsimp only [π_X, π_Z, ind_le, ind_gt]
          rw [Set.piecewise_eq_of_notMem _ _ _ hnmem,
              Set.indicator_of_notMem hni, Set.indicator_of_mem hgt]
          linarith [hL_dom q.2 (Z q.1.2)]
      have hint_L1 : Integrable (fun q : Ω =>
          (ind_le q.1.1 * L (V_good q.1.2) (Z q.1.2)) * (1 : ℝ)) P :=
        (hind_le_int.mul_prod hgood_int).mul_prod (integrable_const (1 : ℝ))
      have hint_L2 : Integrable (fun q : Ω => (ind_gt q.1.1 * (1 : ℝ)) * A_x q.2) P :=
        (hind_gt_int.mul_prod (integrable_const (1 : ℝ))).mul_prod
          (hAx_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      have hint_L3 : Integrable (fun q : Ω =>
          (ind_gt q.1.1 * (c_z * ∑ i : ι, (Z q.1.2 i) ^ 2)) * (1 : ℝ)) P :=
        (hind_gt_int.mul_prod hZsq_PT.1).mul_prod (integrable_const (1 : ℝ))
      have hint_rhs : Integrable (fun q : Ω =>
          (ind_le q.1.1 * L (V_good q.1.2) (Z q.1.2)) * (1 : ℝ) +
            ((ind_gt q.1.1 * (1 : ℝ)) * A_x q.2 +
              (ind_gt q.1.1 * (c_z * ∑ i : ι, (Z q.1.2 i) ^ 2)) * (1 : ℝ))) P :=
        hint_L1.add (hint_L2.add hint_L3)
      have hint_lhs : Integrable (fun q : Ω => L (π_X q) (π_Z q)) P := by
        refine hint_rhs.mono' (hL_meas hπX_meas hπZ_meas).aestronglyMeasurable
          (Eventually.of_forall fun q => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (hL_nn _ _)]
        exact hpt_L q
      have hmono := integral_mono hint_lhs hint_rhs hpt_L
      rw [integral_add (f := fun q : Ω => (ind_le q.1.1 * L (V_good q.1.2) (Z q.1.2)) * (1 : ℝ))
            (g := fun q : Ω => (ind_gt q.1.1 * (1 : ℝ)) * A_x q.2 +
              (ind_gt q.1.1 * (c_z * ∑ i : ι, (Z q.1.2 i) ^ 2)) * (1 : ℝ))
            hint_L1 (hint_L2.add hint_L3),
          integral_add (f := fun q : Ω => (ind_gt q.1.1 * (1 : ℝ)) * A_x q.2)
            (g := fun q : Ω => (ind_gt q.1.1 * (c_z * ∑ i : ι, (Z q.1.2 i) ^ 2)) * (1 : ℝ))
            hint_L2 hint_L3,
          integral_prod_mul (μ := P₁) (ν := μ_rem)
            (fun p : ℝ × Ω_T => ind_le p.1 * L (V_good p.2) (Z p.2)) (fun _ : X => (1 : ℝ)),
          integral_prod_mul (μ := unitIntervalMeasure) (ν := P_T)
            ind_le (fun ω : Ω_T => L (V_good ω) (Z ω)),
          integral_prod_mul (μ := P₁) (ν := μ_rem)
            (fun p : ℝ × Ω_T => ind_gt p.1 * (1 : ℝ)) A_x,
          integral_prod_mul (μ := unitIntervalMeasure) (ν := P_T)
            ind_gt (fun _ : Ω_T => (1 : ℝ)),
          integral_prod_mul (μ := P₁) (ν := μ_rem)
            (fun p : ℝ × Ω_T => ind_gt p.1 * (c_z * ∑ i : ι, (Z p.2 i) ^ 2))
            (fun _ : X => (1 : ℝ)),
          integral_prod_mul (μ := unitIntervalMeasure) (ν := P_T)
            ind_gt (fun ω : Ω_T => c_z * ∑ i : ι, (Z ω i) ^ 2)] at hmono
      simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul,
        mul_one] at hmono
      rw [hind_le_int_val, hind_gt_int_val, hZsq_PT.2, h_int_rem A_x,
          mul_div_cancel₀ _ (ne_of_gt h1mZg_pos)] at hmono
      have hAx_eq : (∫ x, A_x x * ((1 - χ x) * r x) ∂μ₀) =
          ∫ x, (1 - χ x) * A_x x * r x ∂μ₀ :=
        integral_congr_ae (Eventually.of_forall fun x => by ring)
      rw [hAx_eq] at hmono
      have hzg_mul : Z_g * (∫ ω, L (V_good ω) (Z ω) ∂P_T) ≤ Z_g * B_good :=
        mul_le_mul_of_nonneg_left hgood_err (le_of_lt hZg_pos)
      linarith

private theorem exists_boxTile_cutoff_gaussianDensity
    {N : ℕ} (hN : 2 ≤ N)
    {m : Fin 4 → ℕ} {n : ℕ} (hm : ∀ ν, 1 ≤ m ν) (hm_le : ∀ ν, m ν ≤ 2 * n)
    (hn4 : 4 ≤ n)
    {β r_chart δ_chart C_jac C_tile : ℝ}
    (hβ_e : Real.exp 1 < β) (hr_pos : 0 < r_chart) (hr_le1 : r_chart ≤ 1)
    (hδ_pos : 0 < δ_chart) (hCjac_pos : 0 < C_jac) (hCtile_pos : 0 < C_tile)
    {V_chart : Set (SUN N)} (hV_open : IsOpen V_chart)
    {Φ_inv : SUN N → (Fin (N ^ 2 - 1) → ℝ)} (hΦ_cont : Continuous Φ_inv)
    {j_haar : (Fin (N ^ 2 - 1) → ℝ) → ℝ} (hj_cont : Continuous j_haar)
    (hball_V : ∀ U : SUN N,
      TruthMines.Core.hsNormSq (((U : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1) < δ_chart ^ 2 →
        U ∈ V_chart)
    (hexp_inv : ∀ x : Fin (N ^ 2 - 1) → ℝ, (∑ a, (x a) ^ 2) < r_chart ^ 2 →
      sunExpCoord (le_trans (by decide) hN) x ∈ V_chart ∧
        Φ_inv (sunExpCoord (le_trans (by decide) hN) x) = x)
    (hV_inv : ∀ U ∈ V_chart,
      (∑ a, (Φ_inv U a) ^ 2) < r_chart ^ 2 ∧
        sunExpCoord (le_trans (by decide) hN) (Φ_inv U) = U)
    (hj_bounds : ∀ x : Fin (N ^ 2 - 1) → ℝ, (∑ a, (x a) ^ 2) < r_chart ^ 2 →
      1 / 2 ≤ j_haar x ∧ j_haar x ≤ 3 / 2 ∧
        |j_haar x - 1| ≤ C_jac * (∑ a, (x a) ^ 2))
    (h_bridge : ∀ {F : (BoxNonTreeLink m → SUN N) → ℝ≥0∞}, Measurable F →
      (∫⁻ V in {V : BoxNonTreeLink m → SUN N | ∀ e, V e ∈ V_chart}, F V ∂(boxTileHaar N m)) =
        ENNReal.ofReal C_tile *
          ∫⁻ z in {z : Fin (Fintype.card (BoxNonTreeLink m)) × Fin (N ^ 2 - 1) → ℝ |
              ∀ e : BoxNonTreeLink m,
                (∑ a : Fin (N ^ 2 - 1), (boxChartLinear hm N β z e a) ^ 2) < r_chart ^ 2},
            ENNReal.ofReal
              ((∏ e : BoxNonTreeLink m, j_haar (boxChartLinear hm N β z e)) *
                Real.exp ((1 / 2 : ℝ) * ∑ i, (z i) ^ 2)) *
              F (boxExpMap (le_trans (by decide) hN) hm β z)
            ∂(stdNormalPi (Fin (Fintype.card (BoxNonTreeLink m)) × Fin (N ^ 2 - 1))))
    (h_tiny : Real.exp (-(((N ^ 2 - 1 : ℕ) : ℝ) * Real.log β)) ≤
      (sunHaar N).real {U : SUN N |
        TruthMines.Core.hsNormSq (((U : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ 1 / (16 * β)})
    (h_c4 : 72 * tileGoodCoeff N * (N : ℝ) * (n : ℝ) ^ 5 * Real.log β / β <
      (min r_chart δ_chart) ^ 2)
    (h_c5 : 64 * (n : ℝ) ^ 4 * C_jac *
      (72 * tileGoodCoeff N * (N : ℝ) * (n : ℝ) ^ 5 * Real.log β / β) ≤ 1 / 2)
    (h_c6a : 96 * (n : ℝ) ^ 4 *
      ((1 / (N : ℝ)) * ((6 / β) *
        (24 * (N : ℝ) * (n : ℝ) * (6 * tileGoodCoeff N * (n : ℝ) ^ 4 * Real.log β)) ^ 2)) ≤ 1 / 4)
    (h_c6b : Real.sqrt (96 * (n : ℝ) ^ 4) *
      Real.sqrt (6 * tileGoodCoeff N * (n : ℝ) ^ 4 * Real.log β) *
      Real.sqrt ((1 / (N : ℝ)) * ((6 / β) *
        (24 * (N : ℝ) * (n : ℝ) * (6 * tileGoodCoeff N * (n : ℝ) ^ 4 * Real.log β)) ^ 2)) ≤ 1 / 2)
    (h_c7 : 25 * (N : ℝ) * (6 * (n : ℝ)) * ((N ^ 2 - 1 : ℕ) : ℝ) *
      (256 * (n : ℝ) ^ 3 + 1) ≤ β ^ 2)
    {r_m : (BoxNonTreeLink m → SUN N) → ℝ}
    (hr_cont : Continuous r_m) (hr_nn : ∀ V, 0 ≤ r_m V)
    (hr_int1 : (∫ V, r_m V ∂(boxTileProbMeasure N m β)) = 1)
    {M_kl : ℝ} (hMkl_nn : 0 ≤ M_kl)
    (hr_kl : (∫ V, r_m V * Real.log (r_m V) ∂(boxTileProbMeasure N m β)) ≤
      M_kl * (n : ℝ) ^ 3 * Real.log β)
    (hn_Mkl : 8 * (M_kl + 1) ≤ tileGoodCoeff N * (n : ℝ)) :
    let K : ℕ := Fintype.card (BoxNonTreeLink m)
    let D : ℕ := N ^ 2 - 1
    ∃ (R₂ : ℝ) (χ_tile : (BoxNonTreeLink m → SUN N) → ℝ)
      (f : (Fin K × Fin D → ℝ) → ℝ),
      0 ≤ R₂ ∧
      R₂ ^ 2 ≤ 6 * tileGoodCoeff N * (n : ℝ) ^ 4 * Real.log β ∧
      Continuous χ_tile ∧ (∀ V, 0 ≤ χ_tile V) ∧ (∀ V, χ_tile V ≤ 1) ∧
      0 < (∫ V, χ_tile V * r_m V ∂(boxTileProbMeasure N m β)) ∧
      1 - (∫ V, χ_tile V * r_m V ∂(boxTileProbMeasure N m β)) ≤
        4 * (M_kl * (n : ℝ) ^ 3 * Real.log β + 1) /
          (tileGoodCoeff N * (n : ℝ) ^ 4 * Real.log β) ∧
      (∫ V, (1 - χ_tile V) * (4 * boxTileAction β m V) * r_m V
          ∂(boxTileProbMeasure N m β)) ≤
        8 * (M_kl * (n : ℝ) ^ 3 * Real.log β + 1) ∧
      Continuous f ∧ (∀ z, 0 ≤ f z) ∧
      (∀ z : Fin K × Fin D → ℝ, R₂ ^ 2 < (∑ i, (z i) ^ 2) → f z = 0) ∧
      (∫ z, f z ∂(stdNormalPi (Fin K × Fin D))) = 1 ∧
      (∀ {H : (BoxNonTreeLink m → SUN N) → ℝ}, Continuous H →
        (∫ V, χ_tile V * r_m V ∂(boxTileProbMeasure N m β)) *
          (∫ z, f z * H (boxExpMap (le_trans (by decide) hN) hm β z)
            ∂(stdNormalPi (Fin K × Fin D))) =
          ∫ V, H V * (χ_tile V * r_m V) ∂(boxTileProbMeasure N m β)) ∧
      (∫ z, f z * Real.log (f z) ∂(stdNormalPi (Fin K × Fin D))) ≤
        (256 * (D : ℝ) + 2 * M_kl + 8) * (n : ℝ) ^ 3 * Real.log β := by
  intro K D
  have hN1 : 1 ≤ N := le_trans (by decide) hN
  have hβ_pos : 0 < β := lt_trans (Real.exp_pos 1) hβ_e
  have hlog_gt1 : 1 < Real.log β := (Real.log_exp 1) ▸ Real.log_lt_log (Real.exp_pos 1) hβ_e
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hDr_nn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
  have hn3_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := by
    have : 1 ≤ n ^ 3 := Nat.one_le_pow 3 n (by omega)
    exact_mod_cast this
  have hn4_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 4 := by
    have : 1 ≤ n ^ 4 := Nat.one_le_pow 4 n (by omega)
    exact_mod_cast this
  let A : ℝ := tileGoodCoeff N
  have hA_pos : 0 < A := by dsimp only [A, tileGoodCoeff]; positivity
  let μ₀ := boxTileProbMeasure N m β
  let γ := stdNormalPi (Fin K × Fin D)
  have _ : IsProbabilityMeasure γ := by unfold γ stdNormalPi; infer_instance
  obtain ⟨_hsurf_pos, _hpart_surf, hCtile_div, hbad_exp⟩ :=
    boxTile_partition_and_badTail_bounds hN hm hm_le hn4 hβ_e hr_pos hr_le1 hδ_pos hCjac_pos
      hCtile_pos hV_open hball_V hexp_inv hV_inv hj_bounds h_bridge h_tiny h_c4 h_c5 h_c6a h_c6b h_c7
  have hlog_nn : 0 ≤ Real.log β := le_of_lt (lt_trans zero_lt_one hlog_gt1)
  obtain ⟨hbad_Sr, hbad_mass⟩ :=
    boxTile_donskerVaradhan_badSet_bounds hn4 hβ_e hr_cont hr_nn hr_int1
      (mul_nonneg (mul_nonneg hMkl_nn (by positivity)) hlog_nn) hr_kl hbad_exp
  let R₁ : ℝ := Real.sqrt ((2 * A + 2) * (n : ℝ) ^ 4 * Real.log β)
  let R₂ : ℝ := R₁ + 1
  have hR₂_nn : 0 ≤ R₂ := by dsimp only [R₂, R₁]; positivity
  have hR₂_sq_le : R₂ ^ 2 ≤ 6 * A * (n : ℝ) ^ 4 * Real.log β := by
    have hR₁_sq : R₁ ^ 2 = (2 * A + 2) * (n : ℝ) ^ 4 * Real.log β :=
      Real.sq_sqrt (mul_nonneg (mul_nonneg (by positivity) (by positivity)) hlog_nn)
    have h2sq : R₂ ^ 2 ≤ 2 * R₁ ^ 2 + 2 := by
      have hsq0 : 0 ≤ (R₁ - 1) ^ 2 := sq_nonneg (R₁ - 1)
      have hexpR : R₂ ^ 2 = R₁ ^ 2 + 2 * R₁ + 1 := by dsimp only [R₂]; ring
      have hexp0 : (R₁ - 1) ^ 2 = R₁ ^ 2 - 2 * R₁ + 1 := by ring
      linarith only [hsq0, hexpR, hexp0]
    have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ 4 * Real.log β := by nlinarith only [hn4_ge1, hlog_gt1]
    have hA_def : A = 300 * (D : ℝ) + 300 := rfl
    have hA300 : (300 : ℝ) ≤ A := by linarith only [hA_def, hDr_nn]
    nlinarith only [hR₁_sq, h2sq, h1_le, hA300]
  let χ_z : (Fin K × Fin D → ℝ) → ℝ :=
    fun z => max 0 (min 1 (R₂ - Real.sqrt (∑ i : Fin K × Fin D, (z i) ^ 2)))
  have hχz_cont : Continuous χ_z :=
    continuous_const.max (continuous_const.min
      (continuous_const.sub (Real.continuous_sqrt.comp
        (continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).pow 2))))
  have hχz_nn : ∀ z, 0 ≤ χ_z z := fun _ => le_max_left _ _
  have hχz_le1 : ∀ z, χ_z z ≤ 1 := fun _ => max_le (by norm_num) (min_le_left _ _)
  have hχz_one_of_R₁ : ∀ z, (∑ i, (z i) ^ 2) ≤ (2 * A + 2) * (n : ℝ) ^ 4 * Real.log β →
      χ_z z = 1 := by
    intro z hz
    have hsq : Real.sqrt (∑ i, (z i) ^ 2) ≤ R₁ := Real.sqrt_le_sqrt hz
    have hge1 : 1 ≤ R₂ - Real.sqrt (∑ i, (z i) ^ 2) := by
      have hR2_def : R₂ = R₁ + 1 := rfl
      linarith only [hsq, hR2_def]
    dsimp only [χ_z]
    rw [min_eq_left hge1, max_eq_right (by norm_num)]
  have hχz_supp : ∀ z, R₂ ^ 2 < (∑ i, (z i) ^ 2) → χ_z z = 0 := by
    intro z hz
    have hgt : R₂ < Real.sqrt (∑ i, (z i) ^ 2) := by
      rw [← Real.sqrt_sq hR₂_nn]
      exact Real.sqrt_lt_sqrt (sq_nonneg R₂) hz
    have hneg : R₂ - Real.sqrt (∑ i, (z i) ^ 2) ≤ 0 := by linarith only [hgt]
    dsimp only [χ_z]
    rw [min_eq_right (by linarith only [hneg]), max_eq_left hneg]
  have hχz_ball : ∀ z, χ_z z ≠ 0 →
      (∑ i, (z i) ^ 2) ≤ 6 * A * (n : ℝ) ^ 4 * Real.log β := by
    intro z hne
    refine le_trans ?_ hR₂_sq_le
    by_contra hgt
    exact hne (hχz_supp z (lt_of_not_ge hgt))
  let ψ_one : SUN N → ℝ := fun U =>
    max 0 (min 1 (2 - (2 / (δ_chart ^ 2)) *
      TruthMines.Core.hsNormSq (((U : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1)))
  have hψ1_cont : Continuous ψ_one := by
    have hhs_c : Continuous (fun U : SUN N =>
        TruthMines.Core.hsNormSq (((U : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1)) := by
      unfold TruthMines.Core.hsNormSq
      refine continuous_finsetSum Finset.univ fun i _ =>
        continuous_finsetSum Finset.univ fun j _ => ?_
      have hij : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M i j) :=
        (continuous_apply j).comp (continuous_apply i)
      exact (continuous_norm.comp
        ((hij.comp continuous_subtype_val).sub continuous_const)).pow 2
    exact continuous_const.max (continuous_const.min
      (continuous_const.sub (continuous_const.mul hhs_c)))
  let ψ_link : (BoxNonTreeLink m → SUN N) → ℝ :=
    fun V => ∏ e : BoxNonTreeLink m, ψ_one (V e)
  have hψ_cont : Continuous ψ_link :=
    continuous_finsetProd Finset.univ fun e _ => hψ1_cont.comp (continuous_apply e)
  have hψ_nn : ∀ V, 0 ≤ ψ_link V :=
    fun V => Finset.prod_nonneg fun _ _ => le_max_left _ _
  have hψ_le1 : ∀ V, ψ_link V ≤ 1 :=
    fun V => Finset.prod_le_one₀ (fun _ _ => le_max_left _ _)
      (fun _ _ => max_le (by norm_num) (min_le_left _ _))
  have hψ_in_V : ∀ V, ψ_link V ≠ 0 → ∀ e : BoxNonTreeLink m, V e ∈ V_chart := by
    intro V hne e
    have hfac_ne : ψ_one (V e) ≠ 0 :=
      fun h0 => hne (Finset.prod_eq_zero (Finset.mem_univ e) h0)
    apply hball_V
    by_contra hge
    have hle : δ_chart ^ 2 ≤
        TruthMines.Core.hsNormSq (((V e : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1) :=
      le_of_not_gt hge
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 2 / (δ_chart ^ 2))
    have h2 : (2 / (δ_chart ^ 2)) * (δ_chart ^ 2) = 2 := by
      field_simp [ne_of_gt hδ_pos]
    rw [h2] at hmul
    have h0 : ψ_one (V e) = 0 := by
      dsimp only [ψ_one]
      rw [min_eq_right (by linarith only [hmul]), max_eq_left (by linarith only [hmul])]
    exact hfac_ne h0
  let χ_tile : (BoxNonTreeLink m → SUN N) → ℝ :=
    fun V => ψ_link V * χ_z (boxInvChart hm β Φ_inv V)
  have hχt_cont : Continuous χ_tile :=
    hψ_cont.mul (hχz_cont.comp (continuous_boxInvChart hm β hΦ_cont))
  have hχt_nn : ∀ V, 0 ≤ χ_tile V := fun V => mul_nonneg (hψ_nn V) (hχz_nn _)
  have hχt_le1 : ∀ V, χ_tile V ≤ 1 := fun V =>
    le_trans (mul_le_mul_of_nonneg_right (hψ_le1 V) (hχz_nn _))
      (by simpa only [one_mul] using hχz_le1 _)
  have hχt_good : ∀ V,
      boxTileAction β m V ≤ (A / 2) * (n : ℝ) ^ 4 * Real.log β → χ_tile V = 1 := by
    intro V hgood
    obtain ⟨_hVm, hexp_zV, hzV_norm⟩ :=
      boxTile_goodSet_in_chart_and_norm_le hN hm hm_le hn4 hβ_e hr_pos hr_le1 hδ_pos
        hball_V hV_inv h_c4 h_c6a hgood
    let z_V := boxInvChart hm β Φ_inv V
    have hχ1 : χ_z z_V = 1 := hχz_one_of_R₁ z_V hzV_norm
    have hψ1 : ψ_link V = 1 := by
      refine Finset.prod_eq_one fun e _ => ?_
      rw [← hexp_zV]
      have hz_ball : (∑ i, (z_V i) ^ 2) ≤ 6 * A * (n : ℝ) ^ 4 * Real.log β := by
        refine le_trans hzV_norm ?_
        have hA_def : A = 300 * (D : ℝ) + 300 := rfl
        have : 2 * A + 2 ≤ 6 * A := by linarith only [hA_def, hDr_nn]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right this (by positivity)) hlog_nn
      have hcoord_le : (∑ a : Fin D, (boxChartLinear hm N β z_V e a) ^ 2) ≤
          (1 / 2 : ℝ) * δ_chart ^ 2 := by
        have hpt_a : ∀ a : Fin D,
            (boxChartLinear hm N β z_V e a) ^ 2 ≤
              ((N : ℝ) / β) * (6 * (n : ℝ)) * ∑ k : Fin K, (z_V (k, a)) ^ 2 := by
          intro a
          unfold boxChartLinear
          rw [mul_pow, Real.sq_sqrt (div_nonneg (le_of_lt hNr_pos) (le_of_lt hβ_pos)),
            boxOrthonormalToNonTreeEquiv_eq_sum_coeff, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact le_trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
            (fun k => boxCoordCoeff hm e k) (fun k => z_V (k, a)))
            (mul_le_mul_of_nonneg_right (sum_boxCoordCoeff_sq_le hm hm_le e)
              (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        have hsum_a : (∑ a : Fin D, (boxChartLinear hm N β z_V e a) ^ 2) ≤
            ((N : ℝ) / β) * (6 * (n : ℝ)) * (∑ i : Fin K × Fin D, (z_V i) ^ 2) := by
          refine le_trans (Finset.sum_le_sum fun a _ => hpt_a a) ?_
          rw [← Finset.mul_sum, Fintype.sum_prod_type_right]
        have h36 : ((N : ℝ) / β) * (6 * (n : ℝ)) * (6 * A * (n : ℝ) ^ 4 * Real.log β) =
            (1 / 2 : ℝ) * (72 * A * (N : ℝ) * (n : ℝ) ^ 5 * Real.log β / β) := by ring
        have hmin_le : (min r_chart δ_chart) ^ 2 ≤ δ_chart ^ 2 :=
          pow_le_pow_left₀ (le_min (le_of_lt hr_pos) (le_of_lt hδ_pos)) (min_le_right _ _) 2
        calc
          (∑ a : Fin D, (boxChartLinear hm N β z_V e a) ^ 2)
              ≤ ((N : ℝ) / β) * (6 * (n : ℝ)) * (6 * A * (n : ℝ) ^ 4 * Real.log β) :=
                le_trans hsum_a (mul_le_mul_of_nonneg_left hz_ball (by positivity))
          _ = (1 / 2 : ℝ) * (72 * A * (N : ℝ) * (n : ℝ) ^ 5 * Real.log β / β) := h36
          _ ≤ (1 / 2 : ℝ) * (min r_chart δ_chart) ^ 2 :=
                mul_le_mul_of_nonneg_left (le_of_lt h_c4) (by norm_num)
          _ ≤ (1 / 2 : ℝ) * δ_chart ^ 2 :=
                mul_le_mul_of_nonneg_left hmin_le (by norm_num)
      have hhs_le := le_trans
        (hsNormSq_sunExpCoord_sub_one_le hN1 (boxChartLinear hm N β z_V e)) hcoord_le
      have hmul := mul_le_mul_of_nonneg_left hhs_le (by positivity : (0 : ℝ) ≤ 2 / (δ_chart ^ 2))
      have h1_eq : (2 / (δ_chart ^ 2)) * ((1 / 2 : ℝ) * δ_chart ^ 2) = 1 := by
        field_simp [ne_of_gt hδ_pos]
      rw [h1_eq] at hmul
      dsimp only [ψ_one, boxExpMap]
      rw [min_eq_left (by linarith only [hmul]), max_eq_right (by norm_num)]
    dsimp only [χ_tile]
    rw [hψ1, hχ1, mul_one]
  let Z_g : ℝ := ∫ V, χ_tile V * r_m V ∂μ₀
  let Ω_bad : Set (BoxNonTreeLink m → SUN N) :=
    {V | (A / 2) * (n : ℝ) ^ 4 * Real.log β < boxTileAction β m V}
  have hbad_meas : MeasurableSet Ω_bad :=
    (isOpen_lt continuous_const (continuous_boxTileAction β m)).measurableSet
  have h1mχ_le_bad : ∀ V, 1 - χ_tile V ≤ Ω_bad.indicator (fun _ => (1 : ℝ)) V := by
    intro V
    by_cases hV : V ∈ Ω_bad
    · rw [Set.indicator_of_mem hV]; have h0 := hχt_nn V; linarith only [h0]
    · have hgood : boxTileAction β m V ≤ (A / 2) * (n : ℝ) ^ 4 * Real.log β := le_of_not_gt hV
      rw [Set.indicator_of_notMem hV, hχt_good V hgood]; norm_num
  have hint_r : Integrable r_m μ₀ :=
    hr_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_χr : Integrable (fun V => χ_tile V * r_m V) μ₀ :=
    (hχt_cont.mul hr_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1mZg_le :
      1 - Z_g ≤ 4 * (M_kl * (n : ℝ) ^ 3 * Real.log β + 1) / (A * (n : ℝ) ^ 4 * Real.log β) := by
    have hdiff : 1 - Z_g = ∫ V, (1 - χ_tile V) * r_m V ∂μ₀ := by
      have hfn : (fun V => (1 - χ_tile V) * r_m V) = fun V => r_m V - χ_tile V * r_m V := by
        ext V; ring
      rw [hfn, integral_sub hint_r hint_χr, hr_int1]
    rw [hdiff]
    refine le_trans ?_ hbad_mass
    rw [← integral_indicator hbad_meas]
    refine integral_mono
      (((continuous_const.sub hχt_cont).mul hr_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (hint_r.indicator hbad_meas) fun V => ?_
    have hm := mul_le_mul_of_nonneg_right (h1mχ_le_bad V) (hr_nn V)
    by_cases hV : V ∈ Ω_bad
    · rw [Set.indicator_of_mem hV] at hm ⊢; linarith only [hm]
    · rw [Set.indicator_of_notMem hV] at hm ⊢; linarith only [hm]
  have hZg_ge_half : (1 / 2 : ℝ) ≤ Z_g := by
    have h1_n3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 * Real.log β := by nlinarith only [hn3_ge1, hlog_gt1]
    have hnum : 4 * (M_kl * (n : ℝ) ^ 3 * Real.log β + 1) ≤
        4 * ((M_kl + 1) * (n : ℝ) ^ 3 * Real.log β) := by linarith only [h1_n3]
    have hden_pos : 0 < A * (n : ℝ) ^ 4 * Real.log β :=
      mul_pos (mul_pos hA_pos (by positivity)) (lt_trans zero_lt_one hlog_gt1)
    have hfrac_le :
        4 * (M_kl * (n : ℝ) ^ 3 * Real.log β + 1) / (A * (n : ℝ) ^ 4 * Real.log β) ≤ 1 / 2 := by
      rw [div_le_iff₀ hden_pos]
      have hmul_n : (8 * (M_kl + 1)) * ((1 / 2 : ℝ) * (n : ℝ) ^ 3 * Real.log β) ≤
          (A * (n : ℝ)) * ((1 / 2 : ℝ) * (n : ℝ) ^ 3 * Real.log β) :=
        mul_le_mul_of_nonneg_right hn_Mkl
          (mul_nonneg (mul_nonneg (by norm_num) (by positivity)) hlog_nn)
      have hl_eq : (8 * (M_kl + 1)) * ((1 / 2 : ℝ) * (n : ℝ) ^ 3 * Real.log β) =
          4 * ((M_kl + 1) * (n : ℝ) ^ 3 * Real.log β) := by ring
      have hr_eq : (A * (n : ℝ)) * ((1 / 2 : ℝ) * (n : ℝ) ^ 3 * Real.log β) =
          (1 / 2 : ℝ) * (A * (n : ℝ) ^ 4 * Real.log β) := by ring
      linarith only [hnum, hmul_n, hl_eq, hr_eq]
    linarith only [h1mZg_le, hfrac_le]
  have hZg_pos : 0 < Z_g := lt_of_lt_of_le (by norm_num) hZg_ge_half
  have hrem_Sr_le :
      (∫ V, (1 - χ_tile V) * (4 * boxTileAction β m V) * r_m V ∂μ₀) ≤
        8 * (M_kl * (n : ℝ) ^ 3 * Real.log β + 1) := by
    have hS_cont : Continuous (boxTileAction (N := N) β m) := continuous_boxTileAction β m
    calc
      (∫ V, (1 - χ_tile V) * (4 * boxTileAction β m V) * r_m V ∂μ₀)
          = 4 * ∫ V, (1 - χ_tile V) * (boxTileAction β m V * r_m V) ∂μ₀ := by
            rw [← integral_const_mul]
            exact integral_congr_ae (Eventually.of_forall fun V => by ring)
      _ ≤ 4 * ∫ V in Ω_bad, boxTileAction β m V * r_m V ∂μ₀ := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            rw [← integral_indicator hbad_meas]
            refine integral_mono
              (((continuous_const.sub hχt_cont).mul (hS_cont.mul hr_cont)).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _))
              (((hS_cont.mul hr_cont).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _)).indicator hbad_meas) fun V => ?_
            have hS_nn : 0 ≤ boxTileAction β m V * r_m V :=
              mul_nonneg (boxTileAction_nonneg hN1 (le_of_lt hβ_pos) m V) (hr_nn V)
            have hm := mul_le_mul_of_nonneg_right (h1mχ_le_bad V) hS_nn
            by_cases hV : V ∈ Ω_bad
            · rw [Set.indicator_of_mem hV] at hm ⊢; linarith only [hm]
            · rw [Set.indicator_of_notMem hV] at hm ⊢; linarith only [hm]
      _ ≤ 4 * (2 * (M_kl * (n : ℝ) ^ 3 * Real.log β + 1)) :=
            mul_le_mul_of_nonneg_left hbad_Sr (by norm_num)
      _ = 8 * (M_kl * (n : ℝ) ^ 3 * Real.log β + 1) := by ring
  let q₀ : (Fin K × Fin D → ℝ) → ℝ := fun z =>
    (C_tile / boxTilePartFn N m β) *
      (∏ e : BoxNonTreeLink m, j_haar (boxChartLinear hm N β z e)) *
      Real.exp ((1 / 2 : ℝ) * (∑ i, (z i) ^ 2) - boxTileAction β m (boxExpMap hN1 hm β z))
  have hexpMap_cont : Continuous (boxExpMap hN1 hm β) := by
    refine continuous_pi fun e => (continuous_sunExpCoord hN1).comp ?_
    refine continuous_pi fun a => ?_
    unfold boxChartLinear
    have hlin : Continuous (fun w : Fin K → ℝ => boxOrthonormalToNonTreeEquiv hm w e) :=
      (continuous_apply e).comp
        (boxOrthonormalToNonTreeEquiv hm).toContinuousLinearEquiv.continuous
    exact continuous_const.mul (hlin.comp (continuous_pi fun k => continuous_apply (k, a)))
  have hq₀_cont : Continuous q₀ := by
    have hj_prod_cont : Continuous (fun z : Fin K × Fin D → ℝ =>
        ∏ e : BoxNonTreeLink m, j_haar (boxChartLinear hm N β z e)) := by
      refine continuous_finsetProd Finset.univ fun e _ => hj_cont.comp ?_
      refine continuous_pi fun a => ?_
      unfold boxChartLinear
      have hlin : Continuous (fun w : Fin K → ℝ => boxOrthonormalToNonTreeEquiv hm w e) :=
        (continuous_apply e).comp
          (boxOrthonormalToNonTreeEquiv hm).toContinuousLinearEquiv.continuous
      exact continuous_const.mul (hlin.comp (continuous_pi fun k => continuous_apply (k, a)))
    have hexp_diff_cont : Continuous (fun z : Fin K × Fin D → ℝ =>
        Real.exp ((1 / 2 : ℝ) * (∑ i, (z i) ^ 2) - boxTileAction β m (boxExpMap hN1 hm β z))) :=
      Real.continuous_exp.comp
        ((continuous_const.mul (continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).pow 2)).sub
          ((continuous_boxTileAction β m).comp hexpMap_cont))
    exact (continuous_const.mul hj_prod_cont).mul hexp_diff_cont
  let w_base : (Fin K × Fin D → ℝ) → ℝ := fun z =>
    q₀ z * (ψ_link (boxExpMap hN1 hm β z) * χ_z z)
  have hwbase_cont : Continuous w_base :=
    hq₀_cont.mul ((hψ_cont.comp hexpMap_cont).mul hχz_cont)
  let g_raw : (Fin K × Fin D → ℝ) → ℝ := fun z =>
    w_base z * r_m (boxExpMap hN1 hm β z)
  have hg_cont : Continuous g_raw := hwbase_cont.mul (hr_cont.comp hexpMap_cont)
  obtain ⟨M_rm, hMrm⟩ := isCompact_univ.exists_bound_of_continuousOn hr_cont.continuousOn
  let M_q : ℝ := Real.exp ((256 * (D : ℝ) + 5) * (n : ℝ) ^ 3 * Real.log β)
  have hwbase_props : ∀ z : Fin K × Fin D → ℝ,
      0 ≤ w_base z ∧
      w_base z ≤ M_q ∧
      (w_base z ≠ 0 → ∀ e : BoxNonTreeLink m,
        (∑ a : Fin D, (boxChartLinear hm N β z e a) ^ 2) < r_chart ^ 2) := by
    intro z
    by_cases hχ0 : χ_z z = 0
    · have hw0 : w_base z = 0 := by dsimp only [w_base]; rw [hχ0]; ring
      rw [hw0]
      exact ⟨le_refl 0, le_of_lt (Real.exp_pos _), fun h => (h rfl).elim⟩
    · have hz_ball := hχz_ball z hχ0
      have hball := boxTile_action_and_jacobian_on_ball hN hm hm_le hβ_e hr_pos hδ_pos hj_bounds
        hCjac_pos h_c4 h_c5 h_c6a h_c6b hz_ball
      have hj_nn : 0 ≤ ∏ e : BoxNonTreeLink m, j_haar (boxChartLinear hm N β z e) :=
        le_trans (le_of_lt (Real.exp_pos (-1))) hball.2.1.1
      have hq_nn : 0 ≤ q₀ z :=
        mul_nonneg (mul_nonneg (div_nonneg (le_of_lt hCtile_pos)
          (le_of_lt (boxTilePartFn_pos N m β))) hj_nn) (le_of_lt (Real.exp_pos _))
      have hq_le : q₀ z ≤ M_q := by
        have hexp_d : Real.exp ((1 / 2 : ℝ) * (∑ i, (z i) ^ 2) -
            boxTileAction β m (boxExpMap hN1 hm β z)) ≤ Real.exp 1 := by
          have habs := (abs_le.mp hball.2.2.2).1
          exact Real.exp_le_exp.mpr (by linarith only [habs])
        calc
          q₀ z ≤ Real.exp ((256 * (D : ℝ) + 3) * (n : ℝ) ^ 3 * Real.log β) *
                  Real.exp 1 * Real.exp 1 := by
                refine mul_le_mul (mul_le_mul hCtile_div hball.2.1.2 hj_nn
                  (le_of_lt (Real.exp_pos _))) hexp_d (le_of_lt (Real.exp_pos _))
                  (by positivity)
          _ = Real.exp ((256 * (D : ℝ) + 3) * (n : ℝ) ^ 3 * Real.log β + 2) := by
                rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          _ ≤ M_q := by
                have h1_n3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 * Real.log β := by nlinarith only [hn3_ge1, hlog_gt1]
                exact Real.exp_le_exp.mpr (by linarith only [h1_n3])
      have hfac_le1 : ψ_link (boxExpMap hN1 hm β z) * χ_z z ≤ 1 :=
        le_trans (mul_le_mul_of_nonneg_right (hψ_le1 _) (hχz_nn z))
          (by simpa only [one_mul] using hχz_le1 z)
      have hfac_nn : 0 ≤ ψ_link (boxExpMap hN1 hm β z) * χ_z z :=
        mul_nonneg (hψ_nn _) (hχz_nn z)
      exact ⟨mul_nonneg hq_nn hfac_nn,
        by simpa only [mul_one] using mul_le_mul hq_le hfac_le1 hfac_nn (le_of_lt (Real.exp_pos _)),
        fun _ => hball.1⟩
  have hbridge_base : ∀ {H : (BoxNonTreeLink m → SUN N) → ℝ} {M_H : ℝ},
      Measurable H → (∀ V, |H V| ≤ M_H) →
        (∫ z, H (boxExpMap hN1 hm β z) * w_base z ∂γ) =
          ∫ V, H V * χ_tile V ∂μ₀ := by
    intro H M_H hH_meas hH_bd
    refine boxTile_gaussianBridge_integral_bounded hN hm hCtile_pos hV_open hj_cont
      (fun x hx => le_trans (by norm_num) (hj_bounds x hx).1) h_bridge
      hχt_cont hχt_nn
      (fun V hne => hψ_in_V V fun h0 => hne (by dsimp only [χ_tile]; rw [h0, zero_mul]))
      hwbase_cont (fun z => (hwbase_props z).1) (fun z => (hwbase_props z).2.1)
      (fun z hne => (hwbase_props z).2.2 hne) (fun z hz => ?_) hH_meas hH_bd
    dsimp only [w_base, q₀, χ_tile]
    rw [boxInvChart_boxExpMap hN1 hm hβ_pos hexp_inv hz]
  have hbridge_g : ∀ {H : (BoxNonTreeLink m → SUN N) → ℝ}, Continuous H →
      (∫ z, H (boxExpMap hN1 hm β z) * g_raw z ∂γ) =
        ∫ V, H V * (χ_tile V * r_m V) ∂μ₀ := by
    intro H hH_cont
    obtain ⟨M_H, hMH⟩ := isCompact_univ.exists_bound_of_continuousOn
      (hH_cont.mul hr_cont).continuousOn
    have h1 := hbridge_base (H := fun V => H V * r_m V)
      (hH_cont.mul hr_cont).measurable
      (fun V => by simpa [Real.norm_eq_abs] using hMH V (Set.mem_univ V))
    calc
      (∫ z, H (boxExpMap hN1 hm β z) * g_raw z ∂γ)
          = ∫ z, (H (boxExpMap hN1 hm β z) * r_m (boxExpMap hN1 hm β z)) * w_base z ∂γ :=
            integral_congr_ae (Eventually.of_forall fun z => by dsimp only [g_raw]; ring)
      _ = ∫ V, (H V * r_m V) * χ_tile V ∂μ₀ := h1
      _ = ∫ V, H V * (χ_tile V * r_m V) ∂μ₀ :=
            integral_congr_ae (Eventually.of_forall fun V => by ring)
  have hg_int_eq : (∫ z, g_raw z ∂γ) = Z_g := by
    have h1 := hbridge_g (continuous_const : Continuous fun _ : BoxNonTreeLink m → SUN N => (1 : ℝ))
    simpa only [one_mul] using h1
  let f : (Fin K × Fin D → ℝ) → ℝ := fun z => g_raw z / Z_g
  have hf_cont : Continuous f := hg_cont.div_const Z_g
  have hf_nn : ∀ z, 0 ≤ f z := fun z =>
    div_nonneg (mul_nonneg (hwbase_props z).1 (hr_nn _)) (le_of_lt hZg_pos)
  have hf_supp : ∀ z : Fin K × Fin D → ℝ, R₂ ^ 2 < (∑ i, (z i) ^ 2) → f z = 0 := by
    intro z hz
    dsimp only [f, g_raw, w_base]
    rw [hχz_supp z hz]
    ring
  have hf_int1 : (∫ z, f z ∂γ) = 1 := by
    dsimp only [f]
    rw [integral_div Z_g g_raw, hg_int_eq, div_self (ne_of_gt hZg_pos)]
  have hf_kl_le :
      (∫ z, f z * Real.log (f z) ∂γ) ≤
        (256 * (D : ℝ) + 2 * M_kl + 8) * (n : ℝ) ^ 3 * Real.log β := by
    let M_rb : ℝ := max 1 M_rm
    have hrm_le : ∀ V, r_m V ≤ M_rb := fun V =>
      le_trans ((Real.le_norm_self _).trans (hMrm V (Set.mem_univ V))) (le_max_right 1 M_rm)
    have hf_bd : ∀ z, f z ≤ 2 * (M_q * M_rb) := fun z => by
      dsimp only [f, g_raw]
      rw [div_le_iff₀ hZg_pos]
      have h1 : w_base z * r_m (boxExpMap hN1 hm β z) ≤ M_q * M_rb :=
        mul_le_mul (hwbase_props z).2.1 (hrm_le _) (hr_nn _) (le_of_lt (Real.exp_pos _))
      have h2 : M_q * M_rb = (2 * (M_q * M_rb)) * (1 / 2 : ℝ) := by ring
      exact le_trans h1 (le_trans (le_of_eq h2)
        (mul_le_mul_of_nonneg_left hZg_ge_half (by positivity)))
    have hint_flog : Integrable (fun z => f z * Real.log (f z)) γ :=
      integrable_mul_log_of_bounded hf_cont.measurable hf_nn
        (by
          have h1 : (1 : ℝ) ≤ M_q := Real.one_le_exp (mul_nonneg (mul_nonneg (by positivity) (by positivity)) hlog_nn)
          have h2 : (1 : ℝ) ≤ M_rb := le_max_left 1 M_rm
          nlinarith only [h1, h2])
        hf_bd
    let Φ_kl : (BoxNonTreeLink m → SUN N) → ℝ :=
      fun V => r_m V * Real.log (r_m V) - r_m V + 1
    have hΦkl_nn : ∀ V, 0 ≤ Φ_kl V := fun V => by
      dsimp only [Φ_kl]
      have h0 := self_sub_one_le_mul_log (hr_nn V)
      linarith only [h0]
    have hΦkl_meas : Measurable Φ_kl :=
      ((hr_cont.measurable.mul (Real.measurable_log.comp hr_cont.measurable)).sub
        hr_cont.measurable).add measurable_const
    have hΦkl_bd : ∀ V, |Φ_kl V| ≤ M_rb * Real.log M_rb + M_rb + 2 := fun V => by
      rw [abs_of_nonneg (hΦkl_nn V)]
      dsimp only [Φ_kl]
      have h1 := le_trans (le_abs_self _)
        (abs_mul_log_le_of_bounds (hr_nn V) (hrm_le V) (le_max_left 1 M_rm))
      have h2 : (0 : ℝ) ≤ M_rb := le_trans zero_le_one (le_max_left 1 M_rm)
      have h3 := hr_nn V
      linarith only [h1, h2, h3]
    have hpt_flog : ∀ z,
        f z * Real.log (f z) ≤
          ((256 * (D : ℝ) + 7) * (n : ℝ) ^ 3 * Real.log β) * f z +
            (1 / Z_g) * (Φ_kl (boxExpMap hN1 hm β z) * w_base z) := by
      intro z
      rcases eq_or_lt_of_le (hf_nn z) with hfz0 | hfz_pos
      · rw [← hfz0, zero_mul, mul_zero, zero_add]
        exact mul_nonneg (by positivity)
          (mul_nonneg (hΦkl_nn _) (hwbase_props z).1)
      · have hgz_pos : 0 < g_raw z := by
          dsimp only [f] at hfz_pos
          exact (div_pos_iff_of_pos_right hZg_pos).mp hfz_pos
        have hrm_pos : 0 < r_m (boxExpMap hN1 hm β z) := by
          by_contra hle0
          have h0 : r_m (boxExpMap hN1 hm β z) = 0 := le_antisymm (le_of_not_gt hle0) (hr_nn _)
          have hg0 : g_raw z = 0 := by dsimp only [g_raw]; rw [h0, mul_zero]
          linarith only [hgz_pos, hg0]
        have h2Mq : 2 * M_q ≤ Real.exp ((256 * (D : ℝ) + 6) * (n : ℝ) ^ 3 * Real.log β) := by
          have he2 : (2 : ℝ) ≤ Real.exp ((n : ℝ) ^ 3 * Real.log β) := by
            have h2e : (2 : ℝ) ≤ Real.exp 1 := by
              have h := Real.add_one_le_exp (1 : ℝ); linarith only [h]
            have h1_n3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 * Real.log β := by nlinarith only [hn3_ge1, hlog_gt1]
            exact le_trans h2e (Real.exp_le_exp.mpr h1_n3)
          calc
            2 * M_q ≤ Real.exp ((n : ℝ) ^ 3 * Real.log β) * M_q :=
              mul_le_mul_of_nonneg_right he2 (le_of_lt (Real.exp_pos _))
            _ = Real.exp ((256 * (D : ℝ) + 6) * (n : ℝ) ^ 3 * Real.log β) := by
              dsimp only [M_q]; rw [← Real.exp_add]; congr 1; ring
        have hfz_le : f z ≤ Real.exp ((256 * (D : ℝ) + 6) * (n : ℝ) ^ 3 * Real.log β) *
            r_m (boxExpMap hN1 hm β z) := by
          dsimp only [f, g_raw]
          rw [div_le_iff₀ hZg_pos]
          have h1 : w_base z * r_m (boxExpMap hN1 hm β z) ≤
              M_q * r_m (boxExpMap hN1 hm β z) :=
            mul_le_mul_of_nonneg_right (hwbase_props z).2.1 (le_of_lt hrm_pos)
          have h2 : M_q * r_m (boxExpMap hN1 hm β z) =
              ((2 * M_q) * r_m (boxExpMap hN1 hm β z)) * (1 / 2 : ℝ) := by ring
          exact le_trans h1 (le_trans (le_of_eq h2)
            (mul_le_mul (mul_le_mul_of_nonneg_right h2Mq (le_of_lt hrm_pos))
              hZg_ge_half (by norm_num) (by positivity)))
        have hlog_fz : Real.log (f z) ≤
            (256 * (D : ℝ) + 6) * (n : ℝ) ^ 3 * Real.log β +
              Real.log (r_m (boxExpMap hN1 hm β z)) := by
          have h2 := Real.log_le_log hfz_pos hfz_le
          rwa [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hrm_pos), Real.log_exp] at h2
        have hmul_f := mul_le_mul_of_nonneg_left hlog_fz (le_of_lt hfz_pos)
        have hf_logrm : f z * Real.log (r_m (boxExpMap hN1 hm β z)) ≤
            f z + (1 / Z_g) * (Φ_kl (boxExpMap hN1 hm β z) * w_base z) := by
          have hid : f z * Real.log (r_m (boxExpMap hN1 hm β z)) =
              f z + (1 / Z_g) * (Φ_kl (boxExpMap hN1 hm β z) * w_base z) -
                (1 / Z_g) * w_base z := by
            dsimp only [f, g_raw, Φ_kl]
            field_simp [ne_of_gt hZg_pos]
            ring
          rw [hid]
          have hwb_nn : 0 ≤ (1 / Z_g) * w_base z :=
            mul_nonneg (by positivity) (hwbase_props z).1
          linarith only [hwb_nn]
        have h1_le_n3 : f z ≤ ((n : ℝ) ^ 3 * Real.log β) * f z := by
          have h1_n3 : 1 ≤ (n : ℝ) ^ 3 * Real.log β := by nlinarith only [hn3_ge1, hlog_gt1]
          exact le_mul_of_one_le_left (le_of_lt hfz_pos) h1_n3
        have hdist : (((256 * (D : ℝ) + 6) * (n : ℝ) ^ 3 * Real.log β) +
            (n : ℝ) ^ 3 * Real.log β) * f z =
            ((256 * (D : ℝ) + 7) * (n : ℝ) ^ 3 * Real.log β) * f z := by ring
        have hmul_add : f z * ((256 * (D : ℝ) + 6) * (n : ℝ) ^ 3 * Real.log β +
            Real.log (r_m (boxExpMap hN1 hm β z))) =
            ((256 * (D : ℝ) + 6) * (n : ℝ) ^ 3 * Real.log β) * f z +
              f z * Real.log (r_m (boxExpMap hN1 hm β z)) := by ring
        linarith only [hmul_f, hf_logrm, h1_le_n3, hdist, hmul_add]
    have hint_f : Integrable f γ := by
      refine Integrable.of_bound hf_cont.aestronglyMeasurable (2 * (M_q * M_rb))
        (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn z)]
      exact hf_bd z
    have hint_Φwb : Integrable (fun z => Φ_kl (boxExpMap hN1 hm β z) * w_base z) γ := by
      refine Integrable.of_bound
        ((hΦkl_meas.comp hexpMap_cont.measurable).mul hwbase_cont.measurable).aestronglyMeasurable
        ((M_rb * Real.log M_rb + M_rb + 2) * M_q) (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hwbase_props z).1]
      exact mul_le_mul (hΦkl_bd _) (hwbase_props z).2.1 (hwbase_props z).1
        (le_trans (abs_nonneg (Φ_kl (boxExpMap hN1 hm β z))) (hΦkl_bd (boxExpMap hN1 hm β z)))
    have hint_rhs_f : Integrable (fun z =>
        ((256 * (D : ℝ) + 7) * (n : ℝ) ^ 3 * Real.log β) * f z +
          (1 / Z_g) * (Φ_kl (boxExpMap hN1 hm β z) * w_base z)) γ :=
      (hint_f.const_mul _).add (hint_Φwb.const_mul (1 / Z_g))
    have hint_mono := integral_mono hint_flog hint_rhs_f hpt_flog
    rw [integral_add (f := fun z => ((256 * (D : ℝ) + 7) * (n : ℝ) ^ 3 * Real.log β) * f z)
          (g := fun z => (1 / Z_g) * (Φ_kl (boxExpMap hN1 hm β z) * w_base z))
          (hint_f.const_mul _) (hint_Φwb.const_mul _),
        integral_const_mul, integral_const_mul, hf_int1, mul_one,
        hbridge_base hΦkl_meas hΦkl_bd] at hint_mono
    have hΦ_int_le : (∫ V, Φ_kl V * χ_tile V ∂μ₀) ≤ M_kl * (n : ℝ) ^ 3 * Real.log β := by
      have hint_Φμ : Integrable Φ_kl μ₀ := by
        have hint_rl : Integrable (fun V => r_m V * Real.log (r_m V)) μ₀ :=
          integrable_mul_log_of_bounded hr_cont.measurable hr_nn (le_max_left 1 M_rm) hrm_le
        exact (hint_rl.sub hint_r).add (integrable_const (1 : ℝ))
      have hint_Φχ : Integrable (fun V => Φ_kl V * χ_tile V) μ₀ :=
        Integrable.of_bound (hΦkl_meas.mul hχt_cont.measurable).aestronglyMeasurable
          (M_rb * Real.log M_rb + M_rb + 2) (Eventually.of_forall fun V => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχt_nn V)]
            exact le_trans (mul_le_mul_of_nonneg_left (hχt_le1 V) (abs_nonneg _))
              (by simpa using hΦkl_bd V))
      calc
        (∫ V, Φ_kl V * χ_tile V ∂μ₀) ≤ ∫ V, Φ_kl V ∂μ₀ :=
          integral_mono hint_Φχ hint_Φμ fun V =>
            by simpa using mul_le_mul_of_nonneg_left (hχt_le1 V) (hΦkl_nn V)
        _ = ∫ V, r_m V * Real.log (r_m V) ∂μ₀ := by
          have hint_rl : Integrable (fun V => r_m V * Real.log (r_m V)) μ₀ :=
            integrable_mul_log_of_bounded hr_cont.measurable hr_nn (le_max_left 1 M_rm) hrm_le
          dsimp only [Φ_kl]
          rw [integral_add (f := fun V => r_m V * Real.log (r_m V) - r_m V) (g := fun _ => (1 : ℝ))
                (hint_rl.sub hint_r) (integrable_const (1 : ℝ)),
              integral_sub (f := fun V => r_m V * Real.log (r_m V)) (g := r_m) hint_rl hint_r, hr_int1,
              integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
          ring
        _ ≤ M_kl * (n : ℝ) ^ 3 * Real.log β := hr_kl
    have hinv_Zg : 1 / Z_g ≤ 2 := by
      rw [div_le_iff₀ hZg_pos]; linarith only [hZg_ge_half]
    have hΦ_nn_int : 0 ≤ ∫ V, Φ_kl V * χ_tile V ∂μ₀ :=
      integral_nonneg fun V => mul_nonneg (hΦkl_nn V) (hχt_nn V)
    have hprod_kl : (1 / Z_g) * (∫ V, Φ_kl V * χ_tile V ∂μ₀) ≤
        2 * (M_kl * (n : ℝ) ^ 3 * Real.log β) :=
      mul_le_mul hinv_Zg hΦ_int_le hΦ_nn_int (by norm_num)
    have hsum_kl : (256 * (D : ℝ) + 7) * (n : ℝ) ^ 3 * Real.log β +
        2 * (M_kl * (n : ℝ) ^ 3 * Real.log β) ≤
        (256 * (D : ℝ) + 2 * M_kl + 8) * (n : ℝ) ^ 3 * Real.log β := by
      have h1_n3 : 0 ≤ (n : ℝ) ^ 3 * Real.log β := mul_nonneg (by positivity) hlog_nn
      linarith only [h1_n3]
    linarith only [hint_mono, hprod_kl, hsum_kl]
  refine ⟨R₂, χ_tile, f, hR₂_nn, hR₂_sq_le, hχt_cont, hχt_nn, hχt_le1,
    hZg_pos, h1mZg_le, hrem_Sr_le, hf_cont, hf_nn, hf_supp, hf_int1, ?_, hf_kl_le⟩
  intro H hH_cont
  rw [← integral_const_mul]
  have hzg_f : (fun z => Z_g * (f z * H (boxExpMap hN1 hm β z))) =
      fun z => H (boxExpMap hN1 hm β z) * g_raw z := by
    ext z; dsimp only [f]; field_simp [ne_of_gt hZg_pos]
  rw [hzg_f]
  exact hbridge_g hH_cont

private theorem integrable_sum_sq_of_measurePreserving {Ω' : Type*} [MeasurableSpace Ω']
    {μ : Measure Ω'} (ι : Type*) [Fintype ι] [DecidableEq ι]
    {Z : Ω' → (ι → ℝ)} (hZ_meas : Measurable Z)
    (hZ_mp : MeasurePreserving Z μ (stdNormalPi ι)) :
    Integrable (fun ω => ∑ i : ι, (Z ω i) ^ 2) μ := by
  have hm_sq : Measurable (fun z : ι → ℝ => ∑ i : ι, (z i) ^ 2) :=
    Finset.measurable_sum Finset.univ fun i _ => (measurable_pi_apply i).pow_const 2
  have h1 : Integrable (fun z : ι → ℝ => ∑ i : ι, (z i) ^ 2) (μ.map Z) := by
    rw [hZ_mp.map_eq]
    exact (stdNormalPi_integral_sum_sq ι).1
  exact (integrable_map_measure hm_sq.aestronglyMeasurable hZ_meas.aemeasurable).mp h1

private noncomputable def boxTilePlaqL2Loss {N : ℕ} {m : Fin 4 → ℕ}
    (hm : ∀ ν, 1 ≤ m ν) (β : ℝ)
    (V : BoxNonTreeLink m → SUN N)
    (z : Fin (Fintype.card (BoxNonTreeLink m)) × Fin (N ^ 2 - 1) → ℝ) : ℝ :=
  ∑ p : BoxPlaquette m,
    (1 / (N : ℝ)) * TruthMines.Core.hsNormSq
      (boxPlaqScaledMat β m V p - boxLinearPlaqMat hm p z)

private theorem boxTilePlaqL2Loss_nonneg {N : ℕ} {m : Fin 4 → ℕ}
    (hm : ∀ ν, 1 ≤ m ν) (β : ℝ)
    (V : BoxNonTreeLink m → SUN N)
    (z : Fin (Fintype.card (BoxNonTreeLink m)) × Fin (N ^ 2 - 1) → ℝ) :
    0 ≤ boxTilePlaqL2Loss hm β V z :=
  Finset.sum_nonneg fun _ _ =>
    mul_nonneg (by positivity) (TruthMines.Core.hsNormSq_nonneg _)

theorem measurable_boxPlaqDiff_hsNormSq {N : ℕ} {m : Fin 4 → ℕ}
    (hm : ∀ ν, 1 ≤ m ν) (β : ℝ)
    {Ω' : Type} [MeasurableSpace Ω']
    {fV : Ω' → (BoxNonTreeLink m → SUN N)}
    {fZ : Ω' → (Fin (Fintype.card (BoxNonTreeLink m)) × Fin (N ^ 2 - 1) → ℝ)}
    (hfV : Measurable fV) (hfZ : Measurable fZ) (p : BoxPlaquette m) :
    Measurable (fun ω =>
      TruthMines.Core.hsNormSq (boxPlaqScaledMat β m (fV ω) p - boxLinearPlaqMat hm p (fZ ω))) := by
  have hup_c : ∀ j k : Fin N,
      Continuous (fun V : BoxNonTreeLink m → SUN N => boxPlaqScaledMat β m V p j k) := by
    intro j k
    unfold boxPlaqScaledMat
    have hij : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M j k) :=
      (continuous_apply k).comp (continuous_apply j)
    have hhol_c : Continuous (fun V : BoxNonTreeLink m → SUN N =>
        ((boxPlaquetteHolonomy m (extendTreeOne m V) p : SUN N) : Matrix (Fin N) (Fin N) ℂ)) :=
      continuous_subtype_val.comp
        ((continuous_boxPlaquetteHolonomy m p).comp (continuous_extendTreeOne m))
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    exact continuous_const.mul ((hij.comp hhol_c).sub continuous_const)
  have hgp_c : ∀ j k : Fin N,
      Continuous (fun z : Fin (Fintype.card (BoxNonTreeLink m)) × Fin (N ^ 2 - 1) → ℝ =>
        boxLinearPlaqMat (N := N) hm p z j k) := by
    intro j k
    unfold boxLinearPlaqMat
    have hij : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M j k) :=
      (continuous_apply k).comp (continuous_apply j)
    have hcg_c : Continuous (colorGaussianVec (N ^ 2 - 1) (fun l => boxImBasisVec hm l p)) := by
      refine continuous_pi fun a =>
        continuous_finsetSum Finset.univ fun l _ =>
          continuous_const.mul (continuous_apply (l, a))
    exact hij.comp ((continuous_suLinearPlaquetteMap N).comp hcg_c)
  unfold TruthMines.Core.hsNormSq
  refine Finset.measurable_sum Finset.univ fun j _ =>
    Finset.measurable_sum Finset.univ fun k _ => ?_
  simp only [Matrix.sub_apply]
  exact (continuous_norm.measurable.comp
    (((hup_c j k).measurable.comp hfV).sub
      ((hgp_c j k).measurable.comp hfZ))).pow_const 2

private theorem measurable_boxTilePlaqL2Loss {N : ℕ} {m : Fin 4 → ℕ}
    (hm : ∀ ν, 1 ≤ m ν) (β : ℝ)
    {Ω' : Type} [MeasurableSpace Ω']
    {fV : Ω' → (BoxNonTreeLink m → SUN N)}
    {fZ : Ω' → (Fin (Fintype.card (BoxNonTreeLink m)) × Fin (N ^ 2 - 1) → ℝ)}
    (hfV : Measurable fV) (hfZ : Measurable fZ) :
    Measurable (fun ω => boxTilePlaqL2Loss hm β (fV ω) (fZ ω)) :=
  Finset.measurable_sum Finset.univ fun p _ =>
    measurable_const.mul (measurable_boxPlaqDiff_hsNormSq hm β hfV hfZ p)

private theorem boxTilePlaqL2Loss_le_action_add_normSq {N : ℕ} (hN1 : 1 ≤ N)
    {m : Fin 4 → ℕ} (hm : ∀ ν, 1 ≤ m ν) {β : ℝ} (hβ : 0 ≤ β)
    (V : BoxNonTreeLink m → SUN N)
    (z : Fin (Fintype.card (BoxNonTreeLink m)) × Fin (N ^ 2 - 1) → ℝ) :
    boxTilePlaqL2Loss hm β V z ≤
      4 * boxTileAction β m V + 2 * ∑ i, (z i) ^ 2 := by
  have hpt : ∀ p : BoxPlaquette m,
      (1 / (N : ℝ)) * TruthMines.Core.hsNormSq
        (boxPlaqScaledMat β m V p - boxLinearPlaqMat hm p z) ≤
        4 * boxPlaqDefect β (boxPlaquetteHolonomy m (extendTreeOne m V) p) +
          (2 / (N : ℝ)) * TruthMines.Core.hsNormSq (boxLinearPlaqMat (N := N) hm p z) := by
    intro p
    have hsplit : boxPlaqScaledMat β m V p - boxLinearPlaqMat hm p z =
        boxPlaqScaledMat β m V p + (-boxLinearPlaqMat hm p z) := sub_eq_add_neg _ _
    have h2 := hsNormSq_add_le_two_mul (boxPlaqScaledMat β m V p) (-boxLinearPlaqMat hm p z)
    rw [← hsplit, hsNormSq_neg] at h2
    have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
    have hdef := boxPlaqDefect_eq_hsNormSq hN1 hβ m V p
    have halg : (1 / (N : ℝ)) * (2 * (TruthMines.Core.hsNormSq (boxPlaqScaledMat β m V p) +
        TruthMines.Core.hsNormSq (boxLinearPlaqMat (N := N) hm p z))) =
        4 * ((1 / (2 * (N : ℝ))) * TruthMines.Core.hsNormSq (boxPlaqScaledMat β m V p)) +
          (2 / (N : ℝ)) * TruthMines.Core.hsNormSq (boxLinearPlaqMat (N := N) hm p z) := by ring
    rw [halg, ← hdef] at hmul
    exact hmul
  calc
    boxTilePlaqL2Loss hm β V z
        ≤ ∑ p : BoxPlaquette m,
            (4 * boxPlaqDefect β (boxPlaquetteHolonomy m (extendTreeOne m V) p) +
              (2 / (N : ℝ)) * TruthMines.Core.hsNormSq (boxLinearPlaqMat (N := N) hm p z)) :=
          Finset.sum_le_sum fun p _ => hpt p
    _ = 4 * boxTileAction β m V +
          2 * (∑ p : BoxPlaquette m,
            (1 / (N : ℝ)) * TruthMines.Core.hsNormSq (boxLinearPlaqMat (N := N) hm p z)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ => by ring
    _ = 4 * boxTileAction β m V + 2 * ∑ i, (z i) ^ 2 := by
          rw [sum_hsNormSq_boxLinearPlaqMat hN1 hm z]

private theorem boxTilePlaqL2Loss_on_ball_le
    {N : ℕ} (hN : 2 ≤ N)
    {m : Fin 4 → ℕ} {n : ℕ} (hm : ∀ ν, 1 ≤ m ν) (hm_le : ∀ ν, m ν ≤ 2 * n)
    {β r_chart δ_chart C_jac : ℝ} (hβ_e : Real.exp 1 < β)
    (hr_pos : 0 < r_chart) (hδ_pos : 0 < δ_chart) (hCjac_pos : 0 < C_jac)
    {j_haar : (Fin (N ^ 2 - 1) → ℝ) → ℝ}
    (hj_bounds : ∀ x : Fin (N ^ 2 - 1) → ℝ, (∑ a, (x a) ^ 2) < r_chart ^ 2 →
      1 / 2 ≤ j_haar x ∧ j_haar x ≤ 3 / 2 ∧
        |j_haar x - 1| ≤ C_jac * (∑ a, (x a) ^ 2))
    (h_c4 : 72 * tileGoodCoeff N * (N : ℝ) * (n : ℝ) ^ 5 * Real.log β / β <
      (min r_chart δ_chart) ^ 2)
    (h_c5 : 64 * (n : ℝ) ^ 4 * C_jac *
      (72 * tileGoodCoeff N * (N : ℝ) * (n : ℝ) ^ 5 * Real.log β / β) ≤ 1 / 2)
    (h_c6a : 96 * (n : ℝ) ^ 4 *
      ((1 / (N : ℝ)) * ((6 / β) *
        (24 * (N : ℝ) * (n : ℝ) * (6 * tileGoodCoeff N * (n : ℝ) ^ 4 * Real.log β)) ^ 2)) ≤ 1 / 4)
    (h_c6b : Real.sqrt (96 * (n : ℝ) ^ 4) *
      Real.sqrt (6 * tileGoodCoeff N * (n : ℝ) ^ 4 * Real.log β) *
      Real.sqrt ((1 / (N : ℝ)) * ((6 / β) *
        (24 * (N : ℝ) * (n : ℝ) * (6 * tileGoodCoeff N * (n : ℝ) ^ 4 * Real.log β)) ^ 2)) ≤ 1 / 2)
    {w z : Fin (Fintype.card (BoxNonTreeLink m)) × Fin (N ^ 2 - 1) → ℝ}
    (hw : (∑ i, (w i) ^ 2) ≤ 6 * tileGoodCoeff N * (n : ℝ) ^ 4 * Real.log β) :
    boxTilePlaqL2Loss hm β (boxExpMap (le_trans (by decide) hN) hm β w) z ≤
      1 / 2 + 2 * ∑ i, (w i - z i) ^ 2 := by
  have hN1 : 1 ≤ N := le_trans (by decide) hN
  have hball := boxTile_action_and_jacobian_on_ball hN hm hm_le hβ_e hr_pos hδ_pos hj_bounds
    hCjac_pos h_c4 h_c5 h_c6a h_c6b hw
  let V_w := boxExpMap hN1 hm β w
  have hpt : ∀ p : BoxPlaquette m,
      (1 / (N : ℝ)) * TruthMines.Core.hsNormSq
          (boxPlaqScaledMat β m V_w p - boxLinearPlaqMat hm p z) ≤
        2 * ((1 / (N : ℝ)) * TruthMines.Core.hsNormSq
          (boxPlaqScaledMat β m V_w p - boxLinearPlaqMat hm p w)) +
        2 * ((1 / (N : ℝ)) * TruthMines.Core.hsNormSq
          (boxLinearPlaqMat hm p (w - z))) := by
    intro p
    let A_m := boxPlaqScaledMat β m V_w p - boxLinearPlaqMat hm p w
    let B_m := boxLinearPlaqMat (N := N) hm p w - boxLinearPlaqMat hm p z
    have hsum_m : boxPlaqScaledMat β m V_w p - boxLinearPlaqMat hm p z = A_m + B_m := by
      dsimp only [A_m, B_m]; abel
    have h2 := hsNormSq_add_le_two_mul A_m B_m
    dsimp only [B_m] at h2
    rw [← hsum_m, boxLinearPlaqMat_sub hm p w z] at h2
    have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
    have halg : (1 / (N : ℝ)) * (2 * (TruthMines.Core.hsNormSq A_m +
        TruthMines.Core.hsNormSq (boxLinearPlaqMat hm p (w - z)))) =
        2 * ((1 / (N : ℝ)) * TruthMines.Core.hsNormSq A_m) +
          2 * ((1 / (N : ℝ)) * TruthMines.Core.hsNormSq (boxLinearPlaqMat hm p (w - z))) := by ring
    rwa [halg] at hmul
  calc
    boxTilePlaqL2Loss hm β V_w z
        ≤ ∑ p : BoxPlaquette m,
            (2 * ((1 / (N : ℝ)) * TruthMines.Core.hsNormSq
                (boxPlaqScaledMat β m V_w p - boxLinearPlaqMat hm p w)) +
             2 * ((1 / (N : ℝ)) * TruthMines.Core.hsNormSq
                (boxLinearPlaqMat hm p (w - z)))) :=
          Finset.sum_le_sum fun p _ => hpt p
    _ = 2 * (∑ p : BoxPlaquette m,
            (1 / (N : ℝ)) * TruthMines.Core.hsNormSq
              (boxPlaqScaledMat β m V_w p - boxLinearPlaqMat hm p w)) +
        2 * (∑ p : BoxPlaquette m,
            (1 / (N : ℝ)) * TruthMines.Core.hsNormSq
              (boxLinearPlaqMat hm p (w - z))) := by
          rw [Finset.sum_add_distrib]
          exact congrArg₂ (· + ·) (Finset.mul_sum _ _ _).symm (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * (1 / 4 : ℝ) + 2 * ∑ i, (w i - z i) ^ 2 := by
          rw [sum_hsNormSq_boxLinearPlaqMat hN1 hm (w - z)]
          exact add_le_add (mul_le_mul_of_nonneg_left hball.2.2.1 (by norm_num)) (le_refl _)
    _ = 1 / 2 + 2 * ∑ i, (w i - z i) ^ 2 := by ring

/-- Relaxed `2 Ent + 1` Gaussian quadratic-transport coupling (`stdNormalPi_relaxed_T2_coupling`)
and ball truncation for the compactly supported cutoff Gaussian density `f` on the good region of a
single tile (absorbing the `+ 1` additive constant into `(n : ℝ) ^ 3 * Real.log β`). -/
private theorem exists_boxTile_goodPart_l2Coupling
    {N : ℕ} (hN : 2 ≤ N)
    {m : Fin 4 → ℕ} {n : ℕ} (hm : ∀ ν, 1 ≤ m ν) (hm_le : ∀ ν, m ν ≤ 2 * n)
    (hn4 : 4 ≤ n)
    {β r_chart δ_chart C_jac : ℝ}
    (hβ_e : Real.exp 1 < β) (hr_pos : 0 < r_chart)
    (hδ_pos : 0 < δ_chart) (hCjac_pos : 0 < C_jac)
    {j_haar : (Fin (N ^ 2 - 1) → ℝ) → ℝ}
    (hj_bounds : ∀ x : Fin (N ^ 2 - 1) → ℝ, (∑ a, (x a) ^ 2) < r_chart ^ 2 →
      1 / 2 ≤ j_haar x ∧ j_haar x ≤ 3 / 2 ∧
        |j_haar x - 1| ≤ C_jac * (∑ a, (x a) ^ 2))
    (h_c4 : 72 * tileGoodCoeff N * (N : ℝ) * (n : ℝ) ^ 5 * Real.log β / β <
      (min r_chart δ_chart) ^ 2)
    (h_c5 : 64 * (n : ℝ) ^ 4 * C_jac *
      (72 * tileGoodCoeff N * (N : ℝ) * (n : ℝ) ^ 5 * Real.log β / β) ≤ 1 / 2)
    (h_c6a : 96 * (n : ℝ) ^ 4 *
      ((1 / (N : ℝ)) * ((6 / β) *
        (24 * (N : ℝ) * (n : ℝ) * (6 * tileGoodCoeff N * (n : ℝ) ^ 4 * Real.log β)) ^ 2)) ≤ 1 / 4)
    (h_c6b : Real.sqrt (96 * (n : ℝ) ^ 4) *
      Real.sqrt (6 * tileGoodCoeff N * (n : ℝ) ^ 4 * Real.log β) *
      Real.sqrt ((1 / (N : ℝ)) * ((6 / β) *
        (24 * (N : ℝ) * (n : ℝ) * (6 * tileGoodCoeff N * (n : ℝ) ^ 4 * Real.log β)) ^ 2)) ≤ 1 / 2)
    {R₂ M_kl : ℝ} (hR₂_nn : 0 ≤ R₂)
    (hR₂_sq_le : R₂ ^ 2 ≤ 6 * tileGoodCoeff N * (n : ℝ) ^ 4 * Real.log β)
    {χ_tile r_m : (BoxNonTreeLink m → SUN N) → ℝ}
    {f : (Fin (Fintype.card (BoxNonTreeLink m)) × Fin (N ^ 2 - 1) → ℝ) → ℝ}
    (hf_cont : Continuous f) (hf_nn : ∀ z, 0 ≤ f z)
    (hf_supp : ∀ z, R₂ ^ 2 < (∑ i, (z i) ^ 2) → f z = 0)
    (hf_int1 : (∫ z, f z ∂(stdNormalPi (Fin (Fintype.card (BoxNonTreeLink m)) × Fin (N ^ 2 - 1)))) = 1)
    (hf_marg : ∀ {H : (BoxNonTreeLink m → SUN N) → ℝ}, Continuous H →
      (∫ V, χ_tile V * r_m V ∂(boxTileProbMeasure N m β)) *
        (∫ z, f z * H (boxExpMap (le_trans (by decide) hN) hm β z)
          ∂(stdNormalPi (Fin (Fintype.card (BoxNonTreeLink m)) × Fin (N ^ 2 - 1)))) =
        ∫ V, H V * (χ_tile V * r_m V) ∂(boxTileProbMeasure N m β))
    (hf_kl_le :
      (∫ z, f z * Real.log (f z)
        ∂(stdNormalPi (Fin (Fintype.card (BoxNonTreeLink m)) × Fin (N ^ 2 - 1)))) ≤
        (256 * ((N ^ 2 - 1 : ℕ) : ℝ) + 2 * M_kl + 8) * (n : ℝ) ^ 3 * Real.log β) :
    let K : ℕ := Fintype.card (BoxNonTreeLink m)
    let D : ℕ := N ^ 2 - 1
    ∃ (Ω_T : Type) (_ : MeasurableSpace Ω_T) (P_T : Measure Ω_T) (_ : IsProbabilityMeasure P_T)
      (Z : Ω_T → (Fin K × Fin D → ℝ))
      (V_good : Ω_T → (BoxNonTreeLink m → SUN N)),
      Measurable Z ∧ Measurable V_good ∧
      MeasurePreserving Z P_T (stdNormalPi (Fin K × Fin D)) ∧
      (∀ {H : (BoxNonTreeLink m → SUN N) → ℝ}, Continuous H →
        (∫ V, χ_tile V * r_m V ∂(boxTileProbMeasure N m β)) *
          (∫ ω, H (V_good ω) ∂P_T) =
          ∫ V, H V * (χ_tile V * r_m V) ∂(boxTileProbMeasure N m β)) ∧
      Integrable (fun ω => boxTilePlaqL2Loss hm β (V_good ω) (Z ω)) P_T ∧
      (∫ ω, boxTilePlaqL2Loss hm β (V_good ω) (Z ω) ∂P_T) ≤
        (1024 * (D : ℝ) + 8 * M_kl + 35) * (n : ℝ) ^ 3 * Real.log β := by
  intro K D
  have hN1 : 1 ≤ N := le_trans (by decide) hN
  have hlog_gt1 : 1 < Real.log β := (Real.log_exp 1) ▸ Real.log_lt_log (Real.exp_pos 1) hβ_e
  have hn3_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := by
    have : 1 ≤ n ^ 3 := Nat.one_le_pow 3 n (by omega)
    exact_mod_cast this
  let A : ℝ := tileGoodCoeff N
  let μ₀ := boxTileProbMeasure N m β
  let γ := stdNormalPi (Fin K × Fin D)
  have hexpMap_cont : Continuous (boxExpMap hN1 hm β) := by
    refine continuous_pi fun e => (continuous_sunExpCoord hN1).comp ?_
    refine continuous_pi fun a => ?_
    unfold boxChartLinear
    have hlin : Continuous (fun w : Fin K → ℝ => boxOrthonormalToNonTreeEquiv hm w e) :=
      (continuous_apply e).comp
        (boxOrthonormalToNonTreeEquiv hm).toContinuousLinearEquiv.continuous
    exact continuous_const.mul (hlin.comp (continuous_pi fun k => continuous_apply (k, a)))
  obtain ⟨Ω_T, instM_T, P_T, instP_T, Z, W, hZ_meas, hW_meas, hZ_mp, hW_map, hWZ_l2⟩ :=
    stdNormalPi_relaxed_T2_coupling hf_cont hf_nn hR₂_nn hf_supp hf_int1
  let B_R₂ : Set (Fin K × Fin D → ℝ) := {z | (∑ i, (z i) ^ 2) ≤ R₂ ^ 2}
  have hBR₂_meas : MeasurableSet B_R₂ :=
    (isClosed_le (continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).pow 2)
      continuous_const).measurableSet
  let S_W : Set Ω_T := W ⁻¹' B_R₂
  have hSW_meas : MeasurableSet S_W := hBR₂_meas.preimage hW_meas
  let W_tr : Ω_T → (Fin K × Fin D → ℝ) := S_W.indicator W
  have hWtr_meas : Measurable W_tr := hW_meas.indicator hSW_meas
  have hWtr_ball : ∀ ω : Ω_T,
      (∑ i, (W_tr ω i) ^ 2) ≤ 6 * A * (n : ℝ) ^ 4 * Real.log β := by
    intro ω
    refine le_trans ?_ hR₂_sq_le
    by_cases hω : ω ∈ S_W
    · dsimp only [W_tr]; rw [Set.indicator_of_mem hω]; exact hω
    · dsimp only [W_tr]; rw [Set.indicator_of_notMem hω]
      simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero]
      exact sq_nonneg R₂
  have hSW_compl_zero : P_T (S_Wᶜ) = 0 := by
    have hpre : S_Wᶜ = W ⁻¹' (B_R₂ᶜ) := rfl
    rw [hpre, ← Measure.map_apply hW_meas hBR₂_meas.compl, hW_map,
        withDensity_apply _ hBR₂_meas.compl, ← lintegral_indicator hBR₂_meas.compl]
    have h0 : ∀ z, (B_R₂ᶜ).indicator (fun x => ENNReal.ofReal (f x)) z = 0 := fun z => by
      by_cases hz : z ∈ B_R₂ᶜ
      · rw [Set.indicator_of_mem hz]
        have hgt : R₂ ^ 2 < ∑ i, (z i) ^ 2 := lt_of_not_ge hz
        rw [hf_supp z hgt, ENNReal.ofReal_zero]
      · exact Set.indicator_of_notMem hz _
    simp_rw [h0, lintegral_zero]
  have hWtr_ae : W_tr =ᵐ[P_T] W := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun ω hne => ?_) hSW_compl_zero
    by_cases hmem : ω ∈ S_W
    · exact (hne (Set.indicator_of_mem hmem W)).elim
    · exact hmem
  let V_good : Ω_T → (BoxNonTreeLink m → SUN N) := fun ω => boxExpMap hN1 hm β (W_tr ω)
  have hVg_meas : Measurable V_good := hexpMap_cont.measurable.comp hWtr_meas
  have hgood_marg : ∀ {H : (BoxNonTreeLink m → SUN N) → ℝ}, Continuous H →
      (∫ V, χ_tile V * r_m V ∂μ₀) * (∫ ω, H (V_good ω) ∂P_T) =
        ∫ V, H V * (χ_tile V * r_m V) ∂μ₀ := by
    intro H hH_cont
    have hae_H : (fun ω => H (V_good ω)) =ᵐ[P_T] (fun ω => H (boxExpMap hN1 hm β (W ω))) :=
      hWtr_ae.mono fun ω hω => by dsimp only [V_good]; rw [hω]
    rw [integral_congr_ae hae_H]
    have hmap_H : (∫ ω, H (boxExpMap hN1 hm β (W ω)) ∂P_T) =
        ∫ z, H (boxExpMap hN1 hm β z) ∂(P_T.map W) :=
      (integral_map hW_meas.aemeasurable
        (hH_cont.comp hexpMap_cont).aestronglyMeasurable).symm
    rw [hmap_H, hW_map]
    have hfm : AEMeasurable (fun z => ENNReal.ofReal (f z)) γ :=
      (ENNReal.continuous_ofReal.comp hf_cont).aemeasurable
    have hflt : ∀ᵐ z ∂γ, ENNReal.ofReal (f z) < ∞ :=
      Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
    rw [integral_withDensity_eq_integral_toReal_smul₀ hfm hflt]
    simp_rw [ENNReal.toReal_ofReal (hf_nn _), smul_eq_mul]
    exact hf_marg hH_cont
  have hL_good_pt : ∀ ω : Ω_T,
      boxTilePlaqL2Loss hm β (V_good ω) (Z ω) ≤
        1 / 2 + 2 * ∑ i : Fin K × Fin D, (W_tr ω i - Z ω i) ^ 2 :=
    fun ω => boxTilePlaqL2Loss_on_ball_le hN hm hm_le hβ_e hr_pos hδ_pos hCjac_pos
      hj_bounds h_c4 h_c5 h_c6a h_c6b (hWtr_ball ω)
  have hWtrZ_int : Integrable (fun ω => ∑ i : Fin K × Fin D, (W_tr ω i - Z ω i) ^ 2) P_T := by
    have hZsq_PT : Integrable (fun ω => ∑ i : Fin K × Fin D, (Z ω i) ^ 2) P_T :=
      integrable_sum_sq_of_measurePreserving (Fin K × Fin D) hZ_meas hZ_mp
    have hdom_int : Integrable (fun ω =>
        2 * (6 * A * (n : ℝ) ^ 4 * Real.log β) + 2 * ∑ i : Fin K × Fin D, (Z ω i) ^ 2) P_T :=
      (integrable_const _).add (hZsq_PT.const_mul 2)
    refine hdom_int.mono'
      (Finset.measurable_sum Finset.univ fun i _ =>
        (((measurable_pi_apply i).comp hWtr_meas).sub
          ((measurable_pi_apply i).comp hZ_meas)).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have hpt_sq : ∀ i : Fin K × Fin D,
        (W_tr ω i - Z ω i) ^ 2 ≤ 2 * (W_tr ω i) ^ 2 + 2 * (Z ω i) ^ 2 := fun i => by
      have h0 := sq_nonneg (W_tr ω i + Z ω i)
      have hid : 2 * (W_tr ω i) ^ 2 + 2 * (Z ω i) ^ 2 - (W_tr ω i - Z ω i) ^ 2 =
          (W_tr ω i + Z ω i) ^ 2 := by ring
      linarith only [h0, hid]
    calc
      (∑ i, (W_tr ω i - Z ω i) ^ 2)
          ≤ ∑ i, (2 * (W_tr ω i) ^ 2 + 2 * (Z ω i) ^ 2) :=
            Finset.sum_le_sum fun i _ => hpt_sq i
      _ = 2 * (∑ i, (W_tr ω i) ^ 2) + 2 * (∑ i, (Z ω i) ^ 2) := by
            rw [Finset.sum_add_distrib]
            exact congrArg₂ (· + ·) (Finset.mul_sum _ _ _).symm (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * (6 * A * (n : ℝ) ^ 4 * Real.log β) + 2 * (∑ i, (Z ω i) ^ 2) :=
            add_le_add (mul_le_mul_of_nonneg_left (hWtr_ball ω) (by norm_num)) (le_refl _)
  have hdom_good_int : Integrable (fun ω =>
      (1 / 2 : ℝ) + 2 * ∑ i : Fin K × Fin D, (W_tr ω i - Z ω i) ^ 2) P_T :=
    (integrable_const (1 / 2 : ℝ)).add (hWtrZ_int.const_mul 2)
  have hL_good_int : Integrable (fun ω => boxTilePlaqL2Loss hm β (V_good ω) (Z ω)) P_T :=
    hdom_good_int.mono' (measurable_boxTilePlaqL2Loss hm β hVg_meas hZ_meas).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (boxTilePlaqL2Loss_nonneg hm β _ _)]
        exact hL_good_pt ω)
  refine ⟨Ω_T, instM_T, P_T, instP_T, Z, V_good, hZ_meas, hVg_meas, hZ_mp, hgood_marg,
    hL_good_int, ?_⟩
  have hae_diff :
      (fun ω => ∑ i : Fin K × Fin D, (W_tr ω i - Z ω i) ^ 2) =ᵐ[P_T]
        (fun ω => ∑ i : Fin K × Fin D, (W ω i - Z ω i) ^ 2) :=
    hWtr_ae.mono fun ω hω => by dsimp only; rw [hω]
  have hmono := integral_mono hL_good_int hdom_good_int hL_good_pt
  rw [integral_add (f := fun _ => (1 / 2 : ℝ))
        (g := fun ω => 2 * ∑ i : Fin K × Fin D, (W_tr ω i - Z ω i) ^ 2)
        (integrable_const (1 / 2 : ℝ)) (hWtrZ_int.const_mul 2),
      integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul,
      integral_const_mul, integral_congr_ae hae_diff] at hmono
  have h1_n3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 * Real.log β := by nlinarith only [hn3_ge1, hlog_gt1]
  have h1 : 1 / 2 + 2 * (2 * ((256 * (D : ℝ) + 2 * M_kl + 8) * (n : ℝ) ^ 3 * Real.log β) + 1) ≤
      (1024 * (D : ℝ) + 8 * M_kl + 35) * (n : ℝ) ^ 3 * Real.log β := by
    linarith only [h1_n3]
  linarith only [hmono, hWZ_l2, hf_kl_le, h1]

/-- **Single-Tile Gaussian `L²` Plaquette Coupling Under Relative-Entropy Control**:
Given any continuous non-negative density `r_m` with respect to `boxTileProbMeasure N m β`
(`∫ r_m dμ_{m, 0} = 1`) satisfying `∫ r_m log r_m dμ_{m, 0} ≤ M_kl * n³ * log β` with
`8 * (M_kl + 1) ≤ tileGoodCoeff N * n`, constructs an exact probability coupling `(Ω, P, π_V, π_Z)`
between `r_m · μ_{m, 0}` and `stdNormalPi (Fin K × Fin D)` whose summed plaquette linearization and
relaxed `2 Ent + 1` Gaussian quadratic-transport `L²` discrepancy is bounded by
`(1050 D + 20 M_kl + 50) n³ log β`. -/
theorem exists_boxTile_l2Coupling_of_kl_le
    {N : ℕ} (hN : 2 ≤ N)
    {m : Fin 4 → ℕ} {n : ℕ} (hm : ∀ ν, 1 ≤ m ν) (hm_le : ∀ ν, m ν ≤ 2 * n)
    (hn4 : 4 ≤ n)
    {β r_chart δ_chart C_jac C_tile : ℝ}
    (hβ_e : Real.exp 1 < β) (hr_pos : 0 < r_chart) (hr_le1 : r_chart ≤ 1)
    (hδ_pos : 0 < δ_chart) (hCjac_pos : 0 < C_jac) (hCtile_pos : 0 < C_tile)
    {V_chart : Set (SUN N)} (hV_open : IsOpen V_chart)
    {Φ_inv : SUN N → (Fin (N ^ 2 - 1) → ℝ)} (hΦ_cont : Continuous Φ_inv)
    {j_haar : (Fin (N ^ 2 - 1) → ℝ) → ℝ} (hj_cont : Continuous j_haar)
    (hball_V : ∀ U : SUN N,
      TruthMines.Core.hsNormSq (((U : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1) < δ_chart ^ 2 →
        U ∈ V_chart)
    (hexp_inv : ∀ x : Fin (N ^ 2 - 1) → ℝ, (∑ a, (x a) ^ 2) < r_chart ^ 2 →
      sunExpCoord (le_trans (by decide) hN) x ∈ V_chart ∧
        Φ_inv (sunExpCoord (le_trans (by decide) hN) x) = x)
    (hV_inv : ∀ U ∈ V_chart,
      (∑ a, (Φ_inv U a) ^ 2) < r_chart ^ 2 ∧
        sunExpCoord (le_trans (by decide) hN) (Φ_inv U) = U)
    (hj_bounds : ∀ x : Fin (N ^ 2 - 1) → ℝ, (∑ a, (x a) ^ 2) < r_chart ^ 2 →
      1 / 2 ≤ j_haar x ∧ j_haar x ≤ 3 / 2 ∧
        |j_haar x - 1| ≤ C_jac * (∑ a, (x a) ^ 2))
    (h_bridge : ∀ {F : (BoxNonTreeLink m → SUN N) → ℝ≥0∞}, Measurable F →
      (∫⁻ V in {V : BoxNonTreeLink m → SUN N | ∀ e, V e ∈ V_chart}, F V ∂(boxTileHaar N m)) =
        ENNReal.ofReal C_tile *
          ∫⁻ z in {z : Fin (Fintype.card (BoxNonTreeLink m)) × Fin (N ^ 2 - 1) → ℝ |
              ∀ e : BoxNonTreeLink m,
                (∑ a : Fin (N ^ 2 - 1), (boxChartLinear hm N β z e a) ^ 2) < r_chart ^ 2},
            ENNReal.ofReal
              ((∏ e : BoxNonTreeLink m, j_haar (boxChartLinear hm N β z e)) *
                Real.exp ((1 / 2 : ℝ) * ∑ i, (z i) ^ 2)) *
              F (boxExpMap (le_trans (by decide) hN) hm β z)
            ∂(stdNormalPi (Fin (Fintype.card (BoxNonTreeLink m)) × Fin (N ^ 2 - 1))))
    (h_tiny : Real.exp (-(((N ^ 2 - 1 : ℕ) : ℝ) * Real.log β)) ≤
      (sunHaar N).real {U : SUN N |
        TruthMines.Core.hsNormSq (((U : SUN N) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ 1 / (16 * β)})
    (h_c4 : 72 * tileGoodCoeff N * (N : ℝ) * (n : ℝ) ^ 5 * Real.log β / β <
      (min r_chart δ_chart) ^ 2)
    (h_c5 : 64 * (n : ℝ) ^ 4 * C_jac *
      (72 * tileGoodCoeff N * (N : ℝ) * (n : ℝ) ^ 5 * Real.log β / β) ≤ 1 / 2)
    (h_c6a : 96 * (n : ℝ) ^ 4 *
      ((1 / (N : ℝ)) * ((6 / β) *
        (24 * (N : ℝ) * (n : ℝ) * (6 * tileGoodCoeff N * (n : ℝ) ^ 4 * Real.log β)) ^ 2)) ≤ 1 / 4)
    (h_c6b : Real.sqrt (96 * (n : ℝ) ^ 4) *
      Real.sqrt (6 * tileGoodCoeff N * (n : ℝ) ^ 4 * Real.log β) *
      Real.sqrt ((1 / (N : ℝ)) * ((6 / β) *
        (24 * (N : ℝ) * (n : ℝ) * (6 * tileGoodCoeff N * (n : ℝ) ^ 4 * Real.log β)) ^ 2)) ≤ 1 / 2)
    (h_c7 : 25 * (N : ℝ) * (6 * (n : ℝ)) * ((N ^ 2 - 1 : ℕ) : ℝ) *
      (256 * (n : ℝ) ^ 3 + 1) ≤ β ^ 2)
    {r_m : (BoxNonTreeLink m → SUN N) → ℝ}
    (hr_cont : Continuous r_m) (hr_nn : ∀ V, 0 ≤ r_m V)
    (hr_int1 : (∫ V, r_m V ∂(boxTileProbMeasure N m β)) = 1)
    {M_kl : ℝ} (hMkl_nn : 0 ≤ M_kl)
    (hr_kl : (∫ V, r_m V * Real.log (r_m V) ∂(boxTileProbMeasure N m β)) ≤
      M_kl * (n : ℝ) ^ 3 * Real.log β)
    (hn_Mkl : 8 * (M_kl + 1) ≤ tileGoodCoeff N * (n : ℝ)) :
    let K : ℕ := Fintype.card (BoxNonTreeLink m)
    let D : ℕ := N ^ 2 - 1
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (π_V : Ω → (BoxNonTreeLink m → SUN N))
      (π_Z : Ω → (Fin K × Fin D → ℝ)),
      Measurable π_V ∧ Measurable π_Z ∧
      MeasurePreserving π_Z P (stdNormalPi (Fin K × Fin D)) ∧
      (∀ {H : (BoxNonTreeLink m → SUN N) → ℝ}, Continuous H →
        (∫ ω, H (π_V ω) ∂P) = ∫ V, H V * r_m V ∂(boxTileProbMeasure N m β)) ∧
      (∑ p : BoxPlaquette m,
        (1 / (N : ℝ)) * ∫ ω,
          TruthMines.Core.hsNormSq
            (boxPlaqScaledMat β m (π_V ω) p - boxLinearPlaqMat hm p (π_Z ω)) ∂P) ≤
        (1050 * (D : ℝ) + 20 * M_kl + 50) * (n : ℝ) ^ 3 * Real.log β := by
  intro K D
  have hN1 : 1 ≤ N := le_trans (by decide) hN
  have hβ_pos : 0 < β := lt_trans (Real.exp_pos 1) hβ_e
  have hlog_gt1 : 1 < Real.log β := (Real.log_exp 1) ▸ Real.log_lt_log (Real.exp_pos 1) hβ_e
  have hlog_nn : 0 ≤ Real.log β := le_of_lt (lt_trans zero_lt_one hlog_gt1)
  have hDr_nn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
  have hn3_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := by
    have : 1 ≤ n ^ 3 := Nat.one_le_pow 3 n (by omega)
    exact_mod_cast this
  have hKr_le : (K : ℝ) ≤ 64 * (n : ℝ) ^ 4 := by
    exact_mod_cast le_trans (Fintype.card_subtype_le _) (card_boxLink_le hm_le)
  let A : ℝ := tileGoodCoeff N
  have hA_pos : 0 < A := by dsimp only [A, tileGoodCoeff]; positivity
  let μ₀ := boxTileProbMeasure N m β
  obtain ⟨R₂, χ_tile, f, hR₂_nn, hR₂_sq_le, hχt_cont, hχt_nn, hχt_le1,
      hZg_pos, h1mZg_le, hrem_Sr_le, hf_cont, hf_nn, hf_supp, hf_int1, hf_marg, hf_kl_le⟩ :=
    exists_boxTile_cutoff_gaussianDensity hN hm hm_le hn4 hβ_e hr_pos hr_le1 hδ_pos hCjac_pos
      hCtile_pos hV_open hΦ_cont hj_cont hball_V hexp_inv hV_inv hj_bounds h_bridge h_tiny
      h_c4 h_c5 h_c6a h_c6b h_c7 hr_cont hr_nn hr_int1 hMkl_nn hr_kl hn_Mkl
  let Z_g : ℝ := ∫ V, χ_tile V * r_m V ∂μ₀
  let B_good : ℝ := (1024 * (D : ℝ) + 8 * M_kl + 35) * (n : ℝ) ^ 3 * Real.log β
  obtain ⟨Ω_T, instM_T, P_T, instP_T, Z, V_good, hZ_meas, hVg_meas, hZ_mp,
      hgood_marg, hL_good_int, hL_good_err⟩ :=
    exists_boxTile_goodPart_l2Coupling hN hm hm_le hn4 hβ_e hr_pos hδ_pos hCjac_pos
      hj_bounds h_c4 h_c5 h_c6a h_c6b hR₂_nn hR₂_sq_le hf_cont hf_nn hf_supp hf_int1
      hf_marg hf_kl_le
  obtain ⟨Ω, instM, P, instP, π_V, π_Z, hπV_meas, hπZ_meas, hπZ_mp, hπV_marg, hL_tot⟩ :=
    abstract_bernoulli_l2_gluing (A_x := fun V => 4 * boxTileAction β m V)
      hr_cont hr_nn hr_int1 hχt_cont hχt_nn hχt_le1 hZg_pos
      hZ_meas hVg_meas hZ_mp hgood_marg
      (boxTilePlaqL2Loss_nonneg hm β)
      (fun hfV hfZ => measurable_boxTilePlaqL2Loss hm β hfV hfZ)
      (continuous_const.mul (continuous_boxTileAction β m))
      (fun V => mul_nonneg (by norm_num) (boxTileAction_nonneg hN1 (le_of_lt hβ_pos) m V))
      (by norm_num : (0 : ℝ) ≤ 2)
      (boxTilePlaqL2Loss_le_action_add_normSq hN1 hm (le_of_lt hβ_pos))
      hL_good_int hL_good_err
  refine ⟨Ω, instM, P, instP, π_V, π_Z, hπV_meas, hπZ_meas, hπZ_mp, hπV_marg, ?_⟩
  obtain ⟨M_act, hMact⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_boxTileAction (N := N) β m).continuousOn
  have hZsq_P : Integrable (fun ω => ∑ i : Fin K × Fin D, (π_Z ω i) ^ 2) P :=
    integrable_sum_sq_of_measurePreserving (Fin K × Fin D) hπZ_meas hπZ_mp
  have hdom_P : Integrable (fun ω =>
      4 * max 0 M_act + 2 * ∑ i : Fin K × Fin D, (π_Z ω i) ^ 2) P :=
    (integrable_const _).add (hZsq_P.const_mul 2)
  have hp_int : ∀ p : BoxPlaquette m,
      Integrable (fun ω => (1 / (N : ℝ)) *
        TruthMines.Core.hsNormSq (boxPlaqScaledMat β m (π_V ω) p - boxLinearPlaqMat hm p (π_Z ω))) P := by
    intro p
    refine hdom_P.mono'
      (measurable_const.mul (measurable_boxPlaqDiff_hsNormSq hm β hπV_meas hπZ_meas p)).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (TruthMines.Core.hsNormSq_nonneg _))]
    have hle_L : (1 / (N : ℝ)) *
        TruthMines.Core.hsNormSq (boxPlaqScaledMat β m (π_V ω) p - boxLinearPlaqMat hm p (π_Z ω)) ≤
        boxTilePlaqL2Loss hm β (π_V ω) (π_Z ω) := by
      unfold boxTilePlaqL2Loss
      exact Finset.single_le_sum
        (f := fun q => (1 / (N : ℝ)) *
          TruthMines.Core.hsNormSq (boxPlaqScaledMat β m (π_V ω) q - boxLinearPlaqMat hm q (π_Z ω)))
        (fun q _ => mul_nonneg (by positivity) (TruthMines.Core.hsNormSq_nonneg _))
        (Finset.mem_univ p)
    have hact_bd : boxTileAction β m (π_V ω) ≤ max 0 M_act :=
      le_trans ((Real.le_norm_self _).trans (hMact _ (Set.mem_univ _))) (le_max_right 0 M_act)
    exact le_trans hle_L (le_trans
      (boxTilePlaqL2Loss_le_action_add_normSq hN1 hm (le_of_lt hβ_pos) _ _)
      (add_le_add (mul_le_mul_of_nonneg_left hact_bd (by norm_num)) (le_refl _)))
  have hsum_swap :
      (∑ p : BoxPlaquette m,
        (1 / (N : ℝ)) * ∫ ω,
          TruthMines.Core.hsNormSq
            (boxPlaqScaledMat β m (π_V ω) p - boxLinearPlaqMat hm p (π_Z ω)) ∂P) =
        ∫ ω, boxTilePlaqL2Loss hm β (π_V ω) (π_Z ω) ∂P := by
    unfold boxTilePlaqL2Loss
    rw [integral_finsetSum Finset.univ fun p _ => hp_int p]
    exact Finset.sum_congr rfl fun p _ => (integral_const_mul _ _).symm
  rw [hsum_swap]
  have hint_r : Integrable r_m μ₀ :=
    hr_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_χr : Integrable (fun V => χ_tile V * r_m V) μ₀ :=
    (hχt_cont.mul hr_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hZg_le1 : Z_g ≤ 1 := by
    rw [← hr_int1]
    exact integral_mono hint_χr hint_r fun V =>
      by simpa only [one_mul] using mul_le_mul_of_nonneg_right (hχt_le1 V) (hr_nn V)
  have hBgood_nn : 0 ≤ B_good := by
    dsimp only [B_good]
    exact mul_nonneg (mul_nonneg (by linarith only [hDr_nn, hMkl_nn]) (by positivity)) hlog_nn
  have h1_term : Z_g * B_good ≤ B_good := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hZg_le1 hBgood_nn
  have hcard_KD : (Fintype.card (Fin K × Fin D) : ℝ) ≤ 64 * (D : ℝ) * (n : ℝ) ^ 4 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]
    have hm_kd := mul_le_mul_of_nonneg_right hKr_le hDr_nn
    linarith only [hm_kd]
  have h3_term :
      (1 - Z_g) * (2 * (Fintype.card (Fin K × Fin D) : ℝ)) ≤
        (2 * M_kl + 2) * (n : ℝ) ^ 3 * Real.log β := by
    have h1_n3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 * Real.log β := by nlinarith only [hn3_ge1, hlog_gt1]
    have hnum_le : 4 * (M_kl * (n : ℝ) ^ 3 * Real.log β + 1) ≤
        4 * ((M_kl + 1) * (n : ℝ) ^ 3 * Real.log β) := by linarith only [h1_n3]
    have hA_def : A = 300 * (D : ℝ) + 300 := rfl
    have hden_pos : 0 < A * (n : ℝ) ^ 4 * Real.log β :=
      mul_pos (mul_pos hA_pos (by positivity)) (lt_trans zero_lt_one hlog_gt1)
    calc
      (1 - Z_g) * (2 * (Fintype.card (Fin K × Fin D) : ℝ))
          ≤ (4 * ((M_kl + 1) * (n : ℝ) ^ 3 * Real.log β) / (A * (n : ℝ) ^ 4 * Real.log β)) *
              (2 * (64 * (D : ℝ) * (n : ℝ) ^ 4)) := by
            refine mul_le_mul
              (le_trans h1mZg_le (div_le_div_of_nonneg_right hnum_le (le_of_lt hden_pos)))
              (mul_le_mul_of_nonneg_left hcard_KD (by norm_num))
              (by positivity)
              (div_nonneg (mul_nonneg (by norm_num)
                (mul_nonneg (mul_nonneg (by linarith only [hMkl_nn]) (by positivity)) hlog_nn))
                (le_of_lt hden_pos))
      _ = ((512 * (D : ℝ)) / A) * ((M_kl + 1) * (n : ℝ) ^ 3) := by
            have hn4_ne : (n : ℝ) ^ 4 ≠ 0 := ne_of_gt (by positivity)
            have hlog_ne : Real.log β ≠ 0 := ne_of_gt (lt_trans zero_lt_one hlog_gt1)
            field_simp [ne_of_gt hA_pos, hn4_ne, hlog_ne]
            ring
      _ ≤ 2 * ((M_kl + 1) * (n : ℝ) ^ 3) := by
            refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by linarith only [hMkl_nn]) (by positivity))
            rw [div_le_iff₀ hA_pos]
            linarith only [hA_def, hDr_nn]
      _ ≤ (2 * M_kl + 2) * (n : ℝ) ^ 3 * Real.log β := by
            have hMn3_nn : 0 ≤ (M_kl + 1) * (n : ℝ) ^ 3 :=
              mul_nonneg (by linarith only [hMkl_nn]) (by positivity)
            have hm_log := mul_le_mul_of_nonneg_left (le_of_lt hlog_gt1) hMn3_nn
            linarith only [hm_log]
  have h1_n3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 * Real.log β := by nlinarith only [hn3_ge1, hlog_gt1]
  have hsum_3 :
      Z_g * B_good +
        (∫ V, (1 - χ_tile V) * (4 * boxTileAction β m V) * r_m V ∂μ₀) +
        (1 - Z_g) * (2 * (Fintype.card (Fin K × Fin D) : ℝ)) ≤
        (1050 * (D : ℝ) + 20 * M_kl + 50) * (n : ℝ) ^ 3 * Real.log β := by
    have h12 : Z_g * B_good +
        (∫ V, (1 - χ_tile V) * (4 * boxTileAction β m V) * r_m V ∂μ₀) ≤
        B_good + 8 * (M_kl * (n : ℝ) ^ 3 * Real.log β + 1) :=
      add_le_add h1_term hrem_Sr_le
    have h123 := add_le_add h12 h3_term
    have hB_def : B_good = (1024 * (D : ℝ) + 8 * M_kl + 35) * (n : ℝ) ^ 3 * Real.log β := rfl
    have hDr_n3 : 0 ≤ (D : ℝ) * ((n : ℝ) ^ 3 * Real.log β) :=
      mul_nonneg hDr_nn (by linarith only [h1_n3])
    have hM_n3 : 0 ≤ M_kl * ((n : ℝ) ^ 3 * Real.log β) :=
      mul_nonneg hMkl_nn (by linarith only [h1_n3])
    linarith only [h123, h1_n3, hB_def, hDr_n3, hM_n3]
  exact le_trans hL_tot hsum_3

end TruthMines.YangMills4DPlaquetteCorrelationLength
