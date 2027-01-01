module

public import TruthMines.Results.YangMills4DMassGap.DoubleSurfaceCancellation

/-! The exact normalized finite-volume covariance and its all-coupling
linked expansion. The unconditional estimate retains the genuine
partition denominator; a bound on that denominator is a separate step. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset
open scoped BigOperators
open TruthMines.Core.MeasureTheory.GaugeTheory

namespace TruthMines.Results.YangMills4DMassGap

variable {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]

def wilsonCovarianceC (b : ℝ) (F G : GaugeConfig 2 L → ℂ) : ℂ :=
  wilsonExpectationC 2 L b (fun U => F U * G U) -
    wilsonExpectationC 2 L b F * wilsonExpectationC 2 L b G

private theorem sum_doubleSurfaceActivity_eq_integral (b : ℝ)
    {F G : GaugeConfig 2 L → ℂ} (hF : Continuous F) (hG : Continuous G) :
    (∑ C ∈ (Finset.univ : Finset (Plaquette4D L)).powerset,
      doubleSurfaceActivity b C F G) =
      ∫ q : GaugeConfig 2 L × GaugeConfig 2 L,
        (F q.1 - F q.2) * (G q.1 - G q.2) *
          ((normalizedPlaquetteProduct (fun _ => b) q.1 : ℂ) *
            (normalizedPlaquetteProduct (fun _ => b) q.2 : ℂ))
        ∂(configHaar 2 L).prod (configHaar 2 L) := by
  unfold doubleSurfaceActivity
  rw [← integral_finsetSum _ (fun C _ =>
    (continuous_doubleSurfaceIntegrand b C hF hG).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
  apply integral_congr_ae
  filter_upwards with q
  simp only [doubleSurfaceIntegrand]
  rw [← Finset.mul_sum, ← Finset.prod_one_add]
  congr 1
  simp only [normalizedPlaquetteProduct, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p _
  simp [doublePlaquetteActive]

private theorem double_integral_expand
    {F G W : GaugeConfig 2 L → ℂ} (hF : Continuous F) (hG : Continuous G) (hW : Continuous W) :
    (∫ q : GaugeConfig 2 L × GaugeConfig 2 L,
      (F q.1 - F q.2) * (G q.1 - G q.2) * (W q.1 * W q.2) ∂(configHaar 2 L).prod (configHaar 2 L)) =
    2 * ((∫ U, W U * (F U * G U) ∂configHaar 2 L) * (∫ U, W U ∂configHaar 2 L) -
      (∫ U, W U * F U ∂configHaar 2 L) * (∫ U, W U * G U ∂configHaar 2 L)) := by
  let f := fun U => W U * F U
  let g := fun U => W U * G U
  let h := fun U => W U * (F U * G U)
  let μ := configHaar 2 L
  let a := fun q : GaugeConfig 2 L × GaugeConfig 2 L => h q.1 * W q.2
  let d := fun q : GaugeConfig 2 L × GaugeConfig 2 L => W q.1 * h q.2
  let e := fun q : GaugeConfig 2 L × GaugeConfig 2 L => f q.1 * g q.2
  let k := fun q : GaugeConfig 2 L × GaugeConfig 2 L => g q.1 * f q.2
  have hf := hW.mul hF
  have hg := hW.mul hG
  have hh := hW.mul (hF.mul hG)
  have ha : Integrable a (μ.prod μ) :=
    ((hh.comp continuous_fst).mul (hW.comp continuous_snd)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hd : Integrable d (μ.prod μ) :=
    ((hW.comp continuous_fst).mul (hh.comp continuous_snd)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he : Integrable e (μ.prod μ) :=
    ((hf.comp continuous_fst).mul (hg.comp continuous_snd)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hk : Integrable k (μ.prod μ) :=
    ((hg.comp continuous_fst).mul (hf.comp continuous_snd)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ q, a q - e q - k q + d q ∂μ.prod μ := by
      apply integral_congr_ae
      filter_upwards with q
      dsimp [a, e, k, d, f, g, h]
      ring
    _ = _ := by
      rw [integral_add (f := fun q => a q - e q - k q) (g := d) ((ha.sub he).sub hk) hd,
        integral_sub (f := fun q => a q - e q) (g := k) (ha.sub he) hk,
        integral_sub (f := a) (g := e) ha he]
      have ha' : (∫ q, a q ∂μ.prod μ) = (∫ u, h u ∂μ) * (∫ u, W u ∂μ) :=
        integral_prod_mul h W
      have he' : (∫ q, e q ∂μ.prod μ) = (∫ u, f u ∂μ) * (∫ u, g u ∂μ) :=
        integral_prod_mul f g
      have hk' : (∫ q, k q ∂μ.prod μ) = (∫ u, g u ∂μ) * (∫ u, f u ∂μ) :=
        integral_prod_mul g f
      have hd' : (∫ q, d q ∂μ.prod μ) = (∫ u, W u ∂μ) * (∫ u, h u ∂μ) :=
        integral_prod_mul W h
      rw [ha', he', hk', hd']
      dsimp only [μ, f, g, h]
      ring

/-- The covariance is the sum of all signed activities, divided by the
exact squared character-normalized partition (and by two). -/
theorem wilsonCovarianceC_eq_doubleSurface_sum {b : ℝ} (hb : 0 ≤ b)
    {F G : GaugeConfig 2 L → ℂ} (hF : Continuous F) (hG : Continuous G) :
    wilsonCovarianceC b F G =
      (∑ C ∈ (Finset.univ : Finset (Plaquette4D L)).powerset, doubleSurfaceActivity b C F G) /
        (2 * (normalizedPlaquettePartition (L := L) (fun _ => b) : ℂ)^2) := by
  let W := fun U : GaugeConfig 2 L => (normalizedPlaquetteProduct (fun _ => b) U : ℂ)
  have hW : Continuous W := Complex.continuous_ofReal.comp (continuous_normalizedPlaquetteProduct _)
  have hZ : (∫ U, W U ∂configHaar 2 L) =
      (normalizedPlaquettePartition (L := L) (fun _ => b) : ℂ) := by
    rw [normalizedPlaquettePartition, ← integral_complex_ofReal]
  have hz := Complex.ofReal_ne_zero.mpr (normalizedPlaquettePartition_uniform_pos (L := L) hb).ne'
  have he := double_integral_expand hF hG hW
  rw [hZ] at he
  rw [wilsonCovarianceC, wilsonExpectationC_eq_normalizedPlaquette b hb,
    wilsonExpectationC_eq_normalizedPlaquette b hb, wilsonExpectationC_eq_normalizedPlaquette b hb,
    sum_doubleSurfaceActivity_eq_integral b hF hG]
  change _ = (∫ q : GaugeConfig 2 L × GaugeConfig 2 L,
    (F q.1 - F q.2) * (G q.1 - G q.2) * (W q.1 * W q.2)
      ∂(configHaar 2 L).prod (configHaar 2 L)) / _
  rw [he]
  field_simp [hz]
  ring

/-- The finite family of occupied surfaces linking the two marked supports. -/
def linkedDoubleSurfaces (S T : Finset (Link4D L)) : Finset (Finset (Plaquette4D L)) := by
  classical
  exact (Finset.univ : Finset (Plaquette4D L)).powerset.filter
    fun C => doubleSurfaceLinks C S T

/-- The exact connected expansion; supports are genuine link-coordinate
supports, not Gibbs-independent plaquettes. -/
theorem wilsonCovarianceC_eq_linked_sum {b : ℝ} (hb : 0 ≤ b)
    {S T : Finset (Link4D L)} {F G : GaugeConfig 2 L → ℂ}
    (hF : Continuous F) (hG : Continuous G)
    (hFS : DependsOn F (S : Set (Link4D L))) (hGT : DependsOn G (T : Set (Link4D L))) :
    wilsonCovarianceC b F G =
      (∑ C ∈ linkedDoubleSurfaces S T, doubleSurfaceActivity b C F G) /
        (2 * (normalizedPlaquettePartition (L := L) (fun _ => b) : ℂ)^2) := by
  classical
  rw [wilsonCovarianceC_eq_doubleSurface_sum hb hF hG]
  congr 1
  symm
  unfold linkedDoubleSurfaces
  exact Finset.sum_filter_of_ne (fun C _ hne =>
    by_contra fun hn => hne (doubleSurfaceActivity_eq_zero_of_not_links b C hFS hGT hn))

/-- Unconditional all-coupling connected bound with the exact denominator. -/
theorem norm_wilsonCovarianceC_le_linked_sum {b : ℝ} (hb : 0 ≤ b)
    {S T : Finset (Link4D L)} {F G : GaugeConfig 2 L → ℂ}
    (hF : Continuous F) (hG : Continuous G)
    (hFS : DependsOn F (S : Set (Link4D L))) (hGT : DependsOn G (T : Set (Link4D L))) :
    ‖wilsonCovarianceC b F G‖ ≤
      (∑ C ∈ linkedDoubleSurfaces S T, ‖doubleSurfaceActivity b C F G‖) /
        (2 * normalizedPlaquettePartition (L := L) (fun _ => b)^2) := by
  classical
  rw [wilsonCovarianceC_eq_linked_sum hb hF hG hFS hGT, norm_div, norm_mul, norm_pow,
    Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg (normalizedPlaquettePartition_uniform_pos (L := L) hb).le]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)

/-- The one-half version follows from the partition lower bound. That lower
bound is not included in the result above or hidden in a definition. -/
theorem norm_wilsonCovarianceC_le_half_linked_sum {b : ℝ} (hb : 0 ≤ b)
    (hZ : 1 ≤ normalizedPlaquettePartition (L := L) (fun _ => b))
    {S T : Finset (Link4D L)} {F G : GaugeConfig 2 L → ℂ}
    (hF : Continuous F) (hG : Continuous G)
    (hFS : DependsOn F (S : Set (Link4D L))) (hGT : DependsOn G (T : Set (Link4D L))) :
    ‖wilsonCovarianceC b F G‖ ≤
      (1/2 : ℝ) * ∑ C ∈ linkedDoubleSurfaces S T, ‖doubleSurfaceActivity b C F G‖ := by
  classical
  refine (norm_wilsonCovarianceC_le_linked_sum hb hF hG hFS hGT).trans ?_
  let v := ∑ C ∈ linkedDoubleSurfaces S T, ‖doubleSurfaceActivity b C F G‖
  have hv : 0 ≤ v := Finset.sum_nonneg fun _ _ => norm_nonneg _
  change v / (2 * normalizedPlaquettePartition (L := L) (fun _ => b)^2) ≤ (1/2:ℝ)*v
  calc
    _ ≤ v / 2 := div_le_div_of_nonneg_left hv (by norm_num) (by nlinarith)
    _ = _ := by ring

end TruthMines.Results.YangMills4DMassGap
