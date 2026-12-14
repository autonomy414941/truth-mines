import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Function.Jacobian
import TruthMines.ReverseBrunnMinkowski.EllipsoidAndReduction

/-!
# Klartag's Log-Laplace Exponential Tilt and Quantitative M-Ellipsoids

Given any centrally symmetric compact convex body `K ⊆ (Fin n → ℝ)` (`1 ≤ n`) with
`0 ∈ interior K`, this module formalizes:

1. **Polar Body Geometry (`polarBody K`)**:
   Compactness, convexity, central symmetry, `0 ∈ interior (polarBody K)`, and positive finite
   Lebesgue volume of both `K` and `polarBody K`.

2. **Exponential-Tilt Cumulant Calculus (`tiltZ`, `tiltMean`, `tiltCov`)**:
   - Lower bound `(volume K).toReal ≤ tiltZ K y` via central symmetry.
   - Convex containment `tiltMean K y ∈ K` via geometric Hahn–Banach separation.
   - Exact Fréchet derivative `HasFDerivAt (tiltMean K) (toLin' (tiltCov K y)).toContinuousLinearMap y`
     and strict positive-definiteness `(tiltCov K y).PosDef`.
   - Global injectivity `Function.Injective (tiltMean K)`.

3. **Quantitative M-Ellipsoid Construction (`exists_klartag_m_ellipsoid`)**:
   Integrating `|(fderiv (tiltMean K) y).det| = (tiltCov K y).det` over `(β * n) • polarBody K`
   via `MeasureTheory.lintegral_abs_det_fderiv_le_addHaar_image` selects a tilt parameter `y_*`
   whose Chebyshev spectral square-root ellipsoid `E` satisfies explicit volume and intersection
   bounds in terms of the Mahler volume product `(volume K) * (volume (polarBody K))`.
-/

namespace TruthMines.ReverseBrunnMinkowski

open Set MeasureTheory Matrix Filter
open scoped Pointwise Topology ENNReal

section PolarBodyGeometry

/-- The polar body `K° = {y : Fin n → ℝ | ∀ x ∈ K, ∑ i, x i * y i ≤ 1}` of `K ⊆ (Fin n → ℝ)`. -/
def polarBody {n : ℕ} (K : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {y : Fin n → ℝ | ∀ x ∈ K, ∑ i : Fin n, x i * y i ≤ 1}

lemma zero_mem_polarBody {n : ℕ} (K : Set (Fin n → ℝ)) : (0 : Fin n → ℝ) ∈ polarBody K := by
  intro x _
  simp

lemma convex_polarBody {n : ℕ} (K : Set (Fin n → ℝ)) : Convex ℝ (polarBody K) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab x hx
  have h1 : a * (∑ i : Fin n, x i * y₁ i) ≤ a * 1 := mul_le_mul_of_nonneg_left (hy₁ x hx) ha
  have h2 : b * (∑ i : Fin n, x i * y₂ i) ≤ b * 1 := mul_le_mul_of_nonneg_left (hy₂ x hx) hb
  have hlin : ∑ i : Fin n, x i * (a * y₁ i + b * y₂ i) =
      a * (∑ i : Fin n, x i * y₁ i) + b * (∑ i : Fin n, x i * y₂ i) := by
    have hpt : ∀ i : Fin n, x i * (a * y₁ i + b * y₂ i) =
        a * (x i * y₁ i) + b * (x i * y₂ i) := fun _ => by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  change ∑ i : Fin n, x i * (a * y₁ i + b * y₂ i) ≤ 1
  linarith

lemma neg_mem_polarBody {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK_symm : ∀ x ∈ K, -x ∈ K) {y : Fin n → ℝ} (hy : y ∈ polarBody K) :
    -y ∈ polarBody K := by
  intro x hx
  have h : ∑ i : Fin n, (-x i) * y i ≤ 1 := by simpa using hy (-x) (hK_symm x hx)
  have heq : (∑ i : Fin n, x i * (-y i)) = ∑ i : Fin n, (-x i) * y i := by
    refine Finset.sum_congr rfl fun i _ => by ring
  change ∑ i : Fin n, x i * (-y i) ≤ 1
  linarith

lemma isClosed_polarBody {n : ℕ} (K : Set (Fin n → ℝ)) : IsClosed (polarBody K) := by
  have heq : polarBody K = ⋂ x ∈ K, {y : Fin n → ℝ | ∑ i : Fin n, x i * y i ≤ 1} := by
    ext y; simp [polarBody]
  rw [heq]
  refine isClosed_biInter fun x _ => ?_
  have hcont : Continuous (fun y : Fin n → ℝ => ∑ i : Fin n, x i * y i) := by fun_prop
  exact isClosed_le hcont continuous_const

/-- Any set `K ⊆ (Fin n → ℝ)` with `0 ∈ interior K` contains `[-δ, δ]^n` for some `0 < δ`, and
therefore has `0 < volume K`. -/
lemma exists_box_subset_of_zero_mem_interior {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK_int : (0 : Fin n → ℝ) ∈ interior K) :
    ∃ δ : ℝ, 0 < δ ∧ Set.pi Set.univ (fun _ : Fin n => Icc (-δ) δ) ⊆ K := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hK_int
  obtain ⟨ε, hε, hball⟩ := hK_int
  refine ⟨ε / 2, by linarith, ?_⟩
  intro x hx
  apply hball
  rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hε]
  intro i
  have hi : x i ∈ Icc (-(ε / 2)) (ε / 2) := hx i trivial
  rw [Real.norm_eq_abs]
  have habs : |x i| ≤ ε / 2 := abs_le.mpr hi
  linarith

lemma volume_pos_and_lt_top_of_isCompact_zero_mem_interior
    {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK_comp : IsCompact K) (hK_int : (0 : Fin n → ℝ) ∈ interior K) :
    0 < volume K ∧ volume K < ⊤ := by
  obtain ⟨δ, hδ, hbox⟩ := exists_box_subset_of_zero_mem_interior hK_int
  have hbox_vol : volume (Set.pi Set.univ (fun _ : Fin n => Icc (-δ) δ)) =
      (ENNReal.ofReal (2 * δ)) ^ n := by
    rw [volume_pi, Measure.pi_pi]
    simp only [Real.volume_Icc, sub_neg_eq_add, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 2; ring
  have hpos : 0 < volume K := by
    refine lt_of_lt_of_le ?_ (measure_mono hbox)
    rw [hbox_vol]
    exact ENNReal.pow_pos (ENNReal.ofReal_pos.mpr (by linarith)) n
  exact ⟨hpos, hK_comp.measure_lt_top⟩

lemma isCompact_polarBody_of_zero_mem_interior
    {n : ℕ} {K : Set (Fin n → ℝ)} (hK_int : (0 : Fin n → ℝ) ∈ interior K) :
    IsCompact (polarBody K) := by
  obtain ⟨δ, hδ, hbox⟩ := exists_box_subset_of_zero_mem_interior hK_int
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_polarBody K) ?_
  rw [Metric.isBounded_iff_subset_closedBall (0 : Fin n → ℝ)]
  refine ⟨1 / δ, ?_⟩
  intro y hy
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [Real.norm_eq_abs, abs_le]
  have hpos_vec : Pi.single i δ ∈ K := by
    apply hbox
    intro j _
    by_cases hji : j = i
    · subst hji; simp [le_of_lt hδ]
    · simp [hji, le_of_lt hδ]
  have hneg_vec : Pi.single i (-δ) ∈ K := by
    apply hbox
    intro j _
    by_cases hji : j = i
    · subst hji; simp [le_of_lt hδ]
    · simp [hji, le_of_lt hδ]
  have h1 := hy (Pi.single i δ) hpos_vec
  have h2 := hy (Pi.single i (-δ)) hneg_vec
  simp only [Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1 h2
  constructor
  · rw [← neg_div, div_le_iff₀' hδ]; linarith
  · rw [le_div_iff₀' hδ]; linarith

lemma zero_mem_interior_polarBody_of_isCompact
    {n : ℕ} {K : Set (Fin n → ℝ)} (hK_comp : IsCompact K) :
    (0 : Fin n → ℝ) ∈ interior (polarBody K) := by
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : Fin n → ℝ) |>.mp hK_comp.isBounded
  let M : ℝ := max R 1 + 1
  have hM_pos : 0 < M := by positivity
  let ε : ℝ := 1 / (((n : ℝ) + 1) * M)
  have hε_pos : 0 < ε := by positivity
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨ε, hε_pos, ?_⟩
  intro y hy x hx
  have hx_ball : ‖x‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR hx
  have hy_lt : ‖y‖ < ε := by
    simpa [Metric.mem_ball, dist_zero_right] using hy
  have hterm : ∀ i : Fin n, x i * y i ≤ M * ε := by
    intro i
    have hxi : |x i| ≤ M := by
      have h1 : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
      have h2 : R ≤ M := by dsimp [M]; linarith [le_max_left R 1]
      linarith
    have hyi : |y i| ≤ ε := by
      have h1 : |y i| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm y i
      linarith
    calc
      x i * y i ≤ |x i * y i| := le_abs_self _
      _ = |x i| * |y i| := abs_mul _ _
      _ ≤ M * ε := mul_le_mul hxi hyi (abs_nonneg _) (le_of_lt hM_pos)
  calc
    ∑ i : Fin n, x i * y i ≤ ∑ _i : Fin n, M * ε := Finset.sum_le_sum fun i _ => hterm i
    _ = (n : ℝ) * (M * ε) := by simp
    _ ≤ ((n : ℝ) + 1) * (M * ε) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 1 := by
          dsimp [ε]
          have hne1 : (n : ℝ) + 1 ≠ 0 := by positivity
          have hne2 : M ≠ 0 := ne_of_gt hM_pos
          field_simp [hne1, hne2]

end PolarBodyGeometry

section ExponentialTiltCalculus

/-- Exponential-tilt partition function `Z_K(y) = ∫ x in K, exp (∑ i, x i * y i)`. -/
noncomputable def tiltZ {n : ℕ} (K : Set (Fin n → ℝ)) (y : Fin n → ℝ) : ℝ :=
  ∫ x in K, Real.exp (∑ i : Fin n, x i * y i)

/-- Unnormalized first moment `M_{K, j}(y) = ∫ x in K, x j * exp (∑ i, x i * y i)`. -/
noncomputable def tiltMom {n : ℕ} (K : Set (Fin n → ℝ)) (j : Fin n) (y : Fin n → ℝ) : ℝ :=
  ∫ x in K, x j * Real.exp (∑ i : Fin n, x i * y i)

/-- Exponential-tilt mean `m_K(y)_j = Z_K(y)⁻¹ * ∫ x in K, x j * exp (∑ i, x i * y i)`. -/
noncomputable def tiltMean {n : ℕ} (K : Set (Fin n → ℝ)) (y : Fin n → ℝ) : Fin n → ℝ :=
  fun j => (tiltZ K y)⁻¹ * tiltMom K j y

/-- Exponential-tilt covariance matrix `Cov_K(y)_{j, k}`. -/
noncomputable def tiltCov {n : ℕ} (K : Set (Fin n → ℝ)) (y : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun j k =>
    (tiltZ K y)⁻¹ *
      ∫ x in K, (x j - tiltMean K y j) * (x k - tiltMean K y k) *
        Real.exp (∑ i : Fin n, x i * y i)

/-- Continuous linear functional `h ↦ ∑ i, v i * h i` on `Fin n → ℝ`. -/
noncomputable def dotCLM {n : ℕ} (v : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin n, v i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i

lemma dotCLM_apply {n : ℕ} (v h : Fin n → ℝ) :
    dotCLM v h = ∑ i : Fin n, v i * h i := by
  simp [dotCLM, smul_eq_mul]

lemma norm_dotCLM_le {n : ℕ} (v : Fin n → ℝ) :
    ‖dotCLM v‖ ≤ ∑ i : Fin n, |v i| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun i _ => abs_nonneg _) fun h => ?_
  rw [dotCLM_apply, Real.norm_eq_abs]
  calc
    |∑ i : Fin n, v i * h i| ≤ ∑ i : Fin n, |v i * h i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin n, |v i| * |h i| := by simp_rw [abs_mul]
    _ ≤ ∑ i : Fin n, |v i| * ‖h‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          simpa [Real.norm_eq_abs] using norm_le_pi_norm h i
    _ = (∑ i : Fin n, |v i|) * ‖h‖ := (Finset.sum_mul _ _ _).symm

lemma integrableOn_continuous_of_isCompact
    {n : ℕ} {K : Set (Fin n → ℝ)} (hK_comp : IsCompact K)
    {g : (Fin n → ℝ) → ℝ} (hg : Continuous g) :
    IntegrableOn g K volume :=
  hg.continuousOn.integrableOn_compact hK_comp

/-- By central symmetry of `K` and `e^t + e^{-t} ≥ 2`, `tiltZ K y ≥ (volume K).toReal`. -/
theorem tiltZ_ge_volume_of_symm
    {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK_comp : IsCompact K) (hK_symm : ∀ x ∈ K, -x ∈ K) (y : Fin n → ℝ) :
    (volume K).toReal ≤ tiltZ K y := by
  have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
  have hint_pos : IntegrableOn (fun x : Fin n → ℝ => Real.exp (∑ i : Fin n, x i * y i)) K volume :=
    integrableOn_continuous_of_isCompact hK_comp (by fun_prop)
  have hint_neg : IntegrableOn (fun x : Fin n → ℝ => Real.exp (∑ i : Fin n, (-x i) * y i)) K volume :=
    integrableOn_continuous_of_isCompact hK_comp (by fun_prop)
  -- Negation preserves `volume.restrict K`.
  have hneg_pre : Neg.neg ⁻¹' K = K := by
    ext x
    exact ⟨fun hx => by simpa using hK_symm (-x) hx, fun hx => hK_symm x hx⟩
  have hneg_eq :
      (∫ x in K, Real.exp (∑ i : Fin n, (-x i) * y i)) =
        ∫ x in K, Real.exp (∑ i : Fin n, x i * y i) := by
    have h1 : (∫ x in K, Real.exp (∑ i : Fin n, (-x i) * y i)) =
        ∫ x, Set.indicator K (fun z : Fin n → ℝ => Real.exp (∑ i : Fin n, z i * y i)) (-x) := by
      rw [← integral_indicator hK_meas]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      by_cases hx : x ∈ K
      · have hnx : -x ∈ K := hK_symm x hx
        simp [Set.indicator_of_mem, hx, hnx]
      · have hnx : -x ∉ K := fun h => hx (by simpa using hK_symm (-x) h)
        simp [Set.indicator_of_notMem, hx, hnx]
    rw [h1, integral_neg_eq_self, integral_indicator hK_meas]
  have h2Z : 2 * tiltZ K y =
      ∫ x in K, (Real.exp (∑ i : Fin n, x i * y i) + Real.exp (∑ i : Fin n, (-x i) * y i)) := by
    rw [integral_add hint_pos hint_neg, hneg_eq]
    dsimp [tiltZ]; ring
  have hcosh_ge : ∀ x : Fin n → ℝ,
      (2 : ℝ) ≤ Real.exp (∑ i : Fin n, x i * y i) + Real.exp (∑ i : Fin n, (-x i) * y i) := by
    intro x
    let t : ℝ := ∑ i : Fin n, x i * y i
    have ht_neg : (∑ i : Fin n, (-x i) * y i) = -t := by
      dsimp [t]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [ht_neg]
    have h1 := Real.add_one_le_exp t
    have h2 := Real.add_one_le_exp (-t)
    -- Better: `(exp(t/2) - exp(-t/2))^2 ≥ 0` avoids cancellation only giving `2` directly!
    linarith
  have hint_two : IntegrableOn (fun _ : Fin n → ℝ => (2 : ℝ)) K volume :=
    integrableOn_continuous_of_isCompact hK_comp continuous_const
  have hle : (∫ _x in K, (2 : ℝ)) ≤
      ∫ x in K, (Real.exp (∑ i : Fin n, x i * y i) + Real.exp (∑ i : Fin n, (-x i) * y i)) :=
    setIntegral_mono_on hint_two (hint_pos.add hint_neg) hK_meas fun x _ => hcosh_ge x
  have hconst : (∫ _x in K, (2 : ℝ)) = 2 * (volume K).toReal := by
    simp [Measure.real, mul_comm]
  linarith

lemma tiltZ_pos_of_isCompact_zero_mem_interior
    {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK_comp : IsCompact K) (hK_symm : ∀ x ∈ K, -x ∈ K)
    (hK_int : (0 : Fin n → ℝ) ∈ interior K) (y : Fin n → ℝ) :
    0 < tiltZ K y := by
  have ⟨hpos, hfin⟩ := volume_pos_and_lt_top_of_isCompact_zero_mem_interior hK_comp hK_int
  exact lt_of_lt_of_le (ENNReal.toReal_pos (ne_of_gt hpos) (ne_of_lt hfin))
    (tiltZ_ge_volume_of_symm hK_comp hK_symm y)

/-- By geometric Hahn–Banach separation, `tiltMean K y ∈ K` for every compact convex `K` with
`0 < tiltZ K y`. -/
theorem tiltMean_mem_of_convex_isCompact
    {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK_conv : Convex ℝ K) (hK_comp : IsCompact K)
    {y : Fin n → ℝ} (hZ_pos : 0 < tiltZ K y) :
    tiltMean K y ∈ K := by
  by_contra hnot
  obtain ⟨f, u, hfu_K, huf_m⟩ :=
    geometric_hahn_banach_closed_point hK_conv hK_comp.isClosed hnot
  -- Expand `f z = ∑ j, z j * f (Pi.single j 1)`.
  have hf_expand : ∀ z : Fin n → ℝ, f z = ∑ j : Fin n, z j * f (Pi.single j 1) := by
    intro z
    have hz : z = ∑ j : Fin n, z j • Pi.single j (1 : ℝ) := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hz]
    simp [map_sum, smul_eq_mul]
  have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
  have hint_exp : IntegrableOn (fun x : Fin n → ℝ => Real.exp (∑ i : Fin n, x i * y i)) K volume :=
    integrableOn_continuous_of_isCompact hK_comp (by fun_prop)
  have hint_fx : IntegrableOn
      (fun x : Fin n → ℝ => f x * Real.exp (∑ i : Fin n, x i * y i)) K volume :=
    integrableOn_continuous_of_isCompact hK_comp (by fun_prop)
  have hfm_eq : f (tiltMean K y) =
      (tiltZ K y)⁻¹ * ∫ x in K, f x * Real.exp (∑ i : Fin n, x i * y i) := by
    rw [hf_expand (tiltMean K y)]
    dsimp [tiltMean, tiltMom]
    have hsum : (∑ j : Fin n, ((tiltZ K y)⁻¹ * ∫ x in K, x j * Real.exp (∑ i : Fin n, x i * y i)) *
        f (Pi.single j 1)) =
        (tiltZ K y)⁻¹ * ∑ j : Fin n, ∫ x in K,
          (x j * f (Pi.single j 1)) * Real.exp (∑ i : Fin n, x i * y i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_assoc, ← integral_mul_const]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun x => by dsimp only; ring)
    rw [hsum, ← integral_finsetSum]
    · congr 1
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [hf_expand x, Finset.sum_mul]
    · intro j _
      exact integrableOn_continuous_of_isCompact hK_comp (by fun_prop)
  have hle_int : (∫ x in K, f x * Real.exp (∑ i : Fin n, x i * y i)) ≤
      ∫ x in K, u * Real.exp (∑ i : Fin n, x i * y i) := by
    refine setIntegral_mono_on hint_fx (hint_exp.const_mul u) hK_meas fun x hx => ?_
    exact mul_le_mul_of_nonneg_right (le_of_lt (hfu_K x hx)) (le_of_lt (Real.exp_pos _))
  have hconst_u : (∫ x in K, u * Real.exp (∑ i : Fin n, x i * y i)) = u * tiltZ K y := by
    dsimp [tiltZ]
    exact integral_const_mul u _
  have hfm_le : f (tiltMean K y) ≤ u := by
    rw [hfm_eq]
    calc
      (tiltZ K y)⁻¹ * ∫ x in K, f x * Real.exp (∑ i : Fin n, x i * y i)
          ≤ (tiltZ K y)⁻¹ * (u * tiltZ K y) :=
            mul_le_mul_of_nonneg_left (hconst_u ▸ hle_int) (inv_nonneg.mpr (le_of_lt hZ_pos))
      _ = u := by field_simp [ne_of_gt hZ_pos]
  linarith

/-- Parametric differentiation of `y ↦ ∫ x in K, g x * exp (∑ i, x i * y i)` on compact `K`. -/
lemma hasFDerivAt_weighted_tilt_integral
    {n : ℕ} {K : Set (Fin n → ℝ)} (hK_comp : IsCompact K)
    {g : (Fin n → ℝ) → ℝ} (hg : Continuous g) (y₀ : Fin n → ℝ) :
    HasFDerivAt
      (fun y : Fin n → ℝ => ∫ x in K, g x * Real.exp (∑ i : Fin n, x i * y i))
      (∫ x in K, (g x * Real.exp (∑ i : Fin n, x i * y₀ i)) • dotCLM x)
      y₀ := by
  -- Uniformly bound `|g x|` and `‖x‖` on compact `K`, and differentiate on `Metric.ball y₀ 1`.
  obtain ⟨Rx, hRx⟩ := Metric.isBounded_iff_subset_closedBall (0 : Fin n → ℝ) |>.mp hK_comp.isBounded
  obtain ⟨Rg, hRg⟩ := Metric.isBounded_iff_subset_closedBall (0 : ℝ) |>.mp (hK_comp.image hg).isBounded
  let Mx : ℝ := max Rx 0 + 1
  let Mg : ℝ := max Rg 0 + 1
  let Bnd : ℝ := Mg * Real.exp ((n : ℝ) * Mx * (‖y₀‖ + 1)) * ((n : ℝ) * Mx)
  let F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ :=
    fun y x => g x * Real.exp (∑ i : Fin n, x i * y i)
  let F' : (Fin n → ℝ) → (Fin n → ℝ) → ((Fin n → ℝ) →L[ℝ] ℝ) :=
    fun y x => (g x * Real.exp (∑ i : Fin n, x i * y i)) • dotCLM x
  have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
  have hμ_fin : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK_comp.measure_lt_top⟩
  have h_pt_diff : ∀ x : Fin n → ℝ, ∀ y : Fin n → ℝ, HasFDerivAt (fun z => F z x) (F' y x) y := by
    intro x y
    have hlin : HasFDerivAt (fun z : Fin n → ℝ => ∑ i : Fin n, x i * z i) (dotCLM x) y := by
      have heq : (fun z : Fin n → ℝ => ∑ i : Fin n, x i * z i) = fun z => dotCLM x z := by
        ext z; exact (dotCLM_apply x z).symm
      rw [heq]
      exact (dotCLM x).hasFDerivAt
    have hexp : HasFDerivAt (fun z : Fin n → ℝ => Real.exp (∑ i : Fin n, x i * z i))
        (Real.exp (∑ i : Fin n, x i * y i) • dotCLM x) y :=
      (Real.hasDerivAt_exp _).comp_hasFDerivAt y hlin
    simpa [F, F', smul_smul, mul_comm (g x)] using hexp.const_mul (g x)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (F := F) (F' := F')
    (μ := volume.restrict K) (s := Metric.ball y₀ 1) (bound := fun _ => Bnd)
    (Metric.ball_mem_nhds y₀ zero_lt_one) ?_ ?_ ?_ ?_ (integrableOn_continuous_of_isCompact hK_comp continuous_const) ?_
  · refine Eventually.of_forall fun y => ?_
    exact (hg.mul (by fun_prop)).aestronglyMeasurable
  · exact integrableOn_continuous_of_isCompact hK_comp (hg.mul (by fun_prop))
  · have hcontF' : Continuous (F' y₀) := by
      dsimp [F', dotCLM]
      fun_prop
    exact hcontF'.aestronglyMeasurable
  · refine (ae_restrict_mem hK_meas).mono fun x hx y hy => ?_
    have hx_le : ‖x‖ ≤ Mx := by
      have h1 : ‖x‖ ≤ Rx := by simpa [Metric.mem_closedBall, dist_zero_right] using hRx hx
      have h2 : Rx ≤ max Rx 0 := le_max_left _ _
      dsimp [Mx]; linarith
    have hg_le : |g x| ≤ Mg := by
      have h1 : |g x| ≤ Rg := by
        simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hRg ⟨x, hx, rfl⟩
      have h2 : Rg ≤ max Rg 0 := le_max_left _ _
      dsimp [Mg]; linarith
    have hy_le : ‖y‖ ≤ ‖y₀‖ + 1 := by
      have h1 : dist y y₀ < 1 := Metric.mem_ball.mp hy
      have h2 : ‖y‖ - ‖y₀‖ ≤ ‖y - y₀‖ := norm_sub_norm_le y y₀
      rw [dist_eq_norm] at h1
      linarith
    have hsum_x : ∑ i : Fin n, |x i| ≤ (n : ℝ) * Mx := by
      calc
        ∑ i : Fin n, |x i| ≤ ∑ _i : Fin n, Mx := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hi : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
          linarith
        _ = (n : ℝ) * Mx := by simp
    have hinner_le : ∑ i : Fin n, x i * y i ≤ (n : ℝ) * Mx * (‖y₀‖ + 1) := by
      calc
        ∑ i : Fin n, x i * y i ≤ ∑ i : Fin n, |x i| * |y i| := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← abs_mul]; exact le_abs_self _
        _ ≤ ∑ i : Fin n, Mx * (‖y₀‖ + 1) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hxi : |x i| ≤ Mx :=
            le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i) hx_le
          have hyi : |y i| ≤ ‖y₀‖ + 1 :=
            le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm y i) hy_le
          exact mul_le_mul hxi hyi (abs_nonneg _) (by dsimp [Mx]; positivity)
        _ = (n : ℝ) * (Mx * (‖y₀‖ + 1)) := by simp
        _ = (n : ℝ) * Mx * (‖y₀‖ + 1) := by ring
    dsimp [F']
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      (|g x| * Real.exp (∑ i : Fin n, x i * y i)) * ‖dotCLM x‖
          ≤ (Mg * Real.exp ((n : ℝ) * Mx * (‖y₀‖ + 1))) * ((n : ℝ) * Mx) := by
            refine mul_le_mul ?_ (le_trans (norm_dotCLM_le x) hsum_x) (norm_nonneg _) (by positivity)
            exact mul_le_mul hg_le (Real.exp_le_exp.mpr hinner_le) (le_of_lt (Real.exp_pos _))
              (by dsimp [Mg]; positivity)
      _ = Bnd := rfl
  · exact ae_of_all _ fun x y _ => h_pt_diff x y

/-- Exact Fréchet derivative of `tiltMean K` equals `(toLin' (tiltCov K y)).toContinuousLinearMap`. -/
theorem hasFDerivAt_tiltMean
    {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK_comp : IsCompact K)
    (y₀ : Fin n → ℝ) (hZ : tiltZ K y₀ ≠ 0) :
    HasFDerivAt (tiltMean K) (Matrix.toLin' (tiltCov K y₀)).toContinuousLinearMap y₀ := by
  let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := (Matrix.toLin' (tiltCov K y₀)).toContinuousLinearMap
  refine hasFDerivAt_pi'' fun j => ?_
  have hZ_diff : HasFDerivAt (tiltZ K)
      (∫ x in K, (1 * Real.exp (∑ i : Fin n, x i * y₀ i)) • dotCLM x) y₀ := by
    have hraw := hasFDerivAt_weighted_tilt_integral hK_comp (g := fun _ => (1 : ℝ)) continuous_const y₀
    have hfn : (fun y : Fin n → ℝ => ∫ x in K, (1 : ℝ) * Real.exp (∑ i : Fin n, x i * y i)) = tiltZ K := by
      ext y; simp [tiltZ]
    rwa [hfn] at hraw
  have hM_diff : HasFDerivAt (tiltMom K j)
      (∫ x in K, (x j * Real.exp (∑ i : Fin n, x i * y₀ i)) • dotCLM x) y₀ :=
    hasFDerivAt_weighted_tilt_integral hK_comp (g := fun x => x j) (continuous_apply j) y₀
  have hZ_inv : HasFDerivAt (fun y => (tiltZ K y)⁻¹)
      (-(tiltZ K y₀ ^ 2)⁻¹ • ∫ x in K, (1 * Real.exp (∑ i : Fin n, x i * y₀ i)) • dotCLM x) y₀ := by
    have h1 := (hasDerivAt_inv hZ).comp_hasFDerivAt y₀ hZ_diff
    convert h1 using 1
    ext h
    simp
  have hquot := hZ_inv.mul hM_diff
  convert hquot using 1
  · rfl
  ext h
  -- Evaluate both continuous linear functionals at `h : Fin n → ℝ`.
  have hint1 : IntegrableOn
      (fun x : Fin n → ℝ => (1 * Real.exp (∑ i : Fin n, x i * y₀ i)) • dotCLM x) K volume := by
    have hc : Continuous (fun x : Fin n → ℝ =>
        (1 * Real.exp (∑ i : Fin n, x i * y₀ i)) • dotCLM x) := by
      dsimp [dotCLM]; fun_prop
    exact hc.continuousOn.integrableOn_compact hK_comp
  have hint2 : IntegrableOn
      (fun x : Fin n → ℝ => (x j * Real.exp (∑ i : Fin n, x i * y₀ i)) • dotCLM x) K volume := by
    have hc : Continuous (fun x : Fin n → ℝ =>
        (x j * Real.exp (∑ i : Fin n, x i * y₀ i)) • dotCLM x) := by
      dsimp [dotCLM]; fun_prop
    exact hc.continuousOn.integrableOn_compact hK_comp
  let ev : ((Fin n → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ h
  have hev1 : (∫ x in K, (1 * Real.exp (∑ i : Fin n, x i * y₀ i)) • dotCLM x) h =
      ∫ x in K, Real.exp (∑ i : Fin n, x i * y₀ i) * (∑ k : Fin n, x k * h k) := by
    change ev (∫ x in K, (1 * Real.exp (∑ i : Fin n, x i * y₀ i)) • dotCLM x) = _
    rw [← ev.integral_comp_comm hint1]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp [ev, dotCLM_apply]
  have hev2 : (∫ x in K, (x j * Real.exp (∑ i : Fin n, x i * y₀ i)) • dotCLM x) h =
      ∫ x in K, x j * Real.exp (∑ i : Fin n, x i * y₀ i) * (∑ k : Fin n, x k * h k) := by
    change ev (∫ x in K, (x j * Real.exp (∑ i : Fin n, x i * y₀ i)) • dotCLM x) = _
    rw [← ev.integral_comp_comm hint2]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp [ev, dotCLM_apply]
  -- Evaluate LHS `((proj j).comp L) h`.
  have hlhs : ((ContinuousLinearMap.proj j).comp L) h =
      ∑ k : Fin n, tiltCov K y₀ j k * h k := by
    simp [L, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  rw [hlhs]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    hev1, hev2]
  -- Expand `∑ k, tiltCov K y₀ j k * h k` into a single integral over `K` and match algebraically.
  have hcov_sum : (∑ k : Fin n, tiltCov K y₀ j k * h k) =
      (tiltZ K y₀)⁻¹ * ∫ x in K,
        (x j - tiltMean K y₀ j) * (∑ k : Fin n, (x k - tiltMean K y₀ k) * h k) *
          Real.exp (∑ i : Fin n, x i * y₀ i) := by
    dsimp [tiltCov]
    have hpull : (∑ k : Fin n, ((tiltZ K y₀)⁻¹ * ∫ x in K,
          (x j - tiltMean K y₀ j) * (x k - tiltMean K y₀ k) *
            Real.exp (∑ i : Fin n, x i * y₀ i)) * h k) =
        (tiltZ K y₀)⁻¹ * ∑ k : Fin n, ∫ x in K,
          ((x j - tiltMean K y₀ j) * ((x k - tiltMean K y₀ k) * h k) *
            Real.exp (∑ i : Fin n, x i * y₀ i)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_assoc, ← integral_mul_const]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun x => by ring)
    rw [hpull, ← integral_finsetSum]
    · congr 1
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    · intro k _
      exact integrableOn_continuous_of_isCompact hK_comp (by fun_prop)
  rw [hcov_sum]
  -- Notice `∫ x in K, (x j - m j) * C * exp(...) = 0` for any constant `C`, because `∫ (x j - m j) exp = 0`!
  have hzero_center : ∫ x in K, (x j - tiltMean K y₀ j) * Real.exp (∑ i : Fin n, x i * y₀ i) = 0 := by
    have h1 : IntegrableOn (fun x : Fin n → ℝ => x j * Real.exp (∑ i : Fin n, x i * y₀ i)) K volume :=
      integrableOn_continuous_of_isCompact hK_comp (by fun_prop)
    have h2 : IntegrableOn
        (fun x : Fin n → ℝ => tiltMean K y₀ j * Real.exp (∑ i : Fin n, x i * y₀ i)) K volume :=
      integrableOn_continuous_of_isCompact hK_comp (by fun_prop)
    have hsub : (fun x : Fin n → ℝ => (x j - tiltMean K y₀ j) * Real.exp (∑ i : Fin n, x i * y₀ i)) =
        fun x => x j * Real.exp (∑ i : Fin n, x i * y₀ i) -
          tiltMean K y₀ j * Real.exp (∑ i : Fin n, x i * y₀ i) := by
      ext x; ring
    rw [hsub, integral_sub h1 h2, integral_const_mul]
    dsimp [tiltMean, tiltMom, tiltZ]
    have : (∫ x in K, Real.exp (∑ i : Fin n, x i * y₀ i)) ≠ 0 := hZ
    field_simp [this]
    ring
  let C_h : ℝ := ∑ k : Fin n, tiltMean K y₀ k * h k
  have hsplit_int :
      (∫ x in K, (x j - tiltMean K y₀ j) * (∑ k : Fin n, (x k - tiltMean K y₀ k) * h k) *
          Real.exp (∑ i : Fin n, x i * y₀ i)) =
      (∫ x in K, x j * Real.exp (∑ i : Fin n, x i * y₀ i) * (∑ k : Fin n, x k * h k)) -
      tiltMean K y₀ j * (∫ x in K, Real.exp (∑ i : Fin n, x i * y₀ i) * (∑ k : Fin n, x k * h k)) -
      C_h * (∫ x in K, (x j - tiltMean K y₀ j) * Real.exp (∑ i : Fin n, x i * y₀ i)) := by
    have hiA : IntegrableOn
        (fun x : Fin n → ℝ => x j * Real.exp (∑ i : Fin n, x i * y₀ i) * (∑ k : Fin n, x k * h k)) K volume :=
      integrableOn_continuous_of_isCompact hK_comp (by fun_prop)
    have hiB : IntegrableOn
        (fun x : Fin n → ℝ => tiltMean K y₀ j *
          (Real.exp (∑ i : Fin n, x i * y₀ i) * (∑ k : Fin n, x k * h k))) K volume :=
      integrableOn_continuous_of_isCompact hK_comp (by fun_prop)
    have hiC : IntegrableOn
        (fun x : Fin n → ℝ => C_h * ((x j - tiltMean K y₀ j) *
          Real.exp (∑ i : Fin n, x i * y₀ i))) K volume :=
      integrableOn_continuous_of_isCompact hK_comp (by fun_prop)
    have hpt : (fun x : Fin n → ℝ =>
        (x j - tiltMean K y₀ j) * (∑ k : Fin n, (x k - tiltMean K y₀ k) * h k) *
          Real.exp (∑ i : Fin n, x i * y₀ i)) =
        fun x =>
          (x j * Real.exp (∑ i : Fin n, x i * y₀ i) * (∑ k : Fin n, x k * h k) -
           tiltMean K y₀ j * (Real.exp (∑ i : Fin n, x i * y₀ i) * (∑ k : Fin n, x k * h k))) -
          C_h * ((x j - tiltMean K y₀ j) * Real.exp (∑ i : Fin n, x i * y₀ i)) := by
      ext x
      have hsum_diff : (∑ k : Fin n, (x k - tiltMean K y₀ k) * h k) =
          (∑ k : Fin n, x k * h k) - C_h := by
        dsimp [C_h]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hsum_diff]
      ring
    have hs1 := integral_sub (hiA.sub hiB) hiC
    have hs2 := integral_sub hiA hiB
    dsimp only [Pi.sub_apply] at hs1 hs2
    rw [hpt, hs1, hs2, integral_const_mul, integral_const_mul]
  rw [hsplit_int, hzero_center, mul_zero, sub_zero]
  dsimp [tiltMean]
  field_simp [hZ]
  ring

/-- Quadratic form identity for `tiltCov K y`. -/
lemma dotProduct_tiltCov_mulVec
    {n : ℕ} {K : Set (Fin n → ℝ)} (hK_comp : IsCompact K)
    (y v : Fin n → ℝ) :
    v ⬝ᵥ (tiltCov K y *ᵥ v) =
      (tiltZ K y)⁻¹ * ∫ x in K,
        (∑ j : Fin n, v j * (x j - tiltMean K y j)) ^ 2 * Real.exp (∑ i : Fin n, x i * y i) := by
  dsimp [dotProduct, mulVec, tiltCov]
  have houter : (∑ j : Fin n, v j * ∑ k : Fin n,
      ((tiltZ K y)⁻¹ * ∫ x in K, (x j - tiltMean K y j) * (x k - tiltMean K y k) *
        Real.exp (∑ i : Fin n, x i * y i)) * v k) =
      (tiltZ K y)⁻¹ * ∑ j : Fin n, ∑ k : Fin n, ∫ x in K,
        (v j * (x j - tiltMean K y j)) * (v k * (x k - tiltMean K y k)) *
          Real.exp (∑ i : Fin n, x i * y i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : v j * (((tiltZ K y)⁻¹ * ∫ x in K,
        (x j - tiltMean K y j) * (x k - tiltMean K y k) * Real.exp (∑ i : Fin n, x i * y i)) * v k) =
        (tiltZ K y)⁻¹ * ((v j * v k) * ∫ x in K,
          (x j - tiltMean K y j) * (x k - tiltMean K y k) * Real.exp (∑ i : Fin n, x i * y i)) := by
      ring
    rw [h1, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x => by ring)
  rw [houter]
  congr 1
  have hinner_sum : ∀ j : Fin n,
      (∑ k : Fin n, ∫ x in K, (v j * (x j - tiltMean K y j)) * (v k * (x k - tiltMean K y k)) *
        Real.exp (∑ i : Fin n, x i * y i)) =
      ∫ x in K, ∑ k : Fin n, (v j * (x j - tiltMean K y j)) * (v k * (x k - tiltMean K y k)) *
        Real.exp (∑ i : Fin n, x i * y i) := by
    intro j
    exact (integral_finsetSum _ fun k _ =>
      integrableOn_continuous_of_isCompact hK_comp (by fun_prop)).symm
  simp_rw [hinner_sum]
  rw [← integral_finsetSum]
  · refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    have hsq : (∑ j : Fin n, v j * (x j - tiltMean K y j)) ^ 2 =
        ∑ j : Fin n, ∑ k : Fin n, (v j * (x j - tiltMean K y j)) * (v k * (x k - tiltMean K y k)) := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
    rw [hsq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
  · intro j _
    exact integrableOn_continuous_of_isCompact hK_comp (by fun_prop)

/-- Strict positive-definiteness of `tiltCov K y` when `K` is compact and `0 ∈ interior K`. -/
theorem tiltCov_posDef
    {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK_comp : IsCompact K) (hK_int : (0 : Fin n → ℝ) ∈ interior K)
    (y : Fin n → ℝ) (hZ_pos : 0 < tiltZ K y) :
    (tiltCov K y).PosDef := by
  have hsymm : (tiltCov K y).IsHermitian := by
    ext j k
    change tiltCov K y k j = tiltCov K y j k
    dsimp [tiltCov]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x => by ring)
  refine PosDef.of_dotProduct_mulVec_pos hsymm fun v hv => ?_
  change 0 < v ⬝ᵥ (tiltCov K y *ᵥ v)
  rw [dotProduct_tiltCov_mulVec hK_comp y v]
  refine mul_pos (inv_pos.mpr hZ_pos) ?_
  -- Find `j₀` with `v j₀ ≠ 0` and an interior point `x₀ ∈ interior K` where the linear form is nonzero.
  have hex_j : ∃ j₀ : Fin n, v j₀ ≠ 0 := by
    by_contra! hall
    apply hv; ext j; exact hall j
  obtain ⟨j₀, hj₀⟩ := hex_j
  obtain ⟨δ, hδ, hbox⟩ := exists_box_subset_of_zero_mem_interior hK_int
  let x_plus : Fin n → ℝ := Pi.single j₀ (δ / 2)
  let x_minus : Fin n → ℝ := Pi.single j₀ (-(δ / 2))
  let φ : (Fin n → ℝ) → ℝ := fun x => ∑ j : Fin n, v j * (x j - tiltMean K y j)
  have hdiff_pm : φ x_plus - φ x_minus = δ * v j₀ := by
    dsimp [φ, x_plus, x_minus]
    rw [← Finset.sum_sub_distrib]
    have hpt : ∀ j : Fin n,
        v j * ((Pi.single j₀ (δ / 2) : Fin n → ℝ) j - tiltMean K y j) -
          v j * ((Pi.single j₀ (-(δ / 2)) : Fin n → ℝ) j - tiltMean K y j) =
        if j = j₀ then δ * v j₀ else 0 := by
      intro j
      by_cases h : j = j₀
      · subst h; simp; ring
      · simp [h]
    simp_rw [hpt, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hne_pm : φ x_plus ≠ 0 ∨ φ x_minus ≠ 0 := by
    by_contra! hboth
    have h0 : φ x_plus - φ x_minus = 0 := by rw [hboth.1, hboth.2, sub_self]
    rw [hdiff_pm] at h0
    exact mul_ne_zero (ne_of_gt hδ) hj₀ h0
  -- Whichever of `x_plus, x_minus` makes `φ x₀ ≠ 0` has `[-δ/4, δ/4]^n` neighborhood inside `K`.
  have hbox_mem : ∀ (c : ℝ), |c| ≤ δ / 2 →
      ∀ z : Fin n → ℝ, (∀ i, |z i - (Pi.single j₀ c : Fin n → ℝ) i| ≤ δ / 2) → z ∈ K := by
    intro c hc z hz
    apply hbox
    intro i _
    rw [mem_Icc, ← abs_le]
    have h1 := hz i
    have h2 : |(Pi.single j₀ c : Fin n → ℝ) i| ≤ δ / 2 := by
      by_cases hi : i = j₀
      · subst hi; simpa using hc
      · simp [hi]; linarith
    have htri : |z i| ≤ |z i - (Pi.single j₀ c : Fin n → ℝ) i| + |(Pi.single j₀ c : Fin n → ℝ) i| := by
      simpa using abs_add_le (z i - (Pi.single j₀ c : Fin n → ℝ) i) ((Pi.single j₀ c : Fin n → ℝ) i)
    linarith
  obtain ⟨x₀, hx₀_sub, hφ₀⟩ : ∃ x₀ : Fin n → ℝ,
      (∀ z, (∀ i, |z i - x₀ i| ≤ δ / 2) → z ∈ K) ∧ φ x₀ ≠ 0 := by
    rcases hne_pm with hp | hm
    · exact ⟨x_plus, hbox_mem (δ / 2) (by rw [abs_of_pos (by linarith)]) , hp⟩
    · exact ⟨x_minus, hbox_mem (-(δ / 2)) (by rw [abs_neg, abs_of_pos (by linarith)]), hm⟩
  let ψ : (Fin n → ℝ) → ℝ := fun x => (φ x) ^ 2 * Real.exp (∑ i : Fin n, x i * y i)
  have hψ_cont : Continuous ψ := by dsimp [ψ, φ]; fun_prop
  have hψ_nonneg : ∀ x, 0 ≤ ψ x := fun x => mul_nonneg (sq_nonneg _) (le_of_lt (Real.exp_pos _))
  have hψ₀_pos : 0 < ψ x₀ := mul_pos (sq_pos_of_ne_zero hφ₀) (Real.exp_pos _)
  -- By continuity at `x₀`, choose `r ∈ (0, δ / 2]` such that `ψ z ≥ ψ x₀ / 2` on the small cube.
  have hev : ∀ᶠ z in 𝓝 x₀, ψ x₀ / 2 ≤ ψ z :=
    hψ_cont.continuousAt.eventually (le_mem_nhds (by linarith))
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hψ_ball⟩ := hev
  let η : ℝ := min (δ / 2) (ε / 2)
  have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
  let Q : Set (Fin n → ℝ) := Set.pi Set.univ (fun i => Icc (x₀ i - η) (x₀ i + η))
  have hQ_sub_K : Q ⊆ K := by
    intro z hz
    apply hx₀_sub z
    intro i
    have hi : z i ∈ Icc (x₀ i - η) (x₀ i + η) := hz i trivial
    rw [abs_le]
    have hη_le : η ≤ δ / 2 := min_le_left _ _
    exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
  have hQ_bound : ∀ z ∈ Q, ψ x₀ / 2 ≤ ψ z := by
    intro z hz
    apply hψ_ball
    rw [dist_pi_lt_iff (by linarith : 0 < ε)]
    intro i
    have hi : z i ∈ Icc (x₀ i - η) (x₀ i + η) := hz i trivial
    rw [Real.dist_eq, abs_lt]
    have hη_lt : η < ε := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
  have hQ_vol_pos : 0 < (volume Q).toReal := by
    have hvol : volume Q = (ENNReal.ofReal (2 * η)) ^ n := by
      rw [volume_pi, Measure.pi_pi]
      simp only [Real.volume_Icc]
      have hsub_eta : ∀ i : Fin n, x₀ i + η - (x₀ i - η) = 2 * η := fun _ => by ring
      simp_rw [hsub_eta]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hvol]
    exact ENNReal.toReal_pos
      (ne_of_gt (ENNReal.pow_pos (ENNReal.ofReal_pos.mpr (by linarith)) n))
      (ne_of_lt (ENNReal.pow_lt_top ENNReal.ofReal_lt_top))
  have hQ_meas : MeasurableSet Q :=
    MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hint_K : IntegrableOn ψ K volume :=
    integrableOn_continuous_of_isCompact hK_comp hψ_cont
  have hint_Q : IntegrableOn ψ Q volume := hint_K.mono_set hQ_sub_K
  have hQ_fin : volume Q < ⊤ := lt_of_le_of_lt (measure_mono hQ_sub_K) hK_comp.measure_lt_top
  have hint_c : IntegrableOn (fun _ : Fin n → ℝ => ψ x₀ / 2) Q volume := by
    have : IsFiniteMeasure (volume.restrict Q) := ⟨by rwa [Measure.restrict_apply_univ]⟩
    exact integrable_const _
  calc
    0 < (ψ x₀ / 2) * (volume Q).toReal := mul_pos (by linarith) hQ_vol_pos
    _ = ∫ _z in Q, (ψ x₀ / 2) := by simp [Measure.real, mul_comm]
    _ ≤ ∫ z in Q, ψ z := setIntegral_mono_on hint_c hint_Q hQ_meas hQ_bound
    _ ≤ ∫ x in K, ψ x :=
          setIntegral_mono_set hint_K (ae_of_all _ hψ_nonneg) hQ_sub_K.eventuallyLE

/-- Global injectivity of `tiltMean K` via strict monotonicity along segments. -/
theorem tiltMean_injective
    {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK_comp : IsCompact K) (hK_symm : ∀ x ∈ K, -x ∈ K)
    (hK_int : (0 : Fin n → ℝ) ∈ interior K) :
    Function.Injective (tiltMean K) := by
  intro y₁ y₂ hmean_eq
  by_contra hne
  let v : Fin n → ℝ := y₂ - y₁
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  let γ : ℝ → (Fin n → ℝ) := fun t => y₁ + t • v
  let g : ℝ → ℝ := fun t => dotCLM v (tiltMean K (γ t))
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (v ⬝ᵥ (tiltCov K (γ t) *ᵥ v)) t := by
    intro t
    have hγ : HasDerivAt γ v t := by
      have h1 : HasDerivAt (fun s : ℝ => s • v) ((1 : ℝ) • v) t :=
        (hasDerivAt_id t).smul_const v
      simpa [γ, one_smul] using h1.const_add y₁
    have hZ : tiltZ K (γ t) ≠ 0 :=
      ne_of_gt (tiltZ_pos_of_isCompact_zero_mem_interior hK_comp hK_symm hK_int (γ t))
    have hm : HasDerivAt (fun s => tiltMean K (γ s))
        ((Matrix.toLin' (tiltCov K (γ t))).toContinuousLinearMap v) t :=
      (hasFDerivAt_tiltMean hK_comp (γ t) hZ).comp_hasDerivAt t hγ
    have hg1 : HasDerivAt g
        (dotCLM v ((Matrix.toLin' (tiltCov K (γ t))).toContinuousLinearMap v)) t :=
      (dotCLM v).hasFDerivAt.comp_hasDerivAt t hm
    convert hg1 using 1
    simp [dotCLM_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  have hg_pos : ∀ t : ℝ, 0 < v ⬝ᵥ (tiltCov K (γ t) *ᵥ v) := by
    intro t
    have hZ_pos := tiltZ_pos_of_isCompact_zero_mem_interior hK_comp hK_symm hK_int (γ t)
    have hpd := tiltCov_posDef hK_comp hK_int (γ t) hZ_pos
    simpa using hpd.re_dotProduct_pos hv_ne
  -- However `g 0 = g 1` since `tiltMean K y₁ = tiltMean K y₂`, contradicting `g' t > 0` on `[0, 1]`.
  have hg_eq : g 0 = g 1 := by
    dsimp [g, γ]
    have hy2 : y₁ + (1 : ℝ) • v = y₂ := by
      dsimp [v]; simp
    rw [zero_smul, add_zero, hy2, hmean_eq]
  -- Continuous positive function `t ↦ v ⬝ᵥ (tiltCov K (γ t) *ᵥ v)` attains a positive minimum on `[0, 1]`,
  -- or simpler: `image_le_of_deriv_right_lt_deriv_boundary` with `f := fun _ => g 0` (`f' = 0 < g' t`)!
  have hg_cont : Continuous g :=
    continuous_iff_continuousAt.mpr fun t => (hg_deriv t).continuousAt
  have hlt : g 0 < g 1 := by
    by_contra! hge
    -- On `[0, 1]`, if `g 1 ≤ g 0`, let `f t := -g t` (continuous, right deriv `-g' t < 0` on `[0, 1)`).
    -- By `image_le_of_deriv_right_lt_deriv_boundary` with `B t := -g 0`: only gives `f 1 ≤ -g 0` (`g 0 ≤ g 1`)!
    -- Combining `g 0 ≤ g 1` and `g 1 ≤ g 0` gives `g 1 = g 0`, and at `t = 0`, `g' 0 > 0` forces `∃ z ∈ (0, 1), g 0 < g z`,
    -- and then on `[z, 1]`, `-g 1 ≤ -g z`, i.e., `g z ≤ g 1 = g 0 < g z`, contradiction!
    have hmono : ∀ a b : ℝ, a ≤ b → g a ≤ g b := by
      intro a b hab
      let F : ℝ → ℝ := fun t => -g t
      have hF_cont : Continuous F := hg_cont.neg
      have hle : F b ≤ F a :=
        image_le_of_deriv_right_le_deriv_boundary
          (f := F) (f' := fun t => -(v ⬝ᵥ (tiltCov K (γ t) *ᵥ v)))
          (B := fun _ => F a) (B' := fun _ => 0)
          hF_cont.continuousOn
          (fun x _ => ((hg_deriv x).neg).hasDerivWithinAt)
          le_rfl
          continuousOn_const
          (fun x _ => hasDerivWithinAt_const x (Ici x) (F a))
          (fun x _ => neg_nonpos.mpr (le_of_lt (hg_pos x)))
          ⟨hab, le_rfl⟩
      dsimp [F] at hle
      linarith
    -- Since `(hg_deriv 0)` has `g' 0 > 0`, `slope g 0 z → g' 0 > 0` as `z → 0+`, so `∃ z ∈ Ioo 0 1, g 0 < g z`.
    have hslope_lim := (hasDerivAt_iff_tendsto_slope.mp (hg_deriv 0)).mono_left
      (nhdsWithin_mono 0 (by intro z hz; exact ne_of_gt hz : Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ))
    have hev_pos : ∀ᶠ z in 𝓝[>] (0 : ℝ), 0 < slope g 0 z :=
      hslope_lim.eventually (lt_mem_nhds (hg_pos 0))
    have hev_lt1 : ∀ᶠ z in 𝓝[>] (0 : ℝ), z ∈ Ioo (0 : ℝ) 1 :=
      Ioo_mem_nhdsGT zero_lt_one
    obtain ⟨z, hz_slope, hz_mem⟩ := (hev_pos.and hev_lt1).exists
    rw [slope_def_field, div_pos_iff_of_pos_right (sub_pos.mpr hz_mem.1)] at hz_slope
    have hgz_gt : g 0 < g z := by linarith
    have hgz_le : g z ≤ g 1 := hmono z 1 (le_of_lt hz_mem.2)
    linarith
  linarith

end ExponentialTiltCalculus

section KlartagMEllipsoid

/-- Continuity of `y ↦ (tiltCov K y).det` on `{y | tiltZ K y ≠ 0}` (and globally when `K` is
compact, symmetric, with `0 ∈ interior K`). -/
lemma continuous_det_tiltCov
    {n : ℕ} {K : Set (Fin n → ℝ)}
    (hK_comp : IsCompact K) (hK_symm : ∀ x ∈ K, -x ∈ K)
    (hK_int : (0 : Fin n → ℝ) ∈ interior K) :
    Continuous (fun y : Fin n → ℝ => (tiltCov K y).det) := by
  have hZ_cont : Continuous (tiltZ K) :=
    continuous_iff_continuousAt.mpr fun y =>
      (hasFDerivAt_weighted_tilt_integral hK_comp (g := fun _ => (1 : ℝ)) continuous_const y |>.congr_of_eventuallyEq
        (Eventually.of_forall fun z => by simp [tiltZ])).continuousAt
  have hZ_ne : ∀ y, tiltZ K y ≠ 0 :=
    fun y => ne_of_gt (tiltZ_pos_of_isCompact_zero_mem_interior hK_comp hK_symm hK_int y)
  have hMean_cont : Continuous (tiltMean K) :=
    continuous_iff_continuousAt.mpr fun y =>
      (hasFDerivAt_tiltMean hK_comp y (hZ_ne y)).continuousAt
  have hentry_cont : ∀ j k : Fin n, Continuous (fun y : Fin n → ℝ => tiltCov K y j k) := by
    intro j k
    have hjk_int_cont : Continuous (fun y : Fin n → ℝ =>
        ∫ x in K, (x j * x k) * Real.exp (∑ i : Fin n, x i * y i)) :=
      continuous_iff_continuousAt.mpr fun y =>
        (hasFDerivAt_weighted_tilt_integral hK_comp (g := fun x => x j * x k) (by fun_prop) y).continuousAt
    have hj_int_cont : Continuous (tiltMom K j) :=
      continuous_iff_continuousAt.mpr fun y =>
        (hasFDerivAt_weighted_tilt_integral hK_comp (g := fun x => x j) (continuous_apply j) y).continuousAt
    have hk_int_cont : Continuous (tiltMom K k) :=
      continuous_iff_continuousAt.mpr fun y =>
        (hasFDerivAt_weighted_tilt_integral hK_comp (g := fun x => x k) (continuous_apply k) y).continuousAt
    have hexpand : (fun y : Fin n → ℝ => tiltCov K y j k) =
        fun y =>
          (tiltZ K y)⁻¹ *
            ((∫ x in K, (x j * x k) * Real.exp (∑ i : Fin n, x i * y i)) -
             tiltMean K y k * tiltMom K j y -
             tiltMean K y j * tiltMom K k y +
             (tiltMean K y j * tiltMean K y k) * tiltZ K y) := by
      ext y
      dsimp [tiltCov, tiltMom, tiltZ]
      congr 1
      have h1 : IntegrableOn
          (fun x : Fin n → ℝ => (x j * x k) * Real.exp (∑ i : Fin n, x i * y i)) K volume :=
        integrableOn_continuous_of_isCompact hK_comp (by fun_prop)
      have h2 : IntegrableOn
          (fun x : Fin n → ℝ => tiltMean K y k * (x j * Real.exp (∑ i : Fin n, x i * y i))) K volume :=
        integrableOn_continuous_of_isCompact hK_comp (by fun_prop)
      have h3 : IntegrableOn
          (fun x : Fin n → ℝ => tiltMean K y j * (x k * Real.exp (∑ i : Fin n, x i * y i))) K volume :=
        integrableOn_continuous_of_isCompact hK_comp (by fun_prop)
      have h4 : IntegrableOn
          (fun x : Fin n → ℝ => (tiltMean K y j * tiltMean K y k) *
            Real.exp (∑ i : Fin n, x i * y i)) K volume :=
        integrableOn_continuous_of_isCompact hK_comp (by fun_prop)
      have hpt : (fun x : Fin n → ℝ =>
          (x j - tiltMean K y j) * (x k - tiltMean K y k) * Real.exp (∑ i : Fin n, x i * y i)) =
          fun x =>
            (((x j * x k) * Real.exp (∑ i : Fin n, x i * y i) -
              tiltMean K y k * (x j * Real.exp (∑ i : Fin n, x i * y i))) -
             tiltMean K y j * (x k * Real.exp (∑ i : Fin n, x i * y i))) +
            (tiltMean K y j * tiltMean K y k) * Real.exp (∑ i : Fin n, x i * y i) := by
        ext x; ring
      have ha := integral_add ((h1.sub h2).sub h3) h4
      have hb := integral_sub (h1.sub h2) h3
      have hc := integral_sub h1 h2
      dsimp only [Pi.add_apply, Pi.sub_apply] at ha hb hc
      rw [hpt, ha, hb, hc, integral_const_mul, integral_const_mul, integral_const_mul]
    rw [hexpand]
    have hm_j : Continuous (fun y => tiltMean K y j) := (continuous_apply j).comp hMean_cont
    have hm_k : Continuous (fun y => tiltMean K y k) := (continuous_apply k).comp hMean_cont
    exact (hZ_cont.inv₀ hZ_ne).mul
      (((hjk_int_cont.sub (hm_k.mul hj_int_cont)).sub (hm_j.mul hk_int_cont)).add
        ((hm_j.mul hm_k).mul hZ_cont))
  have hmat_cont : Continuous (tiltCov K) :=
    continuous_pi fun j => continuous_pi fun k => hentry_cont j k
  exact hmat_cont.matrix_det

/-- Trace identity for the standardized tilted quadratic form:
`∫ x in K, (∑ i, ((posDefInvSqrtMat hpd *ᵥ (x - m)) i)^2) * exp(⟨x, y⟩) = n * tiltZ K y`. -/
lemma integral_invSqrt_norm_sq_eq_dim_mul_tiltZ
    {n : ℕ} {K : Set (Fin n → ℝ)} (hK_comp : IsCompact K)
    (y : Fin n → ℝ) (hZ : tiltZ K y ≠ 0) (hpd : (tiltCov K y).PosDef) :
    (∫ x in K, (∑ i : Fin n, ((posDefInvSqrtMat hpd *ᵥ (x - tiltMean K y)) i) ^ 2) *
        Real.exp (∑ l : Fin n, x l * y l)) =
      (n : ℝ) * tiltZ K y := by
  let B : Matrix (Fin n) (Fin n) ℝ := posDefInvSqrtMat hpd
  let S : Matrix (Fin n) (Fin n) ℝ := posDefSqrtMat hpd
  let m : Fin n → ℝ := tiltMean K y
  have hrow : ∀ x : Fin n → ℝ, ∀ i : Fin n,
      (B *ᵥ (x - m)) i = ∑ j : Fin n, (B i) j * (x j - m j) := by
    intro x i
    simp [mulVec, dotProduct, Pi.sub_apply]
  change (∫ x in K, (∑ i : Fin n, ((B *ᵥ (x - m)) i) ^ 2) *
      Real.exp (∑ l : Fin n, x l * y l)) = (n : ℝ) * tiltZ K y
  simp_rw [hrow, Finset.sum_mul]
  rw [integral_finsetSum _ fun i _ => integrableOn_continuous_of_isCompact hK_comp (by fun_prop)]
  have hterm : ∀ i : Fin n,
      (∫ x in K, (∑ j : Fin n, (B i) j * (x j - m j)) ^ 2 * Real.exp (∑ l : Fin n, x l * y l)) =
        tiltZ K y * ((B * tiltCov K y * B) i i) := by
    intro i
    have hq := dotProduct_tiltCov_mulVec hK_comp y (B i)
    have hmul : tiltZ K y * ((B i) ⬝ᵥ (tiltCov K y *ᵥ (B i))) =
        ∫ x in K, (∑ j : Fin n, (B i) j * (x j - m j)) ^ 2 * Real.exp (∑ l : Fin n, x l * y l) := by
      rw [hq, mul_inv_cancel_left₀ hZ]
    rw [← hmul]
    congr 1
    have hB_symm : Bᵀ = B := posDefInvSqrtMat_isSymm hpd
    calc
      (B i) ⬝ᵥ (tiltCov K y *ᵥ (B i))
          = ∑ j : Fin n, B i j * ∑ k : Fin n, tiltCov K y j k * B i k := by
              simp [dotProduct, mulVec]
      _ = ∑ j : Fin n, ∑ k : Fin n, B i j * tiltCov K y j k * B k i := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            have hki : B i k = B k i := by
              have := congr_fun (congr_fun hB_symm i) k
              simpa [transpose_apply] using this.symm
            rw [hki, mul_assoc]
      _ = (B * tiltCov K y * B) i i := by
            simp only [Matrix.mul_apply, Finset.sum_mul]
            rw [Finset.sum_comm]
  simp_rw [hterm]
  have hBCB : B * tiltCov K y * B = 1 := by
    have hcov : tiltCov K y = S * S := (posDefSqrtMat_mul_self hpd).symm
    have hBS : B * S = 1 := posDefInvSqrtMat_mul_sqrtMat hpd
    have hSB : S * B = 1 := posDefSqrtMat_mul_invSqrtMat hpd
    calc
      B * tiltCov K y * B = (B * S) * (S * B) := by rw [hcov]; noncomm_ring
      _ = 1 := by rw [hBS, hSB, Matrix.mul_one]
  have hgoal : (∑ i : Fin n, tiltZ K y * ((B * tiltCov K y * B) i i)) = (n : ℝ) * tiltZ K y := by
    rw [hBCB]
    simp [Matrix.one_apply_eq]
  exact hgoal

/-- Klartag's Log-Laplace Jacobian Selection: there exists `y_* ∈ (β * n) • polarBody K` with
`(tiltCov K y_*).det ≤ (volume K).toReal / ((β * n)^n * (volume (polarBody K)).toReal)`. -/
theorem exists_tilt_cov_det_le
    {n : ℕ} (hn : 1 ≤ n)
    {K : Set (Fin n → ℝ)}
    (hK_conv : Convex ℝ K) (hK_comp : IsCompact K)
    (hK_symm : ∀ x ∈ K, -x ∈ K) (hK_int : (0 : Fin n → ℝ) ∈ interior K)
    {β : ℝ} (hβ : 0 < β) :
    ∃ y ∈ (β * (n : ℝ)) • polarBody K,
      (tiltCov K y).det ≤
        (volume K).toReal /
          (((β * (n : ℝ)) ^ n) * (volume (polarBody K)).toReal) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  let s : ℝ := β * (n : ℝ)
  have hs_pos : 0 < s := mul_pos hβ hn_pos
  let D : Set (Fin n → ℝ) := s • polarBody K
  have hPol_comp : IsCompact (polarBody K) := isCompact_polarBody_of_zero_mem_interior hK_int
  have hPol_int : (0 : Fin n → ℝ) ∈ interior (polarBody K) :=
    zero_mem_interior_polarBody_of_isCompact hK_comp
  have ⟨hPol_pos, hPol_fin⟩ :=
    volume_pos_and_lt_top_of_isCompact_zero_mem_interior hPol_comp hPol_int
  have ⟨hK_pos, hK_fin⟩ :=
    volume_pos_and_lt_top_of_isCompact_zero_mem_interior hK_comp hK_int
  have hD_comp : IsCompact D := hPol_comp.image (continuous_const_smul s)
  have hD_meas : MeasurableSet D := hD_comp.isClosed.measurableSet
  have hD_nonempty : D.Nonempty := ⟨0, ⟨0, zero_mem_polarBody K, smul_zero s⟩⟩
  have hD_vol : volume D = ENNReal.ofReal (s ^ n) * volume (polarBody K) := by
    rw [Measure.addHaar_smul_of_nonneg volume (le_of_lt hs_pos), Module.finrank_pi, Fintype.card_fin]
  have hD_vol_pos : 0 < (volume D).toReal := by
    rw [hD_vol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    exact mul_pos (pow_pos hs_pos n) (ENNReal.toReal_pos (ne_of_gt hPol_pos) (ne_of_lt hPol_fin))
  -- Minimize the continuous function `y ↦ (tiltCov K y).det` over the nonempty compact set `D`.
  have hdet_cont : ContinuousOn (fun y => (tiltCov K y).det) D :=
    (continuous_det_tiltCov hK_comp hK_symm hK_int).continuousOn
  obtain ⟨y_min, hy_min_D, hy_min_le⟩ := hD_comp.exists_isMinOn hD_nonempty hdet_cont
  refine ⟨y_min, hy_min_D, ?_⟩
  -- Apply `lintegral_abs_det_fderiv_le_addHaar_image` to `tiltMean K` on `D`.
  let f' : (Fin n → ℝ) → ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :=
    fun y => (Matrix.toLin' (tiltCov K y)).toContinuousLinearMap
  have hf'_within : ∀ y ∈ D, HasFDerivWithinAt (tiltMean K) (f' y) D y := by
    intro y _
    have hZ := ne_of_gt (tiltZ_pos_of_isCompact_zero_mem_interior hK_comp hK_symm hK_int y)
    exact (hasFDerivAt_tiltMean hK_comp y hZ).hasFDerivWithinAt
  have hinj : InjOn (tiltMean K) D :=
    (tiltMean_injective hK_comp hK_symm hK_int).injOn
  have hjac := MeasureTheory.lintegral_abs_det_fderiv_le_addHaar_image volume hD_meas hf'_within hinj
  have himg_sub : tiltMean K '' D ⊆ K := by
    rintro _ ⟨y, _, rfl⟩
    exact tiltMean_mem_of_convex_isCompact hK_conv hK_comp
      (tiltZ_pos_of_isCompact_zero_mem_interior hK_comp hK_symm hK_int y)
  have hdet_pos_min : 0 < (tiltCov K y_min).det :=
    (tiltCov_posDef hK_comp hK_int y_min
      (tiltZ_pos_of_isCompact_zero_mem_interior hK_comp hK_symm hK_int y_min)).det_pos
  have hconst_le : ENNReal.ofReal ((tiltCov K y_min).det) * volume D ≤ volume K := by
    calc
      ENNReal.ofReal ((tiltCov K y_min).det) * volume D
          = ∫⁻ _y in D, ENNReal.ofReal ((tiltCov K y_min).det) := by
              rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ∫⁻ y in D, ENNReal.ofReal |(f' y).det| := by
            refine setLIntegral_mono' hD_meas fun y hy => ?_
            have hdet_eq : (f' y).det = (tiltCov K y).det := by
              change LinearMap.det (Matrix.toLin' (tiltCov K y)) = (tiltCov K y).det
              exact LinearMap.det_toLin' (tiltCov K y)
            rw [hdet_eq]
            have hpos_y : 0 < (tiltCov K y).det :=
              (tiltCov_posDef hK_comp hK_int y
                (tiltZ_pos_of_isCompact_zero_mem_interior hK_comp hK_symm hK_int y)).det_pos
            rw [abs_of_pos hpos_y]
            exact ENNReal.ofReal_le_ofReal (hy_min_le hy)
      _ ≤ volume (tiltMean K '' D) := hjac
      _ ≤ volume K := measure_mono himg_sub
  have htr := ENNReal.toReal_mono (ne_of_lt hK_fin) hconst_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_of_lt hdet_pos_min)] at htr
  have hvolD_tr : (volume D).toReal = (s ^ n) * (volume (polarBody K)).toReal := by
    rw [hD_vol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  rw [← hvolD_tr]
  exact (le_div_iff₀ hD_vol_pos).mpr htr

/-- Symmetric difference centering: if `K` and `E` are centrally symmetric convex measurable sets
and `0 < volume (K ∩ ({m} + E))`, then
`ENNReal.ofReal ((1 / 2 : ℝ) ^ n) * volume (K ∩ ({m} + E)) ≤ volume (K ∩ E)`. -/
lemma volume_inter_ge_half_pow_of_translate
    {n : ℕ} {K E : Set (Fin n → ℝ)}
    (hK_conv : Convex ℝ K) (hK_symm : ∀ x ∈ K, -x ∈ K)
    (hE_conv : Convex ℝ E) (hE_symm : ∀ z ∈ E, -z ∈ E)
    (m : Fin n → ℝ)
    (hpos : 0 < volume (K ∩ (({m} : Set (Fin n → ℝ)) + E))) :
    ENNReal.ofReal ((1 / 2 : ℝ) ^ n) * volume (K ∩ (({m} : Set (Fin n → ℝ)) + E)) ≤
      volume (K ∩ E) := by
  let S : Set (Fin n → ℝ) := K ∩ (({m} : Set (Fin n → ℝ)) + E)
  obtain ⟨x₀, hx₀⟩ := nonempty_of_measure_ne_zero (ne_of_gt hpos)
  have hsub : (1 / 2 : ℝ) • (({-x₀} : Set (Fin n → ℝ)) + S) ⊆ K ∩ E := by
    rintro _ ⟨_, ⟨nx, hnx, x, hx, rfl⟩, rfl⟩
    rw [mem_singleton_iff] at hnx
    rw [hnx]
    rcases hx with ⟨hxK, _, hm1, z, hzE, rfl⟩
    rcases hx₀ with ⟨hx₀K, _, hm0, z₀, hz₀E, rfl⟩
    rw [mem_singleton_iff] at hm1 hm0
    dsimp only at *
    rw [hm1, hm0] at *
    refine ⟨?_, ?_⟩
    · have hcomb := hK_conv (hK_symm _ hx₀K) hxK (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      convert hcomb using 1
      rw [smul_add]
    · have hcomb := hE_conv (hE_symm _ hz₀E) hzE (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      convert hcomb using 1
      ext i
      simp [Pi.add_apply, Pi.smul_apply]
      ring
  have hpre : ({-x₀} : Set (Fin n → ℝ)) + S = (fun z => x₀ + z) ⁻¹' S := by
    ext z
    constructor
    · rintro ⟨nx, hnx, x, hx, rfl⟩
      rw [mem_singleton_iff] at hnx; rw [hnx]; simpa using hx
    · intro hz
      exact ⟨-x₀, mem_singleton _, x₀ + z, hz, by abel_nf⟩
  calc
    ENNReal.ofReal ((1 / 2 : ℝ) ^ n) * volume S
        = ENNReal.ofReal ((1 / 2 : ℝ) ^ n) * volume (({-x₀} : Set (Fin n → ℝ)) + S) := by
            rw [hpre, measure_preimage_add]
    _ = volume ((1 / 2 : ℝ) • (({-x₀} : Set (Fin n → ℝ)) + S)) := by
          rw [Measure.addHaar_smul_of_nonneg volume (by norm_num), Module.finrank_pi, Fintype.card_fin]
    _ ≤ volume (K ∩ E) := measure_mono hsub

/--
**Klartag's Quantitative Log-Laplace M-Ellipsoid Theorem**:
Suppose `K ⊆ (Fin n → ℝ)` (`1 ≤ n`) is compact, convex, centrally symmetric, with `0 ∈ interior K`,
and satisfies a Mahler volume lower bound
`c_BM ^ n * ((volume (euclideanUnitBall n)).toReal) ^ 2 ≤
  (volume K).toReal * (volume (polarBody K)).toReal`
for some `0 < c_BM`. Then for every `0 < β` and `1 < r`, there exists an invertible linear map
`A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)` (`LinearMap.det A ≠ 0`) whose ellipsoid
`E = A '' euclideanUnitBall n` satisfies:
1. `volume E ≤ ENNReal.ofReal ((r / Real.sqrt (β * c_BM)) ^ n) * volume K`,
2. `0 < volume (K ∩ E)`, and
3. `volume K ≤ ENNReal.ofReal ((2 * Real.exp β / ((1 - 1 / r ^ 2) ^ (1 / (n : ℝ)))) ^ n) * volume (K ∩ E)`.
-/
theorem exists_klartag_m_ellipsoid
    {n : ℕ} (hn : 1 ≤ n)
    {K : Set (Fin n → ℝ)}
    (hK_conv : Convex ℝ K) (hK_comp : IsCompact K)
    (hK_symm : ∀ x ∈ K, -x ∈ K) (hK_int : (0 : Fin n → ℝ) ∈ interior K)
    {c_BM : ℝ} (hc_BM : 0 < c_BM)
    (hmahler : c_BM ^ n * ((volume (euclideanUnitBall n)).toReal) ^ 2 ≤
      (volume K).toReal * (volume (polarBody K)).toReal)
    {β r : ℝ} (hβ : 0 < β) (hr : 1 < r) :
    ∃ A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ),
      LinearMap.det A ≠ 0 ∧
      volume (A '' euclideanUnitBall n) ≤
        ENNReal.ofReal ((r / Real.sqrt (β * c_BM)) ^ n) * volume K ∧
      0 < volume (K ∩ (A '' euclideanUnitBall n)) ∧
      volume K ≤
        ENNReal.ofReal (((2 * Real.exp β) ^ n) / (1 - 1 / r ^ 2)) *
          volume (K ∩ (A '' euclideanUnitBall n)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have ⟨hK_pos, hK_fin⟩ := volume_pos_and_lt_top_of_isCompact_zero_mem_interior hK_comp hK_int
  have hPol_comp := isCompact_polarBody_of_zero_mem_interior hK_int
  have hPol_int := zero_mem_interior_polarBody_of_isCompact hK_comp
  have ⟨hPol_pos, hPol_fin⟩ := volume_pos_and_lt_top_of_isCompact_zero_mem_interior hPol_comp hPol_int
  have ⟨hBall_pos, hBall_fin⟩ := volume_euclideanUnitBall_pos_and_lt_top n
  have hK_tr_pos : 0 < (volume K).toReal := ENNReal.toReal_pos (ne_of_gt hK_pos) (ne_of_lt hK_fin)
  have hPol_tr_pos : 0 < (volume (polarBody K)).toReal :=
    ENNReal.toReal_pos (ne_of_gt hPol_pos) (ne_of_lt hPol_fin)
  have hBall_tr_pos : 0 < (volume (euclideanUnitBall n)).toReal :=
    ENNReal.toReal_pos (ne_of_gt hBall_pos) (ne_of_lt hBall_fin)
  -- Select the tilt parameter `y_* ∈ (β * n) • polarBody K`.
  obtain ⟨y, hy_mem, hy_det_le⟩ := exists_tilt_cov_det_le hn hK_conv hK_comp hK_symm hK_int hβ
  have hZ_pos : 0 < tiltZ K y := tiltZ_pos_of_isCompact_zero_mem_interior hK_comp hK_symm hK_int y
  have hpd : (tiltCov K y).PosDef := tiltCov_posDef hK_comp hK_int y hZ_pos
  let S : Matrix (Fin n) (Fin n) ℝ := posDefSqrtMat hpd
  let B : Matrix (Fin n) (Fin n) ℝ := posDefInvSqrtMat hpd
  let R : ℝ := r * Real.sqrt (n : ℝ)
  have hR_pos : 0 < R := mul_pos (by linarith) (Real.sqrt_pos.mpr hn_pos)
  let A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := Matrix.toLin' (R • S)
  let Ball : Set (Fin n → ℝ) := euclideanUnitBall n
  let E : Set (Fin n → ℝ) := A '' Ball
  have hA_det_abs : |LinearMap.det A| = R ^ n * Real.sqrt (tiltCov K y).det := by
    dsimp [A]
    rw [LinearMap.det_toLin', Matrix.det_smul, Fintype.card_fin, abs_mul,
      abs_pow, abs_of_pos hR_pos, abs_det_posDefSqrtMat]
  have hA_det_ne : LinearMap.det A ≠ 0 := by
    intro h0
    have : (0 : ℝ) < R ^ n * Real.sqrt (tiltCov K y).det :=
      mul_pos (pow_pos hR_pos n) (Real.sqrt_pos.mpr hpd.det_pos)
    rw [← hA_det_abs, h0, abs_zero] at this
    exact lt_irrefl 0 this
  refine ⟨A, hA_det_ne, ?_, ?_⟩
  · -- Part 1: Ellipsoid volume bound `volume E ≤ ((r / √(β * c_BM)) ^ n) * volume K`.
    rw [Measure.addHaar_image_linearMap, hA_det_abs]
    -- Show `R ^ n * √(det Cov) * vol(Ball) ≤ (r / √(β * c_BM)) ^ n * vol(K)` in `ℝ`.
    have hdet_sqrt_le :
        Real.sqrt (tiltCov K y).det ≤
          (volume K).toReal /
            ((Real.sqrt β * Real.sqrt (n : ℝ) * Real.sqrt c_BM) ^ n *
              (volume Ball).toReal) := by
      have hprod_le : (tiltCov K y).det * (((β * (n : ℝ)) ^ n) * (volume (polarBody K)).toReal) ≤
          (volume K).toReal :=
        (le_div_iff₀ (by positivity)).mp hy_det_le
      -- Multiply by `(volume K).toReal` and use `hmahler`.
      have hsq_ineq :
          (tiltCov K y).det *
            ((Real.sqrt β * Real.sqrt (n : ℝ) * Real.sqrt c_BM) ^ n * (volume Ball).toReal) ^ 2 ≤
          ((volume K).toReal) ^ 2 := by
        have hpow_sq :
            ((Real.sqrt β * Real.sqrt (n : ℝ) * Real.sqrt c_BM) ^ n * (volume Ball).toReal) ^ 2 =
              ((β * (n : ℝ)) ^ n) * (c_BM ^ n * ((volume Ball).toReal) ^ 2) := by
          rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul, mul_pow,
            mul_pow (Real.sqrt β) (Real.sqrt (n : ℝ)) 2,
            Real.sq_sqrt (le_of_lt hβ), Real.sq_sqrt (le_of_lt hn_pos),
            Real.sq_sqrt (le_of_lt hc_BM), mul_pow]
          ring
        rw [hpow_sq]
        calc
          (tiltCov K y).det * (((β * (n : ℝ)) ^ n) * (c_BM ^ n * ((volume Ball).toReal) ^ 2))
              ≤ (tiltCov K y).det *
                  (((β * (n : ℝ)) ^ n) * ((volume K).toReal * (volume (polarBody K)).toReal)) := by
                refine mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hmahler (by positivity)) (le_of_lt hpd.det_pos)
          _ = ((tiltCov K y).det * (((β * (n : ℝ)) ^ n) * (volume (polarBody K)).toReal)) *
                (volume K).toReal := by ring
          _ ≤ (volume K).toReal * (volume K).toReal :=
                mul_le_mul_of_nonneg_right hprod_le (le_of_lt hK_tr_pos)
          _ = ((volume K).toReal) ^ 2 := (sq _).symm
      have hden_pos : 0 < (Real.sqrt β * Real.sqrt (n : ℝ) * Real.sqrt c_BM) ^ n * (volume Ball).toReal := by
        positivity
      have hdiv_sq : (tiltCov K y).det ≤
          ((volume K).toReal /
            ((Real.sqrt β * Real.sqrt (n : ℝ) * Real.sqrt c_BM) ^ n * (volume Ball).toReal)) ^ 2 := by
        rw [div_pow]
        exact (le_div_iff₀ (sq_pos_of_pos hden_pos)).mpr hsq_ineq
      have hsqrt := Real.sqrt_le_sqrt hdiv_sq
      rwa [Real.sqrt_sq (by positivity)] at hsqrt
    have hreal_vol :
        (R ^ n * Real.sqrt (tiltCov K y).det) * (volume Ball).toReal ≤
          ((r / Real.sqrt (β * c_BM)) ^ n) * (volume K).toReal := by
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdet_sqrt_le (by positivity : 0 ≤ R ^ n))
        (le_of_lt hBall_tr_pos)
      refine le_trans h1 ?_
      have hRn : R ^ n = r ^ n * (Real.sqrt (n : ℝ)) ^ n := by dsimp [R]; rw [mul_pow]
      have hden_eq : (Real.sqrt β * Real.sqrt (n : ℝ) * Real.sqrt c_BM) ^ n =
          (Real.sqrt (n : ℝ)) ^ n * (Real.sqrt (β * c_BM)) ^ n := by
        rw [Real.sqrt_mul (le_of_lt hβ), mul_pow, mul_pow]
        ring
      have hsn_ne : (Real.sqrt (n : ℝ)) ^ n ≠ 0 := ne_of_gt (pow_pos (Real.sqrt_pos.mpr hn_pos) n)
      have hsbc_ne : (Real.sqrt (β * c_BM)) ^ n ≠ 0 :=
        ne_of_gt (pow_pos (Real.sqrt_pos.mpr (mul_pos hβ hc_BM)) n)
      have hb_ne : (volume Ball).toReal ≠ 0 := ne_of_gt hBall_tr_pos
      rw [hRn, hden_eq, div_pow]
      apply le_of_eq
      dsimp only [Ball] at hb_ne ⊢
      field_simp [hsn_ne, hsbc_ne, hb_ne]
    -- Lift `hreal_vol` back to `ENNReal`.
    have hlhs_eq : ENNReal.ofReal (R ^ n * Real.sqrt (tiltCov K y).det) * volume Ball =
        ENNReal.ofReal ((R ^ n * Real.sqrt (tiltCov K y).det) * (volume Ball).toReal) := by
      symm
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (ne_of_lt hBall_fin)]
    have hrhs_eq : ENNReal.ofReal ((r / Real.sqrt (β * c_BM)) ^ n) * volume K =
        ENNReal.ofReal (((r / Real.sqrt (β * c_BM)) ^ n) * (volume K).toReal) := by
      symm
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (ne_of_lt hK_fin)]
    rw [hlhs_eq, hrhs_eq]
    exact ENNReal.ofReal_le_ofReal hreal_vol
  · -- Part 2 & 3: Chebyshev intersection bound + symmetric difference centering.
    -- First characterize `E = {z | ∑ i, ((B *ᵥ z) i)^2 ≤ R^2}`.
    have hE_char : E = {z : Fin n → ℝ | ∑ i : Fin n, ((B *ᵥ z) i) ^ 2 ≤ R ^ 2} := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        change ∑ i : Fin n, ((B *ᵥ ((R • S) *ᵥ w)) i) ^ 2 ≤ R ^ 2
        have hBSw : B *ᵥ ((R • S) *ᵥ w) = R • w := by
          rw [smul_mulVec, mulVec_smul, mulVec_mulVec, posDefInvSqrtMat_mul_sqrtMat hpd, one_mulVec]
        rw [hBSw]
        simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
        have hw' : ∑ i : Fin n, (w i) ^ 2 ≤ 1 := hw
        nlinarith [sq_nonneg R]
      · intro hz
        refine ⟨R⁻¹ • (B *ᵥ z), ?_, ?_⟩
        · change ∑ i : Fin n, (R⁻¹ * (B *ᵥ z) i) ^ 2 ≤ 1
          simp only [mul_pow, ← Finset.mul_sum]
          have hR2_pos : 0 < R ^ 2 := sq_pos_of_pos hR_pos
          have hz' : ∑ i : Fin n, ((B *ᵥ z) i) ^ 2 ≤ R ^ 2 := hz
          rw [inv_pow, inv_mul_le_iff₀ hR2_pos, mul_one]
          exact hz'
        · change (R • S) *ᵥ (R⁻¹ • (B *ᵥ z)) = z
          rw [smul_mulVec, mulVec_smul, smul_smul, mul_inv_cancel₀ (ne_of_gt hR_pos),
            one_smul, mulVec_mulVec, posDefSqrtMat_mul_invSqrtMat hpd, one_mulVec]
    have hE_conv : Convex ℝ E := (convex_euclideanUnitBall n).linear_image A
    have hE_symm : ∀ z ∈ E, -z ∈ E := by
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨-w, neg_mem_euclideanUnitBall hw, map_neg A w⟩
    let m : Fin n → ℝ := tiltMean K y
    let T_set : Set (Fin n → ℝ) := K ∩ (({m} : Set (Fin n → ℝ)) + E)
    have hT_char : T_set = {x ∈ K | ∑ i : Fin n, ((B *ᵥ (x - m)) i) ^ 2 ≤ R ^ 2} := by
      ext x
      constructor
      · rintro ⟨hxK, _, hm1, z, hzE, rfl⟩
        rw [mem_singleton_iff] at hm1; dsimp only at *; rw [hm1] at *
        refine ⟨hxK, ?_⟩
        have hsub : m + z - m = z := add_sub_cancel_left m z
        rw [hsub]
        rw [hE_char] at hzE
        exact hzE
      · rintro ⟨hxK, hx_norm⟩
        refine ⟨hxK, m, mem_singleton m, x - m, ?_, add_sub_cancel m x⟩
        rw [hE_char]
        exact hx_norm
    have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
    have hT_meas : MeasurableSet T_set := by
      rw [hT_char]
      have hclosed : IsClosed {x : Fin n → ℝ | ∑ i : Fin n, ((B *ᵥ (x - m)) i) ^ 2 ≤ R ^ 2} := by
        have hcont : Continuous (fun x : Fin n → ℝ => ∑ i : Fin n, ((B *ᵥ (x - m)) i) ^ 2) := by
          simp_rw [mulVec, dotProduct, Pi.sub_apply]
          fun_prop
        exact isClosed_le hcont continuous_const
      exact hK_meas.inter hclosed.measurableSet
    -- Markov's inequality on `K \ T_set`: on `K \ T_set`, `R^2 < ∑ i, ((B *ᵥ (x - m)) i)^2`.
    have hmarkov : (1 - 1 / r ^ 2) * tiltZ K y ≤
        ∫ x in T_set, Real.exp (∑ i : Fin n, x i * y i) := by
      have htrace := integral_invSqrt_norm_sq_eq_dim_mul_tiltZ hK_comp y (ne_of_gt hZ_pos) hpd
      have hsplit_Z : tiltZ K y =
          (∫ x in T_set, Real.exp (∑ i : Fin n, x i * y i)) +
          (∫ x in K \ T_set, Real.exp (∑ i : Fin n, x i * y i)) := by
        dsimp [tiltZ]
        have hunion : T_set ∪ (K \ T_set) = K := union_sdiff_cancel inter_subset_left
        conv_lhs => rw [← hunion]
        exact setIntegral_union disjoint_sdiff_self_right (hK_meas.diff hT_meas)
          ((integrableOn_continuous_of_isCompact hK_comp (by fun_prop)).mono_set inter_subset_left)
          ((integrableOn_continuous_of_isCompact hK_comp (by fun_prop)).mono_set sdiff_subset)
      have hcompl_le :
          R ^ 2 * (∫ x in K \ T_set, Real.exp (∑ i : Fin n, x i * y i)) ≤
            (n : ℝ) * tiltZ K y := by
        rw [← integral_const_mul, ← htrace]
        have hint_lhs : IntegrableOn
            (fun x : Fin n → ℝ => R ^ 2 * Real.exp (∑ i : Fin n, x i * y i)) (K \ T_set) volume :=
          (integrableOn_continuous_of_isCompact hK_comp (by fun_prop)).mono_set sdiff_subset
        have hint_rhs_all : IntegrableOn
            (fun x : Fin n → ℝ => (∑ i : Fin n, ((B *ᵥ (x - m)) i) ^ 2) *
              Real.exp (∑ l : Fin n, x l * y l)) K volume := by
          have hc : Continuous (fun x : Fin n → ℝ =>
              (∑ i : Fin n, ((B *ᵥ (x - m)) i) ^ 2) * Real.exp (∑ l : Fin n, x l * y l)) := by
            simp_rw [mulVec, dotProduct, Pi.sub_apply]; fun_prop
          exact integrableOn_continuous_of_isCompact hK_comp hc
        calc
          (∫ x in K \ T_set, R ^ 2 * Real.exp (∑ i : Fin n, x i * y i))
              ≤ ∫ x in K \ T_set, (∑ i : Fin n, ((B *ᵥ (x - m)) i) ^ 2) *
                  Real.exp (∑ l : Fin n, x l * y l) := by
                refine setIntegral_mono_on hint_lhs (hint_rhs_all.mono_set sdiff_subset)
                  (hK_meas.diff hT_meas) fun x hx => ?_
                rcases hx with ⟨hxK, hx_not_T⟩
                rw [hT_char] at hx_not_T
                have hgt : R ^ 2 < ∑ i : Fin n, ((B *ᵥ (x - m)) i) ^ 2 := by
                  by_contra! hle
                  exact hx_not_T ⟨hxK, hle⟩
                exact mul_le_mul_of_nonneg_right (le_of_lt hgt) (le_of_lt (Real.exp_pos _))
          _ ≤ ∫ x in K, (∑ i : Fin n, ((B *ᵥ (x - m)) i) ^ 2) *
                Real.exp (∑ l : Fin n, x l * y l) := by
              refine setIntegral_mono_set hint_rhs_all
                (ae_of_all _ fun x => mul_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)
                  (le_of_lt (Real.exp_pos _)))
                sdiff_subset.eventuallyLE
      have hR2_eq : R ^ 2 = r ^ 2 * (n : ℝ) := by
        dsimp [R]; rw [mul_pow, Real.sq_sqrt (le_of_lt hn_pos)]
      rw [hR2_eq] at hcompl_le
      have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos (by linarith)
      have hcompl_div : (∫ x in K \ T_set, Real.exp (∑ i : Fin n, x i * y i)) ≤
          (1 / r ^ 2) * tiltZ K y := by
        have h1 : r ^ 2 * (∫ x in K \ T_set, Real.exp (∑ i : Fin n, x i * y i)) ≤ tiltZ K y := by
          nlinarith
        rw [one_div_mul_eq_div, le_div_iff₀' hr2_pos]
        exact h1
      linarith
    -- Upper bound `exp (∑ i, x i * y i) ≤ exp (β * n)` for `x ∈ K` since `y ∈ (β * n) • polarBody K`.
    rcases hy_mem with ⟨z_pol, hz_pol, rfl⟩
    have hexp_le_on_T :
        (∫ x in T_set, Real.exp (∑ i : Fin n, x i * ((β * (n : ℝ)) • z_pol) i)) ≤
          Real.exp (β * (n : ℝ)) * (volume T_set).toReal := by
      have hint_exp_T : IntegrableOn
          (fun x : Fin n → ℝ => Real.exp (∑ i : Fin n, x i * ((β * (n : ℝ)) • z_pol) i)) T_set volume :=
        (integrableOn_continuous_of_isCompact hK_comp (by fun_prop)).mono_set inter_subset_left
      have hT_fin : volume T_set < ⊤ := lt_of_le_of_lt (measure_mono inter_subset_left) hK_fin
      have hint_c_T : IntegrableOn (fun _ : Fin n → ℝ => Real.exp (β * (n : ℝ))) T_set volume := by
        have : IsFiniteMeasure (volume.restrict T_set) := ⟨by rwa [Measure.restrict_apply_univ]⟩
        exact integrable_const _
      calc
        (∫ x in T_set, Real.exp (∑ i : Fin n, x i * ((β * (n : ℝ)) • z_pol) i))
            ≤ ∫ _x in T_set, Real.exp (β * (n : ℝ)) := by
              refine setIntegral_mono_on hint_exp_T hint_c_T hT_meas fun x hx => ?_
              apply Real.exp_le_exp.mpr
              have hx_pol := hz_pol x hx.1
              have hlin : (∑ i : Fin n, x i * ((β * (n : ℝ)) • z_pol) i) =
                  (β * (n : ℝ)) * (∑ i : Fin n, x i * z_pol i) := by
                simp only [Pi.smul_apply, smul_eq_mul]
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => by ring
              rw [hlin]
              nlinarith [mul_pos hβ hn_pos]
        _ = Real.exp (β * (n : ℝ)) * (volume T_set).toReal := by
              simp [Measure.real, mul_comm]
    -- Combine `tiltZ_ge_volume_of_symm`, `hmarkov`, and `hexp_le_on_T`.
    have h1mr_pos : 0 < 1 - 1 / r ^ 2 := by
      have hr2 : 1 < r ^ 2 := by nlinarith
      rw [sub_pos, div_lt_one (by positivity)]
      exact hr2
    have hZ_ge_K : (volume K).toReal ≤ tiltZ K ((β * (n : ℝ)) • z_pol) :=
      tiltZ_ge_volume_of_symm hK_comp hK_symm _
    have hT_tr_ge :
        (1 - 1 / r ^ 2) * (volume K).toReal ≤
          Real.exp (β * (n : ℝ)) * (volume T_set).toReal := by
      calc
        (1 - 1 / r ^ 2) * (volume K).toReal
            ≤ (1 - 1 / r ^ 2) * tiltZ K ((β * (n : ℝ)) • z_pol) :=
              mul_le_mul_of_nonneg_left hZ_ge_K (le_of_lt h1mr_pos)
        _ ≤ Real.exp (β * (n : ℝ)) * (volume T_set).toReal :=
              le_trans hmarkov hexp_le_on_T
    have hT_vol_pos : 0 < volume T_set := by
      by_contra h0
      have hzero : volume T_set = 0 := le_antisymm (not_lt.mp h0) zero_le
      rw [hzero, ENNReal.toReal_zero, mul_zero] at hT_tr_ge
      linarith [mul_pos h1mr_pos hK_tr_pos]
    -- Apply symmetric difference centering `volume_inter_ge_half_pow_of_translate`.
    have hcenter := volume_inter_ge_half_pow_of_translate hK_conv hK_symm hE_conv hE_symm m hT_vol_pos
    have hKE_pos : 0 < volume (K ∩ E) := by
      refine lt_of_lt_of_le ?_ hcenter
      exact ENNReal.mul_pos (ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))) (ne_of_gt hT_vol_pos)
    refine ⟨hKE_pos, ?_⟩
    -- Deduce `volume K ≤ ENNReal.ofReal (((2 * exp β) ^ n) / (1 - 1 / r ^ 2)) * volume (K ∩ E)`.
    have hKE_fin : volume (K ∩ E) < ⊤ := lt_of_le_of_lt (measure_mono inter_subset_left) hK_fin
    have hcenter_tr := ENNReal.toReal_mono (ne_of_lt hKE_fin) hcenter
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hcenter_tr
    have hT_le_2n : (volume T_set).toReal ≤ (2 : ℝ) ^ n * (volume (K ∩ E)).toReal := by
      change (1 / 2 : ℝ) ^ n * (volume T_set).toReal ≤ (volume (K ∩ E)).toReal at hcenter_tr
      have hmul := mul_le_mul_of_nonneg_left hcenter_tr (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)
      have h1 : (2 : ℝ) ^ n * ((1 / 2 : ℝ) ^ n * (volume T_set).toReal) = (volume T_set).toReal := by
        rw [← mul_assoc, ← mul_pow]
        norm_num
      linarith
    have hexp_pow : Real.exp (β * (n : ℝ)) = (Real.exp β) ^ n := by
      rw [← Real.exp_nat_mul, mul_comm]
    have hK_le_real :
        (volume K).toReal ≤
          (((2 * Real.exp β) ^ n) / (1 - 1 / r ^ 2)) * (volume (K ∩ E)).toReal := by
      rw [div_mul_eq_mul_div, le_div_iff₀' h1mr_pos]
      calc
        (1 - 1 / r ^ 2) * (volume K).toReal
            ≤ Real.exp (β * (n : ℝ)) * (volume T_set).toReal := hT_tr_ge
        _ ≤ Real.exp (β * (n : ℝ)) * ((2 : ℝ) ^ n * (volume (K ∩ E)).toReal) :=
              mul_le_mul_of_nonneg_left hT_le_2n (le_of_lt (Real.exp_pos _))
        _ = ((2 * Real.exp β) ^ n) * (volume (K ∩ E)).toReal := by
              rw [hexp_pow, mul_pow]
              ring
    have hlhs : volume K = ENNReal.ofReal ((volume K).toReal) :=
      (ENNReal.ofReal_toReal (ne_of_lt hK_fin)).symm
    have hrhs : ENNReal.ofReal (((2 * Real.exp β) ^ n) / (1 - 1 / r ^ 2)) * volume (K ∩ E) =
        ENNReal.ofReal ((((2 * Real.exp β) ^ n) / (1 - 1 / r ^ 2)) * (volume (K ∩ E)).toReal) := by
      symm
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (ne_of_lt hKE_fin)]
    rw [hlhs, hrhs]
    exact ENNReal.ofReal_le_ofReal hK_le_real

end KlartagMEllipsoid

end TruthMines.ReverseBrunnMinkowski
