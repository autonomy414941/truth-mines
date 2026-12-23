import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Real.Pi.Bounds
import TruthMines.InhomogeneousLandauCoulomb.Decay

/-!
# The Landau kernel as a bilinear form

`∬ K(v-w) ∇g(v)·∇g(w) = ∫ g²`, and the inequality `∫ g² ≤ ∫ A[h]∇g·∇g / h` of
Gressman--Krieger--Strain (arXiv:1202.4088, inequality (5)).
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace TruthMines.LandauCoulomb

variable {k : ℝ}

/-! ### Integrability of the double integrals -/

lemma inv_norm_le (hk : 3 < k) (z : V) :
    ‖z‖⁻¹ ≤ 1 + 2 ^ k * (‖z‖⁻¹ * (1 + ‖z‖) ^ (-k)) := by
  have h0 : 0 ≤ 2 ^ k * (‖z‖⁻¹ * (1 + ‖z‖) ^ (-k)) := by positivity
  rcases le_total 1 ‖z‖ with hz | hz
  · have := inv_le_one_of_one_le₀ hz
    linarith
  · have h3 : (2 : ℝ) ^ (-k) ≤ (1 + ‖z‖) ^ (-k) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    have h4 : ‖z‖⁻¹ = 2 ^ k * (‖z‖⁻¹ * 2 ^ (-k)) := by
      rw [Real.rpow_neg (by norm_num)]; field_simp
    have h5 : 2 ^ k * (‖z‖⁻¹ * 2 ^ (-k)) ≤ 2 ^ k * (‖z‖⁻¹ * (1 + ‖z‖) ^ (-k)) := by gcongr
    linarith

/-- The potential of a decaying function converges and is bounded. -/
lemma Dec.potential_bound (hk : 3 < k) {F : V → ℝ} (hF : Dec k F) :
    ∃ M, 0 ≤ M ∧ ∀ v, Integrable (fun w => ‖v - w‖⁻¹ * |F w|) ∧ ∫ w, ‖v - w‖⁻¹ * |F w| ≤ M := by
  obtain ⟨C, hC, hb⟩ := hF.bound
  have i1 := (hF.integrable hk).abs
  have i2 := (integrable_inv_japanese hk).const_mul (C * 2 ^ k)
  refine ⟨(∫ w, |F w|) + ∫ z : V, C * 2 ^ k * (‖z‖⁻¹ * (1 + ‖z‖) ^ (-k)),
    add_nonneg (integral_nonneg fun _ => abs_nonneg _) (integral_nonneg fun _ => by positivity),
    fun v => ?_⟩
  have i3 : Integrable fun w => C * 2 ^ k * (‖v - w‖⁻¹ * (1 + ‖v - w‖) ^ (-k)) :=
    i2.comp_sub_left v
  have hle : ∀ w, ‖v - w‖⁻¹ * |F w|
      ≤ |F w| + C * 2 ^ k * (‖v - w‖⁻¹ * (1 + ‖v - w‖) ^ (-k)) := by
    intro w
    have hC' : |F w| ≤ C := (hb w).trans (mul_le_of_le_one_right hC
      (japanese_le_one (by linarith) w))
    have h0 : 0 ≤ 2 ^ k * (‖v - w‖⁻¹ * (1 + ‖v - w‖) ^ (-k)) := by positivity
    calc _ ≤ (1 + 2 ^ k * (‖v - w‖⁻¹ * (1 + ‖v - w‖) ^ (-k))) * |F w| := by
          gcongr; exact inv_norm_le hk _
      _ = |F w| + 2 ^ k * (‖v - w‖⁻¹ * (1 + ‖v - w‖) ^ (-k)) * |F w| := by ring
      _ ≤ |F w| + 2 ^ k * (‖v - w‖⁻¹ * (1 + ‖v - w‖) ^ (-k)) * C := by gcongr
      _ = _ := by ring
  have hint : Integrable fun w => ‖v - w‖⁻¹ * |F w| := by
    refine (i1.add i3).mono' ((by fun_prop : Measurable fun w : V =>
      ‖v - w‖⁻¹).aestronglyMeasurable.mul hF.cont.abs.aestronglyMeasurable) (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hle w
  refine ⟨hint, ?_⟩
  calc _ ≤ ∫ w, (|F w| + C * 2 ^ k * (‖v - w‖⁻¹ * (1 + ‖v - w‖) ^ (-k))) :=
        integral_mono hint (i1.add i3) hle
    _ = _ := by
        rw [integral_add i1 i3]
        congr 1
        exact integral_sub_left_eq_self
          (fun z : V => C * 2 ^ k * (‖z‖⁻¹ * (1 + ‖z‖) ^ (-k))) volume v

lemma abs_kernel_le' (z : V) (i j : Fin 3) : |kernel z i j| ≤ ‖z‖⁻¹ := by
  refine (abs_kernel_le z i j).trans ?_
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have h4 : (1 : ℝ) ≤ 4 * Real.pi := by linarith [Real.pi_gt_three]
  gcongr
  exact le_mul_of_one_le_left hn.le h4

lemma integrable_kernel_section (hk : 3 < k) {F : V → ℝ} (hF : Dec k F) (v : V) (i j : Fin 3) :
    Integrable fun w => kernel (v - w) i j * F w := by
  obtain ⟨M, _, hM⟩ := hF.potential_bound hk
  refine (hM v).1.mono' (((measurable_kernel i j).comp
    (measurable_const.sub measurable_id)).aestronglyMeasurable.mul hF.cont.aestronglyMeasurable)
    (ae_of_all _ fun w => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (abs_kernel_le' _ i j) (abs_nonneg _)

/-- Integrability on `V × V` of `K(v-w) F(v) H(w)`. -/
lemma integrable_kernel_prod (hk : 3 < k) {F H : V → ℝ} (hF : Dec k F) (hH : Dec k H)
    (i j : Fin 3) :
    Integrable (fun q : V × V => kernel (q.1 - q.2) i j * F q.1 * H q.2)
      ((volume : Measure V).prod volume) := by
  obtain ⟨M, hM0, hM⟩ := hH.potential_bound hk
  have hmeas : Measurable fun q : V × V => kernel (q.1 - q.2) i j * F q.1 * H q.2 :=
    (((measurable_kernel i j).comp (measurable_fst.sub measurable_snd)).mul
      (hF.cont.measurable.comp measurable_fst)).mul (hH.cont.measurable.comp measurable_snd)
  rw [integrable_prod_iff hmeas.aestronglyMeasurable]
  have hsec : ∀ v, Integrable fun w => kernel (v - w) i j * F v * H w := fun v =>
    ((integrable_kernel_section hk hH v i j).const_mul (F v)).congr (ae_of_all _ fun w => by
      ring)
  refine ⟨ae_of_all _ hsec, ((hF.integrable hk).abs.const_mul M).mono'
    (hmeas.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
    (ae_of_all _ fun v => ?_)⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  calc ∫ w, ‖kernel (v - w) i j * F v * H w‖ ≤ ∫ w, |F v| * (‖v - w‖⁻¹ * |H w|) := by
        refine integral_mono (hsec v).norm ((hM v).1.const_mul _) fun w => ?_
        simp only [norm_mul, Real.norm_eq_abs]
        calc |kernel (v - w) i j| * |F v| * |H w| ≤ ‖v - w‖⁻¹ * |F v| * |H w| := by
              gcongr; exact abs_kernel_le' _ i j
          _ = _ := by ring
    _ = |F v| * ∫ w, ‖v - w‖⁻¹ * |H w| := integral_const_mul _ _
    _ ≤ |F v| * M := by gcongr; exact (hM v).2
    _ = _ := mul_comm _ _

lemma kernel_neg (z : V) (i j : Fin 3) : kernel (-z) i j = kernel z i j := by simp [kernel]

lemma kernel_symm (z : V) (i j : Fin 3) : kernel z i j = kernel z j i := by
  simp only [kernel, eq_comm (a := i) (b := j), mul_comm (z i) (z j)]

/-! ### Moving two derivatives onto the kernel -/

lemma integral_kernel_hess_translate (hk : 3 < k) {G : V → ℝ} (hG : Decays k G) (w : V) :
    ∑ i, ∑ j, ∫ v, kernel (v - w) i j * hess G v i j = -G w := by
  have hT := hG.translate (by linarith) w
  have h1 := integral_kernel_hess hk hT
  have hh : ∀ z i j, hess (fun z => G (w + z)) z i j = hess G (w + z) i j := by
    intro z i j
    have h2 : (fderiv ℝ fun z => G (w + z)) = fun z => fderiv ℝ G (w + z) :=
      funext fun z => fderiv_comp_add_left w
    simp only [hess, h2]
    rw [fderiv_comp_add_left w]
  have hI : ∀ i j, Integrable fun z => kernel z i j * hess (fun z => G (w + z)) z i j := by
    intro i j
    have h3 := integrable_kernel_section hk (hT.dec_hess i j) 0 i j
    simpa only [zero_sub, kernel_neg] using h3
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI i j] at h1
  simp only [add_zero] at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hI i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← integral_add_left_eq_self (fun v => kernel (v - w) i j * hess G v i j) w]
  simp [hh]

/-- `∫ A[h] : D²G = -∫ h G`. -/
lemma integral_diffusion_hess (hk : 3 < k) {h G : V → ℝ} (hh : Dec k h) (hG : Decays k G) :
    ∑ i, ∑ j, ∫ v, diffusion h v i j * hess G v i j = -∫ w, h w * G w := by
  have h1 : ∀ i j, ∫ v, diffusion h v i j * hess G v i j
      = ∫ w, h w * ∫ v, kernel (v - w) i j * hess G v i j := by
    intro i j
    have hp := integrable_kernel_prod hk (hG.dec_hess i j) hh i j
    calc _ = ∫ v, ∫ w, kernel (v - w) i j * hess G v i j * h w := by
          refine integral_congr_ae (ae_of_all _ fun v => ?_)
          simp only [diffusion]
          rw [← integral_mul_const]
          exact integral_congr_ae (ae_of_all _ fun w => by ring)
      _ = ∫ w, ∫ v, kernel (v - w) i j * hess G v i j * h w := integral_integral_swap hp
      _ = _ := by
          refine integral_congr_ae (ae_of_all _ fun w => ?_)
          simp only
          rw [integral_mul_const, mul_comm]
  have hI : ∀ i j, Integrable fun w => h w * ∫ v, kernel (v - w) i j * hess G v i j := by
    intro i j
    refine (integrable_kernel_prod hk (hG.dec_hess i j) hh i j).integral_prod_right.congr
      (ae_of_all _ fun w => ?_)
    simp only
    rw [integral_mul_const, mul_comm]
  simp only [h1]
  rw [← integral_neg]
  have h2 : ∀ i, ∑ j, ∫ w, h w * ∫ v, kernel (v - w) i j * hess G v i j
      = ∫ w, ∑ j, h w * ∫ v, kernel (v - w) i j * hess G v i j := fun i =>
    (integral_finsetSum _ fun j _ => hI i j).symm
  simp only [h2]
  rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI i j]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [← Finset.mul_sum]
  rw [integral_kernel_hess_translate hk hG w]
  ring

/-- `∬ K(v-w) ∇g(v)·∇g(w) = ∫ g²`. -/
lemma integral_kernel_partial (hk : 3 < k) {g : V → ℝ} (hg : Decays k g) :
    ∑ i, ∑ j, ∫ q : V × V, kernel (q.1 - q.2) i j * partialD g q.1 i * partialD g q.2 j
      ∂((volume : Measure V).prod volume) = ∫ w, g w ^ 2 := by
  have hd : Differentiable ℝ g := hg.smooth.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (fderiv ℝ g) :=
    (hg.smooth.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  -- integration by parts in the variable `w` at fixed `z = v - w`
  have hparts : ∀ (z : V) i j, ∫ w, partialD g (w + z) i * partialD g w j
      = -∫ w, hess g (w + z) j i * g w := by
    intro z i j
    have hz : Decays k fun w => g (z + w) := hg.translate (by linarith) z
    have e1 : ∀ w, partialD (fun w => g (z + w)) w i = partialD g (w + z) i := fun w => by
      simp only [partialD]; rw [fderiv_comp_add_left z, add_comm]
    have e2 : ∀ w, hess (fun w => g (z + w)) w j i = hess g (w + z) j i := fun w => by
      have h2 : (fderiv ℝ fun w => g (z + w)) = fun w => fderiv ℝ g (z + w) :=
        funext fun w => fderiv_comp_add_left z
      simp only [hess, h2]; rw [fderiv_comp_add_left z, add_comm]
    have hder : ∀ w, fderiv ℝ (fun w => partialD g (w + z) i) w (EuclideanSpace.single j 1)
        = hess g (w + z) j i := by
      intro w
      have h3 : HasFDerivAt (fun w => fderiv ℝ g (w + z)) (fderiv ℝ (fderiv ℝ g) (w + z)) w :=
        (hasFDerivAt_comp_add_right z).mpr (hd2 (w + z)).hasFDerivAt
      have h4 := (h3.clm_apply (hasFDerivAt_const (EuclideanSpace.single i (1 : ℝ) : V) w)).fderiv
      simp only [partialD]
      rw [h4]
      simp [hess]
    have d1 : Differentiable ℝ fun w => partialD g (w + z) i := by
      unfold partialD
      exact (hd2.comp (differentiable_id.add_const z)).clm_apply (differentiable_const _)
    have i1 : Dec k fun w => partialD g (w + z) i := by simpa only [e1] using hz.dec_partial i
    have i2 : Dec k fun w => hess g (w + z) j i := by simpa only [e2] using hz.dec_hess j i
    have hk0 : (0 : ℝ) ≤ k := by linarith
    have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℝ) (μ := (volume : Measure V))
      (f := fun w => partialD g (w + z) i) (g := g) (v := EuclideanSpace.single j (1 : ℝ))
      (by simpa only [hder] using (i2.mul hk0 hg.dec).integrable hk)
      ((i1.mul hk0 (hg.dec_partial j)).integrable hk)
      ((i1.mul hk0 hg.dec).integrable hk) (fun x _ => d1 x) (fun x _ => hd x)
    simp only [hder] at key
    exact key
  -- the product integral in the variables `(w, z)`
  have hstep : ∀ i j, ∫ q : V × V, kernel (q.1 - q.2) i j * partialD g q.1 i * partialD g q.2 j
      ∂((volume : Measure V).prod volume)
      = -∫ w, g w * ∫ v, kernel (v - w) j i * hess g v j i := by
    intro i j
    have mp : MeasurePreserving (fun q : V × V => (q.2 + q.1, q.2))
        ((volume : Measure V).prod volume) ((volume : Measure V).prod volume) := by
      have h1 := (measurePreserving_prod_add (volume : Measure V) volume)
      have h2 := (Measure.measurePreserving_swap (μ := (volume : Measure V)) (ν := volume)).comp
        (h1.comp (Measure.measurePreserving_swap (μ := (volume : Measure V)) (ν := volume)))
      exact h2
    have hp1 := integrable_kernel_prod hk (hg.dec_partial i) (hg.dec_partial j) i j
    have hp2 := integrable_kernel_prod hk (hg.dec_hess j i) hg.dec i j
    have he : MeasurableEmbedding (fun q : V × V => (q.2 + q.1, q.2)) := by
      have : (fun q : V × V => (q.2 + q.1, q.2)) = Prod.swap ∘ (MeasurableEquiv.shearAddRight V) ∘
          Prod.swap := by ext q <;> simp [MeasurableEquiv.shearAddRight]
      rw [this]
      exact MeasurableEquiv.prodComm.measurableEmbedding.comp
        ((MeasurableEquiv.shearAddRight V).measurableEmbedding.comp
          MeasurableEquiv.prodComm.measurableEmbedding)
    have hp1' : Integrable (fun q : V × V => kernel (q.2 + q.1 - q.2) i j
        * partialD g (q.2 + q.1) i * partialD g q.2 j) ((volume : Measure V).prod volume) :=
      (mp.integrable_comp_emb he).mpr hp1
    have hp2' : Integrable (fun q : V × V => kernel (q.2 + q.1 - q.2) i j
        * hess g (q.2 + q.1) j i * g q.2) ((volume : Measure V).prod volume) :=
      (mp.integrable_comp_emb he).mpr hp2
    have s1 : ∫ q : V × V, kernel (q.1 - q.2) i j * partialD g q.1 i * partialD g q.2 j
        ∂((volume : Measure V).prod volume) = ∫ q : V × V, kernel (q.2 + q.1 - q.2) i j
        * partialD g (q.2 + q.1) i * partialD g q.2 j ∂((volume : Measure V).prod volume) :=
      (mp.integral_comp he (fun q : V × V =>
        kernel (q.1 - q.2) i j * partialD g q.1 i * partialD g q.2 j)).symm
    have s2 : ∫ q : V × V, kernel (q.2 + q.1 - q.2) i j * hess g (q.2 + q.1) j i * g q.2
        ∂((volume : Measure V).prod volume) = ∫ q : V × V, kernel (q.1 - q.2) i j
        * hess g q.1 j i * g q.2 ∂((volume : Measure V).prod volume) :=
      mp.integral_comp he (fun q : V × V => kernel (q.1 - q.2) i j * hess g q.1 j i * g q.2)
    rw [s1, integral_prod _ hp1']
    have e1 : ∀ z, ∫ w, kernel (w + z - w) i j * partialD g (w + z) i * partialD g w j
        = -∫ w, kernel (w + z - w) i j * hess g (w + z) j i * g w := by
      intro z
      simp only [add_sub_cancel_left, mul_assoc, integral_const_mul]
      rw [hparts]; ring
    simp only [e1]
    rw [integral_neg, ← integral_prod _ hp2', s2, integral_prod_symm _ hp2]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only
    rw [integral_mul_const, mul_comm]
    simp only [kernel_symm _ i j]
  simp only [hstep, Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  have hI : ∀ i j, Integrable fun w => g w * ∫ v, kernel (v - w) i j * hess g v i j := by
    intro i j
    refine (integrable_kernel_prod hk (hg.dec_hess i j) hg.dec i j).integral_prod_right.congr
      (ae_of_all _ fun w => ?_)
    simp only
    rw [integral_mul_const, mul_comm]
  have h2 : ∀ i, ∑ j, ∫ w, g w * ∫ v, kernel (v - w) i j * hess g v i j
      = ∫ w, ∑ j, g w * ∫ v, kernel (v - w) i j * hess g v i j := fun i =>
    (integral_finsetSum _ fun j _ => hI i j).symm
  simp only [h2]
  rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI i j, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [← Finset.mul_sum]
  rw [integral_kernel_hess_translate hk hg w]
  ring

/-! ### The inequality of Gressman--Krieger--Strain -/

lemma kernel_form_nonneg (z : V) (e : Fin 3 → ℝ) : 0 ≤ ∑ i, ∑ j, kernel z i j * (e i * e j) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [kernel]
  have h1 := contraction_lower (H := fun i j => e i * e j) (κ := 0) (fun x => by
    have : ∑ i, ∑ j, x i * x j * (e i * e j) = (∑ i, x i * e i) ^ 2 := by
      simp only [Fin.sum_univ_three]; ring
    rw [this]; simpa using sq_nonneg _) hz
  have h2 : ∑ i, ∑ j, kernel z i j * (e i * e j) = (8 * Real.pi * ‖z‖)⁻¹ *
      ∑ i, ∑ j, ((if i = j then 1 else 0) - z i * z j / ‖z‖ ^ 2) * (e i * e j) := by
    simp only [kernel, Finset.mul_sum, mul_assoc]
  rw [h2]
  exact mul_nonneg (by positivity) (by simpa using h1)

/-- If `D = ∇g ⊗ ∇g / h` then `∫ g² ≤ ∫ A[h] : D`. -/
theorem integral_sq_le_diffusion (hk : 3 < k) {h g : V → ℝ} (hpos : ∀ v, 0 < h v) (hh : Dec k h)
    (hg : Decays k g) {D : Fin 3 → Fin 3 → V → ℝ} (hD : ∀ i j, Dec k (D i j))
    (hDg : ∀ i j v, D i j v = partialD g v i * partialD g v j / h v) :
    ∫ v, g v ^ 2 ≤ ∑ i, ∑ j, ∫ v, diffusion h v i j * D i j v := by
  set π2 := (volume : Measure V).prod (volume : Measure V)
  let T1 : Fin 3 → Fin 3 → V × V → ℝ := fun i j q => kernel (q.1 - q.2) i j * D i j q.1 * h q.2
  let T2 : Fin 3 → Fin 3 → V × V → ℝ := fun i j q => kernel (q.1 - q.2) i j * h q.1 * D i j q.2
  let T3 : Fin 3 → Fin 3 → V × V → ℝ := fun i j q =>
    kernel (q.1 - q.2) i j * partialD g q.1 i * partialD g q.2 j
  let T4 : Fin 3 → Fin 3 → V × V → ℝ := fun i j q =>
    kernel (q.1 - q.2) i j * partialD g q.1 j * partialD g q.2 i
  have i1 : ∀ i j, Integrable (T1 i j) π2 := fun i j => integrable_kernel_prod hk (hD i j) hh i j
  have i2 : ∀ i j, Integrable (T2 i j) π2 := fun i j => integrable_kernel_prod hk hh (hD i j) i j
  have i3 : ∀ i j, Integrable (T3 i j) π2 := fun i j =>
    integrable_kernel_prod hk (hg.dec_partial i) (hg.dec_partial j) i j
  have i4 : ∀ i j, Integrable (T4 i j) π2 := fun i j =>
    integrable_kernel_prod hk (hg.dec_partial j) (hg.dec_partial i) i j
  have hpt : ∀ q, 0 ≤ ∑ i, ∑ j, (T1 i j q + T2 i j q - T3 i j q - T4 i j q) := by
    intro q
    have h1 := kernel_form_nonneg (q.1 - q.2)
      fun i => partialD g q.1 i / h q.1 - partialD g q.2 i / h q.2
    have h2 := mul_nonneg (mul_pos (hpos q.1) (hpos q.2)).le h1
    refine h2.trans_eq ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := (hpos q.1).ne'
    have := (hpos q.2).ne'
    simp only [T1, T2, T3, T4, hDg]
    field_simp
    ring
  have h3 : ∀ i j, ∫ q, (T1 i j q + T2 i j q - T3 i j q - T4 i j q) ∂π2
      = 2 * (∫ v, diffusion h v i j * D i j v) - ∫ q, T3 i j q ∂π2 - ∫ q, T3 j i q ∂π2 := by
    intro i j
    have e1 : ∫ q, T1 i j q ∂π2 = ∫ v, diffusion h v i j * D i j v := by
      rw [integral_prod _ (i1 i j)]
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      simp only [T1, diffusion]
      rw [← integral_mul_const]
      exact integral_congr_ae (ae_of_all _ fun w => by ring)
    have e2 : ∫ q, T2 i j q ∂π2 = ∫ v, diffusion h v i j * D i j v := by
      rw [← e1, ← integral_prod_swap]
      refine integral_congr_ae (ae_of_all _ fun q => ?_)
      simp only [T1, T2, Prod.fst_swap, Prod.snd_swap]
      rw [← neg_sub, kernel_neg]; ring
    have e4 : ∫ q, T4 i j q ∂π2 = ∫ q, T3 j i q ∂π2 :=
      integral_congr_ae (ae_of_all _ fun q => by simp only [T3, T4, kernel_symm _ i j])
    have s12 : Integrable (fun q => T1 i j q + T2 i j q) π2 := (i1 i j).add (i2 i j)
    have s123 : Integrable (fun q => T1 i j q + T2 i j q - T3 i j q) π2 := s12.sub (i3 i j)
    rw [integral_sub s123 (i4 i j), integral_sub s12 (i3 i j), integral_add (i1 i j) (i2 i j),
      e1, e2, e4]
    ring
  have hall : ∀ i j, Integrable (fun q => T1 i j q + T2 i j q - T3 i j q - T4 i j q) π2 :=
    fun i j => (((i1 i j).add (i2 i j)).sub (i3 i j)).sub (i4 i j)
  have h4 : 0 ≤ ∫ q, ∑ i, ∑ j, (T1 i j q + T2 i j q - T3 i j q - T4 i j q) ∂π2 :=
    integral_nonneg hpt
  have h4' : ∫ q, ∑ i, ∑ j, (T1 i j q + T2 i j q - T3 i j q - T4 i j q) ∂π2
      = ∑ i, ∑ j, ∫ q, (T1 i j q + T2 i j q - T3 i j q - T4 i j q) ∂π2 := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hall i j]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hall i j
  rw [h4'] at h4
  simp only [h3, Finset.sum_sub_distrib, ← Finset.mul_sum] at h4
  have h5 : ∑ i, ∑ j, ∫ q, T3 j i q ∂π2 = ∑ i, ∑ j, ∫ q, T3 i j q ∂π2 := Finset.sum_comm
  have h6 : ∑ i, ∑ j, ∫ q, T3 i j q ∂π2 = ∫ v, g v ^ 2 := integral_kernel_partial hk hg
  rw [h5, h6] at h4
  linarith

lemma integrable_diffusion_mul (hk : 3 < k) {h F : V → ℝ} (hh : Dec k h) (hF : Dec k F)
    (i j : Fin 3) : Integrable fun v => diffusion h v i j * F v := by
  refine (integrable_kernel_prod hk hF hh i j).integral_prod_left.congr (ae_of_all _ fun v => ?_)
  simp only [diffusion]
  rw [← integral_mul_const]
  exact integral_congr_ae (ae_of_all _ fun w => by ring)

end TruthMines.LandauCoulomb
