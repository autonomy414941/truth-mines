import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TruthMines.InhomogeneousLandauCoulomb.LinearFlow

/-!
# The Landau kernel is a fundamental solution

`∑ᵢⱼ ∫ Kᵢⱼ(z) ∂ᵢ∂ⱼu(z) dz = -u(0)` for the kernel `K(z) = (8π|z|)⁻¹ (I - n ⊗ n)`.
On the sphere this is the vanishing integral of a rotation derivative; in the radial direction it is
the fundamental theorem of calculus. Both are instances of `integral_flow_deriv`.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace TruthMines.LandauCoulomb

/-- `C²` functions which decay, together with two derivatives, like `(1 + |z|)^{-k}`. -/
structure Decays (k : ℝ) (u : V → ℝ) : Prop where
  smooth : ContDiff ℝ 2 u
  bound : ∃ C, 0 ≤ C ∧ ∀ z, |u z| ≤ C * (1 + ‖z‖) ^ (-k) ∧
    ‖fderiv ℝ u z‖ ≤ C * (1 + ‖z‖) ^ (-k) ∧ ‖fderiv ℝ (fderiv ℝ u) z‖ ≤ C * (1 + ‖z‖) ^ (-k)

lemma Decays.translate {k : ℝ} (hk : 0 ≤ k) {u : V → ℝ} (hu : Decays k u) (w : V) :
    Decays k fun z => u (w + z) := by
  obtain ⟨C, hC, hb⟩ := hu.bound
  have h1 : ∀ z, fderiv ℝ (fun z => u (w + z)) z = fderiv ℝ u (w + z) := fun z =>
    fderiv_comp_add_left w
  have h2 : ∀ z, fderiv ℝ (fderiv ℝ fun z => u (w + z)) z = fderiv ℝ (fderiv ℝ u) (w + z) := by
    intro z
    rw [show (fderiv ℝ fun z => u (w + z)) = fun z => fderiv ℝ u (w + z) from funext h1]
    exact fderiv_comp_add_left w
  refine ⟨hu.smooth.comp (by fun_prop), C * (1 + ‖w‖) ^ k, by positivity, fun z => ?_⟩
  have hw : (1 + ‖w + z‖) ^ (-k) ≤ (1 + ‖w‖) ^ k * (1 + ‖z‖) ^ (-k) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), ← div_eq_mul_inv,
      le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ hk
    have h3 : ‖z‖ ≤ ‖w + z‖ + ‖w‖ := by simpa using norm_sub_le (w + z) w
    nlinarith [norm_nonneg w, norm_nonneg (w + z)]
  have hle : C * (1 + ‖w + z‖) ^ (-k) ≤ C * (1 + ‖w‖) ^ k * (1 + ‖z‖) ^ (-k) := by
    rw [mul_assoc]; gcongr
  rw [h1, h2]
  exact ⟨(hb _).1.trans hle, (hb _).2.1.trans hle, (hb _).2.2.trans hle⟩

/-! ### Rotations -/

/-- Generator of the rotations in the plane `(i, j)`. -/
def rotGen (i j : Fin 3) (z : V) : V := z i • EuclideanSpace.single j 1 - z j • EuclideanSpace.single i 1

/-- Projection to the plane `(i, j)`. -/
def planeProj (i j : Fin 3) (z : V) : V :=
  z i • EuclideanSpace.single i 1 + z j • EuclideanSpace.single j 1

/-- Rotation by the angle `s` in the plane `(i, j)`. -/
def rot (i j : Fin 3) (s : ℝ) (z : V) : V :=
  z + (Real.cos s - 1) • planeProj i j z + Real.sin s • rotGen i j z

lemma rotGen_apply (i j k : Fin 3) (z : V) :
    rotGen i j z k = (if k = j then z i else 0) - (if k = i then z j else 0) := by
  simp [rotGen]

lemma planeProj_apply (i j k : Fin 3) (z : V) :
    planeProj i j z k = (if k = i then z i else 0) + (if k = j then z j else 0) := by
  simp [planeProj]

lemma norm_sq_fin3 (z : V) : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]

lemma norm_rot {i j : Fin 3} (hij : i ≠ j) (s : ℝ) (z : V) : ‖rot i j s z‖ = ‖z‖ := by
  have h := Real.sin_sq_add_cos_sq s
  have h2 : ‖rot i j s z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [norm_sq_fin3, norm_sq_fin3]
    simp only [rot, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rotGen_apply, planeProj_apply]
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
      first
        | linear_combination (z 0 ^ 2 + z 1 ^ 2) * h
        | linear_combination (z 0 ^ 2 + z 2 ^ 2) * h
        | linear_combination (z 1 ^ 2 + z 2 ^ 2) * h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2

lemma norm_rotGen_le (i j : Fin 3) (z : V) : ‖rotGen i j z‖ ≤ 2 * ‖z‖ := by
  have h1 : ∀ l, ‖z l‖ ≤ ‖z‖ := fun l => PiLp.norm_apply_le z l
  calc ‖rotGen i j z‖ ≤ ‖z i • (EuclideanSpace.single j 1 : V)‖
        + ‖z j • (EuclideanSpace.single i 1 : V)‖ := norm_sub_le _ _
    _ = ‖z i‖ + ‖z j‖ := by simp [norm_smul]
    _ ≤ 2 * ‖z‖ := by linarith [h1 i, h1 j]

lemma norm_planeProj_le (i j : Fin 3) (z : V) : ‖planeProj i j z‖ ≤ 2 * ‖z‖ := by
  have h1 : ∀ l, ‖z l‖ ≤ ‖z‖ := fun l => PiLp.norm_apply_le z l
  calc ‖planeProj i j z‖ ≤ ‖z i • (EuclideanSpace.single i 1 : V)‖
        + ‖z j • (EuclideanSpace.single j 1 : V)‖ := norm_add_le _ _
    _ = ‖z i‖ + ‖z j‖ := by simp [norm_smul]
    _ ≤ 2 * ‖z‖ := by linarith [h1 i, h1 j]

/-- Rotations as linear isometric equivalences. -/
def rotEquiv {i j : Fin 3} (hij : i ≠ j) (s : ℝ) : V ≃ₗᵢ[ℝ] V :=
  LinearIsometry.toLinearIsometryEquiv
    (⟨{ toFun := rot i j s
        map_add' := fun x y => by
          ext k; simp only [rot, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rotGen_apply,
            planeProj_apply]; split_ifs <;> ring
        map_smul' := fun c x => by
          ext k; simp only [rot, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rotGen_apply,
            planeProj_apply, RingHom.id_apply]; split_ifs <;> ring },
      norm_rot hij s⟩ : V →ₗᵢ[ℝ] V) rfl

lemma measurePreserving_rot {i j : Fin 3} (hij : i ≠ j) (s : ℝ) :
    MeasurePreserving (rot i j s) (volume : Measure V) volume :=
  (rotEquiv hij s).measurePreserving

lemma continuous_rotGen (i j : Fin 3) : Continuous (rotGen i j) := by unfold rotGen; fun_prop

lemma continuous_planeProj (i j : Fin 3) : Continuous (planeProj i j) := by
  unfold planeProj; fun_prop

lemma continuous_rot (i j : Fin 3) : Continuous (Function.uncurry (rot i j)) := by
  have h1 := continuous_rotGen i j
  have h2 := continuous_planeProj i j
  unfold Function.uncurry rot
  fun_prop

lemma hasDerivAt_rot {i j : Fin 3} (hij : i ≠ j) (z : V) (s : ℝ) :
    HasDerivAt (fun s => rot i j s z) (rotGen i j (rot i j s z)) s := by
  have h1 := ((((Real.hasDerivAt_cos s).sub_const 1).smul_const (planeProj i j z)).const_add z).add
    ((Real.hasDerivAt_sin s).smul_const (rotGen i j z))
  refine h1.congr_deriv ?_
  ext k
  simp only [rot, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rotGen_apply, planeProj_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij ⊢ <;> ring

lemma hasDerivAt_rotGen {i j : Fin 3} (hij : i ≠ j) (z : V) (s : ℝ) :
    HasDerivAt (fun s => rotGen i j (rot i j s z)) (-planeProj i j (rot i j s z)) s := by
  have h1 := hasDerivAt_rot hij z s
  have h2 : ∀ l, HasDerivAt (fun s => rot i j s z l) (rotGen i j (rot i j s z) l) s := fun l =>
    ((EuclideanSpace.proj l : V →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s h1)
  have h3 := ((h2 i).smul_const (EuclideanSpace.single j 1 : V)).sub
    ((h2 j).smul_const (EuclideanSpace.single i 1 : V))
  refine h3.congr_deriv ?_
  ext k
  simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, rotGen_apply,
    planeProj_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij ⊢

/-- Second derivative along the rotation in the plane `(i, j)`. -/
def rotSecond (u : V → ℝ) (i j : Fin 3) (z : V) : ℝ :=
  fderiv ℝ (fderiv ℝ u) z (rotGen i j z) (rotGen i j z) - fderiv ℝ u z (planeProj i j z)

lemma continuous_fderiv2 {u : V → ℝ} (hu : ContDiff ℝ 2 u) :
    Continuous (fderiv ℝ u) ∧ Continuous (fderiv ℝ (fderiv ℝ u)) :=
  ⟨hu.continuous_fderiv (by norm_num),
    (hu.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)⟩

lemma continuous_rotSecond {u : V → ℝ} (hu : ContDiff ℝ 2 u) (i j : Fin 3) :
    Continuous (rotSecond u i j) := by
  obtain ⟨h1, h2⟩ := continuous_fderiv2 hu
  have h3 := continuous_rotGen i j
  have h4 := continuous_planeProj i j
  unfold rotSecond
  fun_prop

lemma integrable_rotSecond {k : ℝ} (hk : 3 < k) {u : V → ℝ} (hu : Decays k u) (i j : Fin 3) :
    Integrable fun z => (‖z‖ ^ 3)⁻¹ * rotSecond u i j z := by
  obtain ⟨C, hC, hb⟩ := hu.bound
  refine (((integrable_inv_japanese hk).const_mul (4 * C)).add
    ((integrable_inv_sq_japanese hk).const_mul (2 * C))).mono' ?_ (ae_of_all _ fun z => ?_)
  · exact (by fun_prop : Measurable fun z : V => (‖z‖ ^ 3)⁻¹).aestronglyMeasurable.mul
      (continuous_rotSecond hu.smooth i j).aestronglyMeasurable
  set J := (1 + ‖z‖) ^ (-k) with hJ
  have hJ0 : 0 ≤ J := by positivity
  have h1 : ‖fderiv ℝ (fderiv ℝ u) z (rotGen i j z) (rotGen i j z)‖ ≤ 4 * C * J * ‖z‖ ^ 2 := by
    calc _ ≤ ‖fderiv ℝ (fderiv ℝ u) z‖ * ‖rotGen i j z‖ * ‖rotGen i j z‖ :=
          ContinuousLinearMap.le_opNorm₂ _ _ _
      _ ≤ (C * J) * (2 * ‖z‖) * (2 * ‖z‖) := by
          gcongr
          · exact (hb z).2.2
          · exact norm_rotGen_le i j z
          · exact norm_rotGen_le i j z
      _ = _ := by ring
  have h2 : ‖fderiv ℝ u z (planeProj i j z)‖ ≤ 2 * C * J * ‖z‖ := by
    calc _ ≤ ‖fderiv ℝ u z‖ * ‖planeProj i j z‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (C * J) * (2 * ‖z‖) := by
          gcongr
          · exact (hb z).2.1
          · exact norm_planeProj_le i j z
      _ = _ := by ring
  have h3 : ‖rotSecond u i j z‖ ≤ 4 * C * J * ‖z‖ ^ 2 + 2 * C * J * ‖z‖ :=
    (norm_sub_le _ _).trans (add_le_add h1 h2)
  rw [norm_mul, norm_inv, norm_pow, norm_norm]
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  calc (‖z‖ ^ 3)⁻¹ * ‖rotSecond u i j z‖
      ≤ (‖z‖ ^ 3)⁻¹ * (4 * C * J * ‖z‖ ^ 2 + 2 * C * J * ‖z‖) := by gcongr
    _ = _ := by simp only [Pi.add_apply, ← hJ]; field_simp

/-- The rotation part of the kernel integrates to zero. -/
lemma integral_rotSecond {k : ℝ} (hk : 3 < k) {u : V → ℝ} (hu : Decays k u) {i j : Fin 3}
    (hij : i ≠ j) : ∫ z, (‖z‖ ^ 3)⁻¹ * rotSecond u i j z = 0 := by
  obtain ⟨C, hC, hb⟩ := hu.bound
  obtain ⟨c1, c2⟩ := continuous_fderiv2 hu.smooth
  have hd : Differentiable ℝ (fderiv ℝ u) :=
    (hu.smooth.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hG : Integrable fun z => (‖z‖ ^ 3)⁻¹ * fderiv ℝ u z (rotGen i j z) := by
    refine ((integrable_inv_sq_japanese hk).const_mul (2 * C)).mono' ?_ (ae_of_all _ fun z => ?_)
    · have h3 := continuous_rotGen i j
      exact (by fun_prop : Measurable fun z : V => (‖z‖ ^ 3)⁻¹).aestronglyMeasurable.mul
        (by fun_prop : Continuous fun z => fderiv ℝ u z (rotGen i j z)).aestronglyMeasurable
    rw [norm_mul, norm_inv, norm_pow, norm_norm]
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    calc (‖z‖ ^ 3)⁻¹ * ‖fderiv ℝ u z (rotGen i j z)‖
        ≤ (‖z‖ ^ 3)⁻¹ * ((C * (1 + ‖z‖) ^ (-k)) * (2 * ‖z‖)) := by
          gcongr
          refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
          gcongr
          · exact (hb z).2.1
          · exact norm_rotGen_le i j z
      _ = _ := by field_simp
  have key := integral_flow_deriv (μ := (volume : Measure V)) (Φ := rot i j)
    (continuous_rot i j).measurable (fun z => by simp [rot]) (m := 0)
    (fun s => by simpa using (measurePreserving_rot hij s).map_eq)
    (G := fun z => (‖z‖ ^ 3)⁻¹ * fderiv ℝ u z (rotGen i j z))
    (H := fun z => (‖z‖ ^ 3)⁻¹ * rotSecond u i j z)
    ((by fun_prop : Measurable fun z : V => (‖z‖ ^ 3)⁻¹).mul
      (continuous_rotSecond hu.smooth i j).measurable) hG (integrable_rotSecond hk hu i j)
    (fun z s => by
      simp only [norm_rot hij]
      have h1 := (hd (rot i j s z)).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_rot hij z s)
      have h2 := h1.clm_apply (hasDerivAt_rotGen hij z s)
      refine (h2.const_mul ((‖z‖ ^ 3)⁻¹)).congr_deriv ?_
      simp [rotSecond, sub_eq_add_neg])
    (fun z => by
      simp only [norm_rot hij]
      exact continuous_const.mul ((continuous_rotSecond hu.smooth i j).comp
        ((continuous_rot i j).comp (by fun_prop : Continuous fun s : ℝ => (s, z)))))
  simpa using key

/-! ### Dilations -/

/-- `C¹` functions which decay, together with the derivative, like `(1 + |z|)^{-k}`. -/
structure DecaysOne (k : ℝ) (u : V → ℝ) : Prop where
  smooth : ContDiff ℝ 1 u
  bound : ∃ C, 0 ≤ C ∧ ∀ z, |u z| ≤ C * (1 + ‖z‖) ^ (-k) ∧
    ‖fderiv ℝ u z‖ ≤ C * (1 + ‖z‖) ^ (-k)

lemma Decays.one {k : ℝ} {u : V → ℝ} (hu : Decays k u) : DecaysOne k u := by
  obtain ⟨C, hC, hb⟩ := hu.bound
  exact ⟨hu.smooth.of_le (by norm_num), C, hC, fun z => ⟨(hb z).1, (hb z).2.1⟩⟩

lemma DecaysOne.integrable_radial {k : ℝ} (hk : 3 < k) {u : V → ℝ} (hu : DecaysOne k u) :
    Integrable fun z => (‖z‖ ^ 3)⁻¹ * fderiv ℝ u z z := by
  obtain ⟨C, hC, hb⟩ := hu.bound
  have c1 := hu.smooth.continuous_fderiv (by norm_num)
  refine ((integrable_inv_sq_japanese hk).const_mul C).mono' ?_ (ae_of_all _ fun z => ?_)
  · exact (by fun_prop : Measurable fun z : V => (‖z‖ ^ 3)⁻¹).aestronglyMeasurable.mul
      (by fun_prop : Continuous fun z => fderiv ℝ u z z).aestronglyMeasurable
  rw [norm_mul, norm_inv, norm_pow, norm_norm]
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  calc (‖z‖ ^ 3)⁻¹ * ‖fderiv ℝ u z z‖ ≤ (‖z‖ ^ 3)⁻¹ * ((C * (1 + ‖z‖) ^ (-k)) * ‖z‖) := by
        gcongr
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        gcongr
        exact (hb z).2
    _ = _ := by field_simp

lemma integral_radial_of_zero {k : ℝ} (hk : 3 < k) {u : V → ℝ} (hu : DecaysOne k u)
    (h0 : u 0 = 0) : ∫ z, (‖z‖ ^ 3)⁻¹ * fderiv ℝ u z z = 0 := by
  obtain ⟨C, hC, hb⟩ := hu.bound
  have c1 := hu.smooth.continuous_fderiv (by norm_num)
  have hdu := hu.smooth.differentiable (by norm_num)
  have hJ1 : ∀ z : V, (1 + ‖z‖) ^ (-k) ≤ 1 := fun z =>
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg z]) (by linarith)
  have hlip : ∀ z, |u z| ≤ C * ‖z‖ := by
    intro z
    have h1 := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := u) (s := univ) (C := C)
      (fun x _ => hdu x) (fun x _ => (hb x).2.trans (mul_le_of_le_one_right hC (hJ1 x)))
      convex_univ (mem_univ 0) (mem_univ z)
    simpa [h0] using h1
  have h2k : (1 : ℝ) ≤ 2 ^ k := Real.one_le_rpow (by norm_num) (by linarith)
  have hub : ∀ z, |u z| ≤ 2 ^ k * C * (‖z‖ * (1 + ‖z‖) ^ (-k)) := by
    intro z
    have hJ0 : 0 ≤ (1 + ‖z‖) ^ (-k) := by positivity
    rcases le_total 1 ‖z‖ with hz | hz
    · calc |u z| ≤ C * (1 + ‖z‖) ^ (-k) := (hb z).1
        _ ≤ (2 ^ k * C) * (‖z‖ * (1 + ‖z‖) ^ (-k)) := by
          have h3 : C ≤ 2 ^ k * C := le_mul_of_one_le_left hC h2k
          have h4 : (1 + ‖z‖) ^ (-k) ≤ ‖z‖ * (1 + ‖z‖) ^ (-k) := le_mul_of_one_le_left hJ0 hz
          gcongr
    · have h3 : (2 : ℝ) ^ (-k) ≤ (1 + ‖z‖) ^ (-k) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      calc |u z| ≤ C * ‖z‖ := hlip z
        _ = 2 ^ k * C * (‖z‖ * 2 ^ (-k)) := by
          rw [Real.rpow_neg (by norm_num)]; field_simp
        _ ≤ _ := by gcongr
  have hm3 : Measurable fun z : V => (‖z‖ ^ 3)⁻¹ := by fun_prop
  have hG : Integrable fun z => (‖z‖ ^ 3)⁻¹ * u z := by
    refine ((integrable_inv_sq_japanese hk).const_mul (2 ^ k * C)).mono'
      (hm3.aestronglyMeasurable.mul hu.smooth.continuous.aestronglyMeasurable)
      (ae_of_all _ fun z => ?_)
    rw [norm_mul, norm_inv, norm_pow, norm_norm]
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    calc (‖z‖ ^ 3)⁻¹ * ‖u z‖ ≤ (‖z‖ ^ 3)⁻¹ * (2 ^ k * C * (‖z‖ * (1 + ‖z‖) ^ (-k))) := by
          gcongr; exact hub z
      _ = _ := by field_simp
  have hE := hu.integrable_radial hk
  have hexp : ∀ (s : ℝ) (z : V), ‖Real.exp s • z‖ = Real.exp s * ‖z‖ := fun s z => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos s)]
  have key := integral_flow_deriv (μ := (volume : Measure V)) (Φ := fun s z => Real.exp s • z)
    (by unfold Function.uncurry; fun_prop) (fun z => by simp) (m := 3)
    (fun s => by
      rw [Measure.map_addHaar_smul _ (Real.exp_pos s).ne']
      congr 2
      rw [finrank_euclideanSpace, Fintype.card_fin, abs_of_pos (by positivity), ← Real.exp_nat_mul,
        ← Real.exp_neg]
      congr 1; push_cast; ring)
    (G := fun z => (‖z‖ ^ 3)⁻¹ * u z)
    (H := fun z => (‖z‖ ^ 3)⁻¹ * fderiv ℝ u z z - 3 * ((‖z‖ ^ 3)⁻¹ * u z))
    ((hm3.mul (by fun_prop : Continuous fun z => fderiv ℝ u z z).measurable).sub
      ((hm3.mul hu.smooth.continuous.measurable).const_mul 3)) hG (hE.sub (hG.const_mul 3))
    (fun z s => by
      have h1 : HasDerivAt (fun s : ℝ => Real.exp s • z) (Real.exp s • z) s :=
        (Real.hasDerivAt_exp s).smul_const z
      have h2 := (hdu (Real.exp s • z)).hasFDerivAt.comp_hasDerivAt s h1
      have h3 : HasDerivAt (fun s : ℝ => Real.exp (-3 * s) * (‖z‖ ^ 3)⁻¹)
          (Real.exp (-3 * s) * (-3) * (‖z‖ ^ 3)⁻¹) s := by
        simpa using (((hasDerivAt_id s).const_mul (-3)).exp).mul_const ((‖z‖ ^ 3)⁻¹)
      have h4 : ∀ s : ℝ, (‖Real.exp s • z‖ ^ 3)⁻¹ = Real.exp (-3 * s) * (‖z‖ ^ 3)⁻¹ := by
        intro s
        rw [hexp, mul_pow, mul_inv, ← Real.exp_nat_mul, ← Real.exp_neg]
        congr 2; push_cast; ring
      have h5 := h3.mul h2
      simp only [h4]
      refine h5.congr_deriv ?_
      simp only [Function.comp_apply]
      ring)
    (fun z => by
      rcases eq_or_ne z 0 with rfl | hz
      · simpa using (continuous_const : Continuous fun _ : ℝ => (0 : ℝ))
      have hne : ∀ s : ℝ, ‖Real.exp s • z‖ ^ 3 ≠ 0 := fun s => by
        have := norm_pos_iff.mpr hz
        rw [hexp]; positivity
      have hs : Continuous fun s : ℝ => Real.exp s • z := by fun_prop
      have ha : Continuous fun s : ℝ => (‖Real.exp s • z‖ ^ 3)⁻¹ := (hs.norm.pow 3).inv₀ hne
      have hc : Continuous fun s : ℝ => u (Real.exp s • z) := hu.smooth.continuous.comp hs
      have hd : Continuous fun s : ℝ => fderiv ℝ u (Real.exp s • z) (Real.exp s • z) :=
        (c1.comp hs).clm_apply hs
      exact (ha.mul hd).sub (continuous_const.mul (ha.mul hc)))
  rw [integral_sub hE (hG.const_mul 3), integral_const_mul] at key
  linarith

/-- The comparison function `(1 + |z|²)^{-k/2}`. -/
def bump (k : ℝ) (z : V) : ℝ := (1 + ‖z‖ ^ 2) ^ (-(k / 2))

lemma hasFDerivAt_bump (k : ℝ) (z : V) :
    HasFDerivAt (bump k) ((-(k / 2) * (1 + ‖z‖ ^ 2) ^ (-(k / 2) - 1)) • (2 • innerSL ℝ z)) z := by
  have h1 : HasFDerivAt (fun z : V => 1 + ‖z‖ ^ 2) (2 • innerSL ℝ z) z :=
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_add 1
  exact h1.rpow_const (Or.inl (by positivity))

lemma bump_decays {k : ℝ} (hk : 0 < k) : DecaysOne k (bump k) := by
  have hle : ∀ z : V, (1 + ‖z‖ ^ 2) ^ (-(k / 2)) ≤ 2 ^ (k / 2) * (1 + ‖z‖) ^ (-k) := by
    intro z
    have h1 : (1 + ‖z‖) ^ (-k) = ((1 + ‖z‖) ^ 2) ^ (-(k / 2)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1; push_cast; ring
    have h2 : (2 : ℝ) ^ (k / 2) = (2⁻¹ : ℝ) ^ (-(k / 2)) := by
      rw [Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
    rw [h1, h2, ← Real.mul_rpow (by norm_num) (by positivity)]
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
    nlinarith [sq_nonneg (1 - ‖z‖)]
  refine ⟨?_, (1 + k) * 2 ^ (k / 2), by positivity, fun z => ⟨?_, ?_⟩⟩
  · unfold bump
    exact (contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne fun z => by positivity
  · rw [bump, abs_of_nonneg (by positivity)]
    calc _ ≤ 2 ^ (k / 2) * (1 + ‖z‖) ^ (-k) := hle z
      _ ≤ (1 + k) * (2 ^ (k / 2) * (1 + ‖z‖) ^ (-k)) :=
          le_mul_of_one_le_left (by positivity) (by linarith)
      _ = _ := by ring
  · rw [(hasFDerivAt_bump k z).fderiv, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_pos (by positivity : 0 < k / 2), abs_of_nonneg (by positivity)]
    have h3 : ‖(2 • innerSL ℝ z : V →L[ℝ] ℝ)‖ ≤ 2 * ‖z‖ := by
      refine (norm_nsmul_le).trans ?_
      simp
    have h4 : (1 + ‖z‖ ^ 2) ^ (-(k / 2) - 1) * ‖z‖ ≤ (1 + ‖z‖ ^ 2) ^ (-(k / 2)) := by
      rw [Real.rpow_sub_one (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      gcongr
      nlinarith [sq_nonneg (1 - ‖z‖), norm_nonneg z]
    calc k / 2 * (1 + ‖z‖ ^ 2) ^ (-(k / 2) - 1) * ‖(2 • innerSL ℝ z : V →L[ℝ] ℝ)‖
        ≤ k / 2 * (1 + ‖z‖ ^ 2) ^ (-(k / 2) - 1) * (2 * ‖z‖) := by gcongr
      _ = k * ((1 + ‖z‖ ^ 2) ^ (-(k / 2) - 1) * ‖z‖) := by ring
      _ ≤ k * (2 ^ (k / 2) * (1 + ‖z‖) ^ (-k)) :=
          mul_le_mul_of_nonneg_left (h4.trans (hle z)) hk.le
      _ ≤ (1 + k) * (2 ^ (k / 2) * (1 + ‖z‖) ^ (-k)) := by gcongr; linarith
      _ = _ := by ring

lemma integral_radial_bump {k : ℝ} (hk : 0 < k) :
    ∫ z, (‖z‖ ^ 3)⁻¹ * fderiv ℝ (bump k) z z = -(4 * Real.pi) := by
  have h1 : ∀ z : V, (‖z‖ ^ 3)⁻¹ * fderiv ℝ (bump k) z z
      = (fun r : ℝ => (r ^ 3)⁻¹ * (-k * r ^ 2 * (1 + r ^ 2) ^ (-(k / 2) - 1))) ‖z‖ := by
    intro z
    rw [(hasFDerivAt_bump k z).fderiv]
    simp only [smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul,
      nsmul_eq_mul]
    push_cast; ring
  simp only [h1]
  rw [integral_fun_norm_addHaar (volume : Measure V)
    (fun r : ℝ => (r ^ 3)⁻¹ * (-k * r ^ 2 * (1 + r ^ 2) ^ (-(k / 2) - 1)))]
  have h2 : ∫ y in Ioi (0 : ℝ), y ^ (Module.finrank ℝ V - 1) •
      ((y ^ 3)⁻¹ * (-k * y ^ 2 * (1 + y ^ 2) ^ (-(k / 2) - 1)))
      = ∫ y in Ioi (0 : ℝ), -k * y * (1 + y ^ 2) ^ (-(k / 2) - 1) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) => ?_
    simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]
    norm_num
    field_simp
  have hder : ∀ y ∈ Ici (0 : ℝ), HasDerivAt (fun y : ℝ => (1 + y ^ 2) ^ (-(k / 2)))
      (-k * y * (1 + y ^ 2) ^ (-(k / 2) - 1)) y := by
    intro y _
    have h3 : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * y) y := by
      simpa using (hasDerivAt_pow 2 y).const_add 1
    refine (h3.rpow_const (Or.inl (by positivity))).congr_deriv ?_
    ring
  have hlim : Tendsto (fun y : ℝ => (1 + y ^ 2) ^ (-(k / 2))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by positivity : 0 < k / 2)).comp
      (tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop (by norm_num)))
  have h4 := integral_Ioi_of_hasDerivAt_of_nonpos' hder (fun y (hy : 0 < y) => by
    have : 0 ≤ k * y * (1 + y ^ 2) ^ (-(k / 2) - 1) := by positivity
    linarith) hlim
  rw [h2, h4, measureReal_def, EuclideanSpace.volume_ball_fin_three]
  simp [finrank_euclideanSpace]
  rw [ENNReal.toReal_ofReal (by positivity)]
  ring

/-- The radial part of the kernel is a fundamental solution. -/
lemma integral_radial {k : ℝ} (hk : 3 < k) {u : V → ℝ} (hu : DecaysOne k u) :
    ∫ z, (‖z‖ ^ 3)⁻¹ * fderiv ℝ u z z = -(4 * Real.pi) * u 0 := by
  have hk0 : 0 < k := by linarith
  have hb := bump_decays hk0
  have d1 := hu.smooth.differentiable (by norm_num)
  have d2 := hb.smooth.differentiable (by norm_num)
  set v : V → ℝ := fun z => u z - u 0 * bump k z with hv
  have hfd : ∀ z, fderiv ℝ v z = fderiv ℝ u z - u 0 • fderiv ℝ (bump k) z := fun z =>
    ((d1 z).hasFDerivAt.sub ((d2 z).hasFDerivAt.const_mul (u 0))).fderiv
  have hvd : DecaysOne k v := by
    obtain ⟨C, hC, h1⟩ := hu.bound
    obtain ⟨C', hC', h2⟩ := hb.bound
    refine ⟨hu.smooth.sub (contDiff_const.mul hb.smooth), C + |u 0| * C', by positivity,
      fun z => ⟨?_, ?_⟩⟩
    · calc |v z| ≤ |u z| + |u 0 * bump k z| := abs_sub _ _
        _ ≤ C * (1 + ‖z‖) ^ (-k) + |u 0| * (C' * (1 + ‖z‖) ^ (-k)) := by
          rw [abs_mul]; gcongr; exacts [(h1 z).1, (h2 z).1]
        _ = _ := by ring
    · rw [hfd]
      calc _ ≤ ‖fderiv ℝ u z‖ + ‖u 0 • fderiv ℝ (bump k) z‖ := norm_sub_le _ _
        _ ≤ C * (1 + ‖z‖) ^ (-k) + |u 0| * (C' * (1 + ‖z‖) ^ (-k)) := by
          rw [norm_smul, Real.norm_eq_abs]; gcongr; exacts [(h1 z).2, (h2 z).2]
        _ = _ := by ring
  have h0 : v 0 = 0 := by simp [hv, bump]
  have h3 := integral_radial_of_zero hk hvd h0
  have h4 : ∀ z, (‖z‖ ^ 3)⁻¹ * fderiv ℝ v z z = (‖z‖ ^ 3)⁻¹ * fderiv ℝ u z z
      - u 0 * ((‖z‖ ^ 3)⁻¹ * fderiv ℝ (bump k) z z) := by
    intro z; rw [hfd]; simp; ring
  simp only [h4] at h3
  rw [integral_sub (hu.integrable_radial hk) ((hb.integrable_radial hk).const_mul _),
    integral_const_mul, integral_radial_bump hk0] at h3
  linarith

/-! ### The kernel identity -/

lemma kernel_hess_eq (u : V → ℝ) (z : V) :
    ∑ i, ∑ j, kernel z i j * hess u z i j = (8 * Real.pi)⁻¹ *
      ((‖z‖ ^ 3)⁻¹ * rotSecond u 0 1 z + (‖z‖ ^ 3)⁻¹ * rotSecond u 0 2 z
        + (‖z‖ ^ 3)⁻¹ * rotSecond u 1 2 z + 2 * ((‖z‖ ^ 3)⁻¹ * fderiv ℝ u z z)) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [kernel]
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hz1 : fderiv ℝ u z z = z 0 * fderiv ℝ u z (EuclideanSpace.single 0 1)
      + z 1 * fderiv ℝ u z (EuclideanSpace.single 1 1)
      + z 2 * fderiv ℝ u z (EuclideanSpace.single 2 1) := by
    have he : z = z 0 • (EuclideanSpace.single 0 (1 : ℝ) : V)
        + z 1 • (EuclideanSpace.single 1 (1 : ℝ) : V)
        + z 2 • (EuclideanSpace.single 2 (1 : ℝ) : V) := by
      ext l; fin_cases l <;> simp
    conv_lhs => rw [show fderiv ℝ u z z = (fderiv ℝ u z) (z 0 • (EuclideanSpace.single 0 (1 : ℝ) : V)
        + z 1 • (EuclideanSpace.single 1 (1 : ℝ) : V)
        + z 2 • (EuclideanSpace.single 2 (1 : ℝ) : V)) from by rw [← he]]
    simp only [map_add, map_smul, smul_eq_mul]
  rw [hz1]
  simp only [kernel, rotSecond, rotGen, planeProj, Fin.sum_univ_three, map_sub, map_add, map_smul,
    sub_apply, smul_apply, smul_eq_mul, hess]
  have h2 := norm_sq_fin3 z
  simp
  field_simp
  rw [h2]
  ring

/-- **The Landau kernel is a fundamental solution:** `∑ ∫ Kᵢⱼ ∂ᵢ∂ⱼu = -u(0)`. -/
theorem integral_kernel_hess {k : ℝ} (hk : 3 < k) {u : V → ℝ} (hu : Decays k u) :
    ∫ z, ∑ i, ∑ j, kernel z i j * hess u z i j = -u 0 := by
  have i1 := integrable_rotSecond hk hu 0 1
  have i2 := integrable_rotSecond hk hu 0 2
  have i3 := integrable_rotSecond hk hu 1 2
  have i4 := (hu.one.integrable_radial hk).const_mul 2
  have i12 : Integrable fun z => (‖z‖ ^ 3)⁻¹ * rotSecond u 0 1 z
      + (‖z‖ ^ 3)⁻¹ * rotSecond u 0 2 z := i1.add i2
  have i123 : Integrable fun z => (‖z‖ ^ 3)⁻¹ * rotSecond u 0 1 z
      + (‖z‖ ^ 3)⁻¹ * rotSecond u 0 2 z + (‖z‖ ^ 3)⁻¹ * rotSecond u 1 2 z := i12.add i3
  simp only [kernel_hess_eq]
  rw [integral_const_mul, integral_add i123 i4, integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_rotSecond hk hu (by decide),
    integral_rotSecond hk hu (by decide), integral_rotSecond hk hu (by decide),
    integral_radial hk hu.one]
  field_simp
  ring

end TruthMines.LandauCoulomb
