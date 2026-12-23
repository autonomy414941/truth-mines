import TruthMines.InhomogeneousLandauCoulomb.KernelBilinear

/-!
# Kernel identities for slowly decaying densities

`KernelBilinear` assumes decay `(1+|v|)^{-k}` with `k > 3`. Here the density only has to decay with
`k > 2`, which is what the potential needs; the test functions still decay with exponent `> 3`.
Self-similar profiles with `1/3 ≤ b < 1/2` have tails `|w|^{-1/b}`, so they need this range.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace TruthMines.LandauCoulomb

variable {k m : ℝ}

/-- A continuous function whose absolute value has a bounded Newtonian potential. -/
structure PotBdd (F : V → ℝ) : Prop where
  cont : Continuous F
  bound : ∃ M, 0 ≤ M ∧ ∀ v, Integrable (fun w => ‖v - w‖⁻¹ * |F w|) ∧
    ∫ w, ‖v - w‖⁻¹ * |F w| ≤ M

/-- The elementary splitting behind the potential bound. -/
lemma inv_mul_japanese_le (hk : 0 ≤ k) (z w : V) :
    ‖z‖⁻¹ * (1 + ‖w‖) ^ (-k) ≤ 2 ^ (k + 1) * (‖z‖⁻¹ * (1 + ‖z‖) ^ (-(k + 1)))
      + (2 * (1 + ‖z‖) ^ (-(k + 1)) + 2 * (1 + ‖w‖) ^ (-(k + 1))) := by
  have a0 : 0 ≤ 2 ^ (k + 1) * (‖z‖⁻¹ * (1 + ‖z‖) ^ (-(k + 1))) := by positivity
  have b0 : 0 ≤ (1 + ‖z‖) ^ (-(k + 1)) := by positivity
  have c0 : 0 ≤ (1 + ‖w‖) ^ (-(k + 1)) := by positivity
  rcases le_total 1 ‖z‖ with hz | hz
  · have h1 : ‖z‖⁻¹ ≤ 2 * (1 + ‖z‖)⁻¹ := by
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by linarith) (by positivity)]
      linarith
    have key : ∀ a b : ℝ, 1 ≤ a → 1 ≤ b → a⁻¹ * b ^ (-k) ≤ a ^ (-(k + 1)) + b ^ (-(k + 1)) := by
      intro a b ha hb
      have ha0 : 0 < a := by linarith
      have hb0 : 0 < b := by linarith
      have e : ∀ x : ℝ, 0 < x → x⁻¹ * x ^ (-k) = x ^ (-(k + 1)) := fun x hx => by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hx]; congr 1; ring
      rcases le_total a b with hab | hab
      · have h2 : b ^ (-k) ≤ a ^ (-k) := Real.rpow_le_rpow_of_nonpos ha0 hab (by linarith)
        calc a⁻¹ * b ^ (-k) ≤ a⁻¹ * a ^ (-k) := by gcongr
          _ = a ^ (-(k + 1)) := e a ha0
          _ ≤ _ := le_add_of_nonneg_right (by positivity)
      · calc a⁻¹ * b ^ (-k) ≤ b⁻¹ * b ^ (-k) := by gcongr
          _ = b ^ (-(k + 1)) := e b hb0
          _ ≤ _ := le_add_of_nonneg_left (by positivity)
    have h3 := key (1 + ‖z‖) (1 + ‖w‖) (by linarith) (by linarith [norm_nonneg w])
    calc ‖z‖⁻¹ * (1 + ‖w‖) ^ (-k) ≤ 2 * (1 + ‖z‖)⁻¹ * (1 + ‖w‖) ^ (-k) := by gcongr
      _ = 2 * ((1 + ‖z‖)⁻¹ * (1 + ‖w‖) ^ (-k)) := by ring
      _ ≤ 2 * ((1 + ‖z‖) ^ (-(k + 1)) + (1 + ‖w‖) ^ (-(k + 1))) := by gcongr
      _ ≤ _ := by linarith
  · have h2 : (1 + ‖w‖) ^ (-k) ≤ 1 := japanese_le_one hk w
    have h3 : (2 : ℝ) ^ (-(k + 1)) ≤ (1 + ‖z‖) ^ (-(k + 1)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    have h4 : ‖z‖⁻¹ = 2 ^ (k + 1) * (‖z‖⁻¹ * 2 ^ (-(k + 1))) := by
      rw [Real.rpow_neg (by norm_num)]; field_simp
    calc ‖z‖⁻¹ * (1 + ‖w‖) ^ (-k) ≤ ‖z‖⁻¹ * 1 := by gcongr
      _ = 2 ^ (k + 1) * (‖z‖⁻¹ * 2 ^ (-(k + 1))) := by rw [mul_one]; exact h4
      _ ≤ 2 ^ (k + 1) * (‖z‖⁻¹ * (1 + ‖z‖) ^ (-(k + 1))) := by gcongr
      _ ≤ _ := by linarith

/-- Decay with an exponent `k > 2` is enough for a bounded potential. -/
lemma Dec.potBdd (hk : 2 < k) {F : V → ℝ} (hF : Dec k F) : PotBdd F := by
  obtain ⟨C, hC, hb⟩ := hF.bound
  have hk1 : 3 < k + 1 := by linarith
  have j1 := (integrable_inv_japanese hk1).const_mul (C * 2 ^ (k + 1))
  have j2 := (integrable_japanese hk1).const_mul (2 * C)
  refine ⟨hF.cont, (∫ z : V, C * 2 ^ (k + 1) * (‖z‖⁻¹ * (1 + ‖z‖) ^ (-(k + 1))))
    + ((∫ z : V, 2 * C * (1 + ‖z‖) ^ (-(k + 1))) + ∫ z : V, 2 * C * (1 + ‖z‖) ^ (-(k + 1))),
    by positivity, fun v => ?_⟩
  have i1 : Integrable fun w => C * 2 ^ (k + 1) * (‖v - w‖⁻¹ * (1 + ‖v - w‖) ^ (-(k + 1))) :=
    j1.comp_sub_left v
  have i2 : Integrable fun w => 2 * C * (1 + ‖v - w‖) ^ (-(k + 1)) := j2.comp_sub_left v
  have hle : ∀ w, ‖v - w‖⁻¹ * |F w| ≤ C * 2 ^ (k + 1) * (‖v - w‖⁻¹ * (1 + ‖v - w‖) ^ (-(k + 1)))
      + (2 * C * (1 + ‖v - w‖) ^ (-(k + 1)) + 2 * C * (1 + ‖w‖) ^ (-(k + 1))) := by
    intro w
    calc _ ≤ ‖v - w‖⁻¹ * (C * (1 + ‖w‖) ^ (-k)) := by gcongr; exact hb w
      _ = C * (‖v - w‖⁻¹ * (1 + ‖w‖) ^ (-k)) := by ring
      _ ≤ C * _ := mul_le_mul_of_nonneg_left (inv_mul_japanese_le (by linarith) (v - w) w) hC
      _ = _ := by ring
  have hint : Integrable fun w => ‖v - w‖⁻¹ * |F w| := by
    refine (i1.add (i2.add j2)).mono' ((by fun_prop : Measurable fun w : V =>
      ‖v - w‖⁻¹).aestronglyMeasurable.mul hF.cont.abs.aestronglyMeasurable) (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hle w
  refine ⟨hint, (integral_mono hint (i1.add (i2.add j2)) hle).trans_eq ?_⟩
  refine (integral_add i1 (i2.add j2)).trans ?_
  rw [show ∫ w, ((fun w : V => 2 * C * (1 + ‖v - w‖) ^ (-(k + 1)))
    + fun w : V => 2 * C * (1 + ‖w‖) ^ (-(k + 1))) w = _ from integral_add i2 j2]
  congr 1
  · exact integral_sub_left_eq_self
      (fun z : V => C * 2 ^ (k + 1) * (‖z‖⁻¹ * (1 + ‖z‖) ^ (-(k + 1)))) volume v
  · congr 1
    exact integral_sub_left_eq_self (fun z : V => 2 * C * (1 + ‖z‖) ^ (-(k + 1))) volume v

/-- Integrability on `V × V` of `K(v-w) F(v) H(w)`, `F` integrable, `H` with bounded potential. -/
lemma PotBdd.integrable_kernel_prod {F H : V → ℝ} (hF : Continuous F) (hFi : Integrable F)
    (hH : PotBdd H) (i j : Fin 3) :
    Integrable (fun q : V × V => kernel (q.1 - q.2) i j * F q.1 * H q.2)
      ((volume : Measure V).prod volume) := by
  obtain ⟨M, hM0, hM⟩ := hH.bound
  have hmeas : Measurable fun q : V × V => kernel (q.1 - q.2) i j * F q.1 * H q.2 :=
    (((measurable_kernel i j).comp (measurable_fst.sub measurable_snd)).mul
      (hF.measurable.comp measurable_fst)).mul (hH.cont.measurable.comp measurable_snd)
  rw [integrable_prod_iff hmeas.aestronglyMeasurable]
  have hb : ∀ v w, ‖kernel (v - w) i j * F v * H w‖ ≤ |F v| * (‖v - w‖⁻¹ * |H w|) := by
    intro v w
    simp only [norm_mul, Real.norm_eq_abs]
    calc |kernel (v - w) i j| * |F v| * |H w| ≤ ‖v - w‖⁻¹ * |F v| * |H w| := by
          gcongr; exact abs_kernel_le' _ i j
      _ = _ := by ring
  have hsec : ∀ v, Integrable fun w => kernel (v - w) i j * F v * H w := fun v =>
    ((hM v).1.const_mul |F v|).mono' (hmeas.comp measurable_prodMk_left).aestronglyMeasurable
      (ae_of_all _ (hb v))
  refine ⟨ae_of_all _ hsec, (hFi.abs.const_mul M).mono'
    (hmeas.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
    (ae_of_all _ fun v => ?_)⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  calc ∫ w, ‖kernel (v - w) i j * F v * H w‖ ≤ ∫ w, |F v| * (‖v - w‖⁻¹ * |H w|) :=
        integral_mono (hsec v).norm ((hM v).1.const_mul _) (hb v)
    _ = |F v| * ∫ w, ‖v - w‖⁻¹ * |H w| := integral_const_mul _ _
    _ ≤ |F v| * M := by gcongr; exact (hM v).2
    _ = _ := mul_comm _ _

lemma PotBdd.integrable_diffusion_mul {h F : V → ℝ} (hh : PotBdd h) (hF : Continuous F)
    (hFi : Integrable F) (i j : Fin 3) : Integrable fun v => diffusion h v i j * F v := by
  refine (hh.integrable_kernel_prod hF hFi i j).integral_prod_left.congr (ae_of_all _ fun v => ?_)
  simp only [diffusion]
  rw [← integral_mul_const]
  exact integral_congr_ae (ae_of_all _ fun w => by ring)

/-- `∫ A[h] : D²G = -∫ h G` for `h` with bounded potential. -/
lemma PotBdd.integral_diffusion_hess (hm : 3 < m) {h G : V → ℝ} (hh : PotBdd h)
    (hG : Decays m G) :
    ∑ i, ∑ j, ∫ v, diffusion h v i j * hess G v i j = -∫ w, h w * G w := by
  have hp := fun i j => hh.integrable_kernel_prod (hG.dec_hess i j).cont
    ((hG.dec_hess i j).integrable hm) i j
  have h1 : ∀ i j, ∫ v, diffusion h v i j * hess G v i j
      = ∫ w, h w * ∫ v, kernel (v - w) i j * hess G v i j := by
    intro i j
    calc _ = ∫ v, ∫ w, kernel (v - w) i j * hess G v i j * h w := by
          refine integral_congr_ae (ae_of_all _ fun v => ?_)
          simp only [diffusion]
          rw [← integral_mul_const]
          exact integral_congr_ae (ae_of_all _ fun w => by ring)
      _ = ∫ w, ∫ v, kernel (v - w) i j * hess G v i j * h w := integral_integral_swap (hp i j)
      _ = _ := by
          refine integral_congr_ae (ae_of_all _ fun w => ?_)
          simp only
          rw [integral_mul_const, mul_comm]
  have hI : ∀ i j, Integrable fun w => h w * ∫ v, kernel (v - w) i j * hess G v i j := by
    intro i j
    refine (hp i j).integral_prod_right.congr (ae_of_all _ fun w => ?_)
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
  rw [integral_kernel_hess_translate hm hG w]
  ring

/-- `∫ g² ≤ ∫ A[h] : D` for `D = ∇g ⊗ ∇g / h` and `h` with bounded potential. -/
theorem PotBdd.integral_sq_le_diffusion (hm : 3 < m) {h g : V → ℝ} (hpos : ∀ v, 0 < h v)
    (hh : PotBdd h) (hg : Decays m g) {D : Fin 3 → Fin 3 → V → ℝ} (hD : ∀ i j, Dec m (D i j))
    (hDg : ∀ i j v, D i j v = partialD g v i * partialD g v j / h v) :
    ∫ v, g v ^ 2 ≤ ∑ i, ∑ j, ∫ v, diffusion h v i j * D i j v := by
  set π2 := (volume : Measure V).prod (volume : Measure V)
  let T1 : Fin 3 → Fin 3 → V × V → ℝ := fun i j q => kernel (q.1 - q.2) i j * D i j q.1 * h q.2
  let T3 : Fin 3 → Fin 3 → V × V → ℝ := fun i j q =>
    kernel (q.1 - q.2) i j * partialD g q.1 i * partialD g q.2 j
  have i1 : ∀ i j, Integrable (T1 i j) π2 := fun i j =>
    hh.integrable_kernel_prod (hD i j).cont ((hD i j).integrable hm) i j
  have i2 : ∀ i j, Integrable (fun q => T1 i j q.swap) π2 := fun i j => (i1 i j).swap
  have i3 : ∀ i j, Integrable (T3 i j) π2 := fun i j =>
    LandauCoulomb.integrable_kernel_prod hm (hg.dec_partial i) (hg.dec_partial j) i j
  have hpt : ∀ q, 0 ≤ ∑ i, ∑ j, (T1 i j q + T1 i j q.swap - T3 i j q - T3 j i q) := by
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
    have e : kernel (q.2 - q.1) i j = kernel (q.1 - q.2) i j := by rw [← neg_sub, kernel_neg]
    simp only [T1, T3, hDg, Prod.fst_swap, Prod.snd_swap, e, kernel_symm _ j i]
    field_simp
    ring
  have h3 : ∀ i j, ∫ q, (T1 i j q + T1 i j q.swap - T3 i j q - T3 j i q) ∂π2
      = 2 * (∫ v, diffusion h v i j * D i j v) - ∫ q, T3 i j q ∂π2 - ∫ q, T3 j i q ∂π2 := by
    intro i j
    have e1 : ∫ q, T1 i j q ∂π2 = ∫ v, diffusion h v i j * D i j v := by
      rw [integral_prod _ (i1 i j)]
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      simp only [T1, diffusion]
      rw [← integral_mul_const]
      exact integral_congr_ae (ae_of_all _ fun w => by ring)
    have e2 : ∫ q, T1 i j q.swap ∂π2 = ∫ v, diffusion h v i j * D i j v := by
      rw [← e1]; exact integral_prod_swap (T1 i j)
    have s12 : Integrable (fun q => T1 i j q + T1 i j q.swap) π2 := (i1 i j).add (i2 i j)
    have s123 : Integrable (fun q => T1 i j q + T1 i j q.swap - T3 i j q) π2 := s12.sub (i3 i j)
    rw [integral_sub s123 (i3 j i), integral_sub s12 (i3 i j), integral_add (i1 i j) (i2 i j),
      e1, e2]
    ring
  have hall : ∀ i j, Integrable (fun q => T1 i j q + T1 i j q.swap - T3 i j q - T3 j i q) π2 :=
    fun i j => (((i1 i j).add (i2 i j)).sub (i3 i j)).sub (i3 j i)
  have h4 : 0 ≤ ∫ q, ∑ i, ∑ j, (T1 i j q + T1 i j q.swap - T3 i j q - T3 j i q) ∂π2 :=
    integral_nonneg hpt
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hall i j,
    Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hall i j] at h4
  simp only [h3, Finset.sum_sub_distrib, ← Finset.mul_sum] at h4
  have h5 : ∑ i, ∑ j, ∫ q, T3 j i q ∂π2 = ∑ i, ∑ j, ∫ q, T3 i j q ∂π2 := Finset.sum_comm
  have h6 : ∑ i, ∑ j, ∫ q, T3 i j q ∂π2 = ∫ v, g v ^ 2 := integral_kernel_partial hm hg
  rw [h5, h6] at h4
  linarith

end TruthMines.LandauCoulomb
