import TruthMines.BoussinesqPlaneBlowup.LabelFlowEnergy

/-!
# `L²` stability of label flows

In label variables the energy of the difference between a flow and a regular solution has no
convective flux. The pressure acts on `adj(DX) w`, which is divergence free by the Piola identity.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology

namespace TruthMines.BoussinesqPlaneBlowup

variable {S L t : ℝ} {X V A : ℝ → Plane → Plane} {ϑ : Plane → ℝ} {v : ℝ → Plane → Plane}
  {φ q : ℝ → Plane → ℝ}

namespace LabelFlow

/-- Time derivative of the energy density at a fixed label. -/
theorem density_pointwise (h : LabelFlow S X V A ϑ) (h₂ : IsRegularSolution S v φ q)
    (ht : t ∈ Ioo 0 S) (a : Plane) :
    deriv (fun s => labelFlowDensity X V ϑ v φ s a) t =
      2 * (ϑ a - φ t (X t a)) * (V t a - v t (X t a)) 1
        - 2 * ⟪V t a - v t (X t a), fderiv ℝ (v t) (X t a) (V t a - v t (X t a))⟫
        - 2 * (ϑ a - φ t (X t a)) * fderiv ℝ (φ t) (X t a) (V t a - v t (X t a))
        - 2 * (⟪ϑ a • e₂ - A t a, V t a - v t (X t a)⟫ -
            fderiv ℝ (q t) (X t a) (V t a - v t (X t a))) := by
  have htI := Ioo_subset_Icc_self ht
  have hn := Icc_mem_nhds ht.1 ht.2
  have hX := (h.deriv_X t htI a).hasDerivAt hn
  have hV := (h.deriv_V t htI a).hasDerivAt hn
  have hv := labelFlow_hasDerivAt_comp h₂.contDiffOn_u ht hX
  have hφ := labelFlow_hasDerivAt_comp h₂.contDiffOn_θ ht hX
  have hT : HasDerivAt (fun s => labelFlowDensity X V ϑ v φ s a) _ t :=
    (hV.sub hv).norm_sq.add ((hφ.const_sub (ϑ a)).pow 2)
  rw [hT.deriv]
  have m := h₂.momentum t ht (X t a)
  have s := h₂.transport t ht (X t a)
  set x := X t a with hx
  set w := V t a - v t x with hw
  have a1 : deriv (fun s => v s x) t =
      φ t x • e₂ - gradient (q t) x - fderiv ℝ (v t) x (v t x) := by rw [← m]; abel
  have b1 : deriv (fun s => φ s x) t = -fderiv ℝ (φ t) x (v t x) := by linarith
  have he : ⟪w, e₂⟫ = w 1 := by simp [e₂, EuclideanSpace.inner_single_right]
  have hg := inner_gradient (q t) x w
  have hs1 : fderiv ℝ (v t) x (V t a) = fderiv ℝ (v t) x (v t x) + fderiv ℝ (v t) x w := by
    rw [← map_add]; congr 1; rw [hw]; abel
  have hs2 : fderiv ℝ (φ t) x (V t a) = fderiv ℝ (φ t) x (v t x) + fderiv ℝ (φ t) x w := by
    rw [← map_add]; congr 1; rw [hw]; abel
  have hA : A t a - (φ t x • e₂ - gradient (q t) x - fderiv ℝ (v t) x (v t x) +
      (fderiv ℝ (v t) x (v t x) + fderiv ℝ (v t) x w)) =
      A t a - φ t x • e₂ + gradient (q t) x - fderiv ℝ (v t) x w := by abel
  have hw' : ((fun s => V s a) - fun s => v s (X s a)) t = w := rfl
  rw [hw', a1, b1, hs1, hs2, hA, real_inner_comm w (ϑ a • e₂ - A t a)]
  simp only [inner_sub_right, inner_add_right, inner_smul_right, he, hg]
  ring

/-- Growth rate of the energy density at a fixed label, up to the pressure term. -/
theorem density_rate_le (h : LabelFlow S X V A ϑ) (h₂ : IsRegularSolution S v φ q) (hL : 0 ≤ L)
    (hLv : ∀ t ∈ Ioo 0 S, ∀ x, ‖fderiv ℝ (v t) x‖ ≤ L)
    (hLφ : ∀ t ∈ Ioo 0 S, ∀ x, ‖fderiv ℝ (φ t) x‖ ≤ L) (ht : t ∈ Ioo 0 S) (a : Plane) :
    deriv (fun s => labelFlowDensity X V ϑ v φ s a) t ≤
      (2 + 3 * L) * labelFlowDensity X V ϑ v φ t a
        - 2 * (⟪ϑ a • e₂ - A t a, V t a - v t (X t a)⟫ -
            fderiv ℝ (q t) (X t a) (V t a - v t (X t a))) := by
  rw [h.density_pointwise h₂ ht a]
  have hv := hLv t ht (X t a)
  have hφ := hLφ t ht (X t a)
  unfold labelFlowDensity
  set x := X t a
  set w := V t a - v t x
  set η := ϑ a - φ t x
  have c1 : |w 1| ≤ ‖w‖ := PiLp.norm_apply_le w 1
  have c2 : |⟪w, fderiv ℝ (v t) x w⟫| ≤ L * ‖w‖ ^ 2 := by
    calc _ ≤ ‖w‖ * ‖fderiv ℝ (v t) x w‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖w‖ * (L * ‖w‖) := by
          gcongr; exact ((fderiv ℝ (v t) x).le_opNorm w).trans (by gcongr)
      _ = _ := by ring
  have c3 : |fderiv ℝ (φ t) x w| ≤ L * ‖w‖ :=
    ((fderiv ℝ (φ t) x).le_opNorm w).trans (by gcongr)
  have d1 : η * w 1 ≤ |η| * ‖w‖ := by
    calc η * w 1 ≤ |η * w 1| := le_abs_self _
      _ = |η| * |w 1| := abs_mul _ _
      _ ≤ _ := by gcongr
  have d3 : -(η * fderiv ℝ (φ t) x w) ≤ |η| * (L * ‖w‖) := by
    calc -(η * fderiv ℝ (φ t) x w) ≤ |η * fderiv ℝ (φ t) x w| := neg_le_abs _
      _ = |η| * |fderiv ℝ (φ t) x w| := abs_mul _ _
      _ ≤ _ := by gcongr
  have d : 2 * (|η| * ‖w‖) ≤ η ^ 2 + ‖w‖ ^ 2 := by nlinarith [sq_nonneg (|η| - ‖w‖), sq_abs η]
  have d' : L * (2 * (|η| * ‖w‖)) ≤ L * (η ^ 2 + ‖w‖ ^ 2) := by gcongr
  have c2' := (abs_le.mp c2).1
  nlinarith [mul_nonneg hL (sq_nonneg η), mul_nonneg hL (sq_nonneg ‖w‖), sq_nonneg η,
    sq_nonneg ‖w‖]

/-- Localized growth rate of the energy. The only flux is that of the pressure through one
annulus. -/
theorem localized_rate_le (h : LabelFlow S X V A ϑ) (h₂ : IsRegularSolution S v φ q) (hL : 0 ≤ L)
    (hLv : ∀ t ∈ Ioo 0 S, ∀ x, ‖fderiv ℝ (v t) x‖ ≤ L)
    (hLφ : ∀ t ∈ Ioo 0 S, ∀ x, ‖fderiv ℝ (φ t) x‖ ≤ L) (ht : t ∈ Ioo 0 S) {B C₀ R l Q : ℝ}
    (hB : ∀ a, ‖fderiv ℝ (X t) a‖ ≤ B) (hC₀ : 0 < C₀)
    (hcut : ∀ R : ℝ, 0 < R → ∀ x, ‖fderiv ℝ (cutoff R) x‖ ≤ C₀ / R) (hR : 0 < R) (hl : 0 < l)
    {π : Plane → ℝ} (hπ : ContDiff ℝ 1 π)
    (hπd : ∀ a b, fderiv ℝ π a b = ⟪ϑ a • e₂ - A t a, fderiv ℝ (X t) a b⟫ -
      fderiv ℝ (q t) (X t a) (fderiv ℝ (X t) a b))
    (hπi : Integrable fun a => ‖fderiv ℝ π a‖ ^ 2) (hQ : ∫ a, ‖fderiv ℝ π a‖ ^ 2 ≤ Q)
    (hei : Integrable (labelFlowDensity X V ϑ v φ t)) :
    ∫ a, cutoff R a * deriv (fun s => labelFlowDensity X V ϑ v φ s a) t ≤
      (2 + 3 * L) * (∫ a, cutoff R a * labelFlowDensity X V ϑ v φ t a) +
        2 * C₀ * (64 * l * Q + l⁻¹ * ((4 * B) ^ 2 *
          ∫ a in annulus R, labelFlowDensity X V ϑ v φ t a)) := by
  have htI := Ioo_subset_Icc_self ht
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hX2 := h.contDiff_X t htI
  have hvt := contDiff_slice h₂.contDiffOn_u ht
  have hvX : ContDiff ℝ 1 fun a => v t (X t a) := hvt.comp (hX2.of_le (by norm_num))
  set w : Plane → Plane := fun a => labelFlowAdj (fderiv ℝ (X t) a) (V t a - v t (X t a)) with hw
  have hwc : ContDiff ℝ 1 w := contDiff_labelFlowAdj hX2 ((h.contDiff_V t htI).sub hvX)
  have hdiv : ∀ a, divergence w a = 0 := fun a => by
    have h1 : w = fun a => labelFlowAdj (fderiv ℝ (X t) a) (V t a) -
        labelFlowAdj (fderiv ℝ (X t) a) (v t (X t a)) := funext fun a => labelFlowAdj_sub _ _ _
    rw [h1, divergence_sub
      ((contDiff_labelFlowAdj hX2 (h.contDiff_V t htI)).differentiable one_ne_zero)
      ((contDiff_labelFlowAdj hX2 hvX).differentiable one_ne_zero), h.divergence_adj_V ht a,
      h.divergence_adj_comp htI (hvt.differentiable one_ne_zero) (h₂.div_free t ht) a, sub_zero]
  have hπw : ∀ a, fderiv ℝ π a (w a) = ⟪ϑ a • e₂ - A t a, V t a - v t (X t a)⟫ -
      fderiv ℝ (q t) (X t a) (V t a - v t (X t a)) := fun a => by
    rw [hπd, hw]; simp only [labelFlow_apply_adj (h.area t htI a)]
  have hpt : ∀ a, deriv (fun s => labelFlowDensity X V ϑ v φ s a) t ≤
      (2 + 3 * L) * labelFlowDensity X V ϑ v φ t a - 2 * fderiv ℝ π a (w a) := fun a => by
    rw [hπw]; exact h.density_rate_le h₂ hL hLv hLφ ht a
  have hχ := contDiff_cutoff R
  have hχs := hasCompactSupport_cutoff hR
  have hec := labelFlow_continuous_slice (h.continuousOn_density h₂) htI
  have i0 := (hasDerivAt_integral_mul hχ.continuous hχs (h.contDiffOn_density h₂) ht).1
  have i1 : Integrable fun a => cutoff R a * labelFlowDensity X V ϑ v φ t a :=
    (hχ.continuous.mul hec).integrable_of_hasCompactSupport hχs.mul_right
  have i2 : Integrable fun a => cutoff R a * fderiv ℝ π a (w a) :=
    (hχ.continuous.mul ((hπ.continuous_fderiv one_ne_zero).clm_apply
      hwc.continuous)).integrable_of_hasCompactSupport hχs.mul_right
  have j1 := i1.const_mul (2 + 3 * L)
  have j2 := i2.const_mul 2
  have hstep : ∫ a, cutoff R a * deriv (fun s => labelFlowDensity X V ϑ v φ s a) t ≤
      ∫ a, ((2 + 3 * L) * (cutoff R a * labelFlowDensity X V ϑ v φ t a)
        - 2 * (cutoff R a * fderiv ℝ π a (w a))) := by
    refine integral_mono i0 (j1.sub j2) fun a => ?_
    have := mul_le_mul_of_nonneg_left (hpt a) (cutoff_nonneg R a)
    dsimp only
    linarith
  rw [integral_sub j1 j2, integral_const_mul, integral_const_mul] at hstep
  have f1 := (abs_le.mp (pressure_flux_le hπ hπi hwc hdiv hC₀ hcut hR hl)).1
  have hwle : ∀ a, ‖w a‖ ^ 2 ≤ (4 * B) ^ 2 * labelFlowDensity X V ϑ v φ t a := fun a => by
    have e1 : ‖w a‖ ≤ 4 * B * ‖V t a - v t (X t a)‖ :=
      (norm_labelFlowAdj_le _ _).trans (by gcongr; exact hB a)
    calc _ ≤ (4 * B * ‖V t a - v t (X t a)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) e1 2
      _ = (4 * B) ^ 2 * ‖V t a - v t (X t a)‖ ^ 2 := by ring
      _ ≤ _ := by
          gcongr; unfold labelFlowDensity; exact le_add_of_nonneg_right (sq_nonneg _)
  have hann : ∫ a in annulus R, ‖w a‖ ^ 2 ≤
      (4 * B) ^ 2 * ∫ a in annulus R, labelFlowDensity X V ϑ v φ t a := by
    rw [← integral_const_mul]
    have hr := (hei.const_mul ((4 * B) ^ 2)).integrableOn (s := annulus R)
    exact integral_mono_of_nonneg (Eventually.of_forall fun a => by positivity) hr
      (Eventually.of_forall hwle)
  have g1 : C₀ * (64 * l * (∫ a, ‖fderiv ℝ π a‖ ^ 2) + l⁻¹ * ∫ a in annulus R, ‖w a‖ ^ 2) ≤
      C₀ * (64 * l * Q + l⁻¹ * ((4 * B) ^ 2 *
        ∫ a in annulus R, labelFlowDensity X V ϑ v φ t a)) := by gcongr
  linarith

/-- **`L²` stability of label flows.** The energy of the difference between a label flow and a
regular solution grows at most exponentially, at a rate that depends only on the gradients of the
solution. -/
theorem stability (h : LabelFlow S X V A ϑ) (h₂ : IsRegularSolution S v φ q) (hL : 0 ≤ L)
    (hLv : ∀ t ∈ Ioo 0 S, ∀ x, ‖fderiv ℝ (v t) x‖ ≤ L)
    (hLφ : ∀ t ∈ Ioo 0 S, ∀ x, ‖fderiv ℝ (φ t) x‖ ≤ L) (ht : t ∈ Icc 0 S) :
    Integrable (fun a => ‖V t a - v t (X t a)‖ ^ 2 + (ϑ a - φ t (X t a)) ^ 2) ∧
      ∫ a, (‖V t a - v t (X t a)‖ ^ 2 + (ϑ a - φ t (X t a)) ^ 2) ≤
        Real.exp ((2 + 3 * L) * t) * ∫ a, (‖V 0 a - v 0 a‖ ^ 2 + (ϑ a - φ 0 a) ^ 2) := by
  obtain ⟨B, hB1, hB⟩ := h.exists_bound
  obtain ⟨M, hM⟩ := h.exists_density_bound h₂ hLv hLφ
  obtain ⟨Q, hQ0, hQ⟩ := h.exists_pressure_difference h₂
  obtain ⟨C₀, hC₀, hcut⟩ := exists_norm_fderiv_cutoff_le
  refine ⟨(hM t ht).1, ?_⟩
  have key := labelFlow_integral_le_exp (S := S) (K := 2 + 3 * L)
    (D := 2 * C₀ * (64 * Q + (4 * B) ^ 2)) (M := M) (by positivity) (by positivity)
    labelFlowDensity_nonneg (h.continuousOn_density h₂) (h.contDiffOn_density h₂) hM
    (fun s hs R hR l hl => ?_) ht
  · have h0 : ∀ a, labelFlowDensity X V ϑ v φ 0 a = ‖V 0 a - v 0 a‖ ^ 2 + (ϑ a - φ 0 a) ^ 2 :=
      fun a => by rw [labelFlowDensity, h.init]
    simp only [h0] at key
    exact key
  · obtain ⟨π, hπ, hπd, hπi, hπQ⟩ := hQ s hs
    have hsI := Ioo_subset_Icc_self hs
    refine (h.localized_rate_le h₂ hL hLv hLφ hs (fun a => (hB s hsI a).2.1) hC₀ hcut hR hl hπ hπd
      hπi hπQ (hM s hsI).1).trans (add_le_add le_rfl ?_)
    set m := ∫ a in annulus R, labelFlowDensity X V ϑ v φ s a with hm
    have hm0 : 0 ≤ m := integral_nonneg fun a => labelFlowDensity_nonneg s a
    have e1 : 0 ≤ (4 * B) ^ 2 * l := by positivity
    have e2 : 0 ≤ 64 * Q * (l⁻¹ * m) := by positivity
    calc _ = 2 * C₀ * (64 * l * Q + l⁻¹ * ((4 * B) ^ 2 * m)) := rfl
      _ ≤ 2 * C₀ * ((64 * Q + (4 * B) ^ 2) * (l + l⁻¹ * m)) := by
          gcongr; nlinarith
      _ = _ := by ring

end LabelFlow

end TruthMines.BoussinesqPlaneBlowup
