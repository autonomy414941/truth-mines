import TruthMines.BoussinesqPlaneBlowup.LabelFlowAverage
import TruthMines.BoussinesqPlaneBlowup.LabelFlowInjective
import TruthMines.BoussinesqPlaneBlowup.LabelFlowRegularity

/-!
# Energy density and pressure difference between a label flow and a regular solution

The difference is measured in label variables. The bounds use that Lipschitz functions change little
along the flow, and that composition with the flow does not increase integrals.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology

namespace TruthMines.BoussinesqPlaneBlowup

section Slices

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → Plane → F} {S L t : ℝ}

/-- Chain rule along a moving point. -/
theorem labelFlow_hasDerivAt_comp (hf : ContDiffOn ℝ 1 (Function.uncurry f) (Ioo 0 S ×ˢ univ))
    (ht : t ∈ Ioo 0 S) {x : ℝ → Plane} {x' : Plane} (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s => f s (x s))
      (deriv (fun s => f s (x t)) t + fderiv ℝ (f t) (x t) x') t := by
  set D := fderiv ℝ (Function.uncurry f) (t, x t) with hD
  have hd : HasFDerivAt (Function.uncurry f) D (t, x t) :=
    (differentiableAt_uncurry hf ht (x t)).hasFDerivAt
  have h1 : HasDerivAt (fun s => f s (x s)) (D (1, x')) t :=
    HasFDerivAt.comp_hasDerivAt (f := fun s => (s, x s)) t hd ((hasDerivAt_id' t).prodMk hx)
  have h2 : deriv (fun s => f s (x t)) t = D (1, 0) := (hasDerivAt_slice hf ht (x t)).deriv
  have h3 : fderiv ℝ (f t) (x t) x' = D (0, x') := by
    have h4 : HasFDerivAt (f t) (D.comp (ContinuousLinearMap.inr ℝ ℝ Plane)) (x t) :=
      hd.comp (x t) (hasFDerivAt_prodMk_right t (x t))
    rw [h4.fderiv]; simp
  rw [h2, h3, ← map_add]
  simpa using h1

omit [NormedSpace ℝ F] in
theorem labelFlow_continuous_slice (hc : ContinuousOn (Function.uncurry f) (Icc 0 S ×ˢ univ))
    (ht : t ∈ Icc 0 S) : Continuous (f t) :=
  hc.comp_continuous (Continuous.prodMk_right t) fun a => ⟨ht, mem_univ a⟩

/-- A gradient bound inside the time interval gives a Lipschitz bound up to its ends. -/
theorem labelFlow_norm_sub_le_mul (hS : 0 < S)
    (hc : ContinuousOn (Function.uncurry f) (Icc 0 S ×ˢ univ))
    (hd : ContDiffOn ℝ 1 (Function.uncurry f) (Ioo 0 S ×ˢ univ))
    (hL : ∀ t ∈ Ioo 0 S, ∀ x, ‖fderiv ℝ (f t) x‖ ≤ L) (ht : t ∈ Icc 0 S) (x y : Plane) :
    ‖f t x - f t y‖ ≤ L * ‖x - y‖ := by
  have hx : ∀ x, ContinuousWithinAt (fun s => f s x) (Ioo 0 S) t := fun x =>
    ((hc.comp (continuousOn_id.prodMk continuousOn_const) fun s hs => ⟨hs, mem_univ x⟩) t ht).mono
      Ioo_subset_Icc_self
  refine ContinuousWithinAt.closure_le (s := Ioo 0 S) (by rwa [closure_Ioo hS.ne])
    ((hx x).sub (hx y)).norm continuousWithinAt_const fun s hs => ?_
  exact Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun z _ => (contDiff_slice hd hs).differentiable one_ne_zero z) (fun z _ => hL s hs z)
    convex_univ (mem_univ y) (mem_univ x)

end Slices

variable {S L t : ℝ} {X V A : ℝ → Plane → Plane} {ϑ : Plane → ℝ} {v : ℝ → Plane → Plane}
  {φ q : ℝ → Plane → ℝ}

theorem contDiff_labelFlowAdj {Y u : Plane → Plane} (hY : ContDiff ℝ 2 Y) (hu : ContDiff ℝ 1 u) :
    ContDiff ℝ 1 fun a => labelFlowAdj (fderiv ℝ Y a) (u a) := by
  have hD : ContDiff ℝ 1 (fderiv ℝ Y) := hY.fderiv_right (by norm_num)
  have h1 : ∀ (e : Plane) (i : Fin 2), ContDiff ℝ 1 fun a => fderiv ℝ Y a e i := fun e i =>
    contDiff_euclidean.mp (hD.clm_apply contDiff_const) i
  have h2 : ∀ i : Fin 2, ContDiff ℝ 1 fun a => u a i := fun i => contDiff_euclidean.mp hu i
  exact ((((h1 _ 1).mul (h2 0)).sub ((h1 _ 0).mul (h2 1))).smul contDiff_const).add
    ((((h1 _ 0).mul (h2 1)).sub ((h1 _ 1).mul (h2 0))).smul contDiff_const)

theorem labelFlowAdj_sub (M : Plane →L[ℝ] Plane) (x y : Plane) :
    labelFlowAdj M (x - y) = labelFlowAdj M x - labelFlowAdj M y := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, PiLp.sub_apply, labelFlowAdj_zero]; ring
  · simp only [Fin.mk_one, PiLp.sub_apply, labelFlowAdj_one]; ring

/-- Energy density of the difference of a label flow and a solution, in label variables. -/
noncomputable def labelFlowDensity (X V : ℝ → Plane → Plane) (ϑ : Plane → ℝ)
    (v : ℝ → Plane → Plane) (φ : ℝ → Plane → ℝ) (t : ℝ) (a : Plane) : ℝ :=
  ‖V t a - v t (X t a)‖ ^ 2 + (ϑ a - φ t (X t a)) ^ 2

theorem labelFlowDensity_nonneg (t : ℝ) (a : Plane) : 0 ≤ labelFlowDensity X V ϑ v φ t a := by
  unfold labelFlowDensity; positivity

namespace LabelFlow

theorem continuousOn_comp (h : LabelFlow S X V A ϑ) {F : Type*} [TopologicalSpace F]
    {f : ℝ → Plane → F} (hf : ContinuousOn (Function.uncurry f) (Icc 0 S ×ˢ univ)) :
    ContinuousOn (Function.uncurry fun t a => f t (X t a)) (Icc 0 S ×ˢ univ) :=
  hf.comp (continuousOn_fst.prodMk h.continuousOn_X) fun _ hp => ⟨hp.1, mem_univ _⟩

theorem contDiffOn_comp (h : LabelFlow S X V A ϑ) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ → Plane → F}
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (Ioo 0 S ×ˢ univ)) :
    ContDiffOn ℝ 1 (Function.uncurry fun t a => f t (X t a)) (Ioo 0 S ×ˢ univ) :=
  hf.comp (contDiffOn_fst.prodMk h.contDiffOn_X) fun _ hp => ⟨hp.1, mem_univ _⟩

theorem continuousOn_density (h : LabelFlow S X V A ϑ) (h₂ : IsRegularSolution S v φ q) :
    ContinuousOn (Function.uncurry (labelFlowDensity X V ϑ v φ)) (Icc 0 S ×ˢ univ) :=
  ((h.continuousOn_V.sub (h.continuousOn_comp h₂.continuousOn_u)).norm.pow 2).add
    (((h.contDiff_ϑ.continuous.comp continuous_snd).continuousOn.sub
      (h.continuousOn_comp h₂.continuousOn_θ)).pow 2)

theorem contDiffOn_density (h : LabelFlow S X V A ϑ) (h₂ : IsRegularSolution S v φ q) :
    ContDiffOn ℝ 1 (Function.uncurry (labelFlowDensity X V ϑ v φ)) (Ioo 0 S ×ˢ univ) :=
  ((h.contDiffOn_V.sub (h.contDiffOn_comp h₂.contDiffOn_u)).norm_sq ℝ).add
    (((h.contDiff_ϑ.comp contDiff_snd).contDiffOn.sub (h.contDiffOn_comp h₂.contDiffOn_θ)).pow 2)

/-- Lipschitz functions change little along the flow. -/
theorem norm_comp_sub_le (h : LabelFlow S X V A ϑ) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ → Plane → F}
    (hc : ContinuousOn (Function.uncurry f) (Icc 0 S ×ˢ univ))
    (hd : ContDiffOn ℝ 1 (Function.uncurry f) (Ioo 0 S ×ˢ univ))
    (hL : ∀ t ∈ Ioo 0 S, ∀ x, ‖fderiv ℝ (f t) x‖ ≤ L) (ht : t ∈ Icc 0 S) (a : Plane) :
    ‖f t (X t a) - f t a‖ ≤ L * ‖X t a - a‖ := by
  rcases ht.1.eq_or_lt with rfl | h0
  · simp [h.init]
  · exact labelFlow_norm_sub_le_mul (h0.trans_le ht.2) hc hd hL ht _ _

/-- Pointwise bound of the energy density by square integrable quantities. -/
theorem density_le (h : LabelFlow S X V A ϑ) (h₂ : IsRegularSolution S v φ q)
    (hLv : ∀ t ∈ Ioo 0 S, ∀ x, ‖fderiv ℝ (v t) x‖ ≤ L)
    (hLφ : ∀ t ∈ Ioo 0 S, ∀ x, ‖fderiv ℝ (φ t) x‖ ≤ L) (ht : t ∈ Icc 0 S) (a : Plane) :
    labelFlowDensity X V ϑ v φ t a ≤ 3 * ‖V t a‖ ^ 2 + 3 * ‖v t a‖ ^ 2 +
      (3 * ϑ a ^ 2 + 3 * φ t a ^ 2) + 6 * L ^ 2 * ‖X t a - a‖ ^ 2 := by
  have c1 := h.norm_comp_sub_le h₂.continuousOn_u h₂.contDiffOn_u hLv ht a
  have c2 := h.norm_comp_sub_le h₂.continuousOn_θ h₂.contDiffOn_θ hLφ ht a
  set z := L * ‖X t a - a‖ with hz
  have hz2 : 6 * L ^ 2 * ‖X t a - a‖ ^ 2 = 6 * z ^ 2 := by rw [hz]; ring
  have d1 : ‖V t a - v t (X t a)‖ ≤ ‖V t a‖ + ‖v t a‖ + z := by
    have e1 : V t a - v t (X t a) = V t a - v t a - (v t (X t a) - v t a) := by abel
    rw [e1]
    exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) c1)
  have d2 : |ϑ a - φ t (X t a)| ≤ |ϑ a| + |φ t a| + z := by
    have e1 : ϑ a - φ t (X t a) = ϑ a - φ t a - (φ t (X t a) - φ t a) := by ring
    rw [e1]
    exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) c2)
  have d3 : ∀ x y w u : ℝ, 0 ≤ x → x ≤ y + w + u → x ^ 2 ≤ 3 * y ^ 2 + 3 * w ^ 2 + 3 * u ^ 2 :=
    fun x y w u hx hle => (pow_le_pow_left₀ hx hle 2).trans (by
      nlinarith [sq_nonneg (y - w), sq_nonneg (y - u), sq_nonneg (w - u)])
  have f1 := d3 _ _ _ _ (norm_nonneg _) d1
  have f2 := d3 _ _ _ _ (abs_nonneg _) d2
  simp only [sq_abs] at f2
  unfold labelFlowDensity
  rw [hz2]; linarith

/-- The energy of the difference is finite, uniformly in time. -/
theorem exists_density_bound (h : LabelFlow S X V A ϑ) (h₂ : IsRegularSolution S v φ q)
    (hLv : ∀ t ∈ Ioo 0 S, ∀ x, ‖fderiv ℝ (v t) x‖ ≤ L)
    (hLφ : ∀ t ∈ Ioo 0 S, ∀ x, ‖fderiv ℝ (φ t) x‖ ≤ L) :
    ∃ M : ℝ, ∀ t ∈ Icc 0 S, Integrable (labelFlowDensity X V ϑ v φ t) ∧
      ∫ a, labelFlowDensity X V ϑ v φ t a ≤ M := by
  obtain ⟨C, hC⟩ := h.energy
  obtain ⟨C', hC'⟩ := h₂.energy
  refine ⟨3 * C + 3 * C' + (3 * (∫ a, ϑ a ^ 2) + 3 * C') + 6 * L ^ 2 * C, fun t ht => ?_⟩
  obtain ⟨a1, a2, -, a4, a5, -⟩ := hC t ht
  obtain ⟨b1, b2, b3, b4⟩ := hC' t ht
  have i1 : Integrable fun a => 3 * ‖V t a‖ ^ 2 + 3 * ‖v t a‖ ^ 2 :=
    (a2.const_mul 3).add (b1.const_mul 3)
  have i2 : Integrable fun a => 3 * ϑ a ^ 2 + 3 * φ t a ^ 2 :=
    (h.integrable_ϑ.const_mul 3).add (b2.const_mul 3)
  have i3 : Integrable fun a => 6 * L ^ 2 * ‖X t a - a‖ ^ 2 := a1.const_mul _
  have i12 : Integrable fun a => 3 * ‖V t a‖ ^ 2 + 3 * ‖v t a‖ ^ 2 +
      (3 * ϑ a ^ 2 + 3 * φ t a ^ 2) := i1.add i2
  have hg : Integrable fun a => 3 * ‖V t a‖ ^ 2 + 3 * ‖v t a‖ ^ 2 +
      (3 * ϑ a ^ 2 + 3 * φ t a ^ 2) + 6 * L ^ 2 * ‖X t a - a‖ ^ 2 := i12.add i3
  have hcont := labelFlow_continuous_slice (h.continuousOn_density h₂) ht
  have hle := fun a => h.density_le h₂ hLv hLφ ht a
  have hint : Integrable (labelFlowDensity X V ϑ v φ t) :=
    hg.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun a => by
      rw [Real.norm_of_nonneg (labelFlowDensity_nonneg t a)]; exact hle a)
  refine ⟨hint, (integral_mono hint hg hle).trans ?_⟩
  rw [integral_add i12 i3, integral_add i1 i2, integral_add (a2.const_mul 3) (b1.const_mul 3),
    integral_add (h.integrable_ϑ.const_mul 3) (b2.const_mul 3)]
  simp only [integral_const_mul]
  have := mul_le_mul_of_nonneg_left a4 (show 0 ≤ 6 * L ^ 2 by positivity)
  linarith

/-- The difference of the two pressures, in label variables, has a square integrable gradient. -/
theorem exists_pressure_difference (h : LabelFlow S X V A ϑ) (h₂ : IsRegularSolution S v φ q) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ t ∈ Ioo 0 S, ∃ π : Plane → ℝ, ContDiff ℝ 1 π ∧
      (∀ a b, fderiv ℝ π a b = ⟪ϑ a • e₂ - A t a, fderiv ℝ (X t) a b⟫ -
        fderiv ℝ (q t) (X t a) (fderiv ℝ (X t) a b)) ∧
      Integrable (fun a => ‖fderiv ℝ π a‖ ^ 2) ∧ ∫ a, ‖fderiv ℝ π a‖ ^ 2 ≤ Q := by
  obtain ⟨B, hB1, hB⟩ := h.exists_bound
  have hB0 : 0 ≤ B := by linarith
  obtain ⟨C, hC⟩ := h.energy
  obtain ⟨C', hC'⟩ := h₂.pressure
  refine ⟨|3 * B ^ 2 * ((∫ a, ϑ a ^ 2) + C + C')|, abs_nonneg _, fun t ht => ?_⟩
  have htI := Ioo_subset_Icc_self ht
  obtain ⟨P, hP, hPd⟩ := h.exists_pressure htI
  have hX := h.contDiff_X t htI
  have hq := h₂.contDiff_p t ht
  have hqX : ContDiff ℝ 1 fun a => q t (X t a) := hq.comp (hX.of_le (by norm_num))
  have hπ : ContDiff ℝ 1 fun a => P a - q t (X t a) := hP.sub hqX
  have hd : ∀ a b, fderiv ℝ (fun a => P a - q t (X t a)) a b =
      ⟪ϑ a • e₂ - A t a, fderiv ℝ (X t) a b⟫ -
        fderiv ℝ (q t) (X t a) (fderiv ℝ (X t) a b) := by
    intro a b
    have h1 : HasFDerivAt (fun a => P a - q t (X t a))
        (fderiv ℝ P a - (fderiv ℝ (q t) (X t a)).comp (fderiv ℝ (X t) a)) a :=
      (hP.differentiable one_ne_zero a).hasFDerivAt.sub
        ((hq.differentiable one_ne_zero (X t a)).hasFDerivAt.comp a
          (hX.differentiable two_ne_zero a).hasFDerivAt)
    rw [h1.fderiv, sub_apply, ContinuousLinearMap.comp_apply, hPd]
  obtain ⟨-, -, a3, -, -, a6⟩ := hC t htI
  obtain ⟨b1, b2⟩ := hC' t ht
  have i1 : Integrable fun a => ϑ a ^ 2 + ‖A t a‖ ^ 2 := h.integrable_ϑ.add a3
  have i2 : Integrable fun a => ‖fderiv ℝ (q t) (X t a)‖ ^ 2 := h.integrable_comp htI b1
  have i3 : Integrable fun a => ϑ a ^ 2 + ‖A t a‖ ^ 2 + ‖fderiv ℝ (q t) (X t a)‖ ^ 2 := i1.add i2
  have hg := i3.const_mul (3 * B ^ 2)
  have he : ‖e₂‖ = 1 := by simp [e₂]
  have hle : ∀ a, ‖fderiv ℝ (fun a => P a - q t (X t a)) a‖ ^ 2 ≤
      3 * B ^ 2 * (ϑ a ^ 2 + ‖A t a‖ ^ 2 + ‖fderiv ℝ (q t) (X t a)‖ ^ 2) := by
    intro a
    have h1 : ‖fderiv ℝ (fun a => P a - q t (X t a)) a‖ ≤
        (|ϑ a| + ‖A t a‖ + ‖fderiv ℝ (q t) (X t a)‖) * B := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b => ?_
      rw [hd]
      have h2 : ‖fderiv ℝ (X t) a b‖ ≤ B * ‖b‖ :=
        ((fderiv ℝ (X t) a).le_opNorm b).trans (by gcongr; exact (hB t htI a).2.1)
      have h3 : ‖ϑ a • e₂ - A t a‖ ≤ |ϑ a| + ‖A t a‖ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, he, mul_one, Real.norm_eq_abs]
      calc _ ≤ ‖⟪ϑ a • e₂ - A t a, fderiv ℝ (X t) a b⟫‖ +
            ‖fderiv ℝ (q t) (X t a) (fderiv ℝ (X t) a b)‖ := norm_sub_le _ _
        _ ≤ (|ϑ a| + ‖A t a‖) * (B * ‖b‖) + ‖fderiv ℝ (q t) (X t a)‖ * (B * ‖b‖) := by
            refine add_le_add ((norm_inner_le_norm _ _).trans (by gcongr)) ?_
            exact ((fderiv ℝ (q t) (X t a)).le_opNorm _).trans (by gcongr)
        _ = _ := by ring
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
    rw [mul_pow, mul_comm, mul_comm 3, mul_assoc]
    gcongr
    rw [← sq_abs (ϑ a)]
    nlinarith [sq_nonneg (|ϑ a| - ‖A t a‖), sq_nonneg (|ϑ a| - ‖fderiv ℝ (q t) (X t a)‖),
      sq_nonneg (‖A t a‖ - ‖fderiv ℝ (q t) (X t a)‖)]
  have hint : Integrable fun a => ‖fderiv ℝ (fun a => P a - q t (X t a)) a‖ ^ 2 :=
    hg.mono' ((hπ.continuous_fderiv one_ne_zero).norm.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun a => by
        rw [Real.norm_of_nonneg (by positivity)]; exact hle a)
  refine ⟨_, hπ, hd, hint, (integral_mono hint hg hle).trans (le_trans ?_ (le_abs_self _))⟩
  rw [integral_const_mul, integral_add i1 i2, integral_add h.integrable_ϑ a3]
  have h5 := (h.integral_comp_le htI b1 fun x => by positivity).trans b2
  gcongr

end LabelFlow

end TruthMines.BoussinesqPlaneBlowup
