import TruthMines.BoussinesqPlaneBlowup.Definitions
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The energy identity for the difference of two Boussinesq solutions
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped RealInnerProductSpace Topology

namespace TruthMines.BoussinesqPlaneBlowup

section Slices

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → Plane → F} {τ t : ℝ}

theorem differentiableAt_uncurry (hf : ContDiffOn ℝ 1 (Function.uncurry f) (Ioo 0 τ ×ˢ univ))
    (ht : t ∈ Ioo 0 τ) (x : Plane) : DifferentiableAt ℝ (Function.uncurry f) (t, x) :=
  (hf.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)).differentiableAt
    one_ne_zero

theorem contDiff_slice (hf : ContDiffOn ℝ 1 (Function.uncurry f) (Ioo 0 τ ×ˢ univ))
    (ht : t ∈ Ioo 0 τ) : ContDiff ℝ 1 (f t) :=
  hf.comp_contDiff (contDiff_prodMk_right t) fun x => ⟨ht, mem_univ x⟩

theorem hasDerivAt_slice (hf : ContDiffOn ℝ 1 (Function.uncurry f) (Ioo 0 τ ×ˢ univ))
    (ht : t ∈ Ioo 0 τ) (x : Plane) :
    HasDerivAt (fun s => f s x) (fderiv ℝ (Function.uncurry f) (t, x) (1, 0)) t := by
  have h := ((differentiableAt_uncurry hf ht x).hasFDerivAt.comp t
    (hasFDerivAt_prodMk_left t x)).hasDerivAt
  simpa [Function.comp_def, Function.uncurry] using h

end Slices

/-- Differentiation in time of a localized integral. -/
theorem hasDerivAt_integral_mul {χ : Plane → ℝ} (hχ : Continuous χ) (hχs : HasCompactSupport χ)
    {e : ℝ → Plane → ℝ} {τ t : ℝ}
    (he : ContDiffOn ℝ 1 (Function.uncurry e) (Ioo 0 τ ×ˢ univ)) (ht : t ∈ Ioo 0 τ) :
    Integrable (fun x => χ x * deriv (fun s => e s x) t) ∧
      HasDerivAt (fun s => ∫ x, χ x * e s x) (∫ x, χ x * deriv (fun s => e s x) t) t := by
  have hopen : IsOpen (Ioo 0 τ ×ˢ (univ : Set Plane)) := isOpen_Ioo.prod isOpen_univ
  set D : ℝ → Plane → ℝ := fun s x => fderiv ℝ (Function.uncurry e) (s, x) (1, 0) with hD
  have hDc : ContinuousOn (Function.uncurry D) (Ioo 0 τ ×ˢ univ) :=
    (he.continuousOn_fderiv_of_isOpen hopen le_rfl).clm_apply continuousOn_const
  set J : Set ℝ := Icc (t / 2) ((t + τ) / 2) with hJ
  have hJsub : J ⊆ Ioo 0 τ := fun s hs => ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
  have hJn : J ∈ 𝓝 t := Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod hχs).exists_bound_of_continuousOn
    (hDc.mono (prod_mono hJsub (subset_univ (tsupport χ))))
  have hslice : ∀ s ∈ Ioo 0 τ, Continuous (e s) := fun s hs => (contDiff_slice he hs).continuous
  have hDslice : ∀ s ∈ Ioo 0 τ, Continuous (D s) := fun s hs =>
    hDc.comp_continuous (Continuous.prodMk_right s) fun x => ⟨hs, mem_univ x⟩
  have hder : ∀ s ∈ Ioo 0 τ, ∀ x, HasDerivAt (fun s => χ x * e s x) (χ x * D s x) s :=
    fun s hs x => (hasDerivAt_slice he hs x).const_mul _
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure Plane))
    (F := fun s x => χ x * e s x) (F' := fun s x => χ x * D s x) (x₀ := t) (s := J)
    (bound := fun x => ‖χ x‖ * M) hJn
    (Filter.eventually_of_mem hJn fun s hs =>
      (hχ.mul (hslice s (hJsub hs))).aestronglyMeasurable)
    ((hχ.mul (hslice t ht)).integrable_of_hasCompactSupport hχs.mul_right)
    (hχ.mul (hDslice t ht)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x s hs => by
      rw [norm_mul]
      by_cases hx : x ∈ tsupport χ
      · exact mul_le_mul_of_nonneg_left (hM (s, x) ⟨hs, hx⟩) (norm_nonneg _)
      · simp [image_eq_zero_of_notMem_tsupport hx])
    ((hχ.norm.mul continuous_const).integrable_of_hasCompactSupport hχs.norm.mul_right)
    (Filter.Eventually.of_forall fun x s hs => hder s (hJsub hs) x)
  have hrw : ∀ x, deriv (fun s => e s x) t = D t x := fun x => (hasDerivAt_slice he ht x).deriv
  simpa only [hrw] using key

/-- The energy density of the difference of two solutions. -/
noncomputable def energyDensity (u v : ℝ → Plane → Plane) (θ φ : ℝ → Plane → ℝ) (t : ℝ)
    (x : Plane) : ℝ := ‖u t x - v t x‖ ^ 2 + (θ t x - φ t x) ^ 2

theorem inner_gradient (f : Plane → ℝ) (x w : Plane) : ⟪w, gradient f x⟫ = fderiv ℝ f x w := by
  rw [real_inner_comm]; exact InnerProductSpace.toDual_symm_apply

variable {τ t : ℝ} {u v f : ℝ → Plane → Plane} {θ p φ q g : ℝ → Plane → ℝ}

theorem contDiffOn_energyDensity (h₁ : IsApproximateSolution τ u θ p f g)
    (h₂ : IsRegularSolution τ v φ q) :
    ContDiffOn ℝ 1 (Function.uncurry (energyDensity u v θ φ)) (Ioo 0 τ ×ˢ univ) :=
  ((h₁.contDiffOn_u.sub h₂.contDiffOn_u).norm_sq ℝ).add
    ((h₁.contDiffOn_θ.sub h₂.contDiffOn_θ).pow 2)

/-- Material derivative of the energy density along the first velocity. -/
theorem energy_pointwise (h₁ : IsApproximateSolution τ u θ p f g) (h₂ : IsRegularSolution τ v φ q)
    (ht : t ∈ Ioo 0 τ) (x : Plane) :
    deriv (fun s => energyDensity u v θ φ s x) t +
        fderiv ℝ (energyDensity u v θ φ t) x (u t x) =
      2 * (θ t x - φ t x) * (u t x - v t x) 1
        - 2 * ⟪u t x - v t x, fderiv ℝ (v t) x (u t x - v t x)⟫
        - 2 * (θ t x - φ t x) * fderiv ℝ (φ t) x (u t x - v t x)
        - 2 * (fderiv ℝ (p t) x (u t x - v t x) - fderiv ℝ (q t) x (u t x - v t x))
        + 2 * (⟪u t x - v t x, f t x⟫ + (θ t x - φ t x) * g t x) := by
  have hu := (hasDerivAt_slice h₁.contDiffOn_u ht x).differentiableAt.hasDerivAt
  have hv := (hasDerivAt_slice h₂.contDiffOn_u ht x).differentiableAt.hasDerivAt
  have hθ := (hasDerivAt_slice h₁.contDiffOn_θ ht x).differentiableAt.hasDerivAt
  have hφ := (hasDerivAt_slice h₂.contDiffOn_θ ht x).differentiableAt.hasDerivAt
  have hu' := ((contDiff_slice h₁.contDiffOn_u ht).differentiable one_ne_zero x).hasFDerivAt
  have hv' := ((contDiff_slice h₂.contDiffOn_u ht).differentiable one_ne_zero x).hasFDerivAt
  have hθ' := ((contDiff_slice h₁.contDiffOn_θ ht).differentiable one_ne_zero x).hasFDerivAt
  have hφ' := ((contDiff_slice h₂.contDiffOn_θ ht).differentiable one_ne_zero x).hasFDerivAt
  have hT : deriv (fun s => energyDensity u v θ φ s x) t =
      2 * ⟪u t x - v t x, deriv (fun s => u s x) t - deriv (fun s => v s x) t⟫ +
        2 * (θ t x - φ t x) * (deriv (fun s => θ s x) t - deriv (fun s => φ s x) t) := by
    have h : HasDerivAt (fun s => energyDensity u v θ φ s x) _ t :=
      (hu.sub hv).norm_sq.add ((hθ.sub hφ).pow 2)
    rw [h.deriv]; simp
  have hX : fderiv ℝ (energyDensity u v θ φ t) x (u t x) =
      2 * ⟪u t x - v t x, fderiv ℝ (u t) x (u t x) - fderiv ℝ (v t) x (u t x)⟫ +
        2 * (θ t x - φ t x) * (fderiv ℝ (θ t) x (u t x) - fderiv ℝ (φ t) x (u t x)) := by
    have h : HasFDerivAt (energyDensity u v θ φ t) _ x :=
      (hu'.sub hv').norm_sq.add ((hθ'.sub hφ').pow 2)
    rw [h.fderiv]
    simp [two_mul, add_mul]
    simp only [inner_sub_left, inner_sub_right]
  rw [hT, hX]
  have m1 := h₁.momentum t ht x
  have m2 := h₂.momentum t ht x
  have s1 := h₁.transport t ht x
  have s2 := h₂.transport t ht x
  have a1 : deriv (fun s => u s x) t =
      θ t x • e₂ + f t x - gradient (p t) x - fderiv ℝ (u t) x (u t x) := by rw [← m1]; abel
  have a2 : deriv (fun s => v s x) t =
      φ t x • e₂ - gradient (q t) x - fderiv ℝ (v t) x (v t x) := by rw [← m2]; abel
  have b1 : deriv (fun s => θ s x) t = g t x - fderiv ℝ (θ t) x (u t x) := by linarith
  have b2 : deriv (fun s => φ s x) t = -fderiv ℝ (φ t) x (v t x) := by linarith
  have he : ⟪u t x - v t x, e₂⟫ = (u t x - v t x) 1 := by
    simp [e₂, EuclideanSpace.inner_single_right]
  have hg1 := inner_gradient (p t) x (u t x - v t x)
  have hg2 := inner_gradient (q t) x (u t x - v t x)
  have hsplit : fderiv ℝ (v t) x (u t x) =
      fderiv ℝ (v t) x (v t x) + fderiv ℝ (v t) x (u t x - v t x) := by
    rw [← map_add]; congr 1; abel
  have hsplit' : fderiv ℝ (φ t) x (u t x) =
      fderiv ℝ (φ t) x (v t x) + fderiv ℝ (φ t) x (u t x - v t x) := by
    rw [← map_add]; congr 1; abel
  rw [a1, a2, b1, b2]
  simp only [inner_sub_right, inner_smul_right, he, hg1, hg2, hsplit, hsplit', inner_add_right]
  ring

end TruthMines.BoussinesqPlaneBlowup
