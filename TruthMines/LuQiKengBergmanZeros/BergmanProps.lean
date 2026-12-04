import TruthMines.LuQiKengBergmanZeros.Defs
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Basic Properties of the Bergman Kernel (Lemma 2.1)

This module proves Lemma 2.1 of `papers/lu-qi-keng-bergman-kernel-zeros/main.tex` for the
Bergman kernel `bergmanKernel Ω`:

1. `bergmanKernel_conj_symm`: conjugate symmetry `K_Ω(ζ, η) = conj (K_Ω(η, ζ))`.
2. `bergmanKernel_diag_im` and `bergmanKernel_diag_re_pos`: on a bounded open set `Ω`, the
   diagonal value `K_Ω(η, η)` is real and strictly positive for every `η ∈ Ω`.
3. `bergmanKernel_conj_inv` and `bergmanKernel_im_eq_zero_of_real`: if `Ω` is invariant under
   coordinatewise complex conjugation, then `K_Ω(conj ζ, conj η) = conj (K_Ω(ζ, η))`; in
   particular `K_Ω(ζ, η)` is real whenever `ζ, η ∈ Ω` have real coordinates.
4. `bergmanKernel_continuousOn` and `bergmanKernel_real_slice_continuousOn`: joint continuity of
   `K_Ω` on `Ω × Ω`, proved directly from the local $L^2$-Lipschitz estimate `polydisc_lipschitz_L2`
   and the isometry `InnerProductSpace.toDual`.
-/

open MeasureTheory Complex Filter Topology
open scoped Real

namespace TruthMines.LuQiKengBergmanZeros

/-! ### Conjugate symmetry and diagonal positivity -/

/-- Conjugate symmetry of the Bergman kernel: `K_Ω(ζ, η) = conj (K_Ω(η, ζ))`. -/
theorem bergmanKernel_conj_symm (Ω : Set (ℂ × ℂ)) (ζ η : ℂ × ℂ) :
    bergmanKernel Ω ζ η = starRingEnd ℂ (bergmanKernel Ω η ζ) := by
  classical
  by_cases h : IsOpen Ω ∧ ζ ∈ Ω ∧ η ∈ Ω
  · rcases h with ⟨hΩ, hζ, hη⟩
    rw [bergmanKernel_eq_inner hΩ hζ hη, bergmanKernel_eq_inner hΩ hη hζ, inner_conj_symm]
  · have h' : ¬(IsOpen Ω ∧ η ∈ Ω ∧ ζ ∈ Ω) := fun ⟨h1, h2, h3⟩ ↦ h ⟨h1, h3, h2⟩
    simp [bergmanKernel, h, h']

/-- The diagonal values of the Bergman kernel have zero imaginary part. -/
theorem bergmanKernel_diag_im (Ω : Set (ℂ × ℂ)) (η : ℂ × ℂ) :
    (bergmanKernel Ω η η).im = 0 := by
  have h := bergmanKernel_conj_symm Ω η η
  have him := congr_arg Complex.im h
  simp only [Complex.conj_im] at him
  linarith

/-- On a bounded open set `Ω ⊆ ℂ²`, the Bergman kernel is strictly positive on the diagonal. -/
theorem bergmanKernel_diag_re_pos {Ω : Set (ℂ × ℂ)} (hΩ : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) {η : ℂ × ℂ} (hη : η ∈ Ω) :
    0 < (bergmanKernel Ω η η).re := by
  rcases hbdd.subset_ball (0 : ℂ × ℂ) with ⟨R, hsub⟩
  have hvol_lt : volume Ω < ⊤ := by
    have hball_lt : volume (Metric.ball (0 : ℂ × ℂ) R) < ⊤ := by
      rw [ball_prod_eq, MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_ball_lt_top measure_ball_lt_top
    exact (measure_mono hsub).trans_lt hball_lt
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hvol_lt]⟩
  have hMem1 : MemLp (fun _ : ℂ × ℂ ↦ (1 : ℂ)) 2 (volume.restrict Ω) := memLp_const (1 : ℂ)
  let c1 : bergmanSubspace Ω := toBergmanSubspace (fun _ ↦ 1) (differentiableOn_const 1) hMem1
  have hinner : inner ℂ (bergmanKernelFun Ω hΩ η hη) c1 = 1 := by
    rw [inner_bergmanKernelFun hΩ hη c1, bergmanRepFun_toBergmanSubspace hΩ _ hMem1 hη]
  have hcs : (1 : ℝ) ≤ ‖bergmanKernelFun Ω hΩ η hη‖ * ‖c1‖ := by
    have h1 := norm_inner_le_norm (𝕜 := ℂ) (bergmanKernelFun Ω hΩ η hη) c1
    simpa [hinner] using h1
  have hpos : 0 < ‖bergmanKernelFun Ω hΩ η hη‖ := by
    by_contra hle
    push Not at hle
    have hzero : ‖bergmanKernelFun Ω hΩ η hη‖ = 0 := le_antisymm hle (norm_nonneg _)
    rw [hzero, zero_mul] at hcs
    linarith
  have hdiag : (bergmanKernel Ω η η).re = ‖bergmanKernelFun Ω hΩ η hη‖ ^ 2 := by
    rw [bergmanKernel_eq_inner hΩ hη hη]
    simpa using inner_self_eq_norm_sq (𝕜 := ℂ) (bergmanKernelFun Ω hΩ η hη)
  rw [hdiag]
  exact sq_pos_of_pos hpos

/-! ### Conjugation invariance and real-valuedness on `Ω ∩ ℝ²` -/

/-- Coordinatewise complex conjugation on `ℂ × ℂ`. -/
def conjProd (p : ℂ × ℂ) : ℂ × ℂ :=
  (starRingEnd ℂ p.1, starRingEnd ℂ p.2)

@[simp] lemma conjProd_conjProd (p : ℂ × ℂ) : conjProd (conjProd p) = p := by
  simp [conjProd]

@[simp] lemma conjProd_add (p q : ℂ × ℂ) : conjProd (p + q) = conjProd p + conjProd q := by
  simp [conjProd]

@[simp] lemma norm_conjProd (p : ℂ × ℂ) : ‖conjProd p‖ = ‖p‖ := by
  simp [conjProd, Prod.norm_def]

lemma continuous_conjProd : Continuous conjProd :=
  (Complex.continuous_conj.comp continuous_fst).prodMk (Complex.continuous_conj.comp continuous_snd)

/-- Coordinatewise complex conjugation as a measurable equivalence on `ℂ × ℂ`. -/
def conjProdMeasEquiv : (ℂ × ℂ) ≃ᵐ (ℂ × ℂ) where
  toFun := conjProd
  invFun := conjProd
  left_inv := conjProd_conjProd
  right_inv := conjProd_conjProd
  measurable_toFun := continuous_conjProd.measurable
  measurable_invFun := continuous_conjProd.measurable

lemma measurePreserving_conjProd : MeasurePreserving conjProd volume volume := by
  have h1 : MeasurePreserving (Complex.conjLIE : ℂ → ℂ) volume volume :=
    Complex.conjLIE.measurePreserving
  have hprod : MeasurePreserving (Prod.map (Complex.conjLIE : ℂ → ℂ) (Complex.conjLIE : ℂ → ℂ))
      (volume.prod volume) (volume.prod volume) := h1.prod h1
  rw [← MeasureTheory.Measure.volume_eq_prod] at hprod
  exact hprod

/-- If `F` is holomorphic on an open conjugation-invariant set `Ω`, then
`p ↦ conj (F (conjProd p))` is holomorphic on `Ω`. -/
lemma differentiableOn_conj_comp {Ω : Set (ℂ × ℂ)} (hΩ : IsOpen Ω)
    (hconj : ∀ p ∈ Ω, conjProd p ∈ Ω) {F : ℂ × ℂ → ℂ} (hF : DifferentiableOn ℂ F Ω) :
    DifferentiableOn ℂ (fun p ↦ starRingEnd ℂ (F (conjProd p))) Ω := by
  intro p hp
  have hq : conjProd p ∈ Ω := hconj p hp
  have hdiff_q : DifferentiableAt ℂ F (conjProd p) := hF.differentiableAt (hΩ.mem_nhds hq)
  let L : ℂ × ℂ →L[ℂ] ℂ := fderiv ℂ F (conjProd p)
  have hfderiv_q : HasFDerivAt F L (conjProd p) := hdiff_q.hasFDerivAt
  let a : ℂ := L (1, 0)
  let b : ℂ := L (0, 1)
  have hL_eval : ∀ h : ℂ × ℂ, L h = a * h.1 + b * h.2 := by
    intro h
    have hdecomp : h = h.1 • ((1 : ℂ), (0 : ℂ)) + h.2 • ((0 : ℂ), (1 : ℂ)) := by
      ext <;> simp
    conv_lhs => rw [hdecomp]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp [a, b, mul_comm]
  let Lstar : ℂ × ℂ →L[ℂ] ℂ :=
    (starRingEnd ℂ a) • ContinuousLinearMap.fst ℂ ℂ ℂ +
    (starRingEnd ℂ b) • ContinuousLinearMap.snd ℂ ℂ ℂ
  have hLstar_eval : ∀ h : ℂ × ℂ, Lstar h = starRingEnd ℂ (L (conjProd h)) := by
    intro h
    simp [Lstar, hL_eval, conjProd]
  have hhas : HasFDerivAt (fun x ↦ starRingEnd ℂ (F (conjProd x))) Lstar p := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hlo := hasFDerivAt_iff_isLittleO_nhds_zero.mp hfderiv_q
    rw [Asymptotics.isLittleO_iff] at hlo ⊢
    intro c hc
    have hev := hlo hc
    rcases Metric.eventually_nhds_iff.mp hev with ⟨δ, hδ, hball⟩
    refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun h hh ↦ ?_⟩
    have hh' : dist (conjProd h) 0 < δ := by
      simpa [dist_zero_right, norm_conjProd] using hh
    have hstep := hball hh'
    have heq : starRingEnd ℂ (F (conjProd (p + h))) - starRingEnd ℂ (F (conjProd p)) - Lstar h =
        starRingEnd ℂ (F (conjProd p + conjProd h) - F (conjProd p) - L (conjProd h)) := by
      rw [hLstar_eval, conjProd_add]
      simp
    rw [heq, Complex.norm_conj]
    simpa [norm_conjProd] using hstep
  exact hhas.differentiableAt.differentiableWithinAt

/-- Conjugation invariance of the Bergman kernel: if `Ω` is open and invariant under
`conjProd`, then `K_Ω(conj ζ, conj η) = conj (K_Ω(ζ, η))`. -/
theorem bergmanKernel_conj_inv {Ω : Set (ℂ × ℂ)} (hΩ : IsOpen Ω)
    (hconj : ∀ p ∈ Ω, conjProd p ∈ Ω) {ζ η : ℂ × ℂ} (hζ : ζ ∈ Ω) (hη : η ∈ Ω) :
    bergmanKernel Ω (conjProd ζ) (conjProd η) = starRingEnd ℂ (bergmanKernel Ω ζ η) := by
  have hpre : conjProd ⁻¹' Ω = Ω := by
    ext p
    constructor
    · intro hp; simpa [conjProd_conjProd] using hconj (conjProd p) hp
    · intro hp; exact hconj p hp
  have hmp_res : MeasurePreserving conjProd (volume.restrict Ω) (volume.restrict Ω) := by
    have h1 := measurePreserving_conjProd.restrict_preimage hΩ.measurableSet
    rwa [hpre] at h1
  let K : ℂ × ℂ → ℂ := fun z ↦ starRingEnd ℂ (bergmanKernel Ω (conjProd z) η)
  have hK_diff : DifferentiableOn ℂ K Ω :=
    differentiableOn_conj_comp hΩ hconj (bergmanKernel_differentiableOn_left hΩ hη)
  have hK_mem : MemLp K 2 (volume.restrict Ω) := by
    have hK0_mem : MemLp (fun z ↦ bergmanKernel Ω z η) 2 (volume.restrict Ω) := by
      have h1 : MemLp (bergmanRepFun (bergmanKernelFun Ω hΩ η hη)) 2 (volume.restrict Ω) :=
        (Lp.memLp (bergmanKernelFun Ω hΩ η hη).1).ae_eq (bergmanRepFun_ae_eq _)
      refine h1.ae_eq ?_
      filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
      exact (bergmanKernel_eq hΩ hz hη).symm
    have hcomp : MemLp (fun z ↦ bergmanKernel Ω (conjProd z) η) 2 (volume.restrict Ω) :=
      hK0_mem.comp_measurePreserving hmp_res
    refine (Complex.conjCLE.toContinuousLinearMap.comp_memLp (hcomp.toLp _)).ae_eq ?_
    filter_upwards [hcomp.coeFn_toLp] with z hz
    simp [K, hz]
  have hrep : ∀ f : bergmanSubspace Ω,
      bergmanRepFun f (conjProd η) = ∫ z in Ω, starRingEnd ℂ (K z) * bergmanRepFun f z := by
    intro f
    let F := bergmanRepFun f
    let Fstar : ℂ × ℂ → ℂ := fun z ↦ starRingEnd ℂ (F (conjProd z))
    have hFstar_diff : DifferentiableOn ℂ Fstar Ω :=
      differentiableOn_conj_comp hΩ hconj (bergmanRepFun_differentiableOn f)
    have hF_mem : MemLp F 2 (volume.restrict Ω) :=
      (Lp.memLp f.1).ae_eq (bergmanRepFun_ae_eq f)
    have hFstar_mem : MemLp Fstar 2 (volume.restrict Ω) := by
      have hcomp := hF_mem.comp_measurePreserving hmp_res
      refine (Complex.conjCLE.toContinuousLinearMap.comp_memLp (hcomp.toLp _)).ae_eq ?_
      filter_upwards [hcomp.coeFn_toLp] with z hz
      simp [Fstar, hz]
    have h1 := bergmanKernel_reproducing_memLp hΩ hFstar_diff hFstar_mem hη
    have h2 := congr_arg (starRingEnd ℂ) h1
    simp only [Fstar, RingHomCompTriple.comp_apply, RingHom.id_apply] at h2
    rw [← integral_conj] at h2
    have h3 : (∫ z in Ω, (starRingEnd ℂ) ((starRingEnd ℂ) (bergmanKernel Ω z η) *
        (starRingEnd ℂ) (F (conjProd z)))) =
        ∫ z in Ω, bergmanKernel Ω z η * F (conjProd z) := by
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      simp
    rw [h3] at h2
    have hchange := hmp_res.integral_comp' (f := conjProdMeasEquiv)
      (fun z ↦ bergmanKernel Ω (conjProd z) η * F z)
    simp only [conjProdMeasEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, conjProd_conjProd] at hchange
    change F (conjProd η) = ∫ z in Ω, starRingEnd ℂ (K z) * F z
    rw [h2, hchange]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    simp [K]
  have huniq := bergmanKernel_unique_reproducing hΩ (hconj η hη) hK_diff hK_mem hrep (hconj ζ hζ)
  simpa [K, conjProd_conjProd] using huniq.symm

/-- On a conjugation-invariant open set `Ω ⊆ ℂ²`, the Bergman kernel is real-valued at pairs
of real points `((x₁, x₂), (y₁, y₂)) ∈ Ω × Ω`. -/
theorem bergmanKernel_im_eq_zero_of_real {Ω : Set (ℂ × ℂ)} (hΩ : IsOpen Ω)
    (hconj : ∀ p ∈ Ω, conjProd p ∈ Ω) {x₁ x₂ y₁ y₂ : ℝ}
    (hζ : ((x₁ : ℂ), (x₂ : ℂ)) ∈ Ω) (hη : ((y₁ : ℂ), (y₂ : ℂ)) ∈ Ω) :
    (bergmanKernel Ω ((x₁ : ℂ), (x₂ : ℂ)) ((y₁ : ℂ), (y₂ : ℂ))).im = 0 := by
  have h := bergmanKernel_conj_inv hΩ hconj hζ hη
  have hfix1 : conjProd ((x₁ : ℂ), (x₂ : ℂ)) = ((x₁ : ℂ), (x₂ : ℂ)) := by simp [conjProd]
  have hfix2 : conjProd ((y₁ : ℂ), (y₂ : ℂ)) = ((y₁ : ℂ), (y₂ : ℂ)) := by simp [conjProd]
  rw [hfix1, hfix2] at h
  have him := congr_arg Complex.im h
  simp only [Complex.conj_im] at him
  linarith

/-! ### Joint continuity of the Bergman kernel on `Ω × Ω` -/

/-- Local Lipschitz bound on the Riesz representer `p ↦ bergmanKernelFun Ω hΩ p hp`. -/
lemma norm_bergmanKernelFun_sub_le {Ω : Set (ℂ × ℂ)} (hΩ : IsOpen Ω)
    {p₀ p : ℂ × ℂ} (hp₀ : p₀ ∈ Ω) (hp : p ∈ Ω) {r : ℝ} (hr : 0 < r)
    (hsub : Metric.ball p₀ (2 * r) ⊆ Ω) (hp_ball : p ∈ Metric.ball p₀ (r / 2)) :
    ‖bergmanKernelFun Ω hΩ p hp - bergmanKernelFun Ω hΩ p₀ hp₀‖ ≤
      (10 / (Real.pi * r ^ 3)) * ‖p - p₀‖ := by
  let _ : CompleteSpace (bergmanSubspace Ω) := (bergmanSubspace_isClosed hΩ).completeSpace_coe
  have hnorm_eq :
      ‖bergmanKernelFun Ω hΩ p hp - bergmanKernelFun Ω hΩ p₀ hp₀‖ =
      ‖bergmanEvalCLM Ω hΩ p hp - bergmanEvalCLM Ω hΩ p₀ hp₀‖ := by
    unfold bergmanKernelFun
    rw [← map_sub, LinearIsometryEquiv.norm_map]
  rw [hnorm_eq]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun f ↦ ?_)
  change ‖bergmanRepFun f p - bergmanRepFun f p₀‖ ≤ (10 / (Real.pi * r ^ 3)) * ‖p - p₀‖ * ‖f‖
  exact polydisc_lipschitz_L2 (bergmanRepFun_differentiableOn f) (bergmanRepFun_ae_eq f)
    hr hsub hp_ball

/-- Joint continuity of the Bergman kernel on `Ω × Ω` for any open set `Ω ⊆ ℂ²`. -/
theorem bergmanKernel_continuousOn {Ω : Set (ℂ × ℂ)} (hΩ : IsOpen Ω) :
    ContinuousOn (fun q : (ℂ × ℂ) × (ℂ × ℂ) ↦ bergmanKernel Ω q.1 q.2) (Ω ×ˢ Ω) := by
  intro ⟨ζ₀, η₀⟩ ⟨hζ₀, hη₀⟩
  rw [ContinuousWithinAt, nhdsWithin_eq_nhds.mpr ((hΩ.prod hΩ).mem_nhds ⟨hζ₀, hη₀⟩)]
  rcases Metric.isOpen_iff.mp hΩ ζ₀ hζ₀ with ⟨R₁, hR₁, hball₁⟩
  rcases Metric.isOpen_iff.mp hΩ η₀ hη₀ with ⟨R₂, hR₂, hball₂⟩
  let r := min (R₁ / 2) (R₂ / 2)
  have hr : 0 < r := by positivity
  have hsub₁ : Metric.ball ζ₀ (2 * r) ⊆ Ω := by
    have h2r : 2 * r ≤ R₁ := by
      have : r ≤ R₁ / 2 := min_le_left _ _
      linarith
    exact (Metric.ball_subset_ball h2r).trans hball₁
  have hsub₂ : Metric.ball η₀ (2 * r) ⊆ Ω := by
    have h2r : 2 * r ≤ R₂ := by
      have : r ≤ R₂ / 2 := min_le_right _ _
      linarith
    exact (Metric.ball_subset_ball h2r).trans hball₂
  let C : ℝ := 10 / (Real.pi * r ^ 3)
  have hC : 0 < C := by positivity
  let M₁ : ℝ := ‖bergmanKernelFun Ω hΩ ζ₀ hζ₀‖
  let M₂ : ℝ := ‖bergmanKernelFun Ω hΩ η₀ hη₀‖
  let L : ℝ := C * (M₁ + M₂ + C * (r / 2)) + 1
  have hL : 0 < L := by positivity
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  refine ⟨min (r / 2) (ε / L), by positivity, ?_⟩
  intro ⟨ζ, η⟩ hdist
  have hdist_lt_r2 : dist (ζ, η) (ζ₀, η₀) < r / 2 := lt_of_lt_of_le hdist (min_le_left _ _)
  have hdist_lt_ε : dist (ζ, η) (ζ₀, η₀) < ε / L := lt_of_lt_of_le hdist (min_le_right _ _)
  have hζ_ball : ζ ∈ Metric.ball ζ₀ (r / 2) := by
    rw [Metric.mem_ball]
    exact lt_of_le_of_lt (le_max_left _ _) hdist_lt_r2
  have hη_ball : η ∈ Metric.ball η₀ (r / 2) := by
    rw [Metric.mem_ball]
    exact lt_of_le_of_lt (le_max_right _ _) hdist_lt_r2
  have hζ : ζ ∈ Ω := hsub₁ (Metric.ball_subset_ball (by linarith) hζ_ball)
  have hη : η ∈ Ω := hsub₂ (Metric.ball_subset_ball (by linarith) hη_ball)
  have hKζ := norm_bergmanKernelFun_sub_le hΩ hζ₀ hζ hr hsub₁ hζ_ball
  have hKη := norm_bergmanKernelFun_sub_le hΩ hη₀ hη hr hsub₂ hη_ball
  have hKη_bound : ‖bergmanKernelFun Ω hΩ η hη‖ ≤ M₂ + C * (r / 2) := by
    have htri : ‖bergmanKernelFun Ω hΩ η hη‖ ≤
        ‖bergmanKernelFun Ω hΩ η₀ hη₀‖ +
        ‖bergmanKernelFun Ω hΩ η hη - bergmanKernelFun Ω hΩ η₀ hη₀‖ := by
      simpa [add_sub_cancel] using
        norm_add_le (bergmanKernelFun Ω hΩ η₀ hη₀)
          (bergmanKernelFun Ω hΩ η hη - bergmanKernelFun Ω hΩ η₀ hη₀)
    have hη_norm : ‖η - η₀‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hη_ball
    have h2 : C * ‖η - η₀‖ ≤ C * (r / 2) := mul_le_mul_of_nonneg_left hη_norm.le hC.le
    change ‖bergmanKernelFun Ω hΩ η hη‖ ≤ M₂ + C * (r / 2)
    linarith
  have hdiff_inner :
      bergmanKernel Ω ζ η - bergmanKernel Ω ζ₀ η₀ =
      inner ℂ (bergmanKernelFun Ω hΩ ζ hζ - bergmanKernelFun Ω hΩ ζ₀ hζ₀)
        (bergmanKernelFun Ω hΩ η hη) +
      inner ℂ (bergmanKernelFun Ω hΩ ζ₀ hζ₀)
        (bergmanKernelFun Ω hΩ η hη - bergmanKernelFun Ω hΩ η₀ hη₀) := by
    rw [bergmanKernel_eq_inner hΩ hζ hη, bergmanKernel_eq_inner hΩ hζ₀ hη₀,
      inner_sub_left, inner_sub_right]
    ring
  rw [dist_eq_norm, hdiff_inner]
  have hd1 : ‖ζ - ζ₀‖ ≤ dist (ζ, η) (ζ₀, η₀) := by
    simp [dist_eq_norm]
  have hd2 : ‖η - η₀‖ ≤ dist (ζ, η) (ζ₀, η₀) := by
    simp [dist_eq_norm]
  calc
    ‖inner ℂ (bergmanKernelFun Ω hΩ ζ hζ - bergmanKernelFun Ω hΩ ζ₀ hζ₀)
        (bergmanKernelFun Ω hΩ η hη) +
      inner ℂ (bergmanKernelFun Ω hΩ ζ₀ hζ₀)
        (bergmanKernelFun Ω hΩ η hη - bergmanKernelFun Ω hΩ η₀ hη₀)‖
      ≤ ‖inner ℂ (bergmanKernelFun Ω hΩ ζ hζ - bergmanKernelFun Ω hΩ ζ₀ hζ₀)
          (bergmanKernelFun Ω hΩ η hη)‖ +
        ‖inner ℂ (bergmanKernelFun Ω hΩ ζ₀ hζ₀)
          (bergmanKernelFun Ω hΩ η hη - bergmanKernelFun Ω hΩ η₀ hη₀)‖ := norm_add_le _ _
    _ ≤ ‖bergmanKernelFun Ω hΩ ζ hζ - bergmanKernelFun Ω hΩ ζ₀ hζ₀‖ *
          ‖bergmanKernelFun Ω hΩ η hη‖ +
        ‖bergmanKernelFun Ω hΩ ζ₀ hζ₀‖ *
          ‖bergmanKernelFun Ω hΩ η hη - bergmanKernelFun Ω hΩ η₀ hη₀‖ :=
        add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ ≤ (C * ‖ζ - ζ₀‖) * (M₂ + C * (r / 2)) + M₁ * (C * ‖η - η₀‖) := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul hKζ hKη_bound (norm_nonneg _) (by positivity)
        · exact mul_le_mul_of_nonneg_left hKη (norm_nonneg _)
    _ ≤ (C * dist (ζ, η) (ζ₀, η₀)) * (M₂ + C * (r / 2)) +
          M₁ * (C * dist (ζ, η) (ζ₀, η₀)) := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd1 hC.le) (by positivity)
        · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd2 hC.le) (norm_nonneg _)
    _ = (C * (M₁ + M₂ + C * (r / 2))) * dist (ζ, η) (ζ₀, η₀) := by ring
    _ ≤ L * dist (ζ, η) (ζ₀, η₀) := by
        refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
        simp only [L]; linarith
    _ < L * (ε / L) := mul_lt_mul_of_pos_left hdist_lt_ε hL
    _ = ε := mul_div_cancel₀ ε hL.ne'

/-- Continuity of the real slice `x ↦ (K_Ω((x, 0), (-x, 0))).re` on any real subset `s`
for which `(±x, 0) ∈ Ω`. -/
theorem bergmanKernel_real_slice_continuousOn {Ω : Set (ℂ × ℂ)} (hΩ : IsOpen Ω)
    {s : Set ℝ} (hs : ∀ x ∈ s, ((x : ℂ), (0 : ℂ)) ∈ Ω ∧ ((-(x : ℂ)), (0 : ℂ)) ∈ Ω) :
    ContinuousOn (fun x : ℝ ↦ (bergmanKernel Ω ((x : ℂ), (0 : ℂ)) ((-(x : ℂ)), (0 : ℂ))).re) s := by
  have hmap : Continuous (fun x : ℝ ↦ (((x : ℂ), (0 : ℂ)), ((-(x : ℂ)), (0 : ℂ)))) := by
    fun_prop
  have hmaps : Set.MapsTo (fun x : ℝ ↦ (((x : ℂ), (0 : ℂ)), ((-(x : ℂ)), (0 : ℂ)))) s (Ω ×ˢ Ω) :=
    fun x hx ↦ ⟨(hs x hx).1, (hs x hx).2⟩
  exact Complex.continuous_re.comp_continuousOn
    ((bergmanKernel_continuousOn hΩ).comp hmap.continuousOn hmaps)

end TruthMines.LuQiKengBergmanZeros
