module

public import TruthMines.Results.LaurentLocalPerturbations.Defs
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Order.OrderClosed

/-!
# The Symbol Curve of `z + z⁻¹ / 4` Is an Ellipse

For `a(z) = z + z⁻¹ / 4`, the symbol curve `a(𝕋)` is the ellipse with semiaxes `5 / 4` and `3 / 4`,
`{z | ellipseQuad z = 1}`, and the open interior `ellipseInterior = {z | ellipseQuad z < 1}` is the
connected component of `ℂ \ a(𝕋)` containing `0`. It contains `[-1, 1]` and `9 / 8`, its frontier is
compact, and the frontier does not meet it. We also show that if `‖r‖ ≥ 1` then `r + (4r)⁻¹` lies
outside the interior; this keeps both roots of `r² - λr + 1/4` inside the unit disc for `λ` in it.
-/

@[expose] public section

set_option autoImplicit false

open Complex Metric Set

namespace TruthMines.Results.LaurentLocalPerturbations

/-- The quadratic form of the ellipse with semiaxes `5 / 4` (real) and `3 / 4` (imaginary). -/
noncomputable def ellipseQuad (z : ℂ) : ℝ :=
  (4 * z.re / 5) ^ 2 + (4 * z.im / 3) ^ 2

/-- The open interior of the ellipse `a(𝕋)` for `a(z) = z + z⁻¹ / 4`. -/
def ellipseInterior : Set ℂ :=
  {z | ellipseQuad z < 1}

theorem continuous_ellipseQuad : Continuous ellipseQuad := by
  unfold ellipseQuad
  fun_prop

theorem symbol_ellipseSymbol (z : ℂ) : symbol ellipseSymbol z = z + z⁻¹ / 4 := by
  unfold symbol ellipseSymbol
  rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
    Finsupp.sum_single_index (zero_mul _), Finsupp.sum_single_index (zero_mul _)]
  rw [zpow_one, zpow_neg_one]
  ring

theorem normSq_eq_one_of_mem_sphere {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) : normSq z = 1 := by
  rw [mem_sphere_zero_iff_norm] at hz
  rw [← Complex.sq_norm, hz, one_pow]

theorem symbolCurve_ellipseSymbol :
    symbolCurve ellipseSymbol = {z | ellipseQuad z = 1} := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    have h1 := normSq_eq_one_of_mem_sphere hz
    rw [normSq_apply] at h1
    simp only [mem_ofPred_eq, ellipseQuad, symbol_ellipseSymbol, add_re, add_im, div_re, div_im,
      inv_re, inv_im, normSq_apply]
    norm_num
    rw [h1]
    nlinarith [h1]
  · intro hw
    simp only [mem_ofPred_eq, ellipseQuad] at hw
    set z : ℂ := ⟨4 * w.re / 5, 4 * w.im / 3⟩ with hzdef
    have hn : normSq z = 1 := by
      rw [normSq_mk]
      nlinarith [hw]
    refine ⟨z, ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, Complex.norm_def, hn, Real.sqrt_one]
    · rw [symbol_ellipseSymbol]
      apply Complex.ext
      · simp only [add_re, div_re, inv_re, hn]
        norm_num [z]
        ring
      · simp only [add_im, div_im, inv_im, hn]
        norm_num [z]
        ring

theorem isOpen_ellipseInterior : IsOpen ellipseInterior :=
  isOpen_lt continuous_ellipseQuad continuous_const

theorem ellipseQuad_zero : ellipseQuad 0 = 0 := by
  simp [ellipseQuad]

theorem zero_mem_ellipseInterior : (0 : ℂ) ∈ ellipseInterior := by
  simp [ellipseInterior, ellipseQuad_zero]

theorem starConvex_ellipseInterior : StarConvex ℝ 0 ellipseInterior := by
  intro y hy a b _ hb hab
  simp only [ellipseInterior, mem_ofPred_eq, ellipseQuad] at hy ⊢
  simp only [smul_zero, zero_add, Complex.real_smul, mul_re, mul_im, ofReal_re, ofReal_im,
    zero_mul, sub_zero, add_zero]
  have hb1 : b ≤ 1 := by linarith
  have hb2 : b ^ 2 ≤ 1 := by nlinarith
  calc (4 * (b * y.re) / 5) ^ 2 + (4 * (b * y.im) / 3) ^ 2
      = b ^ 2 * ((4 * y.re / 5) ^ 2 + (4 * y.im / 3) ^ 2) := by ring
    _ ≤ 1 * ((4 * y.re / 5) ^ 2 + (4 * y.im / 3) ^ 2) := by
        apply mul_le_mul_of_nonneg_right hb2; positivity
    _ < 1 := by linarith

/-- The interior of the ellipse is the component of `ℂ \ a(𝕋)` containing `0`. -/
theorem connectedComponentIn_ellipse :
    connectedComponentIn (symbolCurve ellipseSymbol)ᶜ 0 = ellipseInterior := by
  have hsub : ellipseInterior ⊆ (symbolCurve ellipseSymbol)ᶜ := by
    intro z hz hmem
    rw [symbolCurve_ellipseSymbol] at hmem
    exact (ne_of_lt hz) hmem
  have h0 : (0 : ℂ) ∈ (symbolCurve ellipseSymbol)ᶜ := hsub zero_mem_ellipseInterior
  apply Subset.antisymm
  · have hpre : IsPreconnected (connectedComponentIn (symbolCurve ellipseSymbol)ᶜ 0) :=
      isPreconnected_connectedComponentIn
    have hcov : connectedComponentIn (symbolCurve ellipseSymbol)ᶜ 0 ⊆
        {z | ellipseQuad z < 1} ∪ {z | 1 < ellipseQuad z} := by
      intro z hz
      have hz' := connectedComponentIn_subset _ _ hz
      rw [symbolCurve_ellipseSymbol] at hz'
      exact lt_or_gt_of_ne hz'
    have hdisj : connectedComponentIn (symbolCurve ellipseSymbol)ᶜ 0 ∩
        ({z | ellipseQuad z < 1} ∩ {z | 1 < ellipseQuad z}) = ∅ := by
      ext z
      simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro _ h1 h2
      linarith
    rcases (isPreconnected_iff_subset_of_disjoint.1 hpre) _ _ isOpen_ellipseInterior
      (isOpen_lt continuous_const continuous_ellipseQuad) hcov hdisj with h | h
    · exact h
    · exfalso
      have := h (mem_connectedComponentIn h0)
      simp only [mem_ofPred_eq, ellipseQuad_zero] at this
      linarith
  · exact ((starConvex_ellipseInterior.isPathConnected
      zero_mem_ellipseInterior).isConnected.isPreconnected).subset_connectedComponentIn
      zero_mem_ellipseInterior hsub

theorem ellipseInterior_subset_closedBall : ellipseInterior ⊆ closedBall (0 : ℂ) 2 := by
  intro z hz
  simp only [ellipseInterior, mem_ofPred_eq, ellipseQuad] at hz
  rw [mem_closedBall_zero_iff]
  have hre : |z.re| ≤ 5 / 4 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (4 * z.im / 3), sq_nonneg (4 * z.re / 5)]
  have him : |z.im| ≤ 3 / 4 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (4 * z.im / 3), sq_nonneg (4 * z.re / 5)]
  linarith [Complex.norm_le_abs_re_add_abs_im z]

theorem isCompact_frontier_ellipseInterior : IsCompact (frontier ellipseInterior) :=
  (isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset isClosed_frontier
    (frontier_subset_closure.trans (closure_minimal ellipseInterior_subset_closedBall
      isClosed_closedBall))

theorem not_mem_frontier_of_mem_ellipseInterior {z : ℂ} (hz : z ∈ ellipseInterior) :
    z ∉ frontier ellipseInterior := fun hf => by
  have := isOpen_ellipseInterior.inter_frontier_eq
  exact (Set.eq_empty_iff_forall_notMem.1 this) z ⟨hz, hf⟩

theorem ofReal_mem_ellipseInterior {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    (x : ℂ) ∈ ellipseInterior := by
  simp only [ellipseInterior, mem_ofPred_eq, ellipseQuad, ofReal_re, ofReal_im]
  obtain ⟨h1, h2⟩ := hx
  nlinarith

theorem nine_eighths_mem_ellipseInterior : (9 / 8 : ℂ) ∈ ellipseInterior := by
  simp only [ellipseInterior, mem_ofPred_eq, ellipseQuad]
  norm_num

/-- If `‖r‖ ≥ 1`, then `r + (4r)⁻¹` lies outside the open ellipse interior. -/
theorem one_le_ellipseQuad_of_one_le_norm {r : ℂ} (hr : 1 ≤ ‖r‖) :
    1 ≤ ellipseQuad (r + (4 * r)⁻¹) := by
  set x := r.re
  set y := r.im
  set S := normSq r with hSdef
  have hS : S = x ^ 2 + y ^ 2 := by rw [hSdef, normSq_apply]; ring
  have hS1 : 1 ≤ S := by
    rw [hSdef, ← Complex.sq_norm]; nlinarith
  have hS0 : 0 < S := by linarith
  have hre : (r + (4 * r)⁻¹).re = x * (4 * S + 1) / (4 * S) := by
    simp only [add_re, inv_re, normSq_mul, mul_re, normSq_ofNat]
    norm_num
    rw [← hSdef]
    field_simp
    ring
  have him : (r + (4 * r)⁻¹).im = y * (4 * S - 1) / (4 * S) := by
    simp only [add_im, inv_im, normSq_mul, mul_im, normSq_ofNat]
    norm_num
    rw [← hSdef]
    field_simp
    ring
  have h1 : 0 ≤ (4 * S + 1) ^ 2 / 25 - S := by
    have : (4 * S + 1) ^ 2 / 25 - S = (16 * S - 1) * (S - 1) / 25 := by ring
    rw [this]; apply div_nonneg _ (by norm_num); nlinarith
  have h2 : 0 ≤ (4 * S - 1) ^ 2 / 9 - S := by
    have : (4 * S - 1) ^ 2 / 9 - S = (16 * S - 1) * (S - 1) / 9 := by ring
    rw [this]; apply div_nonneg _ (by norm_num); nlinarith
  have key : S ^ 2 ≤ x ^ 2 * ((4 * S + 1) ^ 2 / 25) + y ^ 2 * ((4 * S - 1) ^ 2 / 9) := by
    nlinarith [mul_nonneg (sq_nonneg x) h1, mul_nonneg (sq_nonneg y) h2]
  have hform : ellipseQuad (r + (4 * r)⁻¹) =
      (x ^ 2 * ((4 * S + 1) ^ 2 / 25) + y ^ 2 * ((4 * S - 1) ^ 2 / 9)) / S ^ 2 := by
    rw [ellipseQuad, hre, him]
    field_simp
    ring
  rw [hform, le_div_iff₀ (by positivity), one_mul]
  exact key

end TruthMines.Results.LaurentLocalPerturbations
