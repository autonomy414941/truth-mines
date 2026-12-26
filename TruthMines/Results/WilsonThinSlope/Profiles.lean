module
public import TruthMines.Results.WilsonThinSlope.Statement
public import TruthMines.Results.WilsonThinSlope.Regulation


@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators Real ComplexConjugate

namespace TruthMines.Results.WilsonThinSlope

noncomputable section

/-- Scale profile. In logarithmic coordinates it decays at either end. -/
def bump (t : ℝ) := t / (1 + t^2)
def kernel (k : X) : ℝ := bump ‖k‖ / ‖k‖^4

lemma kernel_int : Integrable kernel := by
  change Integrable (fun k : X => bump ‖k‖ / ‖k‖^4)
  rw [integrable_fun_norm_addHaar volume (f := fun t => bump t / t^4), dimX]
  refine integrable_inv_one_add_sq.integrableOn.congr_fun ?_ measurableSet_Ioi
  intro t ht
  have h : 0 < t := ht
  simp only [bump, smul_eq_mul]
  norm_num
  field_simp

lemma bump_lim : Tendsto bump atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds (x := (0 : ℝ))) tendsto_inv_atTop_zero ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    unfold bump
    positivity
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    unfold bump
    field_simp
    linarith

lemma bump_pos {x : ℝ} (h : 0 < x) : 0 < bump x := by
  unfold bump
  positivity

lemma bump_nonneg {x : ℝ} (h : 0 ≤ x) : 0 ≤ bump x := by
  unfold bump
  positivity

lemma width_lim : Tendsto width atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

def shrink (n : ℕ) (k : X) : X := (width n)⁻¹ • k

lemma shrink_lim (k : X) : Tendsto (fun n => shrink n k) atTop (𝓝 0) := by
  simpa only [zero_smul, shrink, Function.comp_def] using
    (tendsto_inv_atTop_zero.comp width_lim).smul (tendsto_const_nhds (x := k))

lemma unshrink_norm {n : ℕ} (hn : 2 ≤ n) (k : X) :
    width n * ‖shrink n k‖ = ‖k‖ := by
  have hs := width_pos hn
  rw [shrink, norm_smul, Real.norm_of_nonneg (by positivity)]
  field_simp

def Converges {E : Type*} [TopologicalSpace E] (f : ℕ → E) :=
  ∃ a, Tendsto f atTop (𝓝 a)

/-- A uniformly integrable bound at each of two distinct scales
and pointwise profile limits suffice. -/
structure TwoScales (R : ℕ → X → ℝ) : Prop where
  meas : ∀ n, 2 ≤ n → Measurable (R n)
  bound : ∃ C : ℝ, ∀ n, 2 ≤ n → ∀ k : X, k ≠ 0 →
    |‖k‖^4 * R n k| ≤ C * (bump ‖k‖ + bump (width n * ‖k‖))
  outer : ∀ k : X, k ≠ 0 → Converges (fun n => ‖k‖^4 * R n k)
  inner : ∀ k : X, k ≠ 0 → Converges (fun n => ‖shrink n k‖^4 * R n (shrink n k))

def weight (n : ℕ) (k : X) : ℝ := bump ‖k‖ + bump (width n * ‖k‖)
def normalized (R : ℕ → X → ℝ) (n : ℕ) (k : X) : ℝ :=
  ‖k‖^4 * R n k / weight n k

lemma weight_pos (n : ℕ) {k : X} (hk : k ≠ 0) : 0 < weight n k := by
  exact add_pos_of_pos_of_nonneg (bump_pos (norm_pos_iff.mpr hk))
    (bump_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))

lemma ne_zero_ae : ∀ᵐ k : X, k ≠ 0 := by
  rw [ae_iff]
  simp

variable {R : ℕ → X → ℝ}

lemma TwoScales.norm_meas (h : TwoScales R) {n : ℕ} (hn : 2 ≤ n) :
    Measurable (normalized R n) := by
  have := h.meas n hn
  unfold normalized weight bump
  fun_prop

lemma TwoScales.norm_bound (h : TwoScales R) :
    ∃ C : ℝ, ∀ n, 2 ≤ n → ∀ k : X, ‖normalized R n k‖ ≤ C := by
  obtain ⟨C,hC⟩ := h.bound
  refine ⟨max C 0, fun n hn k => ?_⟩
  by_cases hk : k = 0
  · simp [hk, normalized]
  rw [Real.norm_eq_abs, normalized, abs_div, abs_of_pos (weight_pos n hk)]
  exact (div_le_iff₀ (weight_pos n hk)).mpr
    ((hC n hn k hk).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (weight_pos n hk).le))

lemma TwoScales.norm_outer (h : TwoScales R) {k : X} (hk : k ≠ 0) :
    Converges fun n => normalized R n k := by
  obtain ⟨a,ha⟩ := h.outer k hk
  have ht := bump_lim.comp (width_lim.atTop_mul_const (norm_pos_iff.mpr hk))
  have hw : Tendsto (fun n => weight n k) atTop (𝓝 (bump ‖k‖)) := by
    simpa [weight] using ht.const_add (bump ‖k‖)
  exact ⟨_, ha.div hw (bump_pos (norm_pos_iff.mpr hk)).ne'⟩

lemma TwoScales.norm_inner (h : TwoScales R) {k : X} (hk : k ≠ 0) :
    Converges fun n => normalized R n (shrink n k) := by
  obtain ⟨a,ha⟩ := h.inner k hk
  have hc : Continuous bump := by unfold bump; fun_prop (disch := intros; positivity)
  have ht : Tendsto (fun n => bump ‖shrink n k‖) atTop (𝓝 0) := by
    simpa [bump, Function.comp_def] using hc.continuousAt.tendsto.comp (shrink_lim k).norm
  have hw : Tendsto (fun n => weight n (shrink n k)) atTop (𝓝 (bump ‖k‖)) := by
    apply Tendsto.congr' _ (show Tendsto (fun n => bump ‖shrink n k‖ + bump ‖k‖)
        atTop (𝓝 (bump ‖k‖)) by simpa using ht.add_const (bump ‖k‖))
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [weight, unshrink_norm hn]
  exact ⟨_, ha.div hw (bump_pos (norm_pos_iff.mpr hk)).ne'⟩

end

end TruthMines.Results.WilsonThinSlope
