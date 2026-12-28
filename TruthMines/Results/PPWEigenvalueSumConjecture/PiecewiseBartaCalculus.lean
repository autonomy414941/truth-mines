module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TruthMines.Results.PPWEigenvalueSumConjecture.RayleighRitzAndIsotropicMass
public import TruthMines.Results.PPWEigenvalueSumConjecture.WeinbergerIsotropicMass
public import TruthMines.Results.PPWEigenvalueSumConjecture.CertificateData

/-!
# Anisotropic Piecewise-`C¹` Weak Barta Calculus on `H¹₀(Ω)`

Establishes the weak anisotropic Barta inequality across the piecewise-smooth level curves
`{|y|² = 1}` and `{(y₁ / R₁)² + (y₂ / R₂)² = 1}` for any bounded open planar domain `Ω ⊂ ℝ²`
equipped with `S : DirichletFirst3Spectrum Ω`.
-/


@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Topology ContinuousLinearMap Set
open scoped Real
open TruthMines.DirichletEigenvalueRatioBounds

namespace TruthMines.PPWEigenvalueSumConjecture

noncomputable section

private lemma integrable_add_pt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x => f x + g x) μ :=
  hf.add hg

private lemma integrable_sub_pt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x => f x - g x) μ :=
  hf.sub hg

private lemma sq_lin_comb_le (m1 m2 a c : ℝ) :
    (m1 * a + m2 * c) ^ 2 ≤ 2 * m1 ^ 2 * a ^ 2 + 2 * m2 ^ 2 * c ^ 2 := by
  nlinarith [sq_nonneg (m1 * a - m2 * c)]

private lemma tendsto_of_abs_sub_tendsto_zero {a : ℕ → ℝ} {L : ℝ}
    (h : Tendsto (fun n => |a n - L|) atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 L) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp h ε hε] with n hn
  rw [Real.dist_eq, sub_zero, abs_abs] at hn
  rwa [Real.dist_eq]

/-! ## 1. One-Dimensional FTC Across Finitely Many Chord Endpoints -/

/-- Fundamental Theorem of Calculus on `[a, b]` for a continuous function differentiable outside
an arbitrary finite exception set `E : Finset ℝ`. -/
theorem intervalIntegral_eq_sub_of_hasDerivAt_off_finset :
    ∀ (E : Finset ℝ) {a b : ℝ} (_hab : a ≤ b) {g g' : ℝ → ℝ}
      (_hcont : ContinuousOn g (Icc a b))
      (_hderiv : ∀ s ∈ Ioo a b, s ∉ (E : Set ℝ) → HasDerivAt g (g' s) s)
      (_hint : IntervalIntegrable g' volume a b),
      ∫ s in a..b, g' s = g b - g a := by
  intro E
  induction E using Finset.strongInduction with
  | H E ih =>
    intro a b hab g g' hcont hderiv hint
    by_cases hex : ∃ c ∈ E, c ∈ Ioo a b
    · rcases hex with ⟨c, hcE, hcIoo⟩
      have hsub : E.erase c ⊂ E := Finset.erase_ssubset hcE
      have hac : a ≤ c := le_of_lt hcIoo.1
      have hcb : c ≤ b := le_of_lt hcIoo.2
      have hsubL : uIcc a c ⊆ uIcc a b := by
        rw [uIcc_of_le hac, uIcc_of_le hab]
        exact Icc_subset_Icc_right hcb
      have hsubR : uIcc c b ⊆ uIcc a b := by
        rw [uIcc_of_le hcb, uIcc_of_le hab]
        exact Icc_subset_Icc_left hac
      have hL : ∫ s in a..c, g' s = g c - g a := by
        refine ih (E.erase c) hsub hac (hcont.mono (Icc_subset_Icc_right hcb)) ?_
          (hint.mono_set hsubL)
        intro s hs hnot
        refine hderiv s ⟨hs.1, lt_trans hs.2 hcIoo.2⟩ (fun hsE => hnot ?_)
        exact Finset.mem_erase.mpr ⟨ne_of_lt hs.2, hsE⟩
      have hR : ∫ s in c..b, g' s = g b - g c := by
        refine ih (E.erase c) hsub hcb (hcont.mono (Icc_subset_Icc_left hac)) ?_
          (hint.mono_set hsubR)
        intro s hs hnot
        refine hderiv s ⟨lt_trans hcIoo.1 hs.1, hs.2⟩ (fun hsE => hnot ?_)
        exact Finset.mem_erase.mpr ⟨ne_of_gt hs.1, hsE⟩
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hint.mono_set hsubL) (hint.mono_set hsubR)
      linarith
    · refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont ?_ hint
      intro s hs
      exact hderiv s hs (fun hsE => hex ⟨s, hsE, hs⟩)

/-- Whole-line FTC for a continuous function vanishing outside `(-M, M)` and differentiable with
integrable derivative `g'` outside a finite set `E : Finset ℝ`. -/
theorem integral_eq_zero_of_hasDerivAt_off_finset (E : Finset ℝ) {M : ℝ} (hM : 0 < M)
    {g g' : ℝ → ℝ} (hcont : Continuous g) (hzero : ∀ s, M ≤ |s| → g s = 0)
    (hzero' : ∀ s, M < |s| → g' s = 0)
    (hderiv : ∀ s, s ∉ (E : Set ℝ) → HasDerivAt g (g' s) s)
    (hint : Integrable g') :
    ∫ s : ℝ, g' s = 0 := by
  let R : ℝ := M + 1
  have hR_pos : 0 < R := by dsimp [R]; linarith
  have hle : -R ≤ R := by linarith
  have hsub : Function.support g' ⊆ Ioc (-R) R := by
    intro s hs
    rw [Function.mem_support] at hs
    have habs : |s| ≤ M := by
      by_contra hgt
      exact hs (hzero' s (lt_of_not_ge hgt))
    have hbounds := abs_le.mp habs
    exact ⟨by dsimp [R]; linarith, by dsimp [R]; linarith⟩
  have hwhole : ∫ s : ℝ, g' s = ∫ s in (-R)..R, g' s := by
    rw [intervalIntegral.integral_of_le hle]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero (fun s hs => ?_)
    by_contra hne
    exact hs (hsub hne)
  rw [hwhole]
  have hftc := intervalIntegral_eq_sub_of_hasDerivAt_off_finset E hle hcont.continuousOn
    (fun s _ hsE => hderiv s hsE) hint.intervalIntegrable
  rw [hftc, hzero R (by rw [abs_of_pos hR_pos]; dsimp [R]; linarith),
    hzero (-R) (by rw [abs_neg, abs_of_pos hR_pos]; dsimp [R]; linarith), sub_self]

/-! ## 2. Piecewise Level Curves and Invertible Affine Haar Pullback -/

/-- Union of the unit circle `{|y|² = 1}` and the ellipse `{(y₁ / R₁)² + (y₂ / R₂)² = 1}`. -/
def bartaCurveSet (R₁ R₂ : ℝ) : Set Plane :=
  {y : Plane | y.1 ^ 2 + y.2 ^ 2 = 1 ∨ (y.1 / R₁) ^ 2 + (y.2 / R₂) ^ 2 = 1}

/-- Explicit ≤4-element horizontal chord endpoint `Finset`. -/
noncomputable def bartaChordFinsetX (R₁ R₂ y₂ : ℝ) : Finset ℝ :=
  {Real.sqrt (1 - y₂ ^ 2), -Real.sqrt (1 - y₂ ^ 2),
   R₁ * Real.sqrt (1 - (y₂ / R₂) ^ 2), -(R₁ * Real.sqrt (1 - (y₂ / R₂) ^ 2))}

lemma mem_bartaChordFinsetX_of_curve {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) {y : Plane}
    (hy : y ∈ bartaCurveSet R₁ R₂) :
    y.1 ∈ bartaChordFinsetX R₁ R₂ y.2 := by
  unfold bartaChordFinsetX
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases hy with h1 | h2
  · have hsq : y.1 ^ 2 = 1 - y.2 ^ 2 := by linarith
    have habs : |y.1| = Real.sqrt (1 - y.2 ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs, hsq]
    rcases abs_cases y.1 with ⟨h, _⟩ | ⟨h, _⟩
    · left; linarith
    · right; left; linarith
  · have hR₁_ne : R₁ ≠ 0 := ne_of_gt hR₁
    have hsq : (y.1 / R₁) ^ 2 = 1 - (y.2 / R₂) ^ 2 := by linarith
    have habs : |y.1 / R₁| = Real.sqrt (1 - (y.2 / R₂) ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs, hsq]
    rw [abs_div, abs_of_pos hR₁, div_eq_iff hR₁_ne] at habs
    rcases abs_cases y.1 with ⟨h, _⟩ | ⟨h, _⟩
    · right; right; left; linarith
    · right; right; right; linarith

lemma isClosed_bartaCurveSet (R₁ R₂ : ℝ) : IsClosed (bartaCurveSet R₁ R₂) := by
  unfold bartaCurveSet
  have h1 : IsClosed {y : Plane | y.1 ^ 2 + y.2 ^ 2 = 1} :=
    isClosed_eq ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
  have h2 : IsClosed {y : Plane | (y.1 / R₁) ^ 2 + (y.2 / R₂) ^ 2 = 1} :=
    isClosed_eq (((continuous_fst.div_const R₁).pow 2).add ((continuous_snd.div_const R₂).pow 2))
      continuous_const
  exact h1.union h2

private lemma volume_four_points_eq_zero (a b c d : ℝ) :
    volume ({a, b, c, d} : Set ℝ) = 0 := by
  have h1 : ({a, b, c, d} : Set ℝ) = {a} ∪ ({b} ∪ ({c} ∪ {d})) := by
    ext x; simp; tauto
  rw [h1]
  refine nonpos_iff_eq_zero.mp ?_
  calc
    volume ({a} ∪ ({b} ∪ ({c} ∪ {d})))
        ≤ volume ({a} : Set ℝ) + volume ({b} ∪ ({c} ∪ {d}) : Set ℝ) := measure_union_le _ _
    _ ≤ volume ({a} : Set ℝ) + (volume ({b} : Set ℝ) + volume ({c} ∪ {d} : Set ℝ)) :=
        add_le_add_right (measure_union_le _ _) _
    _ ≤ volume ({a} : Set ℝ) + (volume ({b} : Set ℝ) +
          (volume ({c} : Set ℝ) + volume ({d} : Set ℝ))) :=
        add_le_add_right (add_le_add_right (measure_union_le _ _) _) _
    _ = 0 := by simp

lemma volume_bartaCurveSet_eq_zero {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) :
    volume (bartaCurveSet R₁ R₂) = 0 := by
  have hmeas : MeasurableSet (bartaCurveSet R₁ R₂) :=
    (isClosed_bartaCurveSet R₁ R₂).measurableSet
  change (volume.prod volume) (bartaCurveSet R₁ R₂) = 0
  rw [Measure.prod_apply_symm hmeas]
  have hsec : ∀ y₂ : ℝ, volume ((fun y₁ : ℝ => (y₁, y₂)) ⁻¹' bartaCurveSet R₁ R₂) = 0 := by
    intro y₂
    let a := Real.sqrt (1 - y₂ ^ 2)
    let c := R₁ * Real.sqrt (1 - (y₂ / R₂) ^ 2)
    have hsub : (fun y₁ : ℝ => (y₁, y₂)) ⁻¹' bartaCurveSet R₁ R₂ ⊆ ({a, -a, c, -c} : Set ℝ) := by
      intro y₁ hy₁
      have hm := mem_bartaChordFinsetX_of_curve hR₁ hy₁
      unfold bartaChordFinsetX at hm
      simpa [a, c] using hm
    exact nonpos_iff_eq_zero.mp
      ((measure_mono hsub).trans (le_of_eq (volume_four_points_eq_zero a (-a) c (-c))))
  simp [hsec]

/-- Inverse `2 × 2` matrix `Tᵀ diag((1 - h)⁻¹, (1 + h)⁻¹)` for `T Tᵀ = diag(1 - h, 1 + h)`. -/
def diagInvMat (h : ℝ) (T : Mat2) : Mat2 :=
  { m11 := T.m11 / (1 - h)
    m12 := T.m21 / (1 + h)
    m21 := T.m12 / (1 - h)
    m22 := T.m22 / (1 + h) }

lemma mat2_mul_diagInvMat {h : ℝ} {T : Mat2} (hh0 : -1 < h) (hh1 : h < 1)
    (hTT : T.mul T.transpose = { m11 := 1 - h, m12 := 0, m21 := 0, m22 := 1 + h }) :
    T.mul (diagInvMat h T) = { m11 := 1, m12 := 0, m21 := 0, m22 := 1 } := by
  have h1m : 1 - h ≠ 0 := by linarith
  have h1p : 1 + h ≠ 0 := by linarith
  have e11 : T.m11 ^ 2 + T.m12 ^ 2 = 1 - h := by
    have := congrArg Mat2.m11 hTT; dsimp [Mat2.mul, Mat2.transpose] at this; linarith
  have e12 : T.m11 * T.m21 + T.m12 * T.m22 = 0 := by
    have := congrArg Mat2.m12 hTT; dsimp [Mat2.mul, Mat2.transpose] at this; linarith
  have e22 : T.m21 ^ 2 + T.m22 ^ 2 = 1 + h := by
    have := congrArg Mat2.m22 hTT; dsimp [Mat2.mul, Mat2.transpose] at this; linarith
  dsimp [Mat2.mul, diagInvMat]
  congr 1
  · field_simp [h1m]; linarith
  · field_simp [h1p]; linarith
  · field_simp [h1m]; linarith
  · field_simp [h1p]; linarith

lemma diagInvMat_mul_mat2 {h : ℝ} {T : Mat2} (hh0 : -1 < h) (hh1 : h < 1) (hdet : 0 < T.det)
    (hTT : T.mul T.transpose = { m11 := 1 - h, m12 := 0, m21 := 0, m22 := 1 + h }) :
    (diagInvMat h T).mul T = { m11 := 1, m12 := 0, m21 := 0, m22 := 1 } := by
  have hd : T.det ≠ 0 := ne_of_gt hdet
  have hR := mat2_mul_diagInvMat hh0 hh1 hTT
  let adjT : Mat2 := { m11 := T.m22, m12 := -T.m12, m21 := -T.m21, m22 := T.m11 }
  have hadjL : adjT.mul T = { m11 := T.det, m12 := 0, m21 := 0, m22 := T.det } := by
    dsimp [adjT, Mat2.mul, Mat2.det]; congr 1 <;> ring
  have hmul_assoc : ∀ A B C : Mat2, (A.mul B).mul C = A.mul (B.mul C) := by
    intro A B C; dsimp [Mat2.mul]; congr 1 <;> ring
  have hrel : (adjT.mul T).mul (diagInvMat h T) = adjT.mul (T.mul (diagInvMat h T)) :=
    hmul_assoc adjT T (diagInvMat h T)
  rw [hadjL, hR] at hrel
  have hm11 : (diagInvMat h T).m11 = T.m22 / T.det := by
    have := congrArg Mat2.m11 hrel; dsimp [Mat2.mul, adjT] at this
    rw [eq_div_iff hd]; linarith
  have hm12 : (diagInvMat h T).m12 = -T.m12 / T.det := by
    have := congrArg Mat2.m12 hrel; dsimp [Mat2.mul, adjT] at this
    rw [eq_div_iff hd]; linarith
  have hm21 : (diagInvMat h T).m21 = -T.m21 / T.det := by
    have := congrArg Mat2.m21 hrel; dsimp [Mat2.mul, adjT] at this
    rw [eq_div_iff hd]; linarith
  have hm22 : (diagInvMat h T).m22 = T.m11 / T.det := by
    have := congrArg Mat2.m22 hrel; dsimp [Mat2.mul, adjT] at this
    rw [eq_div_iff hd]; linarith
  have hd_def : T.m11 * T.m22 - T.m12 * T.m21 = T.det := rfl
  dsimp [Mat2.mul]
  rw [hm11, hm12, hm21, hm22]
  congr 1
  · field_simp [hd]; linarith
  · field_simp [hd]; ring
  · field_simp [hd]; ring
  · field_simp [hd]; linarith

/-- Anisotropic Parseval norm identity `((T g)₁)² / (1 - h) + ((T g)₂)² / (1 + h) = g₁² + g₂²`. -/
lemma anisotropic_normSq_eq {h : ℝ} {T : Mat2} (hh0 : -1 < h) (hh1 : h < 1) (hdet : 0 < T.det)
    (hTT : T.mul T.transpose = { m11 := 1 - h, m12 := 0, m21 := 0, m22 := 1 + h })
    (g : Plane) :
    ((T.act g).1) ^ 2 / (1 - h) + ((T.act g).2) ^ 2 / (1 + h) = g.1 ^ 2 + g.2 ^ 2 := by
  have hL := diagInvMat_mul_mat2 hh0 hh1 hdet hTT
  have c11 : T.m11 ^ 2 / (1 - h) + T.m21 ^ 2 / (1 + h) = 1 := by
    have h1 := congrArg Mat2.m11 hL; dsimp [Mat2.mul, diagInvMat] at h1
    linarith [show T.m11 / (1 - h) * T.m11 = T.m11 ^ 2 / (1 - h) by ring,
              show T.m21 / (1 + h) * T.m21 = T.m21 ^ 2 / (1 + h) by ring]
  have c12 : T.m11 * T.m12 / (1 - h) + T.m21 * T.m22 / (1 + h) = 0 := by
    have h1 := congrArg Mat2.m12 hL; dsimp [Mat2.mul, diagInvMat] at h1
    linarith [show T.m11 / (1 - h) * T.m12 = T.m11 * T.m12 / (1 - h) by ring,
              show T.m21 / (1 + h) * T.m22 = T.m21 * T.m22 / (1 + h) by ring]
  have c22 : T.m12 ^ 2 / (1 - h) + T.m22 ^ 2 / (1 + h) = 1 := by
    have h1 := congrArg Mat2.m22 hL; dsimp [Mat2.mul, diagInvMat] at h1
    linarith [show T.m12 / (1 - h) * T.m12 = T.m12 ^ 2 / (1 - h) by ring,
              show T.m22 / (1 + h) * T.m22 = T.m22 ^ 2 / (1 + h) by ring]
  dsimp [Mat2.act]
  calc
    (T.m11 * g.1 + T.m12 * g.2) ^ 2 / (1 - h) + (T.m21 * g.1 + T.m22 * g.2) ^ 2 / (1 + h)
        = (T.m11 ^ 2 / (1 - h) + T.m21 ^ 2 / (1 + h)) * g.1 ^ 2 +
          2 * (T.m11 * T.m12 / (1 - h) + T.m21 * T.m22 / (1 + h)) * g.1 * g.2 +
          (T.m12 ^ 2 / (1 - h) + T.m22 ^ 2 / (1 + h)) * g.2 ^ 2 := by ring
    _ = g.1 ^ 2 + g.2 ^ 2 := by rw [c11, c12, c22]; ring

/-- Linear part `x ↦ σ T x` of `diagCoord σ T b`. -/
def diagLinearMap (σ : ℝ) (T : Mat2) : Plane →ₗ[ℝ] Plane where
  toFun x := (σ * (T.act x).1, σ * (T.act x).2)
  map_add' x y := by dsimp [Mat2.act]; ext <;> ring
  map_smul' c x := by dsimp [Mat2.act]; ext <;> simp <;> ring

/-- Inverse affine map `y ↦ (1 / σ) T⁻¹ (y + b)` of `diagCoord σ T b`. -/
def diagInvCoord (σ h : ℝ) (T : Mat2) (b y : Plane) : Plane :=
  ((1 / σ) * ((diagInvMat h T).act (y.1 + b.1, y.2 + b.2)).1,
   (1 / σ) * ((diagInvMat h T).act (y.1 + b.1, y.2 + b.2)).2)

lemma diagCoord_comp_diagInvCoord {σ h : ℝ} {T : Mat2} (hσ : 0 < σ)
    (hh0 : -1 < h) (hh1 : h < 1)
    (hTT : T.mul T.transpose = { m11 := 1 - h, m12 := 0, m21 := 0, m22 := 1 + h })
    (b y : Plane) :
    diagCoord σ T b (diagInvCoord σ h T b y) = y := by
  have hσ_ne : σ ≠ 0 := ne_of_gt hσ
  have hR := mat2_mul_diagInvMat hh0 hh1 hTT
  have hact := Mat2.mul_act T (diagInvMat h T) (y.1 + b.1, y.2 + b.2)
  rw [hR] at hact
  unfold diagCoord diagInvCoord
  have hlin : T.act ((1 / σ) * ((diagInvMat h T).act (y.1 + b.1, y.2 + b.2)).1,
                     (1 / σ) * ((diagInvMat h T).act (y.1 + b.1, y.2 + b.2)).2) =
      ((1 / σ) * (T.act ((diagInvMat h T).act (y.1 + b.1, y.2 + b.2))).1,
       (1 / σ) * (T.act ((diagInvMat h T).act (y.1 + b.1, y.2 + b.2))).2) := by
    dsimp [Mat2.act]; ext <;> ring
  rw [hlin, ← hact]
  dsimp [Mat2.act]
  ext <;> field_simp [hσ_ne] <;> ring

lemma diagInvCoord_comp_diagCoord {σ h : ℝ} {T : Mat2} (hσ : 0 < σ)
    (hh0 : -1 < h) (hh1 : h < 1) (hdet : 0 < T.det)
    (hTT : T.mul T.transpose = { m11 := 1 - h, m12 := 0, m21 := 0, m22 := 1 + h })
    (b x : Plane) :
    diagInvCoord σ h T b (diagCoord σ T b x) = x := by
  have hσ_ne : σ ≠ 0 := ne_of_gt hσ
  have hL := diagInvMat_mul_mat2 hh0 hh1 hdet hTT
  have hact := Mat2.mul_act (diagInvMat h T) T x
  rw [hL] at hact
  unfold diagCoord diagInvCoord
  have hadd : (σ * (T.act x).1 - b.1 + b.1, σ * (T.act x).2 - b.2 + b.2) =
      (σ * (T.act x).1, σ * (T.act x).2) := by ext <;> ring
  rw [hadd]
  have hlin : (diagInvMat h T).act (σ * (T.act x).1, σ * (T.act x).2) =
      (σ * ((diagInvMat h T).act (T.act x)).1, σ * ((diagInvMat h T).act (T.act x)).2) := by
    dsimp [Mat2.act]; ext <;> ring
  rw [hlin, ← hact]
  dsimp [Mat2.act]
  ext <;> field_simp [hσ_ne] <;> ring

lemma det_diagLinearMap_ne_zero {σ h : ℝ} {T : Mat2} (hσ : 0 < σ)
    (hh0 : -1 < h) (hh1 : h < 1)
    (hTT : T.mul T.transpose = { m11 := 1 - h, m12 := 0, m21 := 0, m22 := 1 + h }) :
    LinearMap.det (diagLinearMap σ T) ≠ 0 := by
  let Linv := diagLinearMap (1 / σ) (diagInvMat h T)
  have hcomp : (diagLinearMap σ T).comp Linv = LinearMap.id := by
    apply LinearMap.ext
    intro y
    have h0 := diagCoord_comp_diagInvCoord hσ hh0 hh1 hTT (0, 0) y
    unfold diagCoord diagInvCoord at h0
    simp only [sub_zero, add_zero] at h0
    exact h0
  have hdet1 : LinearMap.det ((diagLinearMap σ T).comp Linv) = 1 := by
    rw [hcomp, LinearMap.det_id]
  rw [LinearMap.det_comp] at hdet1
  exact left_ne_zero_of_mul_eq_one hdet1

lemma map_diagCoord_volume {σ h : ℝ} {T : Mat2} (hσ : 0 < σ)
    (hh0 : -1 < h) (hh1 : h < 1)
    (hTT : T.mul T.transpose = { m11 := 1 - h, m12 := 0, m21 := 0, m22 := 1 + h })
    (b : Plane) :
    Measure.map (diagCoord σ T b) volume =
      ENNReal.ofReal |(LinearMap.det (diagLinearMap σ T))⁻¹| • (volume : Measure Plane) := by
  have hdet := det_diagLinearMap_ne_zero hσ hh0 hh1 hTT
  have hm1 : Measurable (fun y : Plane => y - b) := measurable_sub_const b
  have hm2 : Measurable ⇑(diagLinearMap σ T) :=
    (LinearMap.continuous_of_finiteDimensional (diagLinearMap σ T)).measurable
  have heq : diagCoord σ T b = (fun y : Plane => y - b) ∘ ⇑(diagLinearMap σ T) := by
    funext x; rfl
  have hcomp : Measure.map ((fun y : Plane => y - b) ∘ ⇑(diagLinearMap σ T)) volume =
      Measure.map (fun y : Plane => y - b) (Measure.map (⇑(diagLinearMap σ T)) volume) :=
    (Measure.map_map hm1 hm2).symm
  have : (volume : Measure Plane).IsAddHaarMeasure :=
    show ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure from inferInstance
  rw [heq, hcomp,
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet,
    Measure.map_smul, (measurePreserving_sub_right volume b).map_eq]
  exact hm1.aemeasurable

lemma quasiMeasurePreserving_diagCoord {σ h : ℝ} {T : Mat2} (hσ : 0 < σ)
    (hh0 : -1 < h) (hh1 : h < 1)
    (hTT : T.mul T.transpose = { m11 := 1 - h, m12 := 0, m21 := 0, m22 := 1 + h })
    (b : Plane) :
    QuasiMeasurePreserving (diagCoord σ T b) volume volume :=
  ⟨(contDiff_diagCoord σ T b).continuous.measurable, by
    rw [map_diagCoord_volume hσ hh0 hh1 hTT b]
    exact Measure.smul_absolutelyContinuous⟩

lemma volume_preimage_bartaCurveSet_eq_zero {σ h R₁ R₂ : ℝ} {T : Mat2}
    (hσ : 0 < σ) (hh0 : -1 < h) (hh1 : h < 1) (hR₁ : 0 < R₁)
    (hTT : T.mul T.transpose = { m11 := 1 - h, m12 := 0, m21 := 0, m22 := 1 + h })
    (b : Plane) :
    volume ((diagCoord σ T b) ⁻¹' bartaCurveSet R₁ R₂) = 0 := by
  have hcont : Continuous (diagCoord σ T b) := (contDiff_diagCoord σ T b).continuous
  have hmeas : MeasurableSet (bartaCurveSet R₁ R₂) :=
    (isClosed_bartaCurveSet R₁ R₂).measurableSet
  have hmap := map_diagCoord_volume hσ hh0 hh1 hTT b
  have happ : (Measure.map (diagCoord σ T b) volume) (bartaCurveSet R₁ R₂) =
      volume ((diagCoord σ T b) ⁻¹' bartaCurveSet R₁ R₂) :=
    Measure.map_apply hcont.measurable hmeas
  rw [← happ, hmap, Measure.smul_apply, smul_eq_mul, volume_bartaCurveSet_eq_zero hR₁, mul_zero]

lemma integral_comp_diagCoord_eq_zero {σ h : ℝ} {T : Mat2} (hσ : 0 < σ)
    (hh0 : -1 < h) (hh1 : h < 1)
    (hTT : T.mul T.transpose = { m11 := 1 - h, m12 := 0, m21 := 0, m22 := 1 + h })
    (b : Plane) {g : Plane → ℝ} (hgm : AEStronglyMeasurable g volume)
    (hint0 : ∫ y : Plane, g y = 0) :
    ∫ x : Plane, g (diagCoord σ T b x) = 0 := by
  have hcont : Continuous (diagCoord σ T b) := (contDiff_diagCoord σ T b).continuous
  have hmap := map_diagCoord_volume hσ hh0 hh1 hTT b
  have hgm' : AEStronglyMeasurable g (Measure.map (diagCoord σ T b) volume) := by
    rw [hmap]
    exact hgm.mono_ac Measure.smul_absolutelyContinuous
  rw [← integral_map hcont.measurable.aemeasurable hgm', hmap, integral_smul_measure,
    smul_eq_mul, hint0, mul_zero]

/-! ## 3. Two-Dimensional Piecewise-`C¹` Directional Integration by Parts on `H¹₀(Ω)` -/

/-- Directional integration by parts in `y₁` against `(S.u1 x)²` across `bartaCurveSet R₁ R₂`. -/
theorem integral_d1_mul_u1Sq_eq {Ω : Set Plane} (S : DirichletFirst3Spectrum Ω)
    {h R₁ R₂ : ℝ} {T : Mat2} (hh0 : -1 < h) (hh1 : h < 1) (hdet : 0 < T.det)
    (hR₁ : 0 < R₁)
    (hTT : T.mul T.transpose = { m11 := 1 - h, m12 := 0, m21 := 0, m22 := 1 + h })
    (b : Plane)
    {F dF : Plane → ℝ} (hF_cont : Continuous F)
    {BF : ℝ} (hBF : 0 ≤ BF) (hF_bdd : ∀ y, |F y| ≤ BF)
    (hdF_meas : AEStronglyMeasurable dF volume)
    {BdF : ℝ} (hBdF : 0 ≤ BdF) (hdF_bdd : ∀ y, |dF y| ≤ BdF)
    (hderiv : ∀ y, y ∉ bartaCurveSet R₁ R₂ → HasDerivAt (fun s => F (s, y.2)) (dF y) y.1) :
    (1 - h) * (∫ x : Plane, dF (diagCoord (ppwScale S) T b x) * (S.u1 x) ^ 2) =
      -2 * (∫ x : Plane, F (diagCoord (ppwScale S) T b x) * S.u1 x *
        ((T.act (S.du1 x)).1 / ppwScale S)) := by
  set σ := ppwScale S
  have hσ : 0 < σ := ppwScale_pos S
  have hσ_ne : σ ≠ 0 := ne_of_gt hσ
  have h1m_pos : 0 < 1 - h := by linarith
  have h1m_ne : 1 - h ≠ 0 := ne_of_gt h1m_pos
  set yMap : Plane → Plane := diagCoord σ T b
  set xMap : Plane → Plane := diagInvCoord σ h T b
  have hy_cont : Continuous yMap := (contDiff_diagCoord σ T b).continuous
  have hy_qmp : QuasiMeasurePreserving yMap volume volume :=
    quasiMeasurePreserving_diagCoord hσ hh0 hh1 hTT b
  have hx_diff : ContDiff ℝ 1 xMap := by
    unfold xMap diagInvCoord Mat2.act
    exact ContDiff.prodMk
      (contDiff_const.mul ((contDiff_const.mul (contDiff_fst.add contDiff_const)).add
        (contDiff_const.mul (contDiff_snd.add contDiff_const))))
      (contDiff_const.mul ((contDiff_const.mul (contDiff_fst.add contDiff_const)).add
        (contDiff_const.mul (contDiff_snd.add contDiff_const))))
  -- Step 1: exact identity for any C¹_c(Ω) test function φ
  have htest : ∀ φ : Plane → ℝ, IsTestFunction Ω φ →
      ∫ x : Plane, ((1 - h) * (dF (yMap x) * (φ x) ^ 2) +
        2 * (F (yMap x) * φ x * ((T.act (planeGrad φ x)).1 / σ))) = 0 := by
    intro φ hφ
    let ψ : Plane → ℝ := fun y => φ (xMap y)
    let d₁ψ : Plane → ℝ := fun y => (T.act (planeGrad φ (xMap y))).1 / (σ * (1 - h))
    have hψ_cd : ContDiff ℝ 1 ψ := hφ.1.comp hx_diff
    have hψ_cont : Continuous ψ := hψ_cd.continuous
    have hd₁ψ_cont : Continuous d₁ψ := by
      dsimp [d₁ψ, Mat2.act]
      exact (((continuous_const.mul ((continuous_planeGrad_fst hφ.1).comp hx_diff.continuous)).add
        (continuous_const.mul ((continuous_planeGrad_snd hφ.1).comp hx_diff.continuous))).div_const _)
    obtain ⟨Rx, hRx⟩ := Metric.isBounded_iff_subset_closedBall (0 : Plane) |>.mp hφ.2.1.isBounded
    let Rx' : ℝ := max Rx 0
    have hRx'_nn : 0 ≤ Rx' := le_max_right Rx 0
    let My : ℝ := 1 + σ * (|T.m11| + |T.m12| + |T.m21| + |T.m22|) * Rx' + |b.1| + |b.2|
    have hMy_pos : 0 < My := by dsimp [My]; positivity
    have hnot_tsupp : ∀ y : Plane, My ≤ |y.1| ∨ My ≤ |y.2| → xMap y ∉ tsupport φ := by
      intro y hy hmem
      have hball := hRx hmem
      rw [Metric.mem_closedBall, Prod.dist_eq, Prod.fst_zero, Prod.snd_zero,
        dist_zero_right, dist_zero_right, Real.norm_eq_abs, Real.norm_eq_abs] at hball
      have hx1 : |(xMap y).1| ≤ Rx' :=
        (le_max_left _ _).trans (hball.trans (le_max_left Rx 0))
      have hx2 : |(xMap y).2| ≤ Rx' :=
        (le_max_right _ _).trans (hball.trans (le_max_left Rx 0))
      have hy_eq : yMap (xMap y) = y := diagCoord_comp_diagInvCoord hσ hh0 hh1 hTT b y
      have hy1_lt : |y.1| < My := by
        rw [← hy_eq]
        dsimp [yMap, diagCoord, Mat2.act]
        have hstep1 : |σ * (T.m11 * (xMap y).1 + T.m12 * (xMap y).2) - b.1| ≤
            σ * (|T.m11| * |(xMap y).1| + |T.m12| * |(xMap y).2|) + |b.1| := by
          have h1 := abs_sub (σ * (T.m11 * (xMap y).1 + T.m12 * (xMap y).2)) b.1
          rw [abs_mul, abs_of_pos hσ] at h1
          have h2 := abs_add_le (T.m11 * (xMap y).1) (T.m12 * (xMap y).2)
          rw [abs_mul, abs_mul] at h2
          nlinarith [hσ]
        have hstep2 : σ * (|T.m11| * |(xMap y).1| + |T.m12| * |(xMap y).2|) ≤
            σ * (|T.m11| * Rx' + |T.m12| * Rx') := by
          refine mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_left hx1 (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hx2 (abs_nonneg _))) (le_of_lt hσ)
        have hstep3 : σ * (|T.m11| * Rx' + |T.m12| * Rx') + |b.1| < My := by
          dsimp [My]
          have : 0 ≤ σ * (|T.m21| + |T.m22|) * Rx' := by positivity
          have : 0 ≤ |b.2| := abs_nonneg b.2
          linarith
        linarith
      have hy2_lt : |y.2| < My := by
        rw [← hy_eq]
        dsimp [yMap, diagCoord, Mat2.act]
        have hstep1 : |σ * (T.m21 * (xMap y).1 + T.m22 * (xMap y).2) - b.2| ≤
            σ * (|T.m21| * |(xMap y).1| + |T.m22| * |(xMap y).2|) + |b.2| := by
          have h1 := abs_sub (σ * (T.m21 * (xMap y).1 + T.m22 * (xMap y).2)) b.2
          rw [abs_mul, abs_of_pos hσ] at h1
          have h2 := abs_add_le (T.m21 * (xMap y).1) (T.m22 * (xMap y).2)
          rw [abs_mul, abs_mul] at h2
          nlinarith [hσ]
        have hstep2 : σ * (|T.m21| * |(xMap y).1| + |T.m22| * |(xMap y).2|) ≤
            σ * (|T.m21| * Rx' + |T.m22| * Rx') := by
          refine mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_left hx1 (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hx2 (abs_nonneg _))) (le_of_lt hσ)
        have hstep3 : σ * (|T.m21| * Rx' + |T.m22| * Rx') + |b.2| < My := by
          dsimp [My]
          have : 0 ≤ σ * (|T.m11| + |T.m12|) * Rx' := by positivity
          have : 0 ≤ |b.1| := abs_nonneg b.1
          linarith
        linarith
      rcases hy with h1 | h2 <;> linarith
    have hψ_zero : ∀ y : Plane, My ≤ |y.1| ∨ My ≤ |y.2| → ψ y = 0 ∧ d₁ψ y = 0 := by
      intro y hy
      have hnot := hnot_tsupp y hy
      have hφ0 : φ (xMap y) = 0 := image_eq_zero_of_notMem_tsupport hnot
      have hev : φ =ᶠ[𝓝 (xMap y)] 0 := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with q hq
        exact image_eq_zero_of_notMem_tsupport hq
      have hfd0 : fderiv ℝ φ (xMap y) = 0 := by rw [hev.fderiv_eq]; simp
      have hpg0 : planeGrad φ (xMap y) = (0, 0) := by
        unfold planeGrad; rw [hfd0]; simp
      refine ⟨hφ0, ?_⟩
      dsimp [d₁ψ, Mat2.act]; rw [hpg0]; simp
    have hψ_deriv : ∀ y : Plane, HasDerivAt (fun s => ψ (s, y.2)) (d₁ψ y) y.1 := by
      intro y
      have hfd : HasFDerivAt φ (fderiv ℝ φ (xMap y)) (xMap y) :=
        (hφ.1.differentiable one_ne_zero (xMap y)).hasFDerivAt
      let v1 : Plane := (T.m11 / (σ * (1 - h)), T.m12 / (σ * (1 - h)))
      have hx_line : HasDerivAt (fun s : ℝ => xMap (s, y.2)) v1 y.1 := by
        unfold xMap diagInvCoord diagInvMat Mat2.act
        have h1 : HasDerivAt
            (fun s : ℝ => (1 / σ) * (T.m11 / (1 - h) * (s + b.1) + T.m21 / (1 + h) * (y.2 + b.2)))
            (T.m11 / (σ * (1 - h))) y.1 := by
          have ha := ((((hasDerivAt_id' y.1).add_const b.1).const_mul (T.m11 / (1 - h))).add_const
            (T.m21 / (1 + h) * (y.2 + b.2))).const_mul (1 / σ)
          refine ha.congr_deriv ?_
          field_simp [hσ_ne, h1m_ne]
        have h2 : HasDerivAt
            (fun s : ℝ => (1 / σ) * (T.m12 / (1 - h) * (s + b.1) + T.m22 / (1 + h) * (y.2 + b.2)))
            (T.m12 / (σ * (1 - h))) y.1 := by
          have ha := ((((hasDerivAt_id' y.1).add_const b.1).const_mul (T.m12 / (1 - h))).add_const
            (T.m22 / (1 + h) * (y.2 + b.2))).const_mul (1 / σ)
          refine ha.congr_deriv ?_
          field_simp [hσ_ne, h1m_ne]
        exact h1.prodMk h2
      have hcomp := hfd.comp_hasDerivAt y.1 hx_line
      refine hcomp.congr_deriv ?_
      rw [fderiv_eq_euclidDot_planeGrad]
      dsimp [v1, d₁ψ, euclidDot, Mat2.act]
      ring
    let G_y : Plane → ℝ := fun y =>
      (1 - h) * (dF y * (ψ y) ^ 2 + F y * (2 * ψ y * d₁ψ y))
    have hcs_ψ2 : HasCompactSupport (fun y : Plane => (ψ y) ^ 2) := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : Plane) My) (fun y hy => ?_)
      rw [Function.mem_support] at hy
      rw [Metric.mem_closedBall, Prod.dist_eq, Prod.fst_zero, Prod.snd_zero,
        dist_zero_right, dist_zero_right, Real.norm_eq_abs, Real.norm_eq_abs]
      by_contra hgt
      rw [not_le, lt_max_iff] at hgt
      have h0 : ψ y = 0 := (hψ_zero y (hgt.imp le_of_lt le_of_lt)).1
      exact hy (by rw [h0]; norm_num)
    have hcs_term2 : HasCompactSupport (fun y : Plane => F y * (2 * ψ y * d₁ψ y)) := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : Plane) My) (fun y hy => ?_)
      rw [Function.mem_support] at hy
      rw [Metric.mem_closedBall, Prod.dist_eq, Prod.fst_zero, Prod.snd_zero,
        dist_zero_right, dist_zero_right, Real.norm_eq_abs, Real.norm_eq_abs]
      by_contra hgt
      rw [not_le, lt_max_iff] at hgt
      have h0 : ψ y = 0 := (hψ_zero y (hgt.imp le_of_lt le_of_lt)).1
      exact hy (by rw [h0]; ring)
    have hint_ψ2 : Integrable (fun y : Plane => (ψ y) ^ 2) :=
      (hψ_cont.pow 2).integrable_of_hasCompactSupport hcs_ψ2
    have hint_t1 : Integrable (fun y : Plane => dF y * (ψ y) ^ 2) := by
      refine (hint_ψ2.const_mul BdF).mono'
        (hdF_meas.mul (hψ_cont.pow 2).aestronglyMeasurable) (ae_of_all _ (fun y => ?_))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (ψ y))]
      exact mul_le_mul_of_nonneg_right (hdF_bdd y) (sq_nonneg _)
    have hint_t2 : Integrable (fun y : Plane => F y * (2 * ψ y * d₁ψ y)) :=
      (hF_cont.mul ((continuous_const.mul hψ_cont).mul hd₁ψ_cont)).integrable_of_hasCompactSupport
        hcs_term2
    have hint_Gy : Integrable G_y := (integrable_add_pt hint_t1 hint_t2).const_mul (1 - h)
    have hGy_int0 : ∫ y : Plane, G_y y = 0 := by
      change (∫ y : ℝ × ℝ, G_y y ∂(volume.prod volume)) = 0
      rw [MeasureTheory.integral_prod_symm _ hint_Gy]
      have hslice_int : ∀ᵐ y₂ : ℝ, Integrable (fun y₁ : ℝ => G_y (y₁, y₂)) :=
        hint_Gy.prod_left_ae
      have hslice_zero : ∀ᵐ y₂ : ℝ, ∫ y₁ : ℝ, G_y (y₁, y₂) = 0 := by
        filter_upwards [hslice_int] with y₂ hint_s
        let g : ℝ → ℝ := fun s => (1 - h) * (F (s, y₂) * (ψ (s, y₂)) ^ 2)
        have hg_cont : Continuous g :=
          continuous_const.mul ((hF_cont.comp (Continuous.prodMk_left y₂)).mul
            ((hψ_cont.comp (Continuous.prodMk_left y₂)).pow 2))
        have hg_zero : ∀ s : ℝ, My ≤ |s| → g s = 0 := by
          intro s hs
          have h0 := (hψ_zero (s, y₂) (Or.inl hs)).1
          dsimp [g]; rw [h0]; ring
        have hg'_zero : ∀ s : ℝ, My < |s| → G_y (s, y₂) = 0 := by
          intro s hs
          have h0 := hψ_zero (s, y₂) (Or.inl (le_of_lt hs))
          dsimp [G_y]; rw [h0.1, h0.2]; ring
        have hmem_E : ∀ {E : Finset ℝ},
            (∀ s : ℝ, (s, y₂) ∈ bartaCurveSet R₁ R₂ → s ∈ E) →
            ∫ y₁ : ℝ, G_y (y₁, y₂) = 0 := by
          intro E hE_mem
          have hg_deriv : ∀ s : ℝ, s ∉ (E : Set ℝ) → HasDerivAt g (G_y (s, y₂)) s := by
            intro s hs
            have hnot_curve : (s, y₂) ∉ bartaCurveSet R₁ R₂ :=
              fun hc => hs (Finset.mem_coe.mpr (hE_mem s hc))
            have hdF_s := hderiv (s, y₂) hnot_curve
            have hdψ_s := hψ_deriv (s, y₂)
            have hdψ2 : HasDerivAt (fun t => (ψ (t, y₂)) ^ 2) (2 * ψ (s, y₂) * d₁ψ (s, y₂)) s := by
              have hm := hdψ_s.mul hdψ_s
              refine (hm.congr_deriv (by ring)).congr_of_eventuallyEq
                (Eventually.of_forall (fun t => sq (ψ (t, y₂))))
            exact ((hdF_s.mul hdψ2).const_mul (1 - h)).congr_deriv rfl
          exact integral_eq_zero_of_hasDerivAt_off_finset E hMy_pos hg_cont hg_zero hg'_zero hg_deriv hint_s
        exact hmem_E (E := bartaChordFinsetX R₁ R₂ y₂)
          (fun s hc => mem_bartaChordFinsetX_of_curve hR₁ (y := (s, y₂)) hc)
      rw [integral_congr_ae hslice_zero, integral_zero]
    have hpull := integral_comp_diagCoord_eq_zero hσ hh0 hh1 hTT b
      hint_Gy.aestronglyMeasurable hGy_int0
    refine Eq.trans (integral_congr_ae (ae_of_all _ (fun x => ?_))) hpull
    have hinv : xMap (yMap x) = x := diagInvCoord_comp_diagCoord hσ hh0 hh1 hdet hTT b x
    dsimp [G_y, ψ, d₁ψ, yMap]
    rw [hinv]
    field_simp [hσ_ne, h1m_ne]
  -- Step 2: pass from φ_n → S.u1 in H¹(ℝ²)
  rcases S.memH1_u1.approx with ⟨φ, hφ, hu_lim, hg1_lim, hg2_lim⟩
  have hint_u2 : Integrable (fun x : Plane => (S.u1 x) ^ 2) := S.memH1_u1.integrable_sq
  have hm_v1 : AEStronglyMeasurable (fun x : Plane => (T.act (S.du1 x)).1 / σ) volume := by
    have h := ((S.memH1_u1.aestronglyMeasurable_grad_fst.const_mul T.m11).add
      (S.memH1_u1.aestronglyMeasurable_grad_snd.const_mul T.m12)).const_mul (1 / σ)
    exact h.congr (ae_of_all _ (fun x => by dsimp [Mat2.act]; ring))
  have hm_vn : ∀ n : ℕ,
      AEStronglyMeasurable (fun x : Plane => (T.act (planeGrad (φ n) x)).1 / σ) volume := by
    intro n
    exact ((((continuous_const.mul (continuous_planeGrad_fst (hφ n).1)).add
      (continuous_const.mul (continuous_planeGrad_snd (hφ n).1))).div_const σ)).aestronglyMeasurable
  have hint_LHS : Integrable (fun x : Plane => dF (yMap x) * (S.u1 x) ^ 2) := by
    refine (hint_u2.const_mul BdF).mono'
      ((hdF_meas.comp_quasiMeasurePreserving hy_qmp).mul (S.memH1_u1.aestronglyMeasurable_val.pow 2))
      (ae_of_all _ (fun x => ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (S.u1 x))]
    exact mul_le_mul_of_nonneg_right (hdF_bdd (yMap x)) (sq_nonneg _)
  have hint_v1_sq : Integrable (fun x : Plane => ((T.act (S.du1 x)).1 / σ) ^ 2) := by
    have h1 := S.memH1_u1.integrable_grad_fst_sq
    have h2 := S.memH1_u1.integrable_grad_snd_sq
    refine ((integrable_add_pt (h1.const_mul (2 * T.m11 ^ 2))
      (h2.const_mul (2 * T.m12 ^ 2))).div_const (σ ^ 2)).mono' (hm_v1.pow 2)
      (ae_of_all _ (fun x => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), div_pow]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg σ)
    dsimp [Mat2.act]
    nlinarith [sq_nonneg (T.m11 * (S.du1 x).1 - T.m12 * (S.du1 x).2)]
  have hint_u_v1 : Integrable (fun x : Plane => |S.u1 x * ((T.act (S.du1 x)).1 / σ)|) :=
    integrable_abs_mul_of_integrable_sq S.memH1_u1.aestronglyMeasurable_val hm_v1 hint_u2 hint_v1_sq
  have hint_RHS : Integrable (fun x : Plane => F (yMap x) * S.u1 x * ((T.act (S.du1 x)).1 / σ)) := by
    refine (hint_u_v1.const_mul BF).mono'
      (((hF_cont.comp hy_cont).aestronglyMeasurable.mul S.memH1_u1.aestronglyMeasurable_val).mul hm_v1)
      (ae_of_all _ (fun x => ?_))
    rw [Real.norm_eq_abs, mul_assoc, abs_mul]
    exact mul_le_mul_of_nonneg_right (hF_bdd (yMap x)) (abs_nonneg _)
  have ht_sqrt : ∀ {f : ℕ → ℝ} {c : ℝ}, Tendsto f atTop (𝓝 c) →
      Tendsto (fun n => Real.sqrt (f n)) atTop (𝓝 (Real.sqrt c)) :=
    fun hf => (Real.continuous_sqrt.tendsto _).comp hf
  have hint_vn2_all : ∀ n : ℕ,
      Integrable (fun x : Plane => ((T.act (planeGrad (φ n) x)).1 / σ) ^ 2) := by
    intro n
    have h1 := (hφ n).integrable_fderiv_sq (1, 0)
    have h2 := (hφ n).integrable_fderiv_sq (0, 1)
    refine ((integrable_add_pt (h1.const_mul (2 * T.m11 ^ 2))
      (h2.const_mul (2 * T.m12 ^ 2))).div_const (σ ^ 2)).mono' ((hm_vn n).pow 2)
      (ae_of_all _ (fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), div_pow]
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg σ)
        have e1 : (planeGrad (φ n) x).1 = fderiv ℝ (φ n) x (1, 0) := rfl
        have e2 : (planeGrad (φ n) x).2 = fderiv ℝ (φ n) x (0, 1) := rfl
        dsimp [Mat2.act]; rw [e1, e2]
        exact sq_lin_comb_le T.m11 T.m12 (fderiv ℝ (φ n) x (1, 0)) (fderiv ℝ (φ n) x (0, 1))))
  have hLHS_tend :
      Tendsto (fun n => ∫ x : Plane, dF (yMap x) * (φ n x) ^ 2) atTop
        (𝓝 (∫ x : Plane, dF (yMap x) * (S.u1 x) ^ 2)) := by
    apply tendsto_of_abs_sub_tendsto_zero
    have hsum_lim : Tendsto (fun n =>
        BdF * (Real.sqrt (∫ x : Plane, (φ n x - S.u1 x) ^ 2) *
          Real.sqrt ((2 * ∫ x : Plane, (φ n x - S.u1 x) ^ 2) +
            (8 * ∫ x : Plane, (S.u1 x) ^ 2))))
        atTop (𝓝 0) := by
      have h0 : BdF * (Real.sqrt 0 *
          Real.sqrt (2 * 0 + (8 * ∫ x : Plane, (S.u1 x) ^ 2))) = 0 := by simp
      rw [← h0]
      exact (tendsto_const_nhds (x := BdF)).mul ((ht_sqrt hu_lim).mul
        (ht_sqrt ((hu_lim.const_mul 2).add
          (tendsto_const_nhds (x := 8 * ∫ x : Plane, (S.u1 x) ^ 2)))))
    refine squeeze_zero (fun _ => abs_nonneg _) (fun n => ?_) hsum_lim
    have hint_φ2 : Integrable (fun x : Plane => (φ n x) ^ 2) := (hφ n).integrable_sq
    have hint_dF_φ2 : Integrable (fun x : Plane => dF (yMap x) * (φ n x) ^ 2) := by
      refine (hint_φ2.const_mul BdF).mono'
        ((hdF_meas.comp_quasiMeasurePreserving hy_qmp).mul
          ((hφ n).1.continuous.aestronglyMeasurable.pow 2))
        (ae_of_all _ (fun x => ?_))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (φ n x))]
      exact mul_le_mul_of_nonneg_right (hdF_bdd (yMap x)) (sq_nonneg _)
    rw [← integral_sub hint_dF_φ2 hint_LHS]
    have hint_sub2 : Integrable (fun x : Plane => (φ n x - S.u1 x) ^ 2) :=
      ((integrable_add_pt hint_φ2 hint_u2).const_mul 2).mono'
        (((hφ n).1.continuous.aestronglyMeasurable.sub S.memH1_u1.aestronglyMeasurable_val).pow 2)
        (ae_of_all _ (fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          nlinarith [sq_nonneg (φ n x + S.u1 x)]))
    have hint_add2 : Integrable (fun x : Plane => (φ n x + S.u1 x) ^ 2) :=
      ((integrable_add_pt hint_φ2 hint_u2).const_mul 2).mono'
        (((hφ n).1.continuous.aestronglyMeasurable.add S.memH1_u1.aestronglyMeasurable_val).pow 2)
        (ae_of_all _ (fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          nlinarith [sq_nonneg (φ n x - S.u1 x)]))
    have hdiff_int : Integrable (fun x : Plane => |φ n x - S.u1 x| * |φ n x + S.u1 x|) := by
      have h := integrable_abs_mul_of_integrable_sq
        ((hφ n).1.continuous.aestronglyMeasurable.sub S.memH1_u1.aestronglyMeasurable_val)
        ((hφ n).1.continuous.aestronglyMeasurable.add S.memH1_u1.aestronglyMeasurable_val)
        hint_sub2 hint_add2
      exact h.congr (ae_of_all _ (fun x => abs_mul _ _))
    have h1 : |∫ x : Plane, (dF (yMap x) * (φ n x) ^ 2 - dF (yMap x) * (S.u1 x) ^ 2)| ≤
        BdF * ∫ x : Plane, |φ n x - S.u1 x| * |φ n x + S.u1 x| := by
      calc
        |∫ x : Plane, (dF (yMap x) * (φ n x) ^ 2 - dF (yMap x) * (S.u1 x) ^ 2)|
            ≤ ∫ x : Plane, |dF (yMap x) * (φ n x) ^ 2 - dF (yMap x) * (S.u1 x) ^ 2| :=
              abs_integral_le_integral_abs
        _ ≤ ∫ x : Plane, BdF * (|φ n x - S.u1 x| * |φ n x + S.u1 x|) := by
              refine integral_mono (integrable_sub_pt hint_dF_φ2 hint_LHS).abs
                (hdiff_int.const_mul BdF) (fun x => ?_)
              have hfac : dF (yMap x) * (φ n x) ^ 2 - dF (yMap x) * (S.u1 x) ^ 2 =
                  dF (yMap x) * ((φ n x - S.u1 x) * (φ n x + S.u1 x)) := by ring
              rw [hfac, abs_mul, abs_mul]
              exact mul_le_mul_of_nonneg_right (hdF_bdd (yMap x)) (by positivity)
        _ = BdF * ∫ x : Plane, |φ n x - S.u1 x| * |φ n x + S.u1 x| := integral_const_mul _ _
    have hcs := sq_integral_abs_mul_le
      ((hφ n).1.continuous.aestronglyMeasurable.sub S.memH1_u1.aestronglyMeasurable_val)
      ((hφ n).1.continuous.aestronglyMeasurable.add S.memH1_u1.aestronglyMeasurable_val)
      hint_sub2 hint_add2
    have hcs' : (∫ x : Plane, |φ n x - S.u1 x| * |φ n x + S.u1 x|) ^ 2 ≤
        (∫ x : Plane, (φ n x - S.u1 x) ^ 2) * (∫ x : Plane, (φ n x + S.u1 x) ^ 2) := by
      rwa [show (fun x : Plane => |φ n x - S.u1 x| * |φ n x + S.u1 x|) =
        fun x => |(φ n x - S.u1 x) * (φ n x + S.u1 x)| by ext x; exact (abs_mul _ _).symm]
    have hsum_le : ∫ x : Plane, (φ n x + S.u1 x) ^ 2 ≤
        (2 * ∫ x : Plane, (φ n x - S.u1 x) ^ 2) + (8 * ∫ x : Plane, (S.u1 x) ^ 2) := by
      have heq : (2 * ∫ x : Plane, (φ n x - S.u1 x) ^ 2) + (8 * ∫ x : Plane, (S.u1 x) ^ 2) =
          ∫ x : Plane, (2 * (φ n x - S.u1 x) ^ 2 + 8 * (S.u1 x) ^ 2) := by
        rw [integral_add (hint_sub2.const_mul 2) (hint_u2.const_mul 8),
          integral_const_mul, integral_const_mul]
      rw [heq]
      exact integral_mono hint_add2
        (integrable_add_pt (hint_sub2.const_mul 2) (hint_u2.const_mul 8))
        (fun x => by nlinarith [sq_nonneg (φ n x - 3 * S.u1 x)])
    have hprod_le : ∫ x : Plane, |φ n x - S.u1 x| * |φ n x + S.u1 x| ≤
        Real.sqrt (∫ x : Plane, (φ n x - S.u1 x) ^ 2) *
          Real.sqrt ((2 * ∫ x : Plane, (φ n x - S.u1 x) ^ 2) +
            (8 * ∫ x : Plane, (S.u1 x) ^ 2)) := by
      have hnn : 0 ≤ ∫ x : Plane, |φ n x - S.u1 x| * |φ n x + S.u1 x| :=
        integral_nonneg (fun _ => by positivity)
      rw [← Real.sqrt_sq hnn, ← Real.sqrt_mul (integral_nonneg (fun _ => sq_nonneg _))]
      exact Real.sqrt_le_sqrt (hcs'.trans (mul_le_mul_of_nonneg_left hsum_le
        (integral_nonneg (fun _ => sq_nonneg _))))
    exact h1.trans (mul_le_mul_of_nonneg_left hprod_le hBdF)
  have hRHS_tend :
      Tendsto (fun n => ∫ x : Plane, F (yMap x) * φ n x * ((T.act (planeGrad (φ n) x)).1 / σ))
        atTop (𝓝 (∫ x : Plane, F (yMap x) * S.u1 x * ((T.act (S.du1 x)).1 / σ))) := by
    let v1_n : ℕ → Plane → ℝ := fun n x => (T.act (planeGrad (φ n) x)).1 / σ
    let v1 : Plane → ℝ := fun x => (T.act (S.du1 x)).1 / σ
    have hv1_lim : Tendsto (fun n => ∫ x : Plane, (v1_n n x - v1 x) ^ 2) atTop (𝓝 0) := by
      have hup : Tendsto (fun n =>
          (2 * T.m11 ^ 2 / σ ^ 2) * (∫ x : Plane, ((planeGrad (φ n) x).1 - (S.du1 x).1) ^ 2) +
          (2 * T.m12 ^ 2 / σ ^ 2) * (∫ x : Plane, ((planeGrad (φ n) x).2 - (S.du1 x).2) ^ 2))
          atTop (𝓝 0) := by
        simpa using (hg1_lim.const_mul (2 * T.m11 ^ 2 / σ ^ 2)).add
          (hg2_lim.const_mul (2 * T.m12 ^ 2 / σ ^ 2))
      refine squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) (fun n => ?_) hup
      have hint1 : Integrable (fun x : Plane => ((planeGrad (φ n) x).1 - (S.du1 x).1) ^ 2) := by
        have hφ1 := (hφ n).integrable_fderiv_sq (1, 0)
        refine ((integrable_add_pt hφ1 S.memH1_u1.integrable_grad_fst_sq).const_mul 2).mono'
          (((continuous_planeGrad_fst (hφ n).1).aestronglyMeasurable.sub
            S.memH1_u1.aestronglyMeasurable_grad_fst).pow 2)
          (ae_of_all _ (fun x => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            have heq : (planeGrad (φ n) x).1 = fderiv ℝ (φ n) x (1, 0) := rfl
            rw [heq]; nlinarith [sq_nonneg (fderiv ℝ (φ n) x (1, 0) + (S.du1 x).1)]))
      have hint2 : Integrable (fun x : Plane => ((planeGrad (φ n) x).2 - (S.du1 x).2) ^ 2) := by
        have hφ2 := (hφ n).integrable_fderiv_sq (0, 1)
        refine ((integrable_add_pt hφ2 S.memH1_u1.integrable_grad_snd_sq).const_mul 2).mono'
          (((continuous_planeGrad_snd (hφ n).1).aestronglyMeasurable.sub
            S.memH1_u1.aestronglyMeasurable_grad_snd).pow 2)
          (ae_of_all _ (fun x => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            have heq : (planeGrad (φ n) x).2 = fderiv ℝ (φ n) x (0, 1) := rfl
            rw [heq]; nlinarith [sq_nonneg (fderiv ℝ (φ n) x (0, 1) + (S.du1 x).2)]))
      have hpt_v : ∀ x : Plane, (v1_n n x - v1 x) ^ 2 ≤
          (2 * T.m11 ^ 2 / σ ^ 2) * ((planeGrad (φ n) x).1 - (S.du1 x).1) ^ 2 +
          (2 * T.m12 ^ 2 / σ ^ 2) * ((planeGrad (φ n) x).2 - (S.du1 x).2) ^ 2 := by
        intro x
        dsimp [v1_n, v1, Mat2.act]
        have hnum : ((T.m11 * (planeGrad (φ n) x).1 + T.m12 * (planeGrad (φ n) x).2) / σ -
            (T.m11 * (S.du1 x).1 + T.m12 * (S.du1 x).2) / σ) ^ 2 =
            (T.m11 * ((planeGrad (φ n) x).1 - (S.du1 x).1) +
             T.m12 * ((planeGrad (φ n) x).2 - (S.du1 x).2)) ^ 2 / σ ^ 2 := by
          field_simp [hσ_ne]; ring
        rw [hnum]
        have hle_num := sq_lin_comb_le T.m11 T.m12
          ((planeGrad (φ n) x).1 - (S.du1 x).1) ((planeGrad (φ n) x).2 - (S.du1 x).2)
        have hdiv := div_le_div_of_nonneg_right hle_num (sq_nonneg σ)
        linarith [show (2 * T.m11 ^ 2 * ((planeGrad (φ n) x).1 - (S.du1 x).1) ^ 2 +
          2 * T.m12 ^ 2 * ((planeGrad (φ n) x).2 - (S.du1 x).2) ^ 2) / σ ^ 2 =
          (2 * T.m11 ^ 2 / σ ^ 2) * ((planeGrad (φ n) x).1 - (S.du1 x).1) ^ 2 +
          (2 * T.m12 ^ 2 / σ ^ 2) * ((planeGrad (φ n) x).2 - (S.du1 x).2) ^ 2 by ring]
      have hint_vdiff : Integrable (fun x : Plane => (v1_n n x - v1 x) ^ 2) :=
        (integrable_add_pt (hint1.const_mul _) (hint2.const_mul _)).mono'
          (((hm_vn n).sub hm_v1).pow 2)
          (ae_of_all _ (fun x => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt_v x))
      have heq_int :
          (2 * T.m11 ^ 2 / σ ^ 2) * (∫ x : Plane, ((planeGrad (φ n) x).1 - (S.du1 x).1) ^ 2) +
          (2 * T.m12 ^ 2 / σ ^ 2) * (∫ x : Plane, ((planeGrad (φ n) x).2 - (S.du1 x).2) ^ 2) =
          ∫ x : Plane, ((2 * T.m11 ^ 2 / σ ^ 2) * ((planeGrad (φ n) x).1 - (S.du1 x).1) ^ 2 +
            (2 * T.m12 ^ 2 / σ ^ 2) * ((planeGrad (φ n) x).2 - (S.du1 x).2) ^ 2) := by
        rw [integral_add (hint1.const_mul _) (hint2.const_mul _),
          integral_const_mul, integral_const_mul]
      rw [heq_int]
      exact integral_mono hint_vdiff (integrable_add_pt (hint1.const_mul _) (hint2.const_mul _)) hpt_v
    apply tendsto_of_abs_sub_tendsto_zero
    have hub : Tendsto (fun n =>
        BF * (Real.sqrt (∫ x : Plane, (φ n x - S.u1 x) ^ 2) *
                Real.sqrt ((2 * ∫ x : Plane, (v1_n n x - v1 x) ^ 2) +
                  (2 * ∫ x : Plane, (v1 x) ^ 2)) +
              Real.sqrt (∫ x : Plane, (S.u1 x) ^ 2) *
                Real.sqrt (∫ x : Plane, (v1_n n x - v1 x) ^ 2)))
        atTop (𝓝 0) := by
      have h0 : BF * (Real.sqrt 0 * Real.sqrt (2 * 0 + (2 * ∫ x : Plane, (v1 x) ^ 2)) +
          Real.sqrt (∫ x : Plane, (S.u1 x) ^ 2) * Real.sqrt 0) = 0 := by simp
      rw [← h0]
      exact (tendsto_const_nhds (x := BF)).mul
        (((ht_sqrt hu_lim).mul (ht_sqrt ((hv1_lim.const_mul 2).add
          (tendsto_const_nhds (x := 2 * ∫ x : Plane, (v1 x) ^ 2))))).add
          ((tendsto_const_nhds (x := Real.sqrt (∫ x : Plane, (S.u1 x) ^ 2))).mul
            (ht_sqrt hv1_lim)))
    refine squeeze_zero (fun _ => abs_nonneg _) (fun n => ?_) hub
    have hint_φ2 : Integrable (fun x : Plane => (φ n x) ^ 2) := (hφ n).integrable_sq
    have hint_vn2 : Integrable (fun x : Plane => (v1_n n x) ^ 2) := hint_vn2_all n
    have hint_φ_vn : Integrable (fun x : Plane => F (yMap x) * φ n x * v1_n n x) := by
      have huv := integrable_abs_mul_of_integrable_sq
        (hφ n).1.continuous.aestronglyMeasurable (hm_vn n) hint_φ2 hint_vn2
      refine (huv.const_mul BF).mono'
        (((hF_cont.comp hy_cont).aestronglyMeasurable.mul (hφ n).1.continuous.aestronglyMeasurable).mul
          (hm_vn n))
        (ae_of_all _ (fun x => by
          rw [Real.norm_eq_abs, mul_assoc, abs_mul]
          exact mul_le_mul_of_nonneg_right (hF_bdd (yMap x)) (abs_nonneg _)))
    rw [← integral_sub hint_φ_vn hint_RHS]
    have hint_sub_u2 : Integrable (fun x : Plane => (φ n x - S.u1 x) ^ 2) :=
      ((integrable_add_pt hint_φ2 hint_u2).const_mul 2).mono'
        (((hφ n).1.continuous.aestronglyMeasurable.sub S.memH1_u1.aestronglyMeasurable_val).pow 2)
        (ae_of_all _ (fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          nlinarith [sq_nonneg (φ n x + S.u1 x)]))
    have hint_sub_v2 : Integrable (fun x : Plane => (v1_n n x - v1 x) ^ 2) :=
      ((integrable_add_pt hint_vn2 hint_v1_sq).const_mul 2).mono' (((hm_vn n).sub hm_v1).pow 2)
        (ae_of_all _ (fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          nlinarith [sq_nonneg (v1_n n x + v1 x)]))
    have hp1 : Integrable (fun x : Plane => |φ n x - S.u1 x| * |v1_n n x|) :=
      (integrable_abs_mul_of_integrable_sq (f := fun x => φ n x - S.u1 x) (g := fun x => v1_n n x)
        ((hφ n).1.continuous.aestronglyMeasurable.sub S.memH1_u1.aestronglyMeasurable_val)
        (hm_vn n) hint_sub_u2 hint_vn2).congr (ae_of_all _ (fun _ => abs_mul _ _))
    have hp2 : Integrable (fun x : Plane => |S.u1 x| * |v1_n n x - v1 x|) :=
      (integrable_abs_mul_of_integrable_sq (f := S.u1) (g := fun x => v1_n n x - v1 x)
        S.memH1_u1.aestronglyMeasurable_val ((hm_vn n).sub hm_v1) hint_u2 hint_sub_v2).congr
        (ae_of_all _ (fun _ => abs_mul _ _))
    have h1 : |∫ x : Plane, (F (yMap x) * φ n x * v1_n n x - F (yMap x) * S.u1 x * v1 x)| ≤
        BF * ((∫ x : Plane, |φ n x - S.u1 x| * |v1_n n x|) +
              (∫ x : Plane, |S.u1 x| * |v1_n n x - v1 x|)) := by
      calc
        |∫ x : Plane, (F (yMap x) * φ n x * v1_n n x - F (yMap x) * S.u1 x * v1 x)|
            ≤ ∫ x : Plane, |F (yMap x) * φ n x * v1_n n x - F (yMap x) * S.u1 x * v1 x| :=
              abs_integral_le_integral_abs
        _ ≤ ∫ x : Plane, BF * (|φ n x - S.u1 x| * |v1_n n x| + |S.u1 x| * |v1_n n x - v1 x|) := by
              refine integral_mono (integrable_sub_pt hint_φ_vn hint_RHS).abs
                ((integrable_add_pt hp1 hp2).const_mul BF) (fun x => ?_)
              have hfac : F (yMap x) * φ n x * v1_n n x - F (yMap x) * S.u1 x * v1 x =
                  F (yMap x) * ((φ n x - S.u1 x) * v1_n n x + S.u1 x * (v1_n n x - v1 x)) := by ring
              rw [hfac, abs_mul]
              have htri := (abs_add_le ((φ n x - S.u1 x) * v1_n n x) (S.u1 x * (v1_n n x - v1 x))).trans
                (by rw [abs_mul, abs_mul])
              exact mul_le_mul (hF_bdd (yMap x)) htri (abs_nonneg _) hBF
        _ = BF * ((∫ x : Plane, |φ n x - S.u1 x| * |v1_n n x|) +
              (∫ x : Plane, |S.u1 x| * |v1_n n x - v1 x|)) := by
              rw [integral_const_mul, integral_add hp1 hp2]
    have hcs1 := sq_integral_abs_mul_le (f := fun x => φ n x - S.u1 x) (g := fun x => v1_n n x)
      ((hφ n).1.continuous.aestronglyMeasurable.sub S.memH1_u1.aestronglyMeasurable_val)
      (hm_vn n) hint_sub_u2 hint_vn2
    have hcs1' : (∫ x : Plane, |φ n x - S.u1 x| * |v1_n n x|) ^ 2 ≤
        (∫ x : Plane, (φ n x - S.u1 x) ^ 2) * (∫ x : Plane, (v1_n n x) ^ 2) := by
      rwa [show (fun x : Plane => |φ n x - S.u1 x| * |v1_n n x|) =
        fun x => |(φ n x - S.u1 x) * v1_n n x| by ext x; exact (abs_mul _ _).symm]
    have hcs2 := sq_integral_abs_mul_le (f := S.u1) (g := fun x => v1_n n x - v1 x)
      S.memH1_u1.aestronglyMeasurable_val ((hm_vn n).sub hm_v1) hint_u2 hint_sub_v2
    have hcs2' : (∫ x : Plane, |S.u1 x| * |v1_n n x - v1 x|) ^ 2 ≤
        (∫ x : Plane, (S.u1 x) ^ 2) * (∫ x : Plane, (v1_n n x - v1 x) ^ 2) := by
      rwa [show (fun x : Plane => |S.u1 x| * |v1_n n x - v1 x|) =
        fun x => |S.u1 x * (v1_n n x - v1 x)| by ext x; exact (abs_mul _ _).symm]
    have hvn_le : ∫ x : Plane, (v1_n n x) ^ 2 ≤
        (2 * ∫ x : Plane, (v1_n n x - v1 x) ^ 2) + (2 * ∫ x : Plane, (v1 x) ^ 2) := by
      have heq : (2 * ∫ x : Plane, (v1_n n x - v1 x) ^ 2) + (2 * ∫ x : Plane, (v1 x) ^ 2) =
          ∫ x : Plane, (2 * (v1_n n x - v1 x) ^ 2 + 2 * (v1 x) ^ 2) := by
        rw [integral_add (hint_sub_v2.const_mul 2) (hint_v1_sq.const_mul 2),
          integral_const_mul, integral_const_mul]
      rw [heq]
      exact integral_mono hint_vn2
        (integrable_add_pt (hint_sub_v2.const_mul 2) (hint_v1_sq.const_mul 2))
        (fun x => by nlinarith [sq_nonneg (v1_n n x - 2 * v1 x)])
    have hb1 : ∫ x : Plane, |φ n x - S.u1 x| * |v1_n n x| ≤
        Real.sqrt (∫ x : Plane, (φ n x - S.u1 x) ^ 2) *
          Real.sqrt ((2 * ∫ x : Plane, (v1_n n x - v1 x) ^ 2) +
            (2 * ∫ x : Plane, (v1 x) ^ 2)) := by
      rw [← Real.sqrt_sq (integral_nonneg (fun _ => by positivity)),
        ← Real.sqrt_mul (integral_nonneg (fun _ => sq_nonneg _))]
      exact Real.sqrt_le_sqrt (hcs1'.trans (mul_le_mul_of_nonneg_left hvn_le
        (integral_nonneg (fun _ => sq_nonneg _))))
    have hb2 : ∫ x : Plane, |S.u1 x| * |v1_n n x - v1 x| ≤
        Real.sqrt (∫ x : Plane, (S.u1 x) ^ 2) *
          Real.sqrt (∫ x : Plane, (v1_n n x - v1 x) ^ 2) := by
      rw [← Real.sqrt_sq (integral_nonneg (fun _ => by positivity)),
        ← Real.sqrt_mul (integral_nonneg (fun _ => sq_nonneg _))]
      exact Real.sqrt_le_sqrt hcs2'
    exact h1.trans (mul_le_mul_of_nonneg_left (add_le_add hb1 hb2) hBF)
  have hcomb_tend := (hLHS_tend.const_mul (1 - h)).add (hRHS_tend.const_mul 2)
  have hzero_seq : ∀ n : ℕ,
      (1 - h) * (∫ x : Plane, dF (yMap x) * (φ n x) ^ 2) +
        2 * (∫ x : Plane, F (yMap x) * φ n x * ((T.act (planeGrad (φ n) x)).1 / σ)) = 0 := by
    intro n
    have hint_φ2 : Integrable (fun x : Plane => (φ n x) ^ 2) := (hφ n).integrable_sq
    have hint_a0 : Integrable (fun x : Plane => dF (yMap x) * (φ n x) ^ 2) := by
      refine (hint_φ2.const_mul BdF).mono'
        ((hdF_meas.comp_quasiMeasurePreserving hy_qmp).mul
          ((hφ n).1.continuous.aestronglyMeasurable.pow 2))
        (ae_of_all _ (fun x => ?_))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (φ n x))]
      exact mul_le_mul_of_nonneg_right (hdF_bdd (yMap x)) (sq_nonneg _)
    have hint_a : Integrable (fun x : Plane => (1 - h) * (dF (yMap x) * (φ n x) ^ 2)) :=
      hint_a0.const_mul (1 - h)
    have hint_vn2 : Integrable (fun x : Plane => ((T.act (planeGrad (φ n) x)).1 / σ) ^ 2) :=
      hint_vn2_all n
    have hint_b0 : Integrable (fun x : Plane =>
        F (yMap x) * φ n x * ((T.act (planeGrad (φ n) x)).1 / σ)) := by
      have huv := integrable_abs_mul_of_integrable_sq
        (hφ n).1.continuous.aestronglyMeasurable (hm_vn n) hint_φ2 hint_vn2
      refine (huv.const_mul BF).mono'
        (((hF_cont.comp hy_cont).aestronglyMeasurable.mul (hφ n).1.continuous.aestronglyMeasurable).mul
          (hm_vn n))
        (ae_of_all _ (fun x => ?_))
      rw [Real.norm_eq_abs, mul_assoc, abs_mul]
      exact mul_le_mul_of_nonneg_right (hF_bdd (yMap x)) (abs_nonneg _)
    have hint_b : Integrable (fun x : Plane =>
        2 * (F (yMap x) * φ n x * ((T.act (planeGrad (φ n) x)).1 / σ))) :=
      hint_b0.const_mul 2
    have heq_ab :
        (1 - h) * (∫ x : Plane, dF (yMap x) * (φ n x) ^ 2) +
          2 * (∫ x : Plane, F (yMap x) * φ n x * ((T.act (planeGrad (φ n) x)).1 / σ)) =
        ∫ x : Plane, ((1 - h) * (dF (yMap x) * (φ n x) ^ 2) +
          2 * (F (yMap x) * φ n x * ((T.act (planeGrad (φ n) x)).1 / σ))) := by
      rw [integral_add hint_a hint_b, integral_const_mul, integral_const_mul]
    rw [heq_ab]
    exact htest (φ n) (hφ n)
  have hconst : (1 - h) * (∫ x : Plane, dF (yMap x) * (S.u1 x) ^ 2) +
      2 * (∫ x : Plane, F (yMap x) * S.u1 x * ((T.act (S.du1 x)).1 / σ)) = 0 := by
    have ht0 : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop
        (𝓝 ((1 - h) * (∫ x : Plane, dF (yMap x) * (S.u1 x) ^ 2) +
          2 * (∫ x : Plane, F (yMap x) * S.u1 x * ((T.act (S.du1 x)).1 / σ)))) :=
      hcomb_tend.congr hzero_seq
    exact tendsto_nhds_unique ht0 tendsto_const_nhds
  linarith

/-- Directional integration by parts in `y₂` against `(S.u1 x)²` across `bartaCurveSet R₁ R₂`,
obtained from `integral_d1_mul_u1Sq_eq` via the `+90°` principal-axis rotation
`(y₁, y₂) ↦ (y₂, -y₁)`. -/
theorem integral_d2_mul_u1Sq_eq {Ω : Set Plane} (S : DirichletFirst3Spectrum Ω)
    {h R₁ R₂ : ℝ} {T : Mat2} (hh0 : -1 < h) (hh1 : h < 1) (hdet : 0 < T.det)
    (hR₂ : 0 < R₂)
    (hTT : T.mul T.transpose = { m11 := 1 - h, m12 := 0, m21 := 0, m22 := 1 + h })
    (b : Plane)
    {F dF : Plane → ℝ} (hF_cont : Continuous F)
    {BF : ℝ} (hBF : 0 ≤ BF) (hF_bdd : ∀ y, |F y| ≤ BF)
    (hdF_meas : AEStronglyMeasurable dF volume)
    {BdF : ℝ} (hBdF : 0 ≤ BdF) (hdF_bdd : ∀ y, |dF y| ≤ BdF)
    (hderiv : ∀ y, y ∉ bartaCurveSet R₁ R₂ → HasDerivAt (fun s => F (y.1, s)) (dF y) y.2) :
    (1 + h) * (∫ x : Plane, dF (diagCoord (ppwScale S) T b x) * (S.u1 x) ^ 2) =
      -2 * (∫ x : Plane, F (diagCoord (ppwScale S) T b x) * S.u1 x *
        ((T.act (S.du1 x)).2 / ppwScale S)) := by
  let T' : Mat2 := { m11 := T.m21, m12 := T.m22, m21 := -T.m11, m22 := -T.m12 }
  let b' : Plane := (b.2, -b.1)
  let rot : Plane → Plane := fun z => (-z.2, z.1)
  have hrot_cont : Continuous rot := (continuous_snd.neg).prodMk continuous_fst
  have hrot_qmp : QuasiMeasurePreserving rot volume volume := by
    let rotL : Plane →ₗ[ℝ] Plane :=
      { toFun := rot
        map_add' := fun x y => by dsimp [rot]; ext <;> ring
        map_smul' := fun c x => by dsimp [rot]; ext <;> simp }
    have hdet_rot : LinearMap.det rotL ≠ 0 := by
      have hcomp : rotL.comp (rotL.comp (rotL.comp rotL)) = LinearMap.id := by
        apply LinearMap.ext; intro p; dsimp [rotL, rot]; ext <;> ring
      have hd : LinearMap.det (rotL.comp (rotL.comp (rotL.comp rotL))) = 1 := by
        rw [hcomp, LinearMap.det_id]
      rw [LinearMap.det_comp, LinearMap.det_comp, LinearMap.det_comp] at hd
      exact left_ne_zero_of_mul_eq_one hd
    refine ⟨hrot_cont.measurable, ?_⟩
    have : (volume : Measure Plane).IsAddHaarMeasure :=
      show ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure from inferInstance
    change Measure.map (⇑rotL) volume ≪ volume
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet_rot]
    exact Measure.smul_absolutelyContinuous
  have hdet' : 0 < T'.det := by
    have heq : T'.det = T.det := by dsimp [T', Mat2.det]; ring
    rwa [heq]
  have hTT' : T'.mul T'.transpose = { m11 := 1 - (-h), m12 := 0, m21 := 0, m22 := 1 + (-h) } := by
    have e11 : T.m11 ^ 2 + T.m12 ^ 2 = 1 - h := by
      have := congrArg Mat2.m11 hTT; dsimp [Mat2.mul, Mat2.transpose] at this; linarith
    have e12 : T.m11 * T.m21 + T.m12 * T.m22 = 0 := by
      have := congrArg Mat2.m12 hTT; dsimp [Mat2.mul, Mat2.transpose] at this; linarith
    have e22 : T.m21 ^ 2 + T.m22 ^ 2 = 1 + h := by
      have := congrArg Mat2.m22 hTT; dsimp [Mat2.mul, Mat2.transpose] at this; linarith
    dsimp [T', Mat2.mul, Mat2.transpose]
    congr 1 <;> linarith
  have hstep := integral_d1_mul_u1Sq_eq S (h := -h) (R₁ := R₂) (R₂ := R₁) (T := T')
    (by linarith) (by linarith) hdet' hR₂ hTT' b'
    (F := fun z => F (rot z)) (dF := fun z => dF (rot z))
    (hF_cont.comp hrot_cont) hBF (fun z => hF_bdd (rot z))
    (hdF_meas.comp_quasiMeasurePreserving hrot_qmp) hBdF (fun z => hdF_bdd (rot z))
    (fun z hz => by
      have hnot : rot z ∉ bartaCurveSet R₁ R₂ := by
        intro hc
        apply hz
        unfold bartaCurveSet at hc ⊢
        dsimp [rot] at hc
        rcases hc with h1 | h2
        · left; linarith
        · right
          have : (-z.2 / R₁) ^ 2 = (z.2 / R₁) ^ 2 := by ring
          linarith
      exact hderiv (rot z) hnot)
  have hrot_diag : ∀ x : Plane,
      rot (diagCoord (ppwScale S) T' b' x) = diagCoord (ppwScale S) T b x := by
    intro x
    dsimp [rot, diagCoord, T', b', Mat2.act]
    ext <;> ring
  have hact_eq : ∀ x : Plane, (T'.act (S.du1 x)).1 = (T.act (S.du1 x)).2 := by
    intro x; dsimp [T', Mat2.act]
  simpa only [sub_neg_eq_add, hrot_diag, hact_eq] using hstep

/-! ## 4. Anisotropic Piecewise-`C¹` Weak Barta Theorem and Trial Energy Bound -/

/-- Structure packaging a globally `C¹` non-negative weight `w` and continuous piecewise-`C¹`
vector field `(U₁, U₂)` across `bartaCurveSet R₁ R₂`. -/
structure AnisotropicBartaWitness (R₁ R₂ : ℝ) where
  w : Plane → ℝ
  w11 : Plane → ℝ
  w22 : Plane → ℝ
  U1 : Plane → ℝ
  U2 : Plane → ℝ
  dU1 : Plane → ℝ
  dU2 : Plane → ℝ
  hR₁ : 0 < R₁
  hR₂ : 0 < R₂
  contDiff_w : ContDiff ℝ 1 w
  w_nonneg : ∀ y, 0 ≤ w y
  w_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ y,
    |w y| ≤ B ∧ |(planeGrad w y).1| ≤ B ∧ |(planeGrad w y).2| ≤ B
  meas_w11 : AEStronglyMeasurable w11 volume
  meas_w22 : AEStronglyMeasurable w22 volume
  w2_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ y, |w11 y| ≤ B ∧ |w22 y| ≤ B
  deriv_w11 : ∀ y, y ∉ bartaCurveSet R₁ R₂ →
    HasDerivAt (fun s => (planeGrad w (s, y.2)).1) (w11 y) y.1
  deriv_w22 : ∀ y, y ∉ bartaCurveSet R₁ R₂ →
    HasDerivAt (fun s => (planeGrad w (y.1, s)).2) (w22 y) y.2
  cont_U1 : Continuous U1
  cont_U2 : Continuous U2
  U_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ y, |U1 y| ≤ B ∧ |U2 y| ≤ B
  meas_dU1 : AEStronglyMeasurable dU1 volume
  meas_dU2 : AEStronglyMeasurable dU2 volume
  dU_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ y, |dU1 y| ≤ B ∧ |dU2 y| ≤ B
  deriv_U1 : ∀ y, y ∉ bartaCurveSet R₁ R₂ → HasDerivAt (fun s => U1 (s, y.2)) (dU1 y) y.1
  deriv_U2 : ∀ y, y ∉ bartaCurveSet R₁ R₂ → HasDerivAt (fun s => U2 (y.1, s)) (dU2 y) y.2
  U_zero_of_w_zero : ∀ y, w y = 0 → U1 y = 0 ∧ U2 y = 0
  quot_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ y, (U1 y) ^ 2 / w y ≤ B ∧ (U2 y) ^ 2 / w y ≤ B

/-- **Anisotropic Piecewise-`C¹` Weak Barta Inequality**. -/
theorem anisotropic_weak_barta_nonneg {Ω : Set Plane} (S : DirichletFirst3Spectrum Ω)
    {h R₁ R₂ : ℝ} {T : Mat2} (hh0 : 0 ≤ h) (hh1 : h < 1) (hdet : 0 < T.det)
    (hTT : T.mul T.transpose = { m11 := 1 - h, m12 := 0, m21 := 0, m22 := 1 + h })
    (b : Plane) (W : AnisotropicBartaWitness R₁ R₂) :
    0 ≤ ∫ x : Plane,
      (firstZeroBesselJ0 ^ 2 * W.w (diagCoord (ppwScale S) T b x) +
        (1 / 2 : ℝ) * ((1 - h) * W.w11 (diagCoord (ppwScale S) T b x) +
                       (1 + h) * W.w22 (diagCoord (ppwScale S) T b x)) +
        (1 - h) * (W.dU1 (diagCoord (ppwScale S) T b x) +
          (W.U1 (diagCoord (ppwScale S) T b x)) ^ 2 / W.w (diagCoord (ppwScale S) T b x)) +
        (1 + h) * (W.dU2 (diagCoord (ppwScale S) T b x) +
          (W.U2 (diagCoord (ppwScale S) T b x)) ^ 2 / W.w (diagCoord (ppwScale S) T b x))) *
        (S.u1 x) ^ 2 := by
  set σ := ppwScale S
  have hσ : 0 < σ := ppwScale_pos S
  have hσ_ne : σ ≠ 0 := ne_of_gt hσ
  have hh_m1 : -1 < h := by linarith
  have h1m_pos : 0 < 1 - h := by linarith
  have h1p_pos : 0 < 1 + h := by linarith
  set yMap : Plane → Plane := diagCoord σ T b
  have hy_cd : ContDiff ℝ 1 yMap := contDiff_diagCoord σ T b
  have hy_cont : Continuous yMap := hy_cd.continuous
  have hy_qmp : QuasiMeasurePreserving yMap volume volume :=
    quasiMeasurePreserving_diagCoord hσ hh_m1 hh1 hTT b
  let wX : Plane → ℝ := fun x => W.w (yMap x)
  have hwX_cd : ContDiff ℝ 1 wX := W.contDiff_w.comp hy_cd
  have hmem_wu := memH1Zero_mul_contDiff S.isBounded_domain S.memH1_u1 hwX_cd
  have heigen := S.weak_eigen_u1 _ _ hmem_wu
  have hσ2 : σ ^ 2 * firstZeroBesselJ0 ^ 2 = S.lam1 := by
    rw [ppwScale_sq S]
    have hj0_ne : firstZeroBesselJ0 ≠ 0 := ne_of_gt firstZeroBesselJ0_mem_and_bounds.1
    field_simp [hj0_ne]
  let v1 : Plane → ℝ := fun x => (T.act (S.du1 x)).1 / σ
  let v2 : Plane → ℝ := fun x => (T.act (S.du1 x)).2 / σ
  have hm_v1 : AEStronglyMeasurable v1 volume := by
    have h := ((S.memH1_u1.aestronglyMeasurable_grad_fst.const_mul T.m11).add
      (S.memH1_u1.aestronglyMeasurable_grad_snd.const_mul T.m12)).const_mul (1 / σ)
    exact h.congr (ae_of_all _ (fun x => by dsimp [v1, Mat2.act]; ring))
  have hm_v2 : AEStronglyMeasurable v2 volume := by
    have h := ((S.memH1_u1.aestronglyMeasurable_grad_fst.const_mul T.m21).add
      (S.memH1_u1.aestronglyMeasurable_grad_snd.const_mul T.m22)).const_mul (1 / σ)
    exact h.congr (ae_of_all _ (fun x => by dsimp [v2, Mat2.act]; ring))
  rcases W.w_bdd with ⟨Bw, hBw, hw_bdd⟩
  rcases W.w2_bdd with ⟨Bw2, hBw2, hw2_bdd⟩
  rcases W.U_bdd with ⟨BU, hBU, hU_bdd⟩
  rcases W.dU_bdd with ⟨BdU, hBdU, hdU_bdd⟩
  rcases W.quot_bdd with ⟨Bq, hBq, hquot_bdd⟩
  have hint_u2 : Integrable (fun x : Plane => (S.u1 x) ^ 2) := S.memH1_u1.integrable_sq
  have hint_du2 : Integrable (fun x : Plane => (S.du1 x).1 ^ 2 + (S.du1 x).2 ^ 2) :=
    integrable_add_pt S.memH1_u1.integrable_grad_fst_sq S.memH1_u1.integrable_grad_snd_sq
  have hint_w_v : Integrable (fun x : Plane =>
      W.w (yMap x) * ((v1 x) ^ 2 / (1 - h) + (v2 x) ^ 2 / (1 + h))) := by
    have heq_fn : (fun x : Plane => W.w (yMap x) * ((v1 x) ^ 2 / (1 - h) + (v2 x) ^ 2 / (1 + h))) =
        fun x => (1 / σ ^ 2) * (W.w (yMap x) * ((S.du1 x).1 ^ 2 + (S.du1 x).2 ^ 2)) := by
      ext x
      have hnorm := anisotropic_normSq_eq hh_m1 hh1 hdet hTT (S.du1 x)
      dsimp [v1, v2]
      have hdiv : ((T.act (S.du1 x)).1 / σ) ^ 2 / (1 - h) +
          ((T.act (S.du1 x)).2 / σ) ^ 2 / (1 + h) =
          (1 / σ ^ 2) * ((T.act (S.du1 x)).1 ^ 2 / (1 - h) +
            (T.act (S.du1 x)).2 ^ 2 / (1 + h)) := by
        field_simp [hσ_ne, ne_of_gt h1m_pos, ne_of_gt h1p_pos]
      rw [hdiv, hnorm]; ring
    rw [heq_fn]
    refine ((hint_du2.const_mul Bw).mono'
      (hwX_cd.continuous.aestronglyMeasurable.mul
        ((S.memH1_u1.aestronglyMeasurable_grad_fst.pow 2).add
          (S.memH1_u1.aestronglyMeasurable_grad_snd.pow 2)))
      (ae_of_all _ (fun x => by
        change |W.w (yMap x) * ((S.du1 x).1 ^ 2 + (S.du1 x).2 ^ 2)| ≤
          Bw * ((S.du1 x).1 ^ 2 + (S.du1 x).2 ^ 2)
        rw [abs_mul, abs_of_nonneg (add_nonneg (sq_nonneg (S.du1 x).1) (sq_nonneg (S.du1 x).2))]
        exact mul_le_mul_of_nonneg_right (hw_bdd (yMap x)).1 (by positivity)))).const_mul _
  have hint_v1_sq : Integrable (fun x : Plane => (v1 x) ^ 2) := by
    refine ((integrable_add_pt (S.memH1_u1.integrable_grad_fst_sq.const_mul (2 * T.m11 ^ 2))
      (S.memH1_u1.integrable_grad_snd_sq.const_mul (2 * T.m12 ^ 2))).div_const (σ ^ 2)).mono'
      (hm_v1.pow 2)
      (ae_of_all _ (fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        dsimp [v1, Mat2.act]; rw [div_pow]
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg σ)
        nlinarith [sq_nonneg (T.m11 * (S.du1 x).1 - T.m12 * (S.du1 x).2)]))
  have hint_v2_sq : Integrable (fun x : Plane => (v2 x) ^ 2) := by
    refine ((integrable_add_pt (S.memH1_u1.integrable_grad_fst_sq.const_mul (2 * T.m21 ^ 2))
      (S.memH1_u1.integrable_grad_snd_sq.const_mul (2 * T.m22 ^ 2))).div_const (σ ^ 2)).mono'
      (hm_v2.pow 2)
      (ae_of_all _ (fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        dsimp [v2, Mat2.act]; rw [div_pow]
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg σ)
        nlinarith [sq_nonneg (T.m21 * (S.du1 x).1 - T.m22 * (S.du1 x).2)]))
  have hint_uv1 := integrable_abs_mul_of_integrable_sq S.memH1_u1.aestronglyMeasurable_val
    hm_v1 hint_u2 hint_v1_sq
  have hint_uv2 := integrable_abs_mul_of_integrable_sq S.memH1_u1.aestronglyMeasurable_val
    hm_v2 hint_u2 hint_v2_sq
  have hint_dw1_uv1 : Integrable (fun x : Plane => (planeGrad W.w (yMap x)).1 * S.u1 x * v1 x) :=
    (hint_uv1.const_mul Bw).mono'
      ((((continuous_planeGrad_fst W.contDiff_w).comp hy_cont).aestronglyMeasurable.mul
        S.memH1_u1.aestronglyMeasurable_val).mul hm_v1)
      (ae_of_all _ (fun x => by
        rw [Real.norm_eq_abs, mul_assoc, abs_mul]
        exact mul_le_mul_of_nonneg_right (hw_bdd (yMap x)).2.1 (abs_nonneg _)))
  have hint_dw2_uv2 : Integrable (fun x : Plane => (planeGrad W.w (yMap x)).2 * S.u1 x * v2 x) :=
    (hint_uv2.const_mul Bw).mono'
      ((((continuous_planeGrad_snd W.contDiff_w).comp hy_cont).aestronglyMeasurable.mul
        S.memH1_u1.aestronglyMeasurable_val).mul hm_v2)
      (ae_of_all _ (fun x => by
        rw [Real.norm_eq_abs, mul_assoc, abs_mul]
        exact mul_le_mul_of_nonneg_right (hw_bdd (yMap x)).2.2 (abs_nonneg _)))
  have hint_w_u2 : Integrable (fun x : Plane => W.w (yMap x) * (S.u1 x) ^ 2) :=
    integrable_cont_mul_u1Sq S hwX_cd.continuous
  have hgs_scaled :
      (∫ x : Plane, W.w (yMap x) * ((v1 x) ^ 2 / (1 - h) + (v2 x) ^ 2 / (1 + h))) +
      (∫ x : Plane, (planeGrad W.w (yMap x)).1 * S.u1 x * v1 x) +
      (∫ x : Plane, (planeGrad W.w (yMap x)).2 * S.u1 x * v2 x) =
      firstZeroBesselJ0 ^ 2 * (∫ x : Plane, W.w (yMap x) * (S.u1 x) ^ 2) := by
    rw [← integral_add hint_w_v hint_dw1_uv1,
      ← integral_add (integrable_add_pt hint_w_v hint_dw1_uv1) hint_dw2_uv2]
    have hpt : (fun x : Plane =>
        W.w (yMap x) * ((v1 x) ^ 2 / (1 - h) + (v2 x) ^ 2 / (1 + h)) +
          (planeGrad W.w (yMap x)).1 * S.u1 x * v1 x +
          (planeGrad W.w (yMap x)).2 * S.u1 x * v2 x) =
        fun x => (1 / σ ^ 2) * euclidDot (S.du1 x) (mulWeakGrad wX S.u1 S.du1 x) := by
      ext x
      have hnorm := anisotropic_normSq_eq hh_m1 hh1 hdet hTT (S.du1 x)
      have hpg := planeGrad_comp_diagCoord W.contDiff_w σ T b x
      unfold mulWeakGrad wX euclidDot
      rw [hpg]
      dsimp [v1, v2, yMap, Mat2.act] at hnorm ⊢
      have hdiv : ((T.m11 * (S.du1 x).1 + T.m12 * (S.du1 x).2) / σ) ^ 2 / (1 - h) +
          ((T.m21 * (S.du1 x).1 + T.m22 * (S.du1 x).2) / σ) ^ 2 / (1 + h) =
          (1 / σ ^ 2) * ((S.du1 x).1 ^ 2 + (S.du1 x).2 ^ 2) := by
        rw [ ← hnorm]
        field_simp [hσ_ne, ne_of_gt h1m_pos, ne_of_gt h1p_pos]
      have hlin : (planeGrad W.w (diagCoord σ T b x)).1 * S.u1 x *
            ((T.m11 * (S.du1 x).1 + T.m12 * (S.du1 x).2) / σ) +
          (planeGrad W.w (diagCoord σ T b x)).2 * S.u1 x *
            ((T.m21 * (S.du1 x).1 + T.m22 * (S.du1 x).2) / σ) =
          (1 / σ ^ 2) * ((S.du1 x).1 * (S.u1 x *
            (σ * (T.m11 * (planeGrad W.w (diagCoord σ T b x)).1 +
                  T.m21 * (planeGrad W.w (diagCoord σ T b x)).2))) +
            (S.du1 x).2 * (S.u1 x *
            (σ * (T.m12 * (planeGrad W.w (diagCoord σ T b x)).1 +
                  T.m22 * (planeGrad W.w (diagCoord σ T b x)).2)))) := by
        field_simp [hσ_ne]; ring
      linear_combination (W.w (diagCoord σ T b x)) * hdiv + hlin
    rw [hpt, integral_const_mul, heigen, ← hσ2]
    have hrw : (∫ p : Plane, S.u1 p * (wX p * S.u1 p)) =
        ∫ x : Plane, W.w (yMap x) * (S.u1 x) ^ 2 :=
      integral_congr_ae (ae_of_all _ (fun x => by dsimp [wX]; ring))
    rw [hrw]
    field_simp [hσ_ne]
  have hibp_w1 := integral_d1_mul_u1Sq_eq S hh_m1 hh1 hdet W.hR₁ hTT b
    (continuous_planeGrad_fst W.contDiff_w) hBw (fun y => (hw_bdd y).2.1)
    W.meas_w11 hBw2 (fun y => (hw2_bdd y).1) W.deriv_w11
  have hibp_w2 := integral_d2_mul_u1Sq_eq S hh_m1 hh1 hdet W.hR₂ hTT b
    (continuous_planeGrad_snd W.contDiff_w) hBw (fun y => (hw_bdd y).2.2)
    W.meas_w22 hBw2 (fun y => (hw2_bdd y).2) W.deriv_w22
  have hibp_U1 := integral_d1_mul_u1Sq_eq S hh_m1 hh1 hdet W.hR₁ hTT b
    W.cont_U1 hBU (fun y => (hU_bdd y).1) W.meas_dU1 hBdU (fun y => (hdU_bdd y).1) W.deriv_U1
  have hibp_U2 := integral_d2_mul_u1Sq_eq S hh_m1 hh1 hdet W.hR₂ hTT b
    W.cont_U2 hBU (fun y => (hU_bdd y).2) W.meas_dU2 hBdU (fun y => (hdU_bdd y).2) W.deriv_U2
  have hint_U1_uv1 : Integrable (fun x : Plane => W.U1 (yMap x) * S.u1 x * v1 x) :=
    (hint_uv1.const_mul BU).mono'
      (((W.cont_U1.comp hy_cont).aestronglyMeasurable.mul S.memH1_u1.aestronglyMeasurable_val).mul hm_v1)
      (ae_of_all _ (fun x => by
        rw [Real.norm_eq_abs, mul_assoc, abs_mul]
        exact mul_le_mul_of_nonneg_right (hU_bdd (yMap x)).1 (abs_nonneg _)))
  have hint_U2_uv2 : Integrable (fun x : Plane => W.U2 (yMap x) * S.u1 x * v2 x) :=
    (hint_uv2.const_mul BU).mono'
      (((W.cont_U2.comp hy_cont).aestronglyMeasurable.mul S.memH1_u1.aestronglyMeasurable_val).mul hm_v2)
      (ae_of_all _ (fun x => by
        rw [Real.norm_eq_abs, mul_assoc, abs_mul]
        exact mul_le_mul_of_nonneg_right (hU_bdd (yMap x)).2 (abs_nonneg _)))
  have hm_q1 : AEStronglyMeasurable (fun x : Plane => (W.U1 (yMap x)) ^ 2 / W.w (yMap x)) volume :=
    ((((W.cont_U1.comp hy_cont).pow 2).measurable.div hwX_cd.continuous.measurable)).aestronglyMeasurable
  have hm_q2 : AEStronglyMeasurable (fun x : Plane => (W.U2 (yMap x)) ^ 2 / W.w (yMap x)) volume :=
    ((((W.cont_U2.comp hy_cont).pow 2).measurable.div hwX_cd.continuous.measurable)).aestronglyMeasurable
  have hint_q1 : Integrable (fun x : Plane => ((W.U1 (yMap x)) ^ 2 / W.w (yMap x)) * (S.u1 x) ^ 2) := by
    refine (hint_u2.const_mul Bq).mono'
      (hm_q1.mul (S.memH1_u1.aestronglyMeasurable_val.pow 2))
      (ae_of_all _ (fun x => by
        have hq_nn : 0 ≤ (W.U1 (yMap x)) ^ 2 / W.w (yMap x) :=
          div_nonneg (sq_nonneg _) (W.w_nonneg _)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hq_nn, abs_of_nonneg (sq_nonneg (S.u1 x))]
        exact mul_le_mul_of_nonneg_right (hquot_bdd (yMap x)).1 (sq_nonneg _)))
  have hint_q2 : Integrable (fun x : Plane => ((W.U2 (yMap x)) ^ 2 / W.w (yMap x)) * (S.u1 x) ^ 2) := by
    refine (hint_u2.const_mul Bq).mono'
      (hm_q2.mul (S.memH1_u1.aestronglyMeasurable_val.pow 2))
      (ae_of_all _ (fun x => by
        have hq_nn : 0 ≤ (W.U2 (yMap x)) ^ 2 / W.w (yMap x) :=
          div_nonneg (sq_nonneg _) (W.w_nonneg _)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hq_nn, abs_of_nonneg (sq_nonneg (S.u1 x))]
        exact mul_le_mul_of_nonneg_right (hquot_bdd (yMap x)).2 (sq_nonneg _)))
  have hsq_int :
      0 ≤ (∫ x : Plane, W.w (yMap x) * ((v1 x) ^ 2 / (1 - h) + (v2 x) ^ 2 / (1 + h))) -
          2 * (∫ x : Plane, W.U1 (yMap x) * S.u1 x * v1 x) -
          2 * (∫ x : Plane, W.U2 (yMap x) * S.u1 x * v2 x) +
          (1 - h) * (∫ x : Plane, ((W.U1 (yMap x)) ^ 2 / W.w (yMap x)) * (S.u1 x) ^ 2) +
          (1 + h) * (∫ x : Plane, ((W.U2 (yMap x)) ^ 2 / W.w (yMap x)) * (S.u1 x) ^ 2) := by
    have j1 := hint_U1_uv1.const_mul 2
    have j2 := hint_U2_uv2.const_mul 2
    have j3 := hint_q1.const_mul (1 - h)
    have j4 := hint_q2.const_mul (1 + h)
    rw [← integral_const_mul 2 (fun x => W.U1 (yMap x) * S.u1 x * v1 x),
        ← integral_const_mul 2 (fun x => W.U2 (yMap x) * S.u1 x * v2 x),
        ← integral_const_mul (1 - h), ← integral_const_mul (1 + h),
        ← integral_sub hint_w_v j1,
        ← integral_sub (integrable_sub_pt hint_w_v j1) j2,
        ← integral_add (integrable_sub_pt (integrable_sub_pt hint_w_v j1) j2) j3,
        ← integral_add (integrable_add_pt (integrable_sub_pt (integrable_sub_pt hint_w_v j1) j2) j3) j4]
    refine integral_nonneg (fun x => ?_)
    change 0 ≤
      W.w (yMap x) * ((v1 x) ^ 2 / (1 - h) + (v2 x) ^ 2 / (1 + h)) -
        2 * (W.U1 (yMap x) * S.u1 x * v1 x) -
        2 * (W.U2 (yMap x) * S.u1 x * v2 x) +
        (1 - h) * (((W.U1 (yMap x)) ^ 2 / W.w (yMap x)) * (S.u1 x) ^ 2) +
        (1 + h) * (((W.U2 (yMap x)) ^ 2 / W.w (yMap x)) * (S.u1 x) ^ 2)
    by_cases hw0 : W.w (yMap x) = 0
    · obtain ⟨hu10, hu20⟩ := W.U_zero_of_w_zero (yMap x) hw0
      rw [hw0, hu10, hu20]; simp
    · have hw_pos : 0 < W.w (yMap x) := lt_of_le_of_ne (W.w_nonneg (yMap x)) (Ne.symm hw0)
      have hsq1 : 0 ≤ (W.w (yMap x) * v1 x - (1 - h) * W.U1 (yMap x) * S.u1 x) ^ 2 /
          ((1 - h) * W.w (yMap x)) :=
        div_nonneg (sq_nonneg _) (mul_nonneg (le_of_lt h1m_pos) (le_of_lt hw_pos))
      have hsq2 : 0 ≤ (W.w (yMap x) * v2 x - (1 + h) * W.U2 (yMap x) * S.u1 x) ^ 2 /
          ((1 + h) * W.w (yMap x)) :=
        div_nonneg (sq_nonneg _) (mul_nonneg (le_of_lt h1p_pos) (le_of_lt hw_pos))
      have hid1 : (W.w (yMap x) * v1 x - (1 - h) * W.U1 (yMap x) * S.u1 x) ^ 2 /
          ((1 - h) * W.w (yMap x)) =
          W.w (yMap x) * ((v1 x) ^ 2 / (1 - h)) - 2 * (W.U1 (yMap x) * S.u1 x * v1 x) +
            (1 - h) * (((W.U1 (yMap x)) ^ 2 / W.w (yMap x)) * (S.u1 x) ^ 2) := by
        field_simp [ne_of_gt h1m_pos, hw0]; ring
      have hid2 : (W.w (yMap x) * v2 x - (1 + h) * W.U2 (yMap x) * S.u1 x) ^ 2 /
          ((1 + h) * W.w (yMap x)) =
          W.w (yMap x) * ((v2 x) ^ 2 / (1 + h)) - 2 * (W.U2 (yMap x) * S.u1 x * v2 x) +
            (1 + h) * (((W.U2 (yMap x)) ^ 2 / W.w (yMap x)) * (S.u1 x) ^ 2) := by
        field_simp [ne_of_gt h1p_pos, hw0]; ring
      linarith
  have hint_w11 : Integrable (fun x : Plane => W.w11 (yMap x) * (S.u1 x) ^ 2) :=
    (hint_u2.const_mul Bw2).mono'
      ((W.meas_w11.comp_quasiMeasurePreserving hy_qmp).mul (S.memH1_u1.aestronglyMeasurable_val.pow 2))
      (ae_of_all _ (fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (S.u1 x))]
        exact mul_le_mul_of_nonneg_right (hw2_bdd (yMap x)).1 (sq_nonneg _)))
  have hint_w22 : Integrable (fun x : Plane => W.w22 (yMap x) * (S.u1 x) ^ 2) :=
    (hint_u2.const_mul Bw2).mono'
      ((W.meas_w22.comp_quasiMeasurePreserving hy_qmp).mul (S.memH1_u1.aestronglyMeasurable_val.pow 2))
      (ae_of_all _ (fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (S.u1 x))]
        exact mul_le_mul_of_nonneg_right (hw2_bdd (yMap x)).2 (sq_nonneg _)))
  have hint_dU1 : Integrable (fun x : Plane => W.dU1 (yMap x) * (S.u1 x) ^ 2) :=
    (hint_u2.const_mul BdU).mono'
      ((W.meas_dU1.comp_quasiMeasurePreserving hy_qmp).mul (S.memH1_u1.aestronglyMeasurable_val.pow 2))
      (ae_of_all _ (fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (S.u1 x))]
        exact mul_le_mul_of_nonneg_right (hdU_bdd (yMap x)).1 (sq_nonneg _)))
  have hint_dU2 : Integrable (fun x : Plane => W.dU2 (yMap x) * (S.u1 x) ^ 2) :=
    (hint_u2.const_mul BdU).mono'
      ((W.meas_dU2.comp_quasiMeasurePreserving hy_qmp).mul (S.memH1_u1.aestronglyMeasurable_val.pow 2))
      (ae_of_all _ (fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (S.u1 x))]
        exact mul_le_mul_of_nonneg_right (hdU_bdd (yMap x)).2 (sq_nonneg _)))
  have hsplit :
      (∫ x : Plane,
        (firstZeroBesselJ0 ^ 2 * W.w (yMap x) +
          (1 / 2 : ℝ) * ((1 - h) * W.w11 (yMap x) + (1 + h) * W.w22 (yMap x)) +
          (1 - h) * (W.dU1 (yMap x) + (W.U1 (yMap x)) ^ 2 / W.w (yMap x)) +
          (1 + h) * (W.dU2 (yMap x) + (W.U2 (yMap x)) ^ 2 / W.w (yMap x))) * (S.u1 x) ^ 2) =
      firstZeroBesselJ0 ^ 2 * (∫ x : Plane, W.w (yMap x) * (S.u1 x) ^ 2) +
        (1 / 2 : ℝ) * ((1 - h) * (∫ x : Plane, W.w11 (yMap x) * (S.u1 x) ^ 2)) +
        (1 / 2 : ℝ) * ((1 + h) * (∫ x : Plane, W.w22 (yMap x) * (S.u1 x) ^ 2)) +
        (1 - h) * (∫ x : Plane, W.dU1 (yMap x) * (S.u1 x) ^ 2) +
        (1 - h) * (∫ x : Plane, ((W.U1 (yMap x)) ^ 2 / W.w (yMap x)) * (S.u1 x) ^ 2) +
        (1 + h) * (∫ x : Plane, W.dU2 (yMap x) * (S.u1 x) ^ 2) +
        (1 + h) * (∫ x : Plane, ((W.U2 (yMap x)) ^ 2 / W.w (yMap x)) * (S.u1 x) ^ 2) := by
    have i0 := hint_w_u2.const_mul (firstZeroBesselJ0 ^ 2)
    have i1 := hint_w11.const_mul ((1 / 2 : ℝ) * (1 - h))
    have i2 := hint_w22.const_mul ((1 / 2 : ℝ) * (1 + h))
    have i3 := hint_dU1.const_mul (1 - h)
    have i4 := hint_q1.const_mul (1 - h)
    have i5 := hint_dU2.const_mul (1 + h)
    have i6 := hint_q2.const_mul (1 + h)
    have s01 := integrable_add_pt i0 i1
    have s02 := integrable_add_pt s01 i2
    have s03 := integrable_add_pt s02 i3
    have s04 := integrable_add_pt s03 i4
    have s05 := integrable_add_pt s04 i5
    have heq : (fun x : Plane =>
        (firstZeroBesselJ0 ^ 2 * W.w (yMap x) +
          (1 / 2 : ℝ) * ((1 - h) * W.w11 (yMap x) + (1 + h) * W.w22 (yMap x)) +
          (1 - h) * (W.dU1 (yMap x) + (W.U1 (yMap x)) ^ 2 / W.w (yMap x)) +
          (1 + h) * (W.dU2 (yMap x) + (W.U2 (yMap x)) ^ 2 / W.w (yMap x))) * (S.u1 x) ^ 2) =
        fun x =>
          (((((firstZeroBesselJ0 ^ 2 * (W.w (yMap x) * (S.u1 x) ^ 2) +
            ((1 / 2 : ℝ) * (1 - h)) * (W.w11 (yMap x) * (S.u1 x) ^ 2)) +
            ((1 / 2 : ℝ) * (1 + h)) * (W.w22 (yMap x) * (S.u1 x) ^ 2)) +
            (1 - h) * (W.dU1 (yMap x) * (S.u1 x) ^ 2)) +
            (1 - h) * (((W.U1 (yMap x)) ^ 2 / W.w (yMap x)) * (S.u1 x) ^ 2)) +
            (1 + h) * (W.dU2 (yMap x) * (S.u1 x) ^ 2)) +
            (1 + h) * (((W.U2 (yMap x)) ^ 2 / W.w (yMap x)) * (S.u1 x) ^ 2) := by
      ext x; ring
    rw [heq, integral_add s05 i6, integral_add s04 i5, integral_add s03 i4,
      integral_add s02 i3, integral_add s01 i2, integral_add i0 i1,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_const_mul]
    ring
  rw [hsplit, hibp_w1, hibp_w2, hibp_U1, hibp_U2]
  dsimp [v1, v2] at hgs_scaled hsq_int
  linarith

/-- Normalized rescaled Ashbaugh–Benguria potential `W₀(y) + h W₁(y) + α F_d(y)` matching
`verify.cpp` and `CertificateData.lean` on both `{|y|² < 1}` and `{|y|² > 1}`. -/
noncomputable def ppwBartaPotential (h α : ℝ) (y : Plane) : ℝ :=
  let t := y.1 ^ 2 + y.2 ^ 2
  let q := y.1 ^ 2 - y.2 ^ 2
  if t < 1 then
    besselW0 t + h * (q * besselW1Rad t) + α * (q * (besselP t) ^ 2)
  else
    let invT := 1 / t
    let qt := q * invT
    (ppwDelta - invT) + h * (-qt * invT) + α * qt

/-- **Pointwise Barta Witness → Rescaled Trial Energy Inequality**. -/
theorem abTrial_energy_le_of_pointwise_barta {Ω : Set Plane} (S : DirichletFirst3Spectrum Ω)
    {h R₁ R₂ G α : ℝ} {T : Mat2} {b : Plane}
    (hh0 : 0 ≤ h) (hh1 : h < 1) (hdet : 0 < T.det)
    (hTT : T.mul T.transpose = { m11 := 1 - h, m12 := 0, m21 := 0, m22 := 1 + h })
    (W : AnisotropicBartaWitness R₁ R₂)
    (hpt : ∀ y : Plane, y ∉ bartaCurveSet R₁ R₂ →
      0 ≤ ppwBartaPotential h α y -
        firstZeroBesselJ0 ^ 2 * W.w y -
        (1 / 2 : ℝ) * ((1 - h) * W.w11 y + (1 + h) * W.w22 y) -
        (1 - h) * (W.dU1 y + (W.U1 y) ^ 2 / W.w y) -
        (1 + h) * (W.dU2 y + (W.U2 y) ^ 2 / W.w y))
    (hf₁ : ContDiff ℝ 1 (fun x => (abVec (diagCoord (ppwScale S) T b x)).1))
    (hf₂ : ContDiff ℝ 1 (fun x => (abVec (diagCoord (ppwScale S) T b x)).2))
    (hG_eq : G = ∫ x : Plane,
      (((abVec (diagCoord (ppwScale S) T b x)).1) ^ 2 +
       ((abVec (diagCoord (ppwScale S) T b x)).2) ^ 2) * (S.u1 x) ^ 2)
    (hbal : ∫ x : Plane,
      (((abVec (diagCoord (ppwScale S) T b x)).1) ^ 2 -
       ((abVec (diagCoord (ppwScale S) T b x)).2) ^ 2) * (S.u1 x) ^ 2 = 0)
    (hgrad_trace : ∀ x : Plane,
      let y := diagCoord (ppwScale S) T b x
      let t := y.1 ^ 2 + y.2 ^ 2
      euclidDot (planeGrad (fun p => (abVec (diagCoord (ppwScale S) T b p)).1) x)
                (planeGrad (fun p => (abVec (diagCoord (ppwScale S) T b p)).1) x) +
      euclidDot (planeGrad (fun p => (abVec (diagCoord (ppwScale S) T b p)).2) x)
                (planeGrad (fun p => (abVec (diagCoord (ppwScale S) T b p)).2) x) =
        (ppwScale S) ^ 2 *
          ((abProfile t) ^ 2 + (abProfile t + 2 * t * abProfileDeriv t) ^ 2 +
            4 * h * (y.2 ^ 2 - y.1 ^ 2) * abProfileDeriv t *
              (abProfile t + t * abProfileDeriv t))) :
    (∫ x : Plane,
      (euclidDot (planeGrad (fun p => (abVec (diagCoord (ppwScale S) T b p)).1) x)
                 (planeGrad (fun p => (abVec (diagCoord (ppwScale S) T b p)).1) x) +
       euclidDot (planeGrad (fun p => (abVec (diagCoord (ppwScale S) T b p)).2) x)
                 (planeGrad (fun p => (abVec (diagCoord (ppwScale S) T b p)).2) x)) *
        (S.u1 x) ^ 2) ≤
      ((firstZeroBesselJ1 ^ 2 - firstZeroBesselJ0 ^ 2) / firstZeroBesselJ0 ^ 2) * S.lam1 * G := by
  set σ := ppwScale S
  have hσ : 0 < σ := ppwScale_pos S
  have hγ : 0 < abLimitGamma := abLimitGamma_pos
  have hγ_ne : abLimitGamma ≠ 0 := ne_of_gt hγ
  set yMap : Plane → Plane := diagCoord σ T b
  set f₁ : Plane → ℝ := fun x => (abVec (yMap x)).1
  set f₂ : Plane → ℝ := fun x => (abVec (yMap x)).2
  have hy_cd : ContDiff ℝ 1 yMap := contDiff_diagCoord σ T b
  have hy_cont : Continuous yMap := hy_cd.continuous
  have hy_qmp : QuasiMeasurePreserving yMap volume volume :=
    quasiMeasurePreserving_diagCoord hσ (by linarith) hh1 hTT b
  have hpot_eq : ∀ y : Plane, y.1 ^ 2 + y.2 ^ 2 ≠ 1 →
      (σ * abLimitGamma) ^ 2 * ppwBartaPotential h α y =
        σ ^ 2 * ppwDelta * ((abVec y).1 ^ 2 + (abVec y).2 ^ 2) -
        σ ^ 2 * ((abProfile (y.1 ^ 2 + y.2 ^ 2)) ^ 2 +
          (abProfile (y.1 ^ 2 + y.2 ^ 2) +
            2 * (y.1 ^ 2 + y.2 ^ 2) * abProfileDeriv (y.1 ^ 2 + y.2 ^ 2)) ^ 2 +
          4 * h * (y.2 ^ 2 - y.1 ^ 2) * abProfileDeriv (y.1 ^ 2 + y.2 ^ 2) *
            (abProfile (y.1 ^ 2 + y.2 ^ 2) +
              (y.1 ^ 2 + y.2 ^ 2) * abProfileDeriv (y.1 ^ 2 + y.2 ^ 2))) +
        σ ^ 2 * α * ((abVec y).1 ^ 2 - (abVec y).2 ^ 2) := by
    intro y ht_ne
    set t := y.1 ^ 2 + y.2 ^ 2
    have ht_def : y.1 ^ 2 + y.2 ^ 2 = t := rfl
    by_cases ht1 : t < 1
    · have hden_ne : abDen t ≠ 0 := ne_of_gt (abDen_pos_of_lt_one ht1)
      have hp_eq : abProfile t = abLimitGamma * besselP t := by
        unfold abProfile besselP
        rw [ite_eq_left_of_eq_true _ _ (eq_true ht1)]
        field_simp [hγ_ne, hden_ne]
      have hpd_eq : abProfileDeriv t = abLimitGamma * besselPD1 t := by
        unfold abProfileDeriv besselPD1
        rw [ite_eq_left_of_eq_true _ _ (eq_true ht1)]
        field_simp [hγ_ne, hden_ne]
      have hab1 : (abVec y).1 = abProfile t * y.1 := rfl
      have hab2 : (abVec y).2 = abProfile t * y.2 := rfl
      unfold ppwBartaPotential besselW0 besselW1Rad
      dsimp only
      rw [hab1, hab2, ht_def, ite_eq_left_of_eq_true _ _ (eq_true ht1), hp_eq, hpd_eq]
      dsimp [t]
      ring
    · have ht_gt : 1 < t := lt_of_le_of_ne (not_lt.mp ht1) (Ne.symm ht_ne)
      have ht_pos : 0 < t := by linarith
      have ht_ne0 : t ≠ 0 := ne_of_gt ht_pos
      have hsqt : Real.sqrt t ^ 2 = t := Real.sq_sqrt (le_of_lt ht_pos)
      have hsqrt_ne : Real.sqrt t ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ht_pos)
      have hp_eq : abProfile t = abLimitGamma / Real.sqrt t := by
        unfold abProfile; rw [ite_eq_right_of_eq_false _ _ (eq_false ht1)]
      have hpd_eq : abProfileDeriv t = -abLimitGamma / (2 * t * Real.sqrt t) := by
        unfold abProfileDeriv; rw [ite_eq_right_of_eq_false _ _ (eq_false ht1)]
      have hab1 : (abVec y).1 = abProfile t * y.1 := rfl
      have hab2 : (abVec y).2 = abProfile t * y.2 := rfl
      unfold ppwBartaPotential
      dsimp only
      rw [hab1, hab2, ht_def, ite_eq_right_of_eq_false _ _ (eq_false ht1), hp_eq, hpd_eq]
      have hsum_sq : (abLimitGamma / Real.sqrt t * y.1) ^ 2 +
          (abLimitGamma / Real.sqrt t * y.2) ^ 2 = abLimitGamma ^ 2 := by
        calc
          (abLimitGamma / Real.sqrt t * y.1) ^ 2 + (abLimitGamma / Real.sqrt t * y.2) ^ 2
              = abLimitGamma ^ 2 * (y.1 ^ 2 + y.2 ^ 2) / (Real.sqrt t) ^ 2 := by ring
          _ = abLimitGamma ^ 2 * t / t := by rw [ht_def, hsqt]
          _ = abLimitGamma ^ 2 := by field_simp [ht_ne0]
      have hdiff_sq : (abLimitGamma / Real.sqrt t * y.1) ^ 2 -
          (abLimitGamma / Real.sqrt t * y.2) ^ 2 =
          abLimitGamma ^ 2 * ((y.1 ^ 2 - y.2 ^ 2) / t) := by
        calc
          (abLimitGamma / Real.sqrt t * y.1) ^ 2 - (abLimitGamma / Real.sqrt t * y.2) ^ 2
              = abLimitGamma ^ 2 * (y.1 ^ 2 - y.2 ^ 2) / (Real.sqrt t) ^ 2 := by ring
          _ = abLimitGamma ^ 2 * ((y.1 ^ 2 - y.2 ^ 2) / t) := by rw [hsqt]; ring
      have hrad0 : abLimitGamma / Real.sqrt t +
          2 * t * (-abLimitGamma / (2 * t * Real.sqrt t)) = 0 := by
        field_simp [ht_ne0, hsqrt_ne]; ring
      have haniso : 4 * h * (y.2 ^ 2 - y.1 ^ 2) * (-abLimitGamma / (2 * t * Real.sqrt t)) *
          (abLimitGamma / Real.sqrt t + t * (-abLimitGamma / (2 * t * Real.sqrt t))) =
          abLimitGamma ^ 2 * (h * ((y.1 ^ 2 - y.2 ^ 2) / t ^ 2)) := by
        calc
          4 * h * (y.2 ^ 2 - y.1 ^ 2) * (-abLimitGamma / (2 * t * Real.sqrt t)) *
              (abLimitGamma / Real.sqrt t + t * (-abLimitGamma / (2 * t * Real.sqrt t)))
              = (abLimitGamma ^ 2 * h * (y.1 ^ 2 - y.2 ^ 2)) / (t * (Real.sqrt t) ^ 2) := by
                field_simp [ht_ne0, hsqrt_ne]; ring
          _ = abLimitGamma ^ 2 * (h * ((y.1 ^ 2 - y.2 ^ 2) / t ^ 2)) := by
                rw [hsqt]; ring
      have hp_sq : (abLimitGamma / Real.sqrt t) ^ 2 = abLimitGamma ^ 2 / t := by
        rw [div_pow, hsqt]
      rw [hsum_sq, hdiff_sq, hrad0, haniso, hp_sq]
      field_simp [ht_ne0]
      ring
  have hnull : volume (yMap ⁻¹' bartaCurveSet R₁ R₂) = 0 :=
    volume_preimage_bartaCurveSet_eq_zero hσ (by linarith) hh1 W.hR₁ hTT b
  have hae_not_curve : ∀ᵐ x : Plane, yMap x ∉ bartaCurveSet R₁ R₂ := by
    have hset : {x : Plane | ¬ yMap x ∉ bartaCurveSet R₁ R₂} = yMap ⁻¹' bartaCurveSet R₁ R₂ := by
      ext x; simp
    rw [ae_iff, hset]
    exact hnull
  let bartaDensity : Plane → ℝ := fun y =>
    firstZeroBesselJ0 ^ 2 * W.w y +
      (1 / 2 : ℝ) * ((1 - h) * W.w11 y + (1 + h) * W.w22 y) +
      (1 - h) * (W.dU1 y + (W.U1 y) ^ 2 / W.w y) +
      (1 + h) * (W.dU2 y + (W.U2 y) ^ 2 / W.w y)
  have hbarta_nn := anisotropic_weak_barta_nonneg S hh0 hh1 hdet hTT b W
  have hint_barta : Integrable (fun x : Plane => bartaDensity (yMap x) * (S.u1 x) ^ 2) := by
    rcases W.w2_bdd with ⟨Bw2, _, hw2_bdd⟩
    rcases W.dU_bdd with ⟨BdU, _, hdU_bdd⟩
    rcases W.quot_bdd with ⟨Bq, _, hquot_bdd⟩
    have i0 := (integrable_cont_mul_u1Sq S (W.contDiff_w.comp hy_cd).continuous).const_mul
      (firstZeroBesselJ0 ^ 2)
    have i1 : Integrable (fun x : Plane => W.w11 (yMap x) * (S.u1 x) ^ 2) :=
      (S.memH1_u1.integrable_sq.const_mul Bw2).mono'
        ((W.meas_w11.comp_quasiMeasurePreserving hy_qmp).mul
          (S.memH1_u1.aestronglyMeasurable_val.pow 2))
        (ae_of_all _ (fun x => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (S.u1 x))]
          exact mul_le_mul_of_nonneg_right (hw2_bdd (yMap x)).1 (sq_nonneg _)))
    have i2 : Integrable (fun x : Plane => W.w22 (yMap x) * (S.u1 x) ^ 2) :=
      (S.memH1_u1.integrable_sq.const_mul Bw2).mono'
        ((W.meas_w22.comp_quasiMeasurePreserving hy_qmp).mul
          (S.memH1_u1.aestronglyMeasurable_val.pow 2))
        (ae_of_all _ (fun x => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (S.u1 x))]
          exact mul_le_mul_of_nonneg_right (hw2_bdd (yMap x)).2 (sq_nonneg _)))
    have i3 : Integrable (fun x : Plane => W.dU1 (yMap x) * (S.u1 x) ^ 2) :=
      (S.memH1_u1.integrable_sq.const_mul BdU).mono'
        ((W.meas_dU1.comp_quasiMeasurePreserving hy_qmp).mul
          (S.memH1_u1.aestronglyMeasurable_val.pow 2))
        (ae_of_all _ (fun x => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (S.u1 x))]
          exact mul_le_mul_of_nonneg_right (hdU_bdd (yMap x)).1 (sq_nonneg _)))
    have hm_q1 : AEStronglyMeasurable (fun x : Plane => (W.U1 (yMap x)) ^ 2 / W.w (yMap x)) volume :=
      ((((W.cont_U1.comp hy_cont).pow 2).measurable.div
        (W.contDiff_w.comp hy_cd).continuous.measurable)).aestronglyMeasurable
    have hm_q2 : AEStronglyMeasurable (fun x : Plane => (W.U2 (yMap x)) ^ 2 / W.w (yMap x)) volume :=
      ((((W.cont_U2.comp hy_cont).pow 2).measurable.div
        (W.contDiff_w.comp hy_cd).continuous.measurable)).aestronglyMeasurable
    have i4 : Integrable (fun x : Plane => ((W.U1 (yMap x)) ^ 2 / W.w (yMap x)) * (S.u1 x) ^ 2) :=
      (S.memH1_u1.integrable_sq.const_mul Bq).mono'
        (hm_q1.mul (S.memH1_u1.aestronglyMeasurable_val.pow 2))
        (ae_of_all _ (fun x => by
          rw [Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (div_nonneg (sq_nonneg _) (W.w_nonneg _)),
            abs_of_nonneg (sq_nonneg (S.u1 x))]
          exact mul_le_mul_of_nonneg_right (hquot_bdd (yMap x)).1 (sq_nonneg _)))
    have i5 : Integrable (fun x : Plane => W.dU2 (yMap x) * (S.u1 x) ^ 2) :=
      (S.memH1_u1.integrable_sq.const_mul BdU).mono'
        ((W.meas_dU2.comp_quasiMeasurePreserving hy_qmp).mul
          (S.memH1_u1.aestronglyMeasurable_val.pow 2))
        (ae_of_all _ (fun x => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (S.u1 x))]
          exact mul_le_mul_of_nonneg_right (hdU_bdd (yMap x)).2 (sq_nonneg _)))
    have i6 : Integrable (fun x : Plane => ((W.U2 (yMap x)) ^ 2 / W.w (yMap x)) * (S.u1 x) ^ 2) :=
      (S.memH1_u1.integrable_sq.const_mul Bq).mono'
        (hm_q2.mul (S.memH1_u1.aestronglyMeasurable_val.pow 2))
        (ae_of_all _ (fun x => by
          rw [Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (div_nonneg (sq_nonneg _) (W.w_nonneg _)),
            abs_of_nonneg (sq_nonneg (S.u1 x))]
          exact mul_le_mul_of_nonneg_right (hquot_bdd (yMap x)).2 (sq_nonneg _)))
    exact (integrable_add_pt
      (integrable_add_pt
        (integrable_add_pt
          (integrable_add_pt
            (integrable_add_pt
              (integrable_add_pt i0 (i1.const_mul ((1 / 2 : ℝ) * (1 - h))))
              (i2.const_mul ((1 / 2 : ℝ) * (1 + h))))
            (i3.const_mul (1 - h)))
          (i4.const_mul (1 - h)))
        (i5.const_mul (1 + h)))
      (i6.const_mul (1 + h))).congr
      (ae_of_all _ (fun x => by dsimp [bartaDensity]; ring))
  have hint_mass : Integrable (fun x : Plane => ((f₁ x) ^ 2 + (f₂ x) ^ 2) * (S.u1 x) ^ 2) :=
    integrable_cont_mul_u1Sq S ((hf₁.continuous.pow 2).add (hf₂.continuous.pow 2))
  have hint_bal : Integrable (fun x : Plane => ((f₁ x) ^ 2 - (f₂ x) ^ 2) * (S.u1 x) ^ 2) :=
    integrable_cont_mul_u1Sq S ((hf₁.continuous.pow 2).sub (hf₂.continuous.pow 2))
  have hint_grad : Integrable (fun x : Plane =>
      (euclidDot (planeGrad f₁ x) (planeGrad f₁ x) +
       euclidDot (planeGrad f₂ x) (planeGrad f₂ x)) * (S.u1 x) ^ 2) := by
    have hc : Continuous (fun x : Plane =>
        euclidDot (planeGrad f₁ x) (planeGrad f₁ x) +
        euclidDot (planeGrad f₂ x) (planeGrad f₂ x)) := by
      unfold euclidDot
      exact (((continuous_planeGrad_fst hf₁).mul (continuous_planeGrad_fst hf₁)).add
             ((continuous_planeGrad_snd hf₁).mul (continuous_planeGrad_snd hf₁))).add
            (((continuous_planeGrad_fst hf₂).mul (continuous_planeGrad_fst hf₂)).add
             ((continuous_planeGrad_snd hf₂).mul (continuous_planeGrad_snd hf₂)))
    exact integrable_cont_mul_u1Sq S hc
  have hle_ae : ∀ᵐ x : Plane,
      (σ * abLimitGamma) ^ 2 * (bartaDensity (yMap x) * (S.u1 x) ^ 2) ≤
        ((σ ^ 2 * ppwDelta * (((f₁ x) ^ 2 + (f₂ x) ^ 2) * (S.u1 x) ^ 2) -
          (euclidDot (planeGrad f₁ x) (planeGrad f₁ x) +
           euclidDot (planeGrad f₂ x) (planeGrad f₂ x)) * (S.u1 x) ^ 2) +
         σ ^ 2 * α * (((f₁ x) ^ 2 - (f₂ x) ^ 2) * (S.u1 x) ^ 2)) := by
    filter_upwards [hae_not_curve] with x hx_not
    have ht_ne : (yMap x).1 ^ 2 + (yMap x).2 ^ 2 ≠ 1 :=
      fun h1 => hx_not (Or.inl h1)
    have hpt_x := hpt (yMap x) hx_not
    have hpot_x := hpot_eq (yMap x) ht_ne
    have hgt_x := hgrad_trace x
    have hle1 : (σ * abLimitGamma) ^ 2 * bartaDensity (yMap x) ≤
        (σ * abLimitGamma) ^ 2 * ppwBartaPotential h α (yMap x) := by
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      dsimp [bartaDensity]
      linarith
    have hrhs_eq :
        ((σ * abLimitGamma) ^ 2 * ppwBartaPotential h α (yMap x)) * (S.u1 x) ^ 2 =
          (σ ^ 2 * ppwDelta * (((f₁ x) ^ 2 + (f₂ x) ^ 2) * (S.u1 x) ^ 2) -
           (euclidDot (planeGrad f₁ x) (planeGrad f₁ x) +
            euclidDot (planeGrad f₂ x) (planeGrad f₂ x)) * (S.u1 x) ^ 2) +
          σ ^ 2 * α * (((f₁ x) ^ 2 - (f₂ x) ^ 2) * (S.u1 x) ^ 2) := by
      rw [hpot_x]
      dsimp [f₁, f₂] at hgt_x ⊢
      rw [hgt_x]
      ring
    nlinarith [sq_nonneg (S.u1 x)]
  have hint_m_sub := integrable_sub_pt (hint_mass.const_mul (σ ^ 2 * ppwDelta)) hint_grad
  have hint_comb := integrable_add_pt hint_m_sub (hint_bal.const_mul (σ ^ 2 * α))
  have hint_ineq := integral_mono_ae (hint_barta.const_mul ((σ * abLimitGamma) ^ 2))
    hint_comb hle_ae
  rw [integral_const_mul] at hint_ineq
  have hLHS_nn : 0 ≤ (σ * abLimitGamma) ^ 2 * ∫ x : Plane, bartaDensity (yMap x) * (S.u1 x) ^ 2 :=
    mul_nonneg (sq_nonneg _) hbarta_nn
  rw [integral_add hint_m_sub (hint_bal.const_mul (σ ^ 2 * α)),
      integral_sub (hint_mass.const_mul (σ ^ 2 * ppwDelta)) hint_grad,
      integral_const_mul, integral_const_mul, hbal, mul_zero, add_zero, ← hG_eq] at hint_ineq
  have hcoeff : σ ^ 2 * ppwDelta =
      ((firstZeroBesselJ1 ^ 2 - firstZeroBesselJ0 ^ 2) / firstZeroBesselJ0 ^ 2) * S.lam1 := by
    dsimp [σ, ppwDelta]
    rw [ppwScale_sq S]
    ring
  rw [hcoeff] at hint_ineq
  linarith

end

end TruthMines.PPWEigenvalueSumConjecture
