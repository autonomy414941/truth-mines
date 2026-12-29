module

public import TruthMines.Results.PPWEigenvalueSumConjecture3D.Statement.Certificate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import TruthMines.Results.PPWEigenvalueSumConjecture3D.WeinbergerIsotropicMass3D

/-!
# Three-Dimensional Anisotropic Piecewise-`C¹` Weak Barta Calculus on `H¹₀(Ω)`

Establishes the 3D weak anisotropic Barta inequality across the piecewise-smooth level surfaces
`{|y|² = 1}` and `{(y₁ / R₁)² + (y₂ / R₂)² + (y₃ / R₃)² = 1}` for any bounded open spatial domain
`Ω ⊂ ℝ³` equipped with `S : DirichletFirst4Spectrum3D Ω`, together with the trace-zero covariance
multiplier identity and 3-vertex simplex perspective convexity.
-/


@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Topology ContinuousLinearMap Set
open scoped BigOperators Matrix Real
open TruthMines.ThreeDimDirichletEigenvalueRatios

namespace TruthMines.PPWEigenvalueSumConjecture3D

noncomputable section

private lemma sq_lin_comb3_le (m1 m2 m3 a b c : ℝ) :
    (m1 * a + m2 * b + m3 * c) ^ 2 ≤
      3 * m1 ^ 2 * a ^ 2 + 3 * m2 ^ 2 * b ^ 2 + 3 * m3 ^ 2 * c ^ 2 := by
  nlinarith [sq_nonneg (m1 * a - m2 * b), sq_nonneg (m1 * a - m3 * c),
    sq_nonneg (m2 * b - m3 * c)]

private lemma tendsto_of_abs_sub_tendsto_zero3 {a : ℕ → ℝ} {L : ℝ}
    (h : Tendsto (fun n => |a n - L|) atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 L) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp h ε hε] with n hn
  rw [Real.dist_eq, sub_zero, abs_abs] at hn
  rwa [Real.dist_eq]

/-! ### 1. One-Dimensional FTC Across Finitely Many Chord Endpoints -/

private lemma intervalIntegral_eq_sub_of_hasDerivAt_off_finset3 :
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

private lemma integral_eq_zero_of_hasDerivAt_off_finset3 (E : Finset ℝ) {M : ℝ} (hM : 0 < M)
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
  have hftc := intervalIntegral_eq_sub_of_hasDerivAt_off_finset3 E hle hcont.continuousOn
    (fun s _ hsE => hderiv s hsE) hint.intervalIntegrable
  rw [hftc, hzero R (by rw [abs_of_pos hR_pos]; dsimp [R]; linarith),
    hzero (-R) (by rw [abs_neg, abs_of_pos hR_pos]; dsimp [R]; linarith), sub_self]

/-! ### 2. Piecewise Level Surfaces and Invertible 3D Affine Haar Pullback -/

/-- Union of the unit sphere `{|y|² = 1}` and the ellipsoid
`{(y₁ / R₁)² + (y₂ / R₂)² + (y₃ / R₃)² = 1}` in `ℝ³`. -/
def bartaSurfaceSet3 (R₁ R₂ R₃ : ℝ) : Set Space3 :=
  {y : Space3 | normSq3 y = 1 ∨ (y.1 / R₁) ^ 2 + (y.2.1 / R₂) ^ 2 + (y.2.2 / R₃) ^ 2 = 1}

private def bartaChordFinsetX3 (R₁ R₂ R₃ y₂ y₃ : ℝ) : Finset ℝ :=
  {Real.sqrt (1 - y₂ ^ 2 - y₃ ^ 2), -Real.sqrt (1 - y₂ ^ 2 - y₃ ^ 2),
   R₁ * Real.sqrt (1 - (y₂ / R₂) ^ 2 - (y₃ / R₃) ^ 2),
   -(R₁ * Real.sqrt (1 - (y₂ / R₂) ^ 2 - (y₃ / R₃) ^ 2))}

private lemma mem_bartaChordFinsetX3_of_surface {R₁ R₂ R₃ : ℝ} (hR₁ : 0 < R₁) {y : Space3}
    (hy : y ∈ bartaSurfaceSet3 R₁ R₂ R₃) :
    y.1 ∈ bartaChordFinsetX3 R₁ R₂ R₃ y.2.1 y.2.2 := by
  unfold bartaChordFinsetX3
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases hy with h1 | h2
  · unfold normSq3 at h1
    have hsq : y.1 ^ 2 = 1 - y.2.1 ^ 2 - y.2.2 ^ 2 := by linarith
    have habs : |y.1| = Real.sqrt (1 - y.2.1 ^ 2 - y.2.2 ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs, hsq]
    rcases abs_cases y.1 with ⟨h, _⟩ | ⟨h, _⟩
    · left; linarith
    · right; left; linarith
  · have hR₁_ne : R₁ ≠ 0 := ne_of_gt hR₁
    have hsq : (y.1 / R₁) ^ 2 = 1 - (y.2.1 / R₂) ^ 2 - (y.2.2 / R₃) ^ 2 := by linarith
    have habs : |y.1 / R₁| = Real.sqrt (1 - (y.2.1 / R₂) ^ 2 - (y.2.2 / R₃) ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs, hsq]
    rw [abs_div, abs_of_pos hR₁, div_eq_iff hR₁_ne] at habs
    rcases abs_cases y.1 with ⟨h, _⟩ | ⟨h, _⟩
    · right; right; left; linarith
    · right; right; right; linarith

lemma isClosed_bartaSurfaceSet3 (R₁ R₂ R₃ : ℝ) : IsClosed (bartaSurfaceSet3 R₁ R₂ R₃) := by
  unfold bartaSurfaceSet3
  have h1 : IsClosed {y : Space3 | normSq3 y = 1} :=
    isClosed_eq contDiff_normSq3.continuous continuous_const
  have h2 : IsClosed {y : Space3 | (y.1 / R₁) ^ 2 + (y.2.1 / R₂) ^ 2 + (y.2.2 / R₃) ^ 2 = 1} :=
    isClosed_eq
      ((((continuous_fst.div_const R₁).pow 2).add
        (((continuous_fst.comp continuous_snd).div_const R₂).pow 2)).add
        (((continuous_snd.comp continuous_snd).div_const R₃).pow 2))
      continuous_const
  exact h1.union h2

private lemma volume_four_points_eq_zero3 (a b c d : ℝ) :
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

lemma volume_bartaSurfaceSet3_eq_zero {R₁ R₂ R₃ : ℝ} (hR₁ : 0 < R₁) :
    volume (bartaSurfaceSet3 R₁ R₂ R₃) = 0 := by
  have hmeas : MeasurableSet (bartaSurfaceSet3 R₁ R₂ R₃) :=
    (isClosed_bartaSurfaceSet3 R₁ R₂ R₃).measurableSet
  change (volume.prod (volume.prod volume)) (bartaSurfaceSet3 R₁ R₂ R₃) = 0
  rw [Measure.prod_apply_symm hmeas]
  have hsec : ∀ p : ℝ × ℝ, volume ((fun y₁ : ℝ => (y₁, p)) ⁻¹' bartaSurfaceSet3 R₁ R₂ R₃) = 0 := by
    intro p
    let a := Real.sqrt (1 - p.1 ^ 2 - p.2 ^ 2)
    let c := R₁ * Real.sqrt (1 - (p.1 / R₂) ^ 2 - (p.2 / R₃) ^ 2)
    have hsub : (fun y₁ : ℝ => (y₁, p)) ⁻¹' bartaSurfaceSet3 R₁ R₂ R₃ ⊆ ({a, -a, c, -c} : Set ℝ) := by
      intro y₁ hy₁
      have hm := mem_bartaChordFinsetX3_of_surface hR₁ (y := (y₁, p)) hy₁
      unfold bartaChordFinsetX3 at hm
      simpa [a, c] using hm
    exact nonpos_iff_eq_zero.mp
      ((measure_mono hsub).trans (le_of_eq (volume_four_points_eq_zero3 a (-a) c (-c))))
  simp [hsec]

/-- Scale-normalized rescaled coordinates `y = σ T x - b` on `Space3`. -/
def diagCoord3 (σ : ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ) (b x : Space3) : Space3 :=
  sub3 (smul3 σ (matAct3 T x)) b

lemma contDiff_diagCoord3 (σ : ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ) (b : Space3) :
    ContDiff ℝ 1 (diagCoord3 σ T b) := by
  unfold diagCoord3 sub3 smul3 matAct3
  have hc1 := contDiff_fst (E := ℝ) (F := ℝ × ℝ) (𝕜 := ℝ) (n := 1)
  have hc2 := (contDiff_fst (E := ℝ) (F := ℝ) (𝕜 := ℝ) (n := 1)).comp
    (contDiff_snd (E := ℝ) (F := ℝ × ℝ) (𝕜 := ℝ) (n := 1))
  have hc3 := (contDiff_snd (E := ℝ) (F := ℝ) (𝕜 := ℝ) (n := 1)).comp
    (contDiff_snd (E := ℝ) (F := ℝ × ℝ) (𝕜 := ℝ) (n := 1))
  exact ContDiff.prodMk
    ((contDiff_const.mul (((contDiff_const.mul hc1).add (contDiff_const.mul hc2)).add
      (contDiff_const.mul hc3))).sub contDiff_const)
    (ContDiff.prodMk
      ((contDiff_const.mul (((contDiff_const.mul hc1).add (contDiff_const.mul hc2)).add
        (contDiff_const.mul hc3))).sub contDiff_const)
      ((contDiff_const.mul (((contDiff_const.mul hc1).add (contDiff_const.mul hc2)).add
        (contDiff_const.mul hc3))).sub contDiff_const))

/-- Right/left inverse `Tᵀ diag(a₁⁻¹, a₂⁻¹, a₃⁻¹)` of `T` when `T Tᵀ = diag(a₁, a₂, a₃)`. -/
def diagInvMat3 (a₁ a₂ a₃ : ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Tᵀ * Matrix.diagonal ![a₁⁻¹, a₂⁻¹, a₃⁻¹]

private lemma matAct3_mul_eq (A B : Matrix (Fin 3) (Fin 3) ℝ) (x : Space3) :
    matAct3 A (matAct3 B x) = matAct3 (A * B) x := by
  unfold matAct3
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))

private lemma matAct3_one_eq (x : Space3) : matAct3 (1 : Matrix (Fin 3) (Fin 3) ℝ) x = x := by
  unfold matAct3
  simp only [Matrix.one_apply, Fin.reduceEq, ↓reduceIte]
  exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))

lemma mat3_mul_diagInvMat3 {a₁ a₂ a₃ : ℝ} {T : Matrix (Fin 3) (Fin 3) ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (hTT : T * Tᵀ = Matrix.diagonal ![a₁, a₂, a₃]) :
    T * diagInvMat3 a₁ a₂ a₃ T = 1 := by
  unfold diagInvMat3
  rw [← Matrix.mul_assoc, hTT, Matrix.diagonal_mul_diagonal]
  have hvec : (fun i : Fin 3 => ![a₁, a₂, a₃] i * ![a₁⁻¹, a₂⁻¹, a₃⁻¹] i) = fun _ => 1 := by
    ext i; fin_cases i
    · exact mul_inv_cancel₀ ha₁.ne'
    · exact mul_inv_cancel₀ ha₂.ne'
    · exact mul_inv_cancel₀ ha₃.ne'
  rw [hvec, Matrix.diagonal_one]

lemma diagInvMat3_mul_mat3 {a₁ a₂ a₃ : ℝ} {T : Matrix (Fin 3) (Fin 3) ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (hTT : T * Tᵀ = Matrix.diagonal ![a₁, a₂, a₃]) :
    diagInvMat3 a₁ a₂ a₃ T * T = 1 :=
  mul_eq_one_comm.mp (mat3_mul_diagInvMat3 ha₁ ha₂ ha₃ hTT)

/-- Anisotropic 3D Parseval norm identity
`((T g)₁)² / a₁ + ((T g)₂)² / a₂ + ((T g)₃)² / a₃ = g₁² + g₂² + g₃²`. -/
lemma anisotropic_normSq3_eq {a₁ a₂ a₃ : ℝ} {T : Matrix (Fin 3) (Fin 3) ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (hTT : T * Tᵀ = Matrix.diagonal ![a₁, a₂, a₃]) (g : Space3) :
    (matAct3 T g).1 ^ 2 / a₁ + (matAct3 T g).2.1 ^ 2 / a₂ + (matAct3 T g).2.2 ^ 2 / a₃ =
      normSq3 g := by
  have hL := diagInvMat3_mul_mat3 ha₁ ha₂ ha₃ hTT
  have entry (i j : Fin 3) :
      T 0 i * a₁⁻¹ * T 0 j + T 1 i * a₂⁻¹ * T 1 j + T 2 i * a₃⁻¹ * T 2 j =
        if i = j then 1 else 0 := by
    have h := congrFun (congrFun hL i) j
    unfold diagInvMat3 at h
    simpa only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply,
      Matrix.diagonal_apply, Matrix.one_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      Function.comp_apply, Fin.succ_zero_eq_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      ite_mul, zero_mul, mul_zero, add_zero, zero_add] using h
  have e00 := entry 0 0; have e11 := entry 1 1; have e22 := entry 2 2
  have e01 := entry 0 1; have e02 := entry 0 2; have e12 := entry 1 2
  simp only [Fin.reduceEq, ↓reduceIte] at e00 e11 e22 e01 e02 e12
  unfold matAct3 normSq3
  simp only [div_eq_mul_inv]
  calc
    (T 0 0 * g.1 + T 0 1 * g.2.1 + T 0 2 * g.2.2) ^ 2 * a₁⁻¹ +
      (T 1 0 * g.1 + T 1 1 * g.2.1 + T 1 2 * g.2.2) ^ 2 * a₂⁻¹ +
      (T 2 0 * g.1 + T 2 1 * g.2.1 + T 2 2 * g.2.2) ^ 2 * a₃⁻¹
        = (T 0 0 * a₁⁻¹ * T 0 0 + T 1 0 * a₂⁻¹ * T 1 0 + T 2 0 * a₃⁻¹ * T 2 0) * g.1 ^ 2 +
          (T 0 1 * a₁⁻¹ * T 0 1 + T 1 1 * a₂⁻¹ * T 1 1 + T 2 1 * a₃⁻¹ * T 2 1) * g.2.1 ^ 2 +
          (T 0 2 * a₁⁻¹ * T 0 2 + T 1 2 * a₂⁻¹ * T 1 2 + T 2 2 * a₃⁻¹ * T 2 2) * g.2.2 ^ 2 +
          2 * (T 0 0 * a₁⁻¹ * T 0 1 + T 1 0 * a₂⁻¹ * T 1 1 + T 2 0 * a₃⁻¹ * T 2 1) * g.1 * g.2.1 +
          2 * (T 0 0 * a₁⁻¹ * T 0 2 + T 1 0 * a₂⁻¹ * T 1 2 + T 2 0 * a₃⁻¹ * T 2 2) * g.1 * g.2.2 +
          2 * (T 0 1 * a₁⁻¹ * T 0 2 + T 1 1 * a₂⁻¹ * T 1 2 + T 2 1 * a₃⁻¹ * T 2 2) * g.2.1 * g.2.2 := by
            ring
    _ = g.1 ^ 2 + g.2.1 ^ 2 + g.2.2 ^ 2 := by
          rw [e00, e11, e22, e01, e02, e12]; ring

private def diagLinearMap3 (σ : ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ) : Space3 →ₗ[ℝ] Space3 where
  toFun x := smul3 σ (matAct3 T x)
  map_add' x y := by
    dsimp [smul3, matAct3]
    exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  map_smul' c x := by
    dsimp [smul3, matAct3]
    exact Prod.ext (by simp; ring) (Prod.ext (by simp; ring) (by simp; ring))

def diagInvCoord3 (σ a₁ a₂ a₃ : ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ) (b y : Space3) : Space3 :=
  smul3 (1 / σ) (matAct3 (diagInvMat3 a₁ a₂ a₃ T) (add3 y b))

lemma diagCoord3_comp_diagInvCoord3 {σ a₁ a₂ a₃ : ℝ} {T : Matrix (Fin 3) (Fin 3) ℝ}
    (hσ : 0 < σ) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (hTT : T * Tᵀ = Matrix.diagonal ![a₁, a₂, a₃]) (b y : Space3) :
    diagCoord3 σ T b (diagInvCoord3 σ a₁ a₂ a₃ T b y) = y := by
  have hσ_ne : σ ≠ 0 := ne_of_gt hσ
  have hR := mat3_mul_diagInvMat3 ha₁ ha₂ ha₃ hTT
  unfold diagCoord3 diagInvCoord3
  have hlin : matAct3 T (smul3 (1 / σ) (matAct3 (diagInvMat3 a₁ a₂ a₃ T) (add3 y b))) =
      smul3 (1 / σ) (matAct3 T (matAct3 (diagInvMat3 a₁ a₂ a₃ T) (add3 y b))) := by
    unfold matAct3 smul3
    exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  rw [hlin, matAct3_mul_eq, hR, matAct3_one_eq]
  unfold sub3 smul3 add3
  exact Prod.ext (by field_simp [hσ_ne]; ring)
    (Prod.ext (by field_simp [hσ_ne]; ring) (by field_simp [hσ_ne]; ring))

private lemma det_diagLinearMap3_ne_zero {σ a₁ a₂ a₃ : ℝ} {T : Matrix (Fin 3) (Fin 3) ℝ}
    (hσ : 0 < σ) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (hTT : T * Tᵀ = Matrix.diagonal ![a₁, a₂, a₃]) :
    LinearMap.det (diagLinearMap3 σ T) ≠ 0 := by
  let Linv := diagLinearMap3 (1 / σ) (diagInvMat3 a₁ a₂ a₃ T)
  have hcomp : (diagLinearMap3 σ T).comp Linv = LinearMap.id := by
    apply LinearMap.ext
    intro y
    have h0 := diagCoord3_comp_diagInvCoord3 hσ ha₁ ha₂ ha₃ hTT zero3 y
    unfold diagCoord3 diagInvCoord3 zero3 sub3 add3 at h0
    simp only [sub_zero, add_zero] at h0
    exact h0
  have hdet1 : LinearMap.det ((diagLinearMap3 σ T).comp Linv) = 1 := by
    rw [hcomp, LinearMap.det_id]
  rw [LinearMap.det_comp] at hdet1
  exact left_ne_zero_of_mul_eq_one hdet1

private lemma isAddHaarMeasure_volume_space3 :
    (volume : Measure Space3).IsAddHaarMeasure := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    show ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure from inferInstance
  exact show ((volume : Measure ℝ).prod (volume : Measure (ℝ × ℝ))).IsAddHaarMeasure from
    inferInstance

lemma diagInvCoord3_comp_diagCoord3 {σ a₁ a₂ a₃ : ℝ} {T : Matrix (Fin 3) (Fin 3) ℝ}
    (hσ : 0 < σ) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (hTT : T * Tᵀ = Matrix.diagonal ![a₁, a₂, a₃]) (b x : Space3) :
    diagInvCoord3 σ a₁ a₂ a₃ T b (diagCoord3 σ T b x) = x := by
  have hσ_ne : σ ≠ 0 := ne_of_gt hσ
  have hL := diagInvMat3_mul_mat3 ha₁ ha₂ ha₃ hTT
  unfold diagInvCoord3 diagCoord3
  have hadd : add3 (sub3 (smul3 σ (matAct3 T x)) b) b = smul3 σ (matAct3 T x) := by
    unfold add3 sub3
    exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  rw [hadd]
  have hlin : matAct3 (diagInvMat3 a₁ a₂ a₃ T) (smul3 σ (matAct3 T x)) =
      smul3 σ (matAct3 (diagInvMat3 a₁ a₂ a₃ T) (matAct3 T x)) := by
    unfold matAct3 smul3
    exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  rw [hlin, matAct3_mul_eq, hL, matAct3_one_eq]
  unfold smul3
  exact Prod.ext (by field_simp [hσ_ne])
    (Prod.ext (by field_simp [hσ_ne]) (by field_simp [hσ_ne]))

private lemma map_diagCoord3_volume {σ a₁ a₂ a₃ : ℝ} {T : Matrix (Fin 3) (Fin 3) ℝ}
    (hσ : 0 < σ) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (hTT : T * Tᵀ = Matrix.diagonal ![a₁, a₂, a₃]) (b : Space3) :
    Measure.map (diagCoord3 σ T b) volume =
      ENNReal.ofReal |(LinearMap.det (diagLinearMap3 σ T))⁻¹| • (volume : Measure Space3) := by
  have : (volume : Measure Space3).IsAddHaarMeasure := isAddHaarMeasure_volume_space3
  have hdet := det_diagLinearMap3_ne_zero hσ ha₁ ha₂ ha₃ hTT
  have hm1 : Measurable (fun y : Space3 => y - b) := measurable_sub_const b
  have hm2 : Measurable ⇑(diagLinearMap3 σ T) :=
    (LinearMap.continuous_of_finiteDimensional (diagLinearMap3 σ T)).measurable
  have heq : diagCoord3 σ T b = (fun y : Space3 => y - b) ∘ ⇑(diagLinearMap3 σ T) := by
    funext x; rfl
  have hcomp : Measure.map ((fun y : Space3 => y - b) ∘ ⇑(diagLinearMap3 σ T)) volume =
      Measure.map (fun y : Space3 => y - b) (Measure.map (⇑(diagLinearMap3 σ T)) volume) :=
    (Measure.map_map hm1 hm2).symm
  rw [heq, hcomp,
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet,
    Measure.map_smul, (measurePreserving_sub_right volume b).map_eq]
  exact hm1.aemeasurable

lemma quasiMeasurePreserving_diagCoord3 {σ a₁ a₂ a₃ : ℝ} {T : Matrix (Fin 3) (Fin 3) ℝ}
    (hσ : 0 < σ) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (hTT : T * Tᵀ = Matrix.diagonal ![a₁, a₂, a₃]) (b : Space3) :
    QuasiMeasurePreserving (diagCoord3 σ T b) volume volume :=
  ⟨(contDiff_diagCoord3 σ T b).continuous.measurable, by
    rw [map_diagCoord3_volume hσ ha₁ ha₂ ha₃ hTT b]
    exact Measure.smul_absolutelyContinuous⟩

lemma volume_preimage_bartaSurfaceSet3_eq_zero {σ a₁ a₂ a₃ R₁ R₂ R₃ : ℝ}
    {T : Matrix (Fin 3) (Fin 3) ℝ}
    (hσ : 0 < σ) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hR₁ : 0 < R₁)
    (hTT : T * Tᵀ = Matrix.diagonal ![a₁, a₂, a₃]) (b : Space3) :
    volume ((diagCoord3 σ T b) ⁻¹' bartaSurfaceSet3 R₁ R₂ R₃) = 0 := by
  have hcont : Continuous (diagCoord3 σ T b) := (contDiff_diagCoord3 σ T b).continuous
  have hmeas : MeasurableSet (bartaSurfaceSet3 R₁ R₂ R₃) :=
    (isClosed_bartaSurfaceSet3 R₁ R₂ R₃).measurableSet
  have hmap := map_diagCoord3_volume hσ ha₁ ha₂ ha₃ hTT b
  have happ : (Measure.map (diagCoord3 σ T b) volume) (bartaSurfaceSet3 R₁ R₂ R₃) =
      volume ((diagCoord3 σ T b) ⁻¹' bartaSurfaceSet3 R₁ R₂ R₃) :=
    Measure.map_apply hcont.measurable hmeas
  rw [← happ, hmap, Measure.smul_apply, smul_eq_mul, volume_bartaSurfaceSet3_eq_zero hR₁, mul_zero]

private lemma integral_comp_diagCoord3_eq_zero {σ a₁ a₂ a₃ : ℝ} {T : Matrix (Fin 3) (Fin 3) ℝ}
    (hσ : 0 < σ) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (hTT : T * Tᵀ = Matrix.diagonal ![a₁, a₂, a₃]) (b : Space3)
    {g : Space3 → ℝ} (hgm : AEStronglyMeasurable g volume)
    (hint0 : ∫ y : Space3, g y = 0) :
    ∫ x : Space3, g (diagCoord3 σ T b x) = 0 := by
  have hcont : Continuous (diagCoord3 σ T b) := (contDiff_diagCoord3 σ T b).continuous
  have hmap := map_diagCoord3_volume hσ ha₁ ha₂ ha₃ hTT b
  have hgm' : AEStronglyMeasurable g (Measure.map (diagCoord3 σ T b) volume) := by
    rw [hmap]
    exact hgm.mono_ac Measure.smul_absolutelyContinuous
  rw [← integral_map hcont.measurable.aemeasurable hgm', hmap, integral_smul_measure,
    smul_eq_mul, hint0, mul_zero]

private lemma integrable_add_pt3 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x => f x + g x) μ :=
  hf.add hg

private lemma integrable_sub_pt3 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x => f x - g x) μ :=
  hf.sub hg

private lemma integrable_cont_mul_u1Sq3_barta {Ω : Set Space3} (S : DirichletFirst4Spectrum3D Ω)
    {g : Space3 → ℝ} (hg : Continuous g) :
    Integrable (fun x : Space3 => g x * (S.u1 x) ^ 2) := by
  obtain ⟨R, hR⟩ := S.isBounded_domain.subset_closedBall (0 : Space3)
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_closedBall (0 : Space3) R).bddAbove_image hg.abs.continuousOn
  let M : ℝ := max M₀ 0
  refine (S.memH1_u1.integrable_sq.const_mul M).mono'
    (hg.aestronglyMeasurable.mul (S.memH1_u1.aestronglyMeasurable_val.pow 2))
    (ae_of_all _ (fun x => ?_))
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (S.u1 x))]
  by_cases hx : x ∈ Ω
  · have hle : |g x| ≤ M := (hM₀ ⟨x, hR hx, rfl⟩).trans (le_max_left _ _)
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  · rw [(S.memH1_u1.zero_outside x hx).1]
    simp

/-- 3D scale factor `σ = √λ₁ / π` matching `exists_diagonalized_isotropic_abTrial3D`. -/
def ppwScale3 {Ω : Set Space3} (S : DirichletFirst4Spectrum3D Ω) : ℝ :=
  Real.sqrt S.lam1 / Real.pi

lemma ppwScale3_pos {Ω : Set Space3} (S : DirichletFirst4Spectrum3D Ω) :
    0 < ppwScale3 S :=
  div_pos (Real.sqrt_pos.mpr S.lam1_pos) Real.pi_pos

lemma ppwScale3_sq {Ω : Set Space3} (S : DirichletFirst4Spectrum3D Ω) :
    (ppwScale3 S) ^ 2 = S.lam1 / Real.pi ^ 2 := by
  unfold ppwScale3
  rw [div_pow, Real.sq_sqrt S.lam1_pos.le]

lemma spaceGrad_comp_diagCoord3 {w : Space3 → ℝ} (hw : ContDiff ℝ 1 w)
    (σ : ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ) (b x : Space3) :
    spaceGrad (fun p => w (diagCoord3 σ T b p)) x =
      smul3 σ (matAct3 Tᵀ (spaceGrad w (diagCoord3 σ T b x))) := by
  let L1 : Space3 →L[ℝ] ℝ := fst ℝ ℝ (ℝ × ℝ)
  let L2 : Space3 →L[ℝ] ℝ := (fst ℝ ℝ ℝ).comp (snd ℝ ℝ (ℝ × ℝ))
  let L3 : Space3 →L[ℝ] ℝ := (snd ℝ ℝ ℝ).comp (snd ℝ ℝ (ℝ × ℝ))
  let Row (i : Fin 3) : Space3 →L[ℝ] ℝ :=
    (σ * T i 0) • L1 + (σ * T i 1) • L2 + (σ * T i 2) • L3
  let Ldiag : Space3 →L[ℝ] Space3 := (Row 0).prod ((Row 1).prod (Row 2))
  have hfd_diag : HasFDerivAt (diagCoord3 σ T b) Ldiag x := by
    have hr (i : Fin 3) :
        HasFDerivAt (fun p : Space3 =>
          σ * (T i 0 * p.1 + T i 1 * p.2.1 + T i 2 * p.2.2) - coord3 i b) (Row i) x := by
      have hlin := (((L1.hasFDerivAt (x := x)).const_mul (T i 0)).add
        ((L2.hasFDerivAt (x := x)).const_mul (T i 1))).add
        ((L3.hasFDerivAt (x := x)).const_mul (T i 2))
      refine ((hlin.const_mul σ).sub_const (coord3 i b)).congr_fderiv ?_
      refine ContinuousLinearMap.ext (fun v => ?_)
      simp [Row, L1, L2, L3, smul_eq_mul]
      ring
    have h0 := hr 0
    have h1 := hr 1
    have h2 := hr 2
    exact h0.prodMk (h1.prodMk h2)
  have hfd_w : HasFDerivAt w (fderiv ℝ w (diagCoord3 σ T b x)) (diagCoord3 σ T b x) :=
    (hw.differentiable one_ne_zero (diagCoord3 σ T b x)).hasFDerivAt
  have hcomp : fderiv ℝ (fun p => w (diagCoord3 σ T b p)) x =
      (fderiv ℝ w (diagCoord3 σ T b x)).comp Ldiag :=
    (hfd_w.comp x hfd_diag).fderiv
  unfold spaceGrad
  rw [hcomp]
  simp only [ContinuousLinearMap.comp_apply, fderiv_eq_euclidDot3_spaceGrad]
  dsimp [Ldiag, Row, L1, L2, L3, smul3, matAct3, euclidDot3]
  exact Prod.ext (by simp; ring)
    (Prod.ext (by simp; ring)
      (by simp; ring))

lemma normSq3_matAct3_transpose {a₁ a₂ a₃ : ℝ} {T : Matrix (Fin 3) (Fin 3) ℝ}
    (hTT : T * Tᵀ = Matrix.diagonal ![a₁, a₂, a₃]) (g : Space3) :
    euclidDot3 (matAct3 Tᵀ g) (matAct3 Tᵀ g) =
      a₁ * g.1 ^ 2 + a₂ * g.2.1 ^ 2 + a₃ * g.2.2 ^ 2 := by
  have entry (i j : Fin 3) :
      T i 0 * T j 0 + T i 1 * T j 1 + T i 2 * T j 2 =
        if i = j then ![a₁, a₂, a₃] i else 0 := by
    have h := congrFun (congrFun hTT i) j
    simpa only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply,
      Matrix.diagonal_apply] using h
  have e00 := entry 0 0; have e11 := entry 1 1; have e22 := entry 2 2
  have e01 := entry 0 1; have e02 := entry 0 2; have e12 := entry 1 2
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, Function.comp_apply,
    Fin.succ_zero_eq_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail] at e00 e11 e22 e01 e02 e12
  unfold euclidDot3 matAct3
  simp only [Matrix.transpose_apply]
  calc
    (T 0 0 * g.1 + T 1 0 * g.2.1 + T 2 0 * g.2.2) *
        (T 0 0 * g.1 + T 1 0 * g.2.1 + T 2 0 * g.2.2) +
      (T 0 1 * g.1 + T 1 1 * g.2.1 + T 2 1 * g.2.2) *
        (T 0 1 * g.1 + T 1 1 * g.2.1 + T 2 1 * g.2.2) +
      (T 0 2 * g.1 + T 1 2 * g.2.1 + T 2 2 * g.2.2) *
        (T 0 2 * g.1 + T 1 2 * g.2.1 + T 2 2 * g.2.2)
        = (T 0 0 * T 0 0 + T 0 1 * T 0 1 + T 0 2 * T 0 2) * g.1 ^ 2 +
          (T 1 0 * T 1 0 + T 1 1 * T 1 1 + T 1 2 * T 1 2) * g.2.1 ^ 2 +
          (T 2 0 * T 2 0 + T 2 1 * T 2 1 + T 2 2 * T 2 2) * g.2.2 ^ 2 +
          2 * (T 0 0 * T 1 0 + T 0 1 * T 1 1 + T 0 2 * T 1 2) * g.1 * g.2.1 +
          2 * (T 0 0 * T 2 0 + T 0 1 * T 2 1 + T 0 2 * T 2 2) * g.1 * g.2.2 +
          2 * (T 1 0 * T 2 0 + T 1 1 * T 2 1 + T 1 2 * T 2 2) * g.2.1 * g.2.2 := by ring
    _ = a₁ * g.1 ^ 2 + a₂ * g.2.1 ^ 2 + a₃ * g.2.2 ^ 2 := by
          rw [e00, e11, e22, e01, e02, e12]; ring

/-! ### 3. Three-Dimensional Piecewise-`C¹` Directional Integration by Parts on `H¹₀(Ω)` -/

/-- Step 1 of directional integration by parts in `y₁`: exact identity for any `C¹_c(Ω)` test function `φ`. -/
private lemma integral_d1_testFunction3_eq_zero {Ω : Set Space3}
    {σ a₁ a₂ a₃ R₁ R₂ R₃ : ℝ} {T : Matrix (Fin 3) (Fin 3) ℝ}
    (hσ : 0 < σ) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hR₁ : 0 < R₁)
    (hTT : T * Tᵀ = Matrix.diagonal ![a₁, a₂, a₃]) (b : Space3)
    {F dF : Space3 → ℝ} (hF_cont : Continuous F)
    (hdF_meas : AEStronglyMeasurable dF volume)
    {BdF : ℝ} (hdF_bdd : ∀ y, |dF y| ≤ BdF)
    (hderiv : ∀ y, y ∉ bartaSurfaceSet3 R₁ R₂ R₃ →
      HasDerivAt (fun s => F (s, y.2.1, y.2.2)) (dF y) y.1)
    (φ : Space3 → ℝ) (hφ : IsTestFunction3 Ω φ) :
    ∫ x : Space3, (a₁ * (dF (diagCoord3 σ T b x) * (φ x) ^ 2) +
      2 * (F (diagCoord3 σ T b x) * φ x * ((matAct3 T (spaceGrad φ x)).1 / σ))) = 0 := by
  have hσ_ne : σ ≠ 0 := ne_of_gt hσ
  have ha₁_ne : a₁ ≠ 0 := ne_of_gt ha₁
  set yMap : Space3 → Space3 := diagCoord3 σ T b
  set xMap : Space3 → Space3 := diagInvCoord3 σ a₁ a₂ a₃ T b
  have hx_diff : ContDiff ℝ 1 xMap := by
    unfold xMap diagInvCoord3 smul3 matAct3 add3
    have hc1 := contDiff_fst (E := ℝ) (F := ℝ × ℝ) (𝕜 := ℝ) (n := 1)
    have hc2 := (contDiff_fst (E := ℝ) (F := ℝ) (𝕜 := ℝ) (n := 1)).comp
      (contDiff_snd (E := ℝ) (F := ℝ × ℝ) (𝕜 := ℝ) (n := 1))
    have hc3 := (contDiff_snd (E := ℝ) (F := ℝ) (𝕜 := ℝ) (n := 1)).comp
      (contDiff_snd (E := ℝ) (F := ℝ × ℝ) (𝕜 := ℝ) (n := 1))
    have row (M0 M1 M2 : ℝ) :
        ContDiff ℝ 1 (fun y : Space3 =>
          1 / σ * (M0 * (y.1 + b.1) + M1 * (y.2.1 + b.2.1) + M2 * (y.2.2 + b.2.2))) :=
      contDiff_const.mul
        (((contDiff_const.mul (hc1.add contDiff_const)).add
          (contDiff_const.mul (hc2.add contDiff_const))).add
          (contDiff_const.mul (hc3.add contDiff_const)))
    exact (row _ _ _).prodMk ((row _ _ _).prodMk (row _ _ _))
  let a0 : Fin 3 := ⟨0, by decide⟩
  let a1 : Fin 3 := ⟨1, by decide⟩
  let a2 : Fin 3 := ⟨2, by decide⟩
  let ψ : Space3 → ℝ := fun y => φ (xMap y)
  let d₁ψ : Space3 → ℝ := fun y => (matAct3 T (spaceGrad φ (xMap y))).1 / (σ * a₁)
  have hψ_cd : ContDiff ℝ 1 ψ := hφ.1.comp hx_diff
  have hψ_cont : Continuous ψ := hψ_cd.continuous
  have hd₁ψ_cont : Continuous d₁ψ := by
    have hc0 : Continuous (fun y : Space3 => (spaceGrad φ (xMap y)).1) :=
      (continuous_coord3_spaceGrad hφ.1 a0).comp hx_diff.continuous
    have hc1 : Continuous (fun y : Space3 => (spaceGrad φ (xMap y)).2.1) :=
      (continuous_coord3_spaceGrad hφ.1 a1).comp hx_diff.continuous
    have hc2 : Continuous (fun y : Space3 => (spaceGrad φ (xMap y)).2.2) :=
      (continuous_coord3_spaceGrad hφ.1 a2).comp hx_diff.continuous
    dsimp [d₁ψ, matAct3]
    exact ((((continuous_const.mul hc0).add (continuous_const.mul hc1)).add
      (continuous_const.mul hc2)).div_const _)
  obtain ⟨Rx, hRx⟩ :=
    Metric.isBounded_iff_subset_closedBall (zero3 : Space3) |>.mp hφ.2.1.isBounded
  let Rx' : ℝ := max Rx 0
  let Tsum : ℝ :=
    |T 0 0| + |T 0 1| + |T 0 2| + |T 1 0| + |T 1 1| + |T 1 2| + |T 2 0| + |T 2 1| + |T 2 2|
  let My : ℝ := 1 + σ * Tsum * Rx' + |b.1| + |b.2.1| + |b.2.2|
  have hMy_pos : 0 < My := by
    have : 0 ≤ Rx' := le_max_right Rx 0
    have : 0 ≤ Tsum := by dsimp [Tsum]; positivity
    dsimp [My]; positivity
  have hnot_tsupp : ∀ y : Space3,
      My ≤ |y.1| ∨ My ≤ |y.2.1| ∨ My ≤ |y.2.2| → xMap y ∉ tsupport φ := by
    intro y hy hmem
    have hball := hRx hmem
    rw [Metric.mem_closedBall, Prod.dist_eq, Prod.dist_eq, dist_zero_right, dist_zero_right,
      dist_zero_right, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs] at hball
    have hx1 : |(xMap y).1| ≤ Rx' :=
      (le_max_left _ _).trans (hball.trans (le_max_left Rx 0))
    have hx23 : max |(xMap y).2.1| |(xMap y).2.2| ≤ Rx' :=
      (le_max_right _ _).trans (hball.trans (le_max_left Rx 0))
    have hx2 : |(xMap y).2.1| ≤ Rx' := (le_max_left _ _).trans hx23
    have hx3 : |(xMap y).2.2| ≤ Rx' := (le_max_right _ _).trans hx23
    have hy_eq : yMap (xMap y) = y :=
      diagCoord3_comp_diagInvCoord3 hσ ha₁ ha₂ ha₃ hTT b y
    have hrow_lt (i : Fin 3) : |coord3 i y| < My := by
      rw [← hy_eq]
      have hci : coord3 i (yMap (xMap y)) =
          σ * (T i 0 * (xMap y).1 + T i 1 * (xMap y).2.1 + T i 2 * (xMap y).2.2) - coord3 i b := by
        fin_cases i <;> rfl
      rw [hci]
      have h1 := abs_sub (σ * (T i 0 * (xMap y).1 + T i 1 * (xMap y).2.1 + T i 2 * (xMap y).2.2))
        (coord3 i b)
      rw [abs_mul, abs_of_pos hσ] at h1
      have h2a := abs_add_le (T i 0 * (xMap y).1 + T i 1 * (xMap y).2.1) (T i 2 * (xMap y).2.2)
      have h2b := abs_add_le (T i 0 * (xMap y).1) (T i 1 * (xMap y).2.1)
      rw [abs_mul, abs_mul] at h2b
      rw [abs_mul (T i 2)] at h2a
      have h2 : |T i 0 * (xMap y).1 + T i 1 * (xMap y).2.1 + T i 2 * (xMap y).2.2| ≤
          |T i 0| * |(xMap y).1| + |T i 1| * |(xMap y).2.1| + |T i 2| * |(xMap y).2.2| := by
        linarith
      have h3 : |T i 0| * |(xMap y).1| + |T i 1| * |(xMap y).2.1| + |T i 2| * |(xMap y).2.2| ≤
          (|T i 0| + |T i 1| + |T i 2|) * Rx' := by
        nlinarith [abs_nonneg (T i 0), abs_nonneg (T i 1), abs_nonneg (T i 2)]
      have h4 : |T i 0| + |T i 1| + |T i 2| ≤ Tsum ∧ |coord3 i b| ≤ |b.1| + |b.2.1| + |b.2.2| := by
        fin_cases i
        · change |T 0 0| + |T 0 1| + |T 0 2| ≤ Tsum ∧ |b.1| ≤ |b.1| + |b.2.1| + |b.2.2|
          dsimp only [Tsum]; constructor <;>
            linarith [abs_nonneg (T 1 0), abs_nonneg (T 1 1), abs_nonneg (T 1 2),
              abs_nonneg (T 2 0), abs_nonneg (T 2 1), abs_nonneg (T 2 2),
              abs_nonneg b.2.1, abs_nonneg b.2.2]
        · change |T 1 0| + |T 1 1| + |T 1 2| ≤ Tsum ∧ |b.2.1| ≤ |b.1| + |b.2.1| + |b.2.2|
          dsimp only [Tsum]; constructor <;>
            linarith [abs_nonneg (T 0 0), abs_nonneg (T 0 1), abs_nonneg (T 0 2),
              abs_nonneg (T 2 0), abs_nonneg (T 2 1), abs_nonneg (T 2 2),
              abs_nonneg b.1, abs_nonneg b.2.2]
        · change |T 2 0| + |T 2 1| + |T 2 2| ≤ Tsum ∧ |b.2.2| ≤ |b.1| + |b.2.1| + |b.2.2|
          dsimp only [Tsum]; constructor <;>
            linarith [abs_nonneg (T 0 0), abs_nonneg (T 0 1), abs_nonneg (T 0 2),
              abs_nonneg (T 1 0), abs_nonneg (T 1 1), abs_nonneg (T 1 2),
              abs_nonneg b.1, abs_nonneg b.2.1]
      have hRx_nn : 0 ≤ Rx' := le_max_right Rx 0
      have hmul1 : |T i 0 * (xMap y).1 + T i 1 * (xMap y).2.1 + T i 2 * (xMap y).2.2| ≤ Tsum * Rx' :=
        h2.trans (h3.trans (mul_le_mul_of_nonneg_right h4.1 hRx_nn))
      have hmul2 : σ * |T i 0 * (xMap y).1 + T i 1 * (xMap y).2.1 + T i 2 * (xMap y).2.2| ≤ σ * (Tsum * Rx') :=
        mul_le_mul_of_nonneg_left hmul1 hσ.le
      dsimp only [My]
      linarith [h1, hmul2, h4.2]
    have h0 := hrow_lt a0
    have h1 := hrow_lt a1
    have h2 := hrow_lt a2
    simp only [a0, a1, a2, coord3_zero_idx, coord3_one_idx, coord3_two_idx] at h0 h1 h2
    rcases hy with h | h | h <;> linarith
  have hψ_zero : ∀ y : Space3,
      My ≤ |y.1| ∨ My ≤ |y.2.1| ∨ My ≤ |y.2.2| → ψ y = 0 ∧ d₁ψ y = 0 := by
    intro y hy
    have hnot := hnot_tsupp y hy
    have hφ0 : φ (xMap y) = 0 := image_eq_zero_of_notMem_tsupport hnot
    have hev : φ =ᶠ[𝓝 (xMap y)] 0 := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with q hq
      exact image_eq_zero_of_notMem_tsupport hq
    have hfd0 : fderiv ℝ φ (xMap y) = 0 := by rw [hev.fderiv_eq]; simp
    have hsg0 : spaceGrad φ (xMap y) = zero3 := by
      unfold spaceGrad zero3; rw [hfd0]; simp
    refine ⟨hφ0, ?_⟩
    dsimp [d₁ψ, matAct3]; rw [hsg0]; simp
  have hψ_deriv : ∀ y : Space3, HasDerivAt (fun s => ψ (s, y.2)) (d₁ψ y) y.1 := by
    intro y
    have hfd : HasFDerivAt φ (fderiv ℝ φ (xMap y)) (xMap y) :=
      (hφ.1.differentiable one_ne_zero (xMap y)).hasFDerivAt
    let M := diagInvMat3 a₁ a₂ a₃ T
    have hM00 : M 0 0 = T 0 0 * a₁⁻¹ := by
      dsimp [M, diagInvMat3]
      simp [Matrix.mul_apply, Matrix.diagonal_apply]
    have hM10 : M 1 0 = T 0 1 * a₁⁻¹ := by
      dsimp [M, diagInvMat3]
      simp [Matrix.mul_apply, Matrix.diagonal_apply]
    have hM20 : M 2 0 = T 0 2 * a₁⁻¹ := by
      dsimp [M, diagInvMat3]
      simp [Matrix.mul_apply, Matrix.diagonal_apply]
    let v1 : Space3 := (T 0 0 / (σ * a₁), T 0 1 / (σ * a₁), T 0 2 / (σ * a₁))
    have hx_line : HasDerivAt (fun s : ℝ => xMap (s, y.2)) v1 y.1 := by
      change HasDerivAt
        (fun s : ℝ =>
          ((1 / σ) * (M 0 0 * (s + b.1) + M 0 1 * (y.2.1 + b.2.1) + M 0 2 * (y.2.2 + b.2.2)),
           (1 / σ) * (M 1 0 * (s + b.1) + M 1 1 * (y.2.1 + b.2.1) + M 1 2 * (y.2.2 + b.2.2)),
           (1 / σ) * (M 2 0 * (s + b.1) + M 2 1 * (y.2.1 + b.2.1) + M 2 2 * (y.2.2 + b.2.2))))
        v1 y.1
      have hrow (i : Fin 3) (ti : ℝ) (hMi : M i 0 = ti * a₁⁻¹) :
          HasDerivAt
            (fun s : ℝ =>
              (1 / σ) * (M i 0 * (s + b.1) + M i 1 * (y.2.1 + b.2.1) + M i 2 * (y.2.2 + b.2.2)))
            (ti / (σ * a₁)) y.1 := by
        have ha := (((((hasDerivAt_id' y.1).add_const b.1).const_mul (M i 0)).add_const
          (M i 1 * (y.2.1 + b.2.1))).add_const (M i 2 * (y.2.2 + b.2.2))).const_mul (1 / σ)
        refine ha.congr_deriv ?_
        rw [hMi]
        field_simp [hσ_ne, ha₁_ne]
      exact (hrow 0 (T 0 0) hM00).prodMk
        ((hrow 1 (T 0 1) hM10).prodMk (hrow 2 (T 0 2) hM20))
    have hcomp := hfd.comp_hasDerivAt y.1 hx_line
    refine hcomp.congr_deriv ?_
    rw [fderiv_eq_euclidDot3_spaceGrad]
    dsimp [v1, d₁ψ, euclidDot3, matAct3]
    ring
  let G_y : Space3 → ℝ := fun y =>
    a₁ * (dF y * (ψ y) ^ 2 + F y * (2 * ψ y * d₁ψ y))
  let Kbox : Set Space3 := Icc (-My) My ×ˢ (Icc (-My) My ×ˢ Icc (-My) My)
  have hKbox : IsCompact Kbox := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hmem_Kbox : ∀ y : Space3, ψ y ≠ 0 → y ∈ Kbox := by
    intro y hne
    have hlt : |y.1| < My ∧ |y.2.1| < My ∧ |y.2.2| < My := by
      by_contra hnot
      have hor : My ≤ |y.1| ∨ My ≤ |y.2.1| ∨ My ≤ |y.2.2| := by
        by_cases h1 : |y.1| < My
        · by_cases h2 : |y.2.1| < My
          · have h3 : ¬ |y.2.2| < My := fun h3 => hnot ⟨h1, h2, h3⟩
            exact Or.inr (Or.inr (not_lt.mp h3))
          · exact Or.inr (Or.inl (not_lt.mp h2))
        · exact Or.inl (not_lt.mp h1)
      exact hne (hψ_zero y hor).1
    exact ⟨abs_le.mp hlt.1.le, abs_le.mp hlt.2.1.le, abs_le.mp hlt.2.2.le⟩
  have hcs_ψ2 : HasCompactSupport (fun y : Space3 => (ψ y) ^ 2) := by
    refine HasCompactSupport.of_support_subset_isCompact hKbox (fun y hy => ?_)
    rw [Function.mem_support] at hy
    exact hmem_Kbox y (fun h0 => hy (by rw [h0]; norm_num))
  have hcs_term2 : HasCompactSupport (fun y : Space3 => F y * (2 * ψ y * d₁ψ y)) := by
    refine HasCompactSupport.of_support_subset_isCompact hKbox (fun y hy => ?_)
    rw [Function.mem_support] at hy
    exact hmem_Kbox y (fun h0 => hy (by rw [h0]; ring))
  have hint_ψ2 : Integrable (fun y : Space3 => (ψ y) ^ 2) :=
    (hψ_cont.pow 2).integrable_of_hasCompactSupport hcs_ψ2
  have hint_t1 : Integrable (fun y : Space3 => dF y * (ψ y) ^ 2) := by
    refine (hint_ψ2.const_mul BdF).mono'
      (hdF_meas.mul (hψ_cont.pow 2).aestronglyMeasurable) (ae_of_all _ (fun y => ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (ψ y))]
    exact mul_le_mul_of_nonneg_right (hdF_bdd y) (sq_nonneg _)
  have hint_t2 : Integrable (fun y : Space3 => F y * (2 * ψ y * d₁ψ y)) :=
    (hF_cont.mul ((continuous_const.mul hψ_cont).mul hd₁ψ_cont)).integrable_of_hasCompactSupport
      hcs_term2
  have hint_Gy : Integrable G_y := (integrable_add_pt3 hint_t1 hint_t2).const_mul a₁
  have hGy_int0 : ∫ y : Space3, G_y y = 0 := by
    change (∫ y : ℝ × (ℝ × ℝ), G_y y ∂(volume.prod volume)) = 0
    rw [MeasureTheory.integral_prod_symm _ hint_Gy]
    have hslice_int : ∀ᵐ p : ℝ × ℝ, Integrable (fun y₁ : ℝ => G_y (y₁, p)) :=
      hint_Gy.prod_left_ae
    have hslice_zero : ∀ᵐ p : ℝ × ℝ, ∫ y₁ : ℝ, G_y (y₁, p) = 0 := by
      filter_upwards [hslice_int] with p hint_s
      let g : ℝ → ℝ := fun s => a₁ * (F (s, p) * (ψ (s, p)) ^ 2)
      have hg_cont : Continuous g :=
        continuous_const.mul ((hF_cont.comp (Continuous.prodMk_left p)).mul
          ((hψ_cont.comp (Continuous.prodMk_left p)).pow 2))
      have hg_zero : ∀ s : ℝ, My ≤ |s| → g s = 0 := by
        intro s hs
        have h0 := (hψ_zero (s, p) (Or.inl hs)).1
        dsimp [g]; rw [h0]; ring
      have hg'_zero : ∀ s : ℝ, My < |s| → G_y (s, p) = 0 := by
        intro s hs
        have h0 := hψ_zero (s, p) (Or.inl (le_of_lt hs))
        dsimp [G_y]; rw [h0.1, h0.2]; ring
      have hg_deriv : ∀ s : ℝ, s ∉ (bartaChordFinsetX3 R₁ R₂ R₃ p.1 p.2 : Set ℝ) →
          HasDerivAt g (G_y (s, p)) s := by
        intro s hs
        have hnot_surf : (s, p) ∉ bartaSurfaceSet3 R₁ R₂ R₃ :=
          fun hc => hs (Finset.mem_coe.mpr (mem_bartaChordFinsetX3_of_surface hR₁ (y := (s, p)) hc))
        have hdF_s := hderiv (s, p) hnot_surf
        have hdψ_s := hψ_deriv (s, p)
        have hdψ2 : HasDerivAt (fun t => (ψ (t, p)) ^ 2) (2 * ψ (s, p) * d₁ψ (s, p)) s := by
          have hm := hdψ_s.mul hdψ_s
          refine (hm.congr_deriv (by ring)).congr_of_eventuallyEq
            (Eventually.of_forall (fun t => sq (ψ (t, p))))
        exact ((hdF_s.mul hdψ2).const_mul a₁).congr_deriv rfl
      exact integral_eq_zero_of_hasDerivAt_off_finset3
        (bartaChordFinsetX3 R₁ R₂ R₃ p.1 p.2) hMy_pos hg_cont hg_zero hg'_zero hg_deriv hint_s
    rw [integral_congr_ae hslice_zero, integral_zero]
  have hpull := integral_comp_diagCoord3_eq_zero hσ ha₁ ha₂ ha₃ hTT b
    hint_Gy.aestronglyMeasurable hGy_int0
  refine Eq.trans (integral_congr_ae (ae_of_all _ (fun x => ?_))) hpull
  have hinv : xMap (yMap x) = x := diagInvCoord3_comp_diagCoord3 hσ ha₁ ha₂ ha₃ hTT b x
  dsimp [G_y, ψ, d₁ψ, yMap]
  rw [hinv]
  field_simp [hσ_ne, ha₁_ne]

/-- Directional integration by parts in `y₁` against `(S.u1 x)²` across `bartaSurfaceSet3 R₁ R₂ R₃`. -/
theorem integral_d1_mul_u1Sq3_eq {Ω : Set Space3} (S : DirichletFirst4Spectrum3D Ω)
    {a₁ a₂ a₃ R₁ R₂ R₃ : ℝ} {T : Matrix (Fin 3) (Fin 3) ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hR₁ : 0 < R₁)
    (hTT : T * Tᵀ = Matrix.diagonal ![a₁, a₂, a₃]) (b : Space3)
    {F dF : Space3 → ℝ} (hF_cont : Continuous F)
    {BF : ℝ} (hBF : 0 ≤ BF) (hF_bdd : ∀ y, |F y| ≤ BF)
    (hdF_meas : AEStronglyMeasurable dF volume)
    {BdF : ℝ} (hBdF : 0 ≤ BdF) (hdF_bdd : ∀ y, |dF y| ≤ BdF)
    (hderiv : ∀ y, y ∉ bartaSurfaceSet3 R₁ R₂ R₃ →
      HasDerivAt (fun s => F (s, y.2.1, y.2.2)) (dF y) y.1) :
    a₁ * (∫ x : Space3, dF (diagCoord3 (ppwScale3 S) T b x) * (S.u1 x) ^ 2) =
      -2 * (∫ x : Space3, F (diagCoord3 (ppwScale3 S) T b x) * S.u1 x *
        ((matAct3 T (S.du1 x)).1 / ppwScale3 S)) := by
  set σ := ppwScale3 S
  have hσ : 0 < σ := ppwScale3_pos S
  have hσ_ne : σ ≠ 0 := ne_of_gt hσ
  set yMap : Space3 → Space3 := diagCoord3 σ T b
  have hy_cont : Continuous yMap := (contDiff_diagCoord3 σ T b).continuous
  have hy_qmp : QuasiMeasurePreserving yMap volume volume :=
    quasiMeasurePreserving_diagCoord3 hσ ha₁ ha₂ ha₃ hTT b
  let a0 : Fin 3 := ⟨0, by decide⟩
  let a1 : Fin 3 := ⟨1, by decide⟩
  let a2 : Fin 3 := ⟨2, by decide⟩
  -- Step 2: pass from φ_n → S.u1 in H¹(ℝ³)
  rcases S.memH1_u1.approx with ⟨φ, hφ, hu_lim, hg_lim⟩
  have hint_u2 : Integrable (fun x : Space3 => (S.u1 x) ^ 2) := S.memH1_u1.integrable_sq
  have hm_v1 : AEStronglyMeasurable (fun x : Space3 => (matAct3 T (S.du1 x)).1 / σ) volume := by
    have h := (((S.memH1_u1.aestronglyMeasurable_grad a0).const_mul (T 0 0)).add
      ((S.memH1_u1.aestronglyMeasurable_grad a1).const_mul (T 0 1)) |>.add
      ((S.memH1_u1.aestronglyMeasurable_grad a2).const_mul (T 0 2))).const_mul (1 / σ)
    exact h.congr (ae_of_all _ (fun x => by
      simp only [Pi.add_apply, matAct3, a0, a1, a2, coord3_zero_idx, coord3_one_idx, coord3_two_idx]; ring))
  have hm_vn : ∀ n : ℕ,
      AEStronglyMeasurable (fun x : Space3 => (matAct3 T (spaceGrad (φ n) x)).1 / σ) volume := by
    intro n
    exact (((((continuous_coord3_spaceGrad (hφ n).1 a0).const_mul (T 0 0)).add
      ((continuous_coord3_spaceGrad (hφ n).1 a1).const_mul (T 0 1))).add
      ((continuous_coord3_spaceGrad (hφ n).1 a2).const_mul (T 0 2))).div_const σ).aestronglyMeasurable
  have hint_LHS : Integrable (fun x : Space3 => dF (yMap x) * (S.u1 x) ^ 2) := by
    refine (hint_u2.const_mul BdF).mono'
      ((hdF_meas.comp_quasiMeasurePreserving hy_qmp).mul (S.memH1_u1.aestronglyMeasurable_val.pow 2))
      (ae_of_all _ (fun x => ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (S.u1 x))]
    exact mul_le_mul_of_nonneg_right (hdF_bdd (yMap x)) (sq_nonneg _)
  have hint_v1_sq : Integrable (fun x : Space3 => ((matAct3 T (S.du1 x)).1 / σ) ^ 2) := by
    have h0 := S.memH1_u1.integrable_grad_sq a0
    have h1 := S.memH1_u1.integrable_grad_sq a1
    have h2 := S.memH1_u1.integrable_grad_sq a2
    refine ((integrable_add_pt3
      (integrable_add_pt3 (h0.const_mul (3 * (T 0 0) ^ 2)) (h1.const_mul (3 * (T 0 1) ^ 2)))
      (h2.const_mul (3 * (T 0 2) ^ 2))).div_const (σ ^ 2)).mono' (hm_v1.pow 2)
      (ae_of_all _ (fun x => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), div_pow]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg σ)
    dsimp [matAct3, a0, a1, a2, coord3]
    exact sq_lin_comb3_le (T 0 0) (T 0 1) (T 0 2) (S.du1 x).1 (S.du1 x).2.1 (S.du1 x).2.2
  have hint_u_v1 : Integrable (fun x : Space3 => |S.u1 x * ((matAct3 T (S.du1 x)).1 / σ)|) :=
    integrable3_abs_mul_of_integrable_sq S.memH1_u1.aestronglyMeasurable_val hm_v1 hint_u2 hint_v1_sq
  have hint_RHS :
      Integrable (fun x : Space3 => F (yMap x) * S.u1 x * ((matAct3 T (S.du1 x)).1 / σ)) := by
    refine (hint_u_v1.const_mul BF).mono'
      (((hF_cont.comp hy_cont).aestronglyMeasurable.mul S.memH1_u1.aestronglyMeasurable_val).mul hm_v1)
      (ae_of_all _ (fun x => ?_))
    rw [Real.norm_eq_abs, mul_assoc, abs_mul]
    exact mul_le_mul_of_nonneg_right (hF_bdd (yMap x)) (abs_nonneg _)
  have ht_sqrt : ∀ {f : ℕ → ℝ} {c : ℝ}, Tendsto f atTop (𝓝 c) →
      Tendsto (fun n => Real.sqrt (f n)) atTop (𝓝 (Real.sqrt c)) :=
    fun hf => (Real.continuous_sqrt.tendsto _).comp hf
  have hint_vn2_all : ∀ n : ℕ,
      Integrable (fun x : Space3 => ((matAct3 T (spaceGrad (φ n) x)).1 / σ) ^ 2) := by
    intro n
    have h0 := (hφ n).integrable_fderiv_sq (1, 0, 0)
    have h1 := (hφ n).integrable_fderiv_sq (0, 1, 0)
    have h2 := (hφ n).integrable_fderiv_sq (0, 0, 1)
    refine ((integrable_add_pt3
      (integrable_add_pt3 (h0.const_mul (3 * (T 0 0) ^ 2)) (h1.const_mul (3 * (T 0 1) ^ 2)))
      (h2.const_mul (3 * (T 0 2) ^ 2))).div_const (σ ^ 2)).mono' ((hm_vn n).pow 2)
      (ae_of_all _ (fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), div_pow]
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg σ)
        exact sq_lin_comb3_le (T 0 0) (T 0 1) (T 0 2)
          (fderiv ℝ (φ n) x (1, 0, 0)) (fderiv ℝ (φ n) x (0, 1, 0)) (fderiv ℝ (φ n) x (0, 0, 1))))
  have hLHS_tend :
      Tendsto (fun n => ∫ x : Space3, dF (yMap x) * (φ n x) ^ 2) atTop
        (𝓝 (∫ x : Space3, dF (yMap x) * (S.u1 x) ^ 2)) := by
    apply tendsto_of_abs_sub_tendsto_zero3
    have hsum_lim : Tendsto (fun n =>
        BdF * (Real.sqrt (∫ x : Space3, (φ n x - S.u1 x) ^ 2) *
          Real.sqrt ((2 * ∫ x : Space3, (φ n x - S.u1 x) ^ 2) +
            (8 * ∫ x : Space3, (S.u1 x) ^ 2))))
        atTop (𝓝 0) := by
      have h0 : BdF * (Real.sqrt 0 *
          Real.sqrt (2 * 0 + (8 * ∫ x : Space3, (S.u1 x) ^ 2))) = 0 := by simp
      rw [← h0]
      exact (tendsto_const_nhds (x := BdF)).mul ((ht_sqrt hu_lim).mul
        (ht_sqrt ((hu_lim.const_mul 2).add
          (tendsto_const_nhds (x := 8 * ∫ x : Space3, (S.u1 x) ^ 2)))))
    refine squeeze_zero (fun _ => abs_nonneg _) (fun n => ?_) hsum_lim
    have hint_φ2 : Integrable (fun x : Space3 => (φ n x) ^ 2) := (hφ n).integrable_sq
    have hint_dF_φ2 : Integrable (fun x : Space3 => dF (yMap x) * (φ n x) ^ 2) := by
      refine (hint_φ2.const_mul BdF).mono'
        ((hdF_meas.comp_quasiMeasurePreserving hy_qmp).mul
          ((hφ n).1.continuous.aestronglyMeasurable.pow 2))
        (ae_of_all _ (fun x => ?_))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (φ n x))]
      exact mul_le_mul_of_nonneg_right (hdF_bdd (yMap x)) (sq_nonneg _)
    rw [← integral_sub hint_dF_φ2 hint_LHS]
    have hint_sub2 : Integrable (fun x : Space3 => (φ n x - S.u1 x) ^ 2) :=
      ((integrable_add_pt3 hint_φ2 hint_u2).const_mul 2).mono'
        (((hφ n).1.continuous.aestronglyMeasurable.sub S.memH1_u1.aestronglyMeasurable_val).pow 2)
        (ae_of_all _ (fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          nlinarith [sq_nonneg (φ n x + S.u1 x)]))
    have hint_add2 : Integrable (fun x : Space3 => (φ n x + S.u1 x) ^ 2) :=
      ((integrable_add_pt3 hint_φ2 hint_u2).const_mul 2).mono'
        (((hφ n).1.continuous.aestronglyMeasurable.add S.memH1_u1.aestronglyMeasurable_val).pow 2)
        (ae_of_all _ (fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          nlinarith [sq_nonneg (φ n x - S.u1 x)]))
    have hdiff_int : Integrable (fun x : Space3 => |φ n x - S.u1 x| * |φ n x + S.u1 x|) := by
      have h := integrable3_abs_mul_of_integrable_sq
        ((hφ n).1.continuous.aestronglyMeasurable.sub S.memH1_u1.aestronglyMeasurable_val)
        ((hφ n).1.continuous.aestronglyMeasurable.add S.memH1_u1.aestronglyMeasurable_val)
        hint_sub2 hint_add2
      exact h.congr (ae_of_all _ (fun x => abs_mul _ _))
    have h1 : |∫ x : Space3, (dF (yMap x) * (φ n x) ^ 2 - dF (yMap x) * (S.u1 x) ^ 2)| ≤
        BdF * ∫ x : Space3, |φ n x - S.u1 x| * |φ n x + S.u1 x| := by
      calc
        |∫ x : Space3, (dF (yMap x) * (φ n x) ^ 2 - dF (yMap x) * (S.u1 x) ^ 2)|
            ≤ ∫ x : Space3, |dF (yMap x) * (φ n x) ^ 2 - dF (yMap x) * (S.u1 x) ^ 2| :=
              abs_integral_le_integral_abs
        _ ≤ ∫ x : Space3, BdF * (|φ n x - S.u1 x| * |φ n x + S.u1 x|) := by
              refine integral_mono (integrable_sub_pt3 hint_dF_φ2 hint_LHS).abs
                (hdiff_int.const_mul BdF) (fun x => ?_)
              have hfac : dF (yMap x) * (φ n x) ^ 2 - dF (yMap x) * (S.u1 x) ^ 2 =
                  dF (yMap x) * ((φ n x - S.u1 x) * (φ n x + S.u1 x)) := by ring
              rw [hfac, abs_mul, abs_mul]
              exact mul_le_mul_of_nonneg_right (hdF_bdd (yMap x)) (by positivity)
        _ = BdF * ∫ x : Space3, |φ n x - S.u1 x| * |φ n x + S.u1 x| := integral_const_mul _ _
    have hcs := sq_integral3_abs_mul_le
      ((hφ n).1.continuous.aestronglyMeasurable.sub S.memH1_u1.aestronglyMeasurable_val)
      ((hφ n).1.continuous.aestronglyMeasurable.add S.memH1_u1.aestronglyMeasurable_val)
      hint_sub2 hint_add2
    have hcs' : (∫ x : Space3, |φ n x - S.u1 x| * |φ n x + S.u1 x|) ^ 2 ≤
        (∫ x : Space3, (φ n x - S.u1 x) ^ 2) * (∫ x : Space3, (φ n x + S.u1 x) ^ 2) := by
      rwa [show (fun x : Space3 => |φ n x - S.u1 x| * |φ n x + S.u1 x|) =
        fun x => |(φ n x - S.u1 x) * (φ n x + S.u1 x)| by ext x; exact (abs_mul _ _).symm]
    have hsum_le : ∫ x : Space3, (φ n x + S.u1 x) ^ 2 ≤
        (2 * ∫ x : Space3, (φ n x - S.u1 x) ^ 2) + (8 * ∫ x : Space3, (S.u1 x) ^ 2) := by
      have heq : (2 * ∫ x : Space3, (φ n x - S.u1 x) ^ 2) + (8 * ∫ x : Space3, (S.u1 x) ^ 2) =
          ∫ x : Space3, (2 * (φ n x - S.u1 x) ^ 2 + 8 * (S.u1 x) ^ 2) := by
        rw [integral_add (hint_sub2.const_mul 2) (hint_u2.const_mul 8),
          integral_const_mul, integral_const_mul]
      rw [heq]
      exact integral_mono hint_add2
        (integrable_add_pt3 (hint_sub2.const_mul 2) (hint_u2.const_mul 8))
        (fun x => by nlinarith [sq_nonneg (φ n x - 3 * S.u1 x)])
    have hprod_le : ∫ x : Space3, |φ n x - S.u1 x| * |φ n x + S.u1 x| ≤
        Real.sqrt (∫ x : Space3, (φ n x - S.u1 x) ^ 2) *
          Real.sqrt ((2 * ∫ x : Space3, (φ n x - S.u1 x) ^ 2) +
            (8 * ∫ x : Space3, (S.u1 x) ^ 2)) := by
      have hnn : 0 ≤ ∫ x : Space3, |φ n x - S.u1 x| * |φ n x + S.u1 x| :=
        integral_nonneg (fun _ => by positivity)
      rw [← Real.sqrt_sq hnn, ← Real.sqrt_mul (integral_nonneg (fun _ => sq_nonneg _))]
      exact Real.sqrt_le_sqrt (hcs'.trans (mul_le_mul_of_nonneg_left hsum_le
        (integral_nonneg (fun _ => sq_nonneg _))))
    exact h1.trans (mul_le_mul_of_nonneg_left hprod_le hBdF)
  have hRHS_tend :
      Tendsto (fun n => ∫ x : Space3, F (yMap x) * φ n x * ((matAct3 T (spaceGrad (φ n) x)).1 / σ))
        atTop (𝓝 (∫ x : Space3, F (yMap x) * S.u1 x * ((matAct3 T (S.du1 x)).1 / σ))) := by
    let v1_n : ℕ → Space3 → ℝ := fun n x => (matAct3 T (spaceGrad (φ n) x)).1 / σ
    let v1 : Space3 → ℝ := fun x => (matAct3 T (S.du1 x)).1 / σ
    have hv1_lim : Tendsto (fun n => ∫ x : Space3, (v1_n n x - v1 x) ^ 2) atTop (𝓝 0) := by
      have hup : Tendsto (fun n =>
          ((3 * (T 0 0) ^ 2 / σ ^ 2) *
            (∫ x : Space3, (coord3 a0 (spaceGrad (φ n) x) - coord3 a0 (S.du1 x)) ^ 2) +
           (3 * (T 0 1) ^ 2 / σ ^ 2) *
            (∫ x : Space3, (coord3 a1 (spaceGrad (φ n) x) - coord3 a1 (S.du1 x)) ^ 2)) +
           (3 * (T 0 2) ^ 2 / σ ^ 2) *
            (∫ x : Space3, (coord3 a2 (spaceGrad (φ n) x) - coord3 a2 (S.du1 x)) ^ 2))
          atTop (𝓝 0) := by
        simpa using (((hg_lim a0).const_mul (3 * (T 0 0) ^ 2 / σ ^ 2)).add
          ((hg_lim a1).const_mul (3 * (T 0 1) ^ 2 / σ ^ 2))).add
          ((hg_lim a2).const_mul (3 * (T 0 2) ^ 2 / σ ^ 2))
      refine squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) (fun n => ?_) hup
      have hint_c (a : Fin 3) :
          Integrable (fun x : Space3 =>
            (coord3 a (spaceGrad (φ n) x) - coord3 a (S.du1 x)) ^ 2) := by
        have hφa : Integrable (fun x : Space3 => (coord3 a (spaceGrad (φ n) x)) ^ 2) := by
          fin_cases a
          · exact (hφ n).integrable_fderiv_sq (1, 0, 0)
          · exact (hφ n).integrable_fderiv_sq (0, 1, 0)
          · exact (hφ n).integrable_fderiv_sq (0, 0, 1)
        refine ((integrable_add_pt3 hφa (S.memH1_u1.integrable_grad_sq a)).const_mul 2).mono'
          (((continuous_coord3_spaceGrad (hφ n).1 a).aestronglyMeasurable.sub
            (S.memH1_u1.aestronglyMeasurable_grad a)).pow 2)
          (ae_of_all _ (fun x => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            nlinarith [sq_nonneg (coord3 a (spaceGrad (φ n) x) + coord3 a (S.du1 x))]))
      have hint0 := hint_c a0
      have hint1 := hint_c a1
      have hint2 := hint_c a2
      have hpt_v : ∀ x : Space3, (v1_n n x - v1 x) ^ 2 ≤
          ((3 * (T 0 0) ^ 2 / σ ^ 2) * (coord3 a0 (spaceGrad (φ n) x) - coord3 a0 (S.du1 x)) ^ 2 +
           (3 * (T 0 1) ^ 2 / σ ^ 2) * (coord3 a1 (spaceGrad (φ n) x) - coord3 a1 (S.du1 x)) ^ 2) +
           (3 * (T 0 2) ^ 2 / σ ^ 2) * (coord3 a2 (spaceGrad (φ n) x) - coord3 a2 (S.du1 x)) ^ 2 := by
        intro x
        dsimp only [v1_n, v1, matAct3, a0, a1, a2]
        simp only [coord3_zero_idx, coord3_one_idx, coord3_two_idx]
        have hnum :
            ((T 0 0 * (spaceGrad (φ n) x).1 + T 0 1 * (spaceGrad (φ n) x).2.1 +
              T 0 2 * (spaceGrad (φ n) x).2.2) / σ -
             (T 0 0 * (S.du1 x).1 + T 0 1 * (S.du1 x).2.1 + T 0 2 * (S.du1 x).2.2) / σ) ^ 2 =
            (T 0 0 * ((spaceGrad (φ n) x).1 - (S.du1 x).1) +
             T 0 1 * ((spaceGrad (φ n) x).2.1 - (S.du1 x).2.1) +
             T 0 2 * ((spaceGrad (φ n) x).2.2 - (S.du1 x).2.2)) ^ 2 / σ ^ 2 := by
          field_simp [hσ_ne]; ring
        rw [hnum]
        have hle_num := sq_lin_comb3_le (T 0 0) (T 0 1) (T 0 2)
          ((spaceGrad (φ n) x).1 - (S.du1 x).1)
          ((spaceGrad (φ n) x).2.1 - (S.du1 x).2.1)
          ((spaceGrad (φ n) x).2.2 - (S.du1 x).2.2)
        have hdiv := div_le_div_of_nonneg_right hle_num (sq_nonneg σ)
        linarith [show (3 * (T 0 0) ^ 2 * ((spaceGrad (φ n) x).1 - (S.du1 x).1) ^ 2 +
          3 * (T 0 1) ^ 2 * ((spaceGrad (φ n) x).2.1 - (S.du1 x).2.1) ^ 2 +
          3 * (T 0 2) ^ 2 * ((spaceGrad (φ n) x).2.2 - (S.du1 x).2.2) ^ 2) / σ ^ 2 =
          ((3 * (T 0 0) ^ 2 / σ ^ 2) * ((spaceGrad (φ n) x).1 - (S.du1 x).1) ^ 2 +
           (3 * (T 0 1) ^ 2 / σ ^ 2) * ((spaceGrad (φ n) x).2.1 - (S.du1 x).2.1) ^ 2) +
           (3 * (T 0 2) ^ 2 / σ ^ 2) * ((spaceGrad (φ n) x).2.2 - (S.du1 x).2.2) ^ 2 by ring]
      have hsum_int := integrable_add_pt3
        (integrable_add_pt3 (hint0.const_mul (3 * (T 0 0) ^ 2 / σ ^ 2))
          (hint1.const_mul (3 * (T 0 1) ^ 2 / σ ^ 2)))
        (hint2.const_mul (3 * (T 0 2) ^ 2 / σ ^ 2))
      have hint_vdiff : Integrable (fun x : Space3 => (v1_n n x - v1 x) ^ 2) :=
        hsum_int.mono' (((hm_vn n).sub hm_v1).pow 2)
          (ae_of_all _ (fun x => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt_v x))
      have heq_int :
          ((3 * (T 0 0) ^ 2 / σ ^ 2) *
            (∫ x : Space3, (coord3 a0 (spaceGrad (φ n) x) - coord3 a0 (S.du1 x)) ^ 2) +
           (3 * (T 0 1) ^ 2 / σ ^ 2) *
            (∫ x : Space3, (coord3 a1 (spaceGrad (φ n) x) - coord3 a1 (S.du1 x)) ^ 2)) +
           (3 * (T 0 2) ^ 2 / σ ^ 2) *
            (∫ x : Space3, (coord3 a2 (spaceGrad (φ n) x) - coord3 a2 (S.du1 x)) ^ 2) =
          ∫ x : Space3,
            (((3 * (T 0 0) ^ 2 / σ ^ 2) * (coord3 a0 (spaceGrad (φ n) x) - coord3 a0 (S.du1 x)) ^ 2 +
              (3 * (T 0 1) ^ 2 / σ ^ 2) * (coord3 a1 (spaceGrad (φ n) x) - coord3 a1 (S.du1 x)) ^ 2) +
              (3 * (T 0 2) ^ 2 / σ ^ 2) * (coord3 a2 (spaceGrad (φ n) x) - coord3 a2 (S.du1 x)) ^ 2) := by
        rw [integral_add (integrable_add_pt3 (hint0.const_mul _) (hint1.const_mul _)) (hint2.const_mul _),
          integral_add (hint0.const_mul _) (hint1.const_mul _),
          integral_const_mul, integral_const_mul, integral_const_mul]
      rw [heq_int]
      exact integral_mono hint_vdiff hsum_int hpt_v
    apply tendsto_of_abs_sub_tendsto_zero3
    have hub : Tendsto (fun n =>
        BF * (Real.sqrt (∫ x : Space3, (φ n x - S.u1 x) ^ 2) *
                Real.sqrt ((2 * ∫ x : Space3, (v1_n n x - v1 x) ^ 2) +
                  (2 * ∫ x : Space3, (v1 x) ^ 2)) +
              Real.sqrt (∫ x : Space3, (S.u1 x) ^ 2) *
                Real.sqrt (∫ x : Space3, (v1_n n x - v1 x) ^ 2)))
        atTop (𝓝 0) := by
      have h0 : BF * (Real.sqrt 0 * Real.sqrt (2 * 0 + (2 * ∫ x : Space3, (v1 x) ^ 2)) +
          Real.sqrt (∫ x : Space3, (S.u1 x) ^ 2) * Real.sqrt 0) = 0 := by simp
      rw [← h0]
      exact (tendsto_const_nhds (x := BF)).mul
        (((ht_sqrt hu_lim).mul (ht_sqrt ((hv1_lim.const_mul 2).add
          (tendsto_const_nhds (x := 2 * ∫ x : Space3, (v1 x) ^ 2))))).add
          ((tendsto_const_nhds (x := Real.sqrt (∫ x : Space3, (S.u1 x) ^ 2))).mul
            (ht_sqrt hv1_lim)))
    refine squeeze_zero (fun _ => abs_nonneg _) (fun n => ?_) hub
    have hint_φ2 : Integrable (fun x : Space3 => (φ n x) ^ 2) := (hφ n).integrable_sq
    have hint_vn2 : Integrable (fun x : Space3 => (v1_n n x) ^ 2) := hint_vn2_all n
    have hint_φ_vn : Integrable (fun x : Space3 => F (yMap x) * φ n x * v1_n n x) := by
      have huv := integrable3_abs_mul_of_integrable_sq
        (hφ n).1.continuous.aestronglyMeasurable (hm_vn n) hint_φ2 hint_vn2
      refine (huv.const_mul BF).mono'
        (((hF_cont.comp hy_cont).aestronglyMeasurable.mul (hφ n).1.continuous.aestronglyMeasurable).mul
          (hm_vn n))
        (ae_of_all _ (fun x => by
          rw [Real.norm_eq_abs, mul_assoc, abs_mul]
          exact mul_le_mul_of_nonneg_right (hF_bdd (yMap x)) (abs_nonneg _)))
    rw [← integral_sub hint_φ_vn hint_RHS]
    have hint_sub_u2 : Integrable (fun x : Space3 => (φ n x - S.u1 x) ^ 2) :=
      ((integrable_add_pt3 hint_φ2 hint_u2).const_mul 2).mono'
        (((hφ n).1.continuous.aestronglyMeasurable.sub S.memH1_u1.aestronglyMeasurable_val).pow 2)
        (ae_of_all _ (fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          nlinarith [sq_nonneg (φ n x + S.u1 x)]))
    have hint_sub_v2 : Integrable (fun x : Space3 => (v1_n n x - v1 x) ^ 2) :=
      ((integrable_add_pt3 hint_vn2 hint_v1_sq).const_mul 2).mono' (((hm_vn n).sub hm_v1).pow 2)
        (ae_of_all _ (fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          nlinarith [sq_nonneg (v1_n n x + v1 x)]))
    have hp1 : Integrable (fun x : Space3 => |φ n x - S.u1 x| * |v1_n n x|) :=
      (integrable3_abs_mul_of_integrable_sq (f := fun x => φ n x - S.u1 x) (g := fun x => v1_n n x)
        ((hφ n).1.continuous.aestronglyMeasurable.sub S.memH1_u1.aestronglyMeasurable_val)
        (hm_vn n) hint_sub_u2 hint_vn2).congr (ae_of_all _ (fun _ => abs_mul _ _))
    have hp2 : Integrable (fun x : Space3 => |S.u1 x| * |v1_n n x - v1 x|) :=
      (integrable3_abs_mul_of_integrable_sq (f := S.u1) (g := fun x => v1_n n x - v1 x)
        S.memH1_u1.aestronglyMeasurable_val ((hm_vn n).sub hm_v1) hint_u2 hint_sub_v2).congr
        (ae_of_all _ (fun _ => abs_mul _ _))
    have h1 : |∫ x : Space3, (F (yMap x) * φ n x * v1_n n x - F (yMap x) * S.u1 x * v1 x)| ≤
        BF * ((∫ x : Space3, |φ n x - S.u1 x| * |v1_n n x|) +
              (∫ x : Space3, |S.u1 x| * |v1_n n x - v1 x|)) := by
      calc
        |∫ x : Space3, (F (yMap x) * φ n x * v1_n n x - F (yMap x) * S.u1 x * v1 x)|
            ≤ ∫ x : Space3, |F (yMap x) * φ n x * v1_n n x - F (yMap x) * S.u1 x * v1 x| :=
              abs_integral_le_integral_abs
        _ ≤ ∫ x : Space3, BF * (|φ n x - S.u1 x| * |v1_n n x| + |S.u1 x| * |v1_n n x - v1 x|) := by
              refine integral_mono (integrable_sub_pt3 hint_φ_vn hint_RHS).abs
                ((integrable_add_pt3 hp1 hp2).const_mul BF) (fun x => ?_)
              have hfac : F (yMap x) * φ n x * v1_n n x - F (yMap x) * S.u1 x * v1 x =
                  F (yMap x) * ((φ n x - S.u1 x) * v1_n n x + S.u1 x * (v1_n n x - v1 x)) := by ring
              rw [hfac, abs_mul]
              have htri := (abs_add_le ((φ n x - S.u1 x) * v1_n n x) (S.u1 x * (v1_n n x - v1 x))).trans
                (by rw [abs_mul, abs_mul])
              exact mul_le_mul (hF_bdd (yMap x)) htri (abs_nonneg _) hBF
        _ = BF * ((∫ x : Space3, |φ n x - S.u1 x| * |v1_n n x|) +
              (∫ x : Space3, |S.u1 x| * |v1_n n x - v1 x|)) := by
              rw [integral_const_mul, integral_add hp1 hp2]
    have hcs1 := sq_integral3_abs_mul_le (f := fun x => φ n x - S.u1 x) (g := fun x => v1_n n x)
      ((hφ n).1.continuous.aestronglyMeasurable.sub S.memH1_u1.aestronglyMeasurable_val)
      (hm_vn n) hint_sub_u2 hint_vn2
    have hcs1' : (∫ x : Space3, |φ n x - S.u1 x| * |v1_n n x|) ^ 2 ≤
        (∫ x : Space3, (φ n x - S.u1 x) ^ 2) * (∫ x : Space3, (v1_n n x) ^ 2) := by
      rwa [show (fun x : Space3 => |φ n x - S.u1 x| * |v1_n n x|) =
        fun x => |(φ n x - S.u1 x) * v1_n n x| by ext x; exact (abs_mul _ _).symm]
    have hcs2 := sq_integral3_abs_mul_le (f := S.u1) (g := fun x => v1_n n x - v1 x)
      S.memH1_u1.aestronglyMeasurable_val ((hm_vn n).sub hm_v1) hint_u2 hint_sub_v2
    have hcs2' : (∫ x : Space3, |S.u1 x| * |v1_n n x - v1 x|) ^ 2 ≤
        (∫ x : Space3, (S.u1 x) ^ 2) * (∫ x : Space3, (v1_n n x - v1 x) ^ 2) := by
      rwa [show (fun x : Space3 => |S.u1 x| * |v1_n n x - v1 x|) =
        fun x => |S.u1 x * (v1_n n x - v1 x)| by ext x; exact (abs_mul _ _).symm]
    have hvn_le : ∫ x : Space3, (v1_n n x) ^ 2 ≤
        (2 * ∫ x : Space3, (v1_n n x - v1 x) ^ 2) + (2 * ∫ x : Space3, (v1 x) ^ 2) := by
      have heq : (2 * ∫ x : Space3, (v1_n n x - v1 x) ^ 2) + (2 * ∫ x : Space3, (v1 x) ^ 2) =
          ∫ x : Space3, (2 * (v1_n n x - v1 x) ^ 2 + 2 * (v1 x) ^ 2) := by
        rw [integral_add (hint_sub_v2.const_mul 2) (hint_v1_sq.const_mul 2),
          integral_const_mul, integral_const_mul]
      rw [heq]
      exact integral_mono hint_vn2
        (integrable_add_pt3 (hint_sub_v2.const_mul 2) (hint_v1_sq.const_mul 2))
        (fun x => by nlinarith [sq_nonneg (v1_n n x - 2 * v1 x)])
    have hb1 : ∫ x : Space3, |φ n x - S.u1 x| * |v1_n n x| ≤
        Real.sqrt (∫ x : Space3, (φ n x - S.u1 x) ^ 2) *
          Real.sqrt ((2 * ∫ x : Space3, (v1_n n x - v1 x) ^ 2) +
            (2 * ∫ x : Space3, (v1 x) ^ 2)) := by
      rw [← Real.sqrt_sq (integral_nonneg (fun _ => by positivity)),
        ← Real.sqrt_mul (integral_nonneg (fun _ => sq_nonneg _))]
      exact Real.sqrt_le_sqrt (hcs1'.trans (mul_le_mul_of_nonneg_left hvn_le
        (integral_nonneg (fun _ => sq_nonneg _))))
    have hb2 : ∫ x : Space3, |S.u1 x| * |v1_n n x - v1 x| ≤
        Real.sqrt (∫ x : Space3, (S.u1 x) ^ 2) *
          Real.sqrt (∫ x : Space3, (v1_n n x - v1 x) ^ 2) := by
      rw [← Real.sqrt_sq (integral_nonneg (fun _ => by positivity)),
        ← Real.sqrt_mul (integral_nonneg (fun _ => sq_nonneg _))]
      exact Real.sqrt_le_sqrt hcs2'
    exact h1.trans (mul_le_mul_of_nonneg_left (add_le_add hb1 hb2) hBF)
  have hcomb_tend := (hLHS_tend.const_mul a₁).add (hRHS_tend.const_mul 2)
  have hzero_seq : ∀ n : ℕ,
      a₁ * (∫ x : Space3, dF (yMap x) * (φ n x) ^ 2) +
        2 * (∫ x : Space3, F (yMap x) * φ n x * ((matAct3 T (spaceGrad (φ n) x)).1 / σ)) = 0 := by
    intro n
    have hint_φ2 : Integrable (fun x : Space3 => (φ n x) ^ 2) := (hφ n).integrable_sq
    have hint_a0 : Integrable (fun x : Space3 => dF (yMap x) * (φ n x) ^ 2) := by
      refine (hint_φ2.const_mul BdF).mono'
        ((hdF_meas.comp_quasiMeasurePreserving hy_qmp).mul
          ((hφ n).1.continuous.aestronglyMeasurable.pow 2))
        (ae_of_all _ (fun x => ?_))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (φ n x))]
      exact mul_le_mul_of_nonneg_right (hdF_bdd (yMap x)) (sq_nonneg _)
    have hint_a : Integrable (fun x : Space3 => a₁ * (dF (yMap x) * (φ n x) ^ 2)) :=
      hint_a0.const_mul a₁
    have hint_vn2 : Integrable (fun x : Space3 => ((matAct3 T (spaceGrad (φ n) x)).1 / σ) ^ 2) :=
      hint_vn2_all n
    have hint_b0 : Integrable (fun x : Space3 =>
        F (yMap x) * φ n x * ((matAct3 T (spaceGrad (φ n) x)).1 / σ)) := by
      have huv := integrable3_abs_mul_of_integrable_sq
        (hφ n).1.continuous.aestronglyMeasurable (hm_vn n) hint_φ2 hint_vn2
      refine (huv.const_mul BF).mono'
        (((hF_cont.comp hy_cont).aestronglyMeasurable.mul (hφ n).1.continuous.aestronglyMeasurable).mul
          (hm_vn n))
        (ae_of_all _ (fun x => ?_))
      rw [Real.norm_eq_abs, mul_assoc, abs_mul]
      exact mul_le_mul_of_nonneg_right (hF_bdd (yMap x)) (abs_nonneg _)
    have hint_b : Integrable (fun x : Space3 =>
        2 * (F (yMap x) * φ n x * ((matAct3 T (spaceGrad (φ n) x)).1 / σ))) :=
      hint_b0.const_mul 2
    have heq_ab :
        a₁ * (∫ x : Space3, dF (yMap x) * (φ n x) ^ 2) +
          2 * (∫ x : Space3, F (yMap x) * φ n x * ((matAct3 T (spaceGrad (φ n) x)).1 / σ)) =
        ∫ x : Space3, (a₁ * (dF (yMap x) * (φ n x) ^ 2) +
          2 * (F (yMap x) * φ n x * ((matAct3 T (spaceGrad (φ n) x)).1 / σ))) := by
      rw [integral_add hint_a hint_b, integral_const_mul, integral_const_mul]
    rw [heq_ab]
    exact integral_d1_testFunction3_eq_zero hσ ha₁ ha₂ ha₃ hR₁ hTT b hF_cont hdF_meas hdF_bdd hderiv (φ n) (hφ n)
  have hconst : a₁ * (∫ x : Space3, dF (yMap x) * (S.u1 x) ^ 2) +
      2 * (∫ x : Space3, F (yMap x) * S.u1 x * ((matAct3 T (S.du1 x)).1 / σ)) = 0 := by
    have ht0 : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop
        (𝓝 (a₁ * (∫ x : Space3, dF (yMap x) * (S.u1 x) ^ 2) +
          2 * (∫ x : Space3, F (yMap x) * S.u1 x * ((matAct3 T (S.du1 x)).1 / σ)))) :=
      hcomb_tend.congr hzero_seq
    exact tendsto_nhds_unique ht0 tendsto_const_nhds
  linarith

/-- Directional integration by parts in `y₂` against `(S.u1 x)²` across `bartaSurfaceSet3 R₁ R₂ R₃`. -/
theorem integral_d2_mul_u1Sq3_eq {Ω : Set Space3} (S : DirichletFirst4Spectrum3D Ω)
    {a₁ a₂ a₃ R₁ R₂ R₃ : ℝ} {T : Matrix (Fin 3) (Fin 3) ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hR₂ : 0 < R₂)
    (hTT : T * Tᵀ = Matrix.diagonal ![a₁, a₂, a₃]) (b : Space3)
    {F dF : Space3 → ℝ} (hF_cont : Continuous F)
    {BF : ℝ} (hBF : 0 ≤ BF) (hF_bdd : ∀ y, |F y| ≤ BF)
    (hdF_meas : AEStronglyMeasurable dF volume)
    {BdF : ℝ} (hBdF : 0 ≤ BdF) (hdF_bdd : ∀ y, |dF y| ≤ BdF)
    (hderiv : ∀ y, y ∉ bartaSurfaceSet3 R₁ R₂ R₃ →
      HasDerivAt (fun s => F (y.1, s, y.2.2)) (dF y) y.2.1) :
    a₂ * (∫ x : Space3, dF (diagCoord3 (ppwScale3 S) T b x) * (S.u1 x) ^ 2) =
      -2 * (∫ x : Space3, F (diagCoord3 (ppwScale3 S) T b x) * S.u1 x *
        ((matAct3 T (S.du1 x)).2.1 / ppwScale3 S)) := by
  have : (volume : Measure Space3).IsAddHaarMeasure := isAddHaarMeasure_volume_space3
  let sw : Space3 → Space3 := fun z => (z.2.1, z.1, z.2.2)
  have hsw_cont : Continuous sw :=
    (continuous_fst.comp continuous_snd).prodMk
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  have hsw_qmp : QuasiMeasurePreserving sw volume volume := by
    let swL : Space3 →ₗ[ℝ] Space3 :=
      { toFun := sw
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hdet_sw : LinearMap.det swL ≠ 0 := by
      have hcomp : swL.comp swL = LinearMap.id := LinearMap.ext (fun _ => rfl)
      have hd : LinearMap.det (swL.comp swL) = 1 := by rw [hcomp, LinearMap.det_id]
      rw [LinearMap.det_comp] at hd
      exact left_ne_zero_of_mul_eq_one hd
    refine ⟨hsw_cont.measurable, ?_⟩
    change Measure.map (⇑swL) volume ≪ volume
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet_sw]
    exact Measure.smul_absolutelyContinuous
  let perm : Fin 3 → Fin 3 := Equiv.swap 0 1
  let T' : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (fun i j => T (perm i) j)
  let b' : Space3 := sw b
  have hTT' : T' * T'ᵀ = Matrix.diagonal ![a₂, a₁, a₃] := by
    ext i j
    have h := congrFun (congrFun hTT (perm i)) (perm j)
    simp only [T', Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.transpose_apply, Matrix.diagonal_apply] at h ⊢
    fin_cases i <;> fin_cases j <;>
      simpa [perm, Equiv.swap_apply_def] using h
  have hstep := integral_d1_mul_u1Sq3_eq (R₁ := R₂) (R₂ := R₁) (R₃ := R₃) S ha₂ ha₁ ha₃ hR₂ hTT' b'
    (F := fun z => F (sw z)) (dF := fun z => dF (sw z))
    (hF_cont.comp hsw_cont) hBF (fun z => hF_bdd (sw z))
    (hdF_meas.comp_quasiMeasurePreserving hsw_qmp) hBdF (fun z => hdF_bdd (sw z))
    (fun z hz => by
      have hnot : sw z ∉ bartaSurfaceSet3 R₁ R₂ R₃ := by
        intro hc; apply hz
        unfold bartaSurfaceSet3 normSq3 at hc ⊢
        dsimp [sw] at hc
        rcases hc with h1 | h2
        · left; linear_combination h1
        · right; linear_combination h2
      exact hderiv (sw z) hnot)
  have hsw_diag : ∀ x : Space3,
      sw (diagCoord3 (ppwScale3 S) T' b' x) = diagCoord3 (ppwScale3 S) T b x := fun _ => rfl
  have hact_eq : ∀ x : Space3, (matAct3 T' (S.du1 x)).1 = (matAct3 T (S.du1 x)).2.1 := fun _ => rfl
  simpa only [hsw_diag, hact_eq] using hstep

/-- Directional integration by parts in `y₃` against `(S.u1 x)²` across `bartaSurfaceSet3 R₁ R₂ R₃`. -/
theorem integral_d3_mul_u1Sq3_eq {Ω : Set Space3} (S : DirichletFirst4Spectrum3D Ω)
    {a₁ a₂ a₃ R₁ R₂ R₃ : ℝ} {T : Matrix (Fin 3) (Fin 3) ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (hR₃ : 0 < R₃)
    (hTT : T * Tᵀ = Matrix.diagonal ![a₁, a₂, a₃]) (b : Space3)
    {F dF : Space3 → ℝ} (hF_cont : Continuous F)
    {BF : ℝ} (hBF : 0 ≤ BF) (hF_bdd : ∀ y, |F y| ≤ BF)
    (hdF_meas : AEStronglyMeasurable dF volume)
    {BdF : ℝ} (hBdF : 0 ≤ BdF) (hdF_bdd : ∀ y, |dF y| ≤ BdF)
    (hderiv : ∀ y, y ∉ bartaSurfaceSet3 R₁ R₂ R₃ →
      HasDerivAt (fun s => F (y.1, y.2.1, s)) (dF y) y.2.2) :
    a₃ * (∫ x : Space3, dF (diagCoord3 (ppwScale3 S) T b x) * (S.u1 x) ^ 2) =
      -2 * (∫ x : Space3, F (diagCoord3 (ppwScale3 S) T b x) * S.u1 x *
        ((matAct3 T (S.du1 x)).2.2 / ppwScale3 S)) := by
  have : (volume : Measure Space3).IsAddHaarMeasure := isAddHaarMeasure_volume_space3
  let sw : Space3 → Space3 := fun z => (z.2.2, z.2.1, z.1)
  have hsw_cont : Continuous sw :=
    (continuous_snd.comp continuous_snd).prodMk
      ((continuous_fst.comp continuous_snd).prodMk continuous_fst)
  have hsw_qmp : QuasiMeasurePreserving sw volume volume := by
    let swL : Space3 →ₗ[ℝ] Space3 :=
      { toFun := sw
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hdet_sw : LinearMap.det swL ≠ 0 := by
      have hcomp : swL.comp swL = LinearMap.id := LinearMap.ext (fun _ => rfl)
      have hd : LinearMap.det (swL.comp swL) = 1 := by rw [hcomp, LinearMap.det_id]
      rw [LinearMap.det_comp] at hd
      exact left_ne_zero_of_mul_eq_one hd
    refine ⟨hsw_cont.measurable, ?_⟩
    change Measure.map (⇑swL) volume ≪ volume
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet_sw]
    exact Measure.smul_absolutelyContinuous
  let perm : Fin 3 → Fin 3 := Equiv.swap 0 2
  let T' : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (fun i j => T (perm i) j)
  let b' : Space3 := sw b
  have hTT' : T' * T'ᵀ = Matrix.diagonal ![a₃, a₂, a₁] := by
    ext i j
    have h := congrFun (congrFun hTT (perm i)) (perm j)
    simp only [T', Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.transpose_apply, Matrix.diagonal_apply] at h ⊢
    fin_cases i <;> fin_cases j <;>
      simpa [perm, Equiv.swap_apply_def, Function.comp_apply, Fin.succ_zero_eq_one] using h
  have hstep := integral_d1_mul_u1Sq3_eq (R₁ := R₃) (R₂ := R₂) (R₃ := R₁) S ha₃ ha₂ ha₁ hR₃ hTT' b'
    (F := fun z => F (sw z)) (dF := fun z => dF (sw z))
    (hF_cont.comp hsw_cont) hBF (fun z => hF_bdd (sw z))
    (hdF_meas.comp_quasiMeasurePreserving hsw_qmp) hBdF (fun z => hdF_bdd (sw z))
    (fun z hz => by
      have hnot : sw z ∉ bartaSurfaceSet3 R₁ R₂ R₃ := by
        intro hc; apply hz
        unfold bartaSurfaceSet3 normSq3 at hc ⊢
        dsimp [sw] at hc
        rcases hc with h1 | h2
        · left; linear_combination h1
        · right; linear_combination h2
      exact hderiv (sw z) hnot)
  have hsw_diag : ∀ x : Space3,
      sw (diagCoord3 (ppwScale3 S) T' b' x) = diagCoord3 (ppwScale3 S) T b x := fun _ => rfl
  have hact_eq : ∀ x : Space3, (matAct3 T' (S.du1 x)).1 = (matAct3 T (S.du1 x)).2.2 := fun _ => rfl
  simpa only [hsw_diag, hact_eq] using hstep

/-! ### 4. 3D Anisotropic Piecewise-`C¹` Weak Barta Theorem and Trial Energy Bound -/

/-- Structure packaging a globally `C¹` non-negative weight `w` and continuous piecewise-`C¹`
vector field `(U₁, U₂, U₃)` across `bartaSurfaceSet3 R₁ R₂ R₃`. -/
structure AnisotropicBartaWitness3 (R₁ R₂ R₃ : ℝ) where
  w : Space3 → ℝ
  w11 : Space3 → ℝ
  w22 : Space3 → ℝ
  w33 : Space3 → ℝ
  U1 : Space3 → ℝ
  U2 : Space3 → ℝ
  U3 : Space3 → ℝ
  dU1 : Space3 → ℝ
  dU2 : Space3 → ℝ
  dU3 : Space3 → ℝ
  hR₁ : 0 < R₁
  hR₂ : 0 < R₂
  hR₃ : 0 < R₃
  contDiff_w : ContDiff ℝ 1 w
  w_nonneg : ∀ y, 0 ≤ w y
  w_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ y,
    |w y| ≤ B ∧ |(spaceGrad w y).1| ≤ B ∧ |(spaceGrad w y).2.1| ≤ B ∧ |(spaceGrad w y).2.2| ≤ B
  meas_w11 : AEStronglyMeasurable w11 volume
  meas_w22 : AEStronglyMeasurable w22 volume
  meas_w33 : AEStronglyMeasurable w33 volume
  w2_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ y, |w11 y| ≤ B ∧ |w22 y| ≤ B ∧ |w33 y| ≤ B
  deriv_w11 : ∀ y, y ∉ bartaSurfaceSet3 R₁ R₂ R₃ →
    HasDerivAt (fun s => (spaceGrad w (s, y.2.1, y.2.2)).1) (w11 y) y.1
  deriv_w22 : ∀ y, y ∉ bartaSurfaceSet3 R₁ R₂ R₃ →
    HasDerivAt (fun s => (spaceGrad w (y.1, s, y.2.2)).2.1) (w22 y) y.2.1
  deriv_w33 : ∀ y, y ∉ bartaSurfaceSet3 R₁ R₂ R₃ →
    HasDerivAt (fun s => (spaceGrad w (y.1, y.2.1, s)).2.2) (w33 y) y.2.2
  cont_U1 : Continuous U1
  cont_U2 : Continuous U2
  cont_U3 : Continuous U3
  U_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ y, |U1 y| ≤ B ∧ |U2 y| ≤ B ∧ |U3 y| ≤ B
  meas_dU1 : AEStronglyMeasurable dU1 volume
  meas_dU2 : AEStronglyMeasurable dU2 volume
  meas_dU3 : AEStronglyMeasurable dU3 volume
  dU_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ y, |dU1 y| ≤ B ∧ |dU2 y| ≤ B ∧ |dU3 y| ≤ B
  deriv_U1 : ∀ y, y ∉ bartaSurfaceSet3 R₁ R₂ R₃ →
    HasDerivAt (fun s => U1 (s, y.2.1, y.2.2)) (dU1 y) y.1
  deriv_U2 : ∀ y, y ∉ bartaSurfaceSet3 R₁ R₂ R₃ →
    HasDerivAt (fun s => U2 (y.1, s, y.2.2)) (dU2 y) y.2.1
  deriv_U3 : ∀ y, y ∉ bartaSurfaceSet3 R₁ R₂ R₃ →
    HasDerivAt (fun s => U3 (y.1, y.2.1, s)) (dU3 y) y.2.2
  U_zero_of_w_zero : ∀ y, w y = 0 → U1 y = 0 ∧ U2 y = 0 ∧ U3 y = 0
  quot_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ y,
    (U1 y) ^ 2 / w y ≤ B ∧ (U2 y) ^ 2 / w y ≤ B ∧ (U3 y) ^ 2 / w y ≤ B

/-- Pointwise 3D weak Barta density `P_A[w, U](y)`. -/
def ppw3dBartaOp (a₁ a₂ a₃ : ℝ) {R₁ R₂ R₃ : ℝ}
    (W : AnisotropicBartaWitness3 R₁ R₂ R₃) (y : Space3) : ℝ :=
  Real.pi ^ 2 * W.w y +
    (1 / 2 : ℝ) * (a₁ * W.w11 y + a₂ * W.w22 y + a₃ * W.w33 y) +
    a₁ * (W.dU1 y + (W.U1 y) ^ 2 / W.w y) +
    a₂ * (W.dU2 y + (W.U2 y) ^ 2 / W.w y) +
    a₃ * (W.dU3 y + (W.U3 y) ^ 2 / W.w y)

private lemma integrable_bartaOp3 {Ω : Set Space3} (S : DirichletFirst4Spectrum3D Ω)
    {a₁ a₂ a₃ R₁ R₂ R₃ : ℝ} {T : Matrix (Fin 3) (Fin 3) ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (hTT : T * Tᵀ = Matrix.diagonal ![a₁, a₂, a₃]) (b : Space3)
    (W : AnisotropicBartaWitness3 R₁ R₂ R₃) :
    Integrable (fun x : Space3 =>
      ppw3dBartaOp a₁ a₂ a₃ W (diagCoord3 (ppwScale3 S) T b x) * (S.u1 x) ^ 2) := by
  set yMap : Space3 → Space3 := diagCoord3 (ppwScale3 S) T b
  have hy_cd : ContDiff ℝ 1 yMap := contDiff_diagCoord3 (ppwScale3 S) T b
  have hy_cont : Continuous yMap := hy_cd.continuous
  have hy_qmp : QuasiMeasurePreserving yMap volume volume :=
    quasiMeasurePreserving_diagCoord3 (ppwScale3_pos S) ha₁ ha₂ ha₃ hTT b
  rcases W.w2_bdd with ⟨Bw2, _, hw2_bdd⟩
  rcases W.dU_bdd with ⟨BdU, _, hdU_bdd⟩
  rcases W.quot_bdd with ⟨Bq, _, hquot_bdd⟩
  have hint_u2 := S.memH1_u1.integrable_sq
  have hm_u2 := S.memH1_u1.aestronglyMeasurable_val.pow 2
  have i0 := (integrable_cont_mul_u1Sq3_barta S (W.contDiff_w.comp hy_cd).continuous).const_mul
    (Real.pi ^ 2)
  have mk_int {g : Space3 → ℝ} {Bg : ℝ} (hgm : AEStronglyMeasurable g volume)
      (hgb : ∀ y, |g y| ≤ Bg) :
      Integrable (fun x : Space3 => g (yMap x) * (S.u1 x) ^ 2) :=
    (hint_u2.const_mul Bg).mono' ((hgm.comp_quasiMeasurePreserving hy_qmp).mul hm_u2)
      (ae_of_all _ (fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (S.u1 x))]
        exact mul_le_mul_of_nonneg_right (hgb (yMap x)) (sq_nonneg _)))
  have mk_qint {U : Space3 → ℝ} (hUc : Continuous U) (hqb : ∀ y, (U y) ^ 2 / W.w y ≤ Bq) :
      Integrable (fun x : Space3 => ((U (yMap x)) ^ 2 / W.w (yMap x)) * (S.u1 x) ^ 2) := by
    have hmq : AEStronglyMeasurable (fun x : Space3 => (U (yMap x)) ^ 2 / W.w (yMap x)) volume :=
      ((((hUc.comp hy_cont).pow 2).measurable.div
        (W.contDiff_w.comp hy_cd).continuous.measurable)).aestronglyMeasurable
    refine (hint_u2.const_mul Bq).mono' (hmq.mul hm_u2) (ae_of_all _ (fun x => ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg _) (W.w_nonneg _)),
      abs_of_nonneg (sq_nonneg (S.u1 x))]
    exact mul_le_mul_of_nonneg_right (hqb (yMap x)) (sq_nonneg _)
  have iw1 := (mk_int W.meas_w11 (fun y => (hw2_bdd y).1)).const_mul ((1 / 2 : ℝ) * a₁)
  have iw2 := (mk_int W.meas_w22 (fun y => (hw2_bdd y).2.1)).const_mul ((1 / 2 : ℝ) * a₂)
  have iw3 := (mk_int W.meas_w33 (fun y => (hw2_bdd y).2.2)).const_mul ((1 / 2 : ℝ) * a₃)
  have id1 := (mk_int W.meas_dU1 (fun y => (hdU_bdd y).1)).const_mul a₁
  have id2 := (mk_int W.meas_dU2 (fun y => (hdU_bdd y).2.1)).const_mul a₂
  have id3 := (mk_int W.meas_dU3 (fun y => (hdU_bdd y).2.2)).const_mul a₃
  have iq1 := (mk_qint W.cont_U1 (fun y => (hquot_bdd y).1)).const_mul a₁
  have iq2 := (mk_qint W.cont_U2 (fun y => (hquot_bdd y).2.1)).const_mul a₂
  have iq3 := (mk_qint W.cont_U3 (fun y => (hquot_bdd y).2.2)).const_mul a₃
  exact (((((((((i0.add iw1).add iw2).add iw3).add id1).add iq1).add id2).add iq2).add id3).add
    iq3).congr (ae_of_all _ (fun x => by dsimp [ppw3dBartaOp, Pi.add_apply]; ring))

/-- **3D Anisotropic Piecewise-`C¹` Weak Barta Inequality**. -/
theorem anisotropic_weak_barta3_nonneg {Ω : Set Space3} (S : DirichletFirst4Spectrum3D Ω)
    {a₁ a₂ a₃ R₁ R₂ R₃ : ℝ} {T : Matrix (Fin 3) (Fin 3) ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (hTT : T * Tᵀ = Matrix.diagonal ![a₁, a₂, a₃])
    (b : Space3) (W : AnisotropicBartaWitness3 R₁ R₂ R₃) :
    0 ≤ ∫ x : Space3, ppw3dBartaOp a₁ a₂ a₃ W (diagCoord3 (ppwScale3 S) T b x) * (S.u1 x) ^ 2 := by
  set σ := ppwScale3 S
  have hσ : 0 < σ := ppwScale3_pos S
  have hσ_ne : σ ≠ 0 := ne_of_gt hσ
  have ha₁_ne : a₁ ≠ 0 := ne_of_gt ha₁
  have ha₂_ne : a₂ ≠ 0 := ne_of_gt ha₂
  have ha₃_ne : a₃ ≠ 0 := ne_of_gt ha₃
  set yMap : Space3 → Space3 := diagCoord3 σ T b
  have hy_cd : ContDiff ℝ 1 yMap := contDiff_diagCoord3 σ T b
  have hy_cont : Continuous yMap := hy_cd.continuous
  have hy_qmp : QuasiMeasurePreserving yMap volume volume :=
    quasiMeasurePreserving_diagCoord3 hσ ha₁ ha₂ ha₃ hTT b
  let wX : Space3 → ℝ := fun x => W.w (yMap x)
  have hwX_cd : ContDiff ℝ 1 wX := W.contDiff_w.comp hy_cd
  have hmem_wu := memH1Zero3_mul_contDiff S.isBounded_domain S.memH1_u1 hwX_cd
  have heigen := S.weak_eigen_u1 _ _ hmem_wu
  have hσ2 : σ ^ 2 * Real.pi ^ 2 = S.lam1 := by
    dsimp [σ]
    rw [ppwScale3_sq S]
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    field_simp [hpi_ne]
  let a0 : Fin 3 := ⟨0, by decide⟩
  let a1 : Fin 3 := ⟨1, by decide⟩
  let a2 : Fin 3 := ⟨2, by decide⟩
  let v1 : Space3 → ℝ := fun x => (matAct3 T (S.du1 x)).1 / σ
  let v2 : Space3 → ℝ := fun x => (matAct3 T (S.du1 x)).2.1 / σ
  let v3 : Space3 → ℝ := fun x => (matAct3 T (S.du1 x)).2.2 / σ
  have hm_v1 : AEStronglyMeasurable v1 volume := by
    have h := ((((S.memH1_u1.aestronglyMeasurable_grad a0).const_mul (T 0 0)).add
      ((S.memH1_u1.aestronglyMeasurable_grad a1).const_mul (T 0 1))).add
      ((S.memH1_u1.aestronglyMeasurable_grad a2).const_mul (T 0 2))).const_mul (1 / σ)
    exact h.congr (ae_of_all _ (fun x => by
      simp only [v1, Pi.add_apply, matAct3, a0, a1, a2, coord3_zero_idx, coord3_one_idx, coord3_two_idx]; ring))
  have hm_v2 : AEStronglyMeasurable v2 volume := by
    have h := ((((S.memH1_u1.aestronglyMeasurable_grad a0).const_mul (T 1 0)).add
      ((S.memH1_u1.aestronglyMeasurable_grad a1).const_mul (T 1 1))).add
      ((S.memH1_u1.aestronglyMeasurable_grad a2).const_mul (T 1 2))).const_mul (1 / σ)
    exact h.congr (ae_of_all _ (fun x => by
      simp only [v2, Pi.add_apply, matAct3, a0, a1, a2, coord3_zero_idx, coord3_one_idx, coord3_two_idx]; ring))
  have hm_v3 : AEStronglyMeasurable v3 volume := by
    have h := ((((S.memH1_u1.aestronglyMeasurable_grad a0).const_mul (T 2 0)).add
      ((S.memH1_u1.aestronglyMeasurable_grad a1).const_mul (T 2 1))).add
      ((S.memH1_u1.aestronglyMeasurable_grad a2).const_mul (T 2 2))).const_mul (1 / σ)
    exact h.congr (ae_of_all _ (fun x => by
      simp only [v3, Pi.add_apply, matAct3, a0, a1, a2, coord3_zero_idx, coord3_one_idx, coord3_two_idx]; ring))
  have hm_row (i : Fin 3) :
      AEStronglyMeasurable (fun x : Space3 => coord3 i (matAct3 T (S.du1 x)) / σ) volume := by
    fin_cases i
    · exact hm_v1
    · exact hm_v2
    · exact hm_v3
  rcases W.w_bdd with ⟨Bw, hBw, hw_bdd⟩
  rcases W.w2_bdd with ⟨Bw2, hBw2, hw2_bdd⟩
  rcases W.U_bdd with ⟨BU, hBU, hU_bdd⟩
  rcases W.dU_bdd with ⟨BdU, hBdU, hdU_bdd⟩
  rcases W.quot_bdd with ⟨Bq, hBq, hquot_bdd⟩
  have hint_u2 := S.memH1_u1.integrable_sq
  have hm_u2 := S.memH1_u1.aestronglyMeasurable_val.pow 2
  have hint_du2 : Integrable (fun x : Space3 => normSq3 (S.du1 x)) :=
    ((S.memH1_u1.integrable_grad_sq a0).add (S.memH1_u1.integrable_grad_sq a1)).add
      (S.memH1_u1.integrable_grad_sq a2)
  have hint_w_v : Integrable (fun x : Space3 =>
      W.w (yMap x) * ((v1 x) ^ 2 / a₁ + (v2 x) ^ 2 / a₂ + (v3 x) ^ 2 / a₃)) := by
    have heq_fn :
        (fun x : Space3 =>
          W.w (yMap x) * ((v1 x) ^ 2 / a₁ + (v2 x) ^ 2 / a₂ + (v3 x) ^ 2 / a₃)) =
        fun x => (1 / σ ^ 2) * (W.w (yMap x) * normSq3 (S.du1 x)) := by
      ext x
      have hnorm := anisotropic_normSq3_eq ha₁ ha₂ ha₃ hTT (S.du1 x)
      dsimp [v1, v2, v3]
      have hdiv :
          ((matAct3 T (S.du1 x)).1 / σ) ^ 2 / a₁ +
            ((matAct3 T (S.du1 x)).2.1 / σ) ^ 2 / a₂ +
            ((matAct3 T (S.du1 x)).2.2 / σ) ^ 2 / a₃ =
          (1 / σ ^ 2) *
            ((matAct3 T (S.du1 x)).1 ^ 2 / a₁ +
              (matAct3 T (S.du1 x)).2.1 ^ 2 / a₂ +
              (matAct3 T (S.du1 x)).2.2 ^ 2 / a₃) := by
        field_simp [hσ_ne, ha₁_ne, ha₂_ne, ha₃_ne]
      rw [hdiv, hnorm]; ring
    rw [heq_fn]
    refine ((hint_du2.const_mul Bw).mono'
      (hwX_cd.continuous.aestronglyMeasurable.mul
        ((((S.memH1_u1.aestronglyMeasurable_grad a0).pow 2).add
          ((S.memH1_u1.aestronglyMeasurable_grad a1).pow 2)).add
          ((S.memH1_u1.aestronglyMeasurable_grad a2).pow 2)))
      (ae_of_all _ (fun x => by
        change |W.w (yMap x) * normSq3 (S.du1 x)| ≤ Bw * normSq3 (S.du1 x)
        rw [abs_mul, abs_of_nonneg (normSq3_nonneg (S.du1 x))]
        exact mul_le_mul_of_nonneg_right (hw_bdd (yMap x)).1 (normSq3_nonneg _)))).const_mul _
  have hint_vi_sq (i : Fin 3) :
      Integrable (fun x : Space3 => (coord3 i (matAct3 T (S.du1 x)) / σ) ^ 2) := by
    have h0 := S.memH1_u1.integrable_grad_sq a0
    have h1 := S.memH1_u1.integrable_grad_sq a1
    have h2 := S.memH1_u1.integrable_grad_sq a2
    refine ((integrable_add_pt3
      (integrable_add_pt3 (h0.const_mul (3 * (T i 0) ^ 2)) (h1.const_mul (3 * (T i 1) ^ 2)))
      (h2.const_mul (3 * (T i 2) ^ 2))).div_const (σ ^ 2)).mono' ((hm_row i).pow 2)
      (ae_of_all _ (fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), div_pow]
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg σ)
        fin_cases i <;>
          exact sq_lin_comb3_le _ _ _ (S.du1 x).1 (S.du1 x).2.1 (S.du1 x).2.2))
  have hint_uv1 := integrable3_abs_mul_of_integrable_sq S.memH1_u1.aestronglyMeasurable_val
    hm_v1 hint_u2 (hint_vi_sq a0)
  have hint_uv2 := integrable3_abs_mul_of_integrable_sq S.memH1_u1.aestronglyMeasurable_val
    hm_v2 hint_u2 (hint_vi_sq a1)
  have hint_uv3 := integrable3_abs_mul_of_integrable_sq S.memH1_u1.aestronglyMeasurable_val
    hm_v3 hint_u2 (hint_vi_sq a2)
  have hint_dw1_uv1 : Integrable (fun x : Space3 => (spaceGrad W.w (yMap x)).1 * S.u1 x * v1 x) :=
    (hint_uv1.const_mul Bw).mono'
      ((((continuous_coord3_spaceGrad W.contDiff_w a0).comp hy_cont).aestronglyMeasurable.mul
        S.memH1_u1.aestronglyMeasurable_val).mul hm_v1)
      (ae_of_all _ (fun x => by
        rw [Real.norm_eq_abs, mul_assoc, abs_mul]
        exact mul_le_mul_of_nonneg_right (hw_bdd (yMap x)).2.1 (abs_nonneg _)))
  have hint_dw2_uv2 : Integrable (fun x : Space3 => (spaceGrad W.w (yMap x)).2.1 * S.u1 x * v2 x) :=
    (hint_uv2.const_mul Bw).mono'
      ((((continuous_coord3_spaceGrad W.contDiff_w a1).comp hy_cont).aestronglyMeasurable.mul
        S.memH1_u1.aestronglyMeasurable_val).mul hm_v2)
      (ae_of_all _ (fun x => by
        rw [Real.norm_eq_abs, mul_assoc, abs_mul]
        exact mul_le_mul_of_nonneg_right (hw_bdd (yMap x)).2.2.1 (abs_nonneg _)))
  have hint_dw3_uv3 : Integrable (fun x : Space3 => (spaceGrad W.w (yMap x)).2.2 * S.u1 x * v3 x) :=
    (hint_uv3.const_mul Bw).mono'
      ((((continuous_coord3_spaceGrad W.contDiff_w a2).comp hy_cont).aestronglyMeasurable.mul
        S.memH1_u1.aestronglyMeasurable_val).mul hm_v3)
      (ae_of_all _ (fun x => by
        rw [Real.norm_eq_abs, mul_assoc, abs_mul]
        exact mul_le_mul_of_nonneg_right (hw_bdd (yMap x)).2.2.2 (abs_nonneg _)))
  have hint_w_u2 : Integrable (fun x : Space3 => W.w (yMap x) * (S.u1 x) ^ 2) :=
    integrable_cont_mul_u1Sq3_barta S hwX_cd.continuous
  have hgs_scaled :
      (∫ x : Space3, W.w (yMap x) * ((v1 x) ^ 2 / a₁ + (v2 x) ^ 2 / a₂ + (v3 x) ^ 2 / a₃)) +
      (∫ x : Space3, (spaceGrad W.w (yMap x)).1 * S.u1 x * v1 x) +
      (∫ x : Space3, (spaceGrad W.w (yMap x)).2.1 * S.u1 x * v2 x) +
      (∫ x : Space3, (spaceGrad W.w (yMap x)).2.2 * S.u1 x * v3 x) =
      Real.pi ^ 2 * (∫ x : Space3, W.w (yMap x) * (S.u1 x) ^ 2) := by
    rw [← integral_add hint_w_v hint_dw1_uv1,
      ← integral_add (integrable_add_pt3 hint_w_v hint_dw1_uv1) hint_dw2_uv2,
      ← integral_add (integrable_add_pt3 (integrable_add_pt3 hint_w_v hint_dw1_uv1) hint_dw2_uv2)
          hint_dw3_uv3]
    have hpt : (fun x : Space3 =>
        W.w (yMap x) * ((v1 x) ^ 2 / a₁ + (v2 x) ^ 2 / a₂ + (v3 x) ^ 2 / a₃) +
          (spaceGrad W.w (yMap x)).1 * S.u1 x * v1 x +
          (spaceGrad W.w (yMap x)).2.1 * S.u1 x * v2 x +
          (spaceGrad W.w (yMap x)).2.2 * S.u1 x * v3 x) =
        fun x => (1 / σ ^ 2) * euclidDot3 (S.du1 x) (mulWeakGrad3 wX S.u1 S.du1 x) := by
      ext x
      have hnorm := anisotropic_normSq3_eq ha₁ ha₂ ha₃ hTT (S.du1 x)
      have hsg := spaceGrad_comp_diagCoord3 W.contDiff_w σ T b x
      unfold mulWeakGrad3 wX euclidDot3
      rw [hsg]
      dsimp only [v1, v2, v3, yMap, matAct3, smul3, normSq3, Matrix.transpose_apply] at hnorm ⊢
      have hdiv :
          ((T 0 0 * (S.du1 x).1 + T 0 1 * (S.du1 x).2.1 + T 0 2 * (S.du1 x).2.2) / σ) ^ 2 / a₁ +
          ((T 1 0 * (S.du1 x).1 + T 1 1 * (S.du1 x).2.1 + T 1 2 * (S.du1 x).2.2) / σ) ^ 2 / a₂ +
          ((T 2 0 * (S.du1 x).1 + T 2 1 * (S.du1 x).2.1 + T 2 2 * (S.du1 x).2.2) / σ) ^ 2 / a₃ =
          (1 / σ ^ 2) * ((S.du1 x).1 ^ 2 + (S.du1 x).2.1 ^ 2 + (S.du1 x).2.2 ^ 2) := by
        rw [← hnorm]
        field_simp [hσ_ne, ha₁_ne, ha₂_ne, ha₃_ne]
      have hlin :
          (spaceGrad W.w (diagCoord3 σ T b x)).1 * S.u1 x *
            ((T 0 0 * (S.du1 x).1 + T 0 1 * (S.du1 x).2.1 + T 0 2 * (S.du1 x).2.2) / σ) +
          (spaceGrad W.w (diagCoord3 σ T b x)).2.1 * S.u1 x *
            ((T 1 0 * (S.du1 x).1 + T 1 1 * (S.du1 x).2.1 + T 1 2 * (S.du1 x).2.2) / σ) +
          (spaceGrad W.w (diagCoord3 σ T b x)).2.2 * S.u1 x *
            ((T 2 0 * (S.du1 x).1 + T 2 1 * (S.du1 x).2.1 + T 2 2 * (S.du1 x).2.2) / σ) =
          (1 / σ ^ 2) *
            ((S.du1 x).1 * (S.u1 x * (σ *
              (T 0 0 * (spaceGrad W.w (diagCoord3 σ T b x)).1 +
               T 1 0 * (spaceGrad W.w (diagCoord3 σ T b x)).2.1 +
               T 2 0 * (spaceGrad W.w (diagCoord3 σ T b x)).2.2))) +
             (S.du1 x).2.1 * (S.u1 x * (σ *
              (T 0 1 * (spaceGrad W.w (diagCoord3 σ T b x)).1 +
               T 1 1 * (spaceGrad W.w (diagCoord3 σ T b x)).2.1 +
               T 2 1 * (spaceGrad W.w (diagCoord3 σ T b x)).2.2))) +
             (S.du1 x).2.2 * (S.u1 x * (σ *
              (T 0 2 * (spaceGrad W.w (diagCoord3 σ T b x)).1 +
               T 1 2 * (spaceGrad W.w (diagCoord3 σ T b x)).2.1 +
               T 2 2 * (spaceGrad W.w (diagCoord3 σ T b x)).2.2)))) := by
        field_simp [hσ_ne]; ring
      linear_combination (W.w (diagCoord3 σ T b x)) * hdiv + hlin
    rw [hpt, integral_const_mul, heigen, ← hσ2]
    have hrw : (∫ p : Space3, S.u1 p * (wX p * S.u1 p)) =
        ∫ x : Space3, W.w (yMap x) * (S.u1 x) ^ 2 :=
      integral_congr_ae (ae_of_all _ (fun x => by dsimp [wX]; ring))
    rw [hrw]
    field_simp [hσ_ne]
  have hibp_w1 := integral_d1_mul_u1Sq3_eq S ha₁ ha₂ ha₃ W.hR₁ hTT b
    (continuous_coord3_spaceGrad W.contDiff_w a0) hBw (fun y => (hw_bdd y).2.1)
    W.meas_w11 hBw2 (fun y => (hw2_bdd y).1) W.deriv_w11
  have hibp_w2 := integral_d2_mul_u1Sq3_eq S ha₁ ha₂ ha₃ W.hR₂ hTT b
    (continuous_coord3_spaceGrad W.contDiff_w a1) hBw (fun y => (hw_bdd y).2.2.1)
    W.meas_w22 hBw2 (fun y => (hw2_bdd y).2.1) W.deriv_w22
  have hibp_w3 := integral_d3_mul_u1Sq3_eq S ha₁ ha₂ ha₃ W.hR₃ hTT b
    (continuous_coord3_spaceGrad W.contDiff_w a2) hBw (fun y => (hw_bdd y).2.2.2)
    W.meas_w33 hBw2 (fun y => (hw2_bdd y).2.2) W.deriv_w33
  have hibp_U1 := integral_d1_mul_u1Sq3_eq S ha₁ ha₂ ha₃ W.hR₁ hTT b
    W.cont_U1 hBU (fun y => (hU_bdd y).1) W.meas_dU1 hBdU (fun y => (hdU_bdd y).1) W.deriv_U1
  have hibp_U2 := integral_d2_mul_u1Sq3_eq S ha₁ ha₂ ha₃ W.hR₂ hTT b
    W.cont_U2 hBU (fun y => (hU_bdd y).2.1) W.meas_dU2 hBdU (fun y => (hdU_bdd y).2.1) W.deriv_U2
  have hibp_U3 := integral_d3_mul_u1Sq3_eq S ha₁ ha₂ ha₃ W.hR₃ hTT b
    W.cont_U3 hBU (fun y => (hU_bdd y).2.2) W.meas_dU3 hBdU (fun y => (hdU_bdd y).2.2) W.deriv_U3
  have hint_U1_uv1 : Integrable (fun x : Space3 => W.U1 (yMap x) * S.u1 x * v1 x) :=
    (hint_uv1.const_mul BU).mono'
      (((W.cont_U1.comp hy_cont).aestronglyMeasurable.mul S.memH1_u1.aestronglyMeasurable_val).mul hm_v1)
      (ae_of_all _ (fun x => by
        rw [Real.norm_eq_abs, mul_assoc, abs_mul]
        exact mul_le_mul_of_nonneg_right (hU_bdd (yMap x)).1 (abs_nonneg _)))
  have hint_U2_uv2 : Integrable (fun x : Space3 => W.U2 (yMap x) * S.u1 x * v2 x) :=
    (hint_uv2.const_mul BU).mono'
      (((W.cont_U2.comp hy_cont).aestronglyMeasurable.mul S.memH1_u1.aestronglyMeasurable_val).mul hm_v2)
      (ae_of_all _ (fun x => by
        rw [Real.norm_eq_abs, mul_assoc, abs_mul]
        exact mul_le_mul_of_nonneg_right (hU_bdd (yMap x)).2.1 (abs_nonneg _)))
  have hint_U3_uv3 : Integrable (fun x : Space3 => W.U3 (yMap x) * S.u1 x * v3 x) :=
    (hint_uv3.const_mul BU).mono'
      (((W.cont_U3.comp hy_cont).aestronglyMeasurable.mul S.memH1_u1.aestronglyMeasurable_val).mul hm_v3)
      (ae_of_all _ (fun x => by
        rw [Real.norm_eq_abs, mul_assoc, abs_mul]
        exact mul_le_mul_of_nonneg_right (hU_bdd (yMap x)).2.2 (abs_nonneg _)))
  have mk_qint {U : Space3 → ℝ} (hUc : Continuous U) (hqb : ∀ y, (U y) ^ 2 / W.w y ≤ Bq) :
      Integrable (fun x : Space3 => ((U (yMap x)) ^ 2 / W.w (yMap x)) * (S.u1 x) ^ 2) := by
    have hmq : AEStronglyMeasurable (fun x : Space3 => (U (yMap x)) ^ 2 / W.w (yMap x)) volume :=
      ((((hUc.comp hy_cont).pow 2).measurable.div hwX_cd.continuous.measurable)).aestronglyMeasurable
    refine (hint_u2.const_mul Bq).mono' (hmq.mul hm_u2) (ae_of_all _ (fun x => ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg _) (W.w_nonneg _)),
      abs_of_nonneg (sq_nonneg (S.u1 x))]
    exact mul_le_mul_of_nonneg_right (hqb (yMap x)) (sq_nonneg _)
  have hint_q1 := mk_qint W.cont_U1 (fun y => (hquot_bdd y).1)
  have hint_q2 := mk_qint W.cont_U2 (fun y => (hquot_bdd y).2.1)
  have hint_q3 := mk_qint W.cont_U3 (fun y => (hquot_bdd y).2.2)
  have hsq_int :
      0 ≤ (∫ x : Space3, W.w (yMap x) * ((v1 x) ^ 2 / a₁ + (v2 x) ^ 2 / a₂ + (v3 x) ^ 2 / a₃)) -
          2 * (∫ x : Space3, W.U1 (yMap x) * S.u1 x * v1 x) -
          2 * (∫ x : Space3, W.U2 (yMap x) * S.u1 x * v2 x) -
          2 * (∫ x : Space3, W.U3 (yMap x) * S.u1 x * v3 x) +
          a₁ * (∫ x : Space3, ((W.U1 (yMap x)) ^ 2 / W.w (yMap x)) * (S.u1 x) ^ 2) +
          a₂ * (∫ x : Space3, ((W.U2 (yMap x)) ^ 2 / W.w (yMap x)) * (S.u1 x) ^ 2) +
          a₃ * (∫ x : Space3, ((W.U3 (yMap x)) ^ 2 / W.w (yMap x)) * (S.u1 x) ^ 2) := by
    have j1 := hint_U1_uv1.const_mul 2
    have j2 := hint_U2_uv2.const_mul 2
    have j3 := hint_U3_uv3.const_mul 2
    have q1 := hint_q1.const_mul a₁
    have q2 := hint_q2.const_mul a₂
    have q3 := hint_q3.const_mul a₃
    have s1 := integrable_sub_pt3 hint_w_v j1
    have s2 := integrable_sub_pt3 s1 j2
    have s3 := integrable_sub_pt3 s2 j3
    have s4 := integrable_add_pt3 s3 q1
    have s5 := integrable_add_pt3 s4 q2
    rw [← integral_const_mul 2 (fun x => W.U1 (yMap x) * S.u1 x * v1 x),
        ← integral_const_mul 2 (fun x => W.U2 (yMap x) * S.u1 x * v2 x),
        ← integral_const_mul 2 (fun x => W.U3 (yMap x) * S.u1 x * v3 x),
        ← integral_const_mul a₁, ← integral_const_mul a₂, ← integral_const_mul a₃,
        ← integral_sub hint_w_v j1,
        ← integral_sub s1 j2,
        ← integral_sub s2 j3,
        ← integral_add s3 q1,
        ← integral_add s4 q2,
        ← integral_add s5 q3]
    refine integral_nonneg (fun x => ?_)
    change 0 ≤
      W.w (yMap x) * ((v1 x) ^ 2 / a₁ + (v2 x) ^ 2 / a₂ + (v3 x) ^ 2 / a₃) -
        2 * (W.U1 (yMap x) * S.u1 x * v1 x) -
        2 * (W.U2 (yMap x) * S.u1 x * v2 x) -
        2 * (W.U3 (yMap x) * S.u1 x * v3 x) +
        a₁ * (((W.U1 (yMap x)) ^ 2 / W.w (yMap x)) * (S.u1 x) ^ 2) +
        a₂ * (((W.U2 (yMap x)) ^ 2 / W.w (yMap x)) * (S.u1 x) ^ 2) +
        a₃ * (((W.U3 (yMap x)) ^ 2 / W.w (yMap x)) * (S.u1 x) ^ 2)
    by_cases hw0 : W.w (yMap x) = 0
    · obtain ⟨hu10, hu20, hu30⟩ := W.U_zero_of_w_zero (yMap x) hw0
      rw [hw0, hu10, hu20, hu30]; simp
    · have hw_pos : 0 < W.w (yMap x) := lt_of_le_of_ne (W.w_nonneg (yMap x)) (Ne.symm hw0)
      have hsq1 : 0 ≤ (W.w (yMap x) * v1 x - a₁ * W.U1 (yMap x) * S.u1 x) ^ 2 /
          (a₁ * W.w (yMap x)) :=
        div_nonneg (sq_nonneg _) (mul_nonneg ha₁.le hw_pos.le)
      have hsq2 : 0 ≤ (W.w (yMap x) * v2 x - a₂ * W.U2 (yMap x) * S.u1 x) ^ 2 /
          (a₂ * W.w (yMap x)) :=
        div_nonneg (sq_nonneg _) (mul_nonneg ha₂.le hw_pos.le)
      have hsq3 : 0 ≤ (W.w (yMap x) * v3 x - a₃ * W.U3 (yMap x) * S.u1 x) ^ 2 /
          (a₃ * W.w (yMap x)) :=
        div_nonneg (sq_nonneg _) (mul_nonneg ha₃.le hw_pos.le)
      have hid (a v U u w : ℝ) (ha : a ≠ 0) (hw : w ≠ 0) :
          (w * v - a * U * u) ^ 2 / (a * w) =
            w * (v ^ 2 / a) - 2 * (U * u * v) + a * ((U ^ 2 / w) * u ^ 2) := by
        field_simp [ha, hw]; ring
      have hid1 := hid a₁ (v1 x) (W.U1 (yMap x)) (S.u1 x) (W.w (yMap x)) ha₁_ne hw0
      have hid2 := hid a₂ (v2 x) (W.U2 (yMap x)) (S.u1 x) (W.w (yMap x)) ha₂_ne hw0
      have hid3 := hid a₃ (v3 x) (W.U3 (yMap x)) (S.u1 x) (W.w (yMap x)) ha₃_ne hw0
      linarith
  have mk_int {g : Space3 → ℝ} {Bg : ℝ} (hgm : AEStronglyMeasurable g volume)
      (hgb : ∀ y, |g y| ≤ Bg) :
      Integrable (fun x : Space3 => g (yMap x) * (S.u1 x) ^ 2) :=
    (hint_u2.const_mul Bg).mono' ((hgm.comp_quasiMeasurePreserving hy_qmp).mul hm_u2)
      (ae_of_all _ (fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (S.u1 x))]
        exact mul_le_mul_of_nonneg_right (hgb (yMap x)) (sq_nonneg _)))
  have hint_w11 := mk_int W.meas_w11 (fun y => (hw2_bdd y).1)
  have hint_w22 := mk_int W.meas_w22 (fun y => (hw2_bdd y).2.1)
  have hint_w33 := mk_int W.meas_w33 (fun y => (hw2_bdd y).2.2)
  have hint_dU1 := mk_int W.meas_dU1 (fun y => (hdU_bdd y).1)
  have hint_dU2 := mk_int W.meas_dU2 (fun y => (hdU_bdd y).2.1)
  have hint_dU3 := mk_int W.meas_dU3 (fun y => (hdU_bdd y).2.2)
  have hsplit :
      (∫ x : Space3, ppw3dBartaOp a₁ a₂ a₃ W (yMap x) * (S.u1 x) ^ 2) =
      Real.pi ^ 2 * (∫ x : Space3, W.w (yMap x) * (S.u1 x) ^ 2) +
        (1 / 2 : ℝ) * (a₁ * (∫ x : Space3, W.w11 (yMap x) * (S.u1 x) ^ 2)) +
        (1 / 2 : ℝ) * (a₂ * (∫ x : Space3, W.w22 (yMap x) * (S.u1 x) ^ 2)) +
        (1 / 2 : ℝ) * (a₃ * (∫ x : Space3, W.w33 (yMap x) * (S.u1 x) ^ 2)) +
        a₁ * (∫ x : Space3, W.dU1 (yMap x) * (S.u1 x) ^ 2) +
        a₁ * (∫ x : Space3, ((W.U1 (yMap x)) ^ 2 / W.w (yMap x)) * (S.u1 x) ^ 2) +
        a₂ * (∫ x : Space3, W.dU2 (yMap x) * (S.u1 x) ^ 2) +
        a₂ * (∫ x : Space3, ((W.U2 (yMap x)) ^ 2 / W.w (yMap x)) * (S.u1 x) ^ 2) +
        a₃ * (∫ x : Space3, W.dU3 (yMap x) * (S.u1 x) ^ 2) +
        a₃ * (∫ x : Space3, ((W.U3 (yMap x)) ^ 2 / W.w (yMap x)) * (S.u1 x) ^ 2) := by
    have i0 := hint_w_u2.const_mul (Real.pi ^ 2)
    have i1 := hint_w11.const_mul ((1 / 2 : ℝ) * a₁)
    have i2 := hint_w22.const_mul ((1 / 2 : ℝ) * a₂)
    have i3 := hint_w33.const_mul ((1 / 2 : ℝ) * a₃)
    have i4 := hint_dU1.const_mul a₁
    have i5 := hint_q1.const_mul a₁
    have i6 := hint_dU2.const_mul a₂
    have i7 := hint_q2.const_mul a₂
    have i8 := hint_dU3.const_mul a₃
    have i9 := hint_q3.const_mul a₃
    have s01 := integrable_add_pt3 i0 i1
    have s02 := integrable_add_pt3 s01 i2
    have s03 := integrable_add_pt3 s02 i3
    have s04 := integrable_add_pt3 s03 i4
    have s05 := integrable_add_pt3 s04 i5
    have s06 := integrable_add_pt3 s05 i6
    have s07 := integrable_add_pt3 s06 i7
    have s08 := integrable_add_pt3 s07 i8
    have heq :
        (fun x : Space3 => ppw3dBartaOp a₁ a₂ a₃ W (yMap x) * (S.u1 x) ^ 2) =
        fun x =>
          ((((((((Real.pi ^ 2 * (W.w (yMap x) * (S.u1 x) ^ 2) +
            ((1 / 2 : ℝ) * a₁) * (W.w11 (yMap x) * (S.u1 x) ^ 2)) +
            ((1 / 2 : ℝ) * a₂) * (W.w22 (yMap x) * (S.u1 x) ^ 2)) +
            ((1 / 2 : ℝ) * a₃) * (W.w33 (yMap x) * (S.u1 x) ^ 2)) +
            a₁ * (W.dU1 (yMap x) * (S.u1 x) ^ 2)) +
            a₁ * (((W.U1 (yMap x)) ^ 2 / W.w (yMap x)) * (S.u1 x) ^ 2)) +
            a₂ * (W.dU2 (yMap x) * (S.u1 x) ^ 2)) +
            a₂ * (((W.U2 (yMap x)) ^ 2 / W.w (yMap x)) * (S.u1 x) ^ 2)) +
            a₃ * (W.dU3 (yMap x) * (S.u1 x) ^ 2)) +
            a₃ * (((W.U3 (yMap x)) ^ 2 / W.w (yMap x)) * (S.u1 x) ^ 2) := by
      ext x; dsimp [ppw3dBartaOp]; ring
    rw [heq, integral_add s08 i9, integral_add s07 i8, integral_add s06 i7,
      integral_add s05 i6, integral_add s04 i5, integral_add s03 i4,
      integral_add s02 i3, integral_add s01 i2, integral_add i0 i1,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul]
    ring
  simp only [a0, a1, a2, coord3_zero_idx, coord3_one_idx, coord3_two_idx] at hibp_w1 hibp_w2 hibp_w3
  rw [hsplit, hibp_w1, hibp_w2, hibp_w3, hibp_U1, hibp_U2, hibp_U3]
  dsimp only [v1, v2, v3, yMap, σ] at hgs_scaled hsq_int ⊢
  linarith


/-- Normalized rescaled 3D Ashbaugh–Benguria potential `W_{A, c}(y)` on `{|y|² < 1}` and
`{|y|² ≥ 1}` with trace-zero covariance multiplier `(c₁, c₂, c₃)`. -/
def ppw3dBartaPotential (a₁ a₂ a₃ c₁ c₂ c₃ : ℝ) (y : Space3) : ℝ :=
  let t := normSq3 y
  if t < 1 then
    ppwDelta3 * (t * (abProfile3 t) ^ 2) -
      (2 * (abProfile3 t) ^ 2 +
        (abProfile3 t + 2 * t * abProfileDeriv3 t) ^ 2 +
        4 * abProfileDeriv3 t * (abProfile3 t + t * abProfileDeriv3 t) *
          ((a₁ - 1) * y.1 ^ 2 + (a₂ - 1) * y.2.1 ^ 2 + (a₃ - 1) * y.2.2 ^ 2)) +
      (abProfile3 t) ^ 2 * (c₁ * y.1 ^ 2 + c₂ * y.2.1 ^ 2 + c₃ * y.2.2 ^ 2)
  else
    let invT := 1 / t
    ppwDelta3 -
      (2 * invT -
        ((a₁ - 1) * y.1 ^ 2 + (a₂ - 1) * y.2.1 ^ 2 + (a₃ - 1) * y.2.2 ^ 2) * invT ^ 2) +
      (c₁ * y.1 ^ 2 + c₂ * y.2.1 ^ 2 + c₃ * y.2.2 ^ 2) * invT

/-- Exact rescaled 3D gradient trace identity for `f_m(x) = (abVec3 (diagCoord3 σ T b x))_m`
whenever `T Tᵀ = diag(a₁, a₂, a₃)` and `a₁ + a₂ + a₃ = 3`. -/
theorem rescaled_abTrial3_grad_trace {σ a₁ a₂ a₃ : ℝ} {T : Matrix (Fin 3) (Fin 3) ℝ}
    (ha_sum : a₁ + a₂ + a₃ = 3)
    (hTT : T * Tᵀ = Matrix.diagonal ![a₁, a₂, a₃]) (b x : Space3) :
    let y := diagCoord3 σ T b x
    let t := normSq3 y
    euclidDot3 (spaceGrad (fun p => (abVec3 (diagCoord3 σ T b p)).1) x)
               (spaceGrad (fun p => (abVec3 (diagCoord3 σ T b p)).1) x) +
    euclidDot3 (spaceGrad (fun p => (abVec3 (diagCoord3 σ T b p)).2.1) x)
               (spaceGrad (fun p => (abVec3 (diagCoord3 σ T b p)).2.1) x) +
    euclidDot3 (spaceGrad (fun p => (abVec3 (diagCoord3 σ T b p)).2.2) x)
               (spaceGrad (fun p => (abVec3 (diagCoord3 σ T b p)).2.2) x) =
      σ ^ 2 *
        (2 * (abProfile3 t) ^ 2 +
          (abProfile3 t + 2 * t * abProfileDeriv3 t) ^ 2 +
          4 * abProfileDeriv3 t * (abProfile3 t + t * abProfileDeriv3 t) *
            ((a₁ - 1) * y.1 ^ 2 + (a₂ - 1) * y.2.1 ^ 2 + (a₃ - 1) * y.2.2 ^ 2)) := by
  dsimp only
  have h1 := spaceGrad_comp_diagCoord3 contDiff_abVec3_1 σ T b x
  have h2 := spaceGrad_comp_diagCoord3 contDiff_abVec3_2 σ T b x
  have h3 := spaceGrad_comp_diagCoord3 contDiff_abVec3_3 σ T b x
  rw [h1, h2, h3]
  have hsmul (u : Space3) : euclidDot3 (smul3 σ u) (smul3 σ u) = σ ^ 2 * euclidDot3 u u := by
    unfold euclidDot3 smul3; ring
  rw [hsmul, hsmul, hsmul,
    normSq3_matAct3_transpose hTT,
    normSq3_matAct3_transpose hTT,
    normSq3_matAct3_transpose hTT]
  set y := diagCoord3 σ T b x
  rw [spaceGrad_abVec3_1 y, spaceGrad_abVec3_2 y, spaceGrad_abVec3_3 y]
  dsimp only
  set t := normSq3 y
  have ht : y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2 = t := rfl
  linear_combination
    σ ^ 2 * (abProfile3 t) ^ 2 * ha_sum +
    σ ^ 2 * (4 * (abProfileDeriv3 t) ^ 2 *
      (a₁ * y.1 ^ 2 + a₂ * y.2.1 ^ 2 + a₃ * y.2.2 ^ 2 + t)) * ht +
    σ ^ 2 * (4 * abProfile3 t * abProfileDeriv3 t) * ht

/-- **Pointwise 3D Barta Witness → Rescaled Trial Energy Inequality**. -/
theorem abTrial3_energy_le_of_pointwise_barta {Ω : Set Space3} (S : DirichletFirst4Spectrum3D Ω)
    {a₁ a₂ a₃ R₁ R₂ R₃ G c₁ c₂ c₃ : ℝ} {T : Matrix (Fin 3) (Fin 3) ℝ} {b : Space3}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (ha_sum : a₁ + a₂ + a₃ = 3)
    (hTT : T * Tᵀ = Matrix.diagonal ![a₁, a₂, a₃])
    (hc_sum : c₁ + c₂ + c₃ = 0)
    (W : AnisotropicBartaWitness3 R₁ R₂ R₃)
    (hpt : ∀ y : Space3, y ∉ bartaSurfaceSet3 R₁ R₂ R₃ →
      0 ≤ ppw3dBartaPotential a₁ a₂ a₃ c₁ c₂ c₃ y - ppw3dBartaOp a₁ a₂ a₃ W y)
    (hmass₁ : ∫ x : Space3,
      ((abVec3 (diagCoord3 (ppwScale3 S) T b x)).1) ^ 2 * (S.u1 x) ^ 2 = G / 3)
    (hmass₂ : ∫ x : Space3,
      ((abVec3 (diagCoord3 (ppwScale3 S) T b x)).2.1) ^ 2 * (S.u1 x) ^ 2 = G / 3)
    (hmass₃ : ∫ x : Space3,
      ((abVec3 (diagCoord3 (ppwScale3 S) T b x)).2.2) ^ 2 * (S.u1 x) ^ 2 = G / 3) :
    (∫ x : Space3,
      (euclidDot3 (spaceGrad (fun p => (abVec3 (diagCoord3 (ppwScale3 S) T b p)).1) x)
                  (spaceGrad (fun p => (abVec3 (diagCoord3 (ppwScale3 S) T b p)).1) x) +
       euclidDot3 (spaceGrad (fun p => (abVec3 (diagCoord3 (ppwScale3 S) T b p)).2.1) x)
                  (spaceGrad (fun p => (abVec3 (diagCoord3 (ppwScale3 S) T b p)).2.1) x) +
       euclidDot3 (spaceGrad (fun p => (abVec3 (diagCoord3 (ppwScale3 S) T b p)).2.2) x)
                  (spaceGrad (fun p => (abVec3 (diagCoord3 (ppwScale3 S) T b p)).2.2) x)) *
        (S.u1 x) ^ 2) ≤
      ((firstZeroBesselJ3Over2 ^ 2 - Real.pi ^ 2) / Real.pi ^ 2) * S.lam1 * G := by
  set σ := ppwScale3 S
  have hσ : 0 < σ := ppwScale3_pos S
  set yMap : Space3 → Space3 := diagCoord3 σ T b
  have hy_cd : ContDiff ℝ 1 yMap := contDiff_diagCoord3 σ T b
  set f₁ : Space3 → ℝ := fun x => (abVec3 (yMap x)).1
  set f₂ : Space3 → ℝ := fun x => (abVec3 (yMap x)).2.1
  set f₃ : Space3 → ℝ := fun x => (abVec3 (yMap x)).2.2
  have hf₁ : ContDiff ℝ 1 f₁ := contDiff_abVec3_1.comp hy_cd
  have hf₂ : ContDiff ℝ 1 f₂ := contDiff_abVec3_2.comp hy_cd
  have hf₃ : ContDiff ℝ 1 f₃ := contDiff_abVec3_3.comp hy_cd
  have hpot_eq : ∀ y : Space3,
      σ ^ 2 * ppw3dBartaPotential a₁ a₂ a₃ c₁ c₂ c₃ y =
        σ ^ 2 * ppwDelta3 * ((abVec3 y).1 ^ 2 + (abVec3 y).2.1 ^ 2 + (abVec3 y).2.2 ^ 2) -
        σ ^ 2 *
          (2 * (abProfile3 (normSq3 y)) ^ 2 +
            (abProfile3 (normSq3 y) + 2 * normSq3 y * abProfileDeriv3 (normSq3 y)) ^ 2 +
            4 * abProfileDeriv3 (normSq3 y) *
              (abProfile3 (normSq3 y) + normSq3 y * abProfileDeriv3 (normSq3 y)) *
              ((a₁ - 1) * y.1 ^ 2 + (a₂ - 1) * y.2.1 ^ 2 + (a₃ - 1) * y.2.2 ^ 2)) +
        σ ^ 2 * (c₁ * (abVec3 y).1 ^ 2 + c₂ * (abVec3 y).2.1 ^ 2 + c₃ * (abVec3 y).2.2 ^ 2) := by
    intro y
    set t := normSq3 y
    have ht_def : y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2 = t := rfl
    have hab1 : (abVec3 y).1 = abProfile3 t * y.1 := rfl
    have hab2 : (abVec3 y).2.1 = abProfile3 t * y.2.1 := rfl
    have hab3 : (abVec3 y).2.2 = abProfile3 t * y.2.2 := rfl
    unfold ppw3dBartaPotential
    dsimp only
    rw [hab1, hab2, hab3]
    change σ ^ 2 * (if t < 1 then _ else _) = _
    by_cases ht1 : t < 1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ht1)]
      linear_combination
        (σ ^ 2 * ppwDelta3 * (abProfile3 t) ^ 2) * ht_def.symm
    · rw [ite_eq_right_of_eq_false _ _ (eq_false ht1)]
      have ht_ge1 : 1 ≤ t := not_lt.mp ht1
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_ge1
      have ht_ne0 : t ≠ 0 := ne_of_gt ht_pos
      have hsqt : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht_pos.le
      have hsqrt_ne : Real.sqrt t ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ht_pos)
      have hp_eq : abProfile3 t = 1 / Real.sqrt t := by
        unfold abProfile3; rw [ite_eq_right_of_eq_false _ _ (eq_false ht1)]
      have hpd_eq : abProfileDeriv3 t = -1 / (2 * t * Real.sqrt t) := by
        unfold abProfileDeriv3; rw [ite_eq_right_of_eq_false _ _ (eq_false ht1)]
      rw [hp_eq, hpd_eq]
      have hrad0 : 1 / Real.sqrt t + 2 * t * (-1 / (2 * t * Real.sqrt t)) = 0 := by
        field_simp [ht_ne0, hsqrt_ne]; ring
      have haniso :
          4 * (-1 / (2 * t * Real.sqrt t)) *
            (1 / Real.sqrt t + t * (-1 / (2 * t * Real.sqrt t))) = -1 / t ^ 2 := by
        calc
          4 * (-1 / (2 * t * Real.sqrt t)) *
              (1 / Real.sqrt t + t * (-1 / (2 * t * Real.sqrt t)))
              = -1 / (t * (Real.sqrt t) ^ 2) := by field_simp [ht_ne0, hsqrt_ne]; ring
          _ = -1 / t ^ 2 := by rw [hsqt]; ring
      have hp_sq : (1 / Real.sqrt t) ^ 2 = 1 / t := by rw [div_pow, one_pow, hsqt]
      have hsum_sq :
          (1 / Real.sqrt t * y.1) ^ 2 + (1 / Real.sqrt t * y.2.1) ^ 2 +
            (1 / Real.sqrt t * y.2.2) ^ 2 = 1 := by
        calc
          (1 / Real.sqrt t * y.1) ^ 2 + (1 / Real.sqrt t * y.2.1) ^ 2 +
              (1 / Real.sqrt t * y.2.2) ^ 2
              = (y.1 ^ 2 + y.2.1 ^ 2 + y.2.2 ^ 2) / (Real.sqrt t) ^ 2 := by ring
          _ = t / t := by rw [ht_def, hsqt]
          _ = 1 := div_self ht_ne0
      have hc_sq :
          c₁ * (1 / Real.sqrt t * y.1) ^ 2 + c₂ * (1 / Real.sqrt t * y.2.1) ^ 2 +
            c₃ * (1 / Real.sqrt t * y.2.2) ^ 2 =
          (c₁ * y.1 ^ 2 + c₂ * y.2.1 ^ 2 + c₃ * y.2.2 ^ 2) * (1 / t) := by
        calc
          c₁ * (1 / Real.sqrt t * y.1) ^ 2 + c₂ * (1 / Real.sqrt t * y.2.1) ^ 2 +
              c₃ * (1 / Real.sqrt t * y.2.2) ^ 2
              = (c₁ * y.1 ^ 2 + c₂ * y.2.1 ^ 2 + c₃ * y.2.2 ^ 2) / (Real.sqrt t) ^ 2 := by ring
          _ = (c₁ * y.1 ^ 2 + c₂ * y.2.1 ^ 2 + c₃ * y.2.2 ^ 2) * (1 / t) := by rw [hsqt]; ring
      rw [hsum_sq, hc_sq, hrad0, haniso, hp_sq]
      ring
  have hnull : volume (yMap ⁻¹' bartaSurfaceSet3 R₁ R₂ R₃) = 0 :=
    volume_preimage_bartaSurfaceSet3_eq_zero hσ ha₁ ha₂ ha₃ W.hR₁ hTT b
  have hae_not_surf : ∀ᵐ x : Space3, yMap x ∉ bartaSurfaceSet3 R₁ R₂ R₃ := by
    have hset : {x : Space3 | ¬ yMap x ∉ bartaSurfaceSet3 R₁ R₂ R₃} =
        yMap ⁻¹' bartaSurfaceSet3 R₁ R₂ R₃ := by
      ext x; simp
    rw [ae_iff, hset]
    exact hnull
  have hbarta_nn := anisotropic_weak_barta3_nonneg S ha₁ ha₂ ha₃ hTT b W
  have hint_barta := integrable_bartaOp3 S ha₁ ha₂ ha₃ hTT b W
  have hi1 : Integrable (fun x : Space3 => (f₁ x) ^ 2 * (S.u1 x) ^ 2) :=
    integrable_cont_mul_u1Sq3_barta S (hf₁.continuous.pow 2)
  have hi2 : Integrable (fun x : Space3 => (f₂ x) ^ 2 * (S.u1 x) ^ 2) :=
    integrable_cont_mul_u1Sq3_barta S (hf₂.continuous.pow 2)
  have hi3 : Integrable (fun x : Space3 => (f₃ x) ^ 2 * (S.u1 x) ^ 2) :=
    integrable_cont_mul_u1Sq3_barta S (hf₃.continuous.pow 2)
  have hint_mass :
      Integrable (fun x : Space3 => ((f₁ x) ^ 2 + (f₂ x) ^ 2 + (f₃ x) ^ 2) * (S.u1 x) ^ 2) :=
    integrable_cont_mul_u1Sq3_barta S
      (((hf₁.continuous.pow 2).add (hf₂.continuous.pow 2)).add (hf₃.continuous.pow 2))
  have hint_bal :
      Integrable (fun x : Space3 =>
        (c₁ * (f₁ x) ^ 2 + c₂ * (f₂ x) ^ 2 + c₃ * (f₃ x) ^ 2) * (S.u1 x) ^ 2) :=
    integrable_cont_mul_u1Sq3_barta S
      ((((continuous_const.mul (hf₁.continuous.pow 2)).add
        (continuous_const.mul (hf₂.continuous.pow 2)))).add
        (continuous_const.mul (hf₃.continuous.pow 2)))
  have hG_eq :
      ∫ x : Space3, ((f₁ x) ^ 2 + (f₂ x) ^ 2 + (f₃ x) ^ 2) * (S.u1 x) ^ 2 = G := by
    have heq :
        (fun x : Space3 => ((f₁ x) ^ 2 + (f₂ x) ^ 2 + (f₃ x) ^ 2) * (S.u1 x) ^ 2) =
        fun x => ((f₁ x) ^ 2 * (S.u1 x) ^ 2 + (f₂ x) ^ 2 * (S.u1 x) ^ 2) +
          (f₃ x) ^ 2 * (S.u1 x) ^ 2 := by
      ext x; ring
    rw [heq, integral_add (integrable_add_pt3 hi1 hi2) hi3, integral_add hi1 hi2,
      hmass₁, hmass₂, hmass₃]
    ring
  have hbal_eq :
      ∫ x : Space3, (c₁ * (f₁ x) ^ 2 + c₂ * (f₂ x) ^ 2 + c₃ * (f₃ x) ^ 2) * (S.u1 x) ^ 2 = 0 := by
    have heq :
        (fun x : Space3 =>
          (c₁ * (f₁ x) ^ 2 + c₂ * (f₂ x) ^ 2 + c₃ * (f₃ x) ^ 2) * (S.u1 x) ^ 2) =
        fun x => (c₁ * ((f₁ x) ^ 2 * (S.u1 x) ^ 2) + c₂ * ((f₂ x) ^ 2 * (S.u1 x) ^ 2)) +
          c₃ * ((f₃ x) ^ 2 * (S.u1 x) ^ 2) := by
      ext x; ring
    rw [heq,
      integral_add (integrable_add_pt3 (hi1.const_mul c₁) (hi2.const_mul c₂)) (hi3.const_mul c₃),
      integral_add (hi1.const_mul c₁) (hi2.const_mul c₂),
      integral_const_mul, integral_const_mul, integral_const_mul,
      hmass₁, hmass₂, hmass₃]
    linear_combination (G / 3) * hc_sum
  have hint_grad : Integrable (fun x : Space3 =>
      (euclidDot3 (spaceGrad f₁ x) (spaceGrad f₁ x) +
       euclidDot3 (spaceGrad f₂ x) (spaceGrad f₂ x) +
       euclidDot3 (spaceGrad f₃ x) (spaceGrad f₃ x)) * (S.u1 x) ^ 2) := by
    let a0 : Fin 3 := ⟨0, by decide⟩
    let a1 : Fin 3 := ⟨1, by decide⟩
    let a2 : Fin 3 := ⟨2, by decide⟩
    have hc_dot {f : Space3 → ℝ} (hf : ContDiff ℝ 1 f) :
        Continuous (fun x : Space3 => euclidDot3 (spaceGrad f x) (spaceGrad f x)) :=
      ((((continuous_coord3_spaceGrad hf a0).mul (continuous_coord3_spaceGrad hf a0)).add
        ((continuous_coord3_spaceGrad hf a1).mul (continuous_coord3_spaceGrad hf a1)))).add
        ((continuous_coord3_spaceGrad hf a2).mul (continuous_coord3_spaceGrad hf a2))
    exact integrable_cont_mul_u1Sq3_barta S (((hc_dot hf₁).add (hc_dot hf₂)).add (hc_dot hf₃))
  have hle_ae : ∀ᵐ x : Space3,
      σ ^ 2 * (ppw3dBartaOp a₁ a₂ a₃ W (yMap x) * (S.u1 x) ^ 2) ≤
        ((σ ^ 2 * ppwDelta3 * (((f₁ x) ^ 2 + (f₂ x) ^ 2 + (f₃ x) ^ 2) * (S.u1 x) ^ 2) -
          (euclidDot3 (spaceGrad f₁ x) (spaceGrad f₁ x) +
           euclidDot3 (spaceGrad f₂ x) (spaceGrad f₂ x) +
           euclidDot3 (spaceGrad f₃ x) (spaceGrad f₃ x)) * (S.u1 x) ^ 2) +
         σ ^ 2 * ((c₁ * (f₁ x) ^ 2 + c₂ * (f₂ x) ^ 2 + c₃ * (f₃ x) ^ 2) * (S.u1 x) ^ 2)) := by
    filter_upwards [hae_not_surf] with x hx_not
    have hpt_x := hpt (yMap x) hx_not
    have hpot_x := hpot_eq (yMap x)
    have hgt_x := rescaled_abTrial3_grad_trace (σ := σ) ha_sum hTT b x
    have hle1 : σ ^ 2 * ppw3dBartaOp a₁ a₂ a₃ W (yMap x) ≤
        σ ^ 2 * ppw3dBartaPotential a₁ a₂ a₃ c₁ c₂ c₃ (yMap x) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have hrhs_eq :
        (σ ^ 2 * ppw3dBartaPotential a₁ a₂ a₃ c₁ c₂ c₃ (yMap x)) * (S.u1 x) ^ 2 =
          (σ ^ 2 * ppwDelta3 * (((f₁ x) ^ 2 + (f₂ x) ^ 2 + (f₃ x) ^ 2) * (S.u1 x) ^ 2) -
           (euclidDot3 (spaceGrad f₁ x) (spaceGrad f₁ x) +
            euclidDot3 (spaceGrad f₂ x) (spaceGrad f₂ x) +
            euclidDot3 (spaceGrad f₃ x) (spaceGrad f₃ x)) * (S.u1 x) ^ 2) +
          σ ^ 2 * ((c₁ * (f₁ x) ^ 2 + c₂ * (f₂ x) ^ 2 + c₃ * (f₃ x) ^ 2) * (S.u1 x) ^ 2) := by
      rw [hpot_x]
      dsimp [f₁, f₂, f₃, yMap] at hgt_x ⊢
      rw [hgt_x]
      ring
    nlinarith [sq_nonneg (S.u1 x)]
  have hint_m_sub := integrable_sub_pt3 (hint_mass.const_mul (σ ^ 2 * ppwDelta3)) hint_grad
  have hint_comb := integrable_add_pt3 hint_m_sub (hint_bal.const_mul (σ ^ 2))
  have hint_ineq := integral_mono_ae (hint_barta.const_mul (σ ^ 2)) hint_comb hle_ae
  rw [integral_const_mul] at hint_ineq
  have hLHS_nn : 0 ≤ σ ^ 2 * ∫ x : Space3, ppw3dBartaOp a₁ a₂ a₃ W (yMap x) * (S.u1 x) ^ 2 :=
    mul_nonneg (sq_nonneg _) hbarta_nn
  rw [integral_add hint_m_sub (hint_bal.const_mul (σ ^ 2)),
      integral_sub (hint_mass.const_mul (σ ^ 2 * ppwDelta3)) hint_grad,
      integral_const_mul, integral_const_mul, hbal_eq, mul_zero, add_zero, hG_eq] at hint_ineq
  have hcoeff : σ ^ 2 * ppwDelta3 =
      ((firstZeroBesselJ3Over2 ^ 2 - Real.pi ^ 2) / Real.pi ^ 2) * S.lam1 := by
    dsimp [σ, ppwDelta3]
    rw [ppwScale3_sq S]
    ring
  rw [hcoeff] at hint_ineq
  linarith

/-- **Master 3D Anisotropic Barta Reduction**:
If every ordered interior anisotropy triple `0 < a₁ ≤ a₂ ≤ a₃` (`a₁ + a₂ + a₃ = 3`) admits
a piecewise-`C¹` Barta witness `W` and trace-zero covariance multiplier `(c₁, c₂, c₃)`,
then `(λ₂ + λ₃ + λ₄) / λ₁ ≤ 3 K₃` holds for every `S : DirichletFirst4Spectrum3D Ω`. -/
theorem three_dim_ppw_sum_le_of_barta_family
    (hbarta : ∀ a₁ a₂ a₃ : ℝ,
      0 < a₁ → a₁ ≤ a₂ → a₂ ≤ a₃ → a₁ + a₂ + a₃ = 3 →
      ∃ (R₁ R₂ R₃ c₁ c₂ c₃ : ℝ) (W : AnisotropicBartaWitness3 R₁ R₂ R₃),
        c₁ + c₂ + c₃ = 0 ∧
        ∀ y : Space3, y ∉ bartaSurfaceSet3 R₁ R₂ R₃ →
          0 ≤ ppw3dBartaPotential a₁ a₂ a₃ c₁ c₂ c₃ y - ppw3dBartaOp a₁ a₂ a₃ W y)
    {Ω : Set Space3} (S : DirichletFirst4Spectrum3D Ω) :
    (S.lam2 + S.lam3 + S.lam4) / S.lam1 ≤ 3 * ashbaughBenguriaConstant3D := by
  obtain ⟨a₁, a₂, a₃, T, b, G, ha₁, ha₁₂, ha₂₃, ha_sum, _hdet, hTT,
    hG_pos, _hG_rad, hmean₁, hmean₂, hmean₃,
    hmass₁, hmass₂, hmass₃, hmass₁₂, hmass₁₃, hmass₂₃⟩ :=
    exists_diagonalized_isotropic_abTrial3D S
  have ha₂ : 0 < a₂ := lt_of_lt_of_le ha₁ ha₁₂
  have ha₃ : 0 < a₃ := lt_of_lt_of_le ha₂ ha₂₃
  obtain ⟨R₁, R₂, R₃, c₁, c₂, c₃, W, hc_sum, hpt⟩ := hbarta a₁ a₂ a₃ ha₁ ha₁₂ ha₂₃ ha_sum
  have hy_cd : ContDiff ℝ 1 (diagCoord3 (ppwScale3 S) T b) :=
    contDiff_diagCoord3 (ppwScale3 S) T b
  refine ppw3d_ball_sum_le_of_isotropic_contDiff_trial S
    (contDiff_abVec3_1.comp hy_cd)
    (contDiff_abVec3_2.comp hy_cd)
    (contDiff_abVec3_3.comp hy_cd)
    hG_pos hmean₁ hmean₂ hmean₃ hmass₁ hmass₂ hmass₃ hmass₁₂ hmass₁₃ hmass₂₃ ?_
  exact abTrial3_energy_le_of_pointwise_barta S ha₁ ha₂ ha₃ ha_sum hTT hc_sum W hpt
    hmass₁ hmass₂ hmass₃

/-! ### 5. 3-Vertex Simplex Perspective Convexity and Piece Combinators -/

/-- Joint perspective convexity of `(n, d) ↦ n² / d` across a 3-vertex triangle,
handling boundary vertices with `dᵢ = 0, nᵢ = 0` uniformly without case splits. -/
lemma sq_div_simplex3_le {θ₀ θ₁ θ₂ d₀ d₁ d₂ n₀ n₁ n₂ : ℝ}
    (hθ₀ : 0 ≤ θ₀) (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂)
    (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hn₀ : d₀ = 0 → n₀ = 0) (hn₁ : d₁ = 0 → n₁ = 0) (hn₂ : d₂ = 0 → n₂ = 0)
    (hd_pos : 0 < θ₀ * d₀ + θ₁ * d₁ + θ₂ * d₂) :
    (θ₀ * n₀ + θ₁ * n₁ + θ₂ * n₂) ^ 2 / (θ₀ * d₀ + θ₁ * d₁ + θ₂ * d₂) ≤
      θ₀ * (n₀ ^ 2 / d₀) + θ₁ * (n₁ ^ 2 / d₁) + θ₂ * (n₂ ^ 2 / d₂) := by
  let p (θ d n : ℝ) : ℝ := Real.sqrt θ * (n / Real.sqrt d)
  let q (θ d : ℝ) : ℝ := Real.sqrt θ * Real.sqrt d
  have hp2 {θ d n : ℝ} (hθ : 0 ≤ θ) (hd : 0 ≤ d) :
      (p θ d n) ^ 2 = θ * (n ^ 2 / d) := by
    dsimp [p]
    rw [mul_pow, div_pow, Real.sq_sqrt hθ, Real.sq_sqrt hd]
  have hq2 {θ d : ℝ} (hθ : 0 ≤ θ) (hd : 0 ≤ d) :
      (q θ d) ^ 2 = θ * d := by
    dsimp [q]
    rw [mul_pow, Real.sq_sqrt hθ, Real.sq_sqrt hd]
  have hpq {θ d n : ℝ} (hθ : 0 ≤ θ) (hd : 0 ≤ d) (hn : d = 0 → n = 0) :
      p θ d n * q θ d = θ * n := by
    dsimp [p, q]
    by_cases h0 : d = 0
    · rw [h0, hn h0]; simp
    · have hd_p : 0 < d := lt_of_le_of_ne hd (Ne.symm h0)
      have hsd_ne : Real.sqrt d ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd_p)
      calc
        Real.sqrt θ * (n / Real.sqrt d) * (Real.sqrt θ * Real.sqrt d)
            = (Real.sqrt θ) ^ 2 * ((n / Real.sqrt d) * Real.sqrt d) := by ring
        _ = θ * n := by rw [Real.sq_sqrt hθ, div_mul_cancel₀ _ hsd_ne]
  rw [div_le_iff₀ hd_pos]
  rw [← hp2 hθ₀ hd₀, ← hp2 hθ₁ hd₁, ← hp2 hθ₂ hd₂,
    ← hq2 hθ₀ hd₀, ← hq2 hθ₁ hd₁, ← hq2 hθ₂ hd₂,
    ← hpq hθ₀ hd₀ hn₀, ← hpq hθ₁ hd₁ hn₁, ← hpq hθ₂ hd₂ hn₂]
  nlinarith [sq_nonneg (p θ₀ d₀ n₀ * q θ₁ d₁ - p θ₁ d₁ n₁ * q θ₀ d₀),
    sq_nonneg (p θ₀ d₀ n₀ * q θ₂ d₂ - p θ₂ d₂ n₂ * q θ₀ d₀),
    sq_nonneg (p θ₁ d₁ n₁ * q θ₂ d₂ - p θ₂ d₂ n₂ * q θ₁ d₁)]

/-- Global uniform upper bound on `ppw3dBartaPotential a₁ a₂ a₃ c₁ c₂ c₃` across all `y : Space3`. -/
lemma exists_upper_bound_ppw3dBartaPotential (a₁ a₂ a₃ c₁ c₂ c₃ : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : Space3, ppw3dBartaPotential a₁ a₂ a₃ c₁ c₂ c₃ y ≤ M := by
  let gW1 : ℝ → ℝ := fun s =>
    4 * abProfileDeriv3 s * (abProfile3 s + s * abProfileDeriv3 s)
  have hgW1_cont : Continuous gW1 :=
    (continuous_const.mul continuous_abProfileDeriv3).mul
      (continuous_abProfile3.add (continuous_id.mul continuous_abProfileDeriv3))
  obtain ⟨MW1, hMW1⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.exists_bound_of_continuousOn
    hgW1_cont.continuousOn
  let C1 : ℝ := max MW1 1
  have hC1_ge1 : 1 ≤ C1 := le_max_right _ _
  let Dsum : ℝ := |a₁ - 1| + |a₂ - 1| + |a₃ - 1|
  let Csum : ℝ := |c₁| + |c₂| + |c₃|
  let Δpos : ℝ := max ppwDelta3 0
  have hD_nn : 0 ≤ Dsum := by dsimp [Dsum]; positivity
  have hC_nn : 0 ≤ Csum := by dsimp [Csum]; positivity
  have hΔ_nn : 0 ≤ Δpos := le_max_right _ _
  refine ⟨Δpos + Dsum * C1 + Csum, by positivity, fun y => ?_⟩
  unfold ppw3dBartaPotential
  set t := normSq3 y
  have ht_nn : 0 ≤ t := normSq3_nonneg y
  have hy1_le : y.1 ^ 2 ≤ t := by dsimp [t, normSq3]; nlinarith [sq_nonneg y.2.1, sq_nonneg y.2.2]
  have hy2_le : y.2.1 ^ 2 ≤ t := by dsimp [t, normSq3]; nlinarith [sq_nonneg y.1, sq_nonneg y.2.2]
  have hy3_le : y.2.2 ^ 2 ≤ t := by dsimp [t, normSq3]; nlinarith [sq_nonneg y.1, sq_nonneg y.2.1]
  have hD_quad : |(a₁ - 1) * y.1 ^ 2 + (a₂ - 1) * y.2.1 ^ 2 + (a₃ - 1) * y.2.2 ^ 2| ≤ Dsum * t := by
    calc
      |(a₁ - 1) * y.1 ^ 2 + (a₂ - 1) * y.2.1 ^ 2 + (a₃ - 1) * y.2.2 ^ 2|
          ≤ |(a₁ - 1) * y.1 ^ 2| + |(a₂ - 1) * y.2.1 ^ 2| + |(a₃ - 1) * y.2.2 ^ 2| := by
            linarith [abs_add_le ((a₁ - 1) * y.1 ^ 2 + (a₂ - 1) * y.2.1 ^ 2) ((a₃ - 1) * y.2.2 ^ 2),
              abs_add_le ((a₁ - 1) * y.1 ^ 2) ((a₂ - 1) * y.2.1 ^ 2)]
      _ = |a₁ - 1| * y.1 ^ 2 + |a₂ - 1| * y.2.1 ^ 2 + |a₃ - 1| * y.2.2 ^ 2 := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg y.1),
              abs_of_nonneg (sq_nonneg y.2.1), abs_of_nonneg (sq_nonneg y.2.2)]
      _ ≤ Dsum * t := by
            dsimp [Dsum]
            nlinarith [abs_nonneg (a₁ - 1), abs_nonneg (a₂ - 1), abs_nonneg (a₃ - 1)]
  have hC_quad : |c₁ * y.1 ^ 2 + c₂ * y.2.1 ^ 2 + c₃ * y.2.2 ^ 2| ≤ Csum * t := by
    calc
      |c₁ * y.1 ^ 2 + c₂ * y.2.1 ^ 2 + c₃ * y.2.2 ^ 2|
          ≤ |c₁ * y.1 ^ 2| + |c₂ * y.2.1 ^ 2| + |c₃ * y.2.2 ^ 2| := by
            linarith [abs_add_le (c₁ * y.1 ^ 2 + c₂ * y.2.1 ^ 2) (c₃ * y.2.2 ^ 2),
              abs_add_le (c₁ * y.1 ^ 2) (c₂ * y.2.1 ^ 2)]
      _ = |c₁| * y.1 ^ 2 + |c₂| * y.2.1 ^ 2 + |c₃| * y.2.2 ^ 2 := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg y.1),
              abs_of_nonneg (sq_nonneg y.2.1), abs_of_nonneg (sq_nonneg y.2.2)]
      _ ≤ Csum * t := by
            dsimp [Csum]
            nlinarith [abs_nonneg c₁, abs_nonneg c₂, abs_nonneg c₃]
  by_cases ht1 : t < 1
  · simp only [ht1, ↓reduceIte]
    have htp2_le : t * (abProfile3 t) ^ 2 ≤ 1 := (abRadSq3_bounds ht_nn).2
    have htp2_nn : 0 ≤ t * (abProfile3 t) ^ 2 := (abRadSq3_bounds ht_nn).1
    have h1 : ppwDelta3 * (t * (abProfile3 t) ^ 2) ≤ Δpos := by
      have hle : ppwDelta3 ≤ Δpos := le_max_left _ _
      nlinarith
    have hgb : |gW1 t| ≤ C1 :=
      (Real.norm_eq_abs _ ▸ hMW1 t ⟨ht_nn, ht1.le⟩).trans (le_max_left _ _)
    have h2 : -gW1 t * ((a₁ - 1) * y.1 ^ 2 + (a₂ - 1) * y.2.1 ^ 2 + (a₃ - 1) * y.2.2 ^ 2) ≤
        Dsum * C1 := by
      calc
        -gW1 t * ((a₁ - 1) * y.1 ^ 2 + (a₂ - 1) * y.2.1 ^ 2 + (a₃ - 1) * y.2.2 ^ 2)
            ≤ |-gW1 t * ((a₁ - 1) * y.1 ^ 2 + (a₂ - 1) * y.2.1 ^ 2 + (a₃ - 1) * y.2.2 ^ 2)| :=
              le_abs_self _
        _ = |gW1 t| * |(a₁ - 1) * y.1 ^ 2 + (a₂ - 1) * y.2.1 ^ 2 + (a₃ - 1) * y.2.2 ^ 2| := by
              rw [abs_mul, abs_neg]
        _ ≤ C1 * (Dsum * 1) := by
              have hdt : Dsum * t ≤ Dsum * 1 := mul_le_mul_of_nonneg_left ht1.le hD_nn
              nlinarith [abs_nonneg (gW1 t), hD_quad, hdt]
        _ = Dsum * C1 := by ring
    have h3 : (abProfile3 t) ^ 2 * (c₁ * y.1 ^ 2 + c₂ * y.2.1 ^ 2 + c₃ * y.2.2 ^ 2) ≤ Csum := by
      calc
        (abProfile3 t) ^ 2 * (c₁ * y.1 ^ 2 + c₂ * y.2.1 ^ 2 + c₃ * y.2.2 ^ 2)
            ≤ (abProfile3 t) ^ 2 * |c₁ * y.1 ^ 2 + c₂ * y.2.1 ^ 2 + c₃ * y.2.2 ^ 2| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)
        _ ≤ (abProfile3 t) ^ 2 * (Csum * t) :=
              mul_le_mul_of_nonneg_left hC_quad (sq_nonneg _)
        _ = Csum * (t * (abProfile3 t) ^ 2) := by ring
        _ ≤ Csum := by nlinarith
    dsimp [gW1] at h2
    nlinarith [sq_nonneg (abProfile3 t), sq_nonneg (abProfile3 t + 2 * t * abProfileDeriv3 t)]
  · simp only [ht1, ↓reduceIte]
    have ht_ge1 : 1 ≤ t := not_lt.mp ht1
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_ge1
    have hinv_nn : 0 ≤ 1 / t := by positivity
    have hinv_le1 : 1 / t ≤ 1 := div_le_one_of_le₀ ht_ge1 ht_pos.le
    have h1 : ppwDelta3 ≤ Δpos := le_max_left _ _
    have h2 : ((a₁ - 1) * y.1 ^ 2 + (a₂ - 1) * y.2.1 ^ 2 + (a₃ - 1) * y.2.2 ^ 2) * (1 / t) ^ 2 ≤
        Dsum * C1 := by
      calc
        ((a₁ - 1) * y.1 ^ 2 + (a₂ - 1) * y.2.1 ^ 2 + (a₃ - 1) * y.2.2 ^ 2) * (1 / t) ^ 2
            ≤ |(a₁ - 1) * y.1 ^ 2 + (a₂ - 1) * y.2.1 ^ 2 + (a₃ - 1) * y.2.2 ^ 2| * (1 / t) ^ 2 :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
        _ ≤ (Dsum * t) * (1 / t) ^ 2 :=
              mul_le_mul_of_nonneg_right hD_quad (sq_nonneg _)
        _ = Dsum * (t * (1 / t)) * (1 / t) := by ring
        _ = Dsum * (1 / t) := by rw [mul_one_div_cancel ht_pos.ne', mul_one]
        _ ≤ Dsum * C1 := by nlinarith
    have h3 : (c₁ * y.1 ^ 2 + c₂ * y.2.1 ^ 2 + c₃ * y.2.2 ^ 2) * (1 / t) ≤ Csum := by
      calc
        (c₁ * y.1 ^ 2 + c₂ * y.2.1 ^ 2 + c₃ * y.2.2 ^ 2) * (1 / t)
            ≤ |c₁ * y.1 ^ 2 + c₂ * y.2.1 ^ 2 + c₃ * y.2.2 ^ 2| * (1 / t) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) hinv_nn
        _ ≤ (Csum * t) * (1 / t) := mul_le_mul_of_nonneg_right hC_quad hinv_nn
        _ = Csum := by rw [mul_assoc, mul_one_div_cancel ht_pos.ne', mul_one]
    linarith

/-- Synthesizes `AnisotropicBartaWitness3 R₁ R₂ R₃` automatically once the pointwise Barta deficit
is non-negative on `{y | 0 < w y}`. -/
def mkAnisotropicBartaWitness3 {R₁ R₂ R₃ a₁ a₂ a₃ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (c₁ c₂ c₃ : ℝ)
    (w w11 w22 w33 U1 U2 U3 dU1 dU2 dU3 : Space3 → ℝ)
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hR₃ : 0 < R₃)
    (contDiff_w : ContDiff ℝ 1 w)
    (w_nonneg : ∀ y, 0 ≤ w y)
    (w_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ y,
      |w y| ≤ B ∧ |(spaceGrad w y).1| ≤ B ∧ |(spaceGrad w y).2.1| ≤ B ∧ |(spaceGrad w y).2.2| ≤ B)
    (meas_w11 : AEStronglyMeasurable w11 volume)
    (meas_w22 : AEStronglyMeasurable w22 volume)
    (meas_w33 : AEStronglyMeasurable w33 volume)
    (w2_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ y, |w11 y| ≤ B ∧ |w22 y| ≤ B ∧ |w33 y| ≤ B)
    (deriv_w11 : ∀ y, y ∉ bartaSurfaceSet3 R₁ R₂ R₃ →
      HasDerivAt (fun s => (spaceGrad w (s, y.2.1, y.2.2)).1) (w11 y) y.1)
    (deriv_w22 : ∀ y, y ∉ bartaSurfaceSet3 R₁ R₂ R₃ →
      HasDerivAt (fun s => (spaceGrad w (y.1, s, y.2.2)).2.1) (w22 y) y.2.1)
    (deriv_w33 : ∀ y, y ∉ bartaSurfaceSet3 R₁ R₂ R₃ →
      HasDerivAt (fun s => (spaceGrad w (y.1, y.2.1, s)).2.2) (w33 y) y.2.2)
    (cont_U1 : Continuous U1)
    (cont_U2 : Continuous U2)
    (cont_U3 : Continuous U3)
    (U_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ y, |U1 y| ≤ B ∧ |U2 y| ≤ B ∧ |U3 y| ≤ B)
    (meas_dU1 : AEStronglyMeasurable dU1 volume)
    (meas_dU2 : AEStronglyMeasurable dU2 volume)
    (meas_dU3 : AEStronglyMeasurable dU3 volume)
    (dU_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ y, |dU1 y| ≤ B ∧ |dU2 y| ≤ B ∧ |dU3 y| ≤ B)
    (deriv_U1 : ∀ y, y ∉ bartaSurfaceSet3 R₁ R₂ R₃ →
      HasDerivAt (fun s => U1 (s, y.2.1, y.2.2)) (dU1 y) y.1)
    (deriv_U2 : ∀ y, y ∉ bartaSurfaceSet3 R₁ R₂ R₃ →
      HasDerivAt (fun s => U2 (y.1, s, y.2.2)) (dU2 y) y.2.1)
    (deriv_U3 : ∀ y, y ∉ bartaSurfaceSet3 R₁ R₂ R₃ →
      HasDerivAt (fun s => U3 (y.1, y.2.1, s)) (dU3 y) y.2.2)
    (U_zero_of_w_zero : ∀ y, w y = 0 → U1 y = 0 ∧ U2 y = 0 ∧ U3 y = 0)
    (hpt_pos : ∀ y : Space3, 0 < w y →
      0 ≤ ppw3dBartaPotential a₁ a₂ a₃ c₁ c₂ c₃ y -
        (Real.pi ^ 2 * w y +
          (1 / 2 : ℝ) * (a₁ * w11 y + a₂ * w22 y + a₃ * w33 y) +
          a₁ * (dU1 y + (U1 y) ^ 2 / w y) +
          a₂ * (dU2 y + (U2 y) ^ 2 / w y) +
          a₃ * (dU3 y + (U3 y) ^ 2 / w y))) :
    AnisotropicBartaWitness3 R₁ R₂ R₃ where
  w := w
  w11 := w11
  w22 := w22
  w33 := w33
  U1 := U1
  U2 := U2
  U3 := U3
  dU1 := dU1
  dU2 := dU2
  dU3 := dU3
  hR₁ := hR₁
  hR₂ := hR₂
  hR₃ := hR₃
  contDiff_w := contDiff_w
  w_nonneg := w_nonneg
  w_bdd := w_bdd
  meas_w11 := meas_w11
  meas_w22 := meas_w22
  meas_w33 := meas_w33
  w2_bdd := w2_bdd
  deriv_w11 := deriv_w11
  deriv_w22 := deriv_w22
  deriv_w33 := deriv_w33
  cont_U1 := cont_U1
  cont_U2 := cont_U2
  cont_U3 := cont_U3
  U_bdd := U_bdd
  meas_dU1 := meas_dU1
  meas_dU2 := meas_dU2
  meas_dU3 := meas_dU3
  dU_bdd := dU_bdd
  deriv_U1 := deriv_U1
  deriv_U2 := deriv_U2
  deriv_U3 := deriv_U3
  U_zero_of_w_zero := U_zero_of_w_zero
  quot_bdd := by
    obtain ⟨Mpot, hMpot0, hMpot⟩ := exists_upper_bound_ppw3dBartaPotential a₁ a₂ a₃ c₁ c₂ c₃
    obtain ⟨Bw2, hBw20, hw2⟩ := w2_bdd
    obtain ⟨BdU, hBdU0, hdU⟩ := dU_bdd
    let amin : ℝ := min a₁ (min a₂ a₃)
    have hamin : 0 < amin := lt_min ha₁ (lt_min ha₂ ha₃)
    let N : ℝ := Mpot + (a₁ + a₂ + a₃) * (Bw2 + BdU)
    have hN_nn : 0 ≤ N := by dsimp [N]; positivity
    refine ⟨N / amin, div_nonneg hN_nn hamin.le, fun y => ?_⟩
    rcases eq_or_lt_of_le (w_nonneg y) with hw0 | hw_pos
    · rw [← hw0, div_zero, div_zero, div_zero]
      exact ⟨div_nonneg hN_nn hamin.le, div_nonneg hN_nn hamin.le, div_nonneg hN_nn hamin.le⟩
    · have hpt := hpt_pos y hw_pos
      have hq1_nn : 0 ≤ (U1 y) ^ 2 / w y := div_nonneg (sq_nonneg _) hw_pos.le
      have hq2_nn : 0 ≤ (U2 y) ^ 2 / w y := div_nonneg (sq_nonneg _) hw_pos.le
      have hq3_nn : 0 ≤ (U3 y) ^ 2 / w y := div_nonneg (sq_nonneg _) hw_pos.le
      have hpw_nn : 0 ≤ Real.pi ^ 2 * w y := mul_nonneg (sq_nonneg _) hw_pos.le
      have hpot := hMpot y
      have hw11_le := (abs_le.mp (hw2 y).1).1
      have hw22_le := (abs_le.mp (hw2 y).2.1).1
      have hw33_le := (abs_le.mp (hw2 y).2.2).1
      have hd1_le := (abs_le.mp (hdU y).1).1
      have hd2_le := (abs_le.mp (hdU y).2.1).1
      have hd3_le := (abs_le.mp (hdU y).2.2).1
      have hsum_q :
          a₁ * ((U1 y) ^ 2 / w y) + a₂ * ((U2 y) ^ 2 / w y) + a₃ * ((U3 y) ^ 2 / w y) ≤ N := by
        dsimp [N]
        nlinarith
      have hle1 : amin ≤ a₁ := min_le_left _ _
      have hle2 : amin ≤ a₂ := (min_le_right _ _).trans (min_le_left _ _)
      have hle3 : amin ≤ a₃ := (min_le_right _ _).trans (min_le_right _ _)
      refine ⟨(le_div_iff₀ hamin).mpr (by nlinarith),
              (le_div_iff₀ hamin).mpr (by nlinarith),
              (le_div_iff₀ hamin).mpr (by nlinarith)⟩

/-- Modular 3D weight piece with `C¹` regularity and bounded piecewise second derivatives across
`bartaSurfaceSet3 R₁ R₂ R₃`. -/
structure WeightPiece3 (R₁ R₂ R₃ : ℝ) where
  w : Space3 → ℝ
  w11 : Space3 → ℝ
  w22 : Space3 → ℝ
  w33 : Space3 → ℝ
  contDiff_w : ContDiff ℝ 1 w
  w_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ y,
    |w y| ≤ B ∧ |(spaceGrad w y).1| ≤ B ∧ |(spaceGrad w y).2.1| ≤ B ∧ |(spaceGrad w y).2.2| ≤ B
  meas_w11 : AEStronglyMeasurable w11 volume
  meas_w22 : AEStronglyMeasurable w22 volume
  meas_w33 : AEStronglyMeasurable w33 volume
  w2_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ y, |w11 y| ≤ B ∧ |w22 y| ≤ B ∧ |w33 y| ≤ B
  deriv_w11 : ∀ y, y ∉ bartaSurfaceSet3 R₁ R₂ R₃ →
    HasDerivAt (fun s => (spaceGrad w (s, y.2.1, y.2.2)).1) (w11 y) y.1
  deriv_w22 : ∀ y, y ∉ bartaSurfaceSet3 R₁ R₂ R₃ →
    HasDerivAt (fun s => (spaceGrad w (y.1, s, y.2.2)).2.1) (w22 y) y.2.1
  deriv_w33 : ∀ y, y ∉ bartaSurfaceSet3 R₁ R₂ R₃ →
    HasDerivAt (fun s => (spaceGrad w (y.1, y.2.1, s)).2.2) (w33 y) y.2.2

namespace WeightPiece3

private lemma spaceGrad_add3 {f g : Space3 → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (y : Space3) :
    spaceGrad (fun p => f p + g p) y = add3 (spaceGrad f y) (spaceGrad g y) := by
  have hdf := hf.differentiable one_ne_zero y
  have hdg := hg.differentiable one_ne_zero y
  unfold spaceGrad add3
  change (fderiv ℝ (f + g) y (1, 0, 0), fderiv ℝ (f + g) y (0, 1, 0),
          fderiv ℝ (f + g) y (0, 0, 1)) = _
  rw [fderiv_add hdf hdg]
  rfl

private lemma spaceGrad_smul3 {f : Space3 → ℝ} (c : ℝ) (hf : ContDiff ℝ 1 f) (y : Space3) :
    spaceGrad (fun p => c * f p) y = smul3 c (spaceGrad f y) := by
  have hdf := hf.differentiable one_ne_zero y
  unfold spaceGrad smul3
  change (fderiv ℝ (c • f) y (1, 0, 0), fderiv ℝ (c • f) y (0, 1, 0),
          fderiv ℝ (c • f) y (0, 0, 1)) = _
  rw [fderiv_const_smul hdf]
  rfl

def add {R₁ R₂ R₃ : ℝ} (P Q : WeightPiece3 R₁ R₂ R₃) : WeightPiece3 R₁ R₂ R₃ where
  w y := P.w y + Q.w y
  w11 y := P.w11 y + Q.w11 y
  w22 y := P.w22 y + Q.w22 y
  w33 y := P.w33 y + Q.w33 y
  contDiff_w := P.contDiff_w.add Q.contDiff_w
  w_bdd := by
    rcases P.w_bdd with ⟨BP, hBP, hbP⟩
    rcases Q.w_bdd with ⟨BQ, hBQ, hbQ⟩
    refine ⟨BP + BQ, add_nonneg hBP hBQ, fun y => ?_⟩
    rw [spaceGrad_add3 P.contDiff_w Q.contDiff_w y]
    dsimp [add3]
    exact ⟨(abs_add_le _ _).trans (add_le_add (hbP y).1 (hbQ y).1),
      (abs_add_le _ _).trans (add_le_add (hbP y).2.1 (hbQ y).2.1),
      (abs_add_le _ _).trans (add_le_add (hbP y).2.2.1 (hbQ y).2.2.1),
      (abs_add_le _ _).trans (add_le_add (hbP y).2.2.2 (hbQ y).2.2.2)⟩
  meas_w11 := P.meas_w11.add Q.meas_w11
  meas_w22 := P.meas_w22.add Q.meas_w22
  meas_w33 := P.meas_w33.add Q.meas_w33
  w2_bdd := by
    rcases P.w2_bdd with ⟨BP, hBP, hbP⟩
    rcases Q.w2_bdd with ⟨BQ, hBQ, hbQ⟩
    exact ⟨BP + BQ, add_nonneg hBP hBQ, fun y =>
      ⟨(abs_add_le _ _).trans (add_le_add (hbP y).1 (hbQ y).1),
       (abs_add_le _ _).trans (add_le_add (hbP y).2.1 (hbQ y).2.1),
       (abs_add_le _ _).trans (add_le_add (hbP y).2.2 (hbQ y).2.2)⟩⟩
  deriv_w11 y hy := by
    have heq : (fun s => (spaceGrad (fun p => P.w p + Q.w p) (s, y.2.1, y.2.2)).1) =
        fun s => (spaceGrad P.w (s, y.2.1, y.2.2)).1 + (spaceGrad Q.w (s, y.2.1, y.2.2)).1 := by
      ext s; rw [spaceGrad_add3 P.contDiff_w Q.contDiff_w]; rfl
    rw [heq]; exact (P.deriv_w11 y hy).add (Q.deriv_w11 y hy)
  deriv_w22 y hy := by
    have heq : (fun s => (spaceGrad (fun p => P.w p + Q.w p) (y.1, s, y.2.2)).2.1) =
        fun s => (spaceGrad P.w (y.1, s, y.2.2)).2.1 + (spaceGrad Q.w (y.1, s, y.2.2)).2.1 := by
      ext s; rw [spaceGrad_add3 P.contDiff_w Q.contDiff_w]; rfl
    rw [heq]; exact (P.deriv_w22 y hy).add (Q.deriv_w22 y hy)
  deriv_w33 y hy := by
    have heq : (fun s => (spaceGrad (fun p => P.w p + Q.w p) (y.1, y.2.1, s)).2.2) =
        fun s => (spaceGrad P.w (y.1, y.2.1, s)).2.2 + (spaceGrad Q.w (y.1, y.2.1, s)).2.2 := by
      ext s; rw [spaceGrad_add3 P.contDiff_w Q.contDiff_w]; rfl
    rw [heq]; exact (P.deriv_w33 y hy).add (Q.deriv_w33 y hy)

def smul {R₁ R₂ R₃ : ℝ} (c : ℝ) (P : WeightPiece3 R₁ R₂ R₃) : WeightPiece3 R₁ R₂ R₃ where
  w y := c * P.w y
  w11 y := c * P.w11 y
  w22 y := c * P.w22 y
  w33 y := c * P.w33 y
  contDiff_w := contDiff_const.mul P.contDiff_w
  w_bdd := by
    rcases P.w_bdd with ⟨B, hB, hb⟩
    refine ⟨|c| * B, mul_nonneg (abs_nonneg c) hB, fun y => ?_⟩
    rw [spaceGrad_smul3 c P.contDiff_w y]
    dsimp [smul3]
    rw [abs_mul, abs_mul, abs_mul, abs_mul]
    exact ⟨mul_le_mul_of_nonneg_left (hb y).1 (abs_nonneg c),
      mul_le_mul_of_nonneg_left (hb y).2.1 (abs_nonneg c),
      mul_le_mul_of_nonneg_left (hb y).2.2.1 (abs_nonneg c),
      mul_le_mul_of_nonneg_left (hb y).2.2.2 (abs_nonneg c)⟩
  meas_w11 := P.meas_w11.const_mul c
  meas_w22 := P.meas_w22.const_mul c
  meas_w33 := P.meas_w33.const_mul c
  w2_bdd := by
    rcases P.w2_bdd with ⟨B, hB, hb⟩
    refine ⟨|c| * B, mul_nonneg (abs_nonneg c) hB, fun y => ?_⟩
    rw [abs_mul, abs_mul, abs_mul]
    exact ⟨mul_le_mul_of_nonneg_left (hb y).1 (abs_nonneg c),
      mul_le_mul_of_nonneg_left (hb y).2.1 (abs_nonneg c),
      mul_le_mul_of_nonneg_left (hb y).2.2 (abs_nonneg c)⟩
  deriv_w11 y hy := by
    have heq : (fun s => (spaceGrad (fun p => c * P.w p) (s, y.2.1, y.2.2)).1) =
        fun s => c * (spaceGrad P.w (s, y.2.1, y.2.2)).1 := by
      ext s; rw [spaceGrad_smul3 c P.contDiff_w]; rfl
    rw [heq]; exact (P.deriv_w11 y hy).const_mul c
  deriv_w22 y hy := by
    have heq : (fun s => (spaceGrad (fun p => c * P.w p) (y.1, s, y.2.2)).2.1) =
        fun s => c * (spaceGrad P.w (y.1, s, y.2.2)).2.1 := by
      ext s; rw [spaceGrad_smul3 c P.contDiff_w]; rfl
    rw [heq]; exact (P.deriv_w22 y hy).const_mul c
  deriv_w33 y hy := by
    have heq : (fun s => (spaceGrad (fun p => c * P.w p) (y.1, y.2.1, s)).2.2) =
        fun s => c * (spaceGrad P.w (y.1, y.2.1, s)).2.2 := by
      ext s; rw [spaceGrad_smul3 c P.contDiff_w]; rfl
    rw [heq]; exact (P.deriv_w33 y hy).const_mul c

end WeightPiece3

/-- Modular 3D drift/flux piece along axis `k ∈ {0, 1, 2}` across `bartaSurfaceSet3 R₁ R₂ R₃`. -/
structure DriftPiece3 (k : Fin 3) (R₁ R₂ R₃ : ℝ) where
  U : Space3 → ℝ
  dU : Space3 → ℝ
  cont_U : Continuous U
  U_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ y, |U y| ≤ B
  meas_dU : AEStronglyMeasurable dU volume
  dU_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ y, |dU y| ≤ B
  deriv_U : ∀ y, y ∉ bartaSurfaceSet3 R₁ R₂ R₃ →
    match k.val with
    | 0 => HasDerivAt (fun s => U (s, y.2.1, y.2.2)) (dU y) y.1
    | 1 => HasDerivAt (fun s => U (y.1, s, y.2.2)) (dU y) y.2.1
    | _ => HasDerivAt (fun s => U (y.1, y.2.1, s)) (dU y) y.2.2

namespace DriftPiece3

def zero (k : Fin 3) (R₁ R₂ R₃ : ℝ) : DriftPiece3 k R₁ R₂ R₃ where
  U _ := 0
  dU _ := 0
  cont_U := continuous_const
  U_bdd := ⟨0, le_rfl, fun _ => by simp⟩
  meas_dU := aestronglyMeasurable_const
  dU_bdd := ⟨0, le_rfl, fun _ => by simp⟩
  deriv_U y _ := by
    fin_cases k
    · exact hasDerivAt_const y.1 0
    · exact hasDerivAt_const y.2.1 0
    · exact hasDerivAt_const y.2.2 0

def add {k : Fin 3} {R₁ R₂ R₃ : ℝ} (P Q : DriftPiece3 k R₁ R₂ R₃) :
    DriftPiece3 k R₁ R₂ R₃ where
  U y := P.U y + Q.U y
  dU y := P.dU y + Q.dU y
  cont_U := P.cont_U.add Q.cont_U
  U_bdd := by
    rcases P.U_bdd with ⟨BP, hBP, hbP⟩
    rcases Q.U_bdd with ⟨BQ, hBQ, hbQ⟩
    exact ⟨BP + BQ, add_nonneg hBP hBQ,
      fun y => (abs_add_le _ _).trans (add_le_add (hbP y) (hbQ y))⟩
  meas_dU := P.meas_dU.add Q.meas_dU
  dU_bdd := by
    rcases P.dU_bdd with ⟨BP, hBP, hbP⟩
    rcases Q.dU_bdd with ⟨BQ, hBQ, hbQ⟩
    exact ⟨BP + BQ, add_nonneg hBP hBQ,
      fun y => (abs_add_le _ _).trans (add_le_add (hbP y) (hbQ y))⟩
  deriv_U y hy := by
    have hP := P.deriv_U y hy
    have hQ := Q.deriv_U y hy
    fin_cases k <;> exact hP.add hQ

def smul {k : Fin 3} {R₁ R₂ R₃ : ℝ} (c : ℝ) (P : DriftPiece3 k R₁ R₂ R₃) :
    DriftPiece3 k R₁ R₂ R₃ where
  U y := c * P.U y
  dU y := c * P.dU y
  cont_U := continuous_const.mul P.cont_U
  U_bdd := by
    rcases P.U_bdd with ⟨B, hB, hb⟩
    refine ⟨|c| * B, mul_nonneg (abs_nonneg c) hB, fun y => ?_⟩
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb y) (abs_nonneg c)
  meas_dU := P.meas_dU.const_mul c
  dU_bdd := by
    rcases P.dU_bdd with ⟨B, hB, hb⟩
    refine ⟨|c| * B, mul_nonneg (abs_nonneg c) hB, fun y => ?_⟩
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb y) (abs_nonneg c)
  deriv_U y hy := by
    have hP := P.deriv_U y hy
    fin_cases k <;> exact hP.const_mul c

end DriftPiece3

/-- Builds `AnisotropicBartaWitness3 R₁ R₂ R₃` directly from one `WeightPiece3` and three
`DriftPiece3`s (`k = 0, 1, 2`). -/
def mkWitness3OfPieces {R₁ R₂ R₃ a₁ a₂ a₃ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (c₁ c₂ c₃ : ℝ)
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hR₃ : 0 < R₃)
    (WP : WeightPiece3 R₁ R₂ R₃)
    (DP1 : DriftPiece3 0 R₁ R₂ R₃)
    (DP2 : DriftPiece3 1 R₁ R₂ R₃)
    (DP3 : DriftPiece3 2 R₁ R₂ R₃)
    (hw_nn : ∀ y, 0 ≤ WP.w y)
    (hU0 : ∀ y, WP.w y = 0 → DP1.U y = 0 ∧ DP2.U y = 0 ∧ DP3.U y = 0)
    (hpt_pos : ∀ y : Space3, 0 < WP.w y →
      0 ≤ ppw3dBartaPotential a₁ a₂ a₃ c₁ c₂ c₃ y -
        (Real.pi ^ 2 * WP.w y +
          (1 / 2 : ℝ) * (a₁ * WP.w11 y + a₂ * WP.w22 y + a₃ * WP.w33 y) +
          a₁ * (DP1.dU y + (DP1.U y) ^ 2 / WP.w y) +
          a₂ * (DP2.dU y + (DP2.U y) ^ 2 / WP.w y) +
          a₃ * (DP3.dU y + (DP3.U y) ^ 2 / WP.w y))) :
    AnisotropicBartaWitness3 R₁ R₂ R₃ :=
  mkAnisotropicBartaWitness3 ha₁ ha₂ ha₃ c₁ c₂ c₃
    WP.w WP.w11 WP.w22 WP.w33 DP1.U DP2.U DP3.U DP1.dU DP2.dU DP3.dU
    hR₁ hR₂ hR₃ WP.contDiff_w hw_nn WP.w_bdd WP.meas_w11 WP.meas_w22 WP.meas_w33 WP.w2_bdd
    WP.deriv_w11 WP.deriv_w22 WP.deriv_w33 DP1.cont_U DP2.cont_U DP3.cont_U
    (by
      rcases DP1.U_bdd with ⟨B1, hB1, hb1⟩
      rcases DP2.U_bdd with ⟨B2, hB2, hb2⟩
      rcases DP3.U_bdd with ⟨B3, hB3, hb3⟩
      exact ⟨B1 + B2 + B3, by positivity, fun y =>
        ⟨(hb1 y).trans (by linarith), (hb2 y).trans (by linarith), (hb3 y).trans (by linarith)⟩⟩)
    DP1.meas_dU DP2.meas_dU DP3.meas_dU
    (by
      rcases DP1.dU_bdd with ⟨B1, hB1, hb1⟩
      rcases DP2.dU_bdd with ⟨B2, hB2, hb2⟩
      rcases DP3.dU_bdd with ⟨B3, hB3, hb3⟩
      exact ⟨B1 + B2 + B3, by positivity, fun y =>
        ⟨(hb1 y).trans (by linarith), (hb2 y).trans (by linarith), (hb3 y).trans (by linarith)⟩⟩)
    (fun y hy => DP1.deriv_U y hy)
    (fun y hy => DP2.deriv_U y hy)
    (fun y hy => DP3.deriv_U y hy)
    hU0 hpt_pos

end

end TruthMines.PPWEigenvalueSumConjecture3D
