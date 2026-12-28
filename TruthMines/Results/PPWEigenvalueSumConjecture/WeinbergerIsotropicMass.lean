module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.UniformSpace.HeineCantor
public import TruthMines.Results.PPWEigenvalueSumConjecture.RayleighRitzAndIsotropicMass
public import TruthMines.Results.PPWEigenvalueSumConjecture.BesselQuotientCalculus

/-!
# Weinberger Centering, Topological Isotropic-Mass Existence, and $SO(2)$ Diagonalization

For an arbitrary bounded open planar set `Ω ⊂ ℝ²` and weak Dirichlet spectrum
`S : DirichletFirst3Spectrum Ω` (`0 < λ₁ ≤ λ₂ ≤ λ₃`, including disconnected domains where
`λ₁ = λ₂` and `u₁` may vanish on components), this module proves the existence of a
scale-normalized, centered, isotropic-mass Ashbaugh–Benguria trial pair in $x$-coordinates
diagonalized to principal anisotropy parameter `h ∈ [0, 1)`:

1. **2D Lebesgue Measure Zero of 1D Lines (`volume_line_eq_zero`)**: Any nondegenerate line
   `{x ∈ ℝ² : c₁ x₁ + c₂ x₂ = c₀}` (`(c₁, c₂) ≠ (0, 0)`) has 2D Lebesgue measure zero;
   consequently, any continuous nonnegative function vanishing only along a line has strictly
   positive `u₁²`-weighted integral without assuming `u₁ > 0` on `Ω`.
2. **Trace-2 Matrix Disk Parameterization (`diskMatB`)**: Explicit continuous symmetric square
   roots `B(z)` on the closed unit disk `z₁² + z₂² ≤ 1` satisfying
   `B(z)² = ((1 - z₁, z₂), (z₂, 1 + z₁))` and `det B(z) = √(1 - z₁² - z₂²) > 0` on `|z| < 1`.
3. **Weinberger Center Map (`weinbergerCenter`)**: Uniform coercivity, strict monotonicity of the
   directional moment along lines, uniqueness, first-order centering
   `∫ F(σ B(z) x - b(z)) u₁(x)² dx = 0`, and continuity of `z ↦ b(z)` on `|z| < 1`.
4. **2D Winding-Number Zero Theorem & Boundary Outwardness (`exists_zero_of_radial_outward`)**:
   Elementary `Complex.arg` telescoping winding-number proof on a single combined homotopy
   `[0, 2] × [0, 2π] → ℂ \ {0}`, paired with subsequence compactness as `|z| → 1⁻`, yielding
   `z_*` with `|z_*| < 1` and isotropic `u₁²`-weighted covariance.
5. **Trig-Free $SO(2)$ Diagonalization (`exists_diagonalized_isotropic_abTrial`)**: Explicit
   orthogonal rotation `Q_* ∈ SO(2)` setting `T_* = Q_* B(z_*)` with
   `T_* T_*ᵀ = diag(1 - h, 1 + h)` (`h = |z_*| ∈ [0, 1)`), preserving all five centered
   isotropic-mass conditions directly in `x`-coordinates.
-/


@[expose] public section

set_option autoImplicit false

open scoped BigOperators Topology Real
open Filter MeasureTheory Set ContinuousLinearMap
open TruthMines.DirichletEigenvalueRatioBounds

namespace TruthMines.PPWEigenvalueSumConjecture

noncomputable section

private lemma continuous_comp1 {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] {F : β → γ} {f : α → β} (hF : Continuous F) (hf : Continuous f) :
    Continuous (fun a => F (f a)) :=
  hF.comp hf

private lemma continuous_comp2 {α β γ δ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] [TopologicalSpace δ] {F : β → γ → δ} {f : α → β} {g : α → γ}
    (hF : Continuous (fun p : β × γ => F p.1 p.2)) (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun a => F (f a) (g a)) :=
  hF.comp (hf.prodMk hg)

private lemma continuousOn_comp2 {α β γ δ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] [TopologicalSpace δ] {s : Set α} {F : β → γ → δ} {f : α → β} {g : α → γ}
    (hF : Continuous (fun p : β × γ => F p.1 p.2)) (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun a => F (f a) (g a)) s :=
  hF.comp_continuousOn (hf.prodMk hg)

private lemma tendsto_comp1 {α β γ : Type*} [TopologicalSpace β] [TopologicalSpace γ]
    {l : Filter α} {F : β → γ} {f : α → β} {b₀ : β}
    (hF : Continuous F) (hf : Tendsto f l (𝓝 b₀)) :
    Tendsto (fun a => F (f a)) l (𝓝 (F b₀)) :=
  (hF.tendsto b₀).comp hf

private lemma tendsto_comp2 {α β γ δ : Type*} [TopologicalSpace β] [TopologicalSpace γ]
    [TopologicalSpace δ] {l : Filter α} {F : β → γ → δ} {f : α → β} {g : α → γ}
    {b₀ : β} {c₀ : γ} (hF : Continuous (fun p : β × γ => F p.1 p.2))
    (hf : Tendsto f l (𝓝 b₀)) (hg : Tendsto g l (𝓝 c₀)) :
    Tendsto (fun a => F (f a) (g a)) l (𝓝 (F b₀ c₀)) :=
  (hF.tendsto (b₀, c₀)).comp (hf.prodMk_nhds hg)

private lemma hasDerivAt_comp_pair {F : Plane → ℝ} {f g : ℝ → ℝ} {t f' g' : ℝ}
    {L : Plane →L[ℝ] ℝ} (hF : HasFDerivAt F L (f t, g t))
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => F (f s, g s)) (L (f', g')) t :=
  hF.comp_hasDerivAt t (hf.prodMk hg)

/-! ### 1. 2D Lebesgue measure zero of 1D lines and `u₁²`-weighted strict positivity -/

/-- Any nondegenerate line `{x ∈ ℝ² : c₁ x₁ + c₂ x₂ = c₀}` has 2D Lebesgue measure zero. -/
theorem volume_line_eq_zero {c₁ c₂ c₀ : ℝ} (hc : c₁ ≠ 0 ∨ c₂ ≠ 0) :
    volume {x : Plane | c₁ * x.1 + c₂ * x.2 = c₀} = 0 := by
  let L : Set Plane := {x : Plane | c₁ * x.1 + c₂ * x.2 = c₀}
  have hmeas : MeasurableSet L :=
    (isClosed_eq
      ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))
      continuous_const).measurableSet
  change (volume.prod volume) L = 0
  by_cases hc₂ : c₂ = 0
  · have hc₁ : c₁ ≠ 0 := hc.resolve_right (not_not.mpr hc₂)
    rw [Measure.prod_apply_symm hmeas]
    have hsec : ∀ x₂ : ℝ, volume ((fun x₁ : ℝ => (x₁, x₂)) ⁻¹' L) = 0 := by
      intro x₂
      have hsub : (fun x₁ : ℝ => (x₁, x₂)) ⁻¹' L ⊆ {c₀ / c₁} := by
        intro x₁ hx₁
        change c₁ * x₁ + c₂ * x₂ = c₀ at hx₁
        rw [hc₂, zero_mul, add_zero] at hx₁
        rw [mem_singleton_iff]
        apply mul_right_cancel₀ hc₁
        rw [div_mul_cancel₀ _ hc₁]
        linarith
      exact nonpos_iff_eq_zero.mp ((measure_mono hsub).trans (by simp))
    simp [hsec]
  · rw [Measure.prod_apply hmeas]
    have hsec : ∀ x₁ : ℝ, volume (Prod.mk x₁ ⁻¹' L) = 0 := by
      intro x₁
      have hsub : Prod.mk x₁ ⁻¹' L ⊆ {(c₀ - c₁ * x₁) / c₂} := by
        intro x₂ hx₂
        change c₁ * x₁ + c₂ * x₂ = c₀ at hx₂
        rw [mem_singleton_iff]
        apply mul_right_cancel₀ hc₂
        rw [div_mul_cancel₀ _ hc₂]
        linarith
      exact nonpos_iff_eq_zero.mp ((measure_mono hsub).trans (by simp))
    simp [hsec]

/-- Any continuous function `g : Plane → ℝ` defines an integrable `g · u₁²` against `S.u1²` on a
bounded domain `Ω`. -/
lemma integrable_cont_mul_u1Sq {Ω : Set Plane} (S : DirichletFirst3Spectrum Ω)
    {g : Plane → ℝ} (hg : Continuous g) :
    Integrable (fun x : Plane => g x * (S.u1 x) ^ 2) := by
  obtain ⟨R, hR⟩ := S.isBounded_domain.subset_closedBall (0 : Plane)
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_closedBall (0 : Plane) R).bddAbove_image hg.abs.continuousOn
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

/-- Without assuming `u₁ > 0` on `Ω` (so disconnected domains with `λ₁ = λ₂` are covered), any
continuous nonnegative `g : Plane → ℝ` whose zero locus lies in a single nondegenerate line has
strictly positive `u₁²`-weighted integral. -/
theorem integral_pos_of_cont_nonneg_zero_on_line {Ω : Set Plane} (S : DirichletFirst3Spectrum Ω)
    {g : Plane → ℝ} (hg_cont : Continuous g) (hg_nn : ∀ x, 0 ≤ g x)
    {c₁ c₂ c₀ : ℝ} (hc : c₁ ≠ 0 ∨ c₂ ≠ 0)
    (hzero : ∀ x, g x = 0 → c₁ * x.1 + c₂ * x.2 = c₀) :
    0 < ∫ x : Plane, g x * (S.u1 x) ^ 2 := by
  have hint : Integrable (fun x : Plane => g x * (S.u1 x) ^ 2) :=
    integrable_cont_mul_u1Sq S hg_cont
  have hnn : 0 ≤ ∫ x : Plane, g x * (S.u1 x) ^ 2 :=
    integral_nonneg (fun x => mul_nonneg (hg_nn x) (sq_nonneg _))
  refine lt_of_le_of_ne hnn (fun h0 => ?_)
  have hae_prod : (fun x : Plane => g x * (S.u1 x) ^ 2) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => mul_nonneg (hg_nn x) (sq_nonneg _)) hint).mp h0.symm
  have hline_zero : volume {x : Plane | c₁ * x.1 + c₂ * x.2 = c₀} = 0 :=
    volume_line_eq_zero hc
  have hae_not_line : ∀ᵐ x : Plane ∂volume, ¬ (c₁ * x.1 + c₂ * x.2 = c₀) := by
    rw [ae_iff]
    simpa [Classical.not_not] using hline_zero
  have hae_u1 : (fun x : Plane => (S.u1 x) ^ 2) =ᵐ[volume] 0 := by
    filter_upwards [hae_prod, hae_not_line] with x hxprod hxline
    change g x * (S.u1 x) ^ 2 = 0 at hxprod
    rcases mul_eq_zero.mp hxprod with hgx | hu1x
    · exact False.elim (hxline (hzero x hgx))
    · exact hu1x
  have hu1_int : ∫ x : Plane, (S.u1 x) ^ 2 = 0 := by
    rw [integral_congr_ae hae_u1]
    simp
  linarith [S.norm_sq_u1, hu1_int]

/-! ### 2. Explicit $2 \times 2$ matrices, disk parameterization `diskMatB`, and `abVec` bounds -/

/-- Lightweight $2 \times 2$ real matrix record for planar linear transformations. -/
@[ext]
structure Mat2 where
  m11 : ℝ
  m12 : ℝ
  m21 : ℝ
  m22 : ℝ

namespace Mat2

def act (M : Mat2) (x : Plane) : Plane :=
  (M.m11 * x.1 + M.m12 * x.2, M.m21 * x.1 + M.m22 * x.2)

def mul (A B : Mat2) : Mat2 :=
  { m11 := A.m11 * B.m11 + A.m12 * B.m21
    m12 := A.m11 * B.m12 + A.m12 * B.m22
    m21 := A.m21 * B.m11 + A.m22 * B.m21
    m22 := A.m21 * B.m12 + A.m22 * B.m22 }

def transpose (M : Mat2) : Mat2 :=
  { m11 := M.m11, m12 := M.m21, m21 := M.m12, m22 := M.m22 }

def det (M : Mat2) : ℝ :=
  M.m11 * M.m22 - M.m12 * M.m21

lemma mul_act (A B : Mat2) (x : Plane) :
    (A.mul B).act x = A.act (B.act x) := by
  ext <;> dsimp [mul, act] <;> ring

end Mat2

/-- Pointwise bound `|F(y)|² ≤ γ²` on `ℝ²` (hence `|F₁(y)| ≤ γ` and `|F₂(y)| ≤ γ` globally). -/
lemma abVec_normSq_le (y : Plane) :
    (abVec y).1 ^ 2 + (abVec y).2 ^ 2 ≤ abLimitGamma ^ 2 := by
  have hb := (abRadSq_bounds (by positivity : 0 ≤ y.1 ^ 2 + y.2 ^ 2)).2
  unfold abRadSq at hb
  have hγ2 : 0 < abLimitGamma ^ 2 := sq_pos_of_pos abLimitGamma_pos
  rw [div_le_one hγ2] at hb
  have heq : (abVec y).1 ^ 2 + (abVec y).2 ^ 2 =
      (y.1 ^ 2 + y.2 ^ 2) * (abProfile (y.1 ^ 2 + y.2 ^ 2)) ^ 2 := by
    unfold abVec; ring
  rwa [heq]

lemma abs_abVec_fst_le (y : Plane) : |(abVec y).1| ≤ abLimitGamma := by
  have h := abVec_normSq_le y
  have h1 : (abVec y).1 ^ 2 ≤ abLimitGamma ^ 2 := by nlinarith [sq_nonneg (abVec y).2]
  exact (abs_le.mpr (abs_le_of_sq_le_sq' h1 abLimitGamma_pos.le))

lemma abs_abVec_snd_le (y : Plane) : |(abVec y).2| ≤ abLimitGamma := by
  have h := abVec_normSq_le y
  have h2 : (abVec y).2 ^ 2 ≤ abLimitGamma ^ 2 := by nlinarith [sq_nonneg (abVec y).1]
  exact (abs_le.mpr (abs_le_of_sq_le_sq' h2 abLimitGamma_pos.le))

/-- Orthogonal equivariance `F(Q y) = Q F(y)` for every $Q \in O(2)$ (`Qᵀ Q = I₂`). -/
lemma abVec_orth_equivariant (Q : Mat2)
    (h11 : Q.m11 ^ 2 + Q.m21 ^ 2 = 1)
    (h22 : Q.m12 ^ 2 + Q.m22 ^ 2 = 1)
    (h12 : Q.m11 * Q.m12 + Q.m21 * Q.m22 = 0)
    (y : Plane) :
    abVec (Q.act y) = Q.act (abVec y) := by
  have hnorm : (Q.act y).1 ^ 2 + (Q.act y).2 ^ 2 = y.1 ^ 2 + y.2 ^ 2 := by
    dsimp [Mat2.act]
    calc
      (Q.m11 * y.1 + Q.m12 * y.2) ^ 2 + (Q.m21 * y.1 + Q.m22 * y.2) ^ 2
        = (Q.m11 ^ 2 + Q.m21 ^ 2) * y.1 ^ 2 +
            2 * (Q.m11 * Q.m12 + Q.m21 * Q.m22) * y.1 * y.2 +
            (Q.m12 ^ 2 + Q.m22 ^ 2) * y.2 ^ 2 := by ring
      _ = y.1 ^ 2 + y.2 ^ 2 := by rw [h11, h12, h22]; ring
  unfold abVec
  rw [hnorm]
  ext <;> dsimp [Mat2.act] <;> ring

/-- Clamped radical `δ(z) = √(max 0 (1 - |z|²))`, continuous on all of `ℝ²`. -/
def diskDelta (z : Plane) : ℝ :=
  Real.sqrt (max 0 (1 - (z.1 ^ 2 + z.2 ^ 2)))

/-- Trace denominator `τ(z) = √(2 + 2 δ(z)) ≥ √2 > 0`, continuous on all of `ℝ²`. -/
def diskTau (z : Plane) : ℝ :=
  Real.sqrt (2 + 2 * diskDelta z)

lemma diskTau_pos (z : Plane) : 0 < diskTau z := by
  unfold diskTau diskDelta
  exact Real.sqrt_pos.mpr (by positivity)

/-- Explicit continuous symmetric square root `B(z)` of `A(z) = ((1 - z₁, z₂), (z₂, 1 + z₁))`
for `|z| ≤ 1`. -/
def diskMatB (z : Plane) : Mat2 :=
  { m11 := (1 + diskDelta z - z.1) / diskTau z
    m12 := z.2 / diskTau z
    m21 := z.2 / diskTau z
    m22 := (1 + diskDelta z + z.1) / diskTau z }

lemma continuous_diskDelta : Continuous diskDelta :=
  Real.continuous_sqrt.comp
    (continuous_const.max (continuous_const.sub ((continuous_fst.pow 2).add (continuous_snd.pow 2))))

lemma continuous_diskTau : Continuous diskTau :=
  Real.continuous_sqrt.comp (continuous_const.add (continuous_const.mul continuous_diskDelta))

lemma continuous_diskMatB_act : Continuous (fun p : Plane × Plane => (diskMatB p.1).act p.2) := by
  have hne : ∀ p : Plane × Plane, diskTau p.1 ≠ 0 := fun p => ne_of_gt (diskTau_pos p.1)
  have hc_tau : Continuous (fun p : Plane × Plane => diskTau p.1) :=
    continuous_diskTau.comp continuous_fst
  have hc_del : Continuous (fun p : Plane × Plane => diskDelta p.1) :=
    continuous_diskDelta.comp continuous_fst
  have hm11 : Continuous (fun p : Plane × Plane => (diskMatB p.1).m11) :=
    (((continuous_const.add hc_del).sub (continuous_fst.comp continuous_fst)).div hc_tau hne)
  have hm12 : Continuous (fun p : Plane × Plane => (diskMatB p.1).m12) :=
    ((continuous_snd.comp continuous_fst).div hc_tau hne)
  have hm22 : Continuous (fun p : Plane × Plane => (diskMatB p.1).m22) :=
    (((continuous_const.add hc_del).add (continuous_fst.comp continuous_fst)).div hc_tau hne)
  exact Continuous.prodMk
    ((hm11.mul (continuous_fst.comp continuous_snd)).add
      (hm12.mul (continuous_snd.comp continuous_snd)))
    ((hm12.mul (continuous_fst.comp continuous_snd)).add
      (hm22.mul (continuous_snd.comp continuous_snd)))

lemma diskDelta_sq_of_le_one {z : Plane} (hz : z.1 ^ 2 + z.2 ^ 2 ≤ 1) :
    (diskDelta z) ^ 2 = 1 - (z.1 ^ 2 + z.2 ^ 2) := by
  unfold diskDelta
  rw [max_eq_right (by linarith), Real.sq_sqrt (by linarith)]

lemma diskTau_sq (z : Plane) : (diskTau z) ^ 2 = 2 + 2 * diskDelta z := by
  unfold diskTau diskDelta
  exact Real.sq_sqrt (by positivity)

theorem diskMatB_sq_eq {z : Plane} (hz : z.1 ^ 2 + z.2 ^ 2 ≤ 1) :
    (diskMatB z).mul (diskMatB z) =
      { m11 := 1 - z.1, m12 := z.2, m21 := z.2, m22 := 1 + z.1 } := by
  have hτ : diskTau z ≠ 0 := ne_of_gt (diskTau_pos z)
  have hτ2 := diskTau_sq z
  have hδ2 := diskDelta_sq_of_le_one hz
  dsimp [diskMatB, Mat2.mul]
  congr 1
  · field_simp [hτ]; rw [hτ2]; linear_combination hδ2
  · field_simp [hτ]; rw [hτ2]; ring
  · field_simp [hτ]; rw [hτ2]; ring
  · field_simp [hτ]; rw [hτ2]; linear_combination hδ2

theorem diskMatB_det {z : Plane} (hz : z.1 ^ 2 + z.2 ^ 2 ≤ 1) :
    (diskMatB z).det = diskDelta z := by
  have hτ : diskTau z ≠ 0 := ne_of_gt (diskTau_pos z)
  have hτ2 := diskTau_sq z
  have hδ2 := diskDelta_sq_of_le_one hz
  dsimp [diskMatB, Mat2.det]
  field_simp [hτ]
  rw [hτ2]
  linear_combination -hδ2

lemma diskMatB_det_pos {z : Plane} (hz : z.1 ^ 2 + z.2 ^ 2 < 1) :
    0 < (diskMatB z).det := by
  rw [diskMatB_det hz.le]
  unfold diskDelta
  rw [max_eq_right (by linarith)]
  exact Real.sqrt_pos.mpr (by linarith)

lemma diskMatB_act_normSq_eq {z : Plane} (hz : z.1 ^ 2 + z.2 ^ 2 ≤ 1) (x : Plane) :
    ((diskMatB z).act x).1 ^ 2 + ((diskMatB z).act x).2 ^ 2 =
      (1 - z.1) * x.1 ^ 2 + 2 * z.2 * x.1 * x.2 + (1 + z.1) * x.2 ^ 2 := by
  have hsq := diskMatB_sq_eq hz
  have hm11 : ((diskMatB z).mul (diskMatB z)).m11 = 1 - z.1 := congrArg Mat2.m11 hsq
  have hm12 : ((diskMatB z).mul (diskMatB z)).m12 = z.2 := congrArg Mat2.m12 hsq
  have hm22 : ((diskMatB z).mul (diskMatB z)).m22 = 1 + z.1 := congrArg Mat2.m22 hsq
  dsimp [Mat2.mul, diskMatB] at hm11 hm12 hm22
  dsimp [Mat2.act, diskMatB]
  linear_combination x.1 ^ 2 * hm11 + 2 * x.1 * x.2 * hm12 + x.2 ^ 2 * hm22

lemma diskMatB_act_normSq_le {z : Plane} (hz : z.1 ^ 2 + z.2 ^ 2 ≤ 1) (x : Plane) :
    ((diskMatB z).act x).1 ^ 2 + ((diskMatB z).act x).2 ^ 2 ≤
      2 * (x.1 ^ 2 + x.2 ^ 2) := by
  rw [diskMatB_act_normSq_eq hz x]
  have hdisc : 0 ≤ (1 + z.1) * (1 - z.1) - z.2 ^ 2 := by linarith
  have hz1 : -1 ≤ z.1 ∧ z.1 ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg z.2]
  by_cases ha : 1 + z.1 = 0
  · have hz1_eq : z.1 = -1 := by linarith
    have hz2_eq : z.2 = 0 := by nlinarith [sq_nonneg z.2]
    rw [hz1_eq, hz2_eq]
    nlinarith [sq_nonneg x.1, sq_nonneg x.2]
  · have ha_pos : 0 < 1 + z.1 := lt_of_le_of_ne (by linarith) (Ne.symm ha)
    have hquad :
        0 ≤ (1 + z.1) * ((1 + z.1) * x.1 ^ 2 - 2 * z.2 * x.1 * x.2 + (1 - z.1) * x.2 ^ 2) := by
      calc
        0 ≤ ((1 + z.1) * x.1 - z.2 * x.2) ^ 2 + ((1 + z.1) * (1 - z.1) - z.2 ^ 2) * x.2 ^ 2 :=
          add_nonneg (sq_nonneg _) (mul_nonneg hdisc (sq_nonneg _))
        _ = (1 + z.1) * ((1 + z.1) * x.1 ^ 2 - 2 * z.2 * x.1 * x.2 + (1 - z.1) * x.2 ^ 2) := by
          ring
    have hnn := nonneg_of_mul_nonneg_right hquad ha_pos
    linarith

/-! ### 3. Weinberger Centering Functional, Existence, Uniqueness, and Continuity -/

/-- Scale factor `σ(S) = √λ₁ / j_{0,1} > 0`. -/
def ppwScale {Ω : Set Plane} (S : DirichletFirst3Spectrum Ω) : ℝ :=
  Real.sqrt S.lam1 / firstZeroBesselJ0

lemma ppwScale_pos {Ω : Set Plane} (S : DirichletFirst3Spectrum Ω) : 0 < ppwScale S :=
  div_pos (Real.sqrt_pos.mpr S.lam1_pos) firstZeroBesselJ0_mem_and_bounds.1

lemma ppwScale_sq {Ω : Set Plane} (S : DirichletFirst3Spectrum Ω) :
    (ppwScale S) ^ 2 = S.lam1 / firstZeroBesselJ0 ^ 2 := by
  unfold ppwScale
  rw [div_pow, Real.sq_sqrt S.lam1_pos.le]

/-- Rescaled shifted trial coordinate `y(z, b; x) = σ B(z) x - b`. -/
def trialCoord {Ω : Set Plane} (S : DirichletFirst3Spectrum Ω) (z b x : Plane) : Plane :=
  let bx := (diskMatB z).act (ppwScale S * x.1, ppwScale S * x.2)
  (bx.1 - b.1, bx.2 - b.2)

lemma continuous_trialCoord {Ω : Set Plane} (S : DirichletFirst3Spectrum Ω) :
    Continuous (fun p : (Plane × Plane) × Plane => trialCoord S p.1.1 p.1.2 p.2) := by
  have hsc : Continuous (fun p : (Plane × Plane) × Plane =>
      (p.1.1, (ppwScale S * p.2.1, ppwScale S * p.2.2))) :=
    Continuous.prodMk (continuous_fst.comp continuous_fst)
      (Continuous.prodMk (continuous_const.mul (continuous_fst.comp continuous_snd))
        (continuous_const.mul (continuous_snd.comp continuous_snd)))
  have hbx := continuous_diskMatB_act.comp hsc
  exact Continuous.prodMk
    ((continuous_fst.comp hbx).sub (continuous_fst.comp (continuous_snd.comp continuous_fst)))
    ((continuous_snd.comp hbx).sub (continuous_snd.comp (continuous_snd.comp continuous_fst)))

lemma continuous_trialCoord_x {Ω : Set Plane} (S : DirichletFirst3Spectrum Ω) (z b : Plane) :
    Continuous (fun x : Plane => trialCoord S z b x) := by
  dsimp [trialCoord, Mat2.act]
  exact Continuous.prodMk
    (((continuous_const.mul (continuous_const.mul continuous_fst)).add
      (continuous_const.mul (continuous_const.mul continuous_snd))).sub continuous_const)
    (((continuous_const.mul (continuous_const.mul continuous_fst)).add
      (continuous_const.mul (continuous_const.mul continuous_snd))).sub continuous_const)

lemma continuous_abVec_fst_trialCoord {Ω : Set Plane} (S : DirichletFirst3Spectrum Ω) (z b : Plane) :
    Continuous (fun x : Plane => (abVec (trialCoord S z b x)).1) :=
  contDiff_abVec_fst.continuous.comp (continuous_trialCoord_x S z b)

lemma continuous_abVec_snd_trialCoord {Ω : Set Plane} (S : DirichletFirst3Spectrum Ω) (z b : Plane) :
    Continuous (fun x : Plane => (abVec (trialCoord S z b x)).2) :=
  contDiff_abVec_snd.continuous.comp (continuous_trialCoord_x S z b)

/-- Weinberger potential energy `W(z, b) = ∫ Φ_AB(σ B(z) x - b) u₁(x)² dx`. -/
def weinbergerEnergy {Ω : Set Plane} (S : DirichletFirst3Spectrum Ω) (z b : Plane) : ℝ :=
  ∫ x : Plane, abPotential (trialCoord S z b x) * (S.u1 x) ^ 2

lemma continuous_abPotential : Continuous abPotential := by
  have hc1 : ContDiff ℝ 1 abPotential := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun y => (hasFDerivAt_abPotential y).differentiableAt, ?_⟩
    have hfd : fderiv ℝ abPotential = fun y =>
        (abVec y).1 • fst ℝ ℝ ℝ + (abVec y).2 • snd ℝ ℝ ℝ :=
      funext (fun y => (hasFDerivAt_abPotential y).fderiv)
    rw [hfd]
    exact (contDiff_abVec_fst.continuous.smul continuous_const).add
      (contDiff_abVec_snd.continuous.smul continuous_const)
  exact hc1.continuous

lemma continuous_abPotential_trialCoord {Ω : Set Plane} (S : DirichletFirst3Spectrum Ω) (z b : Plane) :
    Continuous (fun x : Plane => abPotential (trialCoord S z b x)) :=
  continuous_abPotential.comp (continuous_trialCoord_x S z b)

lemma abs_abPotential_sub_le (y₁ y₂ : Plane) :
    |abPotential y₁ - abPotential y₂| ≤
      abLimitGamma * (|y₁.1 - y₂.1| + |y₁.2 - y₂.2|) := by
  let g : ℝ → ℝ := fun t =>
    abPotential (y₂.1 + t * (y₁.1 - y₂.1), y₂.2 + t * (y₁.2 - y₂.2))
  let g' : ℝ → ℝ := fun t =>
    let yt : Plane := (y₂.1 + t * (y₁.1 - y₂.1), y₂.2 + t * (y₁.2 - y₂.2))
    (abVec yt).1 * (y₁.1 - y₂.1) + (abVec yt).2 * (y₁.2 - y₂.2)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := by
    intro t
    have hc1 : HasDerivAt (fun s : ℝ => y₂.1 + s * (y₁.1 - y₂.1)) (y₁.1 - y₂.1) t := by
      simpa using ((hasDerivAt_id t).mul_const (y₁.1 - y₂.1)).const_add y₂.1
    have hc2 : HasDerivAt (fun s : ℝ => y₂.2 + s * (y₁.2 - y₂.2)) (y₁.2 - y₂.2) t := by
      simpa using ((hasDerivAt_id t).mul_const (y₁.2 - y₂.2)).const_add y₂.2
    have hcomp := ((hasFDerivAt_abPotential
      (y₂.1 + t * (y₁.1 - y₂.1), y₂.2 + t * (y₁.2 - y₂.2))).comp t
      (hc1.hasFDerivAt.prodMk hc2.hasFDerivAt)).hasDerivAt
    refine hcomp.congr_deriv ?_
    simp [g', smul_eq_mul]
  have hftc : g 1 - g 0 = ∫ t in (0 : ℝ)..1, g' t := by
    symm
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hg_deriv t) ?_
    have hyt : Continuous (fun t : ℝ => (y₂.1 + t * (y₁.1 - y₂.1), y₂.2 + t * (y₁.2 - y₂.2))) :=
      Continuous.prodMk (continuous_const.add (continuous_id.mul continuous_const))
        (continuous_const.add (continuous_id.mul continuous_const))
    have hcg' : Continuous g' :=
      ((contDiff_abVec_fst.continuous.comp hyt).mul continuous_const).add
        ((contDiff_abVec_snd.continuous.comp hyt).mul continuous_const)
    exact hcg'.intervalIntegrable 0 1
  have hg10 : g 1 - g 0 = abPotential y₁ - abPotential y₂ := by
    dsimp [g]; ring_nf
  rw [← hg10, hftc]
  have hbound : ∀ t ∈ Ioc (0 : ℝ) 1,
      ‖g' t‖ ≤ abLimitGamma * (|y₁.1 - y₂.1| + |y₁.2 - y₂.2|) := by
    intro t _
    rw [Real.norm_eq_abs]
    dsimp only [g']
    calc
      |(abVec _).1 * (y₁.1 - y₂.1) + (abVec _).2 * (y₁.2 - y₂.2)|
        ≤ |(abVec _).1| * |y₁.1 - y₂.1| + |(abVec _).2| * |y₁.2 - y₂.2| := by
          simpa [abs_mul] using abs_add_le
            ((abVec (y₂.1 + t * (y₁.1 - y₂.1), y₂.2 + t * (y₁.2 - y₂.2))).1 * (y₁.1 - y₂.1))
            ((abVec (y₂.1 + t * (y₁.1 - y₂.1), y₂.2 + t * (y₁.2 - y₂.2))).2 * (y₁.2 - y₂.2))
      _ ≤ abLimitGamma * |y₁.1 - y₂.1| + abLimitGamma * |y₁.2 - y₂.2| :=
          add_le_add
            (mul_le_mul_of_nonneg_right (abs_abVec_fst_le _) (abs_nonneg _))
            (mul_le_mul_of_nonneg_right (abs_abVec_snd_le _) (abs_nonneg _))
      _ = abLimitGamma * (|y₁.1 - y₂.1| + |y₁.2 - y₂.2|) := by ring
  have huIoc : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖g' t‖ ≤ abLimitGamma * (|y₁.1 - y₂.1| + |y₁.2 - y₂.2|) := by
    rw [Set.uIoc_of_le zero_le_one]
    exact hbound
  simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const huIoc

lemma continuous_weinbergerEnergy {Ω : Set Plane} (S : DirichletFirst3Spectrum Ω) :
    Continuous (fun p : Plane × Plane => weinbergerEnergy S p.1 p.2) := by
  rw [continuous_iff_seqContinuous]
  intro u p hup
  obtain ⟨R, hR⟩ := S.isBounded_domain.subset_closedBall (0 : Plane)
  obtain ⟨Ru, hRu⟩ :=
    (Metric.isBounded_range_of_tendsto u hup).subset_closedBall (0 : Plane × Plane)
  let K : Set ((Plane × Plane) × Plane) :=
    Metric.closedBall (0 : Plane × Plane) (max Ru ‖p‖) ×ˢ Metric.closedBall (0 : Plane) R
  have hK : IsCompact K :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hcont_pot : Continuous (fun q : (Plane × Plane) × Plane =>
      abPotential (trialCoord S q.1.1 q.1.2 q.2)) :=
    continuous_abPotential.comp (continuous_trialCoord S)
  obtain ⟨M₀, hM₀⟩ := hK.bddAbove_image hcont_pot.abs.continuousOn
  let M : ℝ := max M₀ 0
  refine tendsto_integral_of_dominated_convergence (fun x => M * (S.u1 x) ^ 2)
    (fun n => (((continuous_abPotential_trialCoord S (u n).1 (u n).2)).aestronglyMeasurable.mul
      (S.memH1_u1.aestronglyMeasurable_val.pow 2)))
    (S.memH1_u1.integrable_sq.const_mul M)
    (fun n => ae_of_all _ (fun x => ?_))
    (ae_of_all _ (fun x => ?_))
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (S.u1 x))]
    by_cases hx : x ∈ Ω
    · have hun : u n ∈ Metric.closedBall (0 : Plane × Plane) (max Ru ‖p‖) :=
        Metric.closedBall_subset_closedBall (le_max_left _ _) (hRu ⟨n, rfl⟩)
      have hle : |abPotential (trialCoord S (u n).1 (u n).2 x)| ≤ M :=
        (hM₀ ⟨(u n, x), ⟨hun, hR hx⟩, rfl⟩).trans (le_max_left _ _)
      exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
    · rw [(S.memH1_u1.zero_outside x hx).1]; simp
  · exact ((continuous_abPotential.comp
      ((continuous_trialCoord S).comp (Continuous.prodMk continuous_id (continuous_const : Continuous (fun _ : Plane × Plane => x))))).tendsto p
      |>.comp hup).mul_const ((S.u1 x) ^ 2)

/-- Uniform coercivity radius `Bmax > 0` independent of `z` on the closed unit disk `|z| ≤ 1`. -/
lemma exists_uniform_weinberger_radius {Ω : Set Plane} (S : DirichletFirst3Spectrum Ω) :
    ∃ Bmax : ℝ, 0 < Bmax ∧ ∀ z : Plane, z.1 ^ 2 + z.2 ^ 2 ≤ 1 →
      ∀ b : Plane, Bmax ^ 2 < b.1 ^ 2 + b.2 ^ 2 →
        weinbergerEnergy S z (0, 0) < weinbergerEnergy S z b := by
  obtain ⟨R, hR⟩ := S.isBounded_domain.subset_closedBall (0 : Plane)
  let Rpos : ℝ := max R 1
  have hRpos : 0 < Rpos := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  let L : ℝ := 2 * ppwScale S * Rpos
  have hL_pos : 0 < L := mul_pos (mul_pos two_pos (ppwScale_pos S)) hRpos
  have hbx_le : ∀ z : Plane, z.1 ^ 2 + z.2 ^ 2 ≤ 1 → ∀ x ∈ Ω,
      Real.sqrt (((diskMatB z).act (ppwScale S * x.1, ppwScale S * x.2)).1 ^ 2 +
        ((diskMatB z).act (ppwScale S * x.1, ppwScale S * x.2)).2 ^ 2) ≤ L := by
    intro z hz x hx
    have hxball : x ∈ Metric.closedBall (0 : Plane) R := hR hx
    rw [Metric.mem_closedBall, Prod.dist_eq] at hxball
    simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, Real.dist_eq] at hxball
    have hx1 : |x.1| ≤ Rpos := ((le_max_left _ _).trans hxball).trans (le_max_left R 1)
    have hx2 : |x.2| ≤ Rpos := ((le_max_right _ _).trans hxball).trans (le_max_left R 1)
    have hxsq : x.1 ^ 2 + x.2 ^ 2 ≤ 2 * Rpos ^ 2 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) hx1 2
      have h2 := pow_le_pow_left₀ (abs_nonneg _) hx2 2
      rw [sq_abs] at h1 h2
      linarith
    have hact := diskMatB_act_normSq_le hz (ppwScale S * x.1, ppwScale S * x.2)
    have hle : ((diskMatB z).act (ppwScale S * x.1, ppwScale S * x.2)).1 ^ 2 +
        ((diskMatB z).act (ppwScale S * x.1, ppwScale S * x.2)).2 ^ 2 ≤ L ^ 2 := by
      dsimp only [L]
      calc
        ((diskMatB z).act (ppwScale S * x.1, ppwScale S * x.2)).1 ^ 2 +
            ((diskMatB z).act (ppwScale S * x.1, ppwScale S * x.2)).2 ^ 2
          ≤ 2 * ((ppwScale S * x.1) ^ 2 + (ppwScale S * x.2) ^ 2) := hact
        _ = 2 * (ppwScale S) ^ 2 * (x.1 ^ 2 + x.2 ^ 2) := by ring
        _ ≤ 2 * (ppwScale S) ^ 2 * (2 * Rpos ^ 2) :=
            mul_le_mul_of_nonneg_left hxsq (by positivity)
        _ = (2 * ppwScale S * Rpos) ^ 2 := by ring
    rw [← Real.sqrt_sq hL_pos.le]
    exact Real.sqrt_le_sqrt hle
  have hpot0 : abPotential (0, 0) = 0 := by simp [abPotential]
  have hW0_le : ∀ z : Plane, z.1 ^ 2 + z.2 ^ 2 ≤ 1 →
      weinbergerEnergy S z (0, 0) ≤ 2 * abLimitGamma * L := by
    intro z hz
    have hpt : ∀ x : Plane,
        abPotential (trialCoord S z (0, 0) x) * (S.u1 x) ^ 2 ≤
          (2 * abLimitGamma * L) * (S.u1 x) ^ 2 := by
      intro x
      by_cases hx : x ∈ Ω
      · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        have hlip := abs_abPotential_sub_le (trialCoord S z (0, 0) x) (0, 0)
        rw [hpot0, sub_zero, sub_zero, sub_zero, abs_of_nonneg (abPotential_nonneg_and_coercive _).1]
          at hlip
        have hrad := hbx_le z hz x hx
        set u1 := ((diskMatB z).act (ppwScale S * x.1, ppwScale S * x.2)).1
        set u2 := ((diskMatB z).act (ppwScale S * x.1, ppwScale S * x.2)).2
        have hu1 : |u1| ≤ L := by
          have h1 : u1 ^ 2 ≤ u1 ^ 2 + u2 ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
          rw [← Real.sqrt_sq_eq_abs]
          exact (Real.sqrt_le_sqrt h1).trans hrad
        have hu2 : |u2| ≤ L := by
          have h2 : u2 ^ 2 ≤ u1 ^ 2 + u2 ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
          rw [← Real.sqrt_sq_eq_abs]
          exact (Real.sqrt_le_sqrt h2).trans hrad
        have htc : trialCoord S z (0, 0) x = (u1, u2) := by
          ext <;> simp [trialCoord, u1, u2]
        rw [htc] at hlip
        calc
          abPotential (trialCoord S z (0, 0) x) = abPotential (u1, u2) := by rw [htc]
          _ ≤ abLimitGamma * (|u1| + |u2|) := hlip
          _ ≤ abLimitGamma * (L + L) :=
              mul_le_mul_of_nonneg_left (add_le_add hu1 hu2) abLimitGamma_pos.le
          _ = 2 * abLimitGamma * L := by ring
      · rw [(S.memH1_u1.zero_outside x hx).1]; simp
    calc
      weinbergerEnergy S z (0, 0)
        ≤ ∫ x : Plane, (2 * abLimitGamma * L) * (S.u1 x) ^ 2 :=
          integral_mono (integrable_cont_mul_u1Sq S
            ((continuous_abPotential_trialCoord S z (0, 0))))
            (S.memH1_u1.integrable_sq.const_mul _) hpt
      _ = (2 * abLimitGamma * L) * ∫ x : Plane, (S.u1 x) ^ 2 := integral_const_mul _ _
      _ = 2 * abLimitGamma * L := by rw [S.norm_sq_u1, mul_one]
  refine ⟨3 * L + 2, by positivity, fun z hz b hb => ?_⟩
  have hbnorm : 3 * L + 2 < Real.sqrt (b.1 ^ 2 + b.2 ^ 2) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 3 * L + 2)]
    exact Real.sqrt_lt_sqrt (by positivity) hb
  have htri : ∀ y : Plane,
      Real.sqrt (b.1 ^ 2 + b.2 ^ 2) - Real.sqrt (y.1 ^ 2 + y.2 ^ 2) ≤
        Real.sqrt ((y.1 - b.1) ^ 2 + (y.2 - b.2) ^ 2) := by
    intro y
    set d := Real.sqrt ((y.1 - b.1) ^ 2 + (y.2 - b.2) ^ 2)
    set ny := Real.sqrt (y.1 ^ 2 + y.2 ^ 2)
    have hd_nn : 0 ≤ d := Real.sqrt_nonneg _
    have hny_nn : 0 ≤ ny := Real.sqrt_nonneg _
    suffices hb_le : Real.sqrt (b.1 ^ 2 + b.2 ^ 2) ≤ d + ny by linarith
    rw [← Real.sqrt_sq (add_nonneg hd_nn hny_nn)]
    apply Real.sqrt_le_sqrt
    have hd2 : d ^ 2 = (y.1 - b.1) ^ 2 + (y.2 - b.2) ^ 2 := Real.sq_sqrt (by positivity)
    have hny2 : ny ^ 2 = y.1 ^ 2 + y.2 ^ 2 := Real.sq_sqrt (by positivity)
    have hcs : ((y.1 - b.1) * y.1 + (y.2 - b.2) * y.2) ^ 2 ≤ (d * ny) ^ 2 := by
      rw [mul_pow, hd2, hny2]
      nlinarith [sq_nonneg ((y.1 - b.1) * y.2 - (y.2 - b.2) * y.1)]
    have hcs_root : -((y.1 - b.1) * y.1 + (y.2 - b.2) * y.2) ≤ d * ny := by
      have h1 := abs_le_of_sq_le_sq' hcs (mul_nonneg hd_nn hny_nn)
      linarith [h1.1]
    calc
      b.1 ^ 2 + b.2 ^ 2
        = ((y.1 - b.1) ^ 2 + (y.2 - b.2) ^ 2) + (y.1 ^ 2 + y.2 ^ 2) +
            2 * (-((y.1 - b.1) * y.1 + (y.2 - b.2) * y.2)) := by ring
      _ ≤ d ^ 2 + ny ^ 2 + 2 * (d * ny) := by rw [← hd2, ← hny2]; linarith
      _ = (d + ny) ^ 2 := by ring
  have hpt_lb : ∀ x : Plane,
      (abLimitGamma * (2 * L + 1)) * (S.u1 x) ^ 2 ≤
        abPotential (trialCoord S z b x) * (S.u1 x) ^ 2 := by
    intro x
    by_cases hx : x ∈ Ω
    · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have hco := (abPotential_nonneg_and_coercive (trialCoord S z b x)).2
      have hrad := hbx_le z hz x hx
      have ht := htri ((diskMatB z).act (ppwScale S * x.1, ppwScale S * x.2))
      have hge : 2 * L + 1 ≤
          Real.sqrt ((trialCoord S z b x).1 ^ 2 + (trialCoord S z b x).2 ^ 2) - 1 := by
        dsimp [trialCoord]; linarith
      exact (mul_le_mul_of_nonneg_left hge abLimitGamma_pos.le).trans hco
    · rw [(S.memH1_u1.zero_outside x hx).1]; simp
  have hWb_ge : abLimitGamma * (2 * L + 1) ≤ weinbergerEnergy S z b := by
    calc
      abLimitGamma * (2 * L + 1)
        = (abLimitGamma * (2 * L + 1)) * ∫ x : Plane, (S.u1 x) ^ 2 := by rw [S.norm_sq_u1, mul_one]
      _ = ∫ x : Plane, (abLimitGamma * (2 * L + 1)) * (S.u1 x) ^ 2 :=
          (integral_const_mul _ _).symm
      _ ≤ weinbergerEnergy S z b :=
          integral_mono (S.memH1_u1.integrable_sq.const_mul _)
            (integrable_cont_mul_u1Sq S
              ((continuous_abPotential_trialCoord S z b)))
            hpt_lb
  have h0 := hW0_le z hz
  nlinarith [abLimitGamma_pos]

/-- Directional derivative of `b ↦ weinbergerEnergy S z b` along `w : Plane`. -/
lemma hasDerivAt_weinbergerEnergy_line {Ω : Set Plane} (S : DirichletFirst3Spectrum Ω)
    (z b w : Plane) :
    HasDerivAt (fun t : ℝ => weinbergerEnergy S z (b.1 + t * w.1, b.2 + t * w.2))
      (- ∫ x : Plane, euclidDot w (abVec (trialCoord S z b x)) * (S.u1 x) ^ 2) 0 := by
  let F : ℝ → Plane → ℝ := fun t x =>
    abPotential (trialCoord S z (b.1 + t * w.1, b.2 + t * w.2) x) * (S.u1 x) ^ 2
  let F' : ℝ → Plane → ℝ := fun t x =>
    (- euclidDot w (abVec (trialCoord S z (b.1 + t * w.1, b.2 + t * w.2) x))) * (S.u1 x) ^ 2
  let bnd : Plane → ℝ := fun x =>
    (abLimitGamma * (|w.1| + |w.2|)) * (S.u1 x) ^ 2
  have hcont_bt (t : ℝ) : Continuous (fun x : Plane =>
      trialCoord S z (b.1 + t * w.1, b.2 + t * w.2) x) :=
    continuous_trialCoord_x S z (b.1 + t * w.1, b.2 + t * w.2)
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (bound := bnd) (s := Metric.ball (0 : ℝ) 1)
    (Metric.ball_mem_nhds 0 zero_lt_one)
    (Eventually.of_forall (fun t =>
      ((continuous_abPotential.comp (hcont_bt t)).aestronglyMeasurable.mul
        (S.memH1_u1.aestronglyMeasurable_val.pow 2))))
    (by
      have heq : F 0 = fun x => abPotential (trialCoord S z b x) * (S.u1 x) ^ 2 := by
        ext x; simp [F]
      rw [heq]
      exact integrable_cont_mul_u1Sq S ((continuous_abPotential_trialCoord S z b)))
    (by
      have heq : F' 0 = fun x => (- euclidDot w (abVec (trialCoord S z b x))) * (S.u1 x) ^ 2 := by
        ext x; simp [F']
      rw [heq]
      have hcd : Continuous (fun x : Plane => - euclidDot w (abVec (trialCoord S z b x))) := by
        dsimp [euclidDot]
        have hc0 := continuous_trialCoord_x S z b
        exact (((continuous_const.mul (contDiff_abVec_fst.continuous.comp hc0)).add
          (continuous_const.mul (contDiff_abVec_snd.continuous.comp hc0)))).neg
      exact hcd.aestronglyMeasurable.mul (S.memH1_u1.aestronglyMeasurable_val.pow 2))
    (ae_of_all _ (fun x t _ => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (S.u1 x))]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      dsimp only [euclidDot]
      rw [abs_neg]
      calc
        |w.1 * (abVec _).1 + w.2 * (abVec _).2|
          ≤ |w.1| * |(abVec _).1| + |w.2| * |(abVec _).2| := by
            simpa [abs_mul] using abs_add_le
              (w.1 * (abVec (trialCoord S z (b.1 + t * w.1, b.2 + t * w.2) x)).1)
              (w.2 * (abVec (trialCoord S z (b.1 + t * w.1, b.2 + t * w.2) x)).2)
        _ ≤ |w.1| * abLimitGamma + |w.2| * abLimitGamma :=
            add_le_add
              (mul_le_mul_of_nonneg_left (abs_abVec_fst_le _) (abs_nonneg _))
              (mul_le_mul_of_nonneg_left (abs_abVec_snd_le _) (abs_nonneg _))
        _ = abLimitGamma * (|w.1| + |w.2|) := by ring))
    (S.memH1_u1.integrable_sq.const_mul _)
    (ae_of_all _ (fun x t _ => by
      dsimp only [F, F']
      set bx := (diskMatB z).act (ppwScale S * x.1, ppwScale S * x.2)
      have hc1 : HasDerivAt (fun s : ℝ => bx.1 - (b.1 + s * w.1)) (-w.1) t := by
        simpa using (((hasDerivAt_id t).mul_const w.1).const_add b.1).const_sub bx.1
      have hc2 : HasDerivAt (fun s : ℝ => bx.2 - (b.2 + s * w.2)) (-w.2) t := by
        simpa using (((hasDerivAt_id t).mul_const w.2).const_add b.2).const_sub bx.2
      have hcomp := (((hasFDerivAt_abPotential
        (trialCoord S z (b.1 + t * w.1, b.2 + t * w.2) x)).comp t
        (hc1.hasFDerivAt.prodMk hc2.hasFDerivAt)).hasDerivAt).mul_const ((S.u1 x) ^ 2)
      refine hcomp.congr_deriv ?_
      simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', toSpanSingleton_apply,
        smul_eq_mul, euclidDot]
      ring))).2
  refine hres.congr_deriv ?_
  have heq : (∫ x : Plane, F' 0 x) =
      - ∫ x : Plane, euclidDot w (abVec (trialCoord S z b x)) * (S.u1 x) ^ 2 := by
    rw [← integral_neg]
    congr 1; ext x; simp [F']
  exact heq

/-- Any local or global minimizer `b` of `weinbergerEnergy S z` has zero `u₁²`-weighted moment
`∫ F(σ B(z) x - b) u₁(x)² dx = 0`. -/
lemma weinberger_moment_eq_zero_of_isMin {Ω : Set Plane} (S : DirichletFirst3Spectrum Ω)
    (z b : Plane) (hmin : ∀ b' : Plane, weinbergerEnergy S z b ≤ weinbergerEnergy S z b') :
    (∫ x : Plane, (abVec (trialCoord S z b x)).1 * (S.u1 x) ^ 2 = 0) ∧
    (∫ x : Plane, (abVec (trialCoord S z b x)).2 * (S.u1 x) ^ 2 = 0) := by
  have hdir : ∀ w : Plane,
      ∫ x : Plane, euclidDot w (abVec (trialCoord S z b x)) * (S.u1 x) ^ 2 = 0 := by
    intro w
    have hloc : IsLocalMin (fun t : ℝ => weinbergerEnergy S z (b.1 + t * w.1, b.2 + t * w.2)) 0 :=
      Eventually.of_forall (fun t => by simpa using hmin (b.1 + t * w.1, b.2 + t * w.2))
    have hd := (hasDerivAt_weinbergerEnergy_line S z b w)
    have h0 := hloc.hasDerivAt_eq_zero hd
    linarith
  refine ⟨?_, ?_⟩
  · simpa [euclidDot] using hdir (1, 0)
  · simpa [euclidDot] using hdir (0, 1)

private def abJacobianQuad (w y : Plane) : ℝ :=
  w.1 * euclidDot w (planeGrad (fun p => (abVec p).1) y) +
  w.2 * euclidDot w (planeGrad (fun p => (abVec p).2) y)

private lemma continuous_abJacobianQuad (w : Plane) : Continuous (abJacobianQuad w) := by
  unfold abJacobianQuad euclidDot
  exact (continuous_const.mul ((continuous_const.mul (continuous_planeGrad_fst contDiff_abVec_fst)).add
    (continuous_const.mul (continuous_planeGrad_snd contDiff_abVec_fst)))).add
    (continuous_const.mul ((continuous_const.mul (continuous_planeGrad_fst contDiff_abVec_snd)).add
    (continuous_const.mul (continuous_planeGrad_snd contDiff_abVec_snd))))

private lemma abJacobianQuad_nonneg (w y : Plane) :
    0 ≤ abJacobianQuad w y ∧ (abJacobianQuad w y = 0 → y.1 * w.2 - y.2 * w.1 = 0) :=
  abVec_jacobian_quad_nonneg y w

private lemma hasDerivAt_abVec_dot_line {Ω : Set Plane} (S : DirichletFirst3Spectrum Ω)
    (z b₁ w x : Plane) (t : ℝ) :
    let bt : ℝ → Plane := fun s => (b₁.1 + s * w.1, b₁.2 + s * w.2)
    HasDerivAt (fun s : ℝ => euclidDot w (abVec (trialCoord S z (bt s) x)) * (S.u1 x) ^ 2)
      ((-abJacobianQuad w (trialCoord S z (bt t) x)) * (S.u1 x) ^ 2) t := by
  intro bt
  have hc1 : HasDerivAt (fun s : ℝ =>
      ((diskMatB z).act (ppwScale S * x.1, ppwScale S * x.2)).1 - (b₁.1 + s * w.1)) (-w.1) t := by
    simpa using (((hasDerivAt_id t).mul_const w.1).const_add b₁.1).const_sub _
  have hc2 : HasDerivAt (fun s : ℝ =>
      ((diskMatB z).act (ppwScale S * x.1, ppwScale S * x.2)).2 - (b₁.2 + s * w.2)) (-w.2) t := by
    simpa using (((hasDerivAt_id t).mul_const w.2).const_add b₁.2).const_sub _
  have hdf1 : HasDerivAt (fun s : ℝ => (abVec (trialCoord S z (bt s) x)).1) _ t :=
    hasDerivAt_comp_pair (F := fun y => (abVec y).1)
      (contDiff_abVec_fst.differentiable one_ne_zero (trialCoord S z (bt t) x)).hasFDerivAt
      hc1 hc2
  have hdf2 : HasDerivAt (fun s : ℝ => (abVec (trialCoord S z (bt s) x)).2) _ t :=
    hasDerivAt_comp_pair (F := fun y => (abVec y).2)
      (contDiff_abVec_snd.differentiable one_ne_zero (trialCoord S z (bt t) x)).hasFDerivAt
      hc1 hc2
  have hcomb : HasDerivAt
      (fun s : ℝ => euclidDot w (abVec (trialCoord S z (bt s) x)) * (S.u1 x) ^ 2) _ t :=
    ((hdf1.const_mul w.1).add (hdf2.const_mul w.2)).mul_const ((S.u1 x) ^ 2)
  refine hcomb.congr_deriv ?_
  unfold abJacobianQuad euclidDot planeGrad
  have hlin1 : ∀ L : Plane →L[ℝ] ℝ,
      L (-w.1, -w.2) = -(w.1 * L (1, 0) + w.2 * L (0, 1)) := by
    intro L
    have hdecomp : (-w.1, -w.2) = (-w.1) • ((1 : ℝ), (0 : ℝ)) + (-w.2) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hdecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  rw [hlin1, hlin1]
  ring

attribute [irreducible] abJacobianQuad

/-- Strict monotonicity of the moment along `t ↦ b₁ + t (b₂ - b₁)` proves uniqueness of solutions
to `∫ F(σ B(z) x - b) u₁(x)² dx = 0` on the open disk `z.1² + z.2² < 1`. -/
theorem weinbergerCenter_unique_of_zero_moment {Ω : Set Plane} (S : DirichletFirst3Spectrum Ω)
    {z b₁ b₂ : Plane} (hz : z.1 ^ 2 + z.2 ^ 2 < 1)
    (hb₁ : (∫ x : Plane, (abVec (trialCoord S z b₁ x)).1 * (S.u1 x) ^ 2 = 0) ∧
           (∫ x : Plane, (abVec (trialCoord S z b₁ x)).2 * (S.u1 x) ^ 2 = 0))
    (hb₂ : (∫ x : Plane, (abVec (trialCoord S z b₂ x)).1 * (S.u1 x) ^ 2 = 0) ∧
           (∫ x : Plane, (abVec (trialCoord S z b₂ x)).2 * (S.u1 x) ^ 2 = 0)) :
    b₁ = b₂ := by
  by_contra hne
  let w : Plane := (b₂.1 - b₁.1, b₂.2 - b₁.2)
  have hw_ne : w.1 ≠ 0 ∨ w.2 ≠ 0 := by
    by_contra h0
    push Not at h0
    apply hne
    ext <;> dsimp [w] at h0 <;> linarith [h0.1, h0.2]
  let bt : ℝ → Plane := fun t => (b₁.1 + t * w.1, b₁.2 + t * w.2)
  let φ : ℝ → ℝ := fun t =>
    ∫ x : Plane, euclidDot w (abVec (trialCoord S z (bt t) x)) * (S.u1 x) ^ 2
  have hφ0 : φ 0 = 0 := by
    have hbt0 : bt 0 = b₁ := by ext <;> simp [bt]
    dsimp [φ]; rw [hbt0]
    have heq : (fun x : Plane => euclidDot w (abVec (trialCoord S z b₁ x)) * (S.u1 x) ^ 2) =
        fun x => w.1 * ((abVec (trialCoord S z b₁ x)).1 * (S.u1 x) ^ 2) +
                 w.2 * ((abVec (trialCoord S z b₁ x)).2 * (S.u1 x) ^ 2) := by
      ext x; dsimp [euclidDot]; ring
    rw [heq, integral_add
      ((integrable_cont_mul_u1Sq S (continuous_abVec_fst_trialCoord S z b₁)).const_mul w.1)
      ((integrable_cont_mul_u1Sq S (continuous_abVec_snd_trialCoord S z b₁)).const_mul w.2),
      integral_const_mul, integral_const_mul, hb₁.1, hb₁.2]
    ring
  have hφ1 : φ 1 = 0 := by
    have hbt1 : bt 1 = b₂ := by ext <;> dsimp [bt, w] <;> ring
    dsimp [φ]; rw [hbt1]
    have heq : (fun x : Plane => euclidDot w (abVec (trialCoord S z b₂ x)) * (S.u1 x) ^ 2) =
        fun x => w.1 * ((abVec (trialCoord S z b₂ x)).1 * (S.u1 x) ^ 2) +
                 w.2 * ((abVec (trialCoord S z b₂ x)).2 * (S.u1 x) ^ 2) := by
      ext x; dsimp [euclidDot]; ring
    rw [heq, integral_add
      ((integrable_cont_mul_u1Sq S (continuous_abVec_fst_trialCoord S z b₂)).const_mul w.1)
      ((integrable_cont_mul_u1Sq S (continuous_abVec_snd_trialCoord S z b₂)).const_mul w.2),
      integral_const_mul, integral_const_mul, hb₂.1, hb₂.2]
    ring
  obtain ⟨R, hR⟩ := S.isBounded_domain.subset_closedBall (0 : Plane)
  let K : Set (ℝ × Plane) := Metric.closedBall (0 : ℝ) 3 ×ˢ Metric.closedBall (0 : Plane) R
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hq_cont : Continuous (abJacobianQuad w) := continuous_abJacobianQuad w
  have hyt_cont : Continuous (fun p : ℝ × Plane => trialCoord S z (bt p.1) p.2) := by
    dsimp only [trialCoord, Mat2.act, bt]
    have hx1 : Continuous (fun p : ℝ × Plane => p.2.1) := continuous_fst.comp continuous_snd
    have hx2 : Continuous (fun p : ℝ × Plane => p.2.2) := continuous_snd.comp continuous_snd
    exact Continuous.prodMk
      ((((continuous_const.mul (continuous_const.mul hx1)).add
          (continuous_const.mul (continuous_const.mul hx2)))).sub
        (continuous_const.add (continuous_fst.mul continuous_const)))
      ((((continuous_const.mul (continuous_const.mul hx1)).add
          (continuous_const.mul (continuous_const.mul hx2)))).sub
        (continuous_const.add (continuous_fst.mul continuous_const)))
  obtain ⟨Mq₀, hMq₀⟩ := hK.bddAbove_image (continuous_comp1 hq_cont hyt_cont).abs.continuousOn
  let Mq : ℝ := max Mq₀ 0
  have hφ_deriv : ∀ t₀ ∈ Icc (0 : ℝ) 1,
      HasDerivAt φ (- ∫ x : Plane, abJacobianQuad w (trialCoord S z (bt t₀) x) * (S.u1 x) ^ 2) t₀ := by
    intro t₀ ht₀
    let G : ℝ → Plane → ℝ := fun t x =>
      euclidDot w (abVec (trialCoord S z (bt t) x)) * (S.u1 x) ^ 2
    let G' : ℝ → Plane → ℝ := fun t x =>
      (- abJacobianQuad w (trialCoord S z (bt t) x)) * (S.u1 x) ^ 2
    have hdot_cont (t : ℝ) : Continuous (fun x : Plane => euclidDot w (abVec (trialCoord S z (bt t) x))) :=
      continuous_comp1
        (F := fun y : Plane => euclidDot w (abVec y))
        (((continuous_const : Continuous (fun _ : Plane => w.1)).mul contDiff_abVec_fst.continuous).add
          ((continuous_const : Continuous (fun _ : Plane => w.2)).mul contDiff_abVec_snd.continuous))
        (continuous_trialCoord_x S z (bt t))
    have hq_t0 : Continuous (fun x : Plane => - abJacobianQuad w (trialCoord S z (bt t₀) x)) :=
      continuous_comp1 (F := fun y : Plane => - abJacobianQuad w y) hq_cont.neg
        (continuous_trialCoord_x S z (bt t₀))
    have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := G) (F' := G') (bound := fun x => Mq * (S.u1 x) ^ 2) (s := Metric.ball t₀ 1)
      (Metric.ball_mem_nhds t₀ zero_lt_one)
      (Eventually.of_forall (fun t => (integrable_cont_mul_u1Sq S (hdot_cont t)).aestronglyMeasurable))
      (integrable_cont_mul_u1Sq S (hdot_cont t₀))
      (integrable_cont_mul_u1Sq S hq_t0).aestronglyMeasurable
      (ae_of_all _ (fun x t ht => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (S.u1 x)), abs_neg]
        by_cases hx : x ∈ Ω
        · have ht_ball : t ∈ Metric.closedBall (0 : ℝ) 3 := by
            rw [Metric.mem_ball, Real.dist_eq] at ht
            rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
            have := abs_lt.mp ht
            rw [abs_le]
            constructor <;> linarith [ht₀.1, ht₀.2]
          have hle : |abJacobianQuad w (trialCoord S z (bt t) x)| ≤ Mq :=
            (hMq₀ ⟨(t, x), ⟨ht_ball, hR hx⟩, rfl⟩).trans (le_max_left _ _)
          exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
        · rw [(S.memH1_u1.zero_outside x hx).1]; simp))
      (S.memH1_u1.integrable_sq.const_mul Mq)
      (ae_of_all _ (fun x t _ => hasDerivAt_abVec_dot_line S z b₁ w x t))).2
    refine hres.congr_deriv ?_
    rw [← integral_neg]
    congr 1; ext x; simp [G']
  have hφ_deriv_neg : ∀ t₀ ∈ Icc (0 : ℝ) 1,
      - ∫ x : Plane, abJacobianQuad w (trialCoord S z (bt t₀) x) * (S.u1 x) ^ 2 < 0 := by
    intro t₀ _
    rw [neg_lt_zero]
    let B := diskMatB z
    have hdet : 0 < B.det := diskMatB_det_pos hz
    have hσ : 0 < ppwScale S := ppwScale_pos S
    let c₁ : ℝ := ppwScale S * (B.m11 * w.2 - B.m21 * w.1)
    let c₂ : ℝ := ppwScale S * (B.m12 * w.2 - B.m22 * w.1)
    let c₀ : ℝ := (bt t₀).1 * w.2 - (bt t₀).2 * w.1
    have hc_ne : c₁ ≠ 0 ∨ c₂ ≠ 0 := by
      by_contra h0
      push Not at h0
      have h1 : B.m11 * w.2 - B.m21 * w.1 = 0 :=
        (mul_eq_zero.mp h0.1).resolve_left (ne_of_gt hσ)
      have h2 : B.m12 * w.2 - B.m22 * w.1 = 0 :=
        (mul_eq_zero.mp h0.2).resolve_left (ne_of_gt hσ)
      have hw1 : B.det * w.1 = 0 := by dsimp [Mat2.det]; linear_combination B.m12 * h1 - B.m11 * h2
      have hw2 : B.det * w.2 = 0 := by dsimp [Mat2.det]; linear_combination B.m22 * h1 - B.m21 * h2
      have hw10 : w.1 = 0 := (mul_eq_zero.mp hw1).resolve_left (ne_of_gt hdet)
      have hw20 : w.2 = 0 := (mul_eq_zero.mp hw2).resolve_left (ne_of_gt hdet)
      exact hw_ne.elim (fun h => h hw10) (fun h => h hw20)
    refine integral_pos_of_cont_nonneg_zero_on_line S
      (continuous_comp1 hq_cont (continuous_trialCoord_x S z (bt t₀)))
      (fun x => (abJacobianQuad_nonneg w (trialCoord S z (bt t₀) x)).1)
      (c₁ := c₁) (c₂ := c₂) (c₀ := c₀) hc_ne (fun x hx0 => ?_)
    have hcol := (abJacobianQuad_nonneg w (trialCoord S z (bt t₀) x)).2 hx0
    dsimp [trialCoord, Mat2.act, c₁, c₂, c₀, B] at hcol ⊢
    linarith
  have hanti : StrictAntiOn φ (Icc 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) ?_ (fun t ht => ?_)
    · exact (fun t ht => (hφ_deriv t ht).continuousAt.continuousWithinAt)
    · rw [interior_Icc] at ht
      rw [(hφ_deriv t ⟨ht.1.le, ht.2.le⟩).deriv]
      exact hφ_deriv_neg t ⟨ht.1.le, ht.2.le⟩
  have hlt := hanti (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one
  linarith [hφ0, hφ1, hlt]

/-- Existence of a minimizer `b` of `weinbergerEnergy S z` on the closed coercivity disk for
every `z` with `z.1² + z.2² ≤ 1`. -/
lemma exists_weinberger_minimizer {Ω : Set Plane} (S : DirichletFirst3Spectrum Ω) :
    ∃ Bmax : ℝ, 0 < Bmax ∧ ∀ z : Plane, z.1 ^ 2 + z.2 ^ 2 ≤ 1 →
      ∃ b : Plane, b.1 ^ 2 + b.2 ^ 2 ≤ Bmax ^ 2 ∧
        (∀ b' : Plane, weinbergerEnergy S z b ≤ weinbergerEnergy S z b') ∧
        (∫ x : Plane, (abVec (trialCoord S z b x)).1 * (S.u1 x) ^ 2 = 0) ∧
        (∫ x : Plane, (abVec (trialCoord S z b x)).2 * (S.u1 x) ^ 2 = 0) := by
  obtain ⟨Bmax, hBpos, hcoerc⟩ := exists_uniform_weinberger_radius S
  refine ⟨Bmax, hBpos, fun z hz => ?_⟩
  let D : Set Plane := {b : Plane | b.1 ^ 2 + b.2 ^ 2 ≤ Bmax ^ 2}
  have hD_closed : IsClosed D :=
    isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
  have hD_sub : D ⊆ Metric.closedBall (0 : Plane) Bmax := by
    intro b hb
    rw [Metric.mem_closedBall, Prod.dist_eq]
    simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, Real.dist_eq]
    apply max_le
    · exact (abs_le.mpr (abs_le_of_sq_le_sq' (by dsimp [D] at hb; nlinarith [sq_nonneg b.2]) hBpos.le))
    · exact (abs_le.mpr (abs_le_of_sq_le_sq' (by dsimp [D] at hb; nlinarith [sq_nonneg b.1]) hBpos.le))
  have hD_compact : IsCompact D := (isCompact_closedBall (0 : Plane) Bmax).of_isClosed_subset
    hD_closed hD_sub
  have hD_ne : D.Nonempty := ⟨(0, 0), by dsimp [D]; nlinarith [sq_nonneg Bmax]⟩
  have hcont_b : Continuous (fun b : Plane => weinbergerEnergy S z b) :=
    continuous_comp2 (continuous_weinbergerEnergy S) continuous_const continuous_id
  obtain ⟨b, hbD, hbminD⟩ := hD_compact.exists_isMinOn hD_ne hcont_b.continuousOn
  have hbmin : ∀ b' : Plane, weinbergerEnergy S z b ≤ weinbergerEnergy S z b' := by
    intro b'
    by_cases hb' : b'.1 ^ 2 + b'.2 ^ 2 ≤ Bmax ^ 2
    · exact hbminD hb'
    · push Not at hb'
      have h0D : ((0 : ℝ), (0 : ℝ)) ∈ D := by dsimp [D]; nlinarith [sq_nonneg Bmax]
      exact (hbminD h0D).trans (hcoerc z hz b' hb').le
  exact ⟨b, hbD, hbmin, weinberger_moment_eq_zero_of_isMin S z b hbmin⟩

/-- Canonical Weinberger center map `b(z)` (choosing a global minimizer inside the uniform
coercivity disk for `|z| ≤ 1`). -/
def weinbergerRadius {Ω : Set Plane} (S : DirichletFirst3Spectrum Ω) : ℝ :=
  (exists_weinberger_minimizer S).choose

def weinbergerCenter {Ω : Set Plane} (S : DirichletFirst3Spectrum Ω) (z : Plane) : Plane :=
  if hz : z.1 ^ 2 + z.2 ^ 2 ≤ 1 then
    ((exists_weinberger_minimizer S).choose_spec.2 z hz).choose
  else
    (0, 0)

lemma weinbergerCenter_spec {Ω : Set Plane} (S : DirichletFirst3Spectrum Ω)
    {z : Plane} (hz : z.1 ^ 2 + z.2 ^ 2 ≤ 1) :
    0 < weinbergerRadius S ∧
    (weinbergerCenter S z).1 ^ 2 + (weinbergerCenter S z).2 ^ 2 ≤ (weinbergerRadius S) ^ 2 ∧
    (∀ b' : Plane, weinbergerEnergy S z (weinbergerCenter S z) ≤ weinbergerEnergy S z b') ∧
    (∫ x : Plane, (abVec (trialCoord S z (weinbergerCenter S z) x)).1 * (S.u1 x) ^ 2 = 0) ∧
    (∫ x : Plane, (abVec (trialCoord S z (weinbergerCenter S z) x)).2 * (S.u1 x) ^ 2 = 0) := by
  have h1 := (exists_weinberger_minimizer S).choose_spec.1
  have h2 := ((exists_weinberger_minimizer S).choose_spec.2 z hz).choose_spec
  unfold weinbergerRadius weinbergerCenter
  simp only [hz, ↓reduceDIte]
  exact ⟨h1, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2⟩

attribute [irreducible] weinbergerRadius weinbergerCenter

/-- Continuity of `weinbergerCenter S` on the open unit disk `{z | z.1² + z.2² < 1}` proved
directly from uniform compactness + uniqueness of the minimizer (without the Implicit Function
Theorem). -/
theorem continuousOn_weinbergerCenter {Ω : Set Plane} (S : DirichletFirst3Spectrum Ω) :
    ContinuousOn (weinbergerCenter S) {z : Plane | z.1 ^ 2 + z.2 ^ 2 < 1} := by
  intro z₀ hz₀
  have hopen : IsOpen {z : Plane | z.1 ^ 2 + z.2 ^ 2 < 1} :=
    isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
  refine ContinuousAt.continuousWithinAt ?_
  rw [ContinuousAt, tendsto_nhds_iff_seq_tendsto]
  intro zn hzn
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfar⟩ := hnot
  have hev : ∀ᶠ n in atTop, (zn n).1 ^ 2 + (zn n).2 ^ 2 < 1 :=
    hzn.eventually (hopen.mem_nhds hz₀)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  let φ : ℕ → ℕ := fun k =>
    Nat.recOn k (hfar N₀).choose (fun _ prev => (hfar (prev + 1)).choose)
  have hφ_step : ∀ k : ℕ, φ k + 1 ≤ φ (k + 1) :=
    fun k => (hfar (φ k + 1)).choose_spec.1
  have hφ_mono : StrictMono φ :=
    strictMono_nat_of_lt_succ (fun k => hφ_step k)
  have hφ_N0 : ∀ k : ℕ, N₀ ≤ φ k := by
    intro k
    induction k with
    | zero => exact (hfar N₀).choose_spec.1
    | succ k ih => exact ih.trans (Nat.le_of_lt (hφ_step k))
  have hφ_far : ∀ k : ℕ, ε ≤ dist (weinbergerCenter S (zn (φ k))) (weinbergerCenter S z₀) := by
    intro k
    cases k with
    | zero => exact (hfar N₀).choose_spec.2
    | succ k => exact (hfar (φ k + 1)).choose_spec.2
  let D : Set Plane := {b : Plane | b.1 ^ 2 + b.2 ^ 2 ≤ (weinbergerRadius S) ^ 2}
  have hBpos : 0 < weinbergerRadius S := (weinbergerCenter_spec S hz₀.le).1
  have hD_closed : IsClosed D :=
    isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
  have hD_sub : D ⊆ Metric.closedBall (0 : Plane) (weinbergerRadius S) := by
    intro b hb
    rw [Metric.mem_closedBall, Prod.dist_eq]
    simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, Real.dist_eq]
    apply max_le
    · exact (abs_le.mpr (abs_le_of_sq_le_sq' (by dsimp [D] at hb; nlinarith [sq_nonneg b.2]) hBpos.le))
    · exact (abs_le.mpr (abs_le_of_sq_le_sq' (by dsimp [D] at hb; nlinarith [sq_nonneg b.1]) hBpos.le))
  have hD_compact : IsCompact D :=
    (isCompact_closedBall (0 : Plane) (weinbergerRadius S)).of_isClosed_subset hD_closed hD_sub
  have hb_mem : ∀ k : ℕ, weinbergerCenter S (zn (φ k)) ∈ D :=
    fun k => (weinbergerCenter_spec S (hN₀ (φ k) (hφ_N0 k)).le).2.1
  obtain ⟨bStar, _, ψ, hψ_mono, hψ_lim⟩ := hD_compact.tendsto_subseq hb_mem
  have hz_lim : Tendsto (fun k => zn (φ (ψ k))) atTop (𝓝 z₀) :=
    (hzn.comp (hφ_mono.comp hψ_mono).tendsto_atTop : Tendsto (zn ∘ (φ ∘ ψ)) atTop (𝓝 z₀))
  have hmin_star : ∀ b' : Plane, weinbergerEnergy S z₀ bStar ≤ weinbergerEnergy S z₀ b' := by
    intro b'
    have hle : ∀ k : ℕ,
        weinbergerEnergy S (zn (φ (ψ k))) (weinbergerCenter S (zn (φ (ψ k)))) ≤
          weinbergerEnergy S (zn (φ (ψ k))) b' :=
      fun k => (weinbergerCenter_spec S (hN₀ (φ (ψ k)) (hφ_N0 (ψ k))).le).2.2.1 b'
    have hlhs : Tendsto
        (fun k => weinbergerEnergy S (zn (φ (ψ k))) (weinbergerCenter S (zn (φ (ψ k)))))
        atTop (𝓝 (weinbergerEnergy S z₀ bStar)) :=
      tendsto_comp2 (continuous_weinbergerEnergy S) hz_lim hψ_lim
    have hrhs : Tendsto
        (fun k => weinbergerEnergy S (zn (φ (ψ k))) b')
        atTop (𝓝 (weinbergerEnergy S z₀ b')) :=
      tendsto_comp2 (continuous_weinbergerEnergy S) hz_lim tendsto_const_nhds
    exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hle)
  have hmom_star := weinberger_moment_eq_zero_of_isMin S z₀ bStar hmin_star
  have hmom_z0 := (weinbergerCenter_spec S hz₀.le).2.2.2
  have heq : bStar = weinbergerCenter S z₀ :=
    weinbergerCenter_unique_of_zero_moment S hz₀ hmom_star hmom_z0
  rw [heq] at hψ_lim
  have hdist_zero : Tendsto
      (fun k => dist (weinbergerCenter S (zn (φ (ψ k)))) (weinbergerCenter S z₀))
      atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hψ_lim
  have hge : ε ≤ 0 :=
    ge_of_tendsto hdist_zero (Eventually.of_forall (fun k => hφ_far (ψ k)))
  linarith

/-! ### 4. Elementary 2D Winding-Number Zero Theorem and Isotropic-Mass Existence -/

private def planeToComplex (p : Plane) : ℂ :=
  (p.1 : ℂ) + (p.2 : ℂ) * Complex.I

private lemma continuous_planeToComplex : Continuous planeToComplex :=
  (Complex.continuous_ofReal.comp continuous_fst).add
    ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)

private lemma planeToComplex_eq_zero_iff (p : Plane) :
    planeToComplex p = 0 ↔ p = (0, 0) := by
  constructor
  · intro h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp [planeToComplex] at hre him
    exact Prod.ext hre him
  · rintro rfl
    simp [planeToComplex]

private lemma abs_arg_div_lt_pi_div_two {u v : ℂ} (hv : ‖v‖ = 1) (huv : ‖u - v‖ < 1) :
    |Complex.arg (u / v)| < Real.pi / 2 ∧ u / v ≠ 0 := by
  have hv0 : v ≠ 0 := by
    intro h; rw [h, norm_zero] at hv; norm_num at hv
  have hdiff : u / v - 1 = (u - v) / v := by rw [sub_div, div_self hv0]
  have hn : ‖u / v - 1‖ < 1 := by rw [hdiff, norm_div, hv, div_one]; exact huv
  have hre_abs : |(u / v - 1).re| ≤ ‖u / v - 1‖ := Complex.abs_re_le_norm (u / v - 1)
  have hre_pos : 0 < (u / v).re := by
    simp only [Complex.sub_re, Complex.one_re] at hre_abs
    linarith [(abs_le.mp hre_abs).1, hn]
  have hne : u / v ≠ 0 := by
    intro h; rw [h, Complex.zero_re] at hre_pos; linarith
  exact ⟨Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre_pos), hne⟩

private lemma arg_plaque_cocycle {a b c d : ℂ}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hd : ‖d‖ = 1)
    (hba : ‖b - a‖ < 1) (hcb : ‖c - b‖ < 1) (hda : ‖d - a‖ < 1) (hcd : ‖c - d‖ < 1) :
    Complex.arg (b / a) - Complex.arg (c / d) =
      Complex.arg (d / a) - Complex.arg (c / b) := by
  obtain ⟨h1_arg, h1_ne⟩ := abs_arg_div_lt_pi_div_two ha hba
  obtain ⟨h2_arg, h2_ne⟩ := abs_arg_div_lt_pi_div_two hb hcb
  obtain ⟨h3_arg, h3_ne⟩ := abs_arg_div_lt_pi_div_two ha hda
  obtain ⟨h4_arg, h4_ne⟩ := abs_arg_div_lt_pi_div_two hd hcd
  have hm1 : Complex.arg ((b / a) * (c / b)) = Complex.arg (b / a) + Complex.arg (c / b) :=
    Complex.arg_mul h1_ne h2_ne
      ⟨by linarith [(abs_lt.mp h1_arg).1, (abs_lt.mp h2_arg).1],
       by linarith [(abs_lt.mp h1_arg).2, (abs_lt.mp h2_arg).2]⟩
  have hm2 : Complex.arg ((d / a) * (c / d)) = Complex.arg (d / a) + Complex.arg (c / d) :=
    Complex.arg_mul h3_ne h4_ne
      ⟨by linarith [(abs_lt.mp h3_arg).1, (abs_lt.mp h4_arg).1],
       by linarith [(abs_lt.mp h3_arg).2, (abs_lt.mp h4_arg).2]⟩
  have ha0 : a ≠ 0 := by intro h; rw [h, norm_zero] at ha; norm_num at ha
  have hb0 : b ≠ 0 := by intro h; rw [h, norm_zero] at hb; norm_num at hb
  have hd0 : d ≠ 0 := by intro h; rw [h, norm_zero] at hd; norm_num at hd
  have hprod : (b / a) * (c / b) = (d / a) * (c / d) := by field_simp [ha0, hb0, hd0]
  rw [hprod] at hm1
  linarith [hm1, hm2]

/-- **2D Radial-Outward Zero Theorem**: any continuous planar vector field `V` on the closed disk
`z₁² + z₂² ≤ r²` (`r > 0`) satisfying `z · V(z) > 0` on the boundary circle `z₁² + z₂² = r²`
vanishes at some point inside the open disk `z₁² + z₂² < r²`. -/
theorem exists_zero_of_radial_outward_on_disk {r : ℝ} (hr : 0 < r) {V : Plane → Plane}
    (hV_cont : ContinuousOn V {z : Plane | z.1 ^ 2 + z.2 ^ 2 ≤ r ^ 2})
    (hV_out : ∀ z : Plane, z.1 ^ 2 + z.2 ^ 2 = r ^ 2 → 0 < euclidDot z (V z)) :
    ∃ z : Plane, z.1 ^ 2 + z.2 ^ 2 < r ^ 2 ∧ V z = (0, 0) := by
  by_contra hno
  push Not at hno
  have hno_closed : ∀ z : Plane, z.1 ^ 2 + z.2 ^ 2 ≤ r ^ 2 → V z ≠ (0, 0) := by
    intro z hz hV0
    rcases lt_or_eq_of_le hz with hlt | heq
    · exact hno z hlt hV0
    · have hout := hV_out z heq
      rw [hV0] at hout
      simp [euclidDot] at hout
  let K : Set (ℝ × ℝ) := Icc (0 : ℝ) 2 ×ˢ Icc (0 : ℝ) (2 * Real.pi)
  have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  let zClamp : ℝ × ℝ → Plane := fun p =>
    (min p.1 1 * r * Real.cos p.2, min p.1 1 * r * Real.sin p.2)
  let zBdry : ℝ → Plane := fun θ => (r * Real.cos θ, r * Real.sin θ)
  have hzClamp_mem : ∀ p ∈ K, (zClamp p).1 ^ 2 + (zClamp p).2 ^ 2 ≤ r ^ 2 := by
    intro p hp
    have hs0 : 0 ≤ min p.1 1 := le_min hp.1.1 zero_le_one
    have hs1 : min p.1 1 ≤ 1 := min_le_right p.1 1
    have hssq : (min p.1 1) ^ 2 ≤ 1 := by nlinarith
    calc
      (zClamp p).1 ^ 2 + (zClamp p).2 ^ 2
        = (min p.1 1) ^ 2 * r ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by
            dsimp [zClamp]; ring
      _ = (min p.1 1) ^ 2 * r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      _ ≤ 1 * r ^ 2 := mul_le_mul_of_nonneg_right hssq (sq_nonneg r)
      _ = r ^ 2 := one_mul _
  have hzBdry_eq : ∀ θ : ℝ, (zBdry θ).1 ^ 2 + (zBdry θ).2 ^ 2 = r ^ 2 := by
    intro θ
    calc
      (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
        = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  let Hvec : ℝ × ℝ → Plane := fun p =>
    let t := max (p.1 - 1) 0
    ((1 - t) * (V (zClamp p)).1 + t * (zBdry p.2).1,
     (1 - t) * (V (zClamp p)).2 + t * (zBdry p.2).2)
  let H : ℝ × ℝ → ℂ := fun p => planeToComplex (Hvec p)
  have hzClamp_cont : Continuous zClamp :=
    Continuous.prodMk
      (((continuous_fst.min continuous_const).mul continuous_const).mul
        (Real.continuous_cos.comp continuous_snd))
      (((continuous_fst.min continuous_const).mul continuous_const).mul
        (Real.continuous_sin.comp continuous_snd))
  have hV_comp : ContinuousOn (fun p : ℝ × ℝ => V (zClamp p)) K :=
    hV_cont.comp hzClamp_cont.continuousOn (fun p hp => hzClamp_mem p hp)
  have ht_cont : Continuous (fun p : ℝ × ℝ => max (p.1 - 1) 0) :=
    (continuous_fst.sub continuous_const).max continuous_const
  have hHvec_cont : ContinuousOn Hvec K := by
    refine ContinuousOn.prodMk ?_ ?_
    · exact (((continuous_const.sub ht_cont).continuousOn).mul (continuous_fst.comp_continuousOn hV_comp)).add
        (ht_cont.continuousOn.mul ((continuous_const.mul (Real.continuous_cos.comp continuous_snd)).continuousOn))
    · exact (((continuous_const.sub ht_cont).continuousOn).mul (continuous_snd.comp_continuousOn hV_comp)).add
        (ht_cont.continuousOn.mul ((continuous_const.mul (Real.continuous_sin.comp continuous_snd)).continuousOn))
  have hH_cont : ContinuousOn H K := continuous_planeToComplex.comp_continuousOn hHvec_cont
  have hH_ne : ∀ p ∈ K, H p ≠ 0 := by
    intro p hp h0
    have hv0 : Hvec p = (0, 0) := (planeToComplex_eq_zero_iff (Hvec p)).mp h0
    rcases le_or_gt p.1 1 with hs1 | hs1
    · have ht0 : max (p.1 - 1) 0 = 0 := max_eq_right (by linarith)
      have heq : Hvec p = V (zClamp p) := by
        dsimp [Hvec]; rw [ht0]; ext <;> simp
      rw [heq] at hv0
      exact hno_closed (zClamp p) (hzClamp_mem p hp) hv0
    · have ht : max (p.1 - 1) 0 = p.1 - 1 := max_eq_left (by linarith)
      have hmin : min p.1 1 = 1 := min_eq_right hs1.le
      have hzc : zClamp p = zBdry p.2 := by
        dsimp [zClamp, zBdry]; rw [hmin]; simp
      have hdot : euclidDot (zBdry p.2) (Hvec p) =
          (2 - p.1) * euclidDot (zBdry p.2) (V (zBdry p.2)) + (p.1 - 1) * r ^ 2 := by
        dsimp [Hvec, euclidDot]
        rw [ht, hzc]
        linear_combination (p.1 - 1) * hzBdry_eq p.2
      have hdot0 : euclidDot (zBdry p.2) (Hvec p) = 0 := by
        rw [hv0]; simp [euclidDot]
      have hout := hV_out (zBdry p.2) (hzBdry_eq p.2)
      have hs2 : 0 ≤ 2 - p.1 := by linarith [hp.1.2]
      have hterm1 : 0 ≤ (2 - p.1) * euclidDot (zBdry p.2) (V (zBdry p.2)) :=
        mul_nonneg hs2 hout.le
      have hterm2 : 0 < (p.1 - 1) * r ^ 2 :=
        mul_pos (by linarith) (sq_pos_of_pos hr)
      linarith
  let U : ℝ × ℝ → ℂ := fun p => H p / (‖H p‖ : ℂ)
  have hU_cont : ContinuousOn U K := by
    refine hH_cont.div (Complex.continuous_ofReal.comp_continuousOn hH_cont.norm) (fun p hp => ?_)
    simp [hH_ne p hp]
  have hU_norm : ∀ p ∈ K, ‖U p‖ = 1 := by
    intro p hp
    dsimp [U]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr (hH_ne p hp))]
  have hU_unif : UniformContinuousOn U K :=
    hK_compact.uniformContinuousOn_of_continuous hU_cont
  rw [Metric.uniformContinuousOn_iff] at hU_unif
  obtain ⟨δ, hδ_pos, hδ⟩ := hU_unif 1 zero_lt_one
  let N : ℕ := max 3 (Nat.ceil (2 * Real.pi / δ) + 1)
  have hN_ge3 : 3 ≤ N := le_max_left _ _
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 3) hN_ge3)
  have hstep_θ : 2 * Real.pi / (N : ℝ) < δ := by
    have hgt : 2 * Real.pi / δ < (N : ℝ) := by
      have h1 : 2 * Real.pi / δ ≤ (Nat.ceil (2 * Real.pi / δ) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (2 * Real.pi / δ) + 1 : ℕ) ≤ N := le_max_right _ _
      have h2r : (Nat.ceil (2 * Real.pi / δ) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast h2
      linarith
    rw [div_lt_iff₀ hN_pos]
    have hm := (div_lt_iff₀ hδ_pos).mp hgt
    linarith
  have hstep_s : 2 / (N : ℝ) < δ := by
    have hpi1 : (1 : ℝ) < Real.pi := lt_of_lt_of_le one_lt_two Real.two_le_pi
    have hlt : 2 / (N : ℝ) < 2 * Real.pi / (N : ℝ) :=
      div_lt_div_of_pos_right (by linarith) hN_pos
    exact hlt.trans hstep_θ
  let pt : ℕ → ℕ → ℝ × ℝ := fun i j =>
    (2 * (i : ℝ) / (N : ℝ), 2 * Real.pi * (j : ℝ) / (N : ℝ))
  have hpt_mem : ∀ i ≤ N, ∀ j ≤ N, pt i j ∈ K := by
    intro i hi j hj
    have hir : (i : ℝ) ≤ (N : ℝ) := by exact_mod_cast hi
    have hjr : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hj
    refine ⟨⟨by positivity, ?_⟩, ⟨by positivity, ?_⟩⟩
    · rw [div_le_iff₀ hN_pos]; linarith
    · rw [div_le_iff₀ hN_pos]; nlinarith [Real.pi_pos]
  let u : ℕ → ℕ → ℂ := fun i j => U (pt i j)
  have hu_per : ∀ i ≤ N, u i N = u i 0 := by
    intro i _
    have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
    have hθN : 2 * Real.pi * (N : ℝ) / (N : ℝ) = 2 * Real.pi := mul_div_cancel_right₀ _ hN_ne
    have hθ0 : 2 * Real.pi * ((0 : ℕ) : ℝ) / (N : ℝ) = 0 := by simp
    have hzc : zClamp (pt i N) = zClamp (pt i 0) := by
      dsimp [zClamp, pt]; rw [hθN, hθ0, Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero]
    have hzb : zBdry (pt i N).2 = zBdry (pt i 0).2 := by
      dsimp [zBdry, pt]; rw [hθN, hθ0, Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero]
    have hHv : Hvec (pt i N) = Hvec (pt i 0) := by
      dsimp [Hvec]; rw [hzc, hzb]
    dsimp [u, U, H]
    rw [hHv]
  let W : ℕ → ℝ := fun i => ∑ j ∈ Finset.range N, Complex.arg (u i (j + 1) / u i j)
  have hW_step : ∀ i < N, W i = W (i + 1) := by
    intro i hi
    have hi_le : i ≤ N := Nat.le_of_lt hi
    have hi1_le : i + 1 ≤ N := hi
    have hdiff : W i - W (i + 1) =
        ∑ j ∈ Finset.range N,
          (Complex.arg (u (i + 1) j / u i j) - Complex.arg (u (i + 1) (j + 1) / u i (j + 1))) := by
      dsimp [W]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hj_lt : j < N := Finset.mem_range.mp hj
      have hj_le : j ≤ N := Nat.le_of_lt hj_lt
      have hj1_le : j + 1 ≤ N := hj_lt
      have hdist_j : ∀ k ≤ N, dist (pt k (j + 1)) (pt k j) < δ := by
        intro k _
        rw [Prod.dist_eq]
        dsimp [pt]
        rw [dist_self, Real.dist_eq]
        have hsub : |2 * Real.pi * ((j + 1 : ℕ) : ℝ) / (N : ℝ) -
            2 * Real.pi * (j : ℝ) / (N : ℝ)| = 2 * Real.pi / (N : ℝ) := by
          push_cast
          have heq : 2 * Real.pi * ((j : ℝ) + 1) / (N : ℝ) - 2 * Real.pi * (j : ℝ) / (N : ℝ) =
              2 * Real.pi / (N : ℝ) := by ring
          rw [heq, abs_of_pos (div_pos Real.two_pi_pos hN_pos)]
        rw [hsub]
        exact max_lt hδ_pos hstep_θ
      have hdist_i : ∀ m ≤ N, dist (pt (i + 1) m) (pt i m) < δ := by
        intro m _
        rw [Prod.dist_eq]
        dsimp [pt]
        rw [dist_self, Real.dist_eq]
        have hsub : |2 * ((i + 1 : ℕ) : ℝ) / (N : ℝ) - 2 * (i : ℝ) / (N : ℝ)| =
            2 / (N : ℝ) := by
          push_cast
          have heq : 2 * ((i : ℝ) + 1) / (N : ℝ) - 2 * (i : ℝ) / (N : ℝ) = 2 / (N : ℝ) := by ring
          rw [heq, abs_of_pos (div_pos two_pos hN_pos)]
        rw [hsub]
        exact max_lt hstep_s hδ_pos
      refine arg_plaque_cocycle
        (hU_norm _ (hpt_mem i hi_le j hj_le))
        (hU_norm _ (hpt_mem i hi_le (j + 1) hj1_le))
        (hU_norm _ (hpt_mem (i + 1) hi1_le j hj_le)) ?_ ?_ ?_ ?_
      · simpa [Complex.dist_eq] using
          hδ _ (hpt_mem i hi_le (j + 1) hj1_le) _ (hpt_mem i hi_le j hj_le) (hdist_j i hi_le)
      · simpa [Complex.dist_eq] using
          hδ _ (hpt_mem (i + 1) hi1_le (j + 1) hj1_le) _ (hpt_mem i hi_le (j + 1) hj1_le)
            (hdist_i (j + 1) hj1_le)
      · simpa [Complex.dist_eq] using
          hδ _ (hpt_mem (i + 1) hi1_le j hj_le) _ (hpt_mem i hi_le j hj_le) (hdist_i j hj_le)
      · simpa [Complex.dist_eq] using
          hδ _ (hpt_mem (i + 1) hi1_le (j + 1) hj1_le) _ (hpt_mem (i + 1) hi1_le j hj_le)
            (hdist_j (i + 1) hi1_le)
    rw [Finset.sum_range_sub' (fun j => Complex.arg (u (i + 1) j / u i j)) N,
      hu_per (i + 1) hi1_le, hu_per i hi_le, sub_self] at hdiff
    linarith
  have hW_eq : ∀ k ≤ N, W 0 = W k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih => exact (ih (Nat.le_of_lt hk)).trans (hW_step k hk)
  have hW0 : W 0 = 0 := by
    dsimp [W]
    refine Finset.sum_eq_zero (fun j hj => ?_)
    have hj1_le : j + 1 ≤ N := Finset.mem_range.mp hj
    have hj_le : j ≤ N := Nat.le_of_lt hj1_le
    have hu0 : ∀ m : ℕ, u 0 m = U (0, 0) := by
      intro m
      have hzc : zClamp (pt 0 m) = (0, 0) := by simp [zClamp, pt]
      have ht0 : max ((pt 0 m).1 - 1) 0 = 0 := by simp [pt]
      have hHv : Hvec (pt 0 m) = V (0, 0) := by
        dsimp [Hvec]; rw [ht0, hzc]; ext <;> simp
      have hHv0 : Hvec (0, 0) = V (0, 0) := by
        dsimp [Hvec, zClamp]; norm_num
      dsimp [u, U, H]
      rw [hHv, hHv0]
    have hne : U (0, 0) ≠ 0 := by
      have hn := hU_norm (0, 0) (by dsimp [K]; constructor <;> constructor <;> positivity)
      intro h0; rw [h0, norm_zero] at hn; norm_num at hn
    rw [hu0 (j + 1), hu0 j, div_self hne, Complex.arg_one]
  have hWN : W N = 2 * Real.pi := by
    have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
    have huN : ∀ m : ℕ,
        u N m = Real.cos (2 * Real.pi * (m : ℝ) / (N : ℝ)) +
          Real.sin (2 * Real.pi * (m : ℝ) / (N : ℝ)) * Complex.I := by
      intro m
      set θ : ℝ := 2 * Real.pi * (m : ℝ) / (N : ℝ)
      have hs : (pt N m).1 = 2 := by dsimp [pt]; exact mul_div_cancel_right₀ 2 hN_ne
      have ht1 : max ((pt N m).1 - 1) 0 = 1 := by rw [hs]; norm_num
      have hHv : Hvec (pt N m) = (r * Real.cos θ, r * Real.sin θ) := by
        dsimp [Hvec, zBdry, pt]; rw [ht1]; ext <;> dsimp [θ] <;> ring
      have hHc : H (pt N m) = (r : ℂ) * (Real.cos θ + Real.sin θ * Complex.I) := by
        dsimp [H, planeToComplex]; rw [hHv]; push_cast; ring
      have hnorm_e : ‖(Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I‖ = 1 := by
        simp [Complex.ofReal_cos, Complex.ofReal_sin]
      have hnorm_H : ‖H (pt N m)‖ = r := by
        rw [hHc, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, hnorm_e, mul_one]
      change H (pt N m) / (‖H (pt N m)‖ : ℂ) = _
      rw [hnorm_H, hHc]
      have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
      exact mul_div_cancel_left₀ _ hr_ne
    dsimp [W]
    have hterm : ∀ j ∈ Finset.range N,
        Complex.arg (u N (j + 1) / u N j) = 2 * Real.pi / (N : ℝ) := by
      intro j _
      rw [huN (j + 1), huN j]
      set β : ℝ := 2 * Real.pi * (j : ℝ) / (N : ℝ)
      set α : ℝ := 2 * Real.pi * ((j + 1 : ℕ) : ℝ) / (N : ℝ)
      have hdiff_ang : α - β = 2 * Real.pi / (N : ℝ) := by
        dsimp [α, β]; push_cast; ring
      have hβ_norm : ‖(Real.cos β : ℂ) + (Real.sin β : ℂ) * Complex.I‖ = 1 := by
        simp [Complex.ofReal_cos, Complex.ofReal_sin]
      have hβ_ne : (Real.cos β : ℂ) + (Real.sin β : ℂ) * Complex.I ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hβ_norm; norm_num at hβ_norm
      have hquot :
          ((Real.cos α : ℂ) + (Real.sin α : ℂ) * Complex.I) /
            ((Real.cos β : ℂ) + (Real.sin β : ℂ) * Complex.I) =
            (Real.cos (2 * Real.pi / (N : ℝ)) : ℂ) +
              (Real.sin (2 * Real.pi / (N : ℝ)) : ℂ) * Complex.I := by
        rw [div_eq_iff hβ_ne, ← hdiff_ang]
        have hadd : (α - β) + β = α := sub_add_cancel α β
        have hc := Real.cos_add (α - β) β
        have hs := Real.sin_add (α - β) β
        rw [hadd] at hc hs
        apply Complex.ext
        · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
          linarith [hc]
        · simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
          linarith [hs]
      rw [hquot]
      have hmem : 2 * Real.pi / (N : ℝ) ∈ Ioc (-Real.pi) Real.pi := by
        refine ⟨by linarith [Real.pi_pos, div_pos Real.two_pi_pos hN_pos], ?_⟩
        rw [div_le_iff₀ hN_pos]
        have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge3
        nlinarith [Real.pi_pos, hN3]
      simpa [Complex.ofReal_cos, Complex.ofReal_sin] using
        Complex.arg_cos_add_sin_mul_I hmem
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_div_cancel₀ _ hN_ne]
  have h0N := hW_eq N le_rfl
  linarith [hW0, hWN, h0N, Real.pi_pos]

/-! ### 4b. Second-Moment Anisotropy Map and Boundary Rank-1 Outwardness -/

private lemma continuous_param_integral_u1Sq {Ω : Set Plane} (S : DirichletFirst3Spectrum Ω)
    {F : (Plane × Plane) × Plane → ℝ} (hF_cont : Continuous F)
    {C : ℝ} (hF_bd : ∀ q, |F q| ≤ C) :
    Continuous (fun p : Plane × Plane => ∫ x : Plane, F (p, x) * (S.u1 x) ^ 2) := by
  rw [continuous_iff_seqContinuous]
  intro u p hup
  refine tendsto_integral_of_dominated_convergence (fun x => C * (S.u1 x) ^ 2)
    (fun n =>
      ((hF_cont.comp (Continuous.prodMk (continuous_const : Continuous (fun _ : Plane => u n)) continuous_id)).aestronglyMeasurable.mul
        (S.memH1_u1.aestronglyMeasurable_val.pow 2)))
    (S.memH1_u1.integrable_sq.const_mul C)
    (fun n => ae_of_all _ (fun x => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (S.u1 x))]
      exact mul_le_mul_of_nonneg_right (hF_bd (u n, x)) (sq_nonneg _)))
    (ae_of_all _ (fun x =>
      (((hF_cont.comp (Continuous.prodMk continuous_id (continuous_const : Continuous (fun _ : Plane × Plane => x)))).tendsto p).comp
        hup).mul_const ((S.u1 x) ^ 2)))

/-- First-moment vector `(∫ F₁(y) u₁² dx, ∫ F₂(y) u₁² dx)` at `(z, b)`. -/
def firstMomentPair {Ω : Set Plane} (S : DirichletFirst3Spectrum Ω) (z b : Plane) : Plane :=
  (∫ x : Plane, (abVec (trialCoord S z b x)).1 * (S.u1 x) ^ 2,
   ∫ x : Plane, (abVec (trialCoord S z b x)).2 * (S.u1 x) ^ 2)

/-- Second-moment anisotropy vector `(∫ (F₂² - F₁²) u₁² dx, ∫ 2 F₁ F₂ u₁² dx)` at `(z, b)`. -/
def anisotropyPair {Ω : Set Plane} (S : DirichletFirst3Spectrum Ω) (z b : Plane) : Plane :=
  (∫ x : Plane,
      ((abVec (trialCoord S z b x)).2 ^ 2 - (abVec (trialCoord S z b x)).1 ^ 2) * (S.u1 x) ^ 2,
   ∫ x : Plane,
      (2 * (abVec (trialCoord S z b x)).1 * (abVec (trialCoord S z b x)).2) * (S.u1 x) ^ 2)

lemma continuous_firstMomentPair {Ω : Set Plane} (S : DirichletFirst3Spectrum Ω) :
    Continuous (fun p : Plane × Plane => firstMomentPair S p.1 p.2) := by
  refine Continuous.prodMk ?_ ?_
  · exact continuous_param_integral_u1Sq S
      (contDiff_abVec_fst.continuous.comp (continuous_trialCoord S))
      (fun q => abs_abVec_fst_le _)
  · exact continuous_param_integral_u1Sq S
      (contDiff_abVec_snd.continuous.comp (continuous_trialCoord S))
      (fun q => abs_abVec_snd_le _)

lemma continuous_anisotropyPair {Ω : Set Plane} (S : DirichletFirst3Spectrum Ω) :
    Continuous (fun p : Plane × Plane => anisotropyPair S p.1 p.2) := by
  have hc1 : Continuous (fun q : (Plane × Plane) × Plane =>
      (abVec (trialCoord S q.1.1 q.1.2 q.2)).1) :=
    contDiff_abVec_fst.continuous.comp (continuous_trialCoord S)
  have hc2 : Continuous (fun q : (Plane × Plane) × Plane =>
      (abVec (trialCoord S q.1.1 q.1.2 q.2)).2) :=
    contDiff_abVec_snd.continuous.comp (continuous_trialCoord S)
  refine Continuous.prodMk ?_ ?_
  · refine continuous_param_integral_u1Sq S (F := fun q =>
        (abVec (trialCoord S q.1.1 q.1.2 q.2)).2 ^ 2 - (abVec (trialCoord S q.1.1 q.1.2 q.2)).1 ^ 2)
      ((hc2.pow 2).sub (hc1.pow 2)) (C := 2 * abLimitGamma ^ 2) (fun q => ?_)
    have hn := abVec_normSq_le (trialCoord S q.1.1 q.1.2 q.2)
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (abVec (trialCoord S q.1.1 q.1.2 q.2)).1,
      sq_nonneg (abVec (trialCoord S q.1.1 q.1.2 q.2)).2]
  · refine continuous_param_integral_u1Sq S (F := fun q =>
        2 * (abVec (trialCoord S q.1.1 q.1.2 q.2)).1 * (abVec (trialCoord S q.1.1 q.1.2 q.2)).2)
      ((continuous_const.mul hc1).mul hc2) (C := 2 * abLimitGamma ^ 2) (fun q => ?_)
    have hn := abVec_normSq_le (trialCoord S q.1.1 q.1.2 q.2)
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg ((abVec (trialCoord S q.1.1 q.1.2 q.2)).1 -
        (abVec (trialCoord S q.1.1 q.1.2 q.2)).2),
      sq_nonneg ((abVec (trialCoord S q.1.1 q.1.2 q.2)).1 +
        (abVec (trialCoord S q.1.1 q.1.2 q.2)).2)]

/-- **Boundary Rank-1 Outwardness**: at any boundary point `z` (`z₁² + z₂² = 1`) where `B(z)`
degenerates to rank 1, any shift `b` with zero first moment satisfies
`z · anisotropyPair(z, b) = ∫ |F(y)|² u₁² dx > 0`. -/
theorem boundary_outward_of_zero_firstMoment {Ω : Set Plane} (S : DirichletFirst3Spectrum Ω)
    {z b : Plane} (hz : z.1 ^ 2 + z.2 ^ 2 = 1) (hm : firstMomentPair S z b = (0, 0)) :
    0 < euclidDot z (anisotropyPair S z b) := by
  have hdel : diskDelta z = 0 := by
    unfold diskDelta; rw [hz, sub_self, max_self, Real.sqrt_zero]
  have hτ_ne : diskTau z ≠ 0 := ne_of_gt (diskTau_pos z)
  let P : Mat2 := { m11 := 1 + z.1, m12 := -z.2, m21 := -z.2, m22 := 1 - z.1 }
  have hPB : P.mul (diskMatB z) = { m11 := 0, m12 := 0, m21 := 0, m22 := 0 } := by
    dsimp [P, diskMatB, Mat2.mul]
    rw [hdel]
    congr 1
    · field_simp [hτ_ne]; linear_combination -hz
    · field_simp [hτ_ne]; ring
    · field_simp [hτ_ne]; ring
    · field_simp [hτ_ne]; linear_combination -hz
  have hPy : ∀ x : Plane, P.act (trialCoord S z b x) = (-(P.act b).1, -(P.act b).2) := by
    intro x
    have hmul := Mat2.mul_act P (diskMatB z) (ppwScale S * x.1, ppwScale S * x.2)
    rw [hPB] at hmul
    have h0 : ({ m11 := 0, m12 := 0, m21 := 0, m22 := 0 } : Mat2).act
        (ppwScale S * x.1, ppwScale S * x.2) = (0, 0) := by
      ext <;> simp [Mat2.act]
    rw [h0] at hmul
    have hlin : ∀ u v : Plane,
        P.act (u.1 - v.1, u.2 - v.2) = ((P.act u).1 - (P.act v).1, (P.act u).2 - (P.act v).2) := by
      intro u v; ext <;> dsimp [Mat2.act] <;> ring
    dsimp [trialCoord]
    rw [hlin, ← hmul]
    ext <;> simp
  have hPF : ∀ x : Plane,
      P.act (abVec (trialCoord S z b x)) =
        (-abProfile ((trialCoord S z b x).1 ^ 2 + (trialCoord S z b x).2 ^ 2) * (P.act b).1,
         -abProfile ((trialCoord S z b x).1 ^ 2 + (trialCoord S z b x).2 ^ 2) * (P.act b).2) := by
    intro x
    have h := hPy x
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    dsimp [abVec, Mat2.act] at h1 h2 ⊢
    ext <;> [linear_combination abProfile ((trialCoord S z b x).1 ^ 2 + (trialCoord S z b x).2 ^ 2) * h1;
             linear_combination abProfile ((trialCoord S z b x).1 ^ 2 + (trialCoord S z b x).2 ^ 2) * h2]
  have hm1 : ∫ x : Plane, (abVec (trialCoord S z b x)).1 * (S.u1 x) ^ 2 = 0 :=
    congrArg Prod.fst hm
  have hm2 : ∫ x : Plane, (abVec (trialCoord S z b x)).2 * (S.u1 x) ^ 2 = 0 :=
    congrArg Prod.snd hm
  have hψ_cont : Continuous (fun x : Plane =>
      abProfile ((trialCoord S z b x).1 ^ 2 + (trialCoord S z b x).2 ^ 2)) :=
    continuous_abProfile.comp
      (((continuous_fst.comp (continuous_trialCoord_x S z b)).pow 2).add
        ((continuous_snd.comp (continuous_trialCoord_x S z b)).pow 2))
  have hψ_int_pos : 0 < ∫ x : Plane,
      abProfile ((trialCoord S z b x).1 ^ 2 + (trialCoord S z b x).2 ^ 2) * (S.u1 x) ^ 2 :=
    integral_pos_of_cont_nonneg_zero_on_line S hψ_cont (fun x => (abProfile_pos _).le)
      (c₁ := 1) (c₂ := 0) (c₀ := 0) (Or.inl one_ne_zero)
      (fun x hx => False.elim ((ne_of_gt (abProfile_pos _)) hx))
  have hi_F1 := integrable_cont_mul_u1Sq S
    ((continuous_abVec_fst_trialCoord S z b))
  have hi_F2 := integrable_cont_mul_u1Sq S
    ((continuous_abVec_snd_trialCoord S z b))
  have hPb1 : (P.act b).1 = 0 := by
    have heq : (fun x : Plane =>
        (-(P.act b).1) * (abProfile ((trialCoord S z b x).1 ^ 2 + (trialCoord S z b x).2 ^ 2) *
          (S.u1 x) ^ 2)) =
        fun x => P.m11 * ((abVec (trialCoord S z b x)).1 * (S.u1 x) ^ 2) +
                 P.m12 * ((abVec (trialCoord S z b x)).2 * (S.u1 x) ^ 2) := by
      ext x
      have hx := congrArg Prod.fst (hPF x)
      dsimp [P, Mat2.act] at hx ⊢
      linear_combination -(S.u1 x) ^ 2 * hx
    have hint0 : ∫ x : Plane,
        (-(P.act b).1) * (abProfile ((trialCoord S z b x).1 ^ 2 + (trialCoord S z b x).2 ^ 2) *
          (S.u1 x) ^ 2) = 0 := by
      rw [heq, integral_add (hi_F1.const_mul P.m11) (hi_F2.const_mul P.m12),
        integral_const_mul, integral_const_mul, hm1, hm2]
      ring
    rw [integral_const_mul] at hint0
    have hneg0 := (mul_eq_zero.mp hint0).resolve_right (ne_of_gt hψ_int_pos)
    linarith
  have hPb2 : (P.act b).2 = 0 := by
    have heq : (fun x : Plane =>
        (-(P.act b).2) * (abProfile ((trialCoord S z b x).1 ^ 2 + (trialCoord S z b x).2 ^ 2) *
          (S.u1 x) ^ 2)) =
        fun x => P.m21 * ((abVec (trialCoord S z b x)).1 * (S.u1 x) ^ 2) +
                 P.m22 * ((abVec (trialCoord S z b x)).2 * (S.u1 x) ^ 2) := by
      ext x
      have hx := congrArg Prod.snd (hPF x)
      dsimp [P, Mat2.act] at hx ⊢
      linear_combination -(S.u1 x) ^ 2 * hx
    have hint0 : ∫ x : Plane,
        (-(P.act b).2) * (abProfile ((trialCoord S z b x).1 ^ 2 + (trialCoord S z b x).2 ^ 2) *
          (S.u1 x) ^ 2) = 0 := by
      rw [heq, integral_add (hi_F1.const_mul P.m21) (hi_F2.const_mul P.m22),
        integral_const_mul, integral_const_mul, hm1, hm2]
      ring
    rw [integral_const_mul] at hint0
    have hneg0 := (mul_eq_zero.mp hint0).resolve_right (ne_of_gt hψ_int_pos)
    linarith
  have hpt_dot : ∀ x : Plane,
      z.1 * (((abVec (trialCoord S z b x)).2 ^ 2 - (abVec (trialCoord S z b x)).1 ^ 2) *
          (S.u1 x) ^ 2) +
        z.2 * ((2 * (abVec (trialCoord S z b x)).1 * (abVec (trialCoord S z b x)).2) *
          (S.u1 x) ^ 2) =
        ((abVec (trialCoord S z b x)).1 ^ 2 + (abVec (trialCoord S z b x)).2 ^ 2) *
          (S.u1 x) ^ 2 := by
    intro x
    set v := abVec (trialCoord S z b x)
    have hp := hPF x
    simp only [hPb1, hPb2, mul_zero] at hp
    have hp1 : (1 + z.1) * v.1 - z.2 * v.2 = 0 := by
      have h1 := congrArg Prod.fst hp; dsimp [P, Mat2.act, v] at h1 ⊢; linarith
    have hp2 : -z.2 * v.1 + (1 - z.1) * v.2 = 0 := by
      have h2 := congrArg Prod.snd hp; dsimp [P, Mat2.act, v] at h2 ⊢; linarith
    have hid : z.1 * (v.2 ^ 2 - v.1 ^ 2) + z.2 * (2 * v.1 * v.2) - (v.1 ^ 2 + v.2 ^ 2) = 0 := by
      linear_combination
        -((1 / 2) * ((1 + z.1) * v.1 - z.2 * v.2)) * hp1 -
        ((1 / 2) * (-z.2 * v.1 + (1 - z.1) * v.2)) * hp2 +
        ((v.1 ^ 2 + v.2 ^ 2) / 2) * hz
    linear_combination (S.u1 x) ^ 2 * hid
  have hc_v1 : Continuous (fun x : Plane => (abVec (trialCoord S z b x)).1) :=
    (continuous_abVec_fst_trialCoord S z b)
  have hc_v2 : Continuous (fun x : Plane => (abVec (trialCoord S z b x)).2) :=
    (continuous_abVec_snd_trialCoord S z b)
  have hi_a1 := integrable_cont_mul_u1Sq S (g := fun x => (abVec (trialCoord S z b x)).2 ^ 2 - (abVec (trialCoord S z b x)).1 ^ 2) ((hc_v2.pow 2).sub (hc_v1.pow 2))
  have hi_a2 := integrable_cont_mul_u1Sq S (g := fun x => 2 * (abVec (trialCoord S z b x)).1 * (abVec (trialCoord S z b x)).2) (((continuous_const : Continuous (fun _ : Plane => (2 : ℝ))).mul hc_v1).mul hc_v2)
  have hdot_eq :
      euclidDot z (anisotropyPair S z b) =
        ∫ x : Plane,
          ((abVec (trialCoord S z b x)).1 ^ 2 + (abVec (trialCoord S z b x)).2 ^ 2) *
            (S.u1 x) ^ 2 := by
    dsimp [euclidDot, anisotropyPair]
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hi_a1.const_mul z.1) (hi_a2.const_mul z.2)]
    congr 1; ext x; exact hpt_dot x
  rw [hdot_eq]
  have htr_pos : 0 < (diskMatB z).m11 + (diskMatB z).m22 := by
    have hsum : (diskMatB z).m11 + (diskMatB z).m22 = 2 / diskTau z := by
      dsimp [diskMatB]; rw [hdel]; ring
    rw [hsum]
    exact div_pos two_pos (diskTau_pos z)
  have hσ_ne : ppwScale S ≠ 0 := ne_of_gt (ppwScale_pos S)
  by_cases hm11 : (diskMatB z).m11 ≠ 0
  · refine integral_pos_of_cont_nonneg_zero_on_line S ((hc_v1.pow 2).add (hc_v2.pow 2))
      (fun x => by positivity)
      (c₁ := ppwScale S * (diskMatB z).m11) (c₂ := ppwScale S * (diskMatB z).m12) (c₀ := b.1)
      (Or.inl (mul_ne_zero hσ_ne hm11)) (fun x hx0 => ?_)
    have hv1 : (abVec (trialCoord S z b x)).1 = 0 := by
      nlinarith [sq_nonneg (abVec (trialCoord S z b x)).1, sq_nonneg (abVec (trialCoord S z b x)).2]
    unfold abVec at hv1
    have hy1 : (trialCoord S z b x).1 = 0 :=
      (mul_eq_zero.mp hv1).resolve_left (ne_of_gt (abProfile_pos _))
    dsimp [trialCoord, Mat2.act] at hy1
    linarith
  · push Not at hm11
    have hm22 : (diskMatB z).m22 ≠ 0 := by intro h0; linarith
    refine integral_pos_of_cont_nonneg_zero_on_line S ((hc_v1.pow 2).add (hc_v2.pow 2))
      (fun x => by positivity)
      (c₁ := ppwScale S * (diskMatB z).m21) (c₂ := ppwScale S * (diskMatB z).m22) (c₀ := b.2)
      (Or.inr (mul_ne_zero hσ_ne hm22)) (fun x hx0 => ?_)
    have hv2 : (abVec (trialCoord S z b x)).2 = 0 := by
      nlinarith [sq_nonneg (abVec (trialCoord S z b x)).1, sq_nonneg (abVec (trialCoord S z b x)).2]
    unfold abVec at hv2
    have hy2 : (trialCoord S z b x).2 = 0 :=
      (mul_eq_zero.mp hv2).resolve_left (ne_of_gt (abProfile_pos _))
    dsimp [trialCoord, Mat2.act] at hy2
    linarith

/-- Centered anisotropy map `z ↦ anisotropyPair S z (weinbergerCenter S z)`. -/
def anisotropyMap {Ω : Set Plane} (S : DirichletFirst3Spectrum Ω) (z : Plane) : Plane :=
  anisotropyPair S z (weinbergerCenter S z)

lemma continuousOn_anisotropyMap {Ω : Set Plane} (S : DirichletFirst3Spectrum Ω) :
    ContinuousOn (anisotropyMap S) {z : Plane | z.1 ^ 2 + z.2 ^ 2 < 1} :=
  continuousOn_comp2 (F := anisotropyPair S) (continuous_anisotropyPair S) continuousOn_id (continuousOn_weinbergerCenter S)

/-- By subsequence compactness of `(z_n, weinbergerCenter S z_n)` as `|z_n| → 1⁻`, there exists a
strictly interior radius `r ∈ (0, 1)` on whose boundary circle `z · anisotropyMap S z > 0`. -/
lemma exists_radius_anisotropyMap_outward {Ω : Set Plane} (S : DirichletFirst3Spectrum Ω) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      ∀ z : Plane, z.1 ^ 2 + z.2 ^ 2 = r ^ 2 → 0 < euclidDot z (anisotropyMap S z) := by
  by_contra hno
  push Not at hno
  let rn : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  have hrn_bounds : ∀ n : ℕ, 0 < rn n ∧ rn n < 1 := by
    intro n
    have hden : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv_pos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have hdiv_lt : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (by linarith)).mpr hden
    exact ⟨by dsimp [rn]; linarith, by dsimp [rn]; linarith⟩
  have hex : ∀ n : ℕ, ∃ z : Plane,
      z.1 ^ 2 + z.2 ^ 2 = (rn n) ^ 2 ∧ euclidDot z (anisotropyMap S z) ≤ 0 :=
    fun n => hno (rn n) (hrn_bounds n).1 (hrn_bounds n).2
  let zn : ℕ → Plane := fun n => (hex n).choose
  have hzn_norm : ∀ n : ℕ, (zn n).1 ^ 2 + (zn n).2 ^ 2 = (rn n) ^ 2 :=
    fun n => (hex n).choose_spec.1
  have hzn_le : ∀ n : ℕ, (zn n).1 ^ 2 + (zn n).2 ^ 2 ≤ 1 := by
    intro n
    rw [hzn_norm n]
    have hb := hrn_bounds n
    nlinarith
  have hzn_dot : ∀ n : ℕ, euclidDot (zn n) (anisotropyMap S (zn n)) ≤ 0 :=
    fun n => (hex n).choose_spec.2
  let bn : ℕ → Plane := fun n => weinbergerCenter S (zn n)
  let Kz : Set Plane := {z : Plane | z.1 ^ 2 + z.2 ^ 2 ≤ 1}
  let Kb : Set Plane := {b : Plane | b.1 ^ 2 + b.2 ^ 2 ≤ (weinbergerRadius S) ^ 2}
  have hBpos : 0 < weinbergerRadius S := (weinbergerCenter_spec S (hzn_le 0)).1
  have hKz_compact : IsCompact Kz := by
    refine (isCompact_closedBall (0 : Plane) 1).of_isClosed_subset
      (isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const)
      (fun z hz => ?_)
    rw [Metric.mem_closedBall, Prod.dist_eq]
    simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, Real.dist_eq]
    exact max_le
      ((abs_le.mpr (abs_le_of_sq_le_sq' (by dsimp [Kz] at hz; nlinarith [sq_nonneg z.2]) zero_le_one)))
      ((abs_le.mpr (abs_le_of_sq_le_sq' (by dsimp [Kz] at hz; nlinarith [sq_nonneg z.1]) zero_le_one)))
  have hKb_compact : IsCompact Kb := by
    refine (isCompact_closedBall (0 : Plane) (weinbergerRadius S)).of_isClosed_subset
      (isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const)
      (fun b hb => ?_)
    rw [Metric.mem_closedBall, Prod.dist_eq]
    simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, Real.dist_eq]
    exact max_le
      ((abs_le.mpr (abs_le_of_sq_le_sq' (by dsimp [Kb] at hb; nlinarith [sq_nonneg b.2]) hBpos.le)))
      ((abs_le.mpr (abs_le_of_sq_le_sq' (by dsimp [Kb] at hb; nlinarith [sq_nonneg b.1]) hBpos.le)))
  have hmem : ∀ n : ℕ, (zn n, bn n) ∈ Kz ×ˢ Kb :=
    fun n => ⟨hzn_le n, (weinbergerCenter_spec S (hzn_le n)).2.1⟩
  obtain ⟨⟨zStar, bStar⟩, _, φ, hφ_mono, hφ_lim⟩ :=
    (hKz_compact.prod hKb_compact).tendsto_subseq hmem
  have hrn_tendsto : Tendsto rn atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hinv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      (h1.comp (tendsto_add_atTop_nat 1)).congr (fun n => by dsimp; push_cast; ring)
    simpa [rn] using tendsto_const_nhds.sub hinv
  have hzStar_norm : zStar.1 ^ 2 + zStar.2 ^ 2 = 1 := by
    have hfz : Tendsto (fun k => zn (φ k)) atTop (𝓝 zStar) :=
      tendsto_comp1 continuous_fst hφ_lim
    have hlhs : Tendsto (fun k => (zn (φ k)).1 ^ 2 + (zn (φ k)).2 ^ 2) atTop
        (𝓝 (zStar.1 ^ 2 + zStar.2 ^ 2)) :=
      ((tendsto_comp1 continuous_fst hfz).pow 2).add ((tendsto_comp1 continuous_snd hfz).pow 2)
    have hrsub : Tendsto (fun k => rn (φ k)) atTop (𝓝 1) :=
      hrn_tendsto.comp hφ_mono.tendsto_atTop
    have hrhs : Tendsto (fun k => (rn (φ k)) ^ 2) atTop (𝓝 (1 ^ 2)) := hrsub.pow 2
    have heq : (fun k => (zn (φ k)).1 ^ 2 + (zn (φ k)).2 ^ 2) = fun k => (rn (φ k)) ^ 2 :=
      funext (fun k => hzn_norm (φ k))
    rw [heq] at hlhs
    simpa only [one_pow] using tendsto_nhds_unique hlhs hrhs
  have hφ_z : Tendsto (fun k => zn (φ k)) atTop (𝓝 zStar) :=
    tendsto_comp1 continuous_fst hφ_lim
  have hφ_b : Tendsto (fun k => bn (φ k)) atTop (𝓝 bStar) :=
    tendsto_comp1 continuous_snd hφ_lim
  have hmom_star : firstMomentPair S zStar bStar = (0, 0) := by
    have hlim : Tendsto (fun k => firstMomentPair S (zn (φ k)) (bn (φ k))) atTop
        (𝓝 (firstMomentPair S zStar bStar)) :=
      tendsto_comp2 (continuous_firstMomentPair S) hφ_z hφ_b
    have hzero : ∀ k : ℕ, firstMomentPair S (zn (φ k)) (bn (φ k)) = (0, 0) := by
      intro k
      have hs := (weinbergerCenter_spec S (hzn_le (φ k))).2.2.2
      exact Prod.ext hs.1 hs.2
    have hconst : Tendsto (fun k => firstMomentPair S (zn (φ k)) (bn (φ k))) atTop (𝓝 (0, 0)) :=
      tendsto_const_nhds.congr (fun k => (hzero k).symm)
    exact tendsto_nhds_unique hlim hconst
  have hdot_le : euclidDot zStar (anisotropyPair S zStar bStar) ≤ 0 := by
    have han_lim : Tendsto (fun k => anisotropyPair S (zn (φ k)) (bn (φ k))) atTop
        (𝓝 (anisotropyPair S zStar bStar)) :=
      tendsto_comp2 (continuous_anisotropyPair S) hφ_z hφ_b
    have hlim : Tendsto (fun k => euclidDot (zn (φ k)) (anisotropyPair S (zn (φ k)) (bn (φ k))))
        atTop (𝓝 (euclidDot zStar (anisotropyPair S zStar bStar))) :=
      ((tendsto_comp1 continuous_fst hφ_z).mul (tendsto_comp1 continuous_fst han_lim)).add
        ((tendsto_comp1 continuous_snd hφ_z).mul (tendsto_comp1 continuous_snd han_lim))
    exact le_of_tendsto hlim (Eventually.of_forall (fun k => hzn_dot (φ k)))
  have hout := boundary_outward_of_zero_firstMoment S hzStar_norm hmom_star
  linarith

/-- **Topological Existence of an Isotropic-Mass Trial Point**: there exists `zStar` inside the
open unit disk (`zStar.1² + zStar.2² < 1`) whose Weinberger-centered trial vector field has
isotropic `u₁²`-weighted covariance (`anisotropyMap S zStar = (0, 0)`). -/
theorem exists_isotropic_diskPoint {Ω : Set Plane} (S : DirichletFirst3Spectrum Ω) :
    ∃ zStar : Plane, zStar.1 ^ 2 + zStar.2 ^ 2 < 1 ∧ anisotropyMap S zStar = (0, 0) := by
  obtain ⟨r, hr_pos, hr_lt1, hout⟩ := exists_radius_anisotropyMap_outward S
  have hsub : {z : Plane | z.1 ^ 2 + z.2 ^ 2 ≤ r ^ 2} ⊆ {z : Plane | z.1 ^ 2 + z.2 ^ 2 < 1} := by
    intro z hz
    dsimp at hz ⊢
    nlinarith
  obtain ⟨zStar, hz_lt_r, hz_zero⟩ := exists_zero_of_radial_outward_on_disk hr_pos
    ((continuousOn_anisotropyMap S).mono hsub) hout
  exact ⟨zStar, hsub hz_lt_r.le, hz_zero⟩

/-! ### 5. Trig-Free $SO(2)$ Diagonalization and Chain-Rule Energy Density -/

private lemma mat2_mul_assoc (A B C : Mat2) : (A.mul B).mul C = A.mul (B.mul C) := by
  dsimp [Mat2.mul]; congr 1 <;> ring

private lemma mat2_transpose_mul (A B : Mat2) :
    (A.mul B).transpose = B.transpose.mul A.transpose := by
  dsimp [Mat2.mul, Mat2.transpose]; congr 1 <;> ring

private lemma mat2_det_mul (A B : Mat2) : (A.mul B).det = A.det * B.det := by
  dsimp [Mat2.mul, Mat2.det]; ring

/-- Principal-axis rescaled coordinate `y(x) = σ T x - b`. -/
def diagCoord (σ : ℝ) (T : Mat2) (b x : Plane) : Plane :=
  (σ * (T.act x).1 - b.1, σ * (T.act x).2 - b.2)

lemma contDiff_diagCoord (σ : ℝ) (T : Mat2) (b : Plane) :
    ContDiff ℝ 1 (diagCoord σ T b) := by
  unfold diagCoord Mat2.act
  exact ContDiff.prodMk
    ((contDiff_const.mul ((contDiff_const.mul contDiff_fst).add
      (contDiff_const.mul contDiff_snd))).sub contDiff_const)
    ((contDiff_const.mul ((contDiff_const.mul contDiff_fst).add
      (contDiff_const.mul contDiff_snd))).sub contDiff_const)

lemma hasFDerivAt_diagCoord (σ : ℝ) (T : Mat2) (b x : Plane) :
    HasFDerivAt (diagCoord σ T b)
      (((σ * T.m11) • fst ℝ ℝ ℝ + (σ * T.m12) • snd ℝ ℝ ℝ).prod
       ((σ * T.m21) • fst ℝ ℝ ℝ + (σ * T.m22) • snd ℝ ℝ ℝ)) x := by
  have h1 : HasFDerivAt (fun p : Plane => σ * (T.m11 * p.1 + T.m12 * p.2) - b.1)
      ((σ * T.m11) • fst ℝ ℝ ℝ + (σ * T.m12) • snd ℝ ℝ ℝ) x := by
    have ha := ((((fst ℝ ℝ ℝ).hasFDerivAt (x := x)).const_mul T.m11).add
      (((snd ℝ ℝ ℝ).hasFDerivAt (x := x)).const_mul T.m12)).const_mul σ |>.sub_const b.1
    refine ha.congr_fderiv (ContinuousLinearMap.ext (fun v => ?_))
    simp [smul_eq_mul]; ring
  have h2 : HasFDerivAt (fun p : Plane => σ * (T.m21 * p.1 + T.m22 * p.2) - b.2)
      ((σ * T.m21) • fst ℝ ℝ ℝ + (σ * T.m22) • snd ℝ ℝ ℝ) x := by
    have ha := ((((fst ℝ ℝ ℝ).hasFDerivAt (x := x)).const_mul T.m21).add
      (((snd ℝ ℝ ℝ).hasFDerivAt (x := x)).const_mul T.m22)).const_mul σ |>.sub_const b.2
    refine ha.congr_fderiv (ContinuousLinearMap.ext (fun v => ?_))
    simp [smul_eq_mul]; ring
  exact h1.prodMk h2

lemma planeGrad_comp_diagCoord {H : Plane → ℝ} (hH : ContDiff ℝ 1 H)
    (σ : ℝ) (T : Mat2) (b x : Plane) :
    planeGrad (fun p => H (diagCoord σ T b p)) x =
      (σ * (T.m11 * (planeGrad H (diagCoord σ T b x)).1 +
            T.m21 * (planeGrad H (diagCoord σ T b x)).2),
       σ * (T.m12 * (planeGrad H (diagCoord σ T b x)).1 +
            T.m22 * (planeGrad H (diagCoord σ T b x)).2)) := by
  set y := diagCoord σ T b x
  have hdH : HasFDerivAt H (fderiv ℝ H y) y :=
    (hH.differentiable one_ne_zero y).hasFDerivAt
  have hcomp : HasFDerivAt (fun p => H (diagCoord σ T b p)) _ x :=
    hdH.comp x (hasFDerivAt_diagCoord σ T b x)
  unfold planeGrad
  rw [hcomp.fderiv]
  have hlin : ∀ (L : Plane →L[ℝ] ℝ) (a c : ℝ),
      L (a, c) = a * L (1, 0) + c * L (0, 1) := by
    intro L a c
    have hdec : (a, c) = a • ((1 : ℝ), (0 : ℝ)) + c • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hdec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ext
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, mul_one, mul_zero, add_zero]
    rw [hlin (fderiv ℝ H y) (σ * T.m11) (σ * T.m21)]
    ring
  · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, mul_one, mul_zero, zero_add]
    rw [hlin (fderiv ℝ H y) (σ * T.m12) (σ * T.m22)]
    ring

/-- Trig-free half-angle `SO(2)` parameters `(c, s)` diagonalizing `((1 - z₁, z₂), (z₂, 1 + z₁))`
to `diag(1 - |z|, 1 + |z|)`. -/
private lemma exists_so2_half_angle (z : Plane) :
    let h := Real.sqrt (z.1 ^ 2 + z.2 ^ 2)
    ∃ c s : ℝ,
      c ^ 2 + s ^ 2 = 1 ∧
      h * (c ^ 2 - s ^ 2) = z.1 ∧
      2 * h * c * s = z.2 := by
  intro h
  have hh_nn : 0 ≤ h := Real.sqrt_nonneg _
  have hh_sq : h ^ 2 = z.1 ^ 2 + z.2 ^ 2 := Real.sq_sqrt (by positivity)
  by_cases hh0 : h = 0
  · have hz1 : z.1 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2, hh_sq, hh0]
    have hz2 : z.2 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2, hh_sq, hh0]
    exact ⟨1, 0, by norm_num, by simp [hh0, hz1], by simp [hh0, hz2]⟩
  · have hh_pos : 0 < h := lt_of_le_of_ne hh_nn (Ne.symm hh0)
    by_cases hsum0 : h + z.1 = 0
    · have hz1 : z.1 = -h := by linarith
      have hz2 : z.2 = 0 := by nlinarith [sq_nonneg z.2, hh_sq, hz1]
      exact ⟨0, 1, by norm_num, by rw [hz1]; ring, by simp [hz2]⟩
    · have hsum_nn : 0 ≤ h + z.1 := by
        have hle : z.1 ^ 2 ≤ h ^ 2 := by nlinarith [sq_nonneg z.2, hh_sq]
        have habs := (abs_le_of_sq_le_sq' hle hh_pos.le).1
        linarith
      have hsum_pos : 0 < h + z.1 := lt_of_le_of_ne hsum_nn (Ne.symm hsum0)
      let ρ : ℝ := Real.sqrt (2 * h * (h + z.1))
      have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (by positivity)
      have hρ_ne : ρ ≠ 0 := ne_of_gt hρ_pos
      have hρ_sq : ρ ^ 2 = 2 * h * (h + z.1) := Real.sq_sqrt (by positivity)
      refine ⟨(h + z.1) / ρ, z.2 / ρ, ?_, ?_, ?_⟩
      · field_simp [hρ_ne]
        rw [hρ_sq]
        linear_combination -hh_sq
      · field_simp [hρ_ne]
        rw [hρ_sq]
        linear_combination h * hh_sq
      · field_simp [hρ_ne]
        rw [hρ_sq]

/-- **Main Diagonalized Isotropic-Mass Trial Existence Theorem**:
For every bounded open planar domain `Ω ⊂ ℝ²` and `S : DirichletFirst3Spectrum Ω`, there exist an
anisotropy parameter `h ∈ [0, 1)`, an invertible matrix `T : Mat2` (`det T > 0`) with
`T Tᵀ = diag(1 - h, 1 + h)`, a shift `b : Plane`, and a total variance `G > 0` such that the
`x`-coordinate trial pair `f_i(x) = F_i(σ T x - b)` (`i = 1, 2`) is `C¹(ℝ²)`, `u₁²`-centered,
`u₁²`-isotropic with variance `(G / 2) I₂`, and has exact `x`-gradient trace density given by the
smooth squared-radius formula in `y = σ T x - b`. -/
theorem exists_diagonalized_isotropic_abTrial {Ω : Set Plane} (S : DirichletFirst3Spectrum Ω) :
    ∃ (h : ℝ) (T : Mat2) (b : Plane) (G : ℝ),
      0 ≤ h ∧ h < 1 ∧
      0 < T.det ∧
      T.mul T.transpose = { m11 := 1 - h, m12 := 0, m21 := 0, m22 := 1 + h } ∧
      0 < G ∧
      let y : Plane → Plane := diagCoord (ppwScale S) T b
      let f₁ : Plane → ℝ := fun x => (abVec (y x)).1
      let f₂ : Plane → ℝ := fun x => (abVec (y x)).2
      ContDiff ℝ 1 f₁ ∧
      ContDiff ℝ 1 f₂ ∧
      G = (∫ x : Plane, ((f₁ x) ^ 2 + (f₂ x) ^ 2) * (S.u1 x) ^ 2) ∧
      (∫ x : Plane, f₁ x * (S.u1 x) ^ 2 = 0) ∧
      (∫ x : Plane, f₂ x * (S.u1 x) ^ 2 = 0) ∧
      (∫ x : Plane, (f₁ x) ^ 2 * (S.u1 x) ^ 2 = G / 2) ∧
      (∫ x : Plane, (f₂ x) ^ 2 * (S.u1 x) ^ 2 = G / 2) ∧
      (∫ x : Plane, (f₁ x * f₂ x) * (S.u1 x) ^ 2 = 0) ∧
      (∫ x : Plane, ((f₁ x) ^ 2 - (f₂ x) ^ 2) * (S.u1 x) ^ 2 = 0) ∧
      (∀ x : Plane,
        let t := (y x).1 ^ 2 + (y x).2 ^ 2
        euclidDot (planeGrad f₁ x) (planeGrad f₁ x) +
          euclidDot (planeGrad f₂ x) (planeGrad f₂ x) =
          (ppwScale S) ^ 2 *
            ((abProfile t) ^ 2 + (abProfile t + 2 * t * abProfileDeriv t) ^ 2 +
              4 * h * ((y x).2 ^ 2 - (y x).1 ^ 2) * abProfileDeriv t *
                (abProfile t + t * abProfileDeriv t))) := by
  obtain ⟨z, hz_lt, haniso⟩ := exists_isotropic_diskPoint S
  let b₀ : Plane := weinbergerCenter S z
  have hmom := (weinbergerCenter_spec S hz_lt.le).2.2.2
  have haniso1 :
      ∫ x : Plane,
        ((abVec (trialCoord S z b₀ x)).2 ^ 2 - (abVec (trialCoord S z b₀ x)).1 ^ 2) *
          (S.u1 x) ^ 2 = 0 :=
    congrArg Prod.fst haniso
  have haniso2 :
      ∫ x : Plane,
        (2 * (abVec (trialCoord S z b₀ x)).1 * (abVec (trialCoord S z b₀ x)).2) *
          (S.u1 x) ^ 2 = 0 :=
    congrArg Prod.snd haniso
  let h : ℝ := Real.sqrt (z.1 ^ 2 + z.2 ^ 2)
  have hh_nn : 0 ≤ h := Real.sqrt_nonneg _
  have hh_lt : h < 1 := by
    dsimp [h]
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by positivity) hz_lt
  have hh_sq : h ^ 2 = z.1 ^ 2 + z.2 ^ 2 := Real.sq_sqrt (by positivity)
  obtain ⟨c, s, hcs, hcos2, hsin2⟩ := exists_so2_half_angle z
  let Q : Mat2 := { m11 := c, m12 := -s, m21 := s, m22 := c }
  let T : Mat2 := Q.mul (diskMatB z)
  let b : Plane := Q.act b₀
  have hQ_det : Q.det = 1 := by dsimp [Q, Mat2.det]; linear_combination hcs
  have hT_det : 0 < T.det := by
    dsimp [T]
    rw [mat2_det_mul, hQ_det, one_mul]
    exact diskMatB_det_pos hz_lt
  let Az : Mat2 := { m11 := 1 - z.1, m12 := z.2, m21 := z.2, m22 := 1 + z.1 }
  have hQAQt : Q.mul (Az.mul Q.transpose) =
        { m11 := 1 - h, m12 := 0, m21 := 0, m22 := 1 + h } := by
    have hcos2' : h * (c ^ 2 - s ^ 2) = z.1 := hcos2
    have hsin2' : 2 * h * c * s = z.2 := hsin2
    dsimp [Q, Az, Mat2.mul, Mat2.transpose]
    by_cases hh0 : h = 0
    · have hz1 : z.1 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2, hh_sq, hh0]
      have hz2 : z.2 = 0 := by nlinarith [sq_nonneg z.1, sq_nonneg z.2, hh_sq, hh0]
      rw [hh0, hz1, hz2]
      congr 1
      · linear_combination hcs
      · ring
      · ring
      · linear_combination hcs
    · congr 1
      · apply mul_left_cancel₀ hh0
        linear_combination h * hcs - z.1 * hcos2' - z.2 * hsin2' + hh_sq
      · apply mul_left_cancel₀ hh0
        linear_combination z.2 * hcos2' - z.1 * hsin2'
      · apply mul_left_cancel₀ hh0
        linear_combination z.2 * hcos2' - z.1 * hsin2'
      · apply mul_left_cancel₀ hh0
        linear_combination h * hcs + z.1 * hcos2' + z.2 * hsin2' - hh_sq
  have hTTt : T.mul T.transpose = { m11 := 1 - h, m12 := 0, m21 := 0, m22 := 1 + h } := by
    have hBsym : (diskMatB z).transpose = diskMatB z := rfl
    calc
      T.mul T.transpose
        = (Q.mul (diskMatB z)).mul ((diskMatB z).transpose.mul Q.transpose) := by
            dsimp [T]; rw [mat2_transpose_mul]
      _ = Q.mul (((diskMatB z).mul (diskMatB z)).mul Q.transpose) := by
            rw [hBsym, mat2_mul_assoc, mat2_mul_assoc]
      _ = { m11 := 1 - h, m12 := 0, m21 := 0, m22 := 1 + h } := by
            rw [diskMatB_sq_eq hz_lt.le]; exact hQAQt
  let y : Plane → Plane := diagCoord (ppwScale S) T b
  let f₁ : Plane → ℝ := fun x => (abVec (y x)).1
  let f₂ : Plane → ℝ := fun x => (abVec (y x)).2
  let G : ℝ := ∫ x : Plane, ((f₁ x) ^ 2 + (f₂ x) ^ 2) * (S.u1 x) ^ 2
  have hy_eq : ∀ x : Plane, y x = Q.act (trialCoord S z b₀ x) := by
    intro x
    ext <;> dsimp [y, diagCoord, trialCoord, T, b, Mat2.mul, Mat2.act] <;> ring
  have hF_rot : ∀ x : Plane, (f₁ x, f₂ x) = Q.act (abVec (trialCoord S z b₀ x)) := by
    intro x
    have heq := abVec_orth_equivariant Q
      (by dsimp [Q]; linear_combination hcs)
      (by dsimp [Q]; linear_combination hcs)
      (by dsimp [Q]; ring)
      (trialCoord S z b₀ x)
    dsimp [f₁, f₂]
    rw [hy_eq x, heq]
  have hf₁_cd : ContDiff ℝ 1 f₁ := contDiff_abVec_fst.comp (contDiff_diagCoord _ _ _)
  have hf₂_cd : ContDiff ℝ 1 f₂ := contDiff_abVec_snd.comp (contDiff_diagCoord _ _ _)
  have hG_pos : 0 < G := by
    have hrow1_ne : T.m11 ≠ 0 ∨ T.m12 ≠ 0 := by
      by_contra h0; push Not at h0
      have hd0 : T.det = 0 := by dsimp [Mat2.det]; rw [h0.1, h0.2]; ring
      linarith
    have hσ_ne : ppwScale S ≠ 0 := ne_of_gt (ppwScale_pos S)
    refine integral_pos_of_cont_nonneg_zero_on_line S
      ((hf₁_cd.continuous.pow 2).add (hf₂_cd.continuous.pow 2))
      (fun x => by positivity)
      (c₁ := ppwScale S * T.m11) (c₂ := ppwScale S * T.m12) (c₀ := b.1)
      (hrow1_ne.imp (mul_ne_zero hσ_ne) (mul_ne_zero hσ_ne))
      (fun x hx0 => ?_)
    have hf10 : f₁ x = 0 := by nlinarith [sq_nonneg (f₁ x), sq_nonneg (f₂ x)]
    dsimp [f₁, abVec] at hf10
    have hy10 : (y x).1 = 0 := (mul_eq_zero.mp hf10).resolve_left (ne_of_gt (abProfile_pos _))
    dsimp [y, diagCoord, Mat2.act] at hy10
    linarith
  have hi_g1 := integrable_cont_mul_u1Sq S
    ((continuous_abVec_fst_trialCoord S z b₀))
  have hi_g2 := integrable_cont_mul_u1Sq S
    ((continuous_abVec_snd_trialCoord S z b₀))
  have hc_g1 : Continuous (fun x : Plane => (abVec (trialCoord S z b₀ x)).1) :=
    (continuous_abVec_fst_trialCoord S z b₀)
  have hc_g2 : Continuous (fun x : Plane => (abVec (trialCoord S z b₀ x)).2) :=
    (continuous_abVec_snd_trialCoord S z b₀)
  have hi_a1 := integrable_cont_mul_u1Sq S (g := fun x => (abVec (trialCoord S z b₀ x)).2 ^ 2 - (abVec (trialCoord S z b₀ x)).1 ^ 2) ((hc_g2.pow 2).sub (hc_g1.pow 2))
  have hi_a2 := integrable_cont_mul_u1Sq S (g := fun x => 2 * (abVec (trialCoord S z b₀ x)).1 * (abVec (trialCoord S z b₀ x)).2) (((continuous_const : Continuous (fun _ : Plane => (2 : ℝ))).mul hc_g1).mul hc_g2)
  have hmean₁ : ∫ x : Plane, f₁ x * (S.u1 x) ^ 2 = 0 := by
    have heq : (fun x : Plane => f₁ x * (S.u1 x) ^ 2) =
        fun x => c * ((abVec (trialCoord S z b₀ x)).1 * (S.u1 x) ^ 2) +
                 (-s) * ((abVec (trialCoord S z b₀ x)).2 * (S.u1 x) ^ 2) := by
      ext x
      have hx := congrArg Prod.fst (hF_rot x)
      dsimp [Q, Mat2.act] at hx
      rw [hx]; ring
    rw [heq, integral_add (hi_g1.const_mul c) (hi_g2.const_mul (-s)),
      integral_const_mul, integral_const_mul, hmom.1, hmom.2]
    ring
  have hmean₂ : ∫ x : Plane, f₂ x * (S.u1 x) ^ 2 = 0 := by
    have heq : (fun x : Plane => f₂ x * (S.u1 x) ^ 2) =
        fun x => s * ((abVec (trialCoord S z b₀ x)).1 * (S.u1 x) ^ 2) +
                 c * ((abVec (trialCoord S z b₀ x)).2 * (S.u1 x) ^ 2) := by
      ext x
      have hx := congrArg Prod.snd (hF_rot x)
      dsimp [Q, Mat2.act] at hx
      rw [hx]; ring
    rw [heq, integral_add (hi_g1.const_mul s) (hi_g2.const_mul c),
      integral_const_mul, integral_const_mul, hmom.1, hmom.2]
    ring
  have hdiff_zero : ∫ x : Plane, ((f₁ x) ^ 2 - (f₂ x) ^ 2) * (S.u1 x) ^ 2 = 0 := by
    have heq : (fun x : Plane => ((f₁ x) ^ 2 - (f₂ x) ^ 2) * (S.u1 x) ^ 2) =
        fun x => (-(c ^ 2 - s ^ 2)) *
                   (((abVec (trialCoord S z b₀ x)).2 ^ 2 -
                     (abVec (trialCoord S z b₀ x)).1 ^ 2) * (S.u1 x) ^ 2) +
                 (-2 * c * s) *
                   ((2 * (abVec (trialCoord S z b₀ x)).1 *
                     (abVec (trialCoord S z b₀ x)).2) * (S.u1 x) ^ 2) := by
      ext x
      have hx1 := congrArg Prod.fst (hF_rot x)
      have hx2 := congrArg Prod.snd (hF_rot x)
      dsimp [Q, Mat2.act] at hx1 hx2
      rw [hx1, hx2]; ring
    rw [heq, integral_add (hi_a1.const_mul _) (hi_a2.const_mul _),
      integral_const_mul, integral_const_mul, haniso1, haniso2]
    ring
  have hmass₁₂ : ∫ x : Plane, (f₁ x * f₂ x) * (S.u1 x) ^ 2 = 0 := by
    have heq : (fun x : Plane => (f₁ x * f₂ x) * (S.u1 x) ^ 2) =
        fun x => (-c * s) *
                   (((abVec (trialCoord S z b₀ x)).2 ^ 2 -
                     (abVec (trialCoord S z b₀ x)).1 ^ 2) * (S.u1 x) ^ 2) +
                 ((c ^ 2 - s ^ 2) / 2) *
                   ((2 * (abVec (trialCoord S z b₀ x)).1 *
                     (abVec (trialCoord S z b₀ x)).2) * (S.u1 x) ^ 2) := by
      ext x
      have hx1 := congrArg Prod.fst (hF_rot x)
      have hx2 := congrArg Prod.snd (hF_rot x)
      dsimp [Q, Mat2.act] at hx1 hx2
      rw [hx1, hx2]; ring
    rw [heq, integral_add (hi_a1.const_mul _) (hi_a2.const_mul _),
      integral_const_mul, integral_const_mul, haniso1, haniso2]
    ring
  have hi_f1sq := integrable_cont_mul_u1Sq S (g := fun x => (f₁ x) ^ 2) (hf₁_cd.continuous.pow 2)
  have hi_f2sq := integrable_cont_mul_u1Sq S (g := fun x => (f₂ x) ^ 2) (hf₂_cd.continuous.pow 2)
  have hsum_f12 :
      (∫ x : Plane, (f₁ x) ^ 2 * (S.u1 x) ^ 2) + (∫ x : Plane, (f₂ x) ^ 2 * (S.u1 x) ^ 2) = G := by
    dsimp [G]
    rw [← integral_add hi_f1sq hi_f2sq]
    congr 1; ext x; ring
  have hsub_f12 :
      (∫ x : Plane, (f₁ x) ^ 2 * (S.u1 x) ^ 2) - (∫ x : Plane, (f₂ x) ^ 2 * (S.u1 x) ^ 2) = 0 := by
    rw [← integral_sub hi_f1sq hi_f2sq, ← hdiff_zero]
    congr 1; ext x; ring
  have hmass₁ : ∫ x : Plane, (f₁ x) ^ 2 * (S.u1 x) ^ 2 = G / 2 := by linarith
  have hmass₂ : ∫ x : Plane, (f₂ x) ^ 2 * (S.u1 x) ^ 2 = G / 2 := by linarith
  have hgrad_trace : ∀ x : Plane,
      let t := (y x).1 ^ 2 + (y x).2 ^ 2
      euclidDot (planeGrad f₁ x) (planeGrad f₁ x) +
        euclidDot (planeGrad f₂ x) (planeGrad f₂ x) =
        (ppwScale S) ^ 2 *
          ((abProfile t) ^ 2 + (abProfile t + 2 * t * abProfileDeriv t) ^ 2 +
            4 * h * ((y x).2 ^ 2 - (y x).1 ^ 2) * abProfileDeriv t *
              (abProfile t + t * abProfileDeriv t)) := by
    intro x
    have hm11 : T.m11 ^ 2 + T.m12 ^ 2 = 1 - h := by
      have h1 := congrArg Mat2.m11 hTTt; dsimp [Mat2.mul, Mat2.transpose] at h1; linarith
    have hm12 : T.m11 * T.m21 + T.m12 * T.m22 = 0 := by
      have h1 := congrArg Mat2.m12 hTTt; dsimp [Mat2.mul, Mat2.transpose] at h1; linarith
    have hm22 : T.m21 ^ 2 + T.m22 ^ 2 = 1 + h := by
      have h1 := congrArg Mat2.m22 hTTt; dsimp [Mat2.mul, Mat2.transpose] at h1; linarith
    have hpg1 := planeGrad_comp_diagCoord contDiff_abVec_fst (ppwScale S) T b x
    have hpg2 := planeGrad_comp_diagCoord contDiff_abVec_snd (ppwScale S) T b x
    change euclidDot (planeGrad (fun p => (abVec (diagCoord (ppwScale S) T b p)).1) x) _ +
      euclidDot (planeGrad (fun p => (abVec (diagCoord (ppwScale S) T b p)).2) x) _ = _
    rw [hpg1, hpg2, planeGrad_abVec_fst (diagCoord (ppwScale S) T b x),
      planeGrad_abVec_snd (diagCoord (ppwScale S) T b x)]
    set yx := diagCoord (ppwScale S) T b x
    set t := yx.1 ^ 2 + yx.2 ^ 2
    set p11 := abProfile t + 2 * yx.1 ^ 2 * abProfileDeriv t
    set p12 := 2 * yx.1 * yx.2 * abProfileDeriv t
    set p22 := abProfile t + 2 * yx.2 ^ 2 * abProfileDeriv t
    dsimp only [euclidDot]
    calc
      (ppwScale S * (T.m11 * p11 + T.m21 * p12)) * (ppwScale S * (T.m11 * p11 + T.m21 * p12)) +
          (ppwScale S * (T.m12 * p11 + T.m22 * p12)) * (ppwScale S * (T.m12 * p11 + T.m22 * p12)) +
        ((ppwScale S * (T.m11 * p12 + T.m21 * p22)) * (ppwScale S * (T.m11 * p12 + T.m21 * p22)) +
          (ppwScale S * (T.m12 * p12 + T.m22 * p22)) * (ppwScale S * (T.m12 * p12 + T.m22 * p22)))
        = (ppwScale S) ^ 2 *
            ((T.m11 ^ 2 + T.m12 ^ 2) * (p11 ^ 2 + p12 ^ 2) +
              2 * (T.m11 * T.m21 + T.m12 * T.m22) * p12 * (p11 + p22) +
              (T.m21 ^ 2 + T.m22 ^ 2) * (p12 ^ 2 + p22 ^ 2)) := by ring
      _ = (ppwScale S) ^ 2 *
            ((1 - h) * (p11 ^ 2 + p12 ^ 2) + (1 + h) * (p12 ^ 2 + p22 ^ 2)) := by
            rw [hm11, hm12, hm22]; ring
      _ = (ppwScale S) ^ 2 *
            ((abProfile t) ^ 2 + (abProfile t + 2 * t * abProfileDeriv t) ^ 2 +
              4 * h * (yx.2 ^ 2 - yx.1 ^ 2) * abProfileDeriv t *
                (abProfile t + t * abProfileDeriv t)) := by
            dsimp [p11, p12, p22, t]; ring
  exact ⟨h, T, b, G, hh_nn, hh_lt, hT_det, hTTt, hG_pos, hf₁_cd, hf₂_cd, rfl,
    hmean₁, hmean₂, hmass₁, hmass₂, hmass₁₂, hdiff_zero, hgrad_trace⟩

end

end TruthMines.PPWEigenvalueSumConjecture
