module

public import TruthMines.Core.Geometry.Lorentzian.Ernst.DeSitterErnstReduction
public import TruthMines.Results.KerrDeSitterUniqueness.IntegralDivergence
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global 4D Mazur–de Sitter Boundary-Value Uniqueness (`Ric(g) = Λ g`, `Λ > 0`)

Integrates `DeSitterNative.native_de_sitter_mazur_comparison` across open orbit
rectangles `(a₁, b₁) × (a₂, b₂)` via compact interior subrectangle exhaustion
`[a₁ + δ, b₁ - δ] × [a₂ + δ, b₂ - δ]` (`δ → 0⁺`), so no artificial positivity of
`X`, `a₀`, or `a₁` on the degenerate horizon/axis boundary `∂([a₁, b₁] × [a₂, b₂])`
is ever required.

Because `Λ > 0` (`s = -2 Λ Ω < 0`) contributes the strictly positive cosmological
twist-difference density `+4 Λ Ω (Y₂ - Y₁)² / (X₁ X₂)` in addition to the
`SL(2, ℝ)/SO(2)` coset Frobenius norm square:
1. Vanishing asymptotic boundary Mazur flux as `δ → 0⁺` immediately forces
   **exact twist equality `Y₂ = Y₁`** and **identical matrix currents `J₂ = J₁`**
   at every interior point `(x, y) ∈ (a₁, b₁) × (a₂, b₂)`;
2. Consequently `X₂ / X₁` is globally constant on `(a₁, b₁) × (a₂, b₂)`, and
   agreement `X₂(p₀) = X₁(p₀)` at any single interior point `p₀` (or unit ratio at
   the axis) forces **`X₂ = X₁`, `Y₂ = Y₁`, `∂_x w₂ = ∂_x w₁`, and `∂_y w₂ = ∂_y w₁`**
   everywhere on `(a₁, b₁) × (a₂, b₂)`.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace TruthMines.Results.KerrDeSitterUniqueness

open Bundle MeasureTheory Matrix Set Filter
open scoped Manifold ContDiff Topology BigOperators Matrix.Norms.Frobenius
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.DeSitterNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate

local notation "I₀" => 𝓘(ℝ, SpacetimeModel)

/-- 2D Divergence Theorem on `[a₁ + δ, b₁ - δ] × [a₂ + δ, b₂ - δ]` with explicit boundary flux. -/
theorem shrunkRect_weightedDivergence_integral_eq_flux
    {a₁ b₁ a₂ b₂ δ : ℝ}
    (hδ₀ : 0 < δ) (h₁ : a₁ + δ ≤ b₁ - δ) (h₂ : a₂ + δ ≤ b₂ - δ)
    {w F : Fin 2 → OrbitPlane → ℝ}
    (hwF₀ : ContDiffOn ℝ 1 (fun p => w 0 p * F 0 p) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hwF₁ : ContDiffOn ℝ 1 (fun p => w 1 p * F 1 p) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂)) :
    (∫ p in orbitRect (a₁ + δ) (b₁ - δ) (a₂ + δ) (b₂ - δ),
      weightedDivergence directions w F p) =
      shrunkRectBoundaryFlux a₁ b₁ a₂ b₂ w F δ := by
  let U := Ioo a₁ b₁ ×ˢ Ioo a₂ b₂
  have hO : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hSub : orbitRect (a₁ + δ) (b₁ - δ) (a₂ + δ) (b₂ - δ) ⊆ U := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
  let G₀ : OrbitPlane → ℝ := fun p => w 0 p * F 0 p
  let G₁ : OrbitPlane → ℝ := fun p => w 1 p * F 1 p
  have hdiv_eq : ∀ p : OrbitPlane,
      weightedDivergence directions w F p = dxConformal G₀ p + dyConformal G₁ p := by
    intro p; unfold weightedDivergence dxConformal dyConformal G₀ G₁; rw [Fin.sum_univ_two]; rfl
  have hi₀ : IntegrableOn (dxConformal G₀) (orbitRect (a₁ + δ) (b₁ - δ) (a₂ + δ) (b₂ - δ)) volume :=
    ((contDiffOn_dxConformal (k := 0) hO hwF₀).continuousOn.mono hSub).integrableOn_compact
      (orbitRect_isCompact _ _ _ _)
  have hi₁ : IntegrableOn (dyConformal G₁) (orbitRect (a₁ + δ) (b₁ - δ) (a₂ + δ) (b₂ - δ)) volume :=
    ((contDiffOn_dyConformal (k := 0) hO hwF₁).continuousOn.mono hSub).integrableOn_compact
      (orbitRect_isCompact _ _ _ _)
  simp_rw [hdiv_eq]
  rw [integral_add hi₀ hi₁,
    rect_integral_dxConformal_eq_boundary h₁ h₂ hO hSub hwF₀,
    rect_integral_dyConformal_eq_boundary h₁ h₂ hO hSub hwF₁]
  rfl

/-- Exhaustion vanishing principle on `(a₁, b₁) × (a₂, b₂)`:
Any continuous nonnegative divergence `weightedDivergence directions w F ≥ 0` on
`Ioo a₁ b₁ ×ˢ Ioo a₂ b₂` whose shrunk-rectangle boundary flux tends to `0` along `δ → 0⁺`
vanishes identically at every interior point `p ∈ (a₁, b₁) × (a₂, b₂)`. -/
theorem nonneg_weightedDivergence_eq_zero_of_shrunkFlux_tendsto_zero
    {a₁ b₁ a₂ b₂ : ℝ}
    {w F : Fin 2 → OrbitPlane → ℝ}
    (hwF₀ : ContDiffOn ℝ 1 (fun p => w 0 p * F 0 p) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hwF₁ : ContDiffOn ℝ 1 (fun p => w 1 p * F 1 p) (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂))
    (hNonneg : ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, 0 ≤ weightedDivergence directions w F p)
    (hFlux : Tendsto (shrunkRectBoundaryFlux a₁ b₁ a₂ b₂ w F) (𝓝[>] 0) (𝓝 0)) :
    ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, weightedDivergence directions w F p = 0 := by
  let U := Ioo a₁ b₁ ×ˢ Ioo a₂ b₂
  have hO : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  let H : OrbitPlane → ℝ := weightedDivergence directions w F
  have hH_cont : ContinuousOn H U := by
    have hdiv_eq : H = fun p =>
        dxConformal (fun q => w 0 q * F 0 q) p + dyConformal (fun q => w 1 q * F 1 q) p := by
      funext p; unfold H weightedDivergence dxConformal dyConformal; rw [Fin.sum_univ_two]; rfl
    rw [hdiv_eq]
    exact (contDiffOn_dxConformal (k := 0) hO hwF₀).continuousOn.add
      (contDiffOn_dyConformal (k := 0) hO hwF₁).continuousOn
  intro p hp
  let δ₀ : ℝ := min (min (p.1 - a₁) (b₁ - p.1)) (min (p.2 - a₂) (b₂ - p.2)) / 2
  have hδ₀_pos : 0 < δ₀ := by
    dsimp only [δ₀]
    have hx1 : 0 < p.1 - a₁ := sub_pos.mpr hp.1.1
    have hx2 : 0 < b₁ - p.1 := sub_pos.mpr hp.1.2
    have hy1 : 0 < p.2 - a₂ := sub_pos.mpr hp.2.1
    have hy2 : 0 < b₂ - p.2 := sub_pos.mpr hp.2.2
    exact half_pos (lt_min (lt_min hx1 hx2) (lt_min hy1 hy2))
  have hδ₀_le_x1 : 2 * δ₀ ≤ p.1 - a₁ := by
    dsimp only [δ₀]
    linarith [min_le_left (min (p.1 - a₁) (b₁ - p.1)) (min (p.2 - a₂) (b₂ - p.2)),
      min_le_left (p.1 - a₁) (b₁ - p.1)]
  have hδ₀_le_x2 : 2 * δ₀ ≤ b₁ - p.1 := by
    dsimp only [δ₀]
    linarith [min_le_left (min (p.1 - a₁) (b₁ - p.1)) (min (p.2 - a₂) (b₂ - p.2)),
      min_le_right (p.1 - a₁) (b₁ - p.1)]
  have hδ₀_le_y1 : 2 * δ₀ ≤ p.2 - a₂ := by
    dsimp only [δ₀]
    linarith [min_le_right (min (p.1 - a₁) (b₁ - p.1)) (min (p.2 - a₂) (b₂ - p.2)),
      min_le_left (p.2 - a₂) (b₂ - p.2)]
  have hδ₀_le_y2 : 2 * δ₀ ≤ b₂ - p.2 := by
    dsimp only [δ₀]
    linarith [min_le_right (min (p.1 - a₁) (b₁ - p.1)) (min (p.2 - a₂) (b₂ - p.2)),
      min_le_right (p.2 - a₂) (b₂ - p.2)]
  let R₀ := orbitRect (a₁ + δ₀) (b₁ - δ₀) (a₂ + δ₀) (b₂ - δ₀)
  have h₁₀ : a₁ + δ₀ < b₁ - δ₀ := by linarith
  have h₂₀ : a₂ + δ₀ < b₂ - δ₀ := by linarith
  have hpR₀ : p ∈ R₀ := ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hR₀_sub : R₀ ⊆ U := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
  have hIntR₀_zero : (∫ q in R₀, H q) = 0 := by
    have hnn : 0 ≤ ∫ q in R₀, H q :=
      setIntegral_nonneg (orbitRect_measurableSet _ _ _ _) (fun q hq => hNonneg q (hR₀_sub hq))
    refine le_antisymm ?_ hnn
    by_contra hpos
    push Not at hpos
    rcases Metric.tendsto_nhds.mp hFlux ((∫ q in R₀, H q) / 2) (half_pos hpos) with hEv
    have hEv' := eventually_nhdsWithin_iff.mp hEv
    rcases Metric.eventually_nhds_iff.mp hEv' with ⟨η, hη, hBall⟩
    let δ : ℝ := min δ₀ (η / 2)
    have hδ_pos : 0 < δ := lt_min hδ₀_pos (half_pos hη)
    have hδ_le : δ ≤ δ₀ := min_le_left _ _
    have hδ_dist : dist δ 0 < η := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      linarith [min_le_right δ₀ (η / 2)]
    have hFlux_lt := hBall hδ_dist hδ_pos
    rw [Real.dist_eq, sub_zero] at hFlux_lt
    let Rδ := orbitRect (a₁ + δ) (b₁ - δ) (a₂ + δ) (b₂ - δ)
    have hR₀_sub_Rδ : R₀ ⊆ Rδ := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
    have hRδ_sub : Rδ ⊆ U := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
    have hRδ_int : IntegrableOn H Rδ volume :=
      (hH_cont.mono hRδ_sub).integrableOn_compact (orbitRect_isCompact _ _ _ _)
    have hmono : (∫ q in R₀, H q) ≤ ∫ q in Rδ, H q := by
      refine setIntegral_mono_set hRδ_int ?_ hR₀_sub_Rδ.eventuallyLE
      exact (ae_restrict_iff' (orbitRect_measurableSet _ _ _ _)).mpr
        (Filter.Eventually.of_forall fun q hq => hNonneg q (hRδ_sub hq))
    have hdiv_eq := shrunkRect_weightedDivergence_integral_eq_flux hδ_pos
      (by linarith) (by linarith) hwF₀ hwF₁
    change (∫ q in Rδ, H q) = shrunkRectBoundaryFlux a₁ b₁ a₂ b₂ w F δ at hdiv_eq
    rw [hdiv_eq] at hmono
    have habs := le_abs_self (shrunkRectBoundaryFlux a₁ b₁ a₂ b₂ w F δ)
    linarith
  exact nonneg_continuousOn_eq_zero_of_rect_integral_eq_zero h₁₀ h₂₀
    (hH_cont.mono hR₀_sub) (fun q hq => hNonneg q (hR₀_sub hq)) hIntR₀_zero p hpR₀

private theorem deviation_contDiffOn_two {U : Set OrbitPlane}
    {X₁ Y₁ X₂ Y₂ : OrbitPlane → ℝ}
    (hX₁ : ContDiffOn ℝ 2 X₁ U) (hY₁ : ContDiffOn ℝ 2 Y₁ U)
    (hX₂ : ContDiffOn ℝ 2 X₂ U) (hY₂ : ContDiffOn ℝ 2 Y₂ U)
    (hp₁ : ∀ p ∈ U, 0 < X₁ p) (hp₂ : ∀ p ∈ U, 0 < X₂ p) :
    ContDiffOn ℝ 2 (deviation X₁ Y₁ X₂ Y₂) U := by
  have hcongr : EqOn (deviation X₁ Y₁ X₂ Y₂)
      (fun p => ((X₂ p - X₁ p) ^ 2 + (Y₂ p - Y₁ p) ^ 2) / (X₁ p * X₂ p)) U :=
    fun p hp => relative_trace_eq (hp₁ p hp).ne' (hp₂ p hp).ne' (Y₁ p) (Y₂ p)
  refine ContDiffOn.congr ?_ hcongr
  exact (((hX₂.sub hX₁).pow 2).add ((hY₂.sub hY₁).pow 2)).div
    (hX₁.mul hX₂) (fun p hp => mul_ne_zero (hp₁ p hp).ne' (hp₂ p hp).ne')

private theorem squareEnergy_eq_zero_mat {A : Mat} (h : squareEnergy A = 0) : A = 0 := by
  unfold squareEnergy at h
  simp only [Fin.sum_univ_two] at h
  have s00 := sq_nonneg (A 0 0)
  have s01 := sq_nonneg (A 0 1)
  have s10 := sq_nonneg (A 1 0)
  have s11 := sq_nonneg (A 1 1)
  have h00 : A 0 0 = 0 := sq_eq_zero_iff.mp (by linarith)
  have h01 : A 0 1 = 0 := sq_eq_zero_iff.mp (by linarith)
  have h10 : A 1 0 = 0 := sq_eq_zero_iff.mp (by linarith)
  have h11 : A 1 1 = 0 := sq_eq_zero_iff.mp (by linarith)
  ext i j
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h10
  · exact h11

private theorem inverseUpperFactor_mul_upperFactor_mat {f : ℝ} (hf : 0 < f) (u : ℝ) :
    inverseUpperFactor f u * upperFactor f u = 1 := by
  have hs : Real.sqrt f ≠ 0 := Real.sqrt_ne_zero'.mpr hf
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upperFactor, inverseUpperFactor, Matrix.mul_apply, Fin.sum_univ_two]
  · field_simp [hs]
  · field_simp [hs]; ring
  · field_simp [hs]

/-- **Global 4D Mazur–de Sitter Boundary-Value Uniqueness Theorem (`Ric(g) = Λ g`, `Λ > 0`)**:
Let `(M₁, g₁)` and `(M₂, g₂)` be two smooth 4-dimensional circular Einstein spacetimes solving
`Ric(g_k) = Λ g_k` (`0 < Λ`) over the open orbit rectangle `U = (a₁, b₁) × (a₂, b₂)` with
shared positive orbit weights `(a₀, a₁)` and orbit factor `Ω` (`NativeDeSitterChartOn`).
If the normal Mazur deviation flux around `[a₁ + δ, b₁ - δ] × [a₂ + δ, b₂ - δ]` tends to `0`
as `δ → 0⁺`, then:
1. `Y₂ p = Y₁ p` and `current directions X₂ Y₂ i p = current directions X₁ Y₁ i p`
   everywhere on `(a₁, b₁) × (a₂, b₂)`;
2. `X₂ / X₁` is globally constant on `(a₁, b₁) × (a₂, b₂)`, and if `X₂ p₀ = X₁ p₀` at any
   reference point `p₀ ∈ (a₁, b₁) × (a₂, b₂)`, then `X₂ p = X₁ p`, `Y₂ p = Y₁ p`,
   `dxConformal w₂ p = dxConformal w₁ p`, and `dyConformal w₂ p = dyConformal w₁ p`
   everywhere on `(a₁, b₁) × (a₂, b₂)` (hence `deSitterOrbitBlock` and up-to-gauge
   `deSitterGramBlock` coincide identically). -/
theorem global_native_de_sitter_mazur_uniqueness
    {M₁ M₂ : Type*}
    [TopologicalSpace M₁] [ChartedSpace SpacetimeModel M₁] [IsManifold I₀ ∞ M₁]
    [TopologicalSpace M₂] [ChartedSpace SpacetimeModel M₂] [IsManifold I₀ ∞ M₂]
    {g₁ : PseudoRiemannianMetric I₀ M₁}
    {D₁ : CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀ : M₁ → Type _)}
    {hgm₁ : g₁.Compatible D₁} {ht₁ : D₁.torsion = 0}
    {c₁ : OpenPartialHomeomorph M₁ SpacetimeModel}
    {g₂ : PseudoRiemannianMetric I₀ M₂}
    {D₂ : CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀ : M₂ → Type _)}
    {hgm₂ : g₂.Compatible D₂} {ht₂ : D₂.torsion = 0}
    {c₂ : OpenPartialHomeomorph M₂ SpacetimeModel}
    {Λ a₁ b₁ a₂ b₂ t₁ φ₁ t₂ φ₂ : ℝ} (hΛ : 0 < Λ)
    {a₀ a₁w Ω X₁ w₁ Y₁ X₂ w₂ Y₂ : OrbitPlane → ℝ}
    (h₁ : NativeDeSitterChartOn g₁ D₁ hgm₁ ht₁ c₁ Λ (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂)
      t₁ φ₁ a₀ a₁w Ω X₁ w₁ Y₁)
    (h₂ : NativeDeSitterChartOn g₂ D₂ hgm₂ ht₂ c₂ Λ (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂)
      t₂ φ₂ a₀ a₁w Ω X₂ w₂ Y₂)
    (hFlux : Tendsto (shrunkRectBoundaryFlux a₁ b₁ a₂ b₂ (deSitterWeights a₀ a₁w)
      (mazurDeviationGrad X₁ Y₁ X₂ Y₂)) (𝓝[>] 0) (𝓝 0)) :
    (∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
      Y₂ p = Y₁ p ∧
      ∀ i : Fin 2, current directions X₂ Y₂ i p = current directions X₁ Y₁ i p) ∧
    (∀ p₀ ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂, X₂ p₀ = X₁ p₀ →
      ∀ p ∈ Ioo a₁ b₁ ×ˢ Ioo a₂ b₂,
        X₂ p = X₁ p ∧ Y₂ p = Y₁ p ∧
        dxConformal w₂ p = dxConformal w₁ p ∧
        dyConformal w₂ p = dyConformal w₁ p) := by
  let U := Ioo a₁ b₁ ×ˢ Ioo a₂ b₂
  have hO : IsOpen U := h₁.isOpen
  let σ := deviation X₁ Y₁ X₂ Y₂
  have hσ2 : ContDiffOn ℝ 2 σ U :=
    deviation_contDiffOn_two h₁.smooth_X h₁.smooth_Y h₂.smooth_X h₂.smooth_Y
      h₁.pos_X h₂.pos_X
  have hwF₀ : ContDiffOn ℝ 1
      (fun p => deSitterWeights a₀ a₁w 0 p * mazurDeviationGrad X₁ Y₁ X₂ Y₂ 0 p) U :=
    (h₁.smooth_a₀.of_le (by norm_num)).mul (contDiffOn_dxConformal (k := 1) hO hσ2)
  have hwF₁ : ContDiffOn ℝ 1
      (fun p => deSitterWeights a₀ a₁w 1 p * mazurDeviationGrad X₁ Y₁ X₂ Y₂ 1 p) U :=
    (h₁.smooth_a₁.of_le (by norm_num)).mul (contDiffOn_dyConformal (k := 1) hO hσ2)
  have hNonneg : ∀ p ∈ U,
      0 ≤ weightedDivergence directions (deSitterWeights a₀ a₁w)
        (mazurDeviationGrad X₁ Y₁ X₂ Y₂) p :=
    fun p hp => (native_de_sitter_mazur_comparison hΛ.le h₁ h₂ hp).2.1
  have hLapZero : ∀ p ∈ U,
      weightedLaplacian directions (deSitterWeights a₀ a₁w) σ p = 0 :=
    nonneg_weightedDivergence_eq_zero_of_shrunkFlux_tendsto_zero hwF₀ hwF₁ hNonneg hFlux
  have hCore : ∀ p ∈ U,
      Y₂ p = Y₁ p ∧
      ∀ i : Fin 2, current directions X₂ Y₂ i p = current directions X₁ Y₁ i p := by
    intro p hp
    have hcomp := (native_de_sitter_mazur_comparison hΛ.le h₁ h₂ hp).1
    rw [hLapZero p hp] at hcomp
    have hΩp : 0 < Ω p := h₁.pos_Ω p hp
    have hX1p : 0 < X₁ p := h₁.pos_X p hp
    have hX2p : 0 < X₂ p := h₂.pos_X p hp
    have hw_pos : ∀ i : Fin 2, 0 < deSitterWeights a₀ a₁w i p := by
      intro i; fin_cases i
      · exact h₁.pos_a₀ p hp
      · exact h₁.pos_a₁ p hp
    have hYterm_nn : 0 ≤ (4 * Λ * Ω p) * (Y₂ p - Y₁ p) ^ 2 / (X₁ p * X₂ p) := by positivity
    have hSum_nn : 0 ≤ ∑ i, deSitterWeights a₀ a₁w i p * squareEnergy
        (upperFactor (X₂ p) (Y₂ p) *
          (current directions X₂ Y₂ i p - current directions X₁ Y₁ i p) *
          inverseUpperFactor (X₁ p) (Y₁ p)) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hw_pos i).le (squareEnergy_nonneg _)
    have hYterm_zero : (4 * Λ * Ω p) * (Y₂ p - Y₁ p) ^ 2 / (X₁ p * X₂ p) = 0 := by linarith
    have hSum_zero : (∑ i, deSitterWeights a₀ a₁w i p * squareEnergy
        (upperFactor (X₂ p) (Y₂ p) *
          (current directions X₂ Y₂ i p - current directions X₁ Y₁ i p) *
          inverseUpperFactor (X₁ p) (Y₁ p))) = 0 := by linarith
    have hYnum : (4 * Λ * Ω p) * (Y₂ p - Y₁ p) ^ 2 = 0 :=
      (div_eq_zero_iff.mp hYterm_zero).resolve_right (mul_pos hX1p hX2p).ne'
    have h4ΛΩ : 4 * Λ * Ω p ≠ 0 := by positivity
    have hYeq : Y₂ p = Y₁ p := sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hYnum).resolve_left h4ΛΩ))
    refine ⟨hYeq, fun i => ?_⟩
    have hi_zero : deSitterWeights a₀ a₁w i p * squareEnergy
        (upperFactor (X₂ p) (Y₂ p) *
          (current directions X₂ Y₂ i p - current directions X₁ Y₁ i p) *
          inverseUpperFactor (X₁ p) (Y₁ p)) = 0 := by
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        mul_nonneg (hw_pos j).le (squareEnergy_nonneg _)).mp hSum_zero
      exact hall i (Finset.mem_univ i)
    have hsq_zero : squareEnergy
        (upperFactor (X₂ p) (Y₂ p) *
          (current directions X₂ Y₂ i p - current directions X₁ Y₁ i p) *
          inverseUpperFactor (X₁ p) (Y₁ p)) = 0 :=
      (mul_eq_zero.mp hi_zero).resolve_left (hw_pos i).ne'
    have hMat_zero : upperFactor (X₂ p) (Y₂ p) *
        (current directions X₂ Y₂ i p - current directions X₁ Y₁ i p) *
        inverseUpperFactor (X₁ p) (Y₁ p) = 0 :=
      squareEnergy_eq_zero_mat hsq_zero
    have hU2_inv : inverseUpperFactor (X₂ p) (Y₂ p) * upperFactor (X₂ p) (Y₂ p) = 1 :=
      inverseUpperFactor_mul_upperFactor_mat hX2p (Y₂ p)
    have hU1_inv : inverseUpperFactor (X₁ p) (Y₁ p) * upperFactor (X₁ p) (Y₁ p) = 1 :=
      inverseUpperFactor_mul_upperFactor_mat hX1p (Y₁ p)
    have hdiff_zero : current directions X₂ Y₂ i p - current directions X₁ Y₁ i p = 0 := by
      calc
        current directions X₂ Y₂ i p - current directions X₁ Y₁ i p
          = inverseUpperFactor (X₂ p) (Y₂ p) *
              (upperFactor (X₂ p) (Y₂ p) *
                (current directions X₂ Y₂ i p - current directions X₁ Y₁ i p) *
                inverseUpperFactor (X₁ p) (Y₁ p)) *
              upperFactor (X₁ p) (Y₁ p) := by
            rw [← Matrix.mul_assoc (inverseUpperFactor _ _),
              ← Matrix.mul_assoc (inverseUpperFactor _ _) (upperFactor _ _),
              hU2_inv, one_mul, Matrix.mul_assoc, hU1_inv, mul_one]
        _ = 0 := by rw [hMat_zero, mul_zero, zero_mul]
    exact sub_eq_zero.mp hdiff_zero
  refine ⟨hCore, fun p₀ hp₀ hX₀ p hp => ?_⟩
  -- Deduce `∇(X₂ / X₁) = 0` on `U` from `J₂ = J₁` and `Y₂ = Y₁`:
  let R : OrbitPlane → ℝ := fun q => X₂ q / X₁ q
  have hlog_deriv_eq (X Y : OrbitPlane → ℝ) {q : OrbitPlane}
      (hXc : ContDiffAt ℝ 2 X q) (hYc : ContDiffAt ℝ 2 Y q) (hXne : X q ≠ 0) (i : Fin 2) :
      -(directional (directions i) X q / X q) =
        current directions X Y i q 0 0 + Y q * current directions X Y i q 1 0 := by
    have hPd : DifferentiableAt ℝ (fun z => potential (X z) (Y z)) q :=
      (potential_contDiffAt hXc hYc hXne).differentiableAt (by decide)
    have hXd : DifferentiableAt ℝ X q := hXc.differentiableAt (by decide)
    have hinv_pair : potential (X q) (Y q) * inversePotential (X q) (Y q) = 1 := by
      rw [← potential_inv hXne]
      have hu : IsUnit (potential (X q) (Y q)).det := by rw [potential_det hXne]; exact isUnit_one
      exact Matrix.mul_nonsing_inv _ hu
    have hmul_J : potential (X q) (Y q) * current directions X Y i q =
        directional (directions i) (fun z => potential (X z) (Y z)) q := by
      unfold current
      rw [← Matrix.mul_assoc, hinv_pair, one_mul]
    have h00_mul : (potential (X q) (Y q) * current directions X Y i q) 0 0 =
        (1 / X q) * current directions X Y i q 0 0 +
          (Y q / X q) * current directions X Y i q 1 0 := by
      simp [potential, Matrix.mul_apply, Fin.sum_univ_two]
    have h00_dir : (directional (directions i) (fun z => potential (X z) (Y z)) q : Mat) 0 0 =
        -(directional (directions i) X q) / (X q) ^ 2 := by
      have hent : directional (directions i) (fun z => (1 : ℝ) / X z) q =
          (directional (directions i) (fun z => potential (X z) (Y z)) q : Mat) 0 0 :=
        directional_compL (directions i)
          (Matrix.entryLinearMap ℝ ℝ (0 : Fin 2) (0 : Fin 2)).toContinuousLinearMap hPd
      rw [← hent]
      have hi : HasFDerivAt (fun z => (X z)⁻¹) ((-((X q) ^ 2)⁻¹) • fderiv ℝ X q) q :=
        (hasDerivAt_inv hXne).comp_hasFDerivAt q hXd.hasFDerivAt
      have heq : (fun z => (1 : ℝ) / X z) = fun z => (X z)⁻¹ := by funext z; exact one_div (X z)
      rw [heq]
      unfold directional
      rw [hi.fderiv]
      change (-((X q) ^ 2)⁻¹) * (fderiv ℝ X q (directions i)) = _
      field_simp [hXne]
    let j00 : ℝ := (current directions X Y i q : Mat) 0 0
    let j10 : ℝ := (current directions X Y i q : Mat) 1 0
    have hcomb : (1 / X q) * j00 + (Y q / X q) * j10 =
        -(directional (directions i) X q) / (X q) ^ 2 := by
      dsimp only [j00, j10]
      rw [← h00_mul, hmul_J, h00_dir]
    have hmulX : X q * ((1 / X q) * j00 + (Y q / X q) * j10) =
        X q * (-(directional (directions i) X q) / (X q) ^ 2) :=
      congrArg (fun t => X q * t) hcomb
    have hL : X q * ((1 / X q) * j00 + (Y q / X q) * j10) = j00 + Y q * j10 := by
      field_simp [hXne]
    have hR : X q * (-(directional (directions i) X q) / (X q) ^ 2) =
        -(directional (directions i) X q / X q) := by
      field_simp [hXne]
    dsimp only [j00, j10] at hL hmulX
    linarith
  have hR_grad : ∀ q ∈ U, dxConformal R q = 0 ∧ dyConformal R q = 0 := by
    intro q hq
    have hX1ne : X₁ q ≠ 0 := (h₁.pos_X q hq).ne'
    have hX2ne : X₂ q ≠ 0 := (h₂.pos_X q hq).ne'
    have hX1c := h₁.smooth_X.contDiffAt (hO.mem_nhds hq)
    have hX2c := h₂.smooth_X.contDiffAt (hO.mem_nhds hq)
    have hY1c := h₁.smooth_Y.contDiffAt (hO.mem_nhds hq)
    have hY2c := h₂.smooth_Y.contDiffAt (hO.mem_nhds hq)
    have hX1d : DifferentiableAt ℝ X₁ q := hX1c.differentiableAt (by decide)
    have hX2d : DifferentiableAt ℝ X₂ q := hX2c.differentiableAt (by decide)
    have hdir_ratio (i : Fin 2) : directional (directions i) R q = 0 := by
      have h1 := hlog_deriv_eq X₁ Y₁ hX1c hY1c hX1ne i
      have h2 := hlog_deriv_eq X₂ Y₂ hX2c hY2c hX2ne i
      rw [(hCore q hq).1, (hCore q hq).2 i] at h2
      have hlog_eq : directional (directions i) X₂ q / X₂ q =
          directional (directions i) X₁ q / X₁ q := by linarith
      have hinv1 : HasFDerivAt (fun z => (X₁ z)⁻¹) ((-((X₁ q) ^ 2)⁻¹) • fderiv ℝ X₁ q) q :=
        (hasDerivAt_inv hX1ne).comp_hasFDerivAt q hX1d.hasFDerivAt
      have hinv1_dir : directional (directions i) (fun z => (X₁ z)⁻¹) q =
          -(directional (directions i) X₁ q) / (X₁ q) ^ 2 := by
        unfold directional; rw [hinv1.fderiv]
        change (-((X₁ q) ^ 2)⁻¹) * (fderiv ℝ X₁ q (directions i)) = _
        field_simp [hX1ne]
      have hR_eq : R = fun z => X₂ z * (X₁ z)⁻¹ := by funext z; exact div_eq_mul_inv _ _
      rw [hR_eq, directional_mul_real (directions i) hX2d hinv1.differentiableAt, hinv1_dir]
      have hcross := (div_eq_div_iff hX2ne hX1ne).mp hlog_eq
      field_simp [hX1ne]
      linarith
    exact ⟨hdir_ratio 0, hdir_ratio 1⟩
  have hR_diff : DifferentiableOn ℝ R U :=
    (h₂.smooth_X.div h₁.smooth_X (fun q hq => (h₁.pos_X q hq).ne')).differentiableOn (by norm_num)
  have hstep_x (x₁ x₂ y : ℝ) (hx₁ : x₁ ∈ Ioo a₁ b₁) (hx₂ : x₂ ∈ Ioo a₁ b₁)
      (hy : y ∈ Ioo a₂ b₂) : R (x₂, y) = R (x₁, y) := by
    have hderiv : ∀ x ∈ uIcc x₁ x₂, HasDerivAt (fun t => R (t, y)) 0 x := by
      intro x hx
      have hxIoo : x ∈ Ioo a₁ b₁ := by
        exact ⟨lt_of_lt_of_le (lt_min hx₁.1 hx₂.1) (by
          rcases le_total x₁ x₂ with hle | hle
          · rw [uIcc_of_le hle] at hx; linarith [hx.1, min_le_left x₁ x₂]
          · rw [uIcc_of_ge hle] at hx; linarith [hx.1, min_le_right x₁ x₂]),
          lt_of_le_of_lt (by
          rcases le_total x₁ x₂ with hle | hle
          · rw [uIcc_of_le hle] at hx; linarith [hx.2, le_max_right x₁ x₂]
          · rw [uIcc_of_ge hle] at hx; linarith [hx.2, le_max_left x₁ x₂]) (max_lt hx₁.2 hx₂.2)⟩
      have hd := hasDerivAt_slice_first (hR_diff.differentiableAt (hO.mem_nhds ⟨hxIoo, hy⟩))
      rw [(hR_grad (x, y) ⟨hxIoo, hy⟩).1] at hd
      exact hd
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hftc
    linarith
  have hstep_y (x y₁ y₂ : ℝ) (hx : x ∈ Ioo a₁ b₁)
      (hy₁ : y₁ ∈ Ioo a₂ b₂) (hy₂ : y₂ ∈ Ioo a₂ b₂) : R (x, y₂) = R (x, y₁) := by
    have hderiv : ∀ y ∈ uIcc y₁ y₂, HasDerivAt (fun t => R (x, t)) 0 y := by
      intro y hy
      have hyIoo : y ∈ Ioo a₂ b₂ := by
        exact ⟨lt_of_lt_of_le (lt_min hy₁.1 hy₂.1) (by
          rcases le_total y₁ y₂ with hle | hle
          · rw [uIcc_of_le hle] at hy; linarith [hy.1, min_le_left y₁ y₂]
          · rw [uIcc_of_ge hle] at hy; linarith [hy.1, min_le_right y₁ y₂]),
          lt_of_le_of_lt (by
          rcases le_total y₁ y₂ with hle | hle
          · rw [uIcc_of_le hle] at hy; linarith [hy.2, le_max_right y₁ y₂]
          · rw [uIcc_of_ge hle] at hy; linarith [hy.2, le_max_left y₁ y₂]) (max_lt hy₁.2 hy₂.2)⟩
      have hd := hasDerivAt_slice_second (hR_diff.differentiableAt (hO.mem_nhds ⟨hx, hyIoo⟩))
      rw [(hR_grad (x, y) ⟨hx, hyIoo⟩).2] at hd
      exact hd
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hftc
    linarith
  have hR_eq : R p = R p₀ := by
    calc
      R p = R (p.1, p.2) := rfl
      _ = R (p₀.1, p.2) := hstep_x p₀.1 p.1 p.2 hp₀.1 hp.1 hp.2
      _ = R (p₀.1, p₀.2) := hstep_y p₀.1 p₀.2 p.2 hp₀.1 hp₀.2 hp.2
      _ = R p₀ := rfl
  have hR_one : R p₀ = 1 := by
    dsimp only [R]
    rw [hX₀, div_self (h₁.pos_X p₀ hp₀).ne']
  have hXeq : X₂ p = X₁ p := by
    have hrp : X₂ p / X₁ p = 1 := hR_eq.trans hR_one
    exact (div_eq_one_iff_eq (h₁.pos_X p hp).ne').mp hrp
  have hYeq : Y₂ p = Y₁ p := (hCore p hp).1
  have hY_ev : Y₂ =ᶠ[𝓝 p] Y₁ :=
    Filter.Eventually.mono (hO.mem_nhds hp) fun z hz => (hCore z hz).1
  have hdxY : directional radial Y₂ p = directional radial Y₁ p :=
    directional_congr radial hY_ev
  have hdyY : directional polar Y₂ p = directional polar Y₁ p :=
    directional_congr polar hY_ev
  have htw1 := h₁.twist p hp
  have htw2 := h₂.twist p hp
  rw [hXeq] at htw2
  have ha0_ne : a₀ p ≠ 0 := (h₁.pos_a₀ p hp).ne'
  have ha1_ne : a₁w p ≠ 0 := (h₁.pos_a₁ p hp).ne'
  have hX1_pos : 0 < X₁ p := h₁.pos_X p hp
  have hc0 : -((X₁ p) ^ 2 / a₀ p) ≠ 0 := neg_ne_zero.mpr (div_ne_zero (sq_pos_of_pos hX1_pos).ne' ha0_ne)
  have hc1 : (X₁ p) ^ 2 / a₁w p ≠ 0 := div_ne_zero (sq_pos_of_pos hX1_pos).ne' ha1_ne
  have hdyw : dyConformal w₂ p = dyConformal w₁ p := by
    have h : -((X₁ p) ^ 2 / a₀ p) * directional polar w₂ p =
        -((X₁ p) ^ 2 / a₀ p) * directional polar w₁ p := by
      rw [← htw2.1, ← htw1.1, hdxY]
    exact mul_left_cancel₀ hc0 h
  have hdxw : dxConformal w₂ p = dxConformal w₁ p := by
    have h : ((X₁ p) ^ 2 / a₁w p) * directional radial w₂ p =
        ((X₁ p) ^ 2 / a₁w p) * directional radial w₁ p := by
      rw [← htw2.2, ← htw1.2, hdyY]
    exact mul_left_cancel₀ hc1 h
  exact ⟨hXeq, hYeq, hdxw, hdyw⟩

end TruthMines.Results.KerrDeSitterUniqueness
end