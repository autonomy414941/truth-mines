module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.MetricSpace.Sequences
public import Mathlib.Topology.Order.Compact
public import TruthMines.Results.PPWEigenvalueSumConjecture3D.RayleighRitz3D
public import TruthMines.Results.PPWEigenvalueSumConjecture3D.SphericalBesselQuotient3D
import TruthMines.Core.Topology.BrouwerFixedPoint

/-!
# 3D Weinberger Centering, 5D Spectrahedral Fixed Point, and $SO(3)$ Diagonalization

For an arbitrary bounded open spatial set `Ω ⊂ ℝ³` and weak Dirichlet spectrum
`S : DirichletFirst4Spectrum3D Ω` (`0 < λ₁ ≤ λ₂ ≤ λ₃ ≤ λ₄`, including disconnected domains where
`λ₁ = λ₂` and `u₁` may vanish on components), this module proves the existence of a
scale-normalized, centered, isotropic-mass 3D Ashbaugh–Benguria trial triple in `x`-coordinates
diagonalized to ordered principal anisotropy parameters `0 < a₁ ≤ a₂ ≤ a₃` with `a₁ + a₂ + a₃ = 3`:

1. **3D Lebesgue Measure Zero of 2D Planes (`volume_plane_eq_zero`)**: Any nondegenerate plane
   `{x ∈ ℝ³ : c₁ x₁ + c₂ x₂ + c₃ x₃ = c₀}` (`(c₁, c₂, c₃) ≠ (0, 0, 0)`) has 3D Lebesgue measure
   zero; hence any continuous nonnegative function whose zero locus lies in a single plane has
   strictly positive `u₁²`-weighted integral without assuming `u₁ > 0` on `Ω`.
2. **Symmetric PSD $3 \times 3$ Matrix Square Root (`matSqrt3`)**: Spectral existence, algebraic
   uniqueness, and continuity on the compact trace-3 spectrahedron
   `{S ∈ Sym₃(ℝ) : tr S = 3, S ⪰ 0}`.
3. **3D Weinberger Center Map (`weinbergerCenter3`)**: Uniform closed-ball a priori bound
   `|b| ≤ σ √3 R_Ω`, strict uniqueness on `{S ⪰ ε I₃}`, first-order centering
   `∫ F(σ B(S) x - b(S)) u₁(x)² dx = 0`, and closed-graph continuity.
4. **5D Spectrahedral Fixed Point & Unified Boundary Repulsion**: Applying `brouwer_fixed_point_box`
   on `[-3, 3]⁵` to projected covariance-deficit iteration on `{S ⪰ ε I₃, tr S = 3}` and letting
   `ε_m → 0⁺`, any singular limit `S_*` (`S_* v = 0`, `|v| = 1`) violates the limit variational
   inequality against `Y = 3 v vᵀ` (`⟨D_*, 3 v vᵀ - S_*⟩_F = tr(M_* S_*) > 0`), forcing `S_* ≻ 0`
   and `D_* = 0`.
5. **$SO(3)$ Principal-Axis Diagonalization (`exists_diagonalized_isotropic_abTrial3D`)**:
   Sorting the eigenvalues of `S_*` to `0 < a₁ ≤ a₂ ≤ a₃` (`a₁ + a₂ + a₃ = 3`) and adjusting
   column signs so `U ∈ SO(3)` yields `T_* = Uᵀ B_*` with `det T_* > 0`,
   `T_* T_*ᵀ = diag(a₁, a₂, a₃)`, and all nine centered isotropic-mass identities.
-/


@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix Topology Real
open Filter MeasureTheory Set ContinuousLinearMap
open TruthMines.ThreeDimDirichletEigenvalueRatios
open TruthMines.Core.Topology.BrouwerFixedPoint (brouwer_fixed_point_box)

namespace TruthMines.PPWEigenvalueSumConjecture3D

noncomputable section

/-! ### 1. 3D Lebesgue measure zero of 2D planes and `u₁²`-weighted strict positivity -/

private lemma volume_line2_eq_zero {c₂ c₃ c₀ : ℝ} (hc : c₂ ≠ 0 ∨ c₃ ≠ 0) :
    volume {p : ℝ × ℝ | c₂ * p.1 + c₃ * p.2 = c₀} = 0 := by
  let L : Set (ℝ × ℝ) := {p : ℝ × ℝ | c₂ * p.1 + c₃ * p.2 = c₀}
  have hmeas : MeasurableSet L :=
    (isClosed_eq
      ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))
      continuous_const).measurableSet
  change (volume.prod volume) L = 0
  by_cases hc₃ : c₃ = 0
  · have hc₂ : c₂ ≠ 0 := hc.resolve_right (not_not.mpr hc₃)
    rw [Measure.prod_apply_symm hmeas]
    have hsec : ∀ x₃ : ℝ, volume ((fun x₂ : ℝ => (x₂, x₃)) ⁻¹' L) = 0 := by
      intro x₃
      have hsub : (fun x₂ : ℝ => (x₂, x₃)) ⁻¹' L ⊆ {c₀ / c₂} := by
        intro x₂ hx₂
        change c₂ * x₂ + c₃ * x₃ = c₀ at hx₂
        rw [hc₃, zero_mul, add_zero] at hx₂
        rw [mem_singleton_iff]
        apply mul_right_cancel₀ hc₂
        rw [div_mul_cancel₀ _ hc₂]
        linarith
      exact nonpos_iff_eq_zero.mp ((measure_mono hsub).trans (by simp))
    simp [hsec]
  · rw [Measure.prod_apply hmeas]
    have hsec : ∀ x₂ : ℝ, volume (Prod.mk x₂ ⁻¹' L) = 0 := by
      intro x₂
      have hsub : Prod.mk x₂ ⁻¹' L ⊆ {(c₀ - c₂ * x₂) / c₃} := by
        intro x₃ hx₃
        change c₂ * x₂ + c₃ * x₃ = c₀ at hx₃
        rw [mem_singleton_iff]
        apply mul_right_cancel₀ hc₃
        rw [div_mul_cancel₀ _ hc₃]
        linarith
      exact nonpos_iff_eq_zero.mp ((measure_mono hsub).trans (by simp))
    simp [hsec]

/-- Any nondegenerate plane `{x ∈ ℝ³ : c₁ x₁ + c₂ x₂ + c₃ x₃ = c₀}` has 3D Lebesgue measure zero. -/
private theorem volume_plane_eq_zero {c₁ c₂ c₃ c₀ : ℝ} (hc : c₁ ≠ 0 ∨ c₂ ≠ 0 ∨ c₃ ≠ 0) :
    volume {x : Space3 | c₁ * x.1 + c₂ * x.2.1 + c₃ * x.2.2 = c₀} = 0 := by
  let P : Set Space3 := {x : Space3 | c₁ * x.1 + c₂ * x.2.1 + c₃ * x.2.2 = c₀}
  have hmeas : MeasurableSet P :=
    (isClosed_eq
      (((continuous_const.mul continuous_fst).add
        (continuous_const.mul (continuous_fst.comp continuous_snd))).add
        (continuous_const.mul (continuous_snd.comp continuous_snd)))
      continuous_const).measurableSet
  change (volume.prod (volume.prod volume)) P = 0
  by_cases hc₁ : c₁ = 0
  · have hc₂₃ : c₂ ≠ 0 ∨ c₃ ≠ 0 := hc.resolve_left (not_not.mpr hc₁)
    rw [Measure.prod_apply hmeas]
    have hsec : ∀ x₁ : ℝ, (volume.prod volume) (Prod.mk x₁ ⁻¹' P) = 0 := by
      intro x₁
      have heq : Prod.mk x₁ ⁻¹' P = {p : ℝ × ℝ | c₂ * p.1 + c₃ * p.2 = c₀} := by
        ext p
        change c₁ * x₁ + c₂ * p.1 + c₃ * p.2 = c₀ ↔ c₂ * p.1 + c₃ * p.2 = c₀
        rw [hc₁, zero_mul, zero_add]
      rw [heq]
      exact volume_line2_eq_zero hc₂₃
    simp [hsec]
  · rw [Measure.prod_apply_symm hmeas]
    have hsec : ∀ p : ℝ × ℝ, volume ((fun x₁ : ℝ => (x₁, p)) ⁻¹' P) = 0 := by
      intro p
      have hsub : (fun x₁ : ℝ => (x₁, p)) ⁻¹' P ⊆ {(c₀ - c₂ * p.1 - c₃ * p.2) / c₁} := by
        intro x₁ hx₁
        change c₁ * x₁ + c₂ * p.1 + c₃ * p.2 = c₀ at hx₁
        rw [mem_singleton_iff]
        apply mul_right_cancel₀ hc₁
        rw [div_mul_cancel₀ _ hc₁]
        linarith
      exact nonpos_iff_eq_zero.mp ((measure_mono hsub).trans (by simp))
    simp [hsec]

private lemma integrable_cont_mul_u1Sq3 {Ω : Set Space3} (S : DirichletFirst4Spectrum3D Ω)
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

/-- Without assuming `u₁ > 0` on `Ω`, any continuous nonnegative `g : Space3 → ℝ` whose zero locus
lies in a single nondegenerate plane has strictly positive `u₁²`-weighted integral. -/
private theorem integral_pos_of_cont_nonneg_zero_on_plane {Ω : Set Space3}
    (S : DirichletFirst4Spectrum3D Ω) {g : Space3 → ℝ} (hg_cont : Continuous g)
    (hg_nn : ∀ x, 0 ≤ g x) {c₁ c₂ c₃ c₀ : ℝ} (hc : c₁ ≠ 0 ∨ c₂ ≠ 0 ∨ c₃ ≠ 0)
    (hzero : ∀ x, g x = 0 → c₁ * x.1 + c₂ * x.2.1 + c₃ * x.2.2 = c₀) :
    0 < ∫ x : Space3, g x * (S.u1 x) ^ 2 := by
  have hint : Integrable (fun x : Space3 => g x * (S.u1 x) ^ 2) :=
    integrable_cont_mul_u1Sq3 S hg_cont
  have hnn : 0 ≤ ∫ x : Space3, g x * (S.u1 x) ^ 2 :=
    integral_nonneg (fun x => mul_nonneg (hg_nn x) (sq_nonneg _))
  refine lt_of_le_of_ne hnn (fun h0 => ?_)
  have hae_prod : (fun x : Space3 => g x * (S.u1 x) ^ 2) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => mul_nonneg (hg_nn x) (sq_nonneg _)) hint).mp h0.symm
  have hplane_zero : volume {x : Space3 | c₁ * x.1 + c₂ * x.2.1 + c₃ * x.2.2 = c₀} = 0 :=
    volume_plane_eq_zero hc
  have hae_not_plane : ∀ᵐ x : Space3 ∂volume, ¬ (c₁ * x.1 + c₂ * x.2.1 + c₃ * x.2.2 = c₀) := by
    rw [ae_iff]
    simpa [Classical.not_not] using hplane_zero
  have hae_u1 : (fun x : Space3 => (S.u1 x) ^ 2) =ᵐ[volume] 0 := by
    filter_upwards [hae_prod, hae_not_plane] with x hxprod hxplane
    change g x * (S.u1 x) ^ 2 = 0 at hxprod
    rcases mul_eq_zero.mp hxprod with hgx | hu1x
    · exact False.elim (hxplane (hzero x hgx))
    · exact hu1x
  have hu1_int : ∫ x : Space3, (S.u1 x) ^ 2 = 0 := by
    rw [integral_congr_ae hae_u1]
    simp
  linarith [S.norm_sq_u1, hu1_int]

/-! ### 2. Closed-graph compactness lemma and continuous $3 \times 3$ PSD square root -/

private lemma tendsto_inv_succ_real :
    Tendsto (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
  have hpos : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [div_lt_iff₀ hpos]
  have h1 : 1 / ε < ((n + 1 : ℕ) : ℝ) :=
    hN.trans (by exact_mod_cast (by omega : N < n + 1))
  have hmul := mul_lt_mul_of_pos_left h1 hε
  rw [mul_one_div_cancel hε.ne'] at hmul
  linarith

private lemma continuousOn_of_closed_graph_compact {X Y : Type*}
    [PseudoMetricSpace X] [TopologicalSpace Y] [FirstCountableTopology Y]
    {C : Set X} {K : Set Y} (hK : IsCompact K)
    {P : X → Y → Prop} {f : X → Y}
    (hfK : ∀ x ∈ C, f x ∈ K)
    (hfP : ∀ x ∈ C, P x (f x))
    (huniq : ∀ x ∈ C, ∀ y ∈ K, P x y → y = f x)
    (hclosed : ∀ (xSeq : ℕ → X) (ySeq : ℕ → Y) (x₀ : X) (y₀ : Y),
      (∀ n, xSeq n ∈ C) → x₀ ∈ C → y₀ ∈ K →
      Tendsto xSeq atTop (𝓝 x₀) → Tendsto ySeq atTop (𝓝 y₀) →
      (∀ n, P (xSeq n) (ySeq n)) → P x₀ y₀) :
    ContinuousOn f C := by
  intro x₀ hx₀
  by_contra hnot
  unfold ContinuousWithinAt at hnot
  rw [Filter.tendsto_def] at hnot
  push Not at hnot
  obtain ⟨U, hU, hnot_mem⟩ := hnot
  rw [Metric.mem_nhdsWithin_iff] at hnot_mem
  push Not at hnot_mem
  have hex : ∀ n : ℕ, ∃ x, x ∈ C ∧ dist x x₀ < (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ∧ f x ∉ U := by
    intro n
    obtain ⟨x, ⟨hxb, hxC⟩, hxU⟩ :=
      Set.not_subset.mp (hnot_mem ((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) (by positivity))
    rw [Metric.mem_ball] at hxb
    exact ⟨x, hxC, hxb, hxU⟩
  let xSeq : ℕ → X := fun n => Classical.choose (hex n)
  have hxC : ∀ n, xSeq n ∈ C := fun n => (Classical.choose_spec (hex n)).1
  have hxd : ∀ n, dist (xSeq n) x₀ < (1 : ℝ) / ((n + 1 : ℕ) : ℝ) :=
    fun n => (Classical.choose_spec (hex n)).2.1
  have hfnU : ∀ n, f (xSeq n) ∉ U :=
    fun n => (Classical.choose_spec (hex n)).2.2
  have hxlim : Tendsto xSeq atTop (𝓝 x₀) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    filter_upwards [(Metric.tendsto_nhds.mp tendsto_inv_succ_real δ hδ)] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hn
    exact (hxd n).trans hn
  obtain ⟨y₀, hy₀K, φ, hφ_mono, hylim⟩ :=
    hK.tendsto_subseq (fun n => hfK (xSeq n) (hxC n))
  have hP₀ : P x₀ y₀ :=
    hclosed (xSeq ∘ φ) (fun k => f (xSeq (φ k))) x₀ y₀
      (fun k => hxC (φ k)) hx₀ hy₀K (hxlim.comp hφ_mono.tendsto_atTop) hylim
      (fun k => hfP (xSeq (φ k)) (hxC (φ k)))
  have hy_eq : y₀ = f x₀ := huniq x₀ hx₀ y₀ hy₀K hP₀
  rw [hy_eq] at hylim
  obtain ⟨k, hk⟩ := (hylim.eventually_mem hU).exists
  exact hfnU (φ k) hk

private abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ

private lemma continuous_matEntry3 (i j : Fin 3) : Continuous (fun M : Mat3 => M i j) := by
  change Continuous (fun M : Fin 3 → Fin 3 → ℝ => M i j)
  exact (continuous_apply j).comp (continuous_apply i)

private lemma coord3_zero (z : Space3) : coord3 0 z = z.1 := rfl
private lemma coord3_one (z : Space3) : coord3 1 z = z.2.1 := rfl
private lemma coord3_two (z : Space3) : coord3 2 z = z.2.2 := rfl

/-- Action of a $3 \times 3$ real matrix on `Space3 = ℝ × ℝ × ℝ`. -/
def matAct3 (T : Matrix (Fin 3) (Fin 3) ℝ) (x : Space3) : Space3 :=
  (T 0 0 * x.1 + T 0 1 * x.2.1 + T 0 2 * x.2.2,
   T 1 0 * x.1 + T 1 1 * x.2.1 + T 1 2 * x.2.2,
   T 2 0 * x.1 + T 2 1 * x.2.1 + T 2 2 * x.2.2)

private def vecToSpace3 (v : Fin 3 → ℝ) : Space3 :=
  (v 0, v 1, v 2)

private def space3ToVec (x : Space3) : Fin 3 → ℝ :=
  ![x.1, x.2.1, x.2.2]

private lemma matAct3_eq_mulVec (T : Mat3) (x : Space3) :
    matAct3 T x = vecToSpace3 (T.mulVec (space3ToVec x)) := by
  unfold matAct3 vecToSpace3 space3ToVec Matrix.mulVec dotProduct
  simp [Fin.sum_univ_three]

private lemma space3ToVec_matAct3 (T : Mat3) (x : Space3) :
    space3ToVec (matAct3 T x) = T.mulVec (space3ToVec x) := by
  ext i
  fin_cases i <;>
    simp [space3ToVec, matAct3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma matAct3_mul (A B : Mat3) (x : Space3) :
    matAct3 (A * B) x = matAct3 A (matAct3 B x) := by
  rw [matAct3_eq_mulVec, matAct3_eq_mulVec A, space3ToVec_matAct3, Matrix.mulVec_mulVec]

private lemma euclidDot3_eq_dotProduct (x y : Space3) :
    euclidDot3 x y = dotProduct (space3ToVec x) (space3ToVec y) := by
  simp [euclidDot3, space3ToVec, dotProduct, Fin.sum_univ_three]

private lemma normSq3_eq_dotProduct (x : Space3) :
    normSq3 x = dotProduct (space3ToVec x) (space3ToVec x) := by
  simp [normSq3, space3ToVec, dotProduct, Fin.sum_univ_three, sq]

private lemma dotProduct_mulVec_transpose (v : Fin 3 → ℝ) (A : Mat3) (u : Fin 3 → ℝ) :
    dotProduct v (A.mulVec u) = dotProduct (Aᵀ.mulVec v) u := by
  simp [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Fin.sum_univ_three]
  ring

private lemma isHermitian_spectral_orth3 {M : Mat3} (hM : M.IsHermitian) :
    let U : Mat3 := (hM.eigenvectorUnitary : Mat3)
    Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ M = U * Matrix.diagonal hM.eigenvalues * Uᵀ := by
  dsimp
  set U : Mat3 := (hM.eigenvectorUnitary : Mat3)
  have hstar : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hUtU : Uᵀ * U = 1 := by
    rw [← hstar]
    exact Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hUUt : U * Uᵀ = 1 := by
    rw [← hstar]
    exact Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hspec : M = U * Matrix.diagonal hM.eigenvalues * Uᵀ := by
    have hs := hM.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    simpa [U, hstar] using hs
  exact ⟨hUtU, hUUt, hspec⟩

private def IsSymmPSD3 (A : Mat3) : Prop :=
  Aᵀ = A ∧ ∀ v : Fin 3 → ℝ, 0 ≤ dotProduct v (A.mulVec v)

private lemma isHermitian_of_transpose_eq {A : Mat3} (hA : Aᵀ = A) : A.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hA

private lemma mulVec_eq_zero_of_isSymmPSD3 {A : Mat3} (hA : IsSymmPSD3 A)
    {w : Fin 3 → ℝ} (hw : dotProduct w (A.mulVec w) = 0) :
    A.mulVec w = 0 := by
  set u := A.mulVec w
  have ha_zero : dotProduct u u = 0 := by
    by_contra hne
    have ha_pos : 0 < dotProduct u u := by
      have hnn : 0 ≤ dotProduct u u :=
        Finset.sum_nonneg (fun i _ => mul_self_nonneg (u i))
      exact lt_of_le_of_ne hnn (Ne.symm hne)
    set b := dotProduct u (A.mulVec u)
    have hb_nn : 0 ≤ b := hA.2 u
    have hquad : ∀ t : ℝ, 0 ≤ 2 * t * dotProduct u u + t ^ 2 * b := by
      intro t
      have h1 := hA.2 (w + t • u)
      have hsym : dotProduct w (A.mulVec u) = dotProduct u (A.mulVec w) := by
        calc dotProduct w (A.mulVec u)
            = dotProduct (Aᵀ.mulVec w) u := dotProduct_mulVec_transpose w A u
          _ = dotProduct (A.mulVec w) u := by rw [hA.1]
          _ = dotProduct u (A.mulVec w) := dotProduct_comm _ _
      have hexp : dotProduct (w + t • u) (A.mulVec (w + t • u)) =
          dotProduct w (A.mulVec w) + 2 * t * dotProduct u (A.mulVec w) + t ^ 2 * b := by
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
          smul_dotProduct, dotProduct_smul, smul_eq_mul, b]
        rw [hsym]; ring
      rw [hexp, hw] at h1
      linarith
    rcases eq_or_lt_of_le hb_nn with hb0 | hb_pos
    · have hq := hquad (-1)
      rw [← hb0] at hq
      linarith
    · have hq := hquad (-(dotProduct u u) / b)
      have hsimp : 2 * (-(dotProduct u u) / b) * dotProduct u u +
          (-(dotProduct u u) / b) ^ 2 * b = -(dotProduct u u) ^ 2 / b := by
        field_simp [hb_pos.ne']
        ring
      rw [hsimp] at hq
      have hneg : -(dotProduct u u) ^ 2 / b < 0 :=
        div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos ha_pos)) hb_pos
      linarith
  ext i
  change u i = 0
  have hi : u i * u i ≤ ∑ j : Fin 3, u j * u j :=
    Finset.single_le_sum (fun j _ => mul_self_nonneg (u j)) (Finset.mem_univ i)
  change dotProduct u u = 0 at ha_zero
  unfold dotProduct at ha_zero
  nlinarith [mul_self_nonneg (u i)]

private lemma eigenvalues_nonneg_of_isSymmPSD3 {A : Mat3} (hA : IsSymmPSD3 A) :
    ∀ i : Fin 3, 0 ≤ (isHermitian_of_transpose_eq hA.1).eigenvalues i := by
  intro i
  set hH := isHermitian_of_transpose_eq hA.1
  obtain ⟨hUtU, _, hspec⟩ := isHermitian_spectral_orth3 hH
  set U : Mat3 := (hH.eigenvectorUnitary : Mat3)
  set D : Mat3 := Matrix.diagonal hH.eigenvalues
  have hspec' : A = U * D * Uᵀ := hspec
  let v : Fin 3 → ℝ := fun k => U k i
  have hv := hA.2 v
  have hdiag : Uᵀ * A * U = D := by
    calc Uᵀ * A * U
        = Uᵀ * (U * D * Uᵀ) * U := by rw [hspec']
      _ = (Uᵀ * U) * D * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
      _ = D := by simp [hUtU]
  have hentry : (Uᵀ * A * U) i i = dotProduct v (A.mulVec v) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, v,
      Fin.sum_univ_three]
    have h01 : A 1 0 = A 0 1 := congrFun (congrFun hA.1 0) 1
    have h02 : A 2 0 = A 0 2 := congrFun (congrFun hA.1 0) 2
    have h12 : A 2 1 = A 1 2 := congrFun (congrFun hA.1 1) 2
    linarith
  rw [hdiag] at hentry
  dsimp only [D] at hentry
  rw [Matrix.diagonal_apply_eq] at hentry
  linarith

private def matSqrt3 (S : Mat3) : Mat3 :=
  if h : S.IsHermitian then
    let U : Mat3 := (h.eigenvectorUnitary : Mat3)
    U * Matrix.diagonal (fun i => Real.sqrt (h.eigenvalues i)) * Uᵀ
  else 0

private lemma matSqrt3_spec {S : Mat3} (hS : IsSymmPSD3 S) :
    IsSymmPSD3 (matSqrt3 S) ∧ matSqrt3 S * matSqrt3 S = S := by
  have hH : S.IsHermitian := isHermitian_of_transpose_eq hS.1
  obtain ⟨hUtU, _, hspec⟩ := isHermitian_spectral_orth3 hH
  set U : Mat3 := (hH.eigenvectorUnitary : Mat3)
  set D : Mat3 := Matrix.diagonal (fun i => Real.sqrt (hH.eigenvalues i))
  have hB_eq : matSqrt3 S = U * D * Uᵀ := by
    unfold matSqrt3
    simp only [hH, ↓reduceDIte, U, D]
  have hD_tr : Dᵀ = D := Matrix.diagonal_transpose _
  have hB_tr : (matSqrt3 S)ᵀ = matSqrt3 S := by
    rw [hB_eq]
    simp [Matrix.transpose_mul, hD_tr, Matrix.mul_assoc]
  have hB_psd : ∀ v : Fin 3 → ℝ, 0 ≤ dotProduct v ((matSqrt3 S).mulVec v) := by
    intro v
    rw [hB_eq]
    set w := Uᵀ.mulVec v
    have heq : dotProduct v ((U * D * Uᵀ).mulVec v) =
        ∑ i : Fin 3, Real.sqrt (hH.eigenvalues i) * (w i) ^ 2 := by
      calc dotProduct v ((U * D * Uᵀ).mulVec v)
          = dotProduct v (U.mulVec (D.mulVec w)) := by
              simp [w, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = dotProduct (Uᵀ.mulVec v) (D.mulVec w) := dotProduct_mulVec_transpose _ _ _
        _ = dotProduct w (D.mulVec w) := rfl
        _ = ∑ i : Fin 3, Real.sqrt (hH.eigenvalues i) * (w i) ^ 2 := by
              simp [D, dotProduct, Matrix.mulVec_diagonal, sq, mul_left_comm]
    rw [heq]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
  have hB_sq : matSqrt3 S * matSqrt3 S = S := by
    rw [hB_eq]
    have hD2 : D * D = Matrix.diagonal hH.eigenvalues := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; ext i
      have hnn := eigenvalues_nonneg_of_isSymmPSD3 hS i
      simpa [sq] using Real.mul_self_sqrt hnn
    calc (U * D * Uᵀ) * (U * D * Uᵀ)
        = U * (D * (Uᵀ * U) * D) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * (D * D) * Uᵀ := by simp [hUtU]
      _ = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by rw [hD2]
      _ = S := hspec.symm
  exact ⟨⟨hB_tr, hB_psd⟩, hB_sq⟩

private lemma eq_of_isSymmPSD3_sq_eq {B₁ B₂ : Mat3}
    (hB₁ : IsSymmPSD3 B₁) (hB₂ : IsSymmPSD3 B₂) (hsq : B₁ * B₁ = B₂ * B₂) :
    B₁ = B₂ := by
  have hH₁ : B₁.IsHermitian := isHermitian_of_transpose_eq hB₁.1
  obtain ⟨hVtV, hVVt, hspec₁⟩ := isHermitian_spectral_orth3 hH₁
  set V : Mat3 := (hH₁.eigenvectorUnitary : Mat3)
  set μ : Fin 3 → ℝ := hH₁.eigenvalues
  have hμ_nn : ∀ i, 0 ≤ μ i := eigenvalues_nonneg_of_isSymmPSD3 hB₁
  set D : Mat3 := Matrix.diagonal μ
  set C : Mat3 := Vᵀ * B₂ * V
  have hC_symm : Cᵀ = C := by
    simp [C, Matrix.transpose_mul, hB₂.1, Matrix.mul_assoc]
  have hC_psd : IsSymmPSD3 C := by
    refine ⟨hC_symm, fun v => ?_⟩
    have heq : dotProduct v (C.mulVec v) = dotProduct (V.mulVec v) (B₂.mulVec (V.mulVec v)) := by
      calc dotProduct v ((Vᵀ * B₂ * V).mulVec v)
          = dotProduct v (Vᵀ.mulVec (B₂.mulVec (V.mulVec v))) := by
              simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = dotProduct (V.mulVec v) (B₂.mulVec (V.mulVec v)) := by
              have h := dotProduct_mulVec_transpose v Vᵀ (B₂.mulVec (V.mulVec v))
              simpa [Matrix.transpose_transpose] using h
    rw [heq]
    exact hB₂.2 _
  have hD_psd : IsSymmPSD3 D := by
    refine ⟨Matrix.diagonal_transpose _, fun v => ?_⟩
    have heq : dotProduct v (D.mulVec v) = ∑ i : Fin 3, μ i * (v i) ^ 2 := by
      simp only [D, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three]
      ring
    rw [heq]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hμ_nn i) (sq_nonneg _))
  have hD2_eq : Vᵀ * (B₁ * B₁) * V = D * D := by
    calc Vᵀ * (B₁ * B₁) * V
        = Vᵀ * ((V * D * Vᵀ) * (V * D * Vᵀ)) * V := by rw [← hspec₁]
      _ = (Vᵀ * V) * D * (Vᵀ * V) * D * (Vᵀ * V) := by simp only [Matrix.mul_assoc]
      _ = D * D := by simp [hVtV]
  have hC2_eq : C * C = D * D := by
    calc C * C
        = Vᵀ * B₂ * (V * Vᵀ) * B₂ * V := by simp only [C, Matrix.mul_assoc]
      _ = Vᵀ * (B₂ * B₂) * V := by simp [hVVt, Matrix.mul_assoc]
      _ = Vᵀ * (B₁ * B₁) * V := by rw [← hsq]
      _ = D * D := hD2_eq
  have hD2C_comm : (D * D) * C = C * (D * D) := by
    calc (D * D) * C
        = (Vᵀ * (B₁ * B₁) * V) * (Vᵀ * B₂ * V) := by rw [← hD2_eq]
      _ = Vᵀ * (B₁ * B₁) * (V * Vᵀ) * B₂ * V := by simp only [Matrix.mul_assoc]
      _ = Vᵀ * ((B₁ * B₁) * B₂) * V := by simp [hVVt, Matrix.mul_assoc]
      _ = Vᵀ * ((B₂ * B₂) * B₂) * V := by rw [hsq]
      _ = Vᵀ * (B₂ * (B₂ * B₂)) * V := by simp only [Matrix.mul_assoc]
      _ = Vᵀ * (B₂ * (B₁ * B₁)) * V := by rw [← hsq]
      _ = (Vᵀ * B₂ * (V * Vᵀ)) * (B₁ * B₁) * V := by simp [hVVt, Matrix.mul_assoc]
      _ = C * (Vᵀ * (B₁ * B₁) * V) := by simp only [C, Matrix.mul_assoc]
      _ = C * (D * D) := by rw [hD2_eq]
  have hDC_comm : D * C = C * D := by
    ext i j
    have hij := congrFun (congrFun hD2C_comm i) j
    have hD2 : D * D = Matrix.diagonal (fun k => (μ k) ^ 2) := by
      rw [Matrix.diagonal_mul_diagonal]; congr 1; ext k; ring
    rw [hD2, Matrix.diagonal_mul, Matrix.mul_diagonal] at hij
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hμ_eq : μ i = μ j
    · rw [hμ_eq]; ring
    · have hsum_pos : 0 < μ i + μ j := by
        rcases eq_or_lt_of_le (hμ_nn i) with hi0 | hi_pos
        · have hj_ne : μ j ≠ 0 := fun hj0 => hμ_eq (hi0.symm.trans hj0.symm)
          have hj_pos : 0 < μ j := lt_of_le_of_ne (hμ_nn j) hj_ne.symm
          linarith
        · linarith [hμ_nn j]
      have hfac : (μ i - μ j) * (μ i + μ j) * C i j = 0 := by linarith
      have hdiff_ne : μ i - μ j ≠ 0 := sub_ne_zero.mpr hμ_eq
      have hC0 : C i j = 0 := by
        rcases mul_eq_zero.mp hfac with h1 | h2
        · exact False.elim ((mul_ne_zero hdiff_ne hsum_pos.ne') h1)
        · exact h2
      simp [hC0]
  set E : Mat3 := D - C
  have hD_tr_eq : Dᵀ = D := Matrix.diagonal_transpose _
  have hE_symm : Eᵀ = E := by simp [E, Matrix.transpose_sub, hD_tr_eq, hC_symm]
  have hE_prod : E * (D + C) = 0 := by
    have hexp : (D - C) * (D + C) = D * D + D * C - (C * D + C * C) := by
      ext i j; simp [Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Fin.sum_univ_three]; ring
    rw [show E = D - C from rfl, hexp, hDC_comm, hC2_eq]
    abel
  have hE_zero : E = 0 := by
    have hvec : ∀ v : Fin 3 → ℝ, E.mulVec v = 0 := by
      intro v
      set w := E.mulVec v
      have hprod0 : (E * (D + C) * E).mulVec v = 0 := by rw [hE_prod, Matrix.zero_mul, Matrix.zero_mulVec]
      have hdot0 : dotProduct v ((E * (D + C) * E).mulVec v) = 0 := by rw [hprod0, dotProduct_zero]
      have hsplit : dotProduct v ((E * (D + C) * E).mulVec v) =
          dotProduct w (D.mulVec w) + dotProduct w (C.mulVec w) := by
        calc dotProduct v ((E * (D + C) * E).mulVec v)
            = dotProduct v (E.mulVec ((D + C).mulVec w)) := by
                simp [w, Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = dotProduct (Eᵀ.mulVec v) ((D + C).mulVec w) := dotProduct_mulVec_transpose _ _ _
          _ = dotProduct w (D.mulVec w + C.mulVec w) := by rw [hE_symm, Matrix.add_mulVec]
          _ = dotProduct w (D.mulVec w) + dotProduct w (C.mulVec w) := dotProduct_add _ _ _
      rw [hsplit] at hdot0
      have hwD : dotProduct w (D.mulVec w) = 0 :=
        le_antisymm (by linarith [hC_psd.2 w]) (hD_psd.2 w)
      have hwC : dotProduct w (C.mulVec w) = 0 :=
        le_antisymm (by linarith [hD_psd.2 w]) (hC_psd.2 w)
      have hDw0 : D.mulVec w = 0 := mulVec_eq_zero_of_isSymmPSD3 hD_psd hwD
      have hCw0 : C.mulVec w = 0 := mulVec_eq_zero_of_isSymmPSD3 hC_psd hwC
      have hEw0 : E.mulVec w = 0 := by
        simp [E, Matrix.sub_mulVec, hDw0, hCw0]
      have hww0 : dotProduct w w = 0 := by
        calc dotProduct w w
            = dotProduct (Eᵀ.mulVec v) w := by rw [hE_symm]
          _ = dotProduct v (E.mulVec w) := (dotProduct_mulVec_transpose _ _ _).symm
          _ = 0 := by rw [hEw0, dotProduct_zero]
      ext i
      change w i = 0
      have hi : w i * w i ≤ ∑ j : Fin 3, w j * w j :=
        Finset.single_le_sum (fun j _ => mul_self_nonneg (w j)) (Finset.mem_univ i)
      unfold dotProduct at hww0
      nlinarith [mul_self_nonneg (w i)]
    ext i j
    have hj := congrFun (hvec (Pi.single j 1)) i
    fin_cases i <;> fin_cases j <;>
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hj
  have hC_eq_D : C = D := (sub_eq_zero.mp hE_zero).symm
  calc B₁
      = V * D * Vᵀ := hspec₁
    _ = V * C * Vᵀ := by rw [hC_eq_D]
    _ = (V * Vᵀ) * B₂ * (V * Vᵀ) := by simp only [C, Matrix.mul_assoc]
    _ = B₂ := by simp [hVVt]

private def frobNormSq3 (A : Mat3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, (A i j) ^ 2

private lemma frobNormSq3_eq_trace_sq_of_symm {A : Mat3} (hA : Aᵀ = A) :
    frobNormSq3 A = Matrix.trace (A * A) := by
  unfold frobNormSq3 Matrix.trace Matrix.diag
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hij : A j i = A i j := congrFun (congrFun hA i) j
  rw [hij, sq]

private def spectrahedron3 : Set Mat3 :=
  {S : Mat3 | IsSymmPSD3 S ∧ Matrix.trace S = 3}

private lemma matSqrt3_entry_abs_le {S : Mat3} (hS : S ∈ spectrahedron3) (i j : Fin 3) :
    |matSqrt3 S i j| ≤ 2 := by
  obtain ⟨hB_psd, hB_sq⟩ := matSqrt3_spec hS.1
  have hfrob : frobNormSq3 (matSqrt3 S) = 3 := by
    rw [frobNormSq3_eq_trace_sq_of_symm hB_psd.1, hB_sq, hS.2]
  have hij_le : (matSqrt3 S i j) ^ 2 ≤ frobNormSq3 (matSqrt3 S) := by
    unfold frobNormSq3
    have h1 : (matSqrt3 S i j) ^ 2 ≤ ∑ k : Fin 3, (matSqrt3 S i k) ^ 2 :=
      Finset.single_le_sum (fun k _ => sq_nonneg _) (Finset.mem_univ j)
    have h2 : ∑ k : Fin 3, (matSqrt3 S i k) ^ 2 ≤
        ∑ r : Fin 3, ∑ k : Fin 3, (matSqrt3 S r k) ^ 2 :=
      Finset.single_le_sum (fun r _ => Finset.sum_nonneg (fun k _ => sq_nonneg _))
        (Finset.mem_univ i)
    exact h1.trans h2
  rw [hfrob] at hij_le
  rw [abs_le]
  exact ⟨by nlinarith [sq_nonneg (matSqrt3 S i j)], by nlinarith [sq_nonneg (matSqrt3 S i j)]⟩

private lemma continuousOn_matSqrt3 : ContinuousOn matSqrt3 spectrahedron3 := by
  let K : Set (Fin 3 → Fin 3 → ℝ) :=
    Set.pi Set.univ (fun _ : Fin 3 => Set.pi Set.univ (fun _ : Fin 3 => Icc (-2 : ℝ) 2))
  have hK : IsCompact K :=
    isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_Icc))
  let Cpi : Set (Fin 3 → Fin 3 → ℝ) := {S | Matrix.of S ∈ spectrahedron3}
  have hc_pi : ContinuousOn (fun S : Fin 3 → Fin 3 → ℝ => (matSqrt3 (Matrix.of S) : Fin 3 → Fin 3 → ℝ)) Cpi := by
    refine continuousOn_of_closed_graph_compact (K := K) hK
      (P := fun (S B : Fin 3 → Fin 3 → ℝ) =>
        IsSymmPSD3 (Matrix.of B) ∧ Matrix.of B * Matrix.of B = Matrix.of S)
      (fun S hS i _ => fun j _ => abs_le.mp (matSqrt3_entry_abs_le hS i j))
      (fun S hS => matSqrt3_spec hS.1)
      (fun S hS B _ hPB =>
        eq_of_isSymmPSD3_sq_eq hPB.1 (matSqrt3_spec hS.1).1
          (hPB.2.trans (matSqrt3_spec hS.1).2.symm))
      (fun sSeq bSeq S₀ B₀ _ _ _ hSlim hBlim hP => ?_)
    have h_entry : ∀ i j : Fin 3, Tendsto (fun n => bSeq n i j) atTop (𝓝 (B₀ i j)) := by
      rw [tendsto_pi_nhds] at hBlim
      exact fun i j => tendsto_pi_nhds.mp (hBlim i) j
    have hB₀_symm : (Matrix.of B₀)ᵀ = Matrix.of B₀ := by
      ext i j
      have h1 : Tendsto (fun n => (Matrix.of (bSeq n))ᵀ i j) atTop (𝓝 ((Matrix.of B₀)ᵀ i j)) :=
        h_entry j i
      have h2 : (fun n => (Matrix.of (bSeq n))ᵀ i j) = fun n => bSeq n i j := by
        ext n; exact congrFun (congrFun (hP n).1.1 i) j
      rw [h2] at h1
      exact tendsto_nhds_unique h1 (h_entry i j)
    have hB₀_psd : ∀ v : Fin 3 → ℝ, 0 ≤ dotProduct v ((Matrix.of B₀).mulVec v) := by
      intro v
      have hc : Continuous (fun B : Fin 3 → Fin 3 → ℝ => dotProduct v ((Matrix.of B).mulVec v)) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_three]
        have he (r s : Fin 3) : Continuous (fun B : Fin 3 → Fin 3 → ℝ => B r s) :=
          (continuous_apply s).comp (continuous_apply r)
        fun_prop
      exact ge_of_tendsto (hc.continuousAt.tendsto.comp hBlim)
        (Eventually.of_forall (fun n => (hP n).1.2 v))
    have hB₀_sq : Matrix.of B₀ * Matrix.of B₀ = Matrix.of S₀ := by
      ext i j
      have hc_ij : Continuous (fun B : Fin 3 → Fin 3 → ℝ => ∑ k : Fin 3, B i k * B k j) := by
        simp only [Fin.sum_univ_three]
        have he (r s : Fin 3) : Continuous (fun B : Fin 3 → Fin 3 → ℝ => B r s) :=
          (continuous_apply s).comp (continuous_apply r)
        fun_prop
      have h1 : Tendsto (fun n => (Matrix.of (bSeq n) * Matrix.of (bSeq n)) i j)
          atTop (𝓝 ((Matrix.of B₀ * Matrix.of B₀) i j)) := by
        simpa only [Matrix.mul_apply, Matrix.of_apply, Function.comp_def] using
          hc_ij.continuousAt.tendsto.comp hBlim
      have h2 : (fun n => (Matrix.of (bSeq n) * Matrix.of (bSeq n)) i j) =
          fun n => sSeq n i j := by
        ext n; exact congrFun (congrFun (hP n).2 i) j
      rw [h2] at h1
      have h3 : Tendsto (fun n => sSeq n i j) atTop (𝓝 (S₀ i j)) := by
        rw [tendsto_pi_nhds] at hSlim
        exact tendsto_pi_nhds.mp (hSlim i) j
      exact tendsto_nhds_unique h1 h3
    exact ⟨⟨hB₀_symm, hB₀_psd⟩, hB₀_sq⟩
  exact hc_pi

/-! ### 3. 3D Weinberger center existence, uniform radius, uniqueness, and continuity -/

private def ppwScale3 {Ω : Set Space3} (Sp : DirichletFirst4Spectrum3D Ω) : ℝ :=
  Real.sqrt Sp.lam1 / Real.pi

private lemma ppwScale3_pos {Ω : Set Space3} (Sp : DirichletFirst4Spectrum3D Ω) :
    0 < ppwScale3 Sp :=
  div_pos (Real.sqrt_pos.mpr Sp.lam1_pos) Real.pi_pos

private def trialCoord3 {Ω : Set Space3} (Sp : DirichletFirst4Spectrum3D Ω)
    (B : Mat3) (b x : Space3) : Space3 :=
  sub3 (smul3 (ppwScale3 Sp) (matAct3 B x)) b

private lemma continuous_abPotential3 : Continuous abPotential3 :=
  (Differentiable.continuous (fun y => (hasFDerivAt_abPotential3 y).differentiableAt))

private lemma abs_abVec3_coords_le (y : Space3) :
    |(abVec3 y).1| ≤ 1 ∧ |(abVec3 y).2.1| ≤ 1 ∧ |(abVec3 y).2.2| ≤ 1 := by
  have hb := abVec3_normSq_le y
  unfold normSq3 at hb
  refine ⟨abs_le.mpr ⟨by nlinarith [sq_nonneg (abVec3 y).2.1, sq_nonneg (abVec3 y).2.2],
      by nlinarith [sq_nonneg (abVec3 y).2.1, sq_nonneg (abVec3 y).2.2]⟩,
    abs_le.mpr ⟨by nlinarith [sq_nonneg (abVec3 y).1, sq_nonneg (abVec3 y).2.2],
      by nlinarith [sq_nonneg (abVec3 y).1, sq_nonneg (abVec3 y).2.2]⟩,
    abs_le.mpr ⟨by nlinarith [sq_nonneg (abVec3 y).1, sq_nonneg (abVec3 y).2.1],
      by nlinarith [sq_nonneg (abVec3 y).1, sq_nonneg (abVec3 y).2.1]⟩⟩

private lemma hasDerivAt_abPotential3_comp {y₁ y₂ y₃ : ℝ → ℝ} {t y₁' y₂' y₃' : ℝ}
    (h1 : HasDerivAt y₁ y₁' t) (h2 : HasDerivAt y₂ y₂' t) (h3 : HasDerivAt y₃ y₃' t) :
    HasDerivAt (fun s => abPotential3 (y₁ s, y₂ s, y₃ s))
      ((abVec3 (y₁ t, y₂ t, y₃ t)).1 * y₁' +
       (abVec3 (y₁ t, y₂ t, y₃ t)).2.1 * y₂' +
       (abVec3 (y₁ t, y₂ t, y₃ t)).2.2 * y₃') t := by
  set yt : Space3 := (y₁ t, y₂ t, y₃ t)
  have hint_1d : HasDerivAt (fun u : ℝ => ∫ s in (0 : ℝ)..u, abProfile3 s)
      (abProfile3 (normSq3 yt)) (normSq3 yt) :=
    intervalIntegral.integral_hasDerivAt_right
      (continuous_abProfile3.intervalIntegrable 0 (normSq3 yt))
      (continuous_abProfile3.stronglyMeasurableAtFilter volume _)
      continuous_abProfile3.continuousAt
  have hnsq : HasDerivAt (fun s : ℝ => normSq3 (y₁ s, y₂ s, y₃ s))
      (2 * y₁ t * y₁' + 2 * y₂ t * y₂' + 2 * y₃ t * y₃') t := by
    have hs1 := (h1.mul h1).congr_deriv (by ring : y₁' * y₁ t + y₁ t * y₁' = 2 * y₁ t * y₁')
    have hs2 := (h2.mul h2).congr_deriv (by ring : y₂' * y₂ t + y₂ t * y₂' = 2 * y₂ t * y₂')
    have hs3 := (h3.mul h3).congr_deriv (by ring : y₃' * y₃ t + y₃ t * y₃' = 2 * y₃ t * y₃')
    exact ((hs1.add hs2).add hs3).congr_of_eventuallyEq
      (Eventually.of_forall (fun s => by dsimp [normSq3]; ring))
  have hcomp := (hint_1d.comp t hnsq).const_mul (1 / 2 : ℝ)
  change HasDerivAt (fun s => abPotential3 (y₁ s, y₂ s, y₃ s)) _ t at hcomp
  refine hcomp.congr_deriv ?_
  dsimp [abVec3, yt]
  ring

private lemma abs_abPotential3_le (y : Space3) :
    abPotential3 y ≤ |y.1| + |y.2.1| + |y.2.2| := by
  let g : ℝ → ℝ := fun t => abPotential3 (t * y.1, t * y.2.1, t * y.2.2)
  let g' : ℝ → ℝ := fun t =>
    (abVec3 (t * y.1, t * y.2.1, t * y.2.2)).1 * y.1 +
    (abVec3 (t * y.1, t * y.2.1, t * y.2.2)).2.1 * y.2.1 +
    (abVec3 (t * y.1, t * y.2.1, t * y.2.2)).2.2 * y.2.2
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := by
    intro t
    have hc1 : HasDerivAt (fun s : ℝ => s * y.1) y.1 t := by
      simpa using (hasDerivAt_id t).mul_const y.1
    have hc2 : HasDerivAt (fun s : ℝ => s * y.2.1) y.2.1 t := by
      simpa using (hasDerivAt_id t).mul_const y.2.1
    have hc3 : HasDerivAt (fun s : ℝ => s * y.2.2) y.2.2 t := by
      simpa using (hasDerivAt_id t).mul_const y.2.2
    exact hasDerivAt_abPotential3_comp hc1 hc2 hc3
  have hyt : Continuous (fun t : ℝ => (t * y.1, t * y.2.1, t * y.2.2)) :=
    Continuous.prodMk (continuous_id.mul continuous_const)
      (Continuous.prodMk (continuous_id.mul continuous_const) (continuous_id.mul continuous_const))
  have hcg' : Continuous g' :=
    (((contDiff_abVec3_1.continuous.comp hyt).mul continuous_const).add
      ((contDiff_abVec3_2.continuous.comp hyt).mul continuous_const)).add
      ((contDiff_abVec3_3.continuous.comp hyt).mul continuous_const)
  have hftc : g 1 - g 0 = ∫ t in (0 : ℝ)..1, g' t :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hg_deriv t)
      (hcg'.intervalIntegrable 0 1)).symm
  have hg0 : g 0 = 0 := by simp [g, abPotential3, normSq3]
  have hg1 : g 1 = abPotential3 y := by
    have : ((1 : ℝ) * y.1, (1 : ℝ) * y.2.1, (1 : ℝ) * y.2.2) = y := by
      rcases y with ⟨y₁, y₂, y₃⟩; simp
    dsimp [g]; rw [this]
  have huIoc : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖g' t‖ ≤ |y.1| + |y.2.1| + |y.2.2| := by
    rw [Set.uIoc_of_le zero_le_one]
    intro t _
    rw [Real.norm_eq_abs]
    dsimp only [g']
    obtain ⟨h1, h2, h3⟩ := abs_abVec3_coords_le (t * y.1, t * y.2.1, t * y.2.2)
    calc
      |(abVec3 _).1 * y.1 + (abVec3 _).2.1 * y.2.1 + (abVec3 _).2.2 * y.2.2|
        ≤ |(abVec3 _).1 * y.1 + (abVec3 _).2.1 * y.2.1| + |(abVec3 _).2.2 * y.2.2| :=
          abs_add_le _ _
      _ ≤ |(abVec3 _).1 * y.1| + |(abVec3 _).2.1 * y.2.1| + |(abVec3 _).2.2 * y.2.2| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ = |(abVec3 _).1| * |y.1| + |(abVec3 _).2.1| * |y.2.1| + |(abVec3 _).2.2| * |y.2.2| := by
          simp only [abs_mul]
      _ ≤ 1 * |y.1| + 1 * |y.2.1| + 1 * |y.2.2| :=
          add_le_add
            (add_le_add (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
              (mul_le_mul_of_nonneg_right h2 (abs_nonneg _)))
            (mul_le_mul_of_nonneg_right h3 (abs_nonneg _))
      _ = |y.1| + |y.2.1| + |y.2.2| := by ring
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const huIoc
  rw [← hftc, hg1, hg0, sub_zero, Real.norm_eq_abs,
      abs_of_nonneg (abPotential3_nonneg_and_coercive y).1] at hnorm
  simpa using hnorm

private def weinbergerEnergy3 {Ω : Set Space3} (Sp : DirichletFirst4Spectrum3D Ω)
    (B : Mat3) (b : Space3) : ℝ :=
  ∫ x : Space3, abPotential3 (trialCoord3 Sp B b x) * (Sp.u1 x) ^ 2

private lemma continuous_trialCoord3 {Ω : Set Space3} (Sp : DirichletFirst4Spectrum3D Ω) :
    Continuous (fun p : (Mat3 × Space3) × Space3 => trialCoord3 Sp p.1.1 p.1.2 p.2) := by
  unfold trialCoord3 sub3 smul3 matAct3
  have hc (r s : Fin 3) : Continuous (fun p : (Mat3 × Space3) × Space3 => p.1.1 r s) :=
    (continuous_matEntry3 r s).comp (continuous_fst.comp continuous_fst)
  refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_) <;> fun_prop

private lemma continuous_trialCoord3_x {Ω : Set Space3} (Sp : DirichletFirst4Spectrum3D Ω)
    (B : Mat3) (b : Space3) :
    Continuous (fun x : Space3 => trialCoord3 Sp B b x) :=
  (continuous_trialCoord3 Sp).comp
    ((continuous_const : Continuous (fun _ : Space3 => (B, b))).prodMk continuous_id)

private lemma tendsto_comp_explicit {α β γ : Type*} {f : α → β} {g : β → γ}
    {l₁ : Filter α} {l₂ : Filter β} {l₃ : Filter γ}
    (hg : Tendsto g l₂ l₃) (hf : Tendsto f l₁ l₂) :
    Tendsto (fun x => g (f x)) l₁ l₃ :=
  hg.comp hf

private lemma tendsto_curry2 {α β δ : Type*}
    [TopologicalSpace α] [TopologicalSpace β] [TopologicalSpace δ]
    (G : α → β → δ) (hG : Continuous (fun q : α × β => G q.1 q.2))
    {aSeq : ℕ → α} {bSeq : ℕ → β} {a₀ : α} {b₀ : β}
    (ha : Tendsto aSeq atTop (𝓝 a₀)) (hb : Tendsto bSeq atTop (𝓝 b₀)) :
    Tendsto (fun n => G (aSeq n) (bSeq n)) atTop (𝓝 (G a₀ b₀)) :=
  (hG.tendsto (a₀, b₀)).comp (ha.prodMk_nhds hb)

private lemma tendsto_curry3 {α β γ δ : Type*}
    [TopologicalSpace α] [TopologicalSpace β] [TopologicalSpace γ] [TopologicalSpace δ]
    (G : α → β → γ → δ) (hG : Continuous (fun p : (α × β) × γ => G p.1.1 p.1.2 p.2))
    {aSeq : ℕ → α} {bSeq : ℕ → β} {cSeq : ℕ → γ} {a₀ : α} {b₀ : β} {c₀ : γ}
    (ha : Tendsto aSeq atTop (𝓝 a₀)) (hb : Tendsto bSeq atTop (𝓝 b₀))
    (hc : Tendsto cSeq atTop (𝓝 c₀)) :
    Tendsto (fun n => G (aSeq n) (bSeq n) (cSeq n)) atTop (𝓝 (G a₀ b₀ c₀)) :=
  (hG.tendsto ((a₀, b₀), c₀)).comp ((ha.prodMk_nhds hb).prodMk_nhds hc)

private lemma tendsto_integral_mul_u1Sq3 {Ω : Set Space3} (Sp : DirichletFirst4Spectrum3D Ω)
    (F : ℕ → Space3 → ℝ) (f : Space3 → ℝ) (M : ℝ)
    (hcont : ∀ n : ℕ, Continuous (F n))
    (hbd : ∀ n : ℕ, ∀ x ∈ Ω, |F n x| ≤ M)
    (hlim : ∀ x : Space3, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => ∫ x : Space3, F n x * (Sp.u1 x) ^ 2)
      atTop (𝓝 (∫ x : Space3, f x * (Sp.u1 x) ^ 2)) := by
  let Mpos : ℝ := max M 0
  have hu1_sq : AEStronglyMeasurable (fun x : Space3 => (Sp.u1 x) ^ 2) volume :=
    Sp.memH1_u1.aestronglyMeasurable_val.pow 2
  refine tendsto_integral_of_dominated_convergence
    (F := fun n x => F n x * (Sp.u1 x) ^ 2)
    (f := fun x => f x * (Sp.u1 x) ^ 2)
    (fun x => Mpos * (Sp.u1 x) ^ 2)
    (fun n => (hcont n).aestronglyMeasurable.mul hu1_sq)
    (Sp.memH1_u1.integrable_sq.const_mul Mpos)
    (fun n => ae_of_all _ (fun x => ?_))
    (ae_of_all _ (fun x => (hlim x).mul_const ((Sp.u1 x) ^ 2)))
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (Sp.u1 x))]
  by_cases hx : x ∈ Ω
  · exact mul_le_mul_of_nonneg_right ((hbd n x hx).trans (le_max_left M 0)) (sq_nonneg _)
  · rw [(Sp.memH1_u1.zero_outside x hx).1]; simp

private lemma continuous_weinbergerEnergy3_b {Ω : Set Space3} (Sp : DirichletFirst4Spectrum3D Ω)
    (B : Mat3) :
    Continuous (fun b : Space3 => weinbergerEnergy3 Sp B b) := by
  unfold weinbergerEnergy3
  rw [continuous_iff_seqContinuous]
  intro u b hub
  dsimp only [Function.comp_def]
  obtain ⟨R, hR⟩ := Sp.isBounded_domain.subset_closedBall (0 : Space3)
  obtain ⟨Ru, hRu⟩ :=
    (Metric.isBounded_range_of_tendsto u hub).subset_closedBall (0 : Space3)
  let K : Set (Space3 × Space3) :=
    Metric.closedBall (0 : Space3) (max Ru ‖b‖) ×ˢ Metric.closedBall (0 : Space3) R
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hcont_pot : Continuous (fun q : Space3 × Space3 =>
      abPotential3 (trialCoord3 Sp B q.1 q.2)) :=
    continuous_abPotential3.comp
      ((continuous_trialCoord3 Sp).comp
        (((continuous_const : Continuous (fun _ : Space3 × Space3 => B)).prodMk
          continuous_fst).prodMk continuous_snd))
  obtain ⟨M₀, hM₀⟩ := hK.bddAbove_image hcont_pot.abs.continuousOn
  refine tendsto_integral_mul_u1Sq3 Sp
    (fun n x => abPotential3 (trialCoord3 Sp B (u n) x))
    (fun x => abPotential3 (trialCoord3 Sp B b x))
    M₀
    (fun n => Continuous.comp (g := abPotential3) continuous_abPotential3
      (continuous_trialCoord3_x Sp B (u n)))
    (fun n x hx => ?_)
    (fun x => ?_)
  · have hun : u n ∈ Metric.closedBall (0 : Space3) (max Ru ‖b‖) :=
      Metric.closedBall_subset_closedBall (le_max_left _ _) (hRu ⟨n, rfl⟩)
    exact hM₀ ⟨(u n, x), ⟨hun, hR hx⟩, rfl⟩
  · exact tendsto_curry2 (fun b' x' => abPotential3 (trialCoord3 Sp B b' x'))
      hcont_pot hub tendsto_const_nhds

/-- Uniform coercivity radius `Bmax > 0` for all `B : Mat3` with `|B i j| ≤ 2`:
whenever `Bmax < max |b.1| (max |b.2.1| |b.2.2|)` (or `Bmax^2 < normSq3 b`),
`weinbergerEnergy3 Sp B zero3 < weinbergerEnergy3 Sp B b`. -/
private lemma exists_uniform_weinberger_radius3 {Ω : Set Space3} (Sp : DirichletFirst4Spectrum3D Ω) :
    ∃ Bmax : ℝ, 0 < Bmax ∧ ∀ B : Mat3, (∀ i j, |B i j| ≤ 2) →
      ∀ b : Space3, Bmax < max |b.1| (max |b.2.1| |b.2.2|) →
        weinbergerEnergy3 Sp B zero3 < weinbergerEnergy3 Sp B b := by
  obtain ⟨R, hR⟩ := Sp.isBounded_domain.subset_closedBall (0 : Space3)
  let Rpos : ℝ := max R 1
  have hRpos : 0 < Rpos := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  let L : ℝ := 6 * ppwScale3 Sp * Rpos
  have hL_pos : 0 < L := mul_pos (mul_pos (by norm_num) (ppwScale3_pos Sp)) hRpos
  have hbx_le : ∀ B : Mat3, (∀ i j, |B i j| ≤ 2) → ∀ x ∈ Ω,
      |(smul3 (ppwScale3 Sp) (matAct3 B x)).1| ≤ L ∧
      |(smul3 (ppwScale3 Sp) (matAct3 B x)).2.1| ≤ L ∧
      |(smul3 (ppwScale3 Sp) (matAct3 B x)).2.2| ≤ L := by
    intro B hB x hx
    have hxball : x ∈ Metric.closedBall (0 : Space3) R := hR hx
    rw [Metric.mem_closedBall, Prod.dist_eq, Prod.dist_eq] at hxball
    simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, Real.dist_eq] at hxball
    have hx1 : |x.1| ≤ Rpos := ((le_max_left _ _).trans hxball).trans (le_max_left R 1)
    have hx2 : |x.2.1| ≤ Rpos :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans hxball)).trans (le_max_left R 1)
    have hx3 : |x.2.2| ≤ Rpos :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans hxball)).trans (le_max_left R 1)
    have hσ : 0 < ppwScale3 Sp := ppwScale3_pos Sp
    have hrow (i : Fin 3) :
        |ppwScale3 Sp * (B i 0 * x.1 + B i 1 * x.2.1 + B i 2 * x.2.2)| ≤ L := by
      rw [abs_mul, abs_of_pos hσ]
      have hsum : |B i 0 * x.1 + B i 1 * x.2.1 + B i 2 * x.2.2| ≤ 6 * Rpos := by
        calc
          |B i 0 * x.1 + B i 1 * x.2.1 + B i 2 * x.2.2|
            ≤ |B i 0 * x.1 + B i 1 * x.2.1| + |B i 2 * x.2.2| := abs_add_le _ _
          _ ≤ |B i 0 * x.1| + |B i 1 * x.2.1| + |B i 2 * x.2.2| :=
              add_le_add (abs_add_le _ _) le_rfl
          _ = |B i 0| * |x.1| + |B i 1| * |x.2.1| + |B i 2| * |x.2.2| := by simp [abs_mul]
          _ ≤ 2 * Rpos + 2 * Rpos + 2 * Rpos :=
              add_le_add
                (add_le_add (mul_le_mul (hB i 0) hx1 (abs_nonneg _) (by norm_num))
                  (mul_le_mul (hB i 1) hx2 (abs_nonneg _) (by norm_num)))
                (mul_le_mul (hB i 2) hx3 (abs_nonneg _) (by norm_num))
          _ = 6 * Rpos := by ring
      calc ppwScale3 Sp * |B i 0 * x.1 + B i 1 * x.2.1 + B i 2 * x.2.2|
          ≤ ppwScale3 Sp * (6 * Rpos) := mul_le_mul_of_nonneg_left hsum hσ.le
        _ = L := by dsimp [L]; ring
    exact ⟨hrow 0, hrow 1, hrow 2⟩
  have hW0_le : ∀ B : Mat3, (∀ i j, |B i j| ≤ 2) →
      weinbergerEnergy3 Sp B zero3 ≤ 3 * L := by
    intro B hB
    have hpt : ∀ x : Space3,
        abPotential3 (trialCoord3 Sp B zero3 x) * (Sp.u1 x) ^ 2 ≤ (3 * L) * (Sp.u1 x) ^ 2 := by
      intro x
      by_cases hx : x ∈ Ω
      · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        obtain ⟨h1, h2, h3⟩ := hbx_le B hB x hx
        have htc : trialCoord3 Sp B zero3 x = smul3 (ppwScale3 Sp) (matAct3 B x) := by
          unfold trialCoord3 sub3 zero3; rcases smul3 (ppwScale3 Sp) (matAct3 B x) with ⟨a, c, d⟩; simp
        rw [htc]
        exact (abs_abPotential3_le _).trans (by linarith)
      · rw [(Sp.memH1_u1.zero_outside x hx).1]; simp
    calc weinbergerEnergy3 Sp B zero3
        ≤ ∫ x : Space3, (3 * L) * (Sp.u1 x) ^ 2 :=
          integral_mono (integrable_cont_mul_u1Sq3 Sp
            (continuous_abPotential3.comp (continuous_trialCoord3_x Sp B zero3)))
            (Sp.memH1_u1.integrable_sq.const_mul _) hpt
      _ = (3 * L) * ∫ x : Space3, (Sp.u1 x) ^ 2 := integral_const_mul _ _
      _ = 3 * L := by rw [Sp.norm_sq_u1, mul_one]
  refine ⟨4 * L + 2, by positivity, fun B hB b hb => ?_⟩
  have hpt_lb : ∀ x : Space3,
      (3 * L + 1) * (Sp.u1 x) ^ 2 ≤ abPotential3 (trialCoord3 Sp B b x) * (Sp.u1 x) ^ 2 := by
    intro x
    by_cases hx : x ∈ Ω
    · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      obtain ⟨h1, h2, h3⟩ := hbx_le B hB x hx
      have hco := (abPotential3_nonneg_and_coercive (trialCoord3 Sp B b x)).2
      set z := smul3 (ppwScale3 Sp) (matAct3 B x)
      have hmax_coord : 3 * L + 2 < max |z.1 - b.1| (max |z.2.1 - b.2.1| |z.2.2 - b.2.2|) := by
        rcases lt_max_iff.mp hb with hb1 | hb23
        · have : 3 * L + 2 < |z.1 - b.1| := by
            have := abs_sub_abs_le_abs_sub b.1 z.1
            rw [abs_sub_comm] at this
            linarith
          exact lt_max_of_lt_left this
        · rcases lt_max_iff.mp hb23 with hb2 | hb3
          · have : 3 * L + 2 < |z.2.1 - b.2.1| := by
              have := abs_sub_abs_le_abs_sub b.2.1 z.2.1
              rw [abs_sub_comm] at this
              linarith
            exact lt_max_of_lt_right (lt_max_of_lt_left this)
          · have : 3 * L + 2 < |z.2.2 - b.2.2| := by
              have := abs_sub_abs_le_abs_sub b.2.2 z.2.2
              rw [abs_sub_comm] at this
              linarith
            exact lt_max_of_lt_right (lt_max_of_lt_right this)
      have hnsq : (3 * L + 2) ^ 2 ≤ normSq3 (trialCoord3 Sp B b x) := by
        change (3 * L + 2) ^ 2 ≤ (z.1 - b.1) ^ 2 + (z.2.1 - b.2.1) ^ 2 + (z.2.2 - b.2.2) ^ 2
        rcases lt_max_iff.mp hmax_coord with hc1 | hc23
        · have hsq := pow_le_pow_left₀ (by positivity) hc1.le 2
          rw [sq_abs] at hsq
          nlinarith [sq_nonneg (z.2.1 - b.2.1), sq_nonneg (z.2.2 - b.2.2)]
        · rcases lt_max_iff.mp hc23 with hc2 | hc3
          · have hsq := pow_le_pow_left₀ (by positivity) hc2.le 2
            rw [sq_abs] at hsq
            nlinarith [sq_nonneg (z.1 - b.1), sq_nonneg (z.2.2 - b.2.2)]
          · have hsq := pow_le_pow_left₀ (by positivity) hc3.le 2
            rw [sq_abs] at hsq
            nlinarith [sq_nonneg (z.1 - b.1), sq_nonneg (z.2.1 - b.2.1)]
      have hsqrt : 3 * L + 2 ≤ Real.sqrt (normSq3 (trialCoord3 Sp B b x)) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 3 * L + 2)]
        exact Real.sqrt_le_sqrt hnsq
      linarith
    · rw [(Sp.memH1_u1.zero_outside x hx).1]; simp
  have hWb_ge : 3 * L + 1 ≤ weinbergerEnergy3 Sp B b := by
    calc 3 * L + 1
        = (3 * L + 1) * ∫ x : Space3, (Sp.u1 x) ^ 2 := by rw [Sp.norm_sq_u1, mul_one]
      _ = ∫ x : Space3, (3 * L + 1) * (Sp.u1 x) ^ 2 := (integral_const_mul _ _).symm
      _ ≤ weinbergerEnergy3 Sp B b :=
          integral_mono (Sp.memH1_u1.integrable_sq.const_mul _)
            (integrable_cont_mul_u1Sq3 Sp
              (continuous_abPotential3.comp (continuous_trialCoord3_x Sp B b)))
            hpt_lb
  linarith [hW0_le B hB]

private lemma hasDerivAt_weinbergerEnergy3_line {Ω : Set Space3} (Sp : DirichletFirst4Spectrum3D Ω)
    (B : Mat3) (b w : Space3) :
    HasDerivAt (fun t : ℝ => weinbergerEnergy3 Sp B (add3 b (smul3 t w)))
      (- ∫ x : Space3, euclidDot3 w (abVec3 (trialCoord3 Sp B b x)) * (Sp.u1 x) ^ 2) 0 := by
  let F : ℝ → Space3 → ℝ := fun t x =>
    abPotential3 (trialCoord3 Sp B (add3 b (smul3 t w)) x) * (Sp.u1 x) ^ 2
  let F' : ℝ → Space3 → ℝ := fun t x =>
    (- euclidDot3 w (abVec3 (trialCoord3 Sp B (add3 b (smul3 t w)) x))) * (Sp.u1 x) ^ 2
  let bnd : Space3 → ℝ := fun x => (|w.1| + |w.2.1| + |w.2.2|) * (Sp.u1 x) ^ 2
  have hcont_bt (t : ℝ) : Continuous (fun x : Space3 => trialCoord3 Sp B (add3 b (smul3 t w)) x) :=
    continuous_trialCoord3_x Sp B (add3 b (smul3 t w))
  have hb0 : add3 b (smul3 0 w) = b := by
    unfold add3 smul3; rcases b with ⟨b₁, b₂, b₃⟩; simp
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (bound := bnd) (s := Metric.ball (0 : ℝ) 1)
    (Metric.ball_mem_nhds 0 zero_lt_one)
    (Eventually.of_forall (fun t =>
      ((continuous_abPotential3.comp (hcont_bt t)).aestronglyMeasurable.mul
        (Sp.memH1_u1.aestronglyMeasurable_val.pow 2))))
    (by
      have heq : F 0 = fun x => abPotential3 (trialCoord3 Sp B b x) * (Sp.u1 x) ^ 2 := by
        ext x; simp [F, hb0]
      rw [heq]
      exact integrable_cont_mul_u1Sq3 Sp (continuous_abPotential3.comp (continuous_trialCoord3_x Sp B b)))
    (by
      have heq : F' 0 = fun x => (- euclidDot3 w (abVec3 (trialCoord3 Sp B b x))) * (Sp.u1 x) ^ 2 := by
        ext x; simp [F', hb0]
      rw [heq]
      have hc0 := continuous_trialCoord3_x Sp B b
      have hcd : Continuous (fun x : Space3 => - euclidDot3 w (abVec3 (trialCoord3 Sp B b x))) := by
        dsimp [euclidDot3]
        exact ((((continuous_const.mul (contDiff_abVec3_1.continuous.comp hc0)).add
          (continuous_const.mul (contDiff_abVec3_2.continuous.comp hc0))).add
          (continuous_const.mul (contDiff_abVec3_3.continuous.comp hc0)))).neg
      exact hcd.aestronglyMeasurable.mul (Sp.memH1_u1.aestronglyMeasurable_val.pow 2))
    (ae_of_all _ (fun x t _ => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (Sp.u1 x))]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      dsimp only [F', euclidDot3]
      rw [abs_neg]
      obtain ⟨h1, h2, h3⟩ := abs_abVec3_coords_le (trialCoord3 Sp B (add3 b (smul3 t w)) x)
      calc
        |w.1 * (abVec3 _).1 + w.2.1 * (abVec3 _).2.1 + w.2.2 * (abVec3 _).2.2|
          ≤ |w.1 * (abVec3 _).1 + w.2.1 * (abVec3 _).2.1| + |w.2.2 * (abVec3 _).2.2| := abs_add_le _ _
        _ ≤ |w.1 * (abVec3 _).1| + |w.2.1 * (abVec3 _).2.1| + |w.2.2 * (abVec3 _).2.2| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ = |w.1| * |(abVec3 _).1| + |w.2.1| * |(abVec3 _).2.1| + |w.2.2| * |(abVec3 _).2.2| := by
            simp [abs_mul]
        _ ≤ |w.1| * 1 + |w.2.1| * 1 + |w.2.2| * 1 :=
            add_le_add
              (add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
                (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)))
              (mul_le_mul_of_nonneg_left h3 (abs_nonneg _))
        _ = |w.1| + |w.2.1| + |w.2.2| := by ring))
    (Sp.memH1_u1.integrable_sq.const_mul _)
    (ae_of_all _ (fun x t _ => by
      dsimp only [F, F']
      set bx := smul3 (ppwScale3 Sp) (matAct3 B x)
      have hc1 : HasDerivAt (fun s : ℝ => bx.1 - (b.1 + s * w.1)) (-w.1) t := by
        simpa using (((hasDerivAt_id t).mul_const w.1).const_add b.1).const_sub bx.1
      have hc2 : HasDerivAt (fun s : ℝ => bx.2.1 - (b.2.1 + s * w.2.1)) (-w.2.1) t := by
        simpa using (((hasDerivAt_id t).mul_const w.2.1).const_add b.2.1).const_sub bx.2.1
      have hc3 : HasDerivAt (fun s : ℝ => bx.2.2 - (b.2.2 + s * w.2.2)) (-w.2.2) t := by
        simpa using (((hasDerivAt_id t).mul_const w.2.2).const_add b.2.2).const_sub bx.2.2
      have hcomp := (hasDerivAt_abPotential3_comp hc1 hc2 hc3).mul_const ((Sp.u1 x) ^ 2)
      refine hcomp.congr_deriv ?_
      dsimp [trialCoord3, sub3, add3, smul3, bx, euclidDot3]
      ring))).2
  refine hres.congr_deriv ?_
  rw [← integral_neg]
  congr 1; ext x; simp [F', hb0]

private def IsWeinbergerCenter3 {Ω : Set Space3} (Sp : DirichletFirst4Spectrum3D Ω)
    (B : Mat3) (b : Space3) : Prop :=
  (∫ x : Space3, (abVec3 (trialCoord3 Sp B b x)).1 * (Sp.u1 x) ^ 2 = 0) ∧
  (∫ x : Space3, (abVec3 (trialCoord3 Sp B b x)).2.1 * (Sp.u1 x) ^ 2 = 0) ∧
  (∫ x : Space3, (abVec3 (trialCoord3 Sp B b x)).2.2 * (Sp.u1 x) ^ 2 = 0)

private lemma exists_weinbergerCenter3_in_box {Ω : Set Space3} (Sp : DirichletFirst4Spectrum3D Ω)
    {Bmax : ℝ} (hBmax_pos : 0 < Bmax)
    (hcoerc : ∀ B : Mat3, (∀ i j, |B i j| ≤ 2) →
      ∀ b : Space3, Bmax < max |b.1| (max |b.2.1| |b.2.2|) →
        weinbergerEnergy3 Sp B zero3 < weinbergerEnergy3 Sp B b)
    {B : Mat3} (hB : ∀ i j, |B i j| ≤ 2) :
    ∃ b : Space3, max |b.1| (max |b.2.1| |b.2.2|) ≤ Bmax ∧ IsWeinbergerCenter3 Sp B b := by
  let Kbox : Set Space3 := Metric.closedBall (0 : Space3) Bmax
  have hKbox : IsCompact Kbox := isCompact_closedBall _ _
  have h0_mem : zero3 ∈ Kbox := by
    rw [Metric.mem_closedBall, Prod.dist_eq, Prod.dist_eq]
    simp [hBmax_pos.le]
  obtain ⟨b, hbK, hb_min⟩ :=
    hKbox.exists_isMinOn ⟨zero3, h0_mem⟩ (continuous_weinbergerEnergy3_b Sp B).continuousOn
  have hglob : ∀ b' : Space3, weinbergerEnergy3 Sp B b ≤ weinbergerEnergy3 Sp B b' := by
    intro b'
    by_cases hb' : max |b'.1| (max |b'.2.1| |b'.2.2|) ≤ Bmax
    · apply hb_min
      rw [Metric.mem_closedBall, Prod.dist_eq, Prod.dist_eq]
      simpa [Real.dist_eq] using hb'
    · push Not at hb'
      exact (hb_min h0_mem).trans (hcoerc B hB b' hb').le
  have hdir : ∀ w : Space3,
      ∫ x : Space3, euclidDot3 w (abVec3 (trialCoord3 Sp B b x)) * (Sp.u1 x) ^ 2 = 0 := by
    intro w
    have hloc : IsLocalMin (fun t : ℝ => weinbergerEnergy3 Sp B (add3 b (smul3 t w))) 0 :=
      Eventually.of_forall (fun t => by
        have hb0 : add3 b (smul3 0 w) = b := by
          unfold add3 smul3; rcases b with ⟨b₁, b₂, b₃⟩; simp
        simp [hb0, hglob (add3 b (smul3 t w))])
    have h0 := hloc.hasDerivAt_eq_zero (hasDerivAt_weinbergerEnergy3_line Sp B b w)
    linarith
  have hb_bound : max |b.1| (max |b.2.1| |b.2.2|) ≤ Bmax := by
    rw [Metric.mem_closedBall, Prod.dist_eq, Prod.dist_eq] at hbK
    simpa [Real.dist_eq] using hbK
  refine ⟨b, hb_bound, ?_, ?_, ?_⟩
  · simpa [euclidDot3] using hdir (1, 0, 0)
  · simpa [euclidDot3] using hdir (0, 1, 0)
  · simpa [euclidDot3] using hdir (0, 0, 1)

/-- Furthermore, EVERY solution `b` to `IsWeinbergerCenter3 Sp B b` (not just the minimizer) lies
inside the uniform box `max |b.1| (max |b.2.1| |b.2.2|) ≤ Bmax` AND is unique whenever `B` is
strictly positive definite (`∀ v, ε * dotProduct v v ≤ dotProduct v (B.mulVec v)` with `ε > 0`). -/
private lemma eq_of_isWeinbergerCenter3_posDef {Ω : Set Space3} (Sp : DirichletFirst4Spectrum3D Ω)
    {B : Mat3} (hB_symm : Bᵀ = B) {δ : ℝ} (hδ : 0 < δ)
    (hB_pd : ∀ v : Fin 3 → ℝ, δ * dotProduct v v ≤ dotProduct v (B.mulVec v))
    {b₁ b₂ : Space3} (hc₁ : IsWeinbergerCenter3 Sp B b₁) (hc₂ : IsWeinbergerCenter3 Sp B b₂) :
    b₁ = b₂ := by
  by_contra hne
  let w : Space3 := sub3 b₁ b₂
  have hw_ne : w.1 ≠ 0 ∨ w.2.1 ≠ 0 ∨ w.2.2 ≠ 0 := by
    by_contra h0
    push Not at h0
    apply hne
    exact Prod.ext (sub_eq_zero.mp h0.1)
      (Prod.ext (sub_eq_zero.mp h0.2.1) (sub_eq_zero.mp h0.2.2))
  -- For each `x : Space3`, `s ↦ euclidDot3 w (abVec3 (trialCoord3 Sp B (add3 b₂ (smul3 s w)) x))`
  -- has nonpositive derivative `- wᵀ DF(...) w ≤ 0` everywhere on `ℝ`:
  let g : Space3 → ℝ := fun x =>
    euclidDot3 w (abVec3 (trialCoord3 Sp B b₂ x)) -
    euclidDot3 w (abVec3 (trialCoord3 Sp B b₁ x))
  have hg_cont : Continuous g := by
    dsimp only [g, euclidDot3]
    have hc_a := continuous_trialCoord3_x Sp B b₂
    have hc_b := continuous_trialCoord3_x Sp B b₁
    exact ((((continuous_const.mul (contDiff_abVec3_1.continuous.comp hc_a)).add
      (continuous_const.mul (contDiff_abVec3_2.continuous.comp hc_a))).add
      (continuous_const.mul (contDiff_abVec3_3.continuous.comp hc_a)))).sub
      ((((continuous_const.mul (contDiff_abVec3_1.continuous.comp hc_b)).add
      (continuous_const.mul (contDiff_abVec3_2.continuous.comp hc_b))).add
      (continuous_const.mul (contDiff_abVec3_3.continuous.comp hc_b))))
  have h1d : ∀ x : Space3, 0 ≤ g x ∧ (g x = 0 → euclidCross3 (trialCoord3 Sp B b₂ x) w = zero3) := by
    intro x
    let hx : ℝ → ℝ := fun s =>
      euclidDot3 w (abVec3 (trialCoord3 Sp B (add3 b₂ (smul3 s w)) x))
    let qx : ℝ → ℝ := fun s =>
      let y := trialCoord3 Sp B (add3 b₂ (smul3 s w)) x
      w.1 * euclidDot3 w (spaceGrad (fun p => (abVec3 p).1) y) +
      w.2.1 * euclidDot3 w (spaceGrad (fun p => (abVec3 p).2.1) y) +
      w.2.2 * euclidDot3 w (spaceGrad (fun p => (abVec3 p).2.2) y)
    have hh_deriv : ∀ s : ℝ, HasDerivAt hx (- qx s) s := by
      intro s
      set bx := smul3 (ppwScale3 Sp) (matAct3 B x)
      have hc1 : HasDerivAt (fun t : ℝ => bx.1 - (b₂.1 + t * w.1)) (-w.1) s := by
        simpa using (((hasDerivAt_id s).mul_const w.1).const_add b₂.1).const_sub bx.1
      have hc2 : HasDerivAt (fun t : ℝ => bx.2.1 - (b₂.2.1 + t * w.2.1)) (-w.2.1) s := by
        simpa using (((hasDerivAt_id s).mul_const w.2.1).const_add b₂.2.1).const_sub bx.2.1
      have hc3 : HasDerivAt (fun t : ℝ => bx.2.2 - (b₂.2.2 + t * w.2.2)) (-w.2.2) s := by
        simpa using (((hasDerivAt_id s).mul_const w.2.2).const_add b₂.2.2).const_sub bx.2.2
      have hyt : HasDerivAt (fun t : ℝ => trialCoord3 Sp B (add3 b₂ (smul3 t w)) x)
          (-w.1, -w.2.1, -w.2.2) s := hc1.prodMk (hc2.prodMk hc3)
      set y := trialCoord3 Sp B (add3 b₂ (smul3 s w)) x
      have hf1 : HasFDerivAt (fun p : Space3 => (abVec3 p).1) (fderiv ℝ (fun p => (abVec3 p).1) y) y :=
        (contDiff_abVec3_1.differentiable one_ne_zero y).hasFDerivAt
      have hf2 : HasFDerivAt (fun p : Space3 => (abVec3 p).2.1) (fderiv ℝ (fun p => (abVec3 p).2.1) y) y :=
        (contDiff_abVec3_2.differentiable one_ne_zero y).hasFDerivAt
      have hf3 : HasFDerivAt (fun p : Space3 => (abVec3 p).2.2) (fderiv ℝ (fun p => (abVec3 p).2.2) y) y :=
        (contDiff_abVec3_3.differentiable one_ne_zero y).hasFDerivAt
      have hd1 := (hf1.comp_hasDerivAt s hyt).const_mul w.1
      have hd2 := (hf2.comp_hasDerivAt s hyt).const_mul w.2.1
      have hd3 := (hf3.comp_hasDerivAt s hyt).const_mul w.2.2
      refine ((hd1.add hd2).add hd3).congr_deriv ?_
      have hlin (L : Space3 →L[ℝ] ℝ) :
          L (-w.1, -w.2.1, -w.2.2) =
            -(w.1 * L (1, 0, 0) + w.2.1 * L (0, 1, 0) + w.2.2 * L (0, 0, 1)) := by
        have hv : ((-w.1, -w.2.1, -w.2.2) : Space3) =
            (-w.1) • ((1, 0, 0) : Space3) + (-w.2.1) • ((0, 1, 0) : Space3) +
            (-w.2.2) • ((0, 0, 1) : Space3) := by
          ext <;> simp
        rw [hv, map_add, map_add, map_smul, map_smul, map_smul]
        simp [smul_eq_mul]; ring
      dsimp only [qx, spaceGrad, euclidDot3]
      rw [hlin (fderiv ℝ (fun p => (abVec3 p).1) y),
          hlin (fderiv ℝ (fun p => (abVec3 p).2.1) y),
          hlin (fderiv ℝ (fun p => (abVec3 p).2.2) y)]
      ring
    have hq_nn : ∀ s : ℝ, 0 ≤ qx s :=
      fun s => (abVec3_jacobian_quad_nonneg (trialCoord3 Sp B (add3 b₂ (smul3 s w)) x) w).1
    have hanti : Antitone hx :=
      antitone_of_deriv_nonpos (fun s => (hh_deriv s).differentiableAt)
        (fun s => by rw [(hh_deriv s).deriv]; linarith [hq_nn s])
    have hx0 : hx 0 = euclidDot3 w (abVec3 (trialCoord3 Sp B b₂ x)) := by
      have hb0 : add3 b₂ (smul3 0 w) = b₂ := by
        unfold add3 smul3; rcases b₂ with ⟨a, c, d⟩; simp
      simp [hx, hb0]
    have hx1 : hx 1 = euclidDot3 w (abVec3 (trialCoord3 Sp B b₁ x)) := by
      have hb1 : add3 b₂ (smul3 1 w) = b₁ := by
        unfold add3 smul3 w sub3
        exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))
      simp [hx, hb1]
    have hgx_eq : g x = hx 0 - hx 1 := by dsimp [g]; linarith [hx0, hx1]
    refine ⟨by rw [hgx_eq]; linarith [hanti zero_le_one], fun hgx0 => ?_⟩
    have h01 : hx 0 = hx 1 := by linarith [hgx_eq, hgx0]
    have hconst_on : ∀ s ∈ Icc (0 : ℝ) 1, hx s = hx 0 := by
      intro s hs
      exact le_antisymm (hanti hs.1) ((h01.symm ▸ hanti hs.2))
    let tSeq : ℕ → ℝ := fun n => (1 : ℝ) / (((n + 1) + 1 : ℕ) : ℝ)
    have ht_pos : ∀ n : ℕ, 0 < tSeq n := fun n => by dsimp [tSeq]; positivity
    have ht_le1 : ∀ n : ℕ, tSeq n ≤ 1 := fun n => by
      dsimp [tSeq]
      exact (div_le_one (by positivity)).mpr (by exact_mod_cast (by omega : 1 ≤ (n + 1) + 1))
    have ht_lim_nhds : Tendsto tSeq atTop (𝓝 0) :=
      tendsto_inv_succ_real.comp (tendsto_add_atTop_nat 1)
    have ht_lim : Tendsto tSeq atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_lim_nhds
        (Eventually.of_forall (fun n => (ht_pos n).ne'))
    have hslope_lim : Tendsto (fun n => (tSeq n)⁻¹ * (hx (tSeq n) - hx 0)) atTop (𝓝 (- qx 0)) := by
      have hd0 := (hasDerivAt_iff_tendsto_slope_zero.mp (hh_deriv 0)).comp ht_lim
      simpa [Function.comp_def, smul_eq_mul] using hd0
    have hslope_zero : (fun n => (tSeq n)⁻¹ * (hx (tSeq n) - hx 0)) = fun _ => 0 := by
      ext n
      rw [hconst_on (tSeq n) ⟨(ht_pos n).le, ht_le1 n⟩, sub_self, mul_zero]
    rw [hslope_zero] at hslope_lim
    have hd0_eq : - qx 0 = 0 := tendsto_nhds_unique hslope_lim tendsto_const_nhds
    have hqx0 : qx 0 = 0 := by linarith
    have hb0 : add3 b₂ (smul3 0 w) = b₂ := by
      unfold add3 smul3; rcases b₂ with ⟨a, c, d⟩; simp
    have hy0 : trialCoord3 Sp B (add3 b₂ (smul3 0 w)) x = trialCoord3 Sp B b₂ x := by rw [hb0]
    dsimp only [qx] at hqx0
    rw [hy0] at hqx0
    exact (abVec3_jacobian_quad_nonneg (trialCoord3 Sp B b₂ x) w).2 hqx0
  -- Pick a nonzero vector `u ⊥ w`:
  let u : Space3 :=
    if w.1 ≠ 0 ∨ w.2.1 ≠ 0 then (-w.2.1, w.1, 0) else (1, 0, 0)
  have hu_orth : euclidDot3 u w = 0 := by
    by_cases h12 : w.1 ≠ 0 ∨ w.2.1 ≠ 0
    · simp [u, h12, euclidDot3]; ring
    · push Not at h12
      simp [u, h12.1, h12.2, euclidDot3]
  have hu_ne : normSq3 u ≠ 0 := by
    by_cases h12 : w.1 ≠ 0 ∨ w.2.1 ≠ 0
    · simp only [u, h12, ↓reduceIte, normSq3]
      rcases h12 with h1 | h2
      ·exact ne_of_gt (by nlinarith [sq_pos_of_ne_zero h1, sq_nonneg w.2.1])
      ·exact ne_of_gt (by nlinarith [sq_nonneg w.1, sq_pos_of_ne_zero h2])
    · push Not at h12
      simp [u, h12.1, h12.2, normSq3]
  have hw_nsq_pos : 0 < normSq3 w := by
    unfold normSq3
    rcases hw_ne with h1 | h2 | h3
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg w.2.1, sq_nonneg w.2.2]
    · nlinarith [sq_nonneg w.1, sq_pos_of_ne_zero h2, sq_nonneg w.2.2]
    · nlinarith [sq_nonneg w.1, sq_nonneg w.2.1, sq_pos_of_ne_zero h3]
  -- Let `c := B.mulVec (space3ToVec u)` — nonzero since `B` is positive definite!
  set cVec := B.mulVec (space3ToVec u)
  have hc_ne : cVec 0 ≠ 0 ∨ cVec 1 ≠ 0 ∨ cVec 2 ≠ 0 := by
    by_contra hc0
    push Not at hc0
    have hdot := hB_pd (space3ToVec u)
    have hcz : cVec = 0 := by
      ext i; fin_cases i
      · exact hc0.1
      · exact hc0.2.1
      · exact hc0.2.2
    change δ * dotProduct (space3ToVec u) (space3ToVec u) ≤ dotProduct (space3ToVec u) cVec at hdot
    rw [hcz, dotProduct_zero, ← normSq3_eq_dotProduct] at hdot
    have hu_pos : 0 < normSq3 u := lt_of_le_of_ne (normSq3_nonneg u) (Ne.symm hu_ne)
    nlinarith
  have hzero_plane : ∀ x : Space3, g x = 0 →
      (ppwScale3 Sp * cVec 0) * x.1 + (ppwScale3 Sp * cVec 1) * x.2.1 +
        (ppwScale3 Sp * cVec 2) * x.2.2 = euclidDot3 u b₂ := by
    intro x hgx0
    have hcr := (h1d x).2 hgx0
    set y := trialCoord3 Sp B b₂ x
    -- From `y × w = 0` and `u · w = 0`, Lagrange triple product gives `(w · w) (u · y) = 0`:
    have hid : normSq3 w * euclidDot3 u y =
        euclidDot3 y w * euclidDot3 u w +
        euclidDot3 (euclidCross3 y w) (euclidCross3 u w) := by
      unfold normSq3 euclidDot3 euclidCross3; ring
    rw [hu_orth, mul_zero, hcr] at hid
    simp only [euclidDot3, zero_mul, add_zero] at hid
    have huy0 : y.1 * u.1 + y.2.1 * u.2.1 + y.2.2 * u.2.2 = 0 := by
      have := mul_eq_zero.mp hid
      rcases this with hw0 | hyu
      · linarith [hw_nsq_pos]
      · linarith
    -- Expand `y = σ (B x) - b₂` and use `Bᵀ = B`:
    have hBu : euclidDot3 u (matAct3 B x) = cVec 0 * x.1 + cVec 1 * x.2.1 + cVec 2 * x.2.2 := by
      rw [euclidDot3_eq_dotProduct, space3ToVec_matAct3]
      calc dotProduct (space3ToVec u) (B.mulVec (space3ToVec x))
          = dotProduct (Bᵀ.mulVec (space3ToVec u)) (space3ToVec x) :=
            dotProduct_mulVec_transpose _ _ _
        _ = dotProduct cVec (space3ToVec x) := by rw [hB_symm]
        _ = cVec 0 * x.1 + cVec 1 * x.2.1 + cVec 2 * x.2.2 := by
            simp [dotProduct, space3ToVec, Fin.sum_univ_three]
    have hy_exp : u.1 * y.1 + u.2.1 * y.2.1 + u.2.2 * y.2.2 =
        ppwScale3 Sp * euclidDot3 u (matAct3 B x) - euclidDot3 u b₂ := by
      dsimp [y, trialCoord3, sub3, smul3, euclidDot3]; ring
    rw [hBu] at hy_exp
    linarith
  have hσ_ne : ppwScale3 Sp ≠ 0 := (ppwScale3_pos Sp).ne'
  have hc_scaled_ne :
      ppwScale3 Sp * cVec 0 ≠ 0 ∨ ppwScale3 Sp * cVec 1 ≠ 0 ∨ ppwScale3 Sp * cVec 2 ≠ 0 := by
    rcases hc_ne with h0 | h1 | h2
    · exact Or.inl (mul_ne_zero hσ_ne h0)
    · exact Or.inr (Or.inl (mul_ne_zero hσ_ne h1))
    · exact Or.inr (Or.inr (mul_ne_zero hσ_ne h2))
  have hg_pos : 0 < ∫ x : Space3, g x * (Sp.u1 x) ^ 2 :=
    integral_pos_of_cont_nonneg_zero_on_plane Sp hg_cont (fun x => (h1d x).1)
      hc_scaled_ne hzero_plane
  -- Yet `hc₁` and `hc₂` make `∫ g(x) u₁(x)² dx = 0`:
  have hint_dot (b : Space3) (hc : IsWeinbergerCenter3 Sp B b) :
      ∫ x : Space3, euclidDot3 w (abVec3 (trialCoord3 Sp B b x)) * (Sp.u1 x) ^ 2 = 0 := by
    have hcb := continuous_trialCoord3_x Sp B b
    have hi1 : Integrable (fun x : Space3 => (abVec3 (trialCoord3 Sp B b x)).1 * (Sp.u1 x) ^ 2) :=
      integrable_cont_mul_u1Sq3 Sp (contDiff_abVec3_1.continuous.comp hcb)
    have hi2 : Integrable (fun x : Space3 => (abVec3 (trialCoord3 Sp B b x)).2.1 * (Sp.u1 x) ^ 2) :=
      integrable_cont_mul_u1Sq3 Sp (contDiff_abVec3_2.continuous.comp hcb)
    have hi3 : Integrable (fun x : Space3 => (abVec3 (trialCoord3 Sp B b x)).2.2 * (Sp.u1 x) ^ 2) :=
      integrable_cont_mul_u1Sq3 Sp (contDiff_abVec3_3.continuous.comp hcb)
    have heq : (fun x : Space3 => euclidDot3 w (abVec3 (trialCoord3 Sp B b x)) * (Sp.u1 x) ^ 2) =
        fun x => (w.1 * ((abVec3 (trialCoord3 Sp B b x)).1 * (Sp.u1 x) ^ 2) +
          w.2.1 * ((abVec3 (trialCoord3 Sp B b x)).2.1 * (Sp.u1 x) ^ 2)) +
          w.2.2 * ((abVec3 (trialCoord3 Sp B b x)).2.2 * (Sp.u1 x) ^ 2) := by
      ext x; dsimp [euclidDot3]; ring
    rw [heq]
    have hadd1 := integral_add ((hi1.const_mul w.1).add (hi2.const_mul w.2.1)) (hi3.const_mul w.2.2)
    have hadd2 := integral_add (hi1.const_mul w.1) (hi2.const_mul w.2.1)
    simp only [Pi.add_apply] at hadd1 hadd2
    rw [hadd1, hadd2, integral_const_mul, integral_const_mul, integral_const_mul,
        hc.1, hc.2.1, hc.2.2]
    ring
  have hg_int0 : ∫ x : Space3, g x * (Sp.u1 x) ^ 2 = 0 := by
    have hcb₂ := continuous_trialCoord3_x Sp B b₂
    have hcb₁ := continuous_trialCoord3_x Sp B b₁
    have hc_dot (b : Space3) (hcb : Continuous (fun x => trialCoord3 Sp B b x)) :
        Continuous (fun x => euclidDot3 w (abVec3 (trialCoord3 Sp B b x))) := by
      dsimp [euclidDot3]
      exact (((continuous_const.mul (contDiff_abVec3_1.continuous.comp hcb)).add
        (continuous_const.mul (contDiff_abVec3_2.continuous.comp hcb))).add
        (continuous_const.mul (contDiff_abVec3_3.continuous.comp hcb)))
    have heq : (fun x => g x * (Sp.u1 x) ^ 2) =
        fun x => euclidDot3 w (abVec3 (trialCoord3 Sp B b₂ x)) * (Sp.u1 x) ^ 2 -
          euclidDot3 w (abVec3 (trialCoord3 Sp B b₁ x)) * (Sp.u1 x) ^ 2 := by
      ext x; dsimp [g]; ring
    rw [heq, integral_sub (integrable_cont_mul_u1Sq3 Sp (hc_dot b₂ hcb₂))
      (integrable_cont_mul_u1Sq3 Sp (hc_dot b₁ hcb₁)),
      hint_dot b₂ hc₂, hint_dot b₁ hc₁, sub_zero]
  linarith

/-! ### 4. 5D isometric parameterization of `{tr S = 3}` and regularized Brouwer fixed point -/

private def frobDot3 (A B : Mat3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, A i j * B i j

private def basisE (k : Fin 5) : Mat3 :=
  match k with
  | ⟨0, _⟩ => (1 / Real.sqrt 2) • !![1, 0, 0; 0, -1, 0; 0, 0, 0]
  | ⟨1, _⟩ => (1 / Real.sqrt 6) • !![-1, 0, 0; 0, -1, 0; 0, 0, 2]
  | ⟨2, _⟩ => (1 / Real.sqrt 2) • !![0, 1, 0; 1, 0, 0; 0, 0, 0]
  | ⟨3, _⟩ => (1 / Real.sqrt 2) • !![0, 0, 1; 0, 0, 0; 1, 0, 0]
  | ⟨4, _⟩ => (1 / Real.sqrt 2) • !![0, 0, 0; 0, 0, 1; 0, 1, 0]

private lemma basisE_symm (k : Fin 5) : (basisE k)ᵀ = basisE k := by
  fin_cases k <;>
  · ext i j; fin_cases i <;> fin_cases j <;> simp [basisE]

private lemma basisE_trace (k : Fin 5) : Matrix.trace (basisE k) = 0 := by
  fin_cases k <;>
  · simp [basisE, Matrix.trace, Matrix.diag, Fin.sum_univ_three]
    try ring

private lemma fin3_mk_eq :
    (⟨0, by decide⟩ : Fin 3) = 0 ∧
    (⟨1, by decide⟩ : Fin 3) = 1 ∧
    (⟨2, by decide⟩ : Fin 3) = 2 :=
  ⟨rfl, rfl, rfl⟩

private lemma basisE_orthonormal (k l : Fin 5) :
    frobDot3 (basisE k) (basisE l) = if k = l then 1 else 0 := by
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs6 : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
  have hs2ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hs6ne : Real.sqrt 6 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  fin_cases k <;> fin_cases l <;>
  · simp only [frobDot3, basisE, Fin.sum_univ_three, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, smul_eq_mul, Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceIte]
    try (field_simp [hs2ne, hs6ne]; nlinarith [hs2, hs6])

private lemma frobDot3_one_basisE (k : Fin 5) : frobDot3 (1 : Mat3) (basisE k) = 0 := by
  have h : frobDot3 (1 : Mat3) (basisE k) = Matrix.trace (basisE k) := by
    simp [frobDot3, Matrix.trace, Matrix.diag, Matrix.one_apply, Fin.sum_univ_three]
  rw [h, basisE_trace]

private def symmOfVec5 (z : Fin 5 → ℝ) : Mat3 :=
  (1 : Mat3) + ∑ k : Fin 5, z k • basisE k

private def vec5OfMat (D : Mat3) : Fin 5 → ℝ :=
  fun k => frobDot3 D (basisE k)

private lemma symmOfVec5_symm (z : Fin 5 → ℝ) : (symmOfVec5 z)ᵀ = symmOfVec5 z := by
  unfold symmOfVec5
  rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_sum]
  congr 1
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Matrix.transpose_smul, basisE_symm]

private lemma symmOfVec5_trace (z : Fin 5 → ℝ) : Matrix.trace (symmOfVec5 z) = 3 := by
  unfold symmOfVec5
  rw [Matrix.trace_add, Matrix.trace_sum]
  have h1 : Matrix.trace (1 : Mat3) = 3 := by
    simp [Matrix.trace, Matrix.diag]
  have h2 : ∑ k : Fin 5, Matrix.trace (z k • basisE k) = 0 := by
    refine Finset.sum_eq_zero (fun k _ => ?_)
    rw [Matrix.trace_smul, basisE_trace, smul_zero]
  linarith

private lemma continuous_symmOfVec5 : Continuous symmOfVec5 := by
  unfold symmOfVec5
  refine continuous_const.add (continuous_finsetSum _ (fun k _ => ?_))
  exact (continuous_apply k).smul continuous_const

private lemma continuous_vec5OfMat : Continuous vec5OfMat := by
  refine continuous_pi (fun k => ?_)
  unfold vec5OfMat frobDot3
  simp only [Fin.sum_univ_three]
  have hc (i j : Fin 3) : Continuous (fun D : Mat3 => D i j) := continuous_matEntry3 i j
  fun_prop

private lemma frobDot3_sub_symmOfVec5 (D : Mat3) (y z : Fin 5 → ℝ) :
    frobDot3 D (symmOfVec5 y - symmOfVec5 z) =
      ∑ k : Fin 5, vec5OfMat D k * (y k - z k) := by
  have hsub : symmOfVec5 y - symmOfVec5 z = ∑ k : Fin 5, (y k - z k) • basisE k := by
    unfold symmOfVec5
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun k _ => by rw [sub_smul])
  rw [hsub]
  unfold vec5OfMat frobDot3
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_three, Fin.sum_univ_five]
  ring

private lemma sum_vec5OfMat_basisE {D : Mat3} (hDsym : Dᵀ = D) (hDtr : Matrix.trace D = 0) :
    ∑ k : Fin 5, vec5OfMat D k • basisE k = D := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs2ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hs6ne : Real.sqrt 6 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have htr : D 0 0 + D 1 1 + D 2 2 = 0 := by
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_three] using hDtr
  have h01 : D 1 0 = D 0 1 := congrFun (congrFun hDsym 0) 1
  have h02 : D 2 0 = D 0 2 := congrFun (congrFun hDsym 0) 2
  have h12 : D 2 1 = D 1 2 := congrFun (congrFun hDsym 1) 2
  obtain ⟨hf0, hf1, hf2⟩ := fin3_mk_eq
  ext i j
  fin_cases i <;> fin_cases j <;>
  · simp only [hf0, hf1, hf2, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_five, vec5OfMat, frobDot3, Fin.sum_univ_three, basisE, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
    field_simp [hs2ne, hs6ne]
    simp only [hs2, hs6]
    linarith [htr, h01, h02, h12]

private lemma vec5OfMat_Of_symmOfVec5 (z : Fin 5 → ℝ) :
    vec5OfMat (symmOfVec5 z - (1 : Mat3)) = z := by
  ext l
  have hsub : symmOfVec5 z - (1 : Mat3) = symmOfVec5 z - symmOfVec5 0 := by
    simp [symmOfVec5]
  have hd : frobDot3 (basisE l) (symmOfVec5 z - symmOfVec5 0) =
      vec5OfMat (symmOfVec5 z - (1 : Mat3)) l := by
    rw [hsub]
    unfold vec5OfMat frobDot3
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => mul_comm _ _))
  rw [← hd, frobDot3_sub_symmOfVec5]
  have horth : ∀ k : Fin 5, vec5OfMat (basisE l) k = if l = k then 1 else 0 :=
    fun k => basisE_orthonormal l k
  simp [horth]

private lemma frobNormSq3_symmOfVec5 (z : Fin 5 → ℝ) :
    frobNormSq3 (symmOfVec5 z) = 3 + ∑ k : Fin 5, (z k) ^ 2 := by
  have hdiff : symmOfVec5 z = (1 : Mat3) + (symmOfVec5 z - symmOfVec5 0) := by
    simp [symmOfVec5]
  have hfn : frobNormSq3 (symmOfVec5 z) = frobDot3 (symmOfVec5 z) (symmOfVec5 z) := by
    simp [frobNormSq3, frobDot3, sq]
  rw [hfn]
  have hexp : frobDot3 (symmOfVec5 z) (symmOfVec5 z) =
      frobDot3 (1 : Mat3) (1 : Mat3) +
      2 * frobDot3 (1 : Mat3) (symmOfVec5 z - symmOfVec5 0) +
      frobDot3 (symmOfVec5 z - symmOfVec5 0) (symmOfVec5 z - symmOfVec5 0) := by
    have h0 : symmOfVec5 0 = (1 : Mat3) := by simp [symmOfVec5]
    rw [h0]
    set I : Mat3 := (1 : Mat3)
    set Z : Mat3 := symmOfVec5 z
    change frobDot3 Z Z = frobDot3 I I + 2 * frobDot3 I (Z - I) + frobDot3 (Z - I) (Z - I)
    unfold frobDot3
    simp only [Fin.sum_univ_three, Matrix.sub_apply]
    ring
  rw [hexp]
  have h11 : frobDot3 (1 : Mat3) (1 : Mat3) = 3 := by
    simp [frobDot3, Matrix.one_apply]
  have h1z : frobDot3 (1 : Mat3) (symmOfVec5 z - symmOfVec5 0) = 0 := by
    rw [frobDot3_sub_symmOfVec5]
    refine Finset.sum_eq_zero (fun k _ => ?_)
    have : vec5OfMat (1 : Mat3) k = 0 := frobDot3_one_basisE k
    rw [this, zero_mul]
  have hzz : frobDot3 (symmOfVec5 z - symmOfVec5 0) (symmOfVec5 z - symmOfVec5 0) =
      ∑ k : Fin 5, (z k) ^ 2 := by
    rw [frobDot3_sub_symmOfVec5]
    have h0 : symmOfVec5 0 = (1 : Mat3) := by simp [symmOfVec5]
    rw [h0, vec5OfMat_Of_symmOfVec5]
    refine Finset.sum_congr rfl (fun k _ => by simp [sq])
  rw [h11, h1z, hzz]
  ring

private def specVecSet5 (ε : ℝ) : Set (Fin 5 → ℝ) :=
  {z : Fin 5 → ℝ | ∀ v : Fin 3 → ℝ, ε * dotProduct v v ≤ dotProduct v ((symmOfVec5 z).mulVec v)}

private lemma specVecSet5_abs_le {ε : ℝ} (hε : 0 ≤ ε) {z : Fin 5 → ℝ} (hz : z ∈ specVecSet5 ε) :
    ∀ k : Fin 5, |z k| ≤ 9 := by
  set S := symmOfVec5 z
  have hS_sym : Sᵀ = S := symmOfVec5_symm z
  have hS_tr : S 0 0 + S 1 1 + S 2 2 = 3 := by
    simpa [S, Matrix.trace, Matrix.diag, Fin.sum_univ_three] using symmOfVec5_trace z
  have hS_psd : ∀ v : Fin 3 → ℝ, 0 ≤ dotProduct v (S.mulVec v) := by
    intro v
    have h1 := hz v
    have hvv : 0 ≤ dotProduct v v := Finset.sum_nonneg (fun i _ => mul_self_nonneg (v i))
    linarith [mul_nonneg hε hvv]
  have h01 : S 1 0 = S 0 1 := congrFun (congrFun hS_sym 0) 1
  have h02 : S 2 0 = S 0 2 := congrFun (congrFun hS_sym 0) 2
  have h12' : S 2 1 = S 1 2 := congrFun (congrFun hS_sym 1) 2
  have hquad_vec (a b c : ℝ) :
      0 ≤ a * (S 0 0 * a + S 0 1 * b + S 0 2 * c) +
          b * (S 1 0 * a + S 1 1 * b + S 1 2 * c) +
          c * (S 2 0 * a + S 2 1 * b + S 2 2 * c) := by
    have h := hS_psd ![a, b, c]
    simpa only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one] using h
  have hd0 : 0 ≤ S 0 0 := by linarith [hquad_vec 1 0 0]
  have hd1 : 0 ≤ S 1 1 := by linarith [hquad_vec 0 1 0]
  have hd2 : 0 ≤ S 2 2 := by linarith [hquad_vec 0 0 1]
  have hp01 : 0 ≤ S 0 0 + S 1 1 + 2 * S 0 1 := by linarith [hquad_vec 1 1 0, h01]
  have hm01 : 0 ≤ S 0 0 + S 1 1 - 2 * S 0 1 := by linarith [hquad_vec 1 (-1) 0, h01]
  have hp02 : 0 ≤ S 0 0 + S 2 2 + 2 * S 0 2 := by linarith [hquad_vec 1 0 1, h02]
  have hm02 : 0 ≤ S 0 0 + S 2 2 - 2 * S 0 2 := by linarith [hquad_vec 1 0 (-1), h02]
  have hp12 : 0 ≤ S 1 1 + S 2 2 + 2 * S 1 2 := by linarith [hquad_vec 0 1 1, h12']
  have hm12 : 0 ≤ S 1 1 + S 2 2 - 2 * S 1 2 := by linarith [hquad_vec 0 1 (-1), h12']
  have hfrob_le : frobNormSq3 S ≤ 81 := by
    unfold frobNormSq3
    simp only [Fin.sum_univ_three]
    have hs00 : (S 0 0) ^ 2 ≤ 9 := by nlinarith
    have hs11 : (S 1 1) ^ 2 ≤ 9 := by nlinarith
    have hs22 : (S 2 2) ^ 2 ≤ 9 := by nlinarith
    have hs01 : (S 0 1) ^ 2 ≤ 9 := by nlinarith
    have hs02 : (S 0 2) ^ 2 ≤ 9 := by nlinarith
    have hs12 : (S 1 2) ^ 2 ≤ 9 := by nlinarith
    have hs10 : (S 1 0) ^ 2 ≤ 9 := by rw [h01]; exact hs01
    have hs20 : (S 2 0) ^ 2 ≤ 9 := by rw [h02]; exact hs02
    have hs21 : (S 2 1) ^ 2 ≤ 9 := by rw [h12']; exact hs12
    linarith
  rw [frobNormSq3_symmOfVec5] at hfrob_le
  intro k
  have hk_sq : (z k) ^ 2 ≤ ∑ l : Fin 5, (z l) ^ 2 :=
    Finset.single_le_sum (fun l _ => sq_nonneg (z l)) (Finset.mem_univ k)
  have hk81 : (z k) ^ 2 ≤ 81 := by linarith
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (z k)], by nlinarith [sq_nonneg (z k)]⟩

private lemma isClosed_specVecSet5 (ε : ℝ) : IsClosed (specVecSet5 ε) := by
  have heq : specVecSet5 ε =
      ⋂ v : Fin 3 → ℝ, {z : Fin 5 → ℝ | ε * dotProduct v v ≤ dotProduct v ((symmOfVec5 z).mulVec v)} := by
    ext z; simp [specVecSet5]
  rw [heq]
  refine isClosed_iInter (fun v => isClosed_le continuous_const ?_)
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  have hc (i j : Fin 3) : Continuous (fun z : Fin 5 → ℝ => symmOfVec5 z i j) :=
    (continuous_matEntry3 i j).comp continuous_symmOfVec5
  fun_prop

private lemma isCompact_specVecSet5 {ε : ℝ} (hε : 0 ≤ ε) : IsCompact (specVecSet5 ε) := by
  let Box9 : Set (Fin 5 → ℝ) := Set.pi Set.univ (fun _ : Fin 5 => Icc (-9 : ℝ) 9)
  have hBox : IsCompact Box9 := isCompact_univ_pi (fun _ => isCompact_Icc)
  refine hBox.of_isClosed_subset (isClosed_specVecSet5 ε) (fun z hz k _ => ?_)
  exact abs_le.mp (specVecSet5_abs_le hε hz k)

private lemma zero_mem_specVecSet5 {ε : ℝ} (hε : ε ≤ 1) : (0 : Fin 5 → ℝ) ∈ specVecSet5 ε := by
  intro v
  have h0 : symmOfVec5 0 = (1 : Mat3) := by simp [symmOfVec5]
  rw [h0, Matrix.one_mulVec]
  have hvv : 0 ≤ dotProduct v v := Finset.sum_nonneg (fun i _ => mul_self_nonneg (v i))
  nlinarith

private lemma convex_specVecSet5 (ε : ℝ) {z₁ z₂ : Fin 5 → ℝ}
    (hz₁ : z₁ ∈ specVecSet5 ε) (hz₂ : z₂ ∈ specVecSet5 ε)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) • z₁ + t • z₂ ∈ specVecSet5 ε := by
  intro v
  have hlin : symmOfVec5 ((1 - t) • z₁ + t • z₂) =
      (1 - t) • symmOfVec5 z₁ + t • symmOfVec5 z₂ := by
    unfold symmOfVec5
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_five]
    ring
  rw [hlin, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left (hz₁ v) (sub_nonneg.mpr ht1)
  have h2 := mul_le_mul_of_nonneg_left (hz₂ v) ht0
  linarith

private def distSq5 (x y : Fin 5 → ℝ) : ℝ :=
  ∑ k : Fin 5, (x k - y k) ^ 2

private lemma exists_unique_proj_specVecSet5 {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (x : Fin 5 → ℝ) :
    ∃ y : Fin 5 → ℝ, y ∈ specVecSet5 ε ∧ (∀ w ∈ specVecSet5 ε, distSq5 x y ≤ distSq5 x w) ∧
      ∀ y' ∈ specVecSet5 ε, (∀ w ∈ specVecSet5 ε, distSq5 x y' ≤ distSq5 x w) → y' = y := by
  have hcomp := isCompact_specVecSet5 hε0
  have hcont : Continuous (fun y : Fin 5 → ℝ => distSq5 x y) := by
    unfold distSq5; fun_prop
  obtain ⟨y, hyC, hy_min⟩ :=
    hcomp.exists_isMinOn ⟨0, zero_mem_specVecSet5 hε1⟩ hcont.continuousOn
  refine ⟨y, hyC, fun w hw => hy_min hw, fun y' hy'C hy'_min => ?_⟩
  let mid : Fin 5 → ℝ := (1 - (1 / 2 : ℝ)) • y + (1 / 2 : ℝ) • y'
  have hmidC : mid ∈ specVecSet5 ε :=
    convex_specVecSet5 ε hyC hy'C (by norm_num) (by norm_num)
  have hle_mid : distSq5 x y ≤ distSq5 x mid := hy_min hmidC
  have hle_eq : distSq5 x y' ≤ distSq5 x y := hy'_min y hyC
  have hpar : distSq5 x mid =
      (1 / 2 : ℝ) * distSq5 x y + (1 / 2 : ℝ) * distSq5 x y' -
      (1 / 4 : ℝ) * distSq5 y y' := by
    unfold distSq5 mid
    simp only [Fin.sum_univ_five, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hd0 : distSq5 y y' ≤ 0 := by linarith
  ext k
  have hk : (y k - y' k) ^ 2 ≤ distSq5 y y' := by
    unfold distSq5
    exact Finset.single_le_sum (f := fun l => (y l - y' l) ^ 2)
      (fun l _ => sq_nonneg _) (Finset.mem_univ k)
  nlinarith [sq_nonneg (y k - y' k)]

private def projSpec5 (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (x : Fin 5 → ℝ) : Fin 5 → ℝ :=
  Classical.choose (exists_unique_proj_specVecSet5 hε0 hε1 x)

private lemma projSpec5_mem {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (x : Fin 5 → ℝ) :
    projSpec5 ε hε0 hε1 x ∈ specVecSet5 ε :=
  (Classical.choose_spec (exists_unique_proj_specVecSet5 hε0 hε1 x)).1

private lemma projSpec5_min {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (x : Fin 5 → ℝ) :
    ∀ w ∈ specVecSet5 ε, distSq5 x (projSpec5 ε hε0 hε1 x) ≤ distSq5 x w :=
  (Classical.choose_spec (exists_unique_proj_specVecSet5 hε0 hε1 x)).2.1

private lemma projSpec5_eq_self {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {x : Fin 5 → ℝ} (hx : x ∈ specVecSet5 ε) :
    projSpec5 ε hε0 hε1 x = x := by
  symm
  exact (Classical.choose_spec (exists_unique_proj_specVecSet5 hε0 hε1 x)).2.2 x hx
    (fun w _ => by
      have h0 : distSq5 x x = 0 := by simp [distSq5]
      rw [h0]
      exact Finset.sum_nonneg (fun k _ => sq_nonneg _))

private lemma projSpec5_variational {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (x : Fin 5 → ℝ) {w : Fin 5 → ℝ} (hw : w ∈ specVecSet5 ε) :
    ∑ k : Fin 5, (x k - projSpec5 ε hε0 hε1 x k) * (w k - projSpec5 ε hε0 hε1 x k) ≤ 0 := by
  set p := projSpec5 ε hε0 hε1 x
  set a := ∑ k : Fin 5, (x k - p k) * (w k - p k)
  set b := distSq5 w p
  by_contra hpos
  push Not at hpos
  have hb_pos : 0 < b := by
    by_contra hb0
    push Not at hb0
    have hwp : ∀ k : Fin 5, w k = p k := by
      intro k
      have hk : (w k - p k) ^ 2 ≤ b := by
        dsimp only [b]; unfold distSq5
        exact Finset.single_le_sum (f := fun l => (w l - p l) ^ 2)
          (fun l _ => sq_nonneg _) (Finset.mem_univ k)
      nlinarith [sq_nonneg (w k - p k)]
    have ha0 : a = 0 := Finset.sum_eq_zero (fun k _ => by simp [hwp k])
    linarith
  let t : ℝ := min 1 (a / b)
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hpos hb_pos)
  have ht_le1 : t ≤ 1 := min_le_left _ _
  have ht_leb : t ≤ a / b := min_le_right _ _
  let wt : Fin 5 → ℝ := (1 - t) • p + t • w
  have hwt_mem : wt ∈ specVecSet5 ε :=
    convex_specVecSet5 ε (projSpec5_mem hε0 hε1 x) hw ht_pos.le ht_le1
  have hmin := projSpec5_min hε0 hε1 x wt hwt_mem
  have hexp : distSq5 x wt = distSq5 x p - 2 * t * a + t ^ 2 * b := by
    dsimp only [wt, a, b]; unfold distSq5
    simp only [Fin.sum_univ_five, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hexp] at hmin
  have htb : t * b ≤ a := (le_div_iff₀ hb_pos).mp ht_leb
  have hstrict : - 2 * t * a + t ^ 2 * b ≤ - t * a := by
    nlinarith [mul_le_mul_of_nonneg_left htb ht_pos.le]
  have hta_pos : 0 < t * a := mul_pos ht_pos hpos
  linarith

private lemma continuous_projSpec5 {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    Continuous (projSpec5 ε hε0 hε1) := by
  rw [← continuousOn_univ]
  have hcomp := isCompact_specVecSet5 hε0
  refine continuousOn_of_closed_graph_compact hcomp
    (P := fun x y => ∀ w ∈ specVecSet5 ε, distSq5 x y ≤ distSq5 x w)
    (fun x _ => projSpec5_mem hε0 hε1 x)
    (fun x _ => projSpec5_min hε0 hε1 x)
    (fun x _ y hyK hPy =>
      (Classical.choose_spec (exists_unique_proj_specVecSet5 hε0 hε1 x)).2.2 y hyK hPy)
    (fun xSeq ySeq x₀ y₀ _ _ _ hxlim hylim hP w hw => ?_)
  have hlhs : Tendsto (fun n => distSq5 (xSeq n) (ySeq n)) atTop (𝓝 (distSq5 x₀ y₀)) := by
    unfold distSq5
    refine tendsto_finsetSum _ (fun k _ => ?_)
    exact (((continuous_apply k).tendsto x₀ |>.comp hxlim).sub
      ((continuous_apply k).tendsto y₀ |>.comp hylim)).pow 2
  have hrhs : Tendsto (fun n => distSq5 (xSeq n) w) atTop (𝓝 (distSq5 x₀ w)) := by
    unfold distSq5
    refine tendsto_finsetSum _ (fun k _ => ?_)
    exact (((continuous_apply k).tendsto x₀ |>.comp hxlim).sub tendsto_const_nhds).pow 2
  exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall (fun n => hP n w hw))

/-! ### 5. Covariance-deficit fixed point, unified boundary repulsion, and $SO(3)$ diagonalization -/

private lemma continuous_coord3_abVec3 (i : Fin 3) :
    Continuous (fun y : Space3 => coord3 i (abVec3 y)) := by
  fin_cases i
  · exact contDiff_abVec3_1.continuous
  · exact contDiff_abVec3_2.continuous
  · exact contDiff_abVec3_3.continuous

private lemma abs_coord3_abVec3_le (i : Fin 3) (y : Space3) :
    |coord3 i (abVec3 y)| ≤ 1 := by
  obtain ⟨h1, h2, h3⟩ := abs_abVec3_coords_le y
  fin_cases i
  · exact h1
  · exact h2
  · exact h3

private def covMat3 {Ω : Set Space3} (Sp : DirichletFirst4Spectrum3D Ω)
    (B : Mat3) (b : Space3) : Mat3 :=
  fun i j =>
    ∫ x : Space3,
      (coord3 i (abVec3 (trialCoord3 Sp B b x)) * coord3 j (abVec3 (trialCoord3 Sp B b x))) *
        (Sp.u1 x) ^ 2

private lemma covMat3_symm {Ω : Set Space3} (Sp : DirichletFirst4Spectrum3D Ω)
    (B : Mat3) (b : Space3) : (covMat3 Sp B b)ᵀ = covMat3 Sp B b := by
  ext i j
  change covMat3 Sp B b j i = covMat3 Sp B b i j
  unfold covMat3
  congr 1; ext x; ring

private lemma covMat3_quad {Ω : Set Space3} (Sp : DirichletFirst4Spectrum3D Ω)
    (B : Mat3) (b : Space3) (v : Fin 3 → ℝ) :
    dotProduct v ((covMat3 Sp B b).mulVec v) =
      ∫ x : Space3,
        (euclidDot3 (vecToSpace3 v) (abVec3 (trialCoord3 Sp B b x))) ^ 2 * (Sp.u1 x) ^ 2 := by
  have hcx := continuous_trialCoord3_x Sp B b
  have hint (i j : Fin 3) :
      Integrable (fun x : Space3 =>
        (coord3 i (abVec3 (trialCoord3 Sp B b x)) * coord3 j (abVec3 (trialCoord3 Sp B b x))) *
          (Sp.u1 x) ^ 2) :=
    integrable_cont_mul_u1Sq3 Sp
      (((continuous_coord3_abVec3 i).comp hcx).mul ((continuous_coord3_abVec3 j).comp hcx))
  change ∑ i : Fin 3, v i * ∑ j : Fin 3,
      (∫ x : Space3,
        (coord3 i (abVec3 (trialCoord3 Sp B b x)) * coord3 j (abVec3 (trialCoord3 Sp B b x))) *
          (Sp.u1 x) ^ 2) * v j = _
  calc ∑ i : Fin 3, v i * ∑ j : Fin 3,
        (∫ x : Space3,
          (coord3 i (abVec3 (trialCoord3 Sp B b x)) * coord3 j (abVec3 (trialCoord3 Sp B b x))) *
            (Sp.u1 x) ^ 2) * v j
      = ∑ i : Fin 3, ∑ j : Fin 3,
          ∫ x : Space3,
            (v i * v j *
              (coord3 i (abVec3 (trialCoord3 Sp B b x)) * coord3 j (abVec3 (trialCoord3 Sp B b x))) *
                (Sp.u1 x) ^ 2) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [mul_comm (∫ x : Space3, _) (v j), ← integral_const_mul, ← integral_const_mul]
          congr 1; ext x; ring
    _ = ∫ x : Space3,
          ∑ i : Fin 3, ∑ j : Fin 3,
            (v i * v j *
              (coord3 i (abVec3 (trialCoord3 Sp B b x)) * coord3 j (abVec3 (trialCoord3 Sp B b x))) *
                (Sp.u1 x) ^ 2) := by
          have hint_v (i j : Fin 3) : Integrable (fun x : Space3 =>
              v i * v j *
                (coord3 i (abVec3 (trialCoord3 Sp B b x)) * coord3 j (abVec3 (trialCoord3 Sp B b x))) *
                  (Sp.u1 x) ^ 2) := by
            have h := (hint i j).const_mul (v i * v j)
            exact h.congr (ae_of_all _ (fun x => by dsimp; ring))
          have hinner (i : Fin 3) :
              ∑ j : Fin 3,
                (∫ x : Space3,
                  v i * v j *
                    (coord3 i (abVec3 (trialCoord3 Sp B b x)) *
                      coord3 j (abVec3 (trialCoord3 Sp B b x))) *
                      (Sp.u1 x) ^ 2) =
              ∫ x : Space3,
                ∑ j : Fin 3,
                  v i * v j *
                    (coord3 i (abVec3 (trialCoord3 Sp B b x)) *
                      coord3 j (abVec3 (trialCoord3 Sp B b x))) *
                      (Sp.u1 x) ^ 2 :=
            (integral_finsetSum Finset.univ (fun j _ => hint_v i j)).symm
          calc ∑ i : Fin 3, ∑ j : Fin 3,
                ∫ x : Space3,
                  v i * v j *
                    (coord3 i (abVec3 (trialCoord3 Sp B b x)) *
                      coord3 j (abVec3 (trialCoord3 Sp B b x))) *
                      (Sp.u1 x) ^ 2
              = ∑ i : Fin 3,
                  ∫ x : Space3,
                    ∑ j : Fin 3,
                      v i * v j *
                        (coord3 i (abVec3 (trialCoord3 Sp B b x)) *
                          coord3 j (abVec3 (trialCoord3 Sp B b x))) *
                          (Sp.u1 x) ^ 2 :=
                Finset.sum_congr rfl (fun i _ => hinner i)
            _ = ∫ x : Space3,
                  ∑ i : Fin 3, ∑ j : Fin 3,
                    v i * v j *
                      (coord3 i (abVec3 (trialCoord3 Sp B b x)) *
                        coord3 j (abVec3 (trialCoord3 Sp B b x))) *
                        (Sp.u1 x) ^ 2 :=
                (integral_finsetSum Finset.univ
                  (fun i _ => integrable_finsetSum Finset.univ (fun j _ => hint_v i j))).symm
    _ = ∫ x : Space3,
          (euclidDot3 (vecToSpace3 v) (abVec3 (trialCoord3 Sp B b x))) ^ 2 * (Sp.u1 x) ^ 2 := by
          congr 1; ext x
          have hc0 : ∀ z : Space3, coord3 0 z = z.1 := fun _ => rfl
          have hc1 : ∀ z : Space3, coord3 1 z = z.2.1 := fun _ => rfl
          have hc2 : ∀ z : Space3, coord3 2 z = z.2.2 := fun _ => rfl
          simp only [Fin.sum_univ_three, hc0, hc1, hc2, vecToSpace3, euclidDot3]
          ring

private lemma tendsto_trial_moments3 {Ω : Set Space3} (Sp : DirichletFirst4Spectrum3D Ω)
    {bMatSeq : ℕ → Mat3} {bVecSeq : ℕ → Space3} {B₀ : Mat3} {b₀ : Space3}
    (hBlim : Tendsto bMatSeq atTop (𝓝 B₀)) (hblim : Tendsto bVecSeq atTop (𝓝 b₀)) :
    (∀ i : Fin 3,
      Tendsto (fun n => ∫ x : Space3, coord3 i (abVec3 (trialCoord3 Sp (bMatSeq n) (bVecSeq n) x)) * (Sp.u1 x) ^ 2)
        atTop (𝓝 (∫ x : Space3, coord3 i (abVec3 (trialCoord3 Sp B₀ b₀ x)) * (Sp.u1 x) ^ 2))) ∧
    Tendsto (fun n => covMat3 Sp (bMatSeq n) (bVecSeq n)) atTop (𝓝 (covMat3 Sp B₀ b₀)) := by
  have hpt_tc : ∀ x : Space3,
      Tendsto (fun n => trialCoord3 Sp (bMatSeq n) (bVecSeq n) x) atTop
        (𝓝 (trialCoord3 Sp B₀ b₀ x)) :=
    fun x => tendsto_curry3 (trialCoord3 Sp) (continuous_trialCoord3 Sp)
      hBlim hblim tendsto_const_nhds
  refine ⟨fun i => ?_, ?_⟩
  · refine tendsto_integral_mul_u1Sq3 Sp
      (fun n x => coord3 i (abVec3 (trialCoord3 Sp (bMatSeq n) (bVecSeq n) x)))
      (fun x => coord3 i (abVec3 (trialCoord3 Sp B₀ b₀ x)))
      1
      (fun n => Continuous.comp (g := fun y => coord3 i (abVec3 y))
        (continuous_coord3_abVec3 i)
        (continuous_trialCoord3_x Sp (bMatSeq n) (bVecSeq n)))
      (fun n x _ => abs_coord3_abVec3_le i _)
      (fun x => tendsto_comp_explicit (g := fun y => coord3 i (abVec3 y))
        ((continuous_coord3_abVec3 i).tendsto _) (hpt_tc x))
  · refine tendsto_pi_nhds.mpr (fun i => tendsto_pi_nhds.mpr (fun j => ?_))
    refine tendsto_integral_mul_u1Sq3 Sp
      (fun n x =>
        coord3 i (abVec3 (trialCoord3 Sp (bMatSeq n) (bVecSeq n) x)) *
          coord3 j (abVec3 (trialCoord3 Sp (bMatSeq n) (bVecSeq n) x)))
      (fun x =>
        coord3 i (abVec3 (trialCoord3 Sp B₀ b₀ x)) *
          coord3 j (abVec3 (trialCoord3 Sp B₀ b₀ x)))
      1
      (fun n =>
        (Continuous.comp (g := fun y => coord3 i (abVec3 y)) (continuous_coord3_abVec3 i)
          (continuous_trialCoord3_x Sp (bMatSeq n) (bVecSeq n))).mul
          (Continuous.comp (g := fun y => coord3 j (abVec3 y)) (continuous_coord3_abVec3 j)
            (continuous_trialCoord3_x Sp (bMatSeq n) (bVecSeq n))))
      (fun n x _ => by
        rw [abs_mul]
        simpa using mul_le_mul (abs_coord3_abVec3_le i _) (abs_coord3_abVec3_le j _)
          (abs_nonneg _) zero_le_one)
      (fun x =>
        (tendsto_comp_explicit (g := fun y => coord3 i (abVec3 y))
          ((continuous_coord3_abVec3 i).tendsto _) (hpt_tc x)).mul
          (tendsto_comp_explicit (g := fun y => coord3 j (abVec3 y))
            ((continuous_coord3_abVec3 j).tendsto _) (hpt_tc x)))

private lemma symmOfVec5_mem_spectrahedron3 {ε : ℝ} (hε : 0 ≤ ε)
    {z : Fin 5 → ℝ} (hz : z ∈ specVecSet5 ε) :
    symmOfVec5 z ∈ spectrahedron3 := by
  refine ⟨⟨symmOfVec5_symm z, fun v => ?_⟩, symmOfVec5_trace z⟩
  have h1 := hz v
  have hvv : 0 ≤ dotProduct v v := Finset.sum_nonneg (fun i _ => mul_self_nonneg (v i))
  linarith [mul_nonneg hε hvv]

private lemma matSqrt3_posDef_of_mem_specVecSet5 {ε : ℝ} (hε : 0 < ε)
    {z : Fin 5 → ℝ} (hz : z ∈ specVecSet5 ε) :
    ∀ v : Fin 3 → ℝ, Real.sqrt ε * dotProduct v v ≤
      dotProduct v ((matSqrt3 (symmOfVec5 z)).mulVec v) := by
  set S := symmOfVec5 z
  have hS_spec : S ∈ spectrahedron3 := symmOfVec5_mem_spectrahedron3 hε.le hz
  have hH : S.IsHermitian := isHermitian_of_transpose_eq hS_spec.1.1
  obtain ⟨hUtU, hUUt, hspec⟩ := isHermitian_spectral_orth3 hH
  set U : Mat3 := (hH.eigenvectorUnitary : Mat3)
  set D : Mat3 := Matrix.diagonal (fun i => Real.sqrt (hH.eigenvalues i))
  set Dlam : Mat3 := Matrix.diagonal hH.eigenvalues
  have hspec' : S = U * Dlam * Uᵀ := hspec
  have hB_eq : matSqrt3 S = U * D * Uᵀ := by unfold matSqrt3; simp only [hH, ↓reduceDIte, U, D]
  have hlam_ge : ∀ i : Fin 3, ε ≤ hH.eigenvalues i := by
    intro i
    let col : Fin 3 → ℝ := fun k => U k i
    have hcol_norm : dotProduct col col = 1 := by
      have h := congrFun (congrFun hUtU i) i
      simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, col] using h
    have hdiag : Uᵀ * S * U = Dlam := by
      calc Uᵀ * S * U
          = Uᵀ * (U * Dlam * Uᵀ) * U := by rw [hspec']
        _ = (Uᵀ * U) * Dlam * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
        _ = Dlam := by simp [hUtU]
    have hentry : (Uᵀ * S * U) i i = dotProduct col (S.mulVec col) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, col,
        Fin.sum_univ_three]
      have h01 : S 1 0 = S 0 1 := congrFun (congrFun hS_spec.1.1 0) 1
      have h02 : S 2 0 = S 0 2 := congrFun (congrFun hS_spec.1.1 0) 2
      have h12 : S 2 1 = S 1 2 := congrFun (congrFun hS_spec.1.1 1) 2
      linarith
    rw [hdiag] at hentry
    dsimp only [Dlam] at hentry
    rw [Matrix.diagonal_apply_eq] at hentry
    have h1 := hz col
    rw [hcol_norm, mul_one, ← hentry] at h1
    exact h1
  intro v
  rw [hB_eq]
  set w := Uᵀ.mulVec v
  have hw_norm : dotProduct w w = dotProduct v v := by
    calc dotProduct (Uᵀ.mulVec v) (Uᵀ.mulVec v)
        = dotProduct v ((Uᵀ)ᵀ.mulVec (Uᵀ.mulVec v)) := (dotProduct_mulVec_transpose _ _ _).symm
      _ = dotProduct v ((U * Uᵀ).mulVec v) := by
          simp [Matrix.transpose_transpose, Matrix.mulVec_mulVec]
      _ = dotProduct v v := by simp [hUUt]
  have hquad : dotProduct v ((U * D * Uᵀ).mulVec v) =
      ∑ i : Fin 3, Real.sqrt (hH.eigenvalues i) * (w i) ^ 2 := by
    calc dotProduct v ((U * D * Uᵀ).mulVec v)
        = dotProduct v (U.mulVec (D.mulVec w)) := by
            simp [w, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = dotProduct w (D.mulVec w) := dotProduct_mulVec_transpose _ _ _
      _ = ∑ i : Fin 3, Real.sqrt (hH.eigenvalues i) * (w i) ^ 2 := by
            simp [D, dotProduct, Matrix.mulVec_diagonal, sq, mul_left_comm]
  rw [hquad, ← hw_norm]
  calc Real.sqrt ε * dotProduct w w
      = ∑ i : Fin 3, Real.sqrt ε * (w i) ^ 2 := by
          simp [dotProduct, Finset.mul_sum, sq]
    _ ≤ ∑ i : Fin 3, Real.sqrt (hH.eigenvalues i) * (w i) ^ 2 :=
          Finset.sum_le_sum (fun i _ =>
            mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hlam_ge i)) (sq_nonneg _))

private def deficitMat3 (M : Mat3) : Mat3 :=
  ((1 / 3 : ℝ) * Matrix.trace M) • (1 : Mat3) - M

private lemma deficitMat3_symm {M : Mat3} (hM : Mᵀ = M) : (deficitMat3 M)ᵀ = deficitMat3 M := by
  simp [deficitMat3, Matrix.transpose_sub, Matrix.transpose_smul, hM]

private lemma deficitMat3_trace (M : Mat3) : Matrix.trace (deficitMat3 M) = 0 := by
  unfold deficitMat3
  rw [Matrix.trace_sub, Matrix.trace_smul]
  have h1 : Matrix.trace (1 : Mat3) = 3 := by
    simp [Matrix.trace, Matrix.diag]
  rw [h1, smul_eq_mul]
  ring

private lemma continuous_deficitMat3 : Continuous deficitMat3 := by
  have hc_tr : Continuous (fun M : Mat3 => Matrix.trace M) := by
    unfold Matrix.trace Matrix.diag
    simp only [Fin.sum_univ_three]
    have he (i : Fin 3) : Continuous (fun M : Mat3 => M i i) := continuous_matEntry3 i i
    fun_prop
  unfold deficitMat3
  exact (((continuous_const.mul hc_tr).smul continuous_const).sub continuous_id)

private lemma tendsto_frobDot3_sub {dSeq ySeq sSeq : ℕ → Mat3} {D Y S : Mat3}
    (hd : Tendsto dSeq atTop (𝓝 D))
    (hy : Tendsto ySeq atTop (𝓝 Y))
    (hs : Tendsto sSeq atTop (𝓝 S)) :
    Tendsto (fun k => frobDot3 (dSeq k) (ySeq k - sSeq k))
      atTop (𝓝 (frobDot3 D (Y - S))) := by
  have hentry {mSeq : ℕ → Mat3} {M : Mat3} (hm : Tendsto mSeq atTop (𝓝 M)) (i j : Fin 3) :
      Tendsto (fun k => mSeq k i j) atTop (𝓝 (M i j)) :=
    tendsto_comp_explicit ((continuous_matEntry3 i j).tendsto M) hm
  unfold frobDot3
  refine tendsto_finsetSum _ (fun i _ => tendsto_finsetSum _ (fun j _ => ?_))
  simpa only [Matrix.sub_apply] using
    (hentry hd i j).mul ((hentry hy i j).sub (hentry hs i j))

private lemma exists_regularized_spec_fixed_point3 {Ω : Set Space3}
    (Sp : DirichletFirst4Spectrum3D Ω) {Bmax : ℝ} (hBmax_pos : 0 < Bmax)
    (hcoerc : ∀ B : Mat3, (∀ i j, |B i j| ≤ 2) →
      ∀ b : Space3, Bmax < max |b.1| (max |b.2.1| |b.2.2|) →
        weinbergerEnergy3 Sp B zero3 < weinbergerEnergy3 Sp B b)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ z : Fin 5 → ℝ, ∃ b : Space3,
      z ∈ specVecSet5 ε ∧
      max |b.1| (max |b.2.1| |b.2.2|) ≤ Bmax ∧
      IsWeinbergerCenter3 Sp (matSqrt3 (symmOfVec5 z)) b ∧
      ∀ w ∈ specVecSet5 ε,
        frobDot3 (deficitMat3 (covMat3 Sp (matSqrt3 (symmOfVec5 z)) b))
          (symmOfVec5 w - symmOfVec5 z) ≤ 0 := by
  let proj := projSpec5 ε hε0.le hε1
  have hc_proj : Continuous proj := continuous_projSpec5 hε0.le hε1
  have hex_b : ∀ z : Fin 5 → ℝ, ∃ b : Space3,
      max |b.1| (max |b.2.1| |b.2.2|) ≤ Bmax ∧
      IsWeinbergerCenter3 Sp (matSqrt3 (symmOfVec5 (proj z))) b := by
    intro z
    have hz_spec : symmOfVec5 (proj z) ∈ spectrahedron3 :=
      symmOfVec5_mem_spectrahedron3 hε0.le (projSpec5_mem hε0.le hε1 z)
    exact exists_weinbergerCenter3_in_box Sp hBmax_pos hcoerc
      (matSqrt3_entry_abs_le hz_spec)
  let centerFn : (Fin 5 → ℝ) → Space3 := fun z => Classical.choose (hex_b z)
  have hcenter_spec : ∀ z : Fin 5 → ℝ,
      max |(centerFn z).1| (max |(centerFn z).2.1| |(centerFn z).2.2|) ≤ Bmax ∧
      IsWeinbergerCenter3 Sp (matSqrt3 (symmOfVec5 (proj z))) (centerFn z) :=
    fun z => Classical.choose_spec (hex_b z)
  have hc_B_proj : Continuous (fun z : Fin 5 → ℝ => matSqrt3 (symmOfVec5 (proj z))) :=
    continuousOn_matSqrt3.comp_continuous (continuous_symmOfVec5.comp hc_proj)
      (fun z => symmOfVec5_mem_spectrahedron3 hε0.le (projSpec5_mem hε0.le hε1 z))
  have hc_center : Continuous centerFn := by
    rw [← continuousOn_univ]
    let Kbox : Set Space3 := Metric.closedBall (0 : Space3) Bmax
    refine continuousOn_of_closed_graph_compact (K := Kbox) (isCompact_closedBall _ _)
      (P := fun z b => IsWeinbergerCenter3 Sp (matSqrt3 (symmOfVec5 (proj z))) b)
      (fun z _ => by
        show centerFn z ∈ Metric.closedBall (0 : Space3) Bmax
        rw [Metric.mem_closedBall, Prod.dist_eq, Prod.dist_eq]
        simpa [Real.dist_eq] using (hcenter_spec z).1)
      (fun z _ => (hcenter_spec z).2)
      (fun z _ b _ hPb => by
        have hz_mem := projSpec5_mem hε0.le hε1 z
        have hB_symm := (matSqrt3_spec (symmOfVec5_mem_spectrahedron3 hε0.le hz_mem).1).1.1
        exact eq_of_isWeinbergerCenter3_posDef Sp hB_symm (Real.sqrt_pos.mpr hε0)
          (matSqrt3_posDef_of_mem_specVecSet5 hε0 hz_mem) hPb (hcenter_spec z).2)
      (fun zSeq bSeq z₀ b₀ _ _ _ hzlim hblim hP => ?_)
    have hBlim := (hc_B_proj.tendsto z₀).comp hzlim
    have hmom := (tendsto_trial_moments3 Sp hBlim hblim).1
    have h0 (i : Fin 3) (hseq0 : ∀ n, ∫ x : Space3,
        coord3 i (abVec3 (trialCoord3 Sp (matSqrt3 (symmOfVec5 (proj (zSeq n)))) (bSeq n) x)) *
          (Sp.u1 x) ^ 2 = 0) :
        ∫ x : Space3,
          coord3 i (abVec3 (trialCoord3 Sp (matSqrt3 (symmOfVec5 (proj z₀))) b₀ x)) *
            (Sp.u1 x) ^ 2 = 0 := by
      have hl := hmom i
      dsimp only [Function.comp_def] at hl
      have hconst : (fun n => ∫ x : Space3,
          coord3 i (abVec3 (trialCoord3 Sp (matSqrt3 (symmOfVec5 (proj (zSeq n)))) (bSeq n) x)) *
            (Sp.u1 x) ^ 2) = fun _ => 0 := by ext n; exact hseq0 n
      rw [hconst] at hl
      exact tendsto_nhds_unique hl tendsto_const_nhds
    exact ⟨h0 0 (fun n => (hP n).1), h0 1 (fun n => (hP n).2.1), h0 2 (fun n => (hP n).2.2)⟩
  have hc_cov : Continuous (fun z : Fin 5 → ℝ =>
      covMat3 Sp (matSqrt3 (symmOfVec5 (proj z))) (centerFn z)) := by
    rw [continuous_iff_seqContinuous]
    intro zSeq z₀ hzlim
    exact (tendsto_trial_moments3 Sp
      ((hc_B_proj.tendsto z₀).comp hzlim)
      ((hc_center.tendsto z₀).comp hzlim)).2
  have hc_def : Continuous (fun z : Fin 5 → ℝ =>
      deficitMat3 (covMat3 Sp (matSqrt3 (symmOfVec5 (proj z))) (centerFn z))) := by
    have hc_tr : Continuous (fun M : Mat3 => Matrix.trace M) := by
      unfold Matrix.trace Matrix.diag
      simp only [Fin.sum_univ_three]
      have he (i : Fin 3) : Continuous (fun M : Mat3 => M i i) := continuous_matEntry3 i i
      fun_prop
    unfold deficitMat3
    exact (((continuous_const.mul (hc_tr.comp hc_cov)).smul continuous_const).sub hc_cov)
  let iterFn : (Fin 5 → ℝ) → (Fin 5 → ℝ) := fun z =>
    proj (proj z + vec5OfMat (deficitMat3 (covMat3 Sp (matSqrt3 (symmOfVec5 (proj z))) (centerFn z))))
  have hc_iter : Continuous iterFn :=
    hc_proj.comp (hc_proj.add (continuous_vec5OfMat.comp hc_def))
  have hmaps : ∀ z : Fin 5 → ℝ, (∀ k, |z k| ≤ 9) → ∀ k, |iterFn z k| ≤ 9 :=
    fun z _ k => specVecSet5_abs_le hε0.le (projSpec5_mem hε0.le hε1 _) k
  obtain ⟨zFix, _, hz_eq⟩ := brouwer_fixed_point_box (by norm_num : (0 : ℝ) < 9) hc_iter hmaps
  have hz_mem : zFix ∈ specVecSet5 ε := by
    rw [← hz_eq]
    exact projSpec5_mem hε0.le hε1 _
  have hproj_self : proj zFix = zFix := projSpec5_eq_self hε0.le hε1 hz_mem
  refine ⟨zFix, centerFn zFix, hz_mem, (hcenter_spec zFix).1, ?_, ?_⟩
  · have hc := (hcenter_spec zFix).2
    rwa [hproj_self] at hc
  · intro w hw
    set D := deficitMat3 (covMat3 Sp (matSqrt3 (symmOfVec5 zFix)) (centerFn zFix))
    have hfix_step : proj (zFix + vec5OfMat D) = zFix := by
      have h := hz_eq
      dsimp only [iterFn] at h
      rwa [hproj_self] at h
    have hvar := projSpec5_variational hε0.le hε1 (zFix + vec5OfMat D) hw
    change ∑ k : Fin 5, ((zFix + vec5OfMat D) k - proj (zFix + vec5OfMat D) k) *
      (w k - proj (zFix + vec5OfMat D) k) ≤ 0 at hvar
    rw [hfix_step] at hvar
    rw [frobDot3_sub_symmOfVec5]
    have hsimp : ∑ k : Fin 5, vec5OfMat D k * (w k - zFix k) =
        ∑ k : Fin 5, ((zFix + vec5OfMat D) k - zFix k) * (w k - zFix k) :=
      Finset.sum_congr rfl (fun k _ => by simp)
    linarith

private lemma symmOfVec5_of_spectrahedron3 {Y : Mat3} (hY : Y ∈ spectrahedron3) :
    vec5OfMat (Y - (1 : Mat3)) ∈ specVecSet5 0 ∧
      symmOfVec5 (vec5OfMat (Y - (1 : Mat3))) = Y := by
  have hsym : (Y - (1 : Mat3))ᵀ = Y - (1 : Mat3) := by
    simp [Matrix.transpose_sub, hY.1.1]
  have htr : Matrix.trace (Y - (1 : Mat3)) = 0 := by
    rw [Matrix.trace_sub, hY.2]
    have h1 : Matrix.trace (1 : Mat3) = 3 := by
      simp [Matrix.trace, Matrix.diag]
    linarith
  have heq : symmOfVec5 (vec5OfMat (Y - (1 : Mat3))) = Y := by
    unfold symmOfVec5
    rw [sum_vec5OfMat_basisE hsym htr]
    simp
  refine ⟨fun v => ?_, heq⟩
  rw [heq, zero_mul]
  exact hY.1.2 v

private lemma exists_sort_perm3 (lam : Fin 3 → ℝ) :
    ∃ perm : Equiv.Perm (Fin 3), lam (perm 0) ≤ lam (perm 1) ∧ lam (perm 1) ≤ lam (perm 2) := by
  rcases le_total (lam 0) (lam 1) with h01 | h10
  · rcases le_total (lam 1) (lam 2) with h12 | h21
    · exact ⟨Equiv.refl _, h01, h12⟩
    · rcases le_total (lam 0) (lam 2) with h02 | h20
      · refine ⟨Equiv.swap 1 2, ?_, ?_⟩
        · simpa [Equiv.swap_apply_def] using h02
        · simpa [Equiv.swap_apply_def] using h21
      · refine ⟨Equiv.swap 1 2 * Equiv.swap 0 1, ?_, ?_⟩
        · simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_def] using h20
        · simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_def] using h01
  · rcases le_total (lam 0) (lam 2) with h02 | h20
    · refine ⟨Equiv.swap 0 1, ?_, ?_⟩
      · simpa [Equiv.swap_apply_def] using h10
      · simpa [Equiv.swap_apply_def] using h02
    · rcases le_total (lam 1) (lam 2) with h12 | h21
      · refine ⟨Equiv.swap 0 1 * Equiv.swap 1 2, ?_, ?_⟩
        · simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_def] using h12
        · simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_def] using h20
      · refine ⟨Equiv.swap 0 2, ?_, ?_⟩
        · simpa [Equiv.swap_apply_def] using h21
        · simpa [Equiv.swap_apply_def] using h10

private lemma exists_isotropic_symm_abTrial3D {Ω : Set Space3}
    (Sp : DirichletFirst4Spectrum3D Ω) :
    ∃ (lam : Fin 3 → ℝ) (U BStar : Mat3) (bStar : Space3) (G : ℝ),
      (∀ i : Fin 3, 0 < lam i) ∧
      lam 0 + lam 1 + lam 2 = 3 ∧
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
      BStar = U * Matrix.diagonal (fun i => Real.sqrt (lam i)) * Uᵀ ∧
      IsWeinbergerCenter3 Sp BStar bStar ∧
      0 < G ∧
      covMat3 Sp BStar bStar = (G / 3) • (1 : Mat3) := by
  obtain ⟨Bmax, hBmax_pos, hcoerc⟩ := exists_uniform_weinberger_radius3 Sp
  let εSeq : ℕ → ℝ := fun m => (1 : ℝ) / ((m + 2 : ℕ) : ℝ)
  have hε_pos : ∀ m : ℕ, 0 < εSeq m := fun m => by dsimp [εSeq]; positivity
  have hε_le1 : ∀ m : ℕ, εSeq m ≤ 1 := fun m => by
    dsimp [εSeq]
    exact (div_le_one (by positivity)).mpr (by exact_mod_cast (by omega : 1 ≤ m + 2))
  have hex_m : ∀ m : ℕ,
      ∃ z : Fin 5 → ℝ, ∃ b : Space3,
        z ∈ specVecSet5 (εSeq m) ∧
        max |b.1| (max |b.2.1| |b.2.2|) ≤ Bmax ∧
        IsWeinbergerCenter3 Sp (matSqrt3 (symmOfVec5 z)) b ∧
        ∀ w ∈ specVecSet5 (εSeq m),
          frobDot3 (deficitMat3 (covMat3 Sp (matSqrt3 (symmOfVec5 z)) b))
            (symmOfVec5 w - symmOfVec5 z) ≤ 0 :=
    fun m => exists_regularized_spec_fixed_point3 Sp hBmax_pos hcoerc (hε_pos m) (hε_le1 m)
  let zSeq : ℕ → (Fin 5 → ℝ) := fun m => Classical.choose (hex_m m)
  let bSeq : ℕ → Space3 := fun m => Classical.choose (Classical.choose_spec (hex_m m))
  have hm_spec : ∀ m : ℕ,
      zSeq m ∈ specVecSet5 (εSeq m) ∧
      max |(bSeq m).1| (max |(bSeq m).2.1| |(bSeq m).2.2|) ≤ Bmax ∧
      IsWeinbergerCenter3 Sp (matSqrt3 (symmOfVec5 (zSeq m))) (bSeq m) ∧
      ∀ w ∈ specVecSet5 (εSeq m),
        frobDot3 (deficitMat3 (covMat3 Sp (matSqrt3 (symmOfVec5 (zSeq m))) (bSeq m)))
          (symmOfVec5 w - symmOfVec5 (zSeq m)) ≤ 0 :=
    fun m => Classical.choose_spec (Classical.choose_spec (hex_m m))
  have hz_mem0 : ∀ m : ℕ, zSeq m ∈ specVecSet5 0 := by
    intro m v
    have h1 := (hm_spec m).1 v
    have hvv : 0 ≤ dotProduct v v := Finset.sum_nonneg (fun i _ => mul_self_nonneg (v i))
    linarith [mul_nonneg (hε_pos m).le hvv]
  obtain ⟨zStar, hzStar0, φ₁, hφ₁_mono, hz_lim₁⟩ :=
    (isCompact_specVecSet5 le_rfl).tendsto_subseq hz_mem0
  have hb_mem_ball : ∀ k : ℕ, bSeq (φ₁ k) ∈ Metric.closedBall (0 : Space3) Bmax := by
    intro k
    rw [Metric.mem_closedBall, Prod.dist_eq, Prod.dist_eq]
    simpa [Real.dist_eq] using (hm_spec (φ₁ k)).2.1
  obtain ⟨bStar, _, φ₂, hφ₂_mono, hb_lim₀⟩ :=
    (isCompact_closedBall (0 : Space3) Bmax).tendsto_subseq hb_mem_ball
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ_mono : StrictMono φ := hφ₁_mono.comp hφ₂_mono
  have hz_lim : Tendsto (fun k => zSeq (φ k)) atTop (𝓝 zStar) :=
    hz_lim₁.comp hφ₂_mono.tendsto_atTop
  have hb_lim : Tendsto (fun k => bSeq (φ k)) atTop (𝓝 bStar) := hb_lim₀
  set SStar : Mat3 := symmOfVec5 zStar
  have hSStar_spec : SStar ∈ spectrahedron3 := symmOfVec5_mem_spectrahedron3 le_rfl hzStar0
  set BStar : Mat3 := matSqrt3 SStar
  obtain ⟨hBStar_psd, hBStar_sq⟩ := matSqrt3_spec hSStar_spec.1
  have hS_lim : Tendsto (fun k => symmOfVec5 (zSeq (φ k))) atTop (𝓝 SStar) :=
    (continuous_symmOfVec5.tendsto zStar).comp hz_lim
  have hB_lim : Tendsto (fun k => matSqrt3 (symmOfVec5 (zSeq (φ k)))) atTop (𝓝 BStar) :=
    (continuousOn_matSqrt3.continuousWithinAt hSStar_spec).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hS_lim
        (Eventually.of_forall (fun k => symmOfVec5_mem_spectrahedron3 le_rfl (hz_mem0 (φ k)))))
  have hmom := tendsto_trial_moments3 Sp hB_lim hb_lim
  have hCenterStar : IsWeinbergerCenter3 Sp BStar bStar := by
    have h0 (i : Fin 3) (hseq0 : ∀ k, ∫ x : Space3,
        coord3 i (abVec3 (trialCoord3 Sp (matSqrt3 (symmOfVec5 (zSeq (φ k)))) (bSeq (φ k)) x)) *
          (Sp.u1 x) ^ 2 = 0) :
        ∫ x : Space3, coord3 i (abVec3 (trialCoord3 Sp BStar bStar x)) * (Sp.u1 x) ^ 2 = 0 := by
      have hl := hmom.1 i
      have hc : (fun k => ∫ x : Space3,
          coord3 i (abVec3 (trialCoord3 Sp (matSqrt3 (symmOfVec5 (zSeq (φ k)))) (bSeq (φ k)) x)) *
            (Sp.u1 x) ^ 2) = fun _ => 0 := by ext k; exact hseq0 k
      rw [hc] at hl
      exact tendsto_nhds_unique hl tendsto_const_nhds
    exact ⟨h0 0 (fun k => (hm_spec (φ k)).2.2.1.1),
      h0 1 (fun k => (hm_spec (φ k)).2.2.1.2.1),
      h0 2 (fun k => (hm_spec (φ k)).2.2.1.2.2)⟩
  set MStar : Mat3 := covMat3 Sp BStar bStar
  set DStar : Mat3 := deficitMat3 MStar
  -- Limit variational inequality `∀ Y ∈ spectrahedron3, frobDot3 DStar (Y - SStar) ≤ 0`:
  have hε_lim : Tendsto (εSeq ∘ φ) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / (((n + 1) + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_inv_succ_real.comp (tendsto_add_atTop_nat 1)
    exact h1.comp hφ_mono.tendsto_atTop
  have hvar_limit : ∀ Y ∈ spectrahedron3, frobDot3 DStar (Y - SStar) ≤ 0 := by
    intro Y hY
    have hpY := symmOfVec5_of_spectrahedron3 hY
    let w : Fin 5 → ℝ := vec5OfMat (Y - (1 : Mat3))
    have hw0 : w ∈ specVecSet5 0 := hpY.1
    have hw_eq : symmOfVec5 w = Y := hpY.2
    let wSeq : ℕ → (Fin 5 → ℝ) := fun k => (1 - εSeq (φ k)) • w
    have hw_mem : ∀ k : ℕ, wSeq k ∈ specVecSet5 (εSeq (φ k)) := by
      intro k
      have heq : wSeq k = (1 - εSeq (φ k)) • w + (εSeq (φ k)) • (0 : Fin 5 → ℝ) := by
        ext l; simp [wSeq]
      rw [heq]
      intro v
      have hlin : symmOfVec5 ((1 - εSeq (φ k)) • w + εSeq (φ k) • (0 : Fin 5 → ℝ)) =
          (1 - εSeq (φ k)) • symmOfVec5 w + εSeq (φ k) • (1 : Mat3) := by
        unfold symmOfVec5
        ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, Pi.add_apply, Pi.smul_apply,
          Pi.zero_apply, smul_eq_mul, Fin.sum_univ_five]
        ring
      rw [hlin, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have hYw := hw0 v
      rw [zero_mul] at hYw
      have h1_nn : 0 ≤ 1 - εSeq (φ k) := sub_nonneg.mpr (hε_le1 (φ k))
      nlinarith [mul_nonneg h1_nn hYw]
    have hw_lim : Tendsto wSeq atTop (𝓝 w) := by
      rw [tendsto_pi_nhds]
      intro l
      have h1 : Tendsto (fun k => (1 - εSeq (φ k)) * w l) atTop (𝓝 ((1 - 0) * w l)) :=
        (tendsto_const_nhds.sub hε_lim).mul tendsto_const_nhds
      simpa [wSeq] using h1
    have hY_lim : Tendsto (fun k => symmOfVec5 (wSeq k)) atTop (𝓝 Y) := by
      rw [← hw_eq]
      exact tendsto_comp_explicit (continuous_symmOfVec5.tendsto w) hw_lim
    have hD_lim : Tendsto
        (fun k => deficitMat3 (covMat3 Sp (matSqrt3 (symmOfVec5 (zSeq (φ k)))) (bSeq (φ k))))
        atTop (𝓝 DStar) :=
      tendsto_comp_explicit (continuous_deficitMat3.tendsto MStar) hmom.2
    have hfrob_lim : Tendsto
        (fun k => frobDot3
          (deficitMat3 (covMat3 Sp (matSqrt3 (symmOfVec5 (zSeq (φ k)))) (bSeq (φ k))))
          (symmOfVec5 (wSeq k) - symmOfVec5 (zSeq (φ k))))
        atTop (𝓝 (frobDot3 DStar (Y - SStar))) :=
      tendsto_frobDot3_sub hD_lim hY_lim hS_lim
    exact le_of_tendsto hfrob_lim
      (Eventually.of_forall (fun k => (hm_spec (φ k)).2.2.2 (wSeq k) (hw_mem k)))
  -- Spectral analysis of `SStar` and unified boundary repulsion:
  have hHStar : SStar.IsHermitian := isHermitian_of_transpose_eq hSStar_spec.1.1
  obtain ⟨hUtU, hUUt, hspecStar⟩ := isHermitian_spectral_orth3 hHStar
  set U : Mat3 := (hHStar.eigenvectorUnitary : Mat3)
  set lam : Fin 3 → ℝ := hHStar.eigenvalues
  have hlam_nn : ∀ i : Fin 3, 0 ≤ lam i := eigenvalues_nonneg_of_isSymmPSD3 hSStar_spec.1
  have hBStar_eq : BStar = U * Matrix.diagonal (fun i => Real.sqrt (lam i)) * Uᵀ := by
    unfold BStar matSqrt3; simp only [hHStar, ↓reduceDIte, U, lam]
  have hspecStar' : SStar = U * Matrix.diagonal lam * Uᵀ := hspecStar
  have hlam_sum : lam 0 + lam 1 + lam 2 = 3 := by
    have htr : Matrix.trace SStar = Matrix.trace (Matrix.diagonal lam) := by
      calc Matrix.trace SStar
          = Matrix.trace ((U * Matrix.diagonal lam) * Uᵀ) := by rw [hspecStar']
        _ = Matrix.trace (Uᵀ * (U * Matrix.diagonal lam)) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace ((Uᵀ * U) * Matrix.diagonal lam) := by rw [Matrix.mul_assoc]
        _ = Matrix.trace (Matrix.diagonal lam) := by simp [hUtU]
    rw [hSStar_spec.2] at htr
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_three] using htr.symm
  let colVec (i : Fin 3) : Fin 3 → ℝ := fun r => U r i
  have hcol_norm (i : Fin 3) : dotProduct (colVec i) (colVec i) = 1 := by
    have h := congrFun (congrFun hUtU i) i
    simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, colVec] using h
  have hB_col (i : Fin 3) : BStar.mulVec (colVec i) = Real.sqrt (lam i) • colVec i := by
    rw [hBStar_eq]
    have hUt_col : Uᵀ.mulVec (colVec i) = Pi.single i 1 := by
      ext j
      have h := congrFun (congrFun hUtU j) i
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct, colVec,
        Matrix.one_apply, Pi.single_apply, eq_comm] using h
    calc (U * Matrix.diagonal (fun k => Real.sqrt (lam k)) * Uᵀ).mulVec (colVec i)
        = U.mulVec ((Matrix.diagonal (fun k => Real.sqrt (lam k))).mulVec (Uᵀ.mulVec (colVec i))) := by
            simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = U.mulVec ((Matrix.diagonal (fun k => Real.sqrt (lam k))).mulVec (Pi.single i 1)) := by
            rw [hUt_col]
      _ = Real.sqrt (lam i) • colVec i := by
            ext r
            simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Pi.single_apply, colVec,
              mul_comm]
  have hcol_dot_tc (i : Fin 3) (x : Space3) :
      euclidDot3 (vecToSpace3 (colVec i)) (trialCoord3 Sp BStar bStar x) =
        ppwScale3 Sp * Real.sqrt (lam i) *
          (colVec i 0 * x.1 + colVec i 1 * x.2.1 + colVec i 2 * x.2.2) -
          euclidDot3 (vecToSpace3 (colVec i)) bStar := by
    have hBx : euclidDot3 (vecToSpace3 (colVec i)) (matAct3 BStar x) =
        Real.sqrt (lam i) * (colVec i 0 * x.1 + colVec i 1 * x.2.1 + colVec i 2 * x.2.2) := by
      have hsv : space3ToVec (vecToSpace3 (colVec i)) = colVec i := by
        ext k; fin_cases k <;> simp [space3ToVec, vecToSpace3]
      rw [euclidDot3_eq_dotProduct, space3ToVec_matAct3, hsv]
      calc dotProduct (colVec i) (BStar.mulVec (space3ToVec x))
          = dotProduct (BStarᵀ.mulVec (colVec i)) (space3ToVec x) :=
              dotProduct_mulVec_transpose _ _ _
        _ = dotProduct (Real.sqrt (lam i) • colVec i) (space3ToVec x) := by
              rw [hBStar_psd.1, hB_col i]
        _ = Real.sqrt (lam i) * (colVec i 0 * x.1 + colVec i 1 * x.2.1 + colVec i 2 * x.2.2) := by
              simp [dotProduct, space3ToVec, Fin.sum_univ_three, smul_eq_mul]; ring
    have hexp : euclidDot3 (vecToSpace3 (colVec i)) (trialCoord3 Sp BStar bStar x) =
        ppwScale3 Sp * euclidDot3 (vecToSpace3 (colVec i)) (matAct3 BStar x) -
          euclidDot3 (vecToSpace3 (colVec i)) bStar := by
      unfold trialCoord3 sub3 smul3 euclidDot3; ring
    rw [hexp, hBx]; ring
  have hM_col_pos (i : Fin 3) (hpos : 0 < lam i) :
      0 < dotProduct (colVec i) (MStar.mulVec (colVec i)) := by
    rw [covMat3_quad]
    let g : Space3 → ℝ := fun x =>
      (euclidDot3 (vecToSpace3 (colVec i)) (abVec3 (trialCoord3 Sp BStar bStar x))) ^ 2
    have hg_cont : Continuous g := by
      dsimp only [g, euclidDot3]
      have hcx := continuous_trialCoord3_x Sp BStar bStar
      exact ((((continuous_const.mul (contDiff_abVec3_1.continuous.comp hcx)).add
        (continuous_const.mul (contDiff_abVec3_2.continuous.comp hcx))).add
        (continuous_const.mul (contDiff_abVec3_3.continuous.comp hcx)))).pow 2
    have hs_pos : 0 < ppwScale3 Sp * Real.sqrt (lam i) :=
      mul_pos (ppwScale3_pos Sp) (Real.sqrt_pos.mpr hpos)
    have hcol_ne : colVec i 0 ≠ 0 ∨ colVec i 1 ≠ 0 ∨ colVec i 2 ≠ 0 := by
      by_contra h0
      push Not at h0
      have hn := hcol_norm i
      simp [dotProduct, Fin.sum_univ_three, h0.1, h0.2.1, h0.2.2] at hn
    have hc_ne :
        (ppwScale3 Sp * Real.sqrt (lam i) * colVec i 0) ≠ 0 ∨
        (ppwScale3 Sp * Real.sqrt (lam i) * colVec i 1) ≠ 0 ∨
        (ppwScale3 Sp * Real.sqrt (lam i) * colVec i 2) ≠ 0 := by
      rcases hcol_ne with h0 | h1 | h2
      · exact Or.inl (mul_ne_zero hs_pos.ne' h0)
      · exact Or.inr (Or.inl (mul_ne_zero hs_pos.ne' h1))
      · exact Or.inr (Or.inr (mul_ne_zero hs_pos.ne' h2))
    refine integral_pos_of_cont_nonneg_zero_on_plane Sp hg_cont (fun _ => sq_nonneg _)
      (c₀ := euclidDot3 (vecToSpace3 (colVec i)) bStar) hc_ne
      (fun x hgx0 => ?_)
    have hdot0 : euclidDot3 (vecToSpace3 (colVec i)) (abVec3 (trialCoord3 Sp BStar bStar x)) = 0 :=
      sq_eq_zero_iff.mp hgx0
    have hfac : euclidDot3 (vecToSpace3 (colVec i)) (abVec3 (trialCoord3 Sp BStar bStar x)) =
        abProfile3 (normSq3 (trialCoord3 Sp BStar bStar x)) *
          euclidDot3 (vecToSpace3 (colVec i)) (trialCoord3 Sp BStar bStar x) := by
      unfold abVec3 euclidDot3; ring
    rw [hfac] at hdot0
    have hψ_ne : abProfile3 (normSq3 (trialCoord3 Sp BStar bStar x)) ≠ 0 :=
      (abProfile3_pos _).ne'
    have htc0 : euclidDot3 (vecToSpace3 (colVec i)) (trialCoord3 Sp BStar bStar x) = 0 :=
      (mul_eq_zero.mp hdot0).resolve_left hψ_ne
    rw [hcol_dot_tc] at htc0
    linarith
  have hM_col_zero (i : Fin 3) (hz0 : lam i = 0) :
      dotProduct (colVec i) (MStar.mulVec (colVec i)) = 0 := by
    -- First show `euclidDot3 (vecToSpace3 (colVec i)) bStar = 0`:
    have hmean_u : ∫ x : Space3,
        euclidDot3 (vecToSpace3 (colVec i)) (abVec3 (trialCoord3 Sp BStar bStar x)) *
          (Sp.u1 x) ^ 2 = 0 := by
      have hcx := continuous_trialCoord3_x Sp BStar bStar
      have hi1 : Integrable (fun x : Space3 => (abVec3 (trialCoord3 Sp BStar bStar x)).1 * (Sp.u1 x) ^ 2) :=
        integrable_cont_mul_u1Sq3 Sp (contDiff_abVec3_1.continuous.comp hcx)
      have hi2 : Integrable (fun x : Space3 => (abVec3 (trialCoord3 Sp BStar bStar x)).2.1 * (Sp.u1 x) ^ 2) :=
        integrable_cont_mul_u1Sq3 Sp (contDiff_abVec3_2.continuous.comp hcx)
      have hi3 : Integrable (fun x : Space3 => (abVec3 (trialCoord3 Sp BStar bStar x)).2.2 * (Sp.u1 x) ^ 2) :=
        integrable_cont_mul_u1Sq3 Sp (contDiff_abVec3_3.continuous.comp hcx)
      set u := vecToSpace3 (colVec i)
      have heq : (fun x : Space3 =>
          euclidDot3 u (abVec3 (trialCoord3 Sp BStar bStar x)) * (Sp.u1 x) ^ 2) =
          fun x => (u.1 * ((abVec3 (trialCoord3 Sp BStar bStar x)).1 * (Sp.u1 x) ^ 2) +
            u.2.1 * ((abVec3 (trialCoord3 Sp BStar bStar x)).2.1 * (Sp.u1 x) ^ 2)) +
            u.2.2 * ((abVec3 (trialCoord3 Sp BStar bStar x)).2.2 * (Sp.u1 x) ^ 2) := by
        ext x; dsimp [euclidDot3]; ring
      rw [heq]
      have hadd1 := integral_add ((hi1.const_mul u.1).add (hi2.const_mul u.2.1)) (hi3.const_mul u.2.2)
      have hadd2 := integral_add (hi1.const_mul u.1) (hi2.const_mul u.2.1)
      simp only [Pi.add_apply] at hadd1 hadd2
      rw [hadd1, hadd2, integral_const_mul, integral_const_mul, integral_const_mul,
          hCenterStar.1, hCenterStar.2.1, hCenterStar.2.2]
      ring
    have hpt_u : ∀ x : Space3,
        euclidDot3 (vecToSpace3 (colVec i)) (abVec3 (trialCoord3 Sp BStar bStar x)) =
          -(euclidDot3 (vecToSpace3 (colVec i)) bStar) *
            abProfile3 (normSq3 (trialCoord3 Sp BStar bStar x)) := by
      intro x
      have hfac : euclidDot3 (vecToSpace3 (colVec i)) (abVec3 (trialCoord3 Sp BStar bStar x)) =
          abProfile3 (normSq3 (trialCoord3 Sp BStar bStar x)) *
            euclidDot3 (vecToSpace3 (colVec i)) (trialCoord3 Sp BStar bStar x) := by
        unfold abVec3 euclidDot3; ring
      rw [hfac, hcol_dot_tc, hz0, Real.sqrt_zero, mul_zero, zero_mul, zero_sub]
      ring
    have hub0 : euclidDot3 (vecToSpace3 (colVec i)) bStar = 0 := by
      have heq : (fun x : Space3 =>
          euclidDot3 (vecToSpace3 (colVec i)) (abVec3 (trialCoord3 Sp BStar bStar x)) *
            (Sp.u1 x) ^ 2) =
          fun x => (-(euclidDot3 (vecToSpace3 (colVec i)) bStar)) *
            (abProfile3 (normSq3 (trialCoord3 Sp BStar bStar x)) * (Sp.u1 x) ^ 2) := by
        ext x; rw [hpt_u x]; ring
      rw [heq, integral_const_mul] at hmean_u
      have hψ_int_pos : 0 < ∫ x : Space3,
          abProfile3 (normSq3 (trialCoord3 Sp BStar bStar x)) * (Sp.u1 x) ^ 2 :=
        integral_pos_of_cont_nonneg_zero_on_plane Sp
          (continuous_abProfile3.comp (contDiff_normSq3.continuous.comp
            (continuous_trialCoord3_x Sp BStar bStar)))
          (fun x => (abProfile3_pos _).le)
          (c₁ := 1) (c₂ := 0) (c₃ := 0) (c₀ := 0) (Or.inl one_ne_zero)
          (fun x hx0 => False.elim ((abProfile3_pos _) |> fun hp => hp.ne' hx0))
      rcases mul_eq_zero.mp hmean_u with h1 | h2
      · linarith
      · linarith [hψ_int_pos]
    rw [covMat3_quad]
    have hzero_fn : (fun x : Space3 =>
        (euclidDot3 (vecToSpace3 (colVec i)) (abVec3 (trialCoord3 Sp BStar bStar x))) ^ 2 *
          (Sp.u1 x) ^ 2) = fun _ => 0 := by
      ext x; rw [hpt_u x, hub0]; simp
    rw [hzero_fn]; simp
  -- Rule out `∃ i₀, lam i₀ = 0`:
  have hlam_pos : ∀ i : Fin 3, 0 < lam i := by
    intro i₀
    rcases eq_or_lt_of_le (hlam_nn i₀) with hi₀_zero | hi₀_pos
    · exfalso
      let v := colVec i₀
      let Y : Mat3 := fun r s => 3 * v r * v s
      have hY_symm : Yᵀ = Y := by
        ext r s; change Y s r = Y r s; dsimp only [Y]; ring
      have hY_psd : ∀ w : Fin 3 → ℝ, 0 ≤ dotProduct w (Y.mulVec w) := by
        intro w
        have heq : dotProduct w (Y.mulVec w) = 3 * (dotProduct v w) ^ 2 := by
          simp [Y, dotProduct, Matrix.mulVec, Fin.sum_univ_three]; ring
        rw [heq]; positivity
      have hY_tr : Matrix.trace Y = 3 := by
        have hv1 := hcol_norm i₀
        simp only [dotProduct, Fin.sum_univ_three] at hv1
        simp only [Y, Matrix.trace, Matrix.diag, Fin.sum_univ_three]
        linarith
      have hY_mem : Y ∈ spectrahedron3 := ⟨⟨hY_symm, hY_psd⟩, hY_tr⟩
      have hvar_Y := hvar_limit Y hY_mem
      -- Compute `frobDot3 DStar (Y - SStar) = frobDot3 MStar SStar`:
      have hfrob_DY : frobDot3 DStar (Y - SStar) =
          ∑ i : Fin 3, lam i * dotProduct (colVec i) (MStar.mulVec (colVec i)) := by
        have h1 : frobDot3 DStar (Y - SStar) =
            (1 / 3 : ℝ) * Matrix.trace MStar * (Matrix.trace Y - Matrix.trace SStar) -
            frobDot3 MStar Y + frobDot3 MStar SStar := by
          dsimp only [DStar]
          unfold deficitMat3 frobDot3 Matrix.trace Matrix.diag
          simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
            Fin.sum_univ_three, Fin.reduceEq, ↓reduceIte]
          ring
        rw [h1, hY_tr, hSStar_spec.2, sub_self, mul_zero, zero_sub]
        have hMY : frobDot3 MStar Y = 3 * dotProduct v (MStar.mulVec v) := by
          simp [frobDot3, Y, dotProduct, Matrix.mulVec, Fin.sum_univ_three]; ring
        have hvM0 : dotProduct v (MStar.mulVec v) = 0 := hM_col_zero i₀ hi₀_zero.symm
        rw [hMY, hvM0, mul_zero, neg_zero, zero_add]
        -- Expand `frobDot3 MStar SStar` using `SStar = U * diag lam * Uᵀ`:
        rw [hspecStar']
        unfold frobDot3
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
          dotProduct, Matrix.mulVec, colVec, Fin.sum_univ_three, Fin.reduceEq, ↓reduceIte]
        ring
      have hsum_pos : 0 < ∑ i : Fin 3, lam i * dotProduct (colVec i) (MStar.mulVec (colVec i)) := by
        have hex_pos : ∃ i₁ : Fin 3, 0 < lam i₁ := by
          by_contra hall
          push Not at hall
          have h0 : lam 0 = 0 := le_antisymm (hall 0) (hlam_nn 0)
          have h1 : lam 1 = 0 := le_antisymm (hall 1) (hlam_nn 1)
          have h2 : lam 2 = 0 := le_antisymm (hall 2) (hlam_nn 2)
          linarith [hlam_sum]
        obtain ⟨i₁, hi₁_pos⟩ := hex_pos
        have hterm_pos : 0 < lam i₁ * dotProduct (colVec i₁) (MStar.mulVec (colVec i₁)) :=
          mul_pos hi₁_pos (hM_col_pos i₁ hi₁_pos)
        have hterm_nn : ∀ i : Fin 3, 0 ≤ lam i * dotProduct (colVec i) (MStar.mulVec (colVec i)) := by
          intro i
          rw [covMat3_quad]
          exact mul_nonneg (hlam_nn i) (integral_nonneg (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))
        exact lt_of_lt_of_le hterm_pos
          (Finset.single_le_sum (fun i _ => hterm_nn i) (Finset.mem_univ i₁))
      linarith [hvar_Y, hfrob_DY, hsum_pos]
    · exact hi₀_pos
  -- Now `SStar` is strictly positive definite, forcing `DStar = 0`:
  have hDStar_zero : DStar = 0 := by
    by_contra hD_ne
    have hfn_pos : 0 < frobNormSq3 DStar := by
      by_contra h0
      push Not at h0
      apply hD_ne
      ext i j
      change DStar i j = 0
      have hij : (DStar i j) ^ 2 ≤ frobNormSq3 DStar := by
        unfold frobNormSq3
        exact (Finset.single_le_sum (fun k _ => sq_nonneg _) (Finset.mem_univ j)).trans
          (Finset.single_le_sum (fun r _ => Finset.sum_nonneg (fun k _ => sq_nonneg _))
            (Finset.mem_univ i))
      nlinarith [sq_nonneg (DStar i j)]
    let δ : ℝ := min (lam 0) (min (lam 1) (lam 2))
    have hδ_pos : 0 < δ := lt_min (hlam_pos 0) (lt_min (hlam_pos 1) (hlam_pos 2))
    have hS_pd : ∀ w : Fin 3 → ℝ, δ * dotProduct w w ≤ dotProduct w (SStar.mulVec w) := by
      intro w
      rw [hspecStar']
      set q := Uᵀ.mulVec w
      have hq_norm : dotProduct q q = dotProduct w w := by
        calc dotProduct (Uᵀ.mulVec w) (Uᵀ.mulVec w)
            = dotProduct w ((Uᵀ)ᵀ.mulVec (Uᵀ.mulVec w)) := (dotProduct_mulVec_transpose _ _ _).symm
          _ = dotProduct w ((U * Uᵀ).mulVec w) := by
              simp [Matrix.transpose_transpose, Matrix.mulVec_mulVec]
          _ = dotProduct w w := by simp [hUUt]
      have hquad : dotProduct w ((U * Matrix.diagonal lam * Uᵀ).mulVec w) =
          ∑ i : Fin 3, lam i * (q i) ^ 2 := by
        calc dotProduct w ((U * Matrix.diagonal lam * Uᵀ).mulVec w)
            = dotProduct w (U.mulVec ((Matrix.diagonal lam).mulVec q)) := by
                simp [q, Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = dotProduct q ((Matrix.diagonal lam).mulVec q) := dotProduct_mulVec_transpose _ _ _
          _ = ∑ i : Fin 3, lam i * (q i) ^ 2 := by
                simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three]
                ring
      rw [hquad, ← hq_norm]
      have hδ_le (i : Fin 3) : δ ≤ lam i := by
        fin_cases i
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (min_le_left _ _)
        · exact (min_le_right _ _).trans (min_le_right _ _)
      calc δ * dotProduct q q
          = ∑ i : Fin 3, δ * (q i) ^ 2 := by simp [dotProduct, Finset.mul_sum, sq]
        _ ≤ ∑ i : Fin 3, lam i * (q i) ^ 2 :=
            Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hδ_le i) (sq_nonneg _))
    let normD : ℝ := Real.sqrt (frobNormSq3 DStar)
    have hnormD_pos : 0 < normD := Real.sqrt_pos.mpr hfn_pos
    let η : ℝ := δ / (2 * normD)
    have hη_pos : 0 < η := div_pos hδ_pos (mul_pos two_pos hnormD_pos)
    let Y : Mat3 := SStar + η • DStar
    have hDsym : DStarᵀ = DStar := deficitMat3_symm (covMat3_symm Sp BStar bStar)
    have hY_symm : Yᵀ = Y := by
      simp [Y, Matrix.transpose_add, Matrix.transpose_smul, hSStar_spec.1.1, hDsym]
    have hDtr0 : Matrix.trace DStar = 0 := deficitMat3_trace MStar
    have hY_tr : Matrix.trace Y = 3 := by
      simp [Y, Matrix.trace_add, Matrix.trace_smul, hSStar_spec.2, hDtr0]
    have hY_psd : ∀ w : Fin 3 → ℝ, 0 ≤ dotProduct w (Y.mulVec w) := by
      intro w
      have hD_cs : (dotProduct w (DStar.mulVec w)) ^ 2 ≤
          frobNormSq3 DStar * (dotProduct w w) ^ 2 := by
        -- Cauchy-Schwarz in 9 terms:
        have h9 : frobNormSq3 DStar * (dotProduct w w) ^ 2 -
            (dotProduct w (DStar.mulVec w)) ^ 2 =
            ∑ i : Fin 3, ∑ j : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3,
              (1 / 2 : ℝ) * (DStar i j * (w r * w s) - DStar r s * (w i * w j)) ^ 2 := by
          simp only [frobNormSq3, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
          ring
        have hsum_nn : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3,
            (1 / 2 : ℝ) * (DStar i j * (w r * w s) - DStar r s * (w i * w j)) ^ 2 :=
          Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
            Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))))
        linarith
      have hww_nn : 0 ≤ dotProduct w w := Finset.sum_nonneg (fun i _ => mul_self_nonneg (w i))
      have hD_abs : -(normD * dotProduct w w) ≤ dotProduct w (DStar.mulVec w) := by
        have hsq : (dotProduct w (DStar.mulVec w)) ^ 2 ≤ (normD * dotProduct w w) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hfn_pos.le]
          exact hD_cs
        exact (abs_le_of_sq_le_sq' hsq (mul_nonneg hnormD_pos.le hww_nn)).1
      have hexp : dotProduct w (Y.mulVec w) =
          dotProduct w (SStar.mulVec w) + η * dotProduct w (DStar.mulVec w) := by
        simp [Y, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
          smul_eq_mul]
      rw [hexp]
      have hη_mul : η * (normD * dotProduct w w) = (δ / 2) * dotProduct w w := by
        dsimp [η]; field_simp [hnormD_pos.ne']
      have h1 := hS_pd w
      have h2 : -(η * (normD * dotProduct w w)) ≤ η * dotProduct w (DStar.mulVec w) := by
        simpa [mul_neg] using mul_le_mul_of_nonneg_left hD_abs hη_pos.le
      have hδww : 0 ≤ δ * dotProduct w w := mul_nonneg hδ_pos.le hww_nn
      linarith
    have hvar_Y := hvar_limit Y ⟨⟨hY_symm, hY_psd⟩, hY_tr⟩
    have hdiff : Y - SStar = η • DStar := by simp [Y]
    have hfrob_eq : frobDot3 DStar (η • DStar) = η * frobNormSq3 DStar := by
      unfold frobDot3 frobNormSq3
      simp [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, sq, mul_left_comm]
    rw [hdiff, hfrob_eq] at hvar_Y
    linarith [mul_pos hη_pos hfn_pos]
  -- Thus `MStar = (G / 3) • 1` with `G = trace MStar > 0`:
  set G : ℝ := Matrix.trace MStar
  have hG_pos : 0 < G := by
    have hMsym := covMat3_symm Sp BStar bStar
    have htr_orth : G = ∑ i : Fin 3, dotProduct (colVec i) (MStar.mulVec (colVec i)) := by
      have h1 : G = Matrix.trace (Uᵀ * MStar * U) := by
        calc Matrix.trace MStar
            = Matrix.trace ((U * Uᵀ) * MStar) := by simp [hUUt]
          _ = Matrix.trace (Uᵀ * MStar * U) := by
              rw [Matrix.mul_assoc, Matrix.trace_mul_comm U (Uᵀ * MStar), Matrix.mul_assoc]
      rw [h1]
      unfold Matrix.trace Matrix.diag
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, colVec,
        Fin.sum_univ_three]
      have h01 : MStar 1 0 = MStar 0 1 := congrFun (congrFun hMsym 0) 1
      have h02 : MStar 2 0 = MStar 0 2 := congrFun (congrFun hMsym 0) 2
      have h12 : MStar 2 1 = MStar 1 2 := congrFun (congrFun hMsym 1) 2
      nlinarith
    rw [htr_orth]
    exact Finset.sum_pos (fun i _ => hM_col_pos i (hlam_pos i)) Finset.univ_nonempty
  have hMStar_iso : MStar = (G / 3) • (1 : Mat3) := by
    have hsub : ((1 / 3 : ℝ) * G) • (1 : Mat3) - MStar = 0 := hDStar_zero
    have heq := sub_eq_zero.mp hsub
    rw [← heq]
    ext i j; simp only [Matrix.smul_apply, smul_eq_mul]; ring
  exact ⟨lam, U, BStar, bStar, G, hlam_pos, hlam_sum, hUtU, hUUt, hBStar_eq,
    hCenterStar, hG_pos, hMStar_iso⟩

/-- **3D Centered Isotropic-Mass Ashbaugh–Benguria Trial Existence & $SO(3)$ Diagonalization**:
For every bounded domain `Ω ⊂ ℝ³` equipped with `Sp : DirichletFirst4Spectrum3D Ω`, setting
`σ = √λ₁ / π`, there exist ordered principal anisotropy parameters `0 < a₁ ≤ a₂ ≤ a₃` with
`a₁ + a₂ + a₃ = 3`, a matrix `T ∈ ℝ^{3×3}` with `det T > 0` and `T Tᵀ = diag(a₁, a₂, a₃)`, a center
`b ∈ ℝ³`, and a total mass `G > 0` such that the trial functions
`f_m(x) = F_m(σ T x - b)` (`m = 1, 2, 3`) have zero `u₁²`-weighted mean and isotropic
`u₁²`-weighted covariance `(G / 3) I₃`, with `G = ∫ β₃(|σ T x - b|²) u₁(x)² dx`. -/
theorem exists_diagonalized_isotropic_abTrial3D {Ω : Set Space3}
    (Sp : DirichletFirst4Spectrum3D Ω) :
    ∃ (a₁ a₂ a₃ : ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ) (b : Space3) (G : ℝ),
      0 < a₁ ∧ a₁ ≤ a₂ ∧ a₂ ≤ a₃ ∧ a₁ + a₂ + a₃ = 3 ∧
      0 < T.det ∧ T * Tᵀ = Matrix.diagonal ![a₁, a₂, a₃] ∧
      0 < G ∧
      G = (∫ x : Space3,
        abRadSq3 (normSq3 (sub3 (smul3 (Real.sqrt Sp.lam1 / Real.pi) (matAct3 T x)) b)) *
          (Sp.u1 x) ^ 2) ∧
      (∫ x : Space3,
        (abVec3 (sub3 (smul3 (Real.sqrt Sp.lam1 / Real.pi) (matAct3 T x)) b)).1 *
          (Sp.u1 x) ^ 2 = 0) ∧
      (∫ x : Space3,
        (abVec3 (sub3 (smul3 (Real.sqrt Sp.lam1 / Real.pi) (matAct3 T x)) b)).2.1 *
          (Sp.u1 x) ^ 2 = 0) ∧
      (∫ x : Space3,
        (abVec3 (sub3 (smul3 (Real.sqrt Sp.lam1 / Real.pi) (matAct3 T x)) b)).2.2 *
          (Sp.u1 x) ^ 2 = 0) ∧
      (∫ x : Space3,
        ((abVec3 (sub3 (smul3 (Real.sqrt Sp.lam1 / Real.pi) (matAct3 T x)) b)).1) ^ 2 *
          (Sp.u1 x) ^ 2 = G / 3) ∧
      (∫ x : Space3,
        ((abVec3 (sub3 (smul3 (Real.sqrt Sp.lam1 / Real.pi) (matAct3 T x)) b)).2.1) ^ 2 *
          (Sp.u1 x) ^ 2 = G / 3) ∧
      (∫ x : Space3,
        ((abVec3 (sub3 (smul3 (Real.sqrt Sp.lam1 / Real.pi) (matAct3 T x)) b)).2.2) ^ 2 *
          (Sp.u1 x) ^ 2 = G / 3) ∧
      (∫ x : Space3,
        ((abVec3 (sub3 (smul3 (Real.sqrt Sp.lam1 / Real.pi) (matAct3 T x)) b)).1 *
          (abVec3 (sub3 (smul3 (Real.sqrt Sp.lam1 / Real.pi) (matAct3 T x)) b)).2.1) *
          (Sp.u1 x) ^ 2 = 0) ∧
      (∫ x : Space3,
        ((abVec3 (sub3 (smul3 (Real.sqrt Sp.lam1 / Real.pi) (matAct3 T x)) b)).1 *
          (abVec3 (sub3 (smul3 (Real.sqrt Sp.lam1 / Real.pi) (matAct3 T x)) b)).2.2) *
          (Sp.u1 x) ^ 2 = 0) ∧
      (∫ x : Space3,
        ((abVec3 (sub3 (smul3 (Real.sqrt Sp.lam1 / Real.pi) (matAct3 T x)) b)).2.1 *
          (abVec3 (sub3 (smul3 (Real.sqrt Sp.lam1 / Real.pi) (matAct3 T x)) b)).2.2) *
          (Sp.u1 x) ^ 2 = 0) := by
  obtain ⟨lam, U, BStar, bStar, G, hlam_pos, hlam_sum, hUtU, hUUt, hBStar_eq,
    hCenterStar, hG_pos, hMStar_iso⟩ := exists_isotropic_symm_abTrial3D Sp
  set MStar : Mat3 := covMat3 Sp BStar bStar
  -- Sort eigenvalues `0 < a₁ ≤ a₂ ≤ a₃` and adjust `U` into `SO(3)`:
  obtain ⟨perm, hπ01, hπ12⟩ := exists_sort_perm3 lam
  let a₁ : ℝ := lam (perm 0)
  let a₂ : ℝ := lam (perm 1)
  let a₃ : ℝ := lam (perm 2)
  have ha₁_pos : 0 < a₁ := hlam_pos (perm 0)
  have ha_sum : a₁ + a₂ + a₃ = 3 := by
    have hsum_eq : ∑ i : Fin 3, lam (perm i) = ∑ i : Fin 3, lam i :=
      Equiv.sum_comp perm lam
    simp only [Fin.sum_univ_three] at hsum_eq
    dsimp [a₁, a₂, a₃]
    linarith [hsum_eq, hlam_sum]
  let U₁ : Mat3 := Matrix.of (fun i j => U i (perm j))
  have hU₁tU₁ : U₁ᵀ * U₁ = 1 := by
    ext i j
    have h := congrFun (congrFun hUtU (perm i)) (perm j)
    rw [Matrix.mul_apply] at h ⊢
    simpa [U₁, Matrix.transpose_apply, Matrix.one_apply, perm.injective.eq_iff] using h
  have hU₁U₁t : U₁ * U₁ᵀ = 1 := by
    ext i j
    have hsum : ∑ k : Fin 3, U i (perm k) * U j (perm k) = ∑ k : Fin 3, U i k * U j k :=
      Equiv.sum_comp perm (fun k => U i k * U j k)
    have h := congrFun (congrFun hUUt i) j
    rw [Matrix.mul_apply] at h ⊢
    simpa [U₁, Matrix.transpose_apply, hsum] using h
  have hBStar_U₁ : BStar = U₁ * Matrix.diagonal ![Real.sqrt a₁, Real.sqrt a₂, Real.sqrt a₃] * U₁ᵀ := by
    rw [hBStar_eq]
    ext i j
    have hsum : ∑ k : Fin 3,
        U i (perm k) * (![Real.sqrt a₁, Real.sqrt a₂, Real.sqrt a₃] k) * U j (perm k) =
        ∑ k : Fin 3, U i k * Real.sqrt (lam k) * U j k := by
      have hvec : (![Real.sqrt a₁, Real.sqrt a₂, Real.sqrt a₃] : Fin 3 → ℝ) =
          fun k => Real.sqrt (lam (perm k)) := by
        ext k; fin_cases k <;> rfl
      rw [hvec]
      exact Equiv.sum_comp perm (fun k => U i k * Real.sqrt (lam k) * U j k)
    simp only [U₁, Matrix.mul_apply, Matrix.of_apply, Matrix.diagonal_apply,
      Matrix.transpose_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact hsum.symm
  let Fsign : Mat3 := if 0 < U₁.det then 1 else Matrix.diagonal ![-1, 1, 1]
  have hF_sq : Fsign * Fsign = 1 := by
    by_cases hd : 0 < U₁.det
    · simp [Fsign, hd]
    · simp only [Fsign, hd, ↓reduceIte, Matrix.diagonal_mul_diagonal]
      ext i j; fin_cases i <;> fin_cases j <;> simp
  have hF_tr : Fsignᵀ = Fsign := by
    by_cases hd : 0 < U₁.det
    · simp [Fsign, hd]
    · simp [Fsign, hd, Matrix.diagonal_transpose]
  let U₂ : Mat3 := U₁ * Fsign
  have hU₂tU₂ : U₂ᵀ * U₂ = 1 := by
    calc (U₁ * Fsign)ᵀ * (U₁ * Fsign)
        = Fsignᵀ * (U₁ᵀ * U₁) * Fsign := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Fsign * Fsign := by simp [hF_tr, hU₁tU₁]
      _ = 1 := hF_sq
  have hU₂U₂t : U₂ * U₂ᵀ = 1 := by
    calc (U₁ * Fsign) * (U₁ * Fsign)ᵀ
        = U₁ * (Fsign * Fsignᵀ) * U₁ᵀ := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = U₁ * U₁ᵀ := by simp [hF_tr, hF_sq]
      _ = 1 := hU₁U₁t
  have hU₂_det_pos : 0 < U₂.det := by
    have hdet_sq : U₁.det * U₁.det = 1 := by
      calc U₁.det * U₁.det
          = U₁ᵀ.det * U₁.det := by rw [Matrix.det_transpose]
        _ = (U₁ᵀ * U₁).det := (Matrix.det_mul _ _).symm
        _ = 1 := by rw [hU₁tU₁, Matrix.det_one]
    have hdet_ne : U₁.det ≠ 0 := fun h0 => by rw [h0, zero_mul] at hdet_sq; norm_num at hdet_sq
    by_cases hd : 0 < U₁.det
    · simp [U₂, Fsign, hd]
    · have hd_neg : U₁.det < 0 := lt_of_le_of_ne (not_lt.mp hd) hdet_ne
      have hF_det : (Matrix.diagonal ![-1, (1 : ℝ), 1]).det = -1 := by
        rw [Matrix.det_diagonal]
        simp [Fin.prod_univ_three]
      simp only [U₂, Fsign, hd, ↓reduceIte, Matrix.det_mul, hF_det]
      linarith
  set Dsqrt : Mat3 := Matrix.diagonal ![Real.sqrt a₁, Real.sqrt a₂, Real.sqrt a₃]
  have hFD_comm : Fsign * Dsqrt * Fsign = Dsqrt := by
    by_cases hd : 0 < U₁.det
    · simp [Fsign, hd]
    · simp only [Fsign, hd, ↓reduceIte, Dsqrt, Matrix.diagonal_mul_diagonal]
      congr 1; ext i; fin_cases i <;> simp
  have hBStar_U₂ : BStar = U₂ * Dsqrt * U₂ᵀ := by
    calc BStar
        = U₁ * Dsqrt * U₁ᵀ := hBStar_U₁
      _ = U₁ * (Fsign * Dsqrt * Fsign) * U₁ᵀ := by rw [hFD_comm]
      _ = U₂ * Dsqrt * U₂ᵀ := by simp [U₂, Matrix.transpose_mul, hF_tr, Matrix.mul_assoc]
  let TStar : Mat3 := Dsqrt * U₂ᵀ
  let bTilde : Space3 := matAct3 U₂ᵀ bStar
  have hT_det : 0 < TStar.det := by
    rw [Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose]
    simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
    exact mul_pos (mul_pos (mul_pos (Real.sqrt_pos.mpr ha₁_pos)
      (Real.sqrt_pos.mpr (ha₁_pos.trans_le hπ01)))
      (Real.sqrt_pos.mpr (ha₁_pos.trans_le (hπ01.trans hπ12)))) hU₂_det_pos
  have hTTt : TStar * TStarᵀ = Matrix.diagonal ![a₁, a₂, a₃] := by
    have hD_tr : Dsqrtᵀ = Dsqrt := Matrix.diagonal_transpose _
    calc (Dsqrt * U₂ᵀ) * (Dsqrt * U₂ᵀ)ᵀ
        = Dsqrt * (U₂ᵀ * U₂) * Dsqrtᵀ := by
            simp [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = Dsqrt * Dsqrt := by simp [hU₂tU₂, hD_tr]
      _ = Matrix.diagonal ![a₁, a₂, a₃] := by
            simp only [Dsqrt, Matrix.diagonal_mul_diagonal]
            congr 1; ext i; fin_cases i
            · exact Real.mul_self_sqrt ha₁_pos.le
            · exact Real.mul_self_sqrt (ha₁_pos.le.trans hπ01)
            · exact Real.mul_self_sqrt (ha₁_pos.le.trans (hπ01.trans hπ12))
  -- Key equivariance `trialCoord3 Sp TStar bTilde x = matAct3 U₂ᵀ (trialCoord3 Sp BStar bStar x)`:
  have hT_eq_UtB : TStar = U₂ᵀ * BStar := by
    rw [hBStar_U₂]
    calc Dsqrt * U₂ᵀ
        = (U₂ᵀ * U₂) * Dsqrt * U₂ᵀ := by simp [hU₂tU₂]
      _ = U₂ᵀ * (U₂ * Dsqrt * U₂ᵀ) := by simp [Matrix.mul_assoc]
  have htc_rot (x : Space3) :
      trialCoord3 Sp TStar bTilde x = matAct3 U₂ᵀ (trialCoord3 Sp BStar bStar x) := by
    rw [hT_eq_UtB]
    unfold trialCoord3 bTilde
    rw [matAct3_mul]
    unfold sub3 smul3 matAct3
    exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  have hnorm_rot (y : Space3) : normSq3 (matAct3 U₂ᵀ y) = normSq3 y := by
    rw [normSq3_eq_dotProduct, space3ToVec_matAct3, normSq3_eq_dotProduct]
    calc dotProduct (U₂ᵀ.mulVec (space3ToVec y)) (U₂ᵀ.mulVec (space3ToVec y))
        = dotProduct (space3ToVec y) ((U₂ᵀ)ᵀ.mulVec (U₂ᵀ.mulVec (space3ToVec y))) :=
            (dotProduct_mulVec_transpose _ _ _).symm
      _ = dotProduct (space3ToVec y) ((U₂ * U₂ᵀ).mulVec (space3ToVec y)) := by
            simp [Matrix.transpose_transpose, Matrix.mulVec_mulVec]
      _ = dotProduct (space3ToVec y) (space3ToVec y) := by simp [hU₂U₂t]
  have habVec_rot (y : Space3) : abVec3 (matAct3 U₂ᵀ y) = matAct3 U₂ᵀ (abVec3 y) := by
    unfold abVec3
    rw [hnorm_rot y]
    unfold matAct3
    exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  -- Mean and covariance under `U₂ᵀ`:
  have hmean_rot : IsWeinbergerCenter3 Sp TStar bTilde := by
    have hcx := continuous_trialCoord3_x Sp BStar bStar
    have hi1 : Integrable (fun x : Space3 => (abVec3 (trialCoord3 Sp BStar bStar x)).1 * (Sp.u1 x) ^ 2) :=
      integrable_cont_mul_u1Sq3 Sp (contDiff_abVec3_1.continuous.comp hcx)
    have hi2 : Integrable (fun x : Space3 => (abVec3 (trialCoord3 Sp BStar bStar x)).2.1 * (Sp.u1 x) ^ 2) :=
      integrable_cont_mul_u1Sq3 Sp (contDiff_abVec3_2.continuous.comp hcx)
    have hi3 : Integrable (fun x : Space3 => (abVec3 (trialCoord3 Sp BStar bStar x)).2.2 * (Sp.u1 x) ^ 2) :=
      integrable_cont_mul_u1Sq3 Sp (contDiff_abVec3_3.continuous.comp hcx)
    have hcoord (r : Fin 3) :
        ∫ x : Space3, coord3 r (abVec3 (trialCoord3 Sp TStar bTilde x)) * (Sp.u1 x) ^ 2 = 0 := by
      have heq : (fun x : Space3 =>
          coord3 r (abVec3 (trialCoord3 Sp TStar bTilde x)) * (Sp.u1 x) ^ 2) =
          fun x => (U₂ 0 r * ((abVec3 (trialCoord3 Sp BStar bStar x)).1 * (Sp.u1 x) ^ 2) +
            U₂ 1 r * ((abVec3 (trialCoord3 Sp BStar bStar x)).2.1 * (Sp.u1 x) ^ 2)) +
            U₂ 2 r * ((abVec3 (trialCoord3 Sp BStar bStar x)).2.2 * (Sp.u1 x) ^ 2) := by
        ext x
        rw [htc_rot x, habVec_rot]
        fin_cases r <;> (simp [coord3, matAct3, Matrix.transpose_apply]; ring)
      rw [heq]
      have hadd1 := integral_add ((hi1.const_mul (U₂ 0 r)).add (hi2.const_mul (U₂ 1 r)))
        (hi3.const_mul (U₂ 2 r))
      have hadd2 := integral_add (hi1.const_mul (U₂ 0 r)) (hi2.const_mul (U₂ 1 r))
      simp only [Pi.add_apply] at hadd1 hadd2
      rw [hadd1, hadd2, integral_const_mul, integral_const_mul, integral_const_mul,
          hCenterStar.1, hCenterStar.2.1, hCenterStar.2.2]
      ring
    exact ⟨hcoord 0, hcoord 1, hcoord 2⟩
  have hcov_rot : covMat3 Sp TStar bTilde = (G / 3) • (1 : Mat3) := by
    have hcx := continuous_trialCoord3_x Sp BStar bStar
    have hij_int (k l : Fin 3) :
        Integrable (fun x : Space3 =>
          (coord3 k (abVec3 (trialCoord3 Sp BStar bStar x)) *
            coord3 l (abVec3 (trialCoord3 Sp BStar bStar x))) * (Sp.u1 x) ^ 2) :=
      integrable_cont_mul_u1Sq3 Sp
        (((continuous_coord3_abVec3 k).comp hcx).mul ((continuous_coord3_abVec3 l).comp hcx))
    have hrot_mat : covMat3 Sp TStar bTilde = U₂ᵀ * MStar * U₂ := by
      ext r s
      unfold covMat3
      have hpt : ∀ x : Space3,
          (coord3 r (abVec3 (trialCoord3 Sp TStar bTilde x)) *
            coord3 s (abVec3 (trialCoord3 Sp TStar bTilde x))) * (Sp.u1 x) ^ 2 =
          ∑ k : Fin 3, ∑ l : Fin 3,
            (U₂ k r * U₂ l s) *
              ((coord3 k (abVec3 (trialCoord3 Sp BStar bStar x)) *
                coord3 l (abVec3 (trialCoord3 Sp BStar bStar x))) * (Sp.u1 x) ^ 2) := by
        intro x
        obtain ⟨hf0, hf1, hf2⟩ := fin3_mk_eq
        rw [htc_rot x, habVec_rot]
        fin_cases r <;> fin_cases s <;>
        · simp only [Fin.sum_univ_three, hf0, hf1, hf2, coord3_zero, coord3_one, coord3_two,
            matAct3, Matrix.transpose_apply]
          ring
      simp_rw [hpt]
      rw [integral_finsetSum Finset.univ (fun k _ =>
        integrable_finsetSum Finset.univ (fun l _ => (hij_int k l).const_mul _))]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, MStar, covMat3]
      calc ∑ k : Fin 3, ∫ x : Space3, ∑ l : Fin 3,
            (U₂ k r * U₂ l s) *
              ((coord3 k (abVec3 (trialCoord3 Sp BStar bStar x)) *
                coord3 l (abVec3 (trialCoord3 Sp BStar bStar x))) * (Sp.u1 x) ^ 2)
          = ∑ k : Fin 3, ∑ l : Fin 3, (U₂ k r * U₂ l s) *
              ∫ x : Space3,
                (coord3 k (abVec3 (trialCoord3 Sp BStar bStar x)) *
                  coord3 l (abVec3 (trialCoord3 Sp BStar bStar x))) * (Sp.u1 x) ^ 2 := by
              refine Finset.sum_congr rfl (fun k _ => ?_)
              rw [integral_finsetSum Finset.univ (fun l _ => (hij_int k l).const_mul _)]
              refine Finset.sum_congr rfl (fun l _ => integral_const_mul _ _)
        _ = ∑ l : Fin 3, (∑ k : Fin 3, U₂ k r *
              ∫ x : Space3,
                (coord3 k (abVec3 (trialCoord3 Sp BStar bStar x)) *
                  coord3 l (abVec3 (trialCoord3 Sp BStar bStar x))) * (Sp.u1 x) ^ 2) * U₂ l s := by
              simp only [Fin.sum_univ_three]; ring
    rw [hrot_mat, hMStar_iso]
    simp [hU₂tU₂]
  have hG_rad : G = ∫ x : Space3,
      abRadSq3 (normSq3 (trialCoord3 Sp TStar bTilde x)) * (Sp.u1 x) ^ 2 := by
    have hcx := continuous_trialCoord3_x Sp TStar bTilde
    have hii (i : Fin 3) :
        Integrable (fun x : Space3 =>
          (coord3 i (abVec3 (trialCoord3 Sp TStar bTilde x))) ^ 2 * (Sp.u1 x) ^ 2) :=
      integrable_cont_mul_u1Sq3 Sp (((continuous_coord3_abVec3 i).comp hcx).pow 2)
    have h00 := congrFun (congrFun hcov_rot 0) 0
    have h11 := congrFun (congrFun hcov_rot 1) 1
    have h22 := congrFun (congrFun hcov_rot 2) 2
    simp only [covMat3, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one,
      ← sq] at h00 h11 h22
    have hpt : (fun x : Space3 =>
        abRadSq3 (normSq3 (trialCoord3 Sp TStar bTilde x)) * (Sp.u1 x) ^ 2) =
        fun x =>
          ((coord3 0 (abVec3 (trialCoord3 Sp TStar bTilde x))) ^ 2 * (Sp.u1 x) ^ 2 +
           (coord3 1 (abVec3 (trialCoord3 Sp TStar bTilde x))) ^ 2 * (Sp.u1 x) ^ 2) +
           (coord3 2 (abVec3 (trialCoord3 Sp TStar bTilde x))) ^ 2 * (Sp.u1 x) ^ 2 := by
      ext x
      rw [← abVec3_normSq_eq, coord3_zero, coord3_one, coord3_two]
      unfold normSq3
      ring
    rw [hpt]
    have hadd1 := integral_add ((hii 0).add (hii 1)) (hii 2)
    have hadd2 := integral_add (hii 0) (hii 1)
    simp only [Pi.add_apply] at hadd1 hadd2
    rw [hadd1, hadd2]
    linarith
  have hm00 := congrFun (congrFun hcov_rot 0) 0
  have hm11 := congrFun (congrFun hcov_rot 1) 1
  have hm22 := congrFun (congrFun hcov_rot 2) 2
  have hm01 := congrFun (congrFun hcov_rot 0) 1
  have hm02 := congrFun (congrFun hcov_rot 0) 2
  have hm12 := congrFun (congrFun hcov_rot 1) 2
  simp only [covMat3, coord3_zero, coord3_one, coord3_two, Matrix.smul_apply, Matrix.one_apply,
    Fin.reduceEq, ↓reduceIte, smul_eq_mul, mul_one, mul_zero, ← sq] at hm00 hm11 hm22 hm01 hm02 hm12
  exact ⟨a₁, a₂, a₃, TStar, bTilde, G, ha₁_pos, hπ01, hπ12, ha_sum, hT_det, hTTt,
    hG_pos, hG_rad, hmean_rot.1, hmean_rot.2.1, hmean_rot.2.2,
    hm00, hm11, hm22, hm01, hm02, hm12⟩

end

end TruthMines.PPWEigenvalueSumConjecture3D
