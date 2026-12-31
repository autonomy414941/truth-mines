module

public import TruthMines.Core.Analysis.ODE.SmoothFlow
public import TruthMines.Core.Analysis.ODE.LocalFlow
public import TruthMines.Core.Geometry.Lorentzian.SpacelikeCollar
public import TruthMines.Core.Geometry.Lorentzian.ManifoldFlow.Local
public import TruthMines.Results.VacuumBlackLensNonexistence.OrbitSpace.Circularity
public import TruthMines.Results.VacuumBlackLensNonexistence.OrbitSpace.TimelikeSpan
public import TruthMines.Results.VacuumBlackLensNonexistence.WeylMap.HarmonicArea
public import TruthMines.Results.VacuumBlackLensNonexistence.Bridges.PoincareHarmonic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Frobenius Integrability, Commuting Flows, and Circularity-to-Splitting Bridge

Closes the Frobenius integrability and circularity-to-Weyl-splitting gap between
Track 3 (`OrbitSpace.Circularity`, `OrbitSpace.TimelikeSpan`) and Track 4
(`WeylMap.HarmonicArea`):

1. **Commuting smooth flows (`flow_pushforward_commuting`, `flows_commute_of_lieBracket_zero`,
   `manifold_flows_commute_of_chart_lieBracket_zero`)**:
   If smooth vector fields `X, Y` have vanishing Lie bracket `[X, Y] = 0` on an open set `U`,
   then the spatial differential of the `X`-flow preserves `Y`, and the local flows of `X` and `Y`
   commute — both in Banach spaces and on smooth manifolds via `ManifoldFlow.LocalFlowAt`.
2. **Simultaneous flow-box rectification (`exists_commuting_flow_map`,
   `commuting_fields_rectification`)**:
   Any `k` pairwise commuting smooth vector fields `X₁, ..., X_k` that are linearly independent
   at `x₀` are simultaneously rectified into coordinate basis vectors `∂/∂t₁, ..., ∂/∂t_k` by a
   local `C^∞` diffeomorphism (`OpenPartialHomeomorph`).
3. **Codimension-1 Frobenius integrability (`frobenius_oneForm_integrable`,
   `frobenius_integrable_of_circularity_tau`)**:
   A smooth nowhere-vanishing 1-form `τ` on `Fin (m + 1) → ℝ` satisfying Track 3's
   `OrbitSpace.wedge3 (evalForm τ z) (extDerivForm τ z) = 0` admits local smooth functions
   `u, f` (`f ≠ 0`) with `τ = f du`. Directly discharges the local Frobenius leaf coordinate
   for Track 3's `tau_wedge_dtau_eq_zero`.
4. **Circularity-to-block-metric splitting (`flat_connection_of_circularity_involutivity`,
   `circularity_to_blockMetric_splitting`)**:
   For a 5D invariant `twistedMetric q G conn` whose Killing 1-forms `K_i^♭` satisfy Track 3's
   circularity 5-form vanishing `K₀^♭ ∧ K₁^♭ ∧ K₂^♭ ∧ dK_i^♭ = 0` and `det G ≠ 0`, exact
   cancellation of `∂G` terms and Track 3's `frobenius_involutivity_of_circularity` imply
   flatness `∂₀ conn^r₁ = ∂₁ conn^r₀`; combining with `PoincareHarmonic` yields a global
   smooth gauge shift pulling `twistedMetric q G conn` back to Track 4's `blockMetric q G`
   via `WeylMap.orthogonal_splitting_pullback`.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric Filter Topology Matrix
open scoped Manifold ContDiff BigOperators

namespace TruthMines.Results.VacuumBlackLensNonexistence.Bridges

noncomputable section

open TruthMines.Core.Analysis.ODE
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.SpacelikeCollar
open TruthMines.Core.Geometry.Lorentzian.ManifoldFlow
open TruthMines.Results.VacuumBlackLensNonexistence.OrbitSpace
open TruthMines.Results.VacuumBlackLensNonexistence.WeylMap
open TruthMines.Results.WeylBlackLens

/-! ## 1. Commuting smooth vector fields and local flows -/

section CommutingFlows

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Coordinate Lie bracket `[X, Y](x) = DY(x)(X(x)) - DX(x)(Y(x))`. -/
def lieBracket (X Y : E → E) (x : E) : E :=
  fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x)

omit [CompleteSpace E] in
theorem lieBracket_skew (X Y : E → E) (x : E) :
    lieBracket X Y x = -lieBracket Y X x := by
  simp [lieBracket]

omit [CompleteSpace E] in
/-- If `X` and `Y` are smooth on an open set `U` with `[X, Y] = 0`, then the spatial differential
of any smooth local flow `φ` of `X` pushes `Y` forward to `Y` along integral curves:
`D_x (φ t) (Y x) = Y (φ t x)`. -/
theorem flow_pushforward_commuting
    {U : Set E} {X Y : E → E} {x₀ : E} {δ r : ℝ} {φ : ℝ → E → E}
    (hU : IsOpen U) (hX : ContDiffOn ℝ ∞ X U) (hY : ContDiffOn ℝ ∞ Y U)
    (hComm : ∀ z ∈ U, lieBracket X Y z = 0)
    (hδ : 0 < δ) (_hr : 0 < r) (_hball : ball x₀ r ⊆ U)
    (hinto : ∀ {t : ℝ} {x : E}, t ∈ Ioo (-δ) δ → x ∈ ball x₀ r → φ t x ∈ U)
    (hzero : ∀ {x : E}, x ∈ ball x₀ r → φ 0 x = x)
    (hrate : ∀ {t : ℝ} {x : E}, t ∈ Ioo (-δ) δ → x ∈ ball x₀ r →
      HasDerivAt (fun s => φ s x) (X (φ t x)) t)
    (hsm : ContDiffOn ℝ ∞ (fun q : ℝ × E => φ q.1 q.2) (Ioo (-δ) δ ×ˢ ball x₀ r))
    {x : E} (hx : x ∈ ball x₀ r) :
    ∀ t ∈ Ioo (-δ) δ, fderiv ℝ (fun z => φ t z) x (Y x) = Y (φ t x) := by
  let F : ℝ × E → E := fun q => φ q.1 q.2
  let Ω : Set (ℝ × E) := Ioo (-δ) δ ×ˢ ball x₀ r
  have hΩ : IsOpen Ω := isOpen_Ioo.prod isOpen_ball
  let v : E := Y x
  let u : ℝ → E := fun t => fderiv ℝ (fun z => φ t z) x v
  let w : ℝ → E := fun t => Y (φ t x)
  let L : ℝ × E → E := fun q => fderiv ℝ X (φ q.1 x) q.2
  let ΩL : Set (ℝ × E) := Ioo (-δ) δ ×ˢ univ
  have hΩL : IsOpen ΩL := isOpen_Ioo.prod isOpen_univ
  have hφx_sm : ContDiffOn ℝ ∞ (fun t : ℝ => φ t x) (Ioo (-δ) δ) :=
    hsm.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun t ht => ⟨ht, hx⟩)
  have hDX_sm : ContDiffOn ℝ ∞ (fun t : ℝ => fderiv ℝ X (φ t x)) (Ioo (-δ) δ) := by
    have hfdX : ContDiffOn ℝ ∞ (fderiv ℝ X) U := hX.fderiv_of_isOpen hU (by simp)
    exact hfdX.comp hφx_sm (fun t ht => hinto ht hx)
  have hL_sm : ContDiffOn ℝ 1 L ΩL := by
    have hcomp : ContDiffOn ℝ ∞ (fun q : ℝ × E => fderiv ℝ X (φ q.1 x)) ΩL :=
      hDX_sm.comp contDiff_fst.contDiffOn (fun q hq => hq.1)
    exact (hcomp.clm_apply contDiff_snd.contDiffOn).of_le (by simp)
  have hu_eq : ∀ t ∈ Ioo (-δ) δ, u t = fderiv ℝ F (t, x) (0, v) := by
    intro t ht
    have hFat : ContDiffAt ℝ ∞ F (t, x) := hsm.contDiffAt (hΩ.mem_nhds ⟨ht, hx⟩)
    have hfdF : HasFDerivAt F (fderiv ℝ F (t, x)) (t, x) :=
      (hFat.differentiableAt (by simp)).hasFDerivAt
    have hcomp := hfdF.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x))
    change fderiv ℝ (F ∘ Prod.mk t) x v = fderiv ℝ F (t, x) (0, v)
    rw [hcomp.fderiv]
    simp
  have hF_dt : ∀ q ∈ Ω, fderiv ℝ F q (1, (0 : E)) = X (F q) := by
    intro q hq
    have hFat : ContDiffAt ℝ ∞ F q := hsm.contDiffAt (hΩ.mem_nhds hq)
    have hfdF : HasFDerivAt F (fderiv ℝ F q) q :=
      (hFat.differentiableAt (by simp)).hasFDerivAt
    have hcomp : HasDerivAt (fun s => F (s, q.2)) (fderiv ℝ F q (1, (0 : E))) q.1 := by
      have h1 := hfdF.comp q.1 ((hasFDerivAt_id (𝕜 := ℝ) q.1).prodMk (hasFDerivAt_const q.2 q.1))
      simpa [Function.comp_def] using h1.hasDerivAt
    exact hcomp.unique (hrate hq.1 hq.2)
  have hu_ode : ∀ t ∈ Ioo (-δ) δ, HasDerivAt u (L (t, u t)) t ∧ (t, u t) ∈ ΩL := by
    intro t ht
    refine ⟨?_, ⟨ht, mem_univ _⟩⟩
    have hFat : ContDiffAt ℝ ∞ F (t, x) := hsm.contDiffAt (hΩ.mem_nhds ⟨ht, hx⟩)
    have hfdF_at : ContDiffAt ℝ ∞ (fderiv ℝ F) (t, x) := hFat.fderiv_right (by simp)
    have hG_at : HasFDerivAt (fun q => fderiv ℝ F q (0, v))
        ((ContinuousLinearMap.apply ℝ E (0, v)).comp (fderiv ℝ (fderiv ℝ F) (t, x))) (t, x) := by
      have hfd2 : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (t, x)) (t, x) :=
        (hfdF_at.differentiableAt (by simp)).hasFDerivAt
      exact ((ContinuousLinearMap.apply ℝ E (0, v)).hasFDerivAt).comp (t, x) hfd2
    have hu_deriv1 : HasDerivAt (fun s => fderiv ℝ F (s, x) (0, v))
        (fderiv ℝ (fderiv ℝ F) (t, x) (1, (0 : E)) (0, v)) t := by
      have h1 := hG_at.comp t ((hasFDerivAt_id (𝕜 := ℝ) t).prodMk (hasFDerivAt_const x t))
      simpa [Function.comp_def] using h1.hasDerivAt
    have hu_ev : u =ᶠ[𝓝 t] (fun s => fderiv ℝ F (s, x) (0, v)) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact hu_eq s hs
    have hu_deriv2 : HasDerivAt u (fderiv ℝ (fderiv ℝ F) (t, x) (1, (0 : E)) (0, v)) t :=
      hu_deriv1.congr_of_eventuallyEq hu_ev
    have hsymm : fderiv ℝ (fderiv ℝ F) (t, x) (1, (0 : E)) (0, v) =
        fderiv ℝ (fderiv ℝ F) (t, x) (0, v) (1, (0 : E)) :=
      (hFat.isSymmSndFDerivAt (by simp)).eq (1, (0 : E)) (0, v)
    have hdt_ev : (fun q => fderiv ℝ F q (1, (0 : E))) =ᶠ[𝓝 (t, x)] (fun q => X (F q)) := by
      filter_upwards [hΩ.mem_nhds ⟨ht, hx⟩] with q hq
      exact hF_dt q hq
    have hdt_lhs : HasFDerivAt (fun q => fderiv ℝ F q (1, (0 : E)))
        ((ContinuousLinearMap.apply ℝ E (1, (0 : E))).comp (fderiv ℝ (fderiv ℝ F) (t, x))) (t, x) := by
      have hfd2 : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (t, x)) (t, x) :=
        (hfdF_at.differentiableAt (by simp)).hasFDerivAt
      exact ((ContinuousLinearMap.apply ℝ E (1, (0 : E))).hasFDerivAt).comp (t, x) hfd2
    have hdt_rhs : HasFDerivAt (fun q => X (F q))
        ((fderiv ℝ X (F (t, x))).comp (fderiv ℝ F (t, x))) (t, x) := by
      have hXat : HasFDerivAt X (fderiv ℝ X (F (t, x))) (F (t, x)) :=
        ((hX.contDiffAt (hU.mem_nhds (hinto ht hx))).differentiableAt (by simp)).hasFDerivAt
      have hFfd : HasFDerivAt F (fderiv ℝ F (t, x)) (t, x) :=
        (hFat.differentiableAt (by simp)).hasFDerivAt
      exact hXat.comp (t, x) hFfd
    have hdt_eq := (hdt_lhs.congr_of_eventuallyEq hdt_ev.symm).unique hdt_rhs
    have hval : fderiv ℝ (fderiv ℝ F) (t, x) (0, v) (1, (0 : E)) = L (t, u t) := by
      have h1 := DFunLike.congr_fun hdt_eq (0, v)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] at h1
      rw [h1, ← hu_eq t ht]
    rw [hsymm, hval] at hu_deriv2
    exact hu_deriv2
  have hw_ode : ∀ t ∈ Ioo (-δ) δ, HasDerivAt w (L (t, w t)) t ∧ (t, w t) ∈ ΩL := by
    intro t ht
    refine ⟨?_, ⟨ht, mem_univ _⟩⟩
    have hYat : HasFDerivAt Y (fderiv ℝ Y (φ t x)) (φ t x) :=
      ((hY.contDiffAt (hU.mem_nhds (hinto ht hx))).differentiableAt (by simp)).hasFDerivAt
    have h1 : HasDerivAt w (fderiv ℝ Y (φ t x) (X (φ t x))) t :=
      hYat.comp_hasDerivAt t (hrate ht hx)
    have hc : fderiv ℝ Y (φ t x) (X (φ t x)) = fderiv ℝ X (φ t x) (Y (φ t x)) :=
      sub_eq_zero.mp (hComm (φ t x) (hinto ht hx))
    simpa [L, w, hc] using h1
  have hinit : u 0 = w 0 := by
    have h0_ev : (fun z => φ 0 z) =ᶠ[𝓝 x] id := by
      filter_upwards [isOpen_ball.mem_nhds hx] with z hz
      exact hzero hz
    have hfd0 : HasFDerivAt (fun z => φ 0 z) (ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id (𝕜 := ℝ) x).congr_of_eventuallyEq h0_ev
    simp [u, w, v, hfd0.fderiv, hzero hx]
  exact eqOn_of_hasDerivAt_Ioo hΩL hL_sm ⟨neg_lt_zero.mpr hδ, hδ⟩ hu_ode hw_ode hinit

omit [CompleteSpace E] in
/-- Local flows of two smooth vector fields with vanishing Lie bracket `[X, Y] = 0` commute
on a sufficiently small time-and-space box around `x₀`. -/
theorem flows_commute_of_lieBracket_zero
    {U : Set E} {X Y : E → E} {x₀ : E}
    {δX rX δY rY : ℝ} {φX φY : ℝ → E → E}
    (hU : IsOpen U) (hX : ContDiffOn ℝ ∞ X U) (hY : ContDiffOn ℝ ∞ Y U)
    (hComm : ∀ z ∈ U, lieBracket X Y z = 0)
    (hδX : 0 < δX) (hrX : 0 < rX) (hballX : ball x₀ rX ⊆ U)
    (hintoX : ∀ {t : ℝ} {x : E}, t ∈ Ioo (-δX) δX → x ∈ ball x₀ rX → φX t x ∈ U)
    (hzeroX : ∀ {x : E}, x ∈ ball x₀ rX → φX 0 x = x)
    (hrateX : ∀ {t : ℝ} {x : E}, t ∈ Ioo (-δX) δX → x ∈ ball x₀ rX →
      HasDerivAt (fun s => φX s x) (X (φX t x)) t)
    (hsmX : ContDiffOn ℝ ∞ (fun q : ℝ × E => φX q.1 q.2) (Ioo (-δX) δX ×ˢ ball x₀ rX))
    (hδY : 0 < δY) (hrY : 0 < rY) (_hballY : ball x₀ rY ⊆ U)
    (hintoY : ∀ {t : ℝ} {x : E}, t ∈ Ioo (-δY) δY → x ∈ ball x₀ rY → φY t x ∈ U)
    (hzeroY : ∀ {x : E}, x ∈ ball x₀ rY → φY 0 x = x)
    (hrateY : ∀ {t : ℝ} {x : E}, t ∈ Ioo (-δY) δY → x ∈ ball x₀ rY →
      HasDerivAt (fun s => φY s x) (Y (φY t x)) t)
    (hsmY : ContDiffOn ℝ ∞ (fun q : ℝ × E => φY q.1 q.2) (Ioo (-δY) δY ×ˢ ball x₀ rY)) :
    ∃ δ r : ℝ, 0 < δ ∧ 0 < r ∧ δ ≤ δX ∧ δ ≤ δY ∧ r ≤ rX ∧ r ≤ rY ∧
      ∀ {s t : ℝ} {x : E}, s ∈ Ioo (-δ) δ → t ∈ Ioo (-δ) δ → x ∈ ball x₀ r →
        φX s (φY t x) = φY t (φX s x) := by
  have hcontX : ContinuousAt (fun q : ℝ × E => φX q.1 q.2) (0, x₀) :=
    hsmX.continuousOn.continuousAt
      ((isOpen_Ioo.prod isOpen_ball).mem_nhds ⟨⟨neg_lt_zero.mpr hδX, hδX⟩, mem_ball_self hrX⟩)
  have hcontY : ContinuousAt (fun q : ℝ × E => φY q.1 q.2) (0, x₀) :=
    hsmY.continuousOn.continuousAt
      ((isOpen_Ioo.prod isOpen_ball).mem_nhds ⟨⟨neg_lt_zero.mpr hδY, hδY⟩, mem_ball_self hrY⟩)
  have hpreX : (fun q : ℝ × E => φX q.1 q.2) ⁻¹' ball x₀ rY ∈ 𝓝 (0, x₀) := by
    apply hcontX.preimage_mem_nhds
    simpa [hzeroX (mem_ball_self hrX)] using isOpen_ball.mem_nhds (mem_ball_self hrY)
  have hpreY : (fun q : ℝ × E => φY q.1 q.2) ⁻¹' ball x₀ rX ∈ 𝓝 (0, x₀) := by
    apply hcontY.preimage_mem_nhds
    simpa [hzeroY (mem_ball_self hrY)] using isOpen_ball.mem_nhds (mem_ball_self hrX)
  obtain ⟨ρ, hρpos, hρsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hpreX hpreY)
  let δ : ℝ := min (min δX δY) ρ
  let r : ℝ := min (min rX rY) ρ
  have hδpos : 0 < δ := lt_min (lt_min hδX hδY) hρpos
  have hrpos : 0 < r := lt_min (lt_min hrX hrY) hρpos
  have hδX_le : δ ≤ δX := (min_le_left _ _).trans (min_le_left _ _)
  have hδY_le : δ ≤ δY := (min_le_left _ _).trans (min_le_right _ _)
  have hrX_le : r ≤ rX := (min_le_left _ _).trans (min_le_left _ _)
  have hrY_le : r ≤ rY := (min_le_left _ _).trans (min_le_right _ _)
  have hδρ : δ ≤ ρ := min_le_right _ _
  have hrρ : r ≤ ρ := min_le_right _ _
  refine ⟨δ, r, hδpos, hrpos, hδX_le, hδY_le, hrX_le, hrY_le, ?_⟩
  intro s t x hs ht hx
  have hsX : s ∈ Ioo (-δX) δX := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hxX : x ∈ ball x₀ rX := ball_subset_ball hrX_le hx
  have hxY : x ∈ ball x₀ rY := ball_subset_ball hrY_le hx
  have hmem_ball : ∀ τ ∈ Ioo (-δ) δ, (τ, x) ∈ ball (0, x₀) ρ := by
    intro τ hτ
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨?_, (mem_ball.mp hx).trans_le hrρ⟩
    change dist τ 0 < ρ
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hφX_in_Y : φX s x ∈ ball x₀ rY := (hρsub (hmem_ball s hs)).1
  have hφY_in_X : ∀ τ ∈ Ioo (-δ) δ, φY τ x ∈ ball x₀ rX := fun τ hτ => (hρsub (hmem_ball τ hτ)).2
  let f : ℝ → E := fun τ => φX s (φY τ x)
  let g : ℝ → E := fun τ => φY τ (φX s x)
  let vY : ℝ × E → E := fun q => Y q.2
  let ΩY : Set (ℝ × E) := univ ×ˢ U
  have hΩY : IsOpen ΩY := isOpen_univ.prod hU
  have hvY : ContDiffOn ℝ 1 vY ΩY :=
    (hY.comp contDiff_snd.contDiffOn (fun q hq => hq.2)).of_le (by simp)
  have hf_ode : ∀ τ ∈ Ioo (-δ) δ, HasDerivAt f (vY (τ, f τ)) τ ∧ (τ, f τ) ∈ ΩY := by
    intro τ hτ
    have hτY : τ ∈ Ioo (-δY) δY := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hmemX : φY τ x ∈ ball x₀ rX := hφY_in_X τ hτ
    refine ⟨?_, ⟨mem_univ _, hintoX hsX hmemX⟩⟩
    have hφX_at : ContDiffAt ℝ ∞ (fun z => φX s z) (φY τ x) :=
      (hsmX.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun z hz => ⟨hsX, hz⟩)).contDiffAt (isOpen_ball.mem_nhds hmemX)
    have hfd : HasFDerivAt (fun z => φX s z) (fderiv ℝ (fun z => φX s z) (φY τ x)) (φY τ x) :=
      (hφX_at.differentiableAt (by simp)).hasFDerivAt
    have hcomp := hfd.comp_hasDerivAt τ (hrateY hτY hxY)
    have hpush := flow_pushforward_commuting hU hX hY hComm hδX hrX hballX hintoX hzeroX
      hrateX hsmX hmemX s hsX
    change HasDerivAt ((fun z => φX s z) ∘ fun τ => φY τ x) (Y (φX s (φY τ x))) τ
    rwa [hpush] at hcomp
  have hg_ode : ∀ τ ∈ Ioo (-δ) δ, HasDerivAt g (vY (τ, g τ)) τ ∧ (τ, g τ) ∈ ΩY := by
    intro τ hτ
    have hτY : τ ∈ Ioo (-δY) δY := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    exact ⟨hrateY hτY hφX_in_Y, ⟨mem_univ _, hintoY hτY hφX_in_Y⟩⟩
  have hinit : f 0 = g 0 := by
    simp [f, g, hzeroY hxY, hzeroY hφX_in_Y]
  exact eqOn_of_hasDerivAt_Ioo hΩY hvY ⟨neg_lt_zero.mpr hδpos, hδpos⟩ hf_ode hg_ode hinit ht

/-- **Manifold-level commuting local flows**: for two smooth vector fields `X, Y` on a smooth
manifold `M` (`ChartedSpace E M`, `IsManifold 𝓘(ℝ, E) ∞ M`) whose coordinate velocities in
`chartAt E p` have vanishing Lie bracket on `chartAt E p.target`, any two `ManifoldFlow.LocalFlowAt`
local flows of `X` and `Y` around `p` commute on an open `(-δ, δ) × (-δ, δ) × W` neighborhood
of `(0, 0, p)`. -/
theorem manifold_flows_commute_of_chart_lieBracket_zero
    {M : Type*} [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M]
    {X Y : PseudoRiemannianMetric.TangentField 𝓘(ℝ, E) M} {p : M}
    (hX : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent ∞ (fun q => Bundle.TotalSpace.mk' E q (X q)))
    (hY : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E)).tangent ∞ (fun q => Bundle.TotalSpace.mk' E q (Y q)))
    (FX : LocalFlowAt X p) (FY : LocalFlowAt Y p)
    (hComm : ∀ y ∈ (chartAt E p).target,
      lieBracket
        (fun z => AtlasConnection.coordinateVelocity (chartAt E p) X ((chartAt E p).symm z))
        (fun z => AtlasConnection.coordinateVelocity (chartAt E p) Y ((chartAt E p).symm z))
        y = 0) :
    ∃ (δ : ℝ) (W : Set M), 0 < δ ∧ IsOpen W ∧ p ∈ W ∧
      ∀ {s t : ℝ} {q : M}, s ∈ Ioo (-δ) δ → t ∈ Ioo (-δ) δ → q ∈ W →
        FX.flow s (FY.flow t q) = FY.flow t (FX.flow s q) := by
  let c := chartAt E p
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hp : p ∈ c.source := mem_chart_source E p
  let VX : E → E := fun y => AtlasConnection.coordinateVelocity c X (c.symm y)
  let VY : E → E := fun y => AtlasConnection.coordinateVelocity c Y (c.symm y)
  have hVX : ContDiffOn ℝ ∞ VX c.target := by
    intro y hy
    have hv := AtlasConnection.coordinateVelocity_smooth c hc (c.map_target hy) X hX.contMDiffAt
    exact ((hv.comp y (contMDiffAt_symm_of_mem_maximalAtlas hc hy)).contDiffAt).contDiffWithinAt
  have hVY : ContDiffOn ℝ ∞ VY c.target := by
    intro y hy
    have hv := AtlasConnection.coordinateVelocity_smooth c hc (c.map_target hy) Y hY.contMDiffAt
    exact ((hv.comp y (contMDiffAt_symm_of_mem_maximalAtlas hc hy)).contDiffAt).contDiffWithinAt
  have hFX_cont : ContinuousAt (fun z : ℝ × M => FX.flow z.1 z.2) (0, p) :=
    FX.smooth.continuousOn.continuousAt
      ((isOpen_Ioo.prod FX.open_neighborhood).mem_nhds
        ⟨⟨neg_lt_zero.mpr FX.radius_pos, FX.radius_pos⟩, FX.point_mem⟩)
  have hFY_cont : ContinuousAt (fun z : ℝ × M => FY.flow z.1 z.2) (0, p) :=
    FY.smooth.continuousOn.continuousAt
      ((isOpen_Ioo.prod FY.open_neighborhood).mem_nhds
        ⟨⟨neg_lt_zero.mpr FY.radius_pos, FY.radius_pos⟩, FY.point_mem⟩)
  have hFX_src : (fun z : ℝ × M => FX.flow z.1 z.2) ⁻¹' c.source ∈ 𝓝 (0, p) := by
    apply hFX_cont.preimage_mem_nhds
    simpa [FX.zero p FX.point_mem] using c.open_source.mem_nhds hp
  have hFY_src : (fun z : ℝ × M => FY.flow z.1 z.2) ⁻¹' c.source ∈ 𝓝 (0, p) := by
    apply hFY_cont.preimage_mem_nhds
    simpa [FY.zero p FY.point_mem] using c.open_source.mem_nhds hp
  have hFX_box : (Ioo (-FX.radius) FX.radius ×ˢ (FX.neighborhood ∩ c.source)) ∈ 𝓝 (0, p) :=
    (isOpen_Ioo.prod (FX.open_neighborhood.inter c.open_source)).mem_nhds
      ⟨⟨neg_lt_zero.mpr FX.radius_pos, FX.radius_pos⟩, ⟨FX.point_mem, hp⟩⟩
  have hFY_box : (Ioo (-FY.radius) FY.radius ×ˢ (FY.neighborhood ∩ c.source)) ∈ 𝓝 (0, p) :=
    (isOpen_Ioo.prod (FY.open_neighborhood.inter c.open_source)).mem_nhds
      ⟨⟨neg_lt_zero.mpr FY.radius_pos, FY.radius_pos⟩, ⟨FY.point_mem, hp⟩⟩
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hFX_src hFY_src hFX_box hFY_box
  obtain ⟨TX1, hTX1, MX1, hMX1, hsubX1⟩ := hFX_src
  obtain ⟨TY1, hTY1, MY1, hMY1, hsubY1⟩ := hFY_src
  obtain ⟨TX2, hTX2, MX2, hMX2, hsubX2⟩ := hFX_box
  obtain ⟨TY2, hTY2, MY2, hMY2, hsubY2⟩ := hFY_box
  obtain ⟨δ₁, hδ₁, hδ₁sub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (inter_mem hTX1 hTX2) (inter_mem hTY1 hTY2))
  have hMnhds : MX1 ∩ MX2 ∩ (MY1 ∩ MY2) ∈ 𝓝 p :=
    inter_mem (inter_mem hMX1 hMX2) (inter_mem hMY1 hMY2)
  have hpreM : c.symm ⁻¹' (MX1 ∩ MX2 ∩ (MY1 ∩ MY2)) ∩ c.target ∈ 𝓝 (c p) := by
    refine inter_mem ?_ (c.open_target.mem_nhds (c.map_source hp))
    have hcont : ContinuousAt c.symm (c p) :=
      c.continuousOn_invFun.continuousAt (c.open_target.mem_nhds (c.map_source hp))
    apply hcont.preimage_mem_nhds
    simpa [c.left_inv hp] using hMnhds
  obtain ⟨r₁, hr₁, hr₁sub⟩ := Metric.mem_nhds_iff.mp hpreM
  let ΦX : ℝ → E → E := fun t y => c (FX.flow t (c.symm y))
  let ΦY : ℝ → E → E := fun t y => c (FY.flow t (c.symm y))
  have hmem_Ioo_ball : ∀ {t : ℝ}, t ∈ Ioo (-δ₁) δ₁ → t ∈ ball (0 : ℝ) δ₁ := fun ht => by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact ht
  have hXsrc_of : ∀ {t : ℝ} {y : E}, t ∈ Ioo (-δ₁) δ₁ → y ∈ ball (c p) r₁ →
      FX.flow t (c.symm y) ∈ c.source := fun {t y} ht hy =>
    hsubX1 (show (t, c.symm y) ∈ TX1 ×ˢ MX1 from
      ⟨(hδ₁sub (hmem_Ioo_ball ht)).1.1, (hr₁sub hy).1.1.1⟩)
  have hYsrc_of : ∀ {t : ℝ} {y : E}, t ∈ Ioo (-δ₁) δ₁ → y ∈ ball (c p) r₁ →
      FY.flow t (c.symm y) ∈ c.source := fun {t y} ht hy =>
    hsubY1 (show (t, c.symm y) ∈ TY1 ×ˢ MY1 from
      ⟨(hδ₁sub (hmem_Ioo_ball ht)).2.1, (hr₁sub hy).1.2.1⟩)
  have hXbox_of : ∀ {t : ℝ} {y : E}, t ∈ Ioo (-δ₁) δ₁ → y ∈ ball (c p) r₁ →
      t ∈ Ioo (-FX.radius) FX.radius ∧ c.symm y ∈ FX.neighborhood ∩ c.source := fun {t y} ht hy =>
    hsubX2 (show (t, c.symm y) ∈ TX2 ×ˢ MX2 from
      ⟨(hδ₁sub (hmem_Ioo_ball ht)).1.2, (hr₁sub hy).1.1.2⟩)
  have hYbox_of : ∀ {t : ℝ} {y : E}, t ∈ Ioo (-δ₁) δ₁ → y ∈ ball (c p) r₁ →
      t ∈ Ioo (-FY.radius) FY.radius ∧ c.symm y ∈ FY.neighborhood ∩ c.source := fun {t y} ht hy =>
    hsubY2 (show (t, c.symm y) ∈ TY2 ×ˢ MY2 from
      ⟨(hδ₁sub (hmem_Ioo_ball ht)).2.2, (hr₁sub hy).1.2.2⟩)
  have hΦX_into : ∀ {t : ℝ} {y : E}, t ∈ Ioo (-δ₁) δ₁ → y ∈ ball (c p) r₁ → ΦX t y ∈ c.target :=
    fun ht hy => c.map_source (hXsrc_of ht hy)
  have hΦY_into : ∀ {t : ℝ} {y : E}, t ∈ Ioo (-δ₁) δ₁ → y ∈ ball (c p) r₁ → ΦY t y ∈ c.target :=
    fun ht hy => c.map_source (hYsrc_of ht hy)
  have hΦX_zero : ∀ {y : E}, y ∈ ball (c p) r₁ → ΦX 0 y = y := by
    intro y hy
    have h2 := hXbox_of ⟨neg_lt_zero.mpr hδ₁, hδ₁⟩ hy
    simp only [ΦX, FX.zero _ h2.2.1, c.right_inv (hr₁sub hy).2]
  have hΦY_zero : ∀ {y : E}, y ∈ ball (c p) r₁ → ΦY 0 y = y := by
    intro y hy
    have h2 := hYbox_of ⟨neg_lt_zero.mpr hδ₁, hδ₁⟩ hy
    simp only [ΦY, FY.zero _ h2.2.1, c.right_inv (hr₁sub hy).2]
  have hΦX_rate : ∀ {t : ℝ} {y : E}, t ∈ Ioo (-δ₁) δ₁ → y ∈ ball (c p) r₁ →
      HasDerivAt (fun s => ΦX s y) (VX (ΦX t y)) t := by
    intro t y ht hy
    have h1 := hXsrc_of ht hy
    have h2 := hXbox_of ht hy
    have hγ_sm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun s => FX.flow s (c.symm y)) t := by
      have hpair : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞ (fun s => (s, c.symm y)) t :=
        contMDiffAt_id.prodMk contMDiffAt_const
      exact (FX.smooth.contMDiffAt
        ((isOpen_Ioo.prod FX.open_neighborhood).mem_nhds ⟨h2.1, h2.2.1⟩)).comp t hpair
    have hcd := chart_curve_hasDerivAt (contMDiffAt_of_mem_maximalAtlas hc h1) hγ_sm
    have hint := FX.integral (c.symm y) h2.2.1 t h2.1
    have hvel : curveVelocity (I := 𝓘(ℝ, E)) (fun s => FX.flow s (c.symm y)) t =
        X (FX.flow t (c.symm y)) := by
      have hdm : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s => FX.flow s (c.symm y)) t
          ((ContinuousLinearMap.id ℝ ℝ).smulRight (X (FX.flow t (c.symm y)))) :=
        hint.hasMFDerivAt (isOpen_Ioo.mem_nhds h2.1)
      change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s => FX.flow s (c.symm y)) t (1 : ℝ) = _
      rw [hdm.mfderiv]
      rw [ContinuousLinearMap.smulRight_apply]
      exact one_smul ℝ _
    have hderiv_val : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (FX.flow t (c.symm y))
        (curveVelocity (I := 𝓘(ℝ, E)) (fun s => FX.flow s (c.symm y)) t) = VX (ΦX t y) := by
      rw [hvel]
      change mvfderiv 𝓘(ℝ, E) c (FX.flow t (c.symm y)) (X (FX.flow t (c.symm y))) =
        mvfderiv 𝓘(ℝ, E) c (c.symm (c (FX.flow t (c.symm y))))
          (X (c.symm (c (FX.flow t (c.symm y)))))
      rw [c.left_inv h1]
    rw [hderiv_val] at hcd
    exact hcd
  have hΦY_rate : ∀ {t : ℝ} {y : E}, t ∈ Ioo (-δ₁) δ₁ → y ∈ ball (c p) r₁ →
      HasDerivAt (fun s => ΦY s y) (VY (ΦY t y)) t := by
    intro t y ht hy
    have h1 := hYsrc_of ht hy
    have h2 := hYbox_of ht hy
    have hγ_sm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun s => FY.flow s (c.symm y)) t := by
      have hpair : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞ (fun s => (s, c.symm y)) t :=
        contMDiffAt_id.prodMk contMDiffAt_const
      exact (FY.smooth.contMDiffAt
        ((isOpen_Ioo.prod FY.open_neighborhood).mem_nhds ⟨h2.1, h2.2.1⟩)).comp t hpair
    have hcd := chart_curve_hasDerivAt (contMDiffAt_of_mem_maximalAtlas hc h1) hγ_sm
    have hint := FY.integral (c.symm y) h2.2.1 t h2.1
    have hvel : curveVelocity (I := 𝓘(ℝ, E)) (fun s => FY.flow s (c.symm y)) t =
        Y (FY.flow t (c.symm y)) := by
      have hdm : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s => FY.flow s (c.symm y)) t
          ((ContinuousLinearMap.id ℝ ℝ).smulRight (Y (FY.flow t (c.symm y)))) :=
        hint.hasMFDerivAt (isOpen_Ioo.mem_nhds h2.1)
      change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s => FY.flow s (c.symm y)) t (1 : ℝ) = _
      rw [hdm.mfderiv]
      rw [ContinuousLinearMap.smulRight_apply]
      exact one_smul ℝ _
    have hderiv_val : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (FY.flow t (c.symm y))
        (curveVelocity (I := 𝓘(ℝ, E)) (fun s => FY.flow s (c.symm y)) t) = VY (ΦY t y) := by
      rw [hvel]
      change mvfderiv 𝓘(ℝ, E) c (FY.flow t (c.symm y)) (Y (FY.flow t (c.symm y))) =
        mvfderiv 𝓘(ℝ, E) c (c.symm (c (FY.flow t (c.symm y))))
          (Y (c.symm (c (FY.flow t (c.symm y)))))
      rw [c.left_inv h1]
    rw [hderiv_val] at hcd
    exact hcd
  have hΦX_sm : ContDiffOn ℝ ∞ (fun q : ℝ × E => ΦX q.1 q.2) (Ioo (-δ₁) δ₁ ×ˢ ball (c p) r₁) := by
    intro q hq
    have h1 := hXsrc_of hq.1 hq.2
    have h2 := hXbox_of hq.1 hq.2
    have hmap : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
        (fun z : ℝ × E => (z.1, c.symm z.2)) q :=
      contMDiffAt_fst.prodMk
        ((contMDiffAt_symm_of_mem_maximalAtlas hc (hr₁sub hq.2).2).comp q contMDiffAt_snd)
    have hfl := (FX.smooth.contMDiffAt
      ((isOpen_Ioo.prod FX.open_neighborhood).mem_nhds ⟨h2.1, h2.2.1⟩)).comp q hmap
    have htot := (contMDiffAt_of_mem_maximalAtlas hc h1).comp q hfl
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at htot
    exact htot.contDiffAt.contDiffWithinAt
  have hΦY_sm : ContDiffOn ℝ ∞ (fun q : ℝ × E => ΦY q.1 q.2) (Ioo (-δ₁) δ₁ ×ˢ ball (c p) r₁) := by
    intro q hq
    have h1 := hYsrc_of hq.1 hq.2
    have h2 := hYbox_of hq.1 hq.2
    have hmap : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
        (fun z : ℝ × E => (z.1, c.symm z.2)) q :=
      contMDiffAt_fst.prodMk
        ((contMDiffAt_symm_of_mem_maximalAtlas hc (hr₁sub hq.2).2).comp q contMDiffAt_snd)
    have hfl := (FY.smooth.contMDiffAt
      ((isOpen_Ioo.prod FY.open_neighborhood).mem_nhds ⟨h2.1, h2.2.1⟩)).comp q hmap
    have htot := (contMDiffAt_of_mem_maximalAtlas hc h1).comp q hfl
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at htot
    exact htot.contDiffAt.contDiffWithinAt
  obtain ⟨δ₂, r₂, hδ₂, hr₂, hδ₂le, _, hr₂le, _, hcomm_chart⟩ :=
    flows_commute_of_lieBracket_zero c.open_target hVX hVY hComm
      hδ₁ hr₁ (fun y hy => (hr₁sub hy).2) hΦX_into hΦX_zero hΦX_rate hΦX_sm
      hδ₁ hr₁ (fun y hy => (hr₁sub hy).2) hΦY_into hΦY_zero hΦY_rate hΦY_sm
  have hcontΦX : ContinuousAt (fun q : ℝ × E => ΦX q.1 q.2) (0, c p) :=
    hΦX_sm.continuousOn.continuousAt
      ((isOpen_Ioo.prod isOpen_ball).mem_nhds ⟨⟨neg_lt_zero.mpr hδ₁, hδ₁⟩, mem_ball_self hr₁⟩)
  have hcontΦY : ContinuousAt (fun q : ℝ × E => ΦY q.1 q.2) (0, c p) :=
    hΦY_sm.continuousOn.continuousAt
      ((isOpen_Ioo.prod isOpen_ball).mem_nhds ⟨⟨neg_lt_zero.mpr hδ₁, hδ₁⟩, mem_ball_self hr₁⟩)
  have hpreΦX : (fun q : ℝ × E => ΦX q.1 q.2) ⁻¹' ball (c p) r₁ ∈ 𝓝 (0, c p) := by
    apply hcontΦX.preimage_mem_nhds
    simpa [hΦX_zero (mem_ball_self hr₁)] using isOpen_ball.mem_nhds (mem_ball_self hr₁)
  have hpreΦY : (fun q : ℝ × E => ΦY q.1 q.2) ⁻¹' ball (c p) r₁ ∈ 𝓝 (0, c p) := by
    apply hcontΦY.preimage_mem_nhds
    simpa [hΦY_zero (mem_ball_self hr₁)] using isOpen_ball.mem_nhds (mem_ball_self hr₁)
  obtain ⟨ρ, hρpos, hρsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hpreΦX hpreΦY)
  let δ : ℝ := min δ₂ ρ
  let r : ℝ := min r₂ ρ
  have hδpos : 0 < δ := lt_min hδ₂ hρpos
  have hrpos : 0 < r := lt_min hr₂ hρpos
  let W : Set M := c.source ∩ c ⁻¹' ball (c p) r
  have hWo : IsOpen W := c.continuousOn_toFun.isOpen_inter_preimage c.open_source isOpen_ball
  have hpW : p ∈ W := ⟨hp, mem_ball_self hrpos⟩
  refine ⟨δ, W, hδpos, hWo, hpW, ?_⟩
  intro s t q hs ht hq
  have hs₂ : s ∈ Ioo (-δ₂) δ₂ := ⟨by linarith [hs.1, min_le_left δ₂ ρ], by linarith [hs.2, min_le_left δ₂ ρ]⟩
  have ht₂ : t ∈ Ioo (-δ₂) δ₂ := ⟨by linarith [ht.1, min_le_left δ₂ ρ], by linarith [ht.2, min_le_left δ₂ ρ]⟩
  have hs₁ : s ∈ Ioo (-δ₁) δ₁ := ⟨by linarith [hs₂.1], by linarith [hs₂.2]⟩
  have ht₁ : t ∈ Ioo (-δ₁) δ₁ := ⟨by linarith [ht₂.1], by linarith [ht₂.2]⟩
  have hcq_r₂ : c q ∈ ball (c p) r₂ := ball_subset_ball (min_le_left _ _) hq.2
  have hcq_r₁ : c q ∈ ball (c p) r₁ := ball_subset_ball hr₂le hcq_r₂
  have hmem_ρ : ∀ τ ∈ Ioo (-δ) δ, (τ, c q) ∈ ball (0, c p) ρ := by
    intro τ hτ
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨?_, (mem_ball.mp hq.2).trans_le (min_le_right _ _)⟩
    change dist τ 0 < ρ
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [hτ.1, min_le_right δ₂ ρ], by linarith [hτ.2, min_le_right δ₂ ρ]⟩
  have hΦX_in : ΦX s (c q) ∈ ball (c p) r₁ := (hρsub (hmem_ρ s hs)).1
  have hΦY_in : ΦY t (c q) ∈ ball (c p) r₁ := (hρsub (hmem_ρ t ht)).2
  have hFXq_src : FX.flow s q ∈ c.source := by
    have := hXsrc_of hs₁ hcq_r₁
    rwa [c.left_inv hq.1] at this
  have hFYq_src : FY.flow t q ∈ c.source := by
    have := hYsrc_of ht₁ hcq_r₁
    rwa [c.left_inv hq.1] at this
  have hLHS_src : FX.flow s (FY.flow t q) ∈ c.source := by
    have h1 := hXsrc_of hs₁ hΦY_in
    have heq : c.symm (ΦY t (c q)) = FY.flow t q := by
      simp only [ΦY, c.left_inv hq.1, c.left_inv hFYq_src]
    rwa [heq] at h1
  have hRHS_src : FY.flow t (FX.flow s q) ∈ c.source := by
    have h1 := hYsrc_of ht₁ hΦX_in
    have heq : c.symm (ΦX s (c q)) = FX.flow s q := by
      simp only [ΦX, c.left_inv hq.1, c.left_inv hFXq_src]
    rwa [heq] at h1
  have hchart_eq : c (FX.flow s (FY.flow t q)) = c (FY.flow t (FX.flow s q)) := by
    have hc_eq := hcomm_chart hs₂ ht₂ hcq_r₂
    have hL : ΦX s (ΦY t (c q)) = c (FX.flow s (FY.flow t q)) := by
      simp only [ΦX, ΦY, c.left_inv hq.1, c.left_inv hFYq_src]
    have hR : ΦY t (ΦX s (c q)) = c (FY.flow t (FX.flow s q)) := by
      simp only [ΦX, ΦY, c.left_inv hq.1, c.left_inv hFXq_src]
    rwa [hL, hR] at hc_eq
  calc FX.flow s (FY.flow t q) = c.symm (c (FX.flow s (FY.flow t q))) := (c.left_inv hLHS_src).symm
    _ = c.symm (c (FY.flow t (FX.flow s q))) := by rw [hchart_eq]
    _ = FY.flow t (FX.flow s q) := c.left_inv hRHS_src

end CommutingFlows

/-! ## 2. Simultaneous flow-box rectification of `k` pairwise commuting vector fields -/

section SimultaneousRectification

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Product box `(-δ, δ)^k` inside `Fin k → ℝ`. -/
def timeBox (k : ℕ) (δ : ℝ) : Set (Fin k → ℝ) :=
  {t | ∀ j : Fin k, t j ∈ Ioo (-δ) δ}

theorem isOpen_timeBox (k : ℕ) (δ : ℝ) : IsOpen (timeBox k δ) := by
  have heq : timeBox k δ = Set.pi Set.univ (fun _ : Fin k => Ioo (-δ) δ) := by
    ext t; simp [timeBox]
  rw [heq]
  exact isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo

theorem zero_mem_timeBox (k : ℕ) {δ : ℝ} (hδ : 0 < δ) : (0 : Fin k → ℝ) ∈ timeBox k δ :=
  fun _ => ⟨neg_lt_zero.mpr hδ, hδ⟩

/-- Induction on `k`: any `k` smooth pairwise commuting vector fields `X : Fin k → E → E` on an
open set `U ∋ x₀` generate a joint smooth multiparameter flow `Φ : (Fin k → ℝ) → E → E` on
`timeBox k δ ×ˢ ball x₀ r` with `Φ 0 x = x` and `∂Φ/∂t_j = X j (Φ t x)` for all `j : Fin k`. -/
theorem exists_commuting_flow_map :
    ∀ (k : ℕ) {U : Set E} {X : Fin k → E → E} {x₀ : E},
      IsOpen U → (∀ j, ContDiffOn ℝ ∞ (X j) U) →
      (∀ i j, ∀ z ∈ U, lieBracket (X i) (X j) z = 0) → x₀ ∈ U →
      ∃ (Φ : (Fin k → ℝ) → E → E) (δ r : ℝ),
        0 < δ ∧ 0 < r ∧ ball x₀ r ⊆ U ∧
        (∀ {t : Fin k → ℝ} {x : E}, t ∈ timeBox k δ → x ∈ ball x₀ r → Φ t x ∈ U) ∧
        (∀ {x : E}, x ∈ ball x₀ r → Φ 0 x = x) ∧
        (∀ {t : Fin k → ℝ} {x : E}, t ∈ timeBox k δ → x ∈ ball x₀ r → ∀ j : Fin k,
          HasDerivAt (fun s => Φ (Function.update t j s) x) (X j (Φ t x)) (t j)) ∧
        ContDiffOn ℝ ∞ (fun q : (Fin k → ℝ) × E => Φ q.1 q.2) (timeBox k δ ×ˢ ball x₀ r)
  | 0, U, X, x₀, hU, _, _, hx₀ => by
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
      refine ⟨fun _ x => x, 1, r, zero_lt_one, hr, hball,
        fun _ hx => hball hx, fun _ => rfl, fun _ _ j => Fin.elim0 j,
        contDiff_snd.contDiffOn⟩
  | n + 1, U, X, x₀, hU, hX, hComm, hx₀ => by
      obtain ⟨φ₀, δ₀, r₀, hδ₀, hr₀, hball₀, hinto₀, hzero₀, hrate₀, _, _, hsm₀⟩ :=
        exists_autonomous_smooth_flow (n := ∞) (by simp) le_rfl hU (hX 0) hx₀
      have hX_tail : ∀ j : Fin n, ContDiffOn ℝ ∞ (X j.succ) (ball x₀ r₀) :=
        fun j => (hX j.succ).mono hball₀
      have hComm_tail : ∀ i j : Fin n, ∀ z ∈ ball x₀ r₀,
          lieBracket (X i.succ) (X j.succ) z = 0 :=
        fun i j z hz => hComm i.succ j.succ z (hball₀ hz)
      obtain ⟨Φt, δ₁, r₁, hδ₁, hr₁, hball₁, hinto₁, hzero₁, hrate₁, hsm₁⟩ :=
        exists_commuting_flow_map n isOpen_ball hX_tail hComm_tail (mem_ball_self hr₀)
      let δ : ℝ := min δ₀ δ₁
      have hδpos : 0 < δ := lt_min hδ₀ hδ₁
      let Φ : (Fin (n + 1) → ℝ) → E → E := fun t x => φ₀ (t 0) (Φt (fun j => t j.succ) x)
      have ht_split : ∀ {t : Fin (n + 1) → ℝ}, t ∈ timeBox (n + 1) δ →
          t 0 ∈ Ioo (-δ₀) δ₀ ∧ (fun j : Fin n => t j.succ) ∈ timeBox n δ₁ := by
        intro t ht
        refine ⟨⟨by linarith [(ht 0).1, min_le_left δ₀ δ₁],
                 by linarith [(ht 0).2, min_le_left δ₀ δ₁]⟩,
                fun j => ⟨by linarith [(ht j.succ).1, min_le_right δ₀ δ₁],
                          by linarith [(ht j.succ).2, min_le_right δ₀ δ₁]⟩⟩
      refine ⟨Φ, δ, r₁, hδpos, hr₁, hball₁.trans hball₀, ?_, ?_, ?_, ?_⟩
      · intro t x ht hx
        obtain ⟨ht0, htt⟩ := ht_split ht
        exact hinto₀ ht0 (hinto₁ htt hx)
      · intro x hx
        simp only [Φ, Pi.zero_apply]
        have htail0 : Φt (fun _ => (0 : ℝ)) x = x := hzero₁ hx
        rw [htail0]
        exact hzero₀ (hball₁ hx)
      · intro t x ht hx j
        obtain ⟨ht0, htt⟩ := ht_split ht
        refine Fin.cases ?_ ?_ j
        · have heq : (fun s => Φ (Function.update t 0 s) x) =
              (fun s => φ₀ s (Φt (fun i => t i.succ) x)) := by
            funext s
            simp [Φ]
          rw [heq]
          exact hrate₀ ht0 (hinto₁ htt hx)
        · intro i
          have heq : (fun s => Φ (Function.update t i.succ s) x) =
              (fun s => φ₀ (t 0) (Φt (Function.update (fun m => t m.succ) i s) x)) := by
            funext s
            simp only [Φ]
            rw [Function.update_of_ne (Fin.succ_ne_zero i).symm]
            congr 2
            funext m
            by_cases hmi : m = i
            · subst hmi; simp
            · have hne : m.succ ≠ i.succ := fun h => hmi (Fin.succ_injective _ h)
              simp [Function.update_of_ne hmi, Function.update_of_ne hne]
          rw [heq]
          have hmid : Φt (fun m => t m.succ) x ∈ ball x₀ r₀ := hinto₁ htt hx
          have hφ₀_at : ContDiffAt ℝ ∞ (fun z => φ₀ (t 0) z) (Φt (fun m => t m.succ) x) :=
            (hsm₀.comp (contDiff_const.prodMk contDiff_id).contDiffOn
              (fun z hz => ⟨ht0, hz⟩)).contDiffAt (isOpen_ball.mem_nhds hmid)
          have hfd : HasFDerivAt (fun z => φ₀ (t 0) z)
              (fderiv ℝ (fun z => φ₀ (t 0) z) (Φt (fun m => t m.succ) x))
              (Φt (Function.update (fun m => t m.succ) i (t i.succ)) x) := by
            have hup : Function.update (fun m : Fin n => t m.succ) i (t i.succ) =
                fun m => t m.succ := Function.update_eq_self i (fun m => t m.succ)
            rw [hup]
            exact (hφ₀_at.differentiableAt (by simp)).hasFDerivAt
          have hcomp := hfd.comp_hasDerivAt (t i.succ) (hrate₁ htt hx i)
          have hpush := flow_pushforward_commuting hU (hX 0) (hX i.succ) (hComm 0 i.succ)
            hδ₀ hr₀ hball₀ hinto₀ hzero₀ hrate₀ hsm₀ hmid (t 0) ht0
          change HasDerivAt ((fun z => φ₀ (t 0) z) ∘ fun s =>
              Φt (Function.update (fun m => t m.succ) i s) x) (X i.succ (Φ t x)) (t i.succ)
          rwa [hpush] at hcomp
      · have htail_proj : ContDiffOn ℝ ∞ (fun q : (Fin (n + 1) → ℝ) × E =>
            ((fun j : Fin n => q.1 j.succ), q.2)) (timeBox (n + 1) δ ×ˢ ball x₀ r₁) :=
          ((contDiff_pi.mpr fun j => contDiff_pi.mp (contDiff_fst (n := ∞)) j.succ).prodMk
            contDiff_snd).contDiffOn
        have htail_sm : ContDiffOn ℝ ∞ (fun q : (Fin (n + 1) → ℝ) × E =>
            Φt (fun j => q.1 j.succ) q.2) (timeBox (n + 1) δ ×ˢ ball x₀ r₁) :=
          hsm₁.comp htail_proj (fun q hq => ⟨(ht_split hq.1).2, hq.2⟩)
        have hfirst : ContDiffOn ℝ ∞ (fun q : (Fin (n + 1) → ℝ) × E =>
            (q.1 0, Φt (fun j => q.1 j.succ) q.2)) (timeBox (n + 1) δ ×ˢ ball x₀ r₁) :=
          (contDiff_pi.mp (contDiff_fst (n := ∞)) (0 : Fin (n + 1))).contDiffOn.prodMk htail_sm
        exact hsm₀.comp hfirst (fun q hq => ⟨(ht_split hq.1).1, hinto₁ (ht_split hq.1).2 hq.2⟩)

/-- **Simultaneous flow-box rectification**: given `k` smooth pairwise commuting vector fields
`X : Fin k → E → E` on an open set `U ∋ x₀` and a continuous linear equivalence
`L : ((Fin k → ℝ) × F) ≃L[ℝ] E` mapping the standard coordinate basis vectors `(e_j, 0)` to
`X j x₀`, there is a local `C^∞` coordinate diffeomorphism `φ : OpenPartialHomeomorph E ((Fin k → ℝ) × F)`
around `x₀` such that `Dφ_x(X_j(x)) = (Pi.single j 1, 0)` for all `x ∈ φ.source` and `j : Fin k`. -/
theorem commuting_fields_rectification
    {k : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {U : Set E} {X : Fin k → E → E} {x₀ : E}
    (hU : IsOpen U) (hX : ∀ j, ContDiffOn ℝ ∞ (X j) U)
    (hComm : ∀ i j, ∀ z ∈ U, lieBracket (X i) (X j) z = 0) (hx₀ : x₀ ∈ U)
    (L : ((Fin k → ℝ) × F) ≃L[ℝ] E)
    (hL : ∀ j : Fin k, L (Pi.single j 1, 0) = X j x₀) :
    ∃ φ : OpenPartialHomeomorph E ((Fin k → ℝ) × F),
      x₀ ∈ φ.source ∧ φ.source ⊆ U ∧ φ x₀ = (0, 0) ∧
      ContDiffOn ℝ ∞ (φ : E → (Fin k → ℝ) × F) φ.source ∧
      ContDiffOn ℝ ∞ (φ.symm : (Fin k → ℝ) × F → E) φ.target ∧
      ∀ x ∈ φ.source, ∀ j : Fin k,
        fderiv ℝ (φ : E → (Fin k → ℝ) × F) x (X j x) = (Pi.single j 1, 0) := by
  obtain ⟨Φ, δ, r, hδ, hr, hball, hinto, hzero, hrate, hsm⟩ :=
    exists_commuting_flow_map k hU hX hComm hx₀
  let Ψ : (Fin k → ℝ) × F → E := fun q => Φ q.1 (x₀ + L (0, q.2))
  let N : Set ((Fin k → ℝ) × F) :=
    timeBox k δ ×ˢ ((fun y : F => x₀ + L (0, y)) ⁻¹' ball x₀ r)
  have hL00 : L (0, 0) = 0 := map_zero L
  have hslice_cont : Continuous (fun y : F => x₀ + L (0, y)) :=
    continuous_const.add (L.continuous.comp (continuous_const.prodMk continuous_id))
  have hN : IsOpen N := (isOpen_timeBox k δ).prod (isOpen_ball.preimage hslice_cont)
  have h0N : ((0 : Fin k → ℝ), (0 : F)) ∈ N := by
    refine ⟨zero_mem_timeBox k hδ, ?_⟩
    show x₀ + L (0, 0) ∈ ball x₀ r
    rw [hL00, add_zero]
    exact mem_ball_self hr
  have hΨ_sm : ContDiffOn ℝ ∞ Ψ N := by
    have hslice_sm : ContDiff ℝ ∞ (fun q : (Fin k → ℝ) × F => (q.1, x₀ + L (0, q.2))) :=
      contDiff_fst.prodMk (contDiff_const.add
        (L.contDiff.comp (contDiff_const.prodMk contDiff_snd)))
    exact hsm.comp hslice_sm.contDiffOn (fun q hq => ⟨hq.1, hq.2⟩)
  have hΨ_fderiv : HasFDerivAt Ψ (L : ((Fin k → ℝ) × F) →L[ℝ] E) (0, 0) := by
    have hΨ_at : ContDiffAt ℝ ∞ Ψ (0, 0) := hΨ_sm.contDiffAt (hN.mem_nhds h0N)
    have hfd : HasFDerivAt Ψ (fderiv ℝ Ψ (0, 0)) (0, 0) :=
      (hΨ_at.differentiableAt (by simp)).hasFDerivAt
    have hfd_eq : fderiv ℝ Ψ (0, 0) = (L : ((Fin k → ℝ) × F) →L[ℝ] E) := by
      apply ContinuousLinearMap.ext
      rintro ⟨v, w⟩
      have hsplit : (v, w) = (∑ j : Fin k, v j • (Pi.single j (1 : ℝ), (0 : F))) + (0, w) := by
        apply Prod.ext
        · funext i
          simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, Pi.add_apply, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul, Pi.zero_apply, add_zero]
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Pi.single_eq_of_ne (Ne.symm hji)]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        · simp [Prod.snd_sum]
      rw [hsplit, map_add, map_add, map_sum, map_sum]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, map_smul]
        congr 1
        have hpath : HasDerivAt (fun s => Ψ (Function.update 0 j s, 0))
            (fderiv ℝ Ψ (0, 0) (Pi.single j 1, 0)) 0 := by
          have hin : HasDerivAt (fun s : ℝ => (Function.update (0 : Fin k → ℝ) j s, (0 : F)))
              (Pi.single j (1 : ℝ), (0 : F)) 0 := by
            have hupd : (fun s : ℝ => (Function.update (0 : Fin k → ℝ) j s, (0 : F))) =
                (fun s : ℝ => (s • Pi.single j (1 : ℝ), (0 : F))) := by
              funext s; apply Prod.ext
              · funext i
                by_cases h : i = j
                · subst h; simp
                · simp [Function.update_of_ne h, Pi.single_eq_of_ne h]
              · rfl
            rw [hupd]
            have h1 : HasDerivAt (fun s : ℝ => s • (Pi.single j (1 : ℝ) : Fin k → ℝ))
                (Pi.single j (1 : ℝ)) 0 := by
              simpa using (hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j (1 : ℝ) : Fin k → ℝ)
            have h2 : HasDerivAt (fun _ : ℝ => (0 : F)) (0 : F) 0 := hasDerivAt_const 0 (0 : F)
            simpa using (h1.hasFDerivAt.prodMk h2.hasFDerivAt).hasDerivAt
          have hfd' : HasFDerivAt Ψ (fderiv ℝ Ψ (0, 0)) (Function.update (0 : Fin k → ℝ) j 0, (0 : F)) := by
            have hup0 : Function.update (0 : Fin k → ℝ) j 0 = 0 := Function.update_eq_self j 0
            rwa [hup0]
          simpa [Function.comp_def] using hfd'.comp_hasDerivAt 0 hin
        have hrate0 : HasDerivAt (fun s => Ψ (Function.update 0 j s, 0)) (X j x₀) 0 := by
          have h1 := hrate (zero_mem_timeBox k hδ) (mem_ball_self hr) j
          have hfun : (fun s => Ψ (Function.update 0 j s, 0)) =
              (fun s => Φ (Function.update 0 j s) x₀) := by
            funext s; simp [Ψ, hL00]
          rw [hfun]
          simpa [hzero (mem_ball_self hr)] using h1
        rw [hpath.unique hrate0]
        exact (hL j).symm
      · have h0_ev : (fun y : F => Ψ (0, y)) =ᶠ[𝓝 (0 : F)] (fun y => x₀ + L (0, y)) := by
          have hopen : IsOpen ((fun y : F => x₀ + L (0, y)) ⁻¹' ball x₀ r) :=
            isOpen_ball.preimage hslice_cont
          have h0mem : (0 : F) ∈ (fun y : F => x₀ + L (0, y)) ⁻¹' ball x₀ r := by
            show x₀ + L (0, 0) ∈ ball x₀ r
            rw [hL00, add_zero]
            exact mem_ball_self hr
          filter_upwards [hopen.mem_nhds h0mem] with y hy
          exact hzero hy
        have h1 : HasFDerivAt (fun y : F => Ψ (0, y))
            ((fderiv ℝ Ψ (0, 0)).comp (ContinuousLinearMap.inr ℝ (Fin k → ℝ) F)) 0 :=
          hfd.comp 0 ((hasFDerivAt_const (0 : Fin k → ℝ) (0 : F)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (0 : F)))
        have h2 : HasFDerivAt (fun y : F => x₀ + L (0, y))
            ((L : ((Fin k → ℝ) × F) →L[ℝ] E).comp (ContinuousLinearMap.inr ℝ (Fin k → ℝ) F)) 0 := by
          have hL0 := (L.hasFDerivAt (x := ((0 : Fin k → ℝ), (0 : F)))).comp (0 : F)
            ((hasFDerivAt_const (0 : Fin k → ℝ) (0 : F)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (0 : F)))
          convert (hasFDerivAt_const x₀ (0 : F)).add hL0 using 1
          · funext y; rfl
          · apply ContinuousLinearMap.ext; intro y; simp
        have heq := (h1.congr_of_eventuallyEq h0_ev.symm).unique h2
        simpa using DFunLike.congr_fun heq w
    rwa [hfd_eq] at hfd
  obtain ⟨e, he_fun, h0e, he_sub, he_sm, he_inv_sm⟩ :=
    smoothInverseOn hN hΨ_sm h0N L hΨ_fderiv
  let φ : OpenPartialHomeomorph E ((Fin k → ℝ) × F) := e.symm
  have he0 : e (0, 0) = x₀ := by
    rw [he_fun]
    simp [Ψ, hL00, hzero (mem_ball_self hr)]
  have hx₀_src : x₀ ∈ φ.source := by
    change x₀ ∈ e.target
    rw [← he0]
    exact e.map_source h0e
  have hφx₀ : φ x₀ = (0, 0) := by
    change e.symm x₀ = (0, 0)
    rw [← he0]
    exact e.left_inv h0e
  have hφ_sub : φ.source ⊆ U := by
    intro x hx
    have hqx : e.symm x ∈ e.source := e.map_target hx
    have hqN : e.symm x ∈ N := he_sub hqx
    have hx_eq : x = Ψ (e.symm x) := by
      have := (e.right_inv hx).symm
      rwa [he_fun] at this
    rw [hx_eq]
    exact hinto hqN.1 hqN.2
  refine ⟨φ, hx₀_src, hφ_sub, hφx₀, he_inv_sm, he_sm, ?_⟩
  intro x hx j
  set q := φ x with hq_def
  have hqe : q ∈ e.source := e.map_target hx
  have hqN : q ∈ N := he_sub hqe
  have hx_eq : Ψ q = x := by
    have := e.right_inv hx
    rwa [he_fun] at this
  have hγ_deriv : HasDerivAt (fun s => Ψ (Function.update q.1 j s, q.2)) (X j x) (q.1 j) := by
    have h1 := hrate hqN.1 hqN.2 j
    simpa [Ψ, hx_eq] using h1
  have hφ_at : HasFDerivAt (φ : E → (Fin k → ℝ) × F)
      (fderiv ℝ (φ : E → (Fin k → ℝ) × F) x) (Ψ (Function.update q.1 j (q.1 j), q.2)) := by
    have hpt : Ψ (Function.update q.1 j (q.1 j), q.2) = x := by
      rw [Function.update_eq_self]; exact hx_eq
    rw [hpt]
    exact ((he_inv_sm.contDiffAt (φ.open_source.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hcomp_deriv : HasDerivAt (fun s => φ (Ψ (Function.update q.1 j s, q.2)))
      (fderiv ℝ (φ : E → (Fin k → ℝ) × F) x (X j x)) (q.1 j) := by
    exact hφ_at.comp_hasDerivAt (q.1 j) hγ_deriv
  have hpath_cont : ContinuousAt (fun s => (Function.update q.1 j s, q.2)) (q.1 j) := by
    have hc1 : Continuous (fun s : ℝ => Function.update q.1 j s) :=
      continuous_pi fun i => by
        by_cases h : i = j
        · subst h
          have heq : (fun s : ℝ => Function.update q.1 i s i) = id := by funext s; simp
          rw [heq]; exact continuous_id
        · have heq : (fun s : ℝ => Function.update q.1 j s i) = fun _ => q.1 i := by
            funext s; simp [Function.update_of_ne h]
          rw [heq]; exact continuous_const
    exact (hc1.prodMk continuous_const).continuousAt
  have hcomp_ev : (fun s => φ (Ψ (Function.update q.1 j s, q.2))) =ᶠ[𝓝 (q.1 j)]
      (fun s => (Function.update q.1 j s, q.2)) := by
    have hmem : (fun s => (Function.update q.1 j s, q.2)) ⁻¹' e.source ∈ 𝓝 (q.1 j) := by
      apply hpath_cont.preimage_mem_nhds
      simpa [Function.update_eq_self] using e.open_source.mem_nhds hqe
    filter_upwards [hmem] with s hs
    change e.symm (Ψ (Function.update q.1 j s, q.2)) = _
    rw [← he_fun]
    exact e.left_inv hs
  have htriv_deriv : HasDerivAt (fun s => (Function.update q.1 j s, q.2))
      (Pi.single j (1 : ℝ), (0 : F)) (q.1 j) := by
    have h1 : HasDerivAt (fun s : ℝ => Function.update q.1 j s) (Pi.single j (1 : ℝ)) (q.1 j) := by
      have heq : (fun s : ℝ => Function.update q.1 j s) =
          fun s : ℝ => q.1 + (s - q.1 j) • (Pi.single j (1 : ℝ) : Fin k → ℝ) := by
        funext s; funext i
        by_cases h : i = j
        · subst h; simp
        · simp [Function.update_of_ne h, Pi.single_eq_of_ne h]
      rw [heq]
      have hd := (hasDerivAt_const (q.1 j) q.1).fun_add
        (((hasDerivAt_id (q.1 j)).sub_const (q.1 j)).smul_const (Pi.single j (1 : ℝ) : Fin k → ℝ))
      simpa using hd
    exact h1.prodMk (hasDerivAt_const (q.1 j) q.2)
  exact (hcomp_deriv.congr_of_eventuallyEq hcomp_ev.symm).unique htriv_deriv

end SimultaneousRectification

/-! ## 3. Codimension-1 Frobenius integrability for 1-forms (`τ ∧ dτ = 0`) -/

section FrobeniusOneForm

/-- Evaluation of a coordinate 1-form `τ : (Fin n → ℝ) → (Fin n → ℝ)` on a vector `v`. -/
def evalForm {n : ℕ} (τ : (Fin n → ℝ) → (Fin n → ℝ)) (z v : Fin n → ℝ) : ℝ :=
  ∑ a : Fin n, τ z a * v a

/-- Exterior derivative 2-form `dτ(u, v) = ∑ b, (D_u τ_b · v_b - D_v τ_b · u_b)`. -/
def extDerivForm {n : ℕ} (τ : (Fin n → ℝ) → (Fin n → ℝ)) (z u v : Fin n → ℝ) : ℝ :=
  ∑ b : Fin n, (fderiv ℝ (fun w => τ w b) z u * v b - fderiv ℝ (fun w => τ w b) z v * u b)

theorem extDerivForm_skew {n : ℕ} (τ : (Fin n → ℝ) → (Fin n → ℝ)) (z u v : Fin n → ℝ) :
    extDerivForm τ z u v = -extDerivForm τ z v u := by
  unfold extDerivForm
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => by ring

/-- Cartan identity on `ker τ`: if `evalForm τ (U w) = 0` and `evalForm τ (V w) = 0` near `z`,
then `evalForm τ z ([U, V](z)) = -extDerivForm τ z (U z) (V z)`. -/
theorem evalForm_lieBracket_eq_neg_extDerivForm {n : ℕ}
    {Uset : Set (Fin n → ℝ)} {τ U V : (Fin n → ℝ) → (Fin n → ℝ)} {z : Fin n → ℝ}
    (hUset : IsOpen Uset) (hz : z ∈ Uset)
    (hτ : ContDiffOn ℝ 1 τ Uset) (hU : ContDiffOn ℝ 1 U Uset) (hV : ContDiffOn ℝ 1 V Uset)
    (hKerU : ∀ w ∈ Uset, evalForm τ w (U w) = 0)
    (hKerV : ∀ w ∈ Uset, evalForm τ w (V w) = 0) :
    evalForm τ z (lieBracket U V z) = -extDerivForm τ z (U z) (V z) := by
  have hdiffτ : ∀ b : Fin n, DifferentiableAt ℝ (fun w => τ w b) z := fun b =>
    ((contDiffOn_pi.mp hτ b).contDiffAt (hUset.mem_nhds hz)).differentiableAt one_ne_zero
  have hdiffU : DifferentiableAt ℝ U z :=
    (hU.contDiffAt (hUset.mem_nhds hz)).differentiableAt one_ne_zero
  have hdiffV : DifferentiableAt ℝ V z :=
    (hV.contDiffAt (hUset.mem_nhds hz)).differentiableAt one_ne_zero
  have hdiffUc : ∀ b : Fin n, DifferentiableAt ℝ (fun w => U w b) z := fun b =>
    ((contDiffOn_pi.mp hU b).contDiffAt (hUset.mem_nhds hz)).differentiableAt one_ne_zero
  have hdiffVc : ∀ b : Fin n, DifferentiableAt ℝ (fun w => V w b) z := fun b =>
    ((contDiffOn_pi.mp hV b).contDiffAt (hUset.mem_nhds hz)).differentiableAt one_ne_zero
  have hcomp_fd : ∀ (W : (Fin n → ℝ) → (Fin n → ℝ)), DifferentiableAt ℝ W z →
      ∀ b : Fin n, ∀ h : Fin n → ℝ, fderiv ℝ (fun w => W w b) z h = (fderiv ℝ W z h) b := by
    intro W hW b h
    have h1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) b).hasFDerivAt).comp z
      hW.hasFDerivAt
    exact DFunLike.congr_fun h1.fderiv h
  have hderiv_pair : ∀ (W : (Fin n → ℝ) → (Fin n → ℝ)),
      (∀ b, DifferentiableAt ℝ (fun w => W w b) z) →
      (∀ w ∈ Uset, evalForm τ w (W w) = 0) →
      ∀ h : Fin n → ℝ,
        ∑ b : Fin n, (fderiv ℝ (fun w => τ w b) z h * W z b +
          τ z b * fderiv ℝ (fun w => W w b) z h) = 0 := by
    intro W hWc hKer h
    have hfd_sum : HasFDerivAt (fun w => evalForm τ w (W w))
        (∑ b : Fin n, ((W z b) • fderiv ℝ (fun w => τ w b) z +
          (τ z b) • fderiv ℝ (fun w => W w b) z)) z := by
      unfold evalForm
      refine HasFDerivAt.fun_sum fun b _ => ?_
      have hmul := (hdiffτ b).hasFDerivAt.fun_mul (hWc b).hasFDerivAt
      simpa [add_comm] using hmul
    have hev : (fun w => evalForm τ w (W w)) =ᶠ[𝓝 z] (fun _ => (0 : ℝ)) := by
      filter_upwards [hUset.mem_nhds hz] with w hw
      exact hKer w hw
    have h0 := (hfd_sum.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_const (0 : ℝ) z)
    have hval := DFunLike.congr_fun h0 h
    simp only [_root_.sum_apply, _root_.add_apply, _root_.smul_apply,
      _root_.zero_apply, smul_eq_mul] at hval
    have hreord : ∑ b : Fin n, (fderiv ℝ (fun w => τ w b) z h * W z b +
        τ z b * fderiv ℝ (fun w => W w b) z h) =
        ∑ b : Fin n, (W z b * fderiv ℝ (fun w => τ w b) z h +
          τ z b * fderiv ℝ (fun w => W w b) z h) :=
      Finset.sum_congr rfl fun b _ => by ring
    rw [hreord, hval]
  have h1 := hderiv_pair V hdiffVc hKerV (U z)
  have h2 := hderiv_pair U hdiffUc hKerU (V z)
  have hsub : ∑ b : Fin n, (τ z b * (fderiv ℝ (fun w => V w b) z (U z) -
      fderiv ℝ (fun w => U w b) z (V z))) =
      -∑ b : Fin n, (fderiv ℝ (fun w => τ w b) z (U z) * V z b -
        fderiv ℝ (fun w => τ w b) z (V z) * U z b) := by
    have hcomb : ∑ b : Fin n, ((fderiv ℝ (fun w => τ w b) z (U z) * V z b +
        τ z b * fderiv ℝ (fun w => V w b) z (U z)) -
        (fderiv ℝ (fun w => τ w b) z (V z) * U z b +
        τ z b * fderiv ℝ (fun w => U w b) z (V z))) = 0 := by
      rw [Finset.sum_sub_distrib, h1, h2, sub_self]
    have hsplit : ∑ b : Fin n, (τ z b * (fderiv ℝ (fun w => V w b) z (U z) -
        fderiv ℝ (fun w => U w b) z (V z))) +
        ∑ b : Fin n, (fderiv ℝ (fun w => τ w b) z (U z) * V z b -
          fderiv ℝ (fun w => τ w b) z (V z) * U z b) = 0 := by
      rw [← Finset.sum_add_distrib]
      convert hcomb using 1
      refine Finset.sum_congr rfl fun b _ => by ring
    linarith
  unfold evalForm extDerivForm lieBracket
  calc ∑ b : Fin n, τ z b * (fderiv ℝ V z (U z) - fderiv ℝ U z (V z)) b
      = ∑ b : Fin n, τ z b * (fderiv ℝ (fun w => V w b) z (U z) -
          fderiv ℝ (fun w => U w b) z (V z)) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Pi.sub_apply, hcomp_fd V hdiffV b (U z), hcomp_fd U hdiffU b (V z)]
    _ = -∑ b : Fin n, (fderiv ℝ (fun w => τ w b) z (U z) * V z b -
          fderiv ℝ (fun w => τ w b) z (V z) * U z b) := hsub

/-- **Codimension-1 Frobenius integrability theorem**:
Let `τ` be a smooth (`C^∞`) 1-form on an open set `U ⊆ Fin (m + 1) → ℝ` with `τ x₀ i₀ ≠ 0`.
If `τ` satisfies the integrability condition `OrbitSpace.wedge3 (evalForm τ z) (extDerivForm τ z) = 0`
on `U`, then there is an open neighborhood `W ⊆ U` of `x₀` and smooth functions `u, f : (Fin (m+1) → ℝ) → ℝ`
on `W` with `f z ≠ 0` and `evalForm τ z v = f z * fderiv ℝ u z v` for all `z ∈ W` and all vectors `v`. -/
theorem frobenius_oneForm_integrable {m : ℕ}
    {U : Set (Fin (m + 1) → ℝ)} {τ : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ)}
    {x₀ : Fin (m + 1) → ℝ} {i₀ : Fin (m + 1)}
    (hU : IsOpen U) (hτ : ContDiffOn ℝ ∞ τ U) (hx₀ : x₀ ∈ U)
    (hτ₀ : τ x₀ i₀ ≠ 0)
    (hInt : ∀ z ∈ U, ∀ u v w : Fin (m + 1) → ℝ,
      wedge3 (evalForm τ z) (extDerivForm τ z) u v w = 0) :
    ∃ (W : Set (Fin (m + 1) → ℝ)) (u f : (Fin (m + 1) → ℝ) → ℝ),
      IsOpen W ∧ x₀ ∈ W ∧ W ⊆ U ∧
      ContDiffOn ℝ ∞ u W ∧ ContDiffOn ℝ ∞ f W ∧
      (∀ z ∈ W, f z ≠ 0) ∧
      (∀ z ∈ W, ∀ v : Fin (m + 1) → ℝ, evalForm τ z v = f z * fderiv ℝ u z v) := by
  let U' : Set (Fin (m + 1) → ℝ) := U ∩ {z | τ z i₀ ≠ 0}
  have hτ_cont : ContinuousOn (fun z => τ z i₀) U :=
    (continuous_apply i₀).comp_continuousOn hτ.continuousOn
  have hU' : IsOpen U' := hτ_cont.isOpen_inter_preimage hU isOpen_ne
  have hx₀' : x₀ ∈ U' := ⟨hx₀, hτ₀⟩
  let e_std : Fin (m + 1) → (Fin (m + 1) → ℝ) := fun a => Pi.single a (1 : ℝ)
  let V : Fin m → (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) := fun j z =>
    e_std (i₀.succAbove j) - (τ z (i₀.succAbove j) / τ z i₀) • e_std i₀
  have hV_sm : ∀ j : Fin m, ContDiffOn ℝ ∞ (V j) U' := by
    intro j
    have hnum : ContDiffOn ℝ ∞ (fun z => τ z (i₀.succAbove j)) U' :=
      contDiffOn_pi.mp (hτ.mono inter_subset_left) (i₀.succAbove j)
    have hden : ContDiffOn ℝ ∞ (fun z => τ z i₀) U' :=
      contDiffOn_pi.mp (hτ.mono inter_subset_left) i₀
    exact contDiffOn_const.sub ((hnum.div hden (fun z hz => hz.2)).smul contDiffOn_const)
  have hV_ker : ∀ j : Fin m, ∀ z ∈ U', evalForm τ z (V j z) = 0 := by
    intro j z hz
    unfold evalForm
    have hne : i₀.succAbove j ≠ i₀ := Fin.succAbove_ne i₀ j
    have hne_i : ∀ a : Fin (m + 1), τ z a * V j z a =
        (if a = i₀.succAbove j then τ z (i₀.succAbove j) else 0) -
        (if a = i₀ then τ z (i₀.succAbove j) else 0) := by
      intro a
      simp only [V, e_std, Pi.sub_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      by_cases ha1 : a = i₀.succAbove j
      · rw [ha1]
        simp [hne]
      · by_cases ha2 : a = i₀
        · rw [ha2]
          simp only [ha2 ▸ ha1, ↓reduceIte, zero_sub, mul_one, mul_neg, neg_inj]
          exact mul_div_cancel₀ (τ z (i₀.succAbove j)) hz.2
        · simp [ha1, ha2]
    simp_rw [hne_i]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp
  have hV_comm : ∀ a b : Fin m, ∀ z ∈ U', lieBracket (V a) (V b) z = 0 := by
    intro a b z hz
    have hcomp_ne : ∀ c : Fin (m + 1), c ≠ i₀ → lieBracket (V a) (V b) z c = 0 := by
      intro c hc
      have hconst : ∀ j : Fin m, ∀ w : Fin (m + 1) → ℝ,
          V j w c = e_std (i₀.succAbove j) c := fun j w => by
        simp [V, e_std, Pi.single_eq_of_ne hc]
      have hfd_zero : ∀ j : Fin m, ∀ h : Fin (m + 1) → ℝ, (fderiv ℝ (V j) z h) c = 0 := by
        intro j h
        have hdiff : DifferentiableAt ℝ (V j) z :=
          ((hV_sm j).contDiffAt (hU'.mem_nhds hz)).differentiableAt (by simp)
        have h1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℝ) c).hasFDerivAt).comp z
          hdiff.hasFDerivAt
        have h2 : (fun w => V j w c) = fun _ => e_std (i₀.succAbove j) c :=
          funext (hconst j)
        have h3 : fderiv ℝ (fun w => V j w c) z = 0 := by
          rw [h2]; exact (hasFDerivAt_const (e_std (i₀.succAbove j) c) z).fderiv
        have h4 := DFunLike.congr_fun (h1.fderiv.symm.trans h3) h
        simpa using h4
      simp [lieBracket, hfd_zero]
    have hcartan : evalForm τ z (lieBracket (V a) (V b) z) =
        -extDerivForm τ z (V a z) (V b z) :=
      evalForm_lieBracket_eq_neg_extDerivForm hU' hz
        ((hτ.mono inter_subset_left).of_le (by simp))
        ((hV_sm a).of_le (by simp)) ((hV_sm b).of_le (by simp))
        (hV_ker a) (hV_ker b)
    have hwedge := hInt z hz.1 (e_std i₀) (V a z) (V b z)
    have heval_e : evalForm τ z (e_std i₀) = τ z i₀ := by
      simp [evalForm, e_std, Pi.single_apply]
    simp only [wedge3, heval_e, hV_ker a z hz, hV_ker b z hz, zero_mul, add_zero] at hwedge
    have hext0 : extDerivForm τ z (V a z) (V b z) = 0 :=
      (mul_eq_zero.mp hwedge).resolve_left hz.2
    have heval_lb : evalForm τ z (lieBracket (V a) (V b) z) =
        τ z i₀ * lieBracket (V a) (V b) z i₀ := by
      unfold evalForm
      rw [Finset.sum_eq_single i₀]
      · intro c _ hc; rw [hcomp_ne c hc, mul_zero]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    have hcomp_i₀ : lieBracket (V a) (V b) z i₀ = 0 := by
      rw [heval_lb, hext0, neg_zero] at hcartan
      exact (mul_eq_zero.mp hcartan).resolve_left hz.2
    funext c
    by_cases hc : c = i₀
    · rw [hc]; exact hcomp_i₀
    · exact hcomp_ne c hc
  let Llin : ((Fin m → ℝ) × ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) :=
    { toFun := fun q => (∑ j : Fin m, q.1 j • V j x₀) + q.2 • e_std i₀
      map_add' := fun q₁ q₂ => by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := fun r q => by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_add, Finset.smul_sum,
          smul_smul, RingHom.id_apply, smul_eq_mul] }
  let Linv : (Fin (m + 1) → ℝ) →ₗ[ℝ] ((Fin m → ℝ) × ℝ) :=
    { toFun := fun v => (fun j => v (i₀.succAbove j), evalForm τ x₀ v / τ x₀ i₀)
      map_add' := fun u v => by
        ext
        · rfl
        · simp [evalForm, mul_add, Finset.sum_add_distrib, add_div]
      map_smul' := fun r v => by
        ext
        · rfl
        · simp [evalForm, ← Finset.mul_sum, mul_div_assoc, mul_left_comm] }
  have hL_left : ∀ q : (Fin m → ℝ) × ℝ, Linv (Llin q) = q := by
    rintro ⟨t, s⟩
    ext j
    · simp only [Linv, Llin, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, V, e_std, Pi.sub_apply]
      have hne : i₀.succAbove j ≠ i₀ := Fin.succAbove_ne i₀ j
      simp only [Pi.single_eq_of_ne hne, mul_zero, sub_zero, add_zero]
      rw [Finset.sum_eq_single j]
      · simp
      · intro a _ ha
        have hne' : i₀.succAbove j ≠ i₀.succAbove a := fun h => ha (i₀.succAbove_right_injective h).symm
        simp [Pi.single_eq_of_ne hne']
      · intro h; exact absurd (Finset.mem_univ j) h
    · simp only [Linv, Llin, LinearMap.coe_mk, AddHom.coe_mk]
      have heval_lin : evalForm τ x₀ ((∑ j : Fin m, t j • V j x₀) + s • e_std i₀) =
          s * τ x₀ i₀ := by
        unfold evalForm
        have h1 : ∀ a : Fin (m + 1), τ x₀ a * (((∑ j : Fin m, t j • V j x₀) + s • e_std i₀) a) =
            (∑ j : Fin m, t j * (τ x₀ a * V j x₀ a)) + s * (τ x₀ a * e_std i₀ a) := by
          intro a
          simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_add,
            Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun j _ => by ring
          · ring
        simp_rw [h1]
        rw [Finset.sum_add_distrib, Finset.sum_comm]
        have hker_sum : ∑ j : Fin m, ∑ a : Fin (m + 1), t j * (τ x₀ a * V j x₀ a) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [← Finset.mul_sum]
          have := hV_ker j x₀ hx₀'
          unfold evalForm at this
          rw [this, mul_zero]
        rw [hker_sum, zero_add, ← Finset.mul_sum]
        simp [e_std, Pi.single_apply]
      rw [heval_lin]
      field_simp [hτ₀]
  have hL_right : ∀ v : Fin (m + 1) → ℝ, Llin (Linv v) = v := by
    intro v
    funext c
    by_cases hc : c = i₀
    · rw [hc]
      have hsame_other : ∀ a : Fin (m + 1), a ≠ i₀ → Llin (Linv v) a = v a := by
        intro a ha
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq ha
        exact congrFun (congrArg Prod.fst (hL_left (Linv v))) j
      have heval_eq : evalForm τ x₀ (Llin (Linv v)) = evalForm τ x₀ v := by
        have h2 := congrArg Prod.snd (hL_left (Linv v))
        dsimp [Linv] at h2
        exact (div_left_inj' hτ₀).mp h2
      have hdiff : τ x₀ i₀ * (Llin (Linv v) i₀ - v i₀) = 0 := by
        have hsum : ∑ a : Fin (m + 1), τ x₀ a * (Llin (Linv v) a - v a) = 0 := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
          exact sub_eq_zero.mpr heval_eq
        rw [Finset.sum_eq_single i₀] at hsum
        · exact hsum
        · intro a _ ha; rw [hsame_other a ha, sub_self, mul_zero]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hτ₀)
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hc
      exact congrFun (congrArg Prod.fst (hL_left (Linv v))) j
  let Leq : ((Fin m → ℝ) × ℝ) ≃ₗ[ℝ] (Fin (m + 1) → ℝ) :=
    LinearEquiv.ofLinearMap Llin Linv (LinearMap.ext hL_right) (LinearMap.ext hL_left)
  let L : ((Fin m → ℝ) × ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ) := Leq.toContinuousLinearEquiv
  have hL_basis : ∀ j : Fin m, L (Pi.single j 1, 0) = V j x₀ := by
    intro j
    change (∑ a : Fin m, (Pi.single j (1 : ℝ) : Fin m → ℝ) a • V a x₀) + (0 : ℝ) • e_std i₀ = V j x₀
    rw [zero_smul, add_zero, Finset.sum_eq_single j]
    · simp
    · intro a _ ha; simp [Pi.single_eq_of_ne ha]
    · intro h; exact absurd (Finset.mem_univ j) h
  obtain ⟨φ, hx₀φ, hφ_sub, _, hφ_sm, hφ_inv_sm, hφ_rect⟩ :=
    commuting_fields_rectification hU' hV_sm hV_comm hx₀' L hL_basis
  let W : Set (Fin (m + 1) → ℝ) := φ.source
  let u : (Fin (m + 1) → ℝ) → ℝ := fun z => (φ z).2
  have hu_sm : ContDiffOn ℝ ∞ u W := contDiff_snd.comp_contDiffOn hφ_sm
  have hu_ker : ∀ z ∈ W, ∀ j : Fin m, fderiv ℝ u z (V j z) = 0 := by
    intro z hz j
    have hdiffφ : DifferentiableAt ℝ (φ : (Fin (m + 1) → ℝ) → (Fin m → ℝ) × ℝ) z :=
      (hφ_sm.contDiffAt (φ.open_source.mem_nhds hz)).differentiableAt (by simp)
    have h1 := (ContinuousLinearMap.snd ℝ (Fin m → ℝ) ℝ).hasFDerivAt.comp z hdiffφ.hasFDerivAt
    have h2 := DFunLike.congr_fun h1.fderiv (V j z)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd'] at h2
    change fderiv ℝ u z (V j z) = (fderiv ℝ (φ : (Fin (m + 1) → ℝ) → (Fin m → ℝ) × ℝ) z (V j z)).2 at h2
    rw [h2, hφ_rect z hz j]
  have hdecomp : ∀ z ∈ U', ∀ v : Fin (m + 1) → ℝ,
      v = (∑ j : Fin m, v (i₀.succAbove j) • V j z) +
          (evalForm τ z v / τ z i₀) • e_std i₀ := by
    intro z hz v
    funext c
    by_cases hc : c = i₀
    · rw [hc]
      have hsum_eval : τ z i₀ * (((∑ j : Fin m, v (i₀.succAbove j) • V j z) +
          (evalForm τ z v / τ z i₀) • e_std i₀) i₀) =
          τ z i₀ * v i₀ := by
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, V, e_std,
          Pi.sub_apply, Pi.single_eq_same, mul_one]
        have hne : ∀ j : Fin m, (Pi.single (i₀.succAbove j) (1 : ℝ) : Fin (m + 1) → ℝ) i₀ = 0 :=
          fun j => by simp
        simp_rw [hne, zero_sub]
        have hmul : τ z i₀ * ((∑ j : Fin m, v (i₀.succAbove j) * -(τ z (i₀.succAbove j) / τ z i₀)) +
            evalForm τ z v / τ z i₀) =
            evalForm τ z v - ∑ j : Fin m, τ z (i₀.succAbove j) * v (i₀.succAbove j) := by
          rw [mul_add, Finset.mul_sum]
          have h1 : τ z i₀ * (evalForm τ z v / τ z i₀) = evalForm τ z v :=
            mul_div_cancel₀ _ hz.2
          have h2 : ∑ j : Fin m, τ z i₀ * (v (i₀.succAbove j) * -(τ z (i₀.succAbove j) / τ z i₀)) =
              -∑ j : Fin m, τ z (i₀.succAbove j) * v (i₀.succAbove j) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hne0 : τ z i₀ ≠ 0 := hz.2
            field_simp [hne0]
          rw [h1, h2]; ring
        rw [hmul]
        unfold evalForm
        rw [Fin.sum_univ_succAbove _ i₀]
        ring
      exact (mul_left_cancel₀ hz.2 hsum_eval).symm
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hc
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, V, e_std, Pi.sub_apply,
        Pi.single_eq_of_ne (Fin.succAbove_ne i₀ j), mul_zero, sub_zero, add_zero]
      rw [Finset.sum_eq_single j]
      · simp
      · intro a _ ha
        have hne' : i₀.succAbove j ≠ i₀.succAbove a :=
          fun h => ha (i₀.succAbove_right_injective h).symm
        simp [Pi.single_eq_of_ne hne']
      · intro h; exact absurd (Finset.mem_univ j) h
  have hdu_ne : ∀ z ∈ W, fderiv ℝ u z (e_std i₀) ≠ 0 := by
    intro z hz hzero
    have hdu_zero : fderiv ℝ u z = 0 := by
      apply ContinuousLinearMap.ext
      intro v
      rw [hdecomp z (hφ_sub hz) v, map_add, map_sum, map_smul, hzero, smul_zero, add_zero]
      exact Finset.sum_eq_zero fun j _ => by rw [map_smul, hu_ker z hz j, smul_zero]
    have hqz : φ z ∈ φ.target := φ.map_source hz
    have hdiffφ : HasFDerivAt (φ : (Fin (m + 1) → ℝ) → (Fin m → ℝ) × ℝ)
        (fderiv ℝ (φ : (Fin (m + 1) → ℝ) → (Fin m → ℝ) × ℝ) z) (φ.symm (φ z)) := by
      rw [φ.left_inv hz]
      exact ((hφ_sm.contDiffAt (φ.open_source.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    have hdiffinv : HasFDerivAt (φ.symm : (Fin m → ℝ) × ℝ → (Fin (m + 1) → ℝ))
        (fderiv ℝ (φ.symm : (Fin m → ℝ) × ℝ → (Fin (m + 1) → ℝ)) (φ z)) (φ z) :=
      ((hφ_inv_sm.contDiffAt (φ.open_target.mem_nhds hqz)).differentiableAt (by simp)).hasFDerivAt
    have hcomp := hdiffφ.comp (φ z) hdiffinv
    have hev : (fun q => φ (φ.symm q)) =ᶠ[𝓝 (φ z)] id := by
      filter_upwards [φ.open_target.mem_nhds hqz] with q hq
      exact φ.right_inv hq
    have hid := (hcomp.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_id (𝕜 := ℝ) (φ z))
    let w : Fin (m + 1) → ℝ := fderiv ℝ (φ.symm : (Fin m → ℝ) × ℝ → (Fin (m + 1) → ℝ)) (φ z) (0, 1)
    have h1 := congrArg Prod.snd (DFunLike.congr_fun hid (0, (1 : ℝ)))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1
    have h2 : (fderiv ℝ (φ : (Fin (m + 1) → ℝ) → (Fin m → ℝ) × ℝ) z w).2 = fderiv ℝ u z w := by
      have hdiffφ0 : HasFDerivAt (φ : (Fin (m + 1) → ℝ) → (Fin m → ℝ) × ℝ)
          (fderiv ℝ (φ : (Fin (m + 1) → ℝ) → (Fin m → ℝ) × ℝ) z) z := by
        simpa [φ.left_inv hz] using hdiffφ
      have hfd := (ContinuousLinearMap.snd ℝ (Fin m → ℝ) ℝ).hasFDerivAt.comp z hdiffφ0
      exact (DFunLike.congr_fun hfd.fderiv w).symm
    change (fderiv ℝ (φ : (Fin (m + 1) → ℝ) → (Fin m → ℝ) × ℝ) z w).2 = 1 at h1
    rw [h2, hdu_zero, _root_.zero_apply] at h1
    exact zero_ne_one h1
  let f : (Fin (m + 1) → ℝ) → ℝ := fun z => τ z i₀ / fderiv ℝ u z (e_std i₀)
  have hf_sm : ContDiffOn ℝ ∞ f W := by
    have hnum : ContDiffOn ℝ ∞ (fun z => τ z i₀) W :=
      contDiffOn_pi.mp (hτ.mono (hφ_sub.trans inter_subset_left)) i₀
    have hden : ContDiffOn ℝ ∞ (fun z => fderiv ℝ u z (e_std i₀)) W :=
      (ContinuousLinearMap.apply ℝ ℝ (e_std i₀)).contDiff.comp_contDiffOn
        (hu_sm.fderiv_of_isOpen φ.open_source (by simp))
    exact hnum.div hden hdu_ne
  refine ⟨W, u, f, φ.open_source, hx₀φ, hφ_sub.trans inter_subset_left, hu_sm, hf_sm,
    fun z hz => div_ne_zero (hφ_sub hz).2 (hdu_ne z hz), ?_⟩
  intro z hz v
  have hdu_v : fderiv ℝ u z v =
      (evalForm τ z v / τ z i₀) * fderiv ℝ u z (e_std i₀) := by
    conv_lhs => rw [hdecomp z (hφ_sub hz) v]
    rw [map_add, map_sum, map_smul, smul_eq_mul]
    have hsum0 : ∑ j : Fin m, fderiv ℝ u z (v (i₀.succAbove j) • V j z) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [map_smul, hu_ker z hz j, smul_zero]
    rw [hsum0, zero_add]
  rw [hdu_v]
  have hτne : τ z i₀ ≠ 0 := (hφ_sub hz).2
  have hdune : fderiv ℝ u z (e_std i₀) ≠ 0 := hdu_ne z hz
  dsimp [f]
  field_simp [hτne, hdune]

/-- **Direct Track 3 `OrbitSpace.TimelikeSpan` Frobenius bridge**:
given a smooth 1-form `τ` on `U ⊆ Fin 5 → ℝ` together with two axial 1-forms `ω₁, ω₂` and
horizontal Killing vectors `Φ₁, Φ₂` satisfying Track 3's circularity 5-form vanishing
`wedge5 τ ω₁ ω₂ (extDerivForm τ) = 0` and nondegenerate axial Gram determinant,
Track 3's `OrbitSpace.tau_wedge_dtau_eq_zero` combines with `frobenius_oneForm_integrable`
to yield a local smooth Frobenius coordinate `u` and nonvanishing integrating factor `f`
with `evalForm τ = f du`. -/
theorem frobenius_integrable_of_circularity_tau
    {U : Set (Fin 5 → ℝ)} {τ : (Fin 5 → ℝ) → (Fin 5 → ℝ)}
    {x₀ : Fin 5 → ℝ} {i₀ : Fin 5}
    (hU : IsOpen U) (hτ : ContDiffOn ℝ ∞ τ U) (hx₀ : x₀ ∈ U) (hτ₀ : τ x₀ i₀ ≠ 0)
    (ω₁ ω₂ : (Fin 5 → ℝ) → (Fin 5 → ℝ) → ℝ)
    (Φ₁ Φ₂ : (Fin 5 → ℝ) → (Fin 5 → ℝ))
    (hτ1 : ∀ z ∈ U, evalForm τ z (Φ₁ z) = 0)
    (hτ2 : ∀ z ∈ U, evalForm τ z (Φ₂ z) = 0)
    (hd1 : ∀ z ∈ U, ∀ x, extDerivForm τ z (Φ₁ z) x = 0)
    (hd2 : ∀ z ∈ U, ∀ x, extDerivForm τ z (Φ₂ z) x = 0)
    (hLamDet : ∀ z ∈ U,
      (!![ω₁ z (Φ₁ z), ω₁ z (Φ₂ z); ω₂ z (Φ₁ z), ω₂ z (Φ₂ z)] : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0)
    (hCirc : ∀ z ∈ U, ∀ u v w : Fin 5 → ℝ,
      wedge5 (evalForm τ z) (ω₁ z) (ω₂ z) (extDerivForm τ z) ![Φ₁ z, Φ₂ z, u, v, w] = 0) :
    ∃ (W : Set (Fin 5 → ℝ)) (u f : (Fin 5 → ℝ) → ℝ),
      IsOpen W ∧ x₀ ∈ W ∧ W ⊆ U ∧
      ContDiffOn ℝ ∞ u W ∧ ContDiffOn ℝ ∞ f W ∧
      (∀ z ∈ W, f z ≠ 0) ∧
      (∀ z ∈ W, ∀ v : Fin 5 → ℝ, evalForm τ z v = f z * fderiv ℝ u z v) := by
  apply frobenius_oneForm_integrable hU hτ hx₀ hτ₀
  intro z hz u v w
  exact tau_wedge_dtau_eq_zero (evalForm τ z) (ω₁ z) (ω₂ z) (extDerivForm τ z)
    (extDerivForm_skew τ z) (Φ₁ z) (Φ₂ z) u v w
    (hτ1 z hz) (hτ2 z hz) (hd1 z hz) (hd2 z hz) (hLamDet z hz) (hCirc z hz u v w)

end FrobeniusOneForm

/-! ## 4. Circularity-to-block-metric splitting bridge (Track 3 → Track 4) -/

section CircularityToSplitting

/-- Standard coordinate basis vector on `Slot = Fin 2 ⊕ Fin 3`. -/
def slotBasis (s : Slot) : Slot → ℝ := Pi.single s (1 : ℝ)

/-- Bilinear pairing of the invariant 5D twisted metric `twistedMetric q G conn z` on `Slot → ℝ`. -/
def twistedBilinear (q : Plane → BaseMat) (G : Plane → Matrix (Fin 3) (Fin 3) ℝ)
    (conn : Plane → Matrix (Fin 3) (Fin 2) ℝ) (z : Plane) (u v : Slot → ℝ) : ℝ :=
  ∑ a : Slot, ∑ b : Slot, twistedMetric q G conn z a b * u a * v b

/-- The `i`-th Killing 1-form `K_i^♭` of `twistedMetric q G conn` evaluated on `v : Slot → ℝ`. -/
def killingOneForm (G : Plane → Matrix (Fin 3) (Fin 3) ℝ) (conn : Plane → Matrix (Fin 3) (Fin 2) ℝ)
    (i : Fin 3) (z : Plane) (v : Slot → ℝ) : ℝ :=
  (∑ α : Fin 2, (G z * conn z) i α * v (.inl α)) + ∑ r : Fin 3, G z i r * v (.inr r)

/-- Horizontal lift of the `α`-th base coordinate vector orthogonal to the 3 Killing directions:
`H_α(z) = ∂_α - ∑ r, conn^r_α(z) ∂_{φ^r}`. -/
def horizontalLift (conn : Plane → Matrix (Fin 3) (Fin 2) ℝ) (α : Fin 2) (z : Plane) : Slot → ℝ :=
  slotBasis (.inl α) - ∑ r : Fin 3, conn z r α • slotBasis (.inr r)

/-- Exterior derivative 2-form `d(K_i^♭)(u, v)` of the invariant Killing 1-form
`ω_i(z, φ) = ∑_α (G(z) conn(z))_{iα} dz^α + ∑_r G_{ir}(z) dφ^r` on `Plane × (Fin 3 → ℝ)`
(using only base derivatives since `G` and `conn` are invariant under the 3 Killing fields). -/
def killingExtDeriv (G : Plane → Matrix (Fin 3) (Fin 3) ℝ) (conn : Plane → Matrix (Fin 3) (Fin 2) ℝ)
    (i : Fin 3) (z : Plane) (u v : Slot → ℝ) : ℝ :=
  (∑ α : Fin 2, ∑ β : Fin 2,
      partialP α (fun w => (G w * conn w) i β) z * (u (.inl α) * v (.inl β) - v (.inl α) * u (.inl β))) +
  (∑ α : Fin 2, ∑ r : Fin 3,
      partialP α (fun w => G w i r) z * (u (.inl α) * v (.inr r) - v (.inl α) * u (.inr r)))

theorem twistedBilinear_symm (q : Plane → BaseMat) (G : Plane → Matrix (Fin 3) (Fin 3) ℝ)
    (conn : Plane → Matrix (Fin 3) (Fin 2) ℝ) (z : Plane)
    (hq : (q z)ᵀ = q z) (hG : (G z)ᵀ = G z) (u v : Slot → ℝ) :
    twistedBilinear q G conn z u v = twistedBilinear q G conn z v u := by
  have hsym : (twistedMetric q G conn z)ᵀ = twistedMetric q G conn z := by
    unfold twistedMetric
    simp [Matrix.fromBlocks_transpose, Matrix.transpose_add, Matrix.transpose_mul, hq, hG,
      Matrix.mul_assoc]
  unfold twistedBilinear
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hab : twistedMetric q G conn z b a = twistedMetric q G conn z a b := by
    have := congrFun (congrFun hsym a) b
    simpa [Matrix.transpose_apply] using this
  rw [hab]; ring

theorem twistedBilinear_killing_eq_oneForm (q : Plane → BaseMat) (G : Plane → Matrix (Fin 3) (Fin 3) ℝ)
    (conn : Plane → Matrix (Fin 3) (Fin 2) ℝ) (z : Plane) (i : Fin 3) (v : Slot → ℝ) :
    twistedBilinear q G conn z (slotBasis (.inr i)) v = killingOneForm G conn i z v := by
  unfold twistedBilinear killingOneForm slotBasis
  rw [Finset.sum_eq_single (.inr i)]
  · simp only [Pi.single_eq_same, mul_one, Fintype.sum_sum_type, twistedMetric,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
  · intro a _ ha
    simp [Pi.single_eq_of_ne ha]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem twistedBilinear_killing_gram (q : Plane → BaseMat) (G : Plane → Matrix (Fin 3) (Fin 3) ℝ)
    (conn : Plane → Matrix (Fin 3) (Fin 2) ℝ) (z : Plane) (r s : Fin 3) :
    twistedBilinear q G conn z (slotBasis (.inr r)) (slotBasis (.inr s)) = G z r s := by
  rw [twistedBilinear_killing_eq_oneForm]
  unfold killingOneForm slotBasis
  have h1 : ∑ α : Fin 2, (G z * conn z) r α *
      (Pi.single (Sum.inr s : Slot) (1 : ℝ) : Slot → ℝ) (.inl α) = 0 :=
    Finset.sum_eq_zero fun α _ => by simp
  rw [h1, zero_add, Finset.sum_eq_single s]
  · simp
  · intro a _ ha
    have hne : (Sum.inr a : Slot) ≠ Sum.inr s := fun h => ha (Sum.inr.inj h)
    simp [Pi.single_eq_of_ne hne]
  · intro h; exact absurd (Finset.mem_univ s) h

theorem twistedBilinear_killing_horizontal (q : Plane → BaseMat) (G : Plane → Matrix (Fin 3) (Fin 3) ℝ)
    (conn : Plane → Matrix (Fin 3) (Fin 2) ℝ) (z : Plane) (r : Fin 3) (α : Fin 2) :
    twistedBilinear q G conn z (slotBasis (.inr r)) (horizontalLift conn α z) = 0 := by
  rw [twistedBilinear_killing_eq_oneForm]
  unfold killingOneForm horizontalLift slotBasis
  have h_inl : ∀ β : Fin 2,
      ((Pi.single (Sum.inl α : Slot) (1 : ℝ) : Slot → ℝ) -
        ∑ s : Fin 3, conn z s α • (Pi.single (Sum.inr s : Slot) (1 : ℝ) : Slot → ℝ)) (.inl β) =
      if β = α then 1 else 0 := by
    intro β
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hsum0 : ∑ s : Fin 3, conn z s α *
        (Pi.single (Sum.inr s : Slot) (1 : ℝ) : Slot → ℝ) (.inl β) = 0 :=
      Finset.sum_eq_zero fun s _ => by simp
    rw [hsum0, sub_zero, Pi.single_apply]
    by_cases h : β = α
    · subst h; simp
    · simp [h, Sum.inl.injEq]
  have h_inr : ∀ s : Fin 3,
      ((Pi.single (Sum.inl α : Slot) (1 : ℝ) : Slot → ℝ) -
        ∑ t : Fin 3, conn z t α • (Pi.single (Sum.inr t : Slot) (1 : ℝ) : Slot → ℝ)) (.inr s) =
      -conn z s α := by
    intro s
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have h0 : (Pi.single (Sum.inl α : Slot) (1 : ℝ) : Slot → ℝ) (.inr s) = 0 := by simp
    rw [h0, zero_sub, Finset.sum_eq_single s]
    · simp
    · intro t _ ht
      have hne : (Sum.inr s : Slot) ≠ Sum.inr t := fun h => ht (Sum.inr.inj h).symm
      simp [Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ s) h
  simp_rw [h_inl, h_inr, Matrix.mul_apply]
  rw [Finset.sum_eq_single α]
  · simp [Finset.sum_neg_distrib]
  · intro β _ hβ; simp [hβ]
  · intro h; exact absurd (Finset.mem_univ α) h

theorem killingExtDeriv_skew (G : Plane → Matrix (Fin 3) (Fin 3) ℝ) (conn : Plane → Matrix (Fin 3) (Fin 2) ℝ)
    (i : Fin 3) (z : Plane) (u v : Slot → ℝ) :
    killingExtDeriv G conn i z u v = -killingExtDeriv G conn i z v u := by
  unfold killingExtDeriv
  rw [neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun α _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun β _ => by ring
  · refine Finset.sum_congr rfl fun α _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => by ring

/-- Exact curvature identity for the horizontal distribution: evaluating `d(K_i^♭)` on the
horizontal lifts `(H_0, H_1)` cancels all `∂G` terms by the product rule and yields
`∑ r, G_{ir} (∂_0 conn^r_1 - ∂_1 conn^r_0)`. -/
theorem killingExtDeriv_horizontal_eq
    {U : Set Plane} {G : Plane → Matrix (Fin 3) (Fin 3) ℝ} {conn : Plane → Matrix (Fin 3) (Fin 2) ℝ}
    (hU : IsOpen U) {z : Plane} (hz : z ∈ U)
    (hG_sm : ∀ i j, ContDiffOn ℝ 1 (fun w => G w i j) U)
    (hconn_sm : ∀ r α, ContDiffOn ℝ 1 (fun w => conn w r α) U)
    (i : Fin 3) :
    killingExtDeriv G conn i z (horizontalLift conn 0 z) (horizontalLift conn 1 z) =
      ∑ r : Fin 3, G z i r *
        (partialP 0 (fun w => conn w r 1) z - partialP 1 (fun w => conn w r 0) z) := by
  have h_inl : ∀ (α β : Fin 2), horizontalLift conn α z (.inl β) = if β = α then 1 else 0 := by
    intro α β
    unfold horizontalLift slotBasis
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have h0 : ∑ s : Fin 3, conn z s α *
        (Pi.single (Sum.inr s : Slot) (1 : ℝ) : Slot → ℝ) (.inl β) = 0 :=
      Finset.sum_eq_zero fun s _ => by simp
    rw [h0, sub_zero, Pi.single_apply]
    by_cases h : β = α
    · subst h; simp
    · simp [h, Sum.inl.injEq]
  have h_inr : ∀ (α : Fin 2) (r : Fin 3), horizontalLift conn α z (.inr r) = -conn z r α := by
    intro α r
    unfold horizontalLift slotBasis
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have h0 : (Pi.single (Sum.inl α : Slot) (1 : ℝ) : Slot → ℝ) (.inr r) = 0 := by simp
    rw [h0, zero_sub, Finset.sum_eq_single r]
    · simp
    · intro t _ ht
      have hne : (Sum.inr r : Slot) ≠ Sum.inr t := fun h => ht (Sum.inr.inj h).symm
      simp [Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ r) h
  have hprod : ∀ (α β : Fin 2),
      partialP α (fun w => (G w * conn w) i β) z =
        ∑ r : Fin 3, (partialP α (fun w => G w i r) z * conn z r β +
          G z i r * partialP α (fun w => conn w r β) z) := by
    intro α β
    have hfun : (fun w => (G w * conn w) i β) = fun w => ∑ r : Fin 3, G w i r * conn w r β := by
      funext w; simp [Matrix.mul_apply]
    rw [hfun]
    have hfd : HasFDerivAt (fun w => ∑ r : Fin 3, G w i r * conn w r β)
        (∑ r : Fin 3, ((conn z r β) • fderiv ℝ (fun w => G w i r) z +
          (G z i r) • fderiv ℝ (fun w => conn w r β) z)) z := by
      refine HasFDerivAt.fun_sum fun r _ => ?_
      have h1 := ((hG_sm i r).contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero |>.hasFDerivAt
      have h2 := ((hconn_sm r β).contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero |>.hasFDerivAt
      simpa [add_comm] using h1.fun_mul h2
    unfold partialP
    rw [hfd.fderiv]
    simp only [_root_.sum_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun r _ => by ring
  unfold killingExtDeriv
  simp only [Fin.sum_univ_two, h_inl, h_inr]
  norm_num
  rw [hprod 0 1, hprod 1 0]
  simp only [Fin.sum_univ_three]
  ring

/-- **Track 3 circularity involutivity implies flat connection (`∂₀ conn^r₁ = ∂₁ conn^r₀`)**:
combining Track 3's `OrbitSpace.frobenius_involutivity_of_circularity` with
`killingExtDeriv_horizontal_eq` and `det G ≠ 0` forces the connection 1-form `conn` of a
circular `twistedMetric q G conn` to be closed on `U`. -/
theorem flat_connection_of_circularity_involutivity
    {U : Set Plane} {q : Plane → BaseMat} {G : Plane → Matrix (Fin 3) (Fin 3) ℝ}
    {conn : Plane → Matrix (Fin 3) (Fin 2) ℝ}
    (hU : IsOpen U)
    (hq_sym : ∀ z ∈ U, (q z)ᵀ = q z)
    (hG_sm : ∀ i j, ContDiffOn ℝ 1 (fun w => G w i j) U)
    (hG_sym : ∀ z ∈ U, (G z)ᵀ = G z)
    (hG_det : ∀ z ∈ U, (G z).det ≠ 0)
    (hconn_sm : ∀ r α, ContDiffOn ℝ 1 (fun w => conn w r α) U)
    (hCirc : ∀ z ∈ U, ∀ i : Fin 3,
      wedge5
        (fun x => twistedBilinear q G conn z (slotBasis (.inr 0)) x)
        (fun x => twistedBilinear q G conn z (slotBasis (.inr 1)) x)
        (fun x => twistedBilinear q G conn z (slotBasis (.inr 2)) x)
        (killingExtDeriv G conn i z)
        ![slotBasis (.inr 0), slotBasis (.inr 1), slotBasis (.inr 2),
          horizontalLift conn 0 z, horizontalLift conn 1 z] = 0) :
    ∀ z ∈ U, ∀ r : Fin 3,
      partialP 0 (fun w => conn w r 1) z = partialP 1 (fun w => conn w r 0) z := by
  intro z hz
  have hF0 : ∀ i : Fin 3,
      killingExtDeriv G conn i z (horizontalLift conn 0 z) (horizontalLift conn 1 z) = 0 :=
    frobenius_involutivity_of_circularity
      (twistedBilinear q G conn z)
      (twistedBilinear_symm q G conn z (hq_sym z hz) (hG_sym z hz))
      (fun r => slotBasis (.inr r))
      (fun i => killingExtDeriv G conn i z)
      (fun i => killingExtDeriv_skew G conn i z)
      (horizontalLift conn 0 z) (horizontalLift conn 1 z)
      (fun r => twistedBilinear_killing_horizontal q G conn z r 0)
      (fun r => twistedBilinear_killing_horizontal q G conn z r 1)
      (by
        have hmat : (Matrix.of fun r s : Fin 3 =>
            twistedBilinear q G conn z (slotBasis (.inr r)) (slotBasis (.inr s))) = G z := by
          ext r s
          exact twistedBilinear_killing_gram q G conn z r s
        rw [hmat]
        exact hG_det z hz)
      (hCirc z hz)
  let c : Fin 3 → ℝ := fun r =>
    partialP 0 (fun w => conn w r 1) z - partialP 1 (fun w => conn w r 0) z
  have hGc : (G z).mulVec c = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, c]
    rw [← killingExtDeriv_horizontal_eq hU hz hG_sm hconn_sm i]
    exact hF0 i
  have hc0 : c = 0 := by
    have hinv : (G z)⁻¹ * G z = 1 := Matrix.nonsing_inv_mul (G z) (isUnit_iff_ne_zero.mpr (hG_det z hz))
    calc c = (1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec c := by simp
      _ = ((G z)⁻¹ * G z).mulVec c := by rw [hinv]
      _ = (G z)⁻¹.mulVec ((G z).mulVec c) := by rw [Matrix.mulVec_mulVec]
      _ = (G z)⁻¹.mulVec 0 := by rw [hGc]
      _ = 0 := by simp
  intro r
  exact sub_eq_zero.mp (congrFun hc0 r)

/-- **End-to-End Track 3 → Track 4 Circularity-to-Block-Metric Splitting Theorem**:
on any open simply connected planar domain `U ⊆ Plane`, a smooth circular 5D invariant metric
`twistedMetric q G conn` with `det G ≠ 0` and vanishing circularity 5-form
`K₀^♭ ∧ K₁^♭ ∧ K₂^♭ ∧ dK_i^♭ = 0` admits a global smooth (`C^∞`) fiber gauge shift
`Φ : Fin 3 → Plane → ℝ` (`dΦ = -conn`) pulling `twistedMetric q G conn` back directly to
Track 4's `WeylMap.blockMetric q G`. -/
theorem circularity_to_blockMetric_splitting
    {U : Set Plane} {q : Plane → BaseMat} {G : Plane → Matrix (Fin 3) (Fin 3) ℝ}
    {conn : Plane → Matrix (Fin 3) (Fin 2) ℝ}
    (hU : IsOpen U) (hSC : SimplyConnectedSpace U)
    (hq_sym : ∀ z ∈ U, (q z)ᵀ = q z)
    (hG_sm : ∀ i j, ContDiffOn ℝ 1 (fun w => G w i j) U)
    (hG_sym : ∀ z ∈ U, (G z)ᵀ = G z)
    (hG_det : ∀ z ∈ U, (G z).det ≠ 0)
    (hconn_sm : ∀ r α, ContDiffOn ℝ ∞ (fun w => conn w r α) U)
    (hCirc : ∀ z ∈ U, ∀ i : Fin 3,
      wedge5
        (fun x => twistedBilinear q G conn z (slotBasis (.inr 0)) x)
        (fun x => twistedBilinear q G conn z (slotBasis (.inr 1)) x)
        (fun x => twistedBilinear q G conn z (slotBasis (.inr 2)) x)
        (killingExtDeriv G conn i z)
        ![slotBasis (.inr 0), slotBasis (.inr 1), slotBasis (.inr 2),
          horizontalLift conn 0 z, horizontalLift conn 1 z] = 0) :
    ∃ Φ : Plane → Fin 3 → ℝ,
      (∀ r : Fin 3, ContDiffOn ℝ ∞ (fun z => Φ z r) U) ∧
      (∀ z ∈ U, ∀ r : Fin 3, ∀ a : Fin 2, partialP a (fun w => Φ w r) z = -conn z r a) ∧
      (∀ z ∈ U,
        let D : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun r a => partialP a (fun w => Φ w r) z
        (orthogonalGauge D)ᵀ * twistedMetric q G conn z * orthogonalGauge D =
          blockMetric q G z) := by
  have hflat := flat_connection_of_circularity_involutivity hU hq_sym hG_sm hG_sym hG_det
    (fun r α => (hconn_sm r α).of_le (by simp)) hCirc
  exact exists_orthogonal_splitting_gauge_simplyConnected_smooth q G conn hU hSC hconn_sm hflat

end CircularityToSplitting

end

end TruthMines.Results.VacuumBlackLensNonexistence.Bridges
